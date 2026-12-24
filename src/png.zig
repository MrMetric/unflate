//! PNG/APNG framing, metadata policy and embedded zlib streams.

const std = @import("std");
const Crc32 = std.hash.crc.@"CRC-32/ISO-HDLC";
const deflate = @import("deflopt.zig");
const zlib = @import("zlib.zig");
const byteio = @import("byteio.zig");
const rdint_be = byteio.rdint_be;

const MAX_CHUNK_DATA: u32 = 0x7fffffff;

const SCRATCH_RESET: std.heap.ArenaAllocator.ResetMode = .{ .retain_with_limit = 8 << 20 };

pub const Options = struct {
	stream: deflate.Options = .{},
	allow_growth: bool = false,
	discard_unsafe_chunks: bool = false,
};

pub const PNG_SIG = [_]u8{ 0x89, 'P', 'N', 'G', '\r', '\n', 0x1a, '\n' };

const ColorType = enum(u8) {
	grayscale = 0,
	truecolor = 2,
	indexed = 3,
	grayscale_alpha = 4,
	truecolor_alpha = 6,
};

/// Offset of a supported compressed PNG auxiliary payload. All preceding
/// fields are metadata and must survive byte-for-byte. Uncompressed iTXt,
/// unknown methods/types and truncated prefixes have no optimizable stream.
pub fn pngCompressedOffset(typ: []const u8, data: []const u8) ?usize {
	const international = std.mem.eql(u8, typ, "iTXt");
	if (!international and !std.mem.eql(u8, typ, "zTXt") and !std.mem.eql(u8, typ, "iCCP")) return null;
	const nul = std.mem.indexOfScalar(u8, data, 0) orelse return null;
	if (!international) {
		if (nul + 2 > data.len or data[nul + 1] != 0) return null;
		return nul + 2;
	}
	if (nul + 3 > data.len or data[nul + 1] != 1 or data[nul + 2] != 0) return null;
	var pos = nul + 3;
	for (0..2) |_| { // language tag and translated keyword
		pos = (std.mem.indexOfScalarPos(u8, data, pos, 0) orelse return null) + 1;
	}
	return pos;
}

fn wrU32be(v: u32) [@sizeOf(u32)]u8 {
	var bytes: [@sizeOf(u32)]u8 = undefined;
	std.mem.writeInt(u32, &bytes, v, .big);
	return bytes;
}

const Chunk = struct { typ: []const u8, data: []const u8 };

fn selectStream(original: []const u8, reencoded: []const u8, allow_growth: bool) []const u8 {
	return if (!allow_growth and reencoded.len > original.len) original else reencoded;
}

test "PNG stream adoption rejects growth unless requested" {
	// Two valid zlib encodings of an empty payload: fixed and stored.
	const fixed  = &[_]u8{ 0x78, 0x01, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01 };
	const stored = &[_]u8{ 0x78, 0x01, 0x01, 0x00, 0x00, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01 };
	try std.testing.expectEqualSlices(u8, fixed, selectStream(fixed, stored, false));
	try std.testing.expectEqualSlices(u8, stored, selectStream(fixed, stored, true));
	for ([_]bool{ false, true }) |allow_growth| {
		try std.testing.expectEqualSlices(u8, fixed, selectStream(stored, fixed, allow_growth));
		// Equal-sized rewrites are accepted, including padding normalization.
		const padded = &[_]u8{ 0x78, 0x01, 0x03, 0xfc, 0x00, 0x00, 0x00, 0x01 };
		try std.testing.expectEqualSlices(u8, fixed, selectStream(padded, fixed, allow_growth));
	}
}

/// Optimize supported auxiliary streams. Invalid payloads stay opaque;
/// verification failures remain optimizer bugs, and running out of memory is
/// the file's error, not a property of the payload. Only adopted bytes outlive scratch.
fn optimizeChunkData(a: std.mem.Allocator, scratch: *std.heap.ArenaAllocator, typ: []const u8, data: []const u8, options: Options) error{OutOfMemory}![]const u8 {
	const offset = pngCompressedOffset(typ, data) orelse return data;
	const zlib_data = data[offset..];
	if (zlib_data.len == 0) return data;
	defer _ = scratch.reset(SCRATCH_RESET);
	const opt = zlib.optimize(scratch.allocator(), zlib_data, options.stream) catch |err| switch (err) {
		error.VerificationFailed => @panic("BUG: auxiliary DEFLATE verification failed"),
		error.OutOfMemory => return error.OutOfMemory,
		error.Malformed => return data,
	};
	const selected = selectStream(zlib_data, opt, options.allow_growth);
	if (selected.ptr == zlib_data.ptr or selected.len > MAX_CHUNK_DATA - offset) return data;
	return try std.mem.concat(a, u8, &.{ data[0..offset], selected });
}

test "unknown PNG auxiliary compression methods remain opaque" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer scratch.deinit();
	// A valid stored empty zlib stream would shrink if the method were ignored.
	var payload = [_]u8{ 'n', 0, 1, 0x78, 0x01, 0x01, 0, 0, 0xff, 0xff, 0, 0, 0, 1 };
	for ([_][]const u8{ "zTXt", "iCCP" }) |typ| {
		for ([_]u8{ 1, 255 }) |method| {
			payload[2] = method;
			try std.testing.expectEqualSlices(u8, &payload, try optimizeChunkData(arena.allocator(), &scratch, typ, &payload, .{}));
		}
	}
}

/// Emit auxiliary streams and coalesce each fdAT group into legal-sized chunks.
/// Sequence adjustments account for both removed and newly split chunks.
fn writePostIdatChunks(a: std.mem.Allocator, out: *std.ArrayList(u8), scratch: *std.heap.ArenaAllocator, chunks: []const Chunk, options: Options, chunk_limit: u32) !void {
	var seq_delta: i64 = 0;
	var i: usize = 0;
	while (i < chunks.len) {
		const c = chunks[i];
		if (std.mem.eql(u8, c.typ, "fcTL")) {
			if (c.data.len < 4) return error.Malformed;
			const seq = try pngSequence(@as(i64, rdint_be(u32, c.data, 0)) - seq_delta);
			try writePngChunkParts(a, out, c.typ, &.{ &wrU32be(seq), c.data[4..] });
			i += 1;
		} else if (std.mem.eql(u8, c.typ, "fdAT")) {
			if (c.data.len < 4) return error.Malformed;
			const ss = scratch.allocator();
			var zlib_data: std.ArrayList(u8) = .empty;
			const first_seq = try pngSequence(@as(i64, rdint_be(u32, c.data, 0)) - seq_delta);
			const start = i;
			while (i < chunks.len and std.mem.eql(u8, chunks[i].typ, "fdAT")) : (i += 1) {
				if (chunks[i].data.len < 4) return error.Malformed;
				try zlib_data.appendSlice(ss, chunks[i].data[4..]);
			}
			const opt = zlib.optimize(ss, zlib_data.items, options.stream) catch |err| switch (err) {
				error.VerificationFailed => @panic("BUG: frame DEFLATE verification failed"),
				error.OutOfMemory => return error.OutOfMemory,
				error.Malformed => zlib_data.items,
			};
			const selected = selectStream(zlib_data.items, opt, options.allow_growth);
			const emitted = try writePngData(a, out, selected, first_seq, chunk_limit);
			seq_delta += @as(i64, @intCast(i - start)) - @as(i64, @intCast(emitted));
			_ = scratch.reset(SCRATCH_RESET);
		} else {
			try writePngChunk(a, out, c.typ, try optimizeChunkData(a, scratch, c.typ, c.data, options));
			i += 1;
		}
	}
}

fn pngSequence(value: i64) !u32 {
	if (value < 0 or value > MAX_CHUNK_DATA) return error.Malformed;
	return @intCast(value);
}

/// The limit includes fdAT's sequence prefix. Empty payloads still emit a chunk.
fn writePngData(a: std.mem.Allocator, out: *std.ArrayList(u8), data: []const u8, first_seq: ?u32, chunk_limit: u32) !usize {
	std.debug.assert(chunk_limit > 4 and chunk_limit <= MAX_CHUNK_DATA);
	const capacity = chunk_limit - @as(u32, if (first_seq != null) 4 else 0);
	var rest = data;
	var emitted: usize = 0;
	while (true) {
		const payload = rest[0..@min(rest.len, capacity)];
		if (first_seq) |first| {
			const seq = try pngSequence(@as(i64, first) + @as(i64, @intCast(emitted)));
			try writePngChunkParts(a, out, "fdAT", &.{ &wrU32be(seq), payload });
		} else try writePngChunk(a, out, "IDAT", payload);
		emitted += 1;
		rest = rest[payload.len..];
		if (rest.len == 0) return emitted;
	}
}

test "post-IDAT APNG chunks require complete sequence fields" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer scratch.deinit();
	var out: std.ArrayList(u8) = .empty;
	const sequence = [_]u8{ 0, 0, 0, 0 };
	for (0..4) |length| {
		for ([_][]const u8{ "fcTL", "fdAT" }) |typ| {
			var chunks = [_]Chunk{.{ .typ = typ, .data = sequence[0..length] }};
			try std.testing.expectError(error.Malformed, writePostIdatChunks(arena.allocator(), &out, &scratch, &chunks, .{}, MAX_CHUNK_DATA));
		}
		var chunks = [_]Chunk{
			.{ .typ = "fdAT", .data = &sequence },
			.{ .typ = "fdAT", .data = sequence[0..length] },
		};
		try std.testing.expectError(error.Malformed, writePostIdatChunks(arena.allocator(), &out, &scratch, &chunks, .{}, MAX_CHUNK_DATA));
	}
}

fn writePngChunk(a: std.mem.Allocator, out: *std.ArrayList(u8), typ: []const u8, data: []const u8) !void {
	try writePngChunkParts(a, out, typ, &.{data});
}

fn writePngChunkParts(a: std.mem.Allocator, out: *std.ArrayList(u8), typ: []const u8, parts: []const []const u8) !void {
	var len: usize = 0;
	for (parts) |part| len += part.len;
	std.debug.assert(typ.len == 4 and len <= MAX_CHUNK_DATA);
	try out.appendSlice(a, &wrU32be(@intCast(len)));
	const start = out.items.len;
	try out.appendSlice(a, typ);
	for (parts) |part| try out.appendSlice(a, part);
	try out.appendSlice(a, &wrU32be(Crc32.hash(out.items[start..])));
}

/// Whether a chunk prevents rewriting IDAT without explicit removal permission.
/// These known chunks depend on pixels, palette, color interpretation or frame
/// controls, all preserved by our stream rewrites; none depend on IDAT encoding.
fn unsafePngChunk(typ: []const u8) bool {
	std.debug.assert(typ.len == 4);
	if (typ[0] & 0x20 == 0 or typ[3] & 0x20 != 0) return false;
	inline for (.{
		"bKGD", "cHRM", "cICP", "cLLI", "gAMA", "hIST", "iCCP", "mDCV",
		"sBIT", "sPLT", "sRGB", "tIME", "tRNS", "acTL", "fcTL", "fdAT",
	}) |known| {
		if (std.mem.eql(u8, typ, known)) return false;
	}
	return true;
}

pub fn optimize(a: std.mem.Allocator, in: []const u8, options: Options) ![]const u8 {
	return optimizeWithChunkLimit(a, in, options, MAX_CHUNK_DATA);
}

fn optimizeWithChunkLimit(a: std.mem.Allocator, in: []const u8, options: Options, chunk_limit: u32) ![]const u8 {
	std.debug.assert(chunk_limit > 4 and chunk_limit <= MAX_CHUNK_DATA);

	if (in.len < 8 or !std.mem.eql(u8, in[0..8], &PNG_SIG)) return error.Malformed;

	var pre: std.ArrayList(Chunk) = .empty;
	var post: std.ArrayList(Chunk) = .empty;
	var idat: std.ArrayList(u8) = .empty;
	var seen_idat = false;
	var seen_plte = false;
	var seen_iend = false;
	var depth: u8 = 0;
	var color: ColorType = .grayscale;
	var unsafe_chunks = false;
	var idat_count: usize = 0;

	// Every byte must belong to a well-formed chunk; IDAT must be consecutive.
	var pos: usize = 8;
	var prev_was_idat = false;
	while (pos < in.len) {
		if (pos + 8 > in.len) return error.Malformed;
		const len: usize = @intCast(rdint_be(u32, in, pos));
		if (len > MAX_CHUNK_DATA) return error.Malformed;
		if (pos + 12 + len > in.len) return error.Malformed;
		const typ = in[pos + 4 .. pos + 8];
		const cdata = in[pos + 8 .. pos + 8 + len];
		for (typ) |letter| if (!std.ascii.isAlphabetic(letter)) return error.Malformed;
		const ihdr = std.mem.eql(u8, typ, "IHDR");
		const plte = std.mem.eql(u8, typ, "PLTE");
		const is_idat = std.mem.eql(u8, typ, "IDAT");
		const iend = std.mem.eql(u8, typ, "IEND");
		const idot = std.mem.eql(u8, typ, "iDOT");
		if (typ[0] & 0x20 == 0 and !ihdr and !plte and !is_idat and !iend)
			return error.UnknownCriticalPngChunk;
		if ((pos == 8) != ihdr or seen_iend) return error.Malformed;
		if (ihdr) {
			if (len != 13) return error.Malformed;
			const width = rdint_be(u32, cdata, 0);
			const height = rdint_be(u32, cdata, 4);
			depth = cdata[8];
			color = std.enums.fromInt(ColorType, cdata[9]) orelse return error.Malformed;
			const valid_depth = switch (color) {
				.grayscale => depth == 1 or depth == 2 or depth == 4 or depth == 8 or depth == 16,
				.truecolor, .grayscale_alpha, .truecolor_alpha => depth == 8 or depth == 16,
				.indexed => depth == 1 or depth == 2 or depth == 4 or depth == 8,
			};
			if (width == 0 or width > 0x7fffffff or height == 0 or height > 0x7fffffff or
				!valid_depth or cdata[10] != 0 or cdata[11] != 0 or cdata[12] > 1) return error.Malformed;
		}
		if (plte) {
			if (seen_plte or seen_idat or color == .grayscale or color == .grayscale_alpha or
				len == 0 or len > 768 or len % 3 != 0) return error.Malformed;
			if (color == .indexed and len / 3 > @as(usize, 1) << @intCast(depth)) return error.Malformed;
			seen_plte = true;
		}
		if (iend) {
			if (len != 0 or !seen_idat) return error.Malformed;
			seen_iend = true;
		}
		unsafe_chunks = unsafe_chunks or (!idot and unsafePngChunk(typ));
		const crc = Crc32.hash(in[pos + 4 .. pos + 8 + len]);
		if (crc != rdint_be(u32, in, pos + 8 + len)) return error.Malformed;
		if (is_idat) {
			if (color == .indexed and !seen_plte) return error.Malformed;
			if (seen_idat and !prev_was_idat) return error.Malformed;
			idat_count += 1;
			try idat.appendSlice(a, cdata);
			seen_idat = true;
			prev_was_idat = true;
		} else {
			// iDOT contains decoding-speed hints tied to encoded offsets.
			// Even auxiliary chunk rewrites can invalidate them.
			if (!idot) {
				const chunks = if (seen_idat) &post else &pre;
				try chunks.append(a, .{ .typ = typ, .data = cdata });
			}
			prev_was_idat = false;
		}
		pos += 12 + len;
	}
	if (!seen_iend or idat.items.len < 6) return error.Malformed;

	var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
	defer scratch.deinit();
	const new_idat = selectStream(idat.items, try zlib.optimize(a, idat.items, options.stream), options.allow_growth);
	const critical_changed = idat_count != 1 or new_idat.len > chunk_limit or !std.mem.eql(u8, idat.items, new_idat);
	const discard = critical_changed and options.discard_unsafe_chunks;
	if (critical_changed and unsafe_chunks and !discard) {
		return error.UnsafePngChunk;
	}
	if (discard) {
		for ([_]*std.ArrayList(Chunk){ &pre, &post }) |chunks| {
			var kept: usize = 0;
			for (chunks.items) |c| {
				if (unsafePngChunk(c.typ)) continue;
				chunks.items[kept] = c;
				kept += 1;
			}
			chunks.shrinkRetainingCapacity(kept);
		}
	}

	// Assemble.
	var buf: std.ArrayList(u8) = .empty;
	try buf.appendSlice(a, &PNG_SIG);
	for (pre.items) |c| try writePngChunk(a, &buf, c.typ, try optimizeChunkData(a, &scratch, c.typ, c.data, options));
	_ = try writePngData(a, &buf, new_idat, null, chunk_limit);
	try writePostIdatChunks(a, &buf, &scratch, post.items, options, chunk_limit);
	// File-level byte no-regress guard.
	if (!options.allow_growth and buf.items.len > in.len) return in;
	return buf.items;
}

test "PNG: truncated zlib streams are refused or kept" {
	// Two streams truncated mid-token, minimized by fuzzing. Our own parser
	// has to find the truncation: an inflater that trusts its input can read
	// past the end. As IDAT they must be refused; as zTXt kept verbatim.
	const truncated = [_][]const u8{
		&.{
			0x78, 0xda, 0xbd, 0xd3, 0xc5, 0x42, 0x10, 0x48, 0x00, 0x00, 0xd0, 0x01,
			0x24, 0xa4, 0x94, 0x6e, 0x44, 0x45, 0x94, 0xee, 0x0e, 0x09, 0x05, 0x25,
			0x45, 0x51, 0x41, 0xba, 0xbb, 0xbb, 0x95, 0x06, 0x95, 0x52, 0x29, 0x51,
			0x40, 0x09, 0x09, 0x30, 0x14, 0x69, 0x04, 0x94, 0xee, 0xee, 0xee, 0xee,
			0xae, 0xbd, 0xcd, 0x65, 0xef, 0x73, 0x7b, 0x3f, 0xf0, 0x00, 0xff, 0x30,
			0xff, 0x30, 0x30, 0x30, 0x30,
		},
		&.{
			0x78, 0xda, 0xed, 0xda, 0x01, 0x66, 0xc6, 0x40, 0x10, 0x86, 0xe1, 0xf7,
			0x37, 0x30, 0x30, 0x30,
		},
	};
	// 1x1 grayscale; the IDAT stream is one stored block holding [0, 0].
	const ihdr = [_]u8{ 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
	const idat = [_]u8{ 0x78, 0x01, 0x01, 0x02, 0x00, 0xfd, 0xff, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	for ([_]bool{ true, false }) |reparse_on| {
		for (truncated) |z| {
			var bad: std.ArrayList(u8) = .empty;
			try bad.appendSlice(a, &PNG_SIG);
			try writePngChunk(a, &bad, "IHDR", &ihdr);
			try writePngChunk(a, &bad, "IDAT", z);
			try writePngChunk(a, &bad, "IEND", "");
			try std.testing.expectError(error.Malformed, optimize(a, bad.items, .{ .stream = .{ .reparse = reparse_on } }));

			var ztxt: std.ArrayList(u8) = .empty;
			try writePngChunk(a, &ztxt, "zTXt", try std.mem.concat(a, u8, &.{ "Comment\x00\x00", z }));
			var aux: std.ArrayList(u8) = .empty;
			try aux.appendSlice(a, &PNG_SIG);
			try writePngChunk(a, &aux, "IHDR", &ihdr);
			try aux.appendSlice(a, ztxt.items);
			try writePngChunk(a, &aux, "IDAT", &idat);
			try writePngChunk(a, &aux, "IEND", "");
			const result = try optimize(a, aux.items, .{ .stream = .{ .reparse = reparse_on } });
			try std.testing.expect(result.len <= aux.items.len);
			try std.testing.expect(std.mem.indexOf(u8, result, ztxt.items) != null);
		}
	}
}


const measure = @import("deflmeasure.zig");

/// A compressed auxiliary payload (zTXt, iCCP, compressed iTXt) as measurement
/// sees it: absent, announced but not locatable, or the bytes of its stream.
const AuxPayload = union(enum) { none, unreadable, stream: []const u8 };

fn auxPayload(typ: []const u8, cdata: []const u8) AuxPayload {
	const international = std.mem.eql(u8, typ, "iTXt");
	if (!international and !std.mem.eql(u8, typ, "zTXt") and !std.mem.eql(u8, typ, "iCCP")) return .none;
	if (international) {
		// Flag zero denotes ordinary text, not an opaque compressed stream.
		if (std.mem.indexOfScalar(u8, cdata, 0)) |nul| {
			if (nul + 1 < cdata.len and cdata[nul + 1] == 0) return .none;
		}
	}
	const offset = pngCompressedOffset(typ, cdata) orelse return .unreadable;
	return .{ .stream = cdata[offset..] };
}

/// Hand every zlib stream of the file to `visitor.stream(bytes, image)`:
/// auxiliary payloads and frames in file order, the image data last. `bytes`
/// is null for a payload that is announced but cannot be located; `image` is
/// true for the joined IDAT data only. Chunk CRCs and ordering are not
/// checked: all IDAT is concatenated wherever it lies.
fn walkStreams(data: []const u8, visitor: anytype) !void {
	if (data.len < 8 or !std.mem.eql(u8, data[0..8], &PNG_SIG)) return error.Malformed;

	const alloc = std.heap.page_allocator;
	var idat: std.ArrayList(u8) = .empty;
	defer idat.deinit(alloc);

	// APNG frame data spans multiple consecutive fdAT chunks: only the first per
	// frame carries the zlib header and the final deflate block lands in the last
	// fragment. Each run of consecutive fdAT payloads (4-byte sequence number
	// stripped) is one zlib stream; a non-fdAT chunk (e.g. fcTL) delimits the
	// next frame. A single fragment standalone is not a stream.
	var frame: std.ArrayList(u8) = .empty;
	defer frame.deinit(alloc);
	var frame_present = false;
	var frame_malformed = false;

	var pos: usize = 8;
	while (pos + 8 <= data.len) {
		const length: usize = @intCast(rdint_be(u32, data, pos));
		if (pos + 12 + length > data.len) return error.Malformed;
		const typ = data[pos + 4 .. pos + 8];
		const cdata = data[pos + 8 .. pos + 8 + length];
		const is_fdat = std.mem.eql(u8, typ, "fdAT");
		if (frame_present and !is_fdat) {
			try visitor.stream(if (frame_malformed) null else frame.items, false);
			frame.clearRetainingCapacity();
			frame_present = false;
			frame_malformed = false;
		}
		if (std.mem.eql(u8, typ, "IDAT")) {
			try idat.appendSlice(alloc, cdata);
		} else if (is_fdat) {
			frame_present = true;
			if (cdata.len >= 4) {
				try frame.appendSlice(alloc, cdata[4..]);
			} else {
				frame_malformed = true;
			}
		} else switch (auxPayload(typ, cdata)) {
			.none => {},
			.unreadable => try visitor.stream(null, false),
			.stream => |bytes| try visitor.stream(bytes, false),
		}
		pos += 12 + length;
	}
	if (frame_present) { // trailing frame (file ends on fdAT)
		try visitor.stream(if (frame_malformed) null else frame.items, false);
	}

	if (pos != data.len) return error.Malformed;
	try visitor.stream(idat.items, true);
}

/// Sum over the file's streams. An auxiliary stream or frame that cannot be
/// measured counts as opaque and contributes no bits; unmeasurable image data
/// fails the file.
pub fn count(data: []const u8) !measure.Statistics {
	var counter: struct {
		total: measure.Statistics = .{},

		fn stream(self: *@This(), bytes: ?[]const u8, image: bool) !void {
			if (image) return self.total.add(try zlib.count(bytes.?));
			const failed: measure.Statistics = .{ .opaque_streams = 1 };
			self.total.add(zlib.count(bytes orelse return self.total.add(failed)) catch failed);
		}
	} = .{};
	try walkStreams(data, &counter);
	return counter.total;
}

/// Whether some zlib stream of the file has a match farther back than its
/// own header declares (`zlib.understatesWindow`). libpng refuses such a
/// file. False for anything `walkStreams` cannot walk.
pub fn understatesWindow(data: []const u8) bool {
	var finder: struct {
		found: bool = false,

		fn stream(self: *@This(), bytes: ?[]const u8, _: bool) !void {
			if (bytes) |b| self.found = self.found or zlib.understatesWindow(b);
		}
	} = .{};
	walkStreams(data, &finder) catch return false;
	return finder.found;
}

fn checkedChunks(a: std.mem.Allocator, bytes: []const u8) ![]Chunk {
	var chunks: std.ArrayList(Chunk) = .empty;
	var pos: usize = 0;
	while (pos < bytes.len) {
		try std.testing.expect(bytes.len - pos >= 12);
		const len = rdint_be(u32, bytes, pos);
		try std.testing.expect(len <= bytes.len - pos - 12);
		const end = pos + 8 + len;
		try std.testing.expectEqual(Crc32.hash(bytes[pos + 4 .. end]), rdint_be(u32, bytes, end));
		try chunks.append(a, .{ .typ = bytes[pos + 4 .. pos + 8], .data = bytes[pos + 8 .. end] });
		pos = end + 4;
	}
	return chunks.items;
}

test "PNG data chunk boundaries preserve bytes CRCs and sequence numbers" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const data = "0123456789abcdef";
	for ([_]?u32{ null, 17 }) |seq| {
		const capacity: usize = if (seq == null) 8 else 4;
		for ([_]usize{ 0, capacity - 1, capacity, capacity + 1, capacity * 2 }) |len| {
			var out: std.ArrayList(u8) = .empty;
			const typ = if (seq == null) "IDAT" else "fdAT";
			const n = try writePngData(a, &out, data[0..len], seq, 8);
			const chunks = try checkedChunks(a, out.items);
			try std.testing.expectEqual(@max(1, (len + capacity - 1) / capacity), n);
			try std.testing.expectEqual(n, chunks.len);
			var joined: std.ArrayList(u8) = .empty;
			for (chunks, 0..) |c, i| {
				try std.testing.expectEqualStrings(typ, c.typ);
				try std.testing.expect(c.data.len <= 8);
				if (seq) |first| try std.testing.expectEqual(first + i, rdint_be(u32, c.data, 0));
				try joined.appendSlice(a, c.data[if (seq == null) @as(usize, 0) else 4 ..]);
			}
			try std.testing.expectEqualStrings(data[0..len], joined.items);
		}
	}
	var out: std.ArrayList(u8) = .empty;
	try std.testing.expectEqual(1, try writePngData(a, &out, data[0..4], MAX_CHUNK_DATA, 8));
	try std.testing.expectError(error.Malformed, writePngData(a, &out, data[0..5], MAX_CHUNK_DATA, 8));
	try std.testing.expectError(error.Malformed, pngSequence(-1));
}

test "PNG image data is split at the chunk limit" {
	var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
	defer arena.deinit();
	const a = arena.allocator();
	const ihdr = [_]u8{ 0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0 };
	const stream = [_]u8{ 0x78, 0x01, 0x01, 0x02, 0x00, 0xfd, 0xff, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01 };
	var control: [22]u8 = @splat(0);
	control[3] = 1; // width
	control[7] = 1; // height
	control[17] = 1; // delay numerator
	control[19] = 30; // delay denominator
	var input: std.ArrayList(u8) = .empty;
	try input.appendSlice(a, &PNG_SIG);
	try writePngChunk(a, &input, "IHDR", &ihdr);
	try writePngChunkParts(a, &input, "acTL", &.{ &wrU32be(3), &wrU32be(0) });
	try writePngChunkParts(a, &input, "fcTL", &.{ &wrU32be(0), &control });
	for (0..stream.len) |i| try writePngChunk(a, &input, "IDAT", stream[i..][0..1]);
	var seq: u32 = 1;
	for (0..2) |_| {
		try writePngChunkParts(a, &input, "fcTL", &.{ &wrU32be(seq), &control });
		seq += 1;
		for (0..stream.len) |i| {
			try writePngChunkParts(a, &input, "fdAT", &.{ &wrU32be(seq), stream[i..][0..1] });
			seq += 1;
		}
		try writePngChunk(a, &input, "tEXt", "note\x00unchanged");
	}
	try writePngChunk(a, &input, "IEND", "");
	for ([_]bool{ false, true }) |reparse| {
		const options: Options = .{ .stream = .{ .reparse = reparse } };
		const compact = try optimize(a, input.items, options);
		const output = try optimizeWithChunkLimit(a, input.items, options, 8);
		try std.testing.expect(output.len < input.items.len);
		try std.testing.expectEqualSlices(u8, output, try optimizeWithChunkLimit(a, output, options, 8));
		// The compact file cannot afford the extra framing. Default rolls back;
		// explicit growth permission exercises splitting into more chunks than input.
		try std.testing.expectEqualSlices(u8, compact, try optimizeWithChunkLimit(a, compact, options, 8));
		var growing = options;
		growing.allow_growth = true;
		const split = try optimizeWithChunkLimit(a, compact, growing, 8);
		try std.testing.expectEqualSlices(u8, output, split);
		const expected_stream = try zlib.optimize(a, &stream, options.stream);
		var streams = [_]std.ArrayList(u8){ .empty, .empty, .empty };
		var frame: usize = 0;
		var next_seq: u32 = 0;
		var idats: usize = 0;
		var texts: usize = 0;
		for (try checkedChunks(a, output[PNG_SIG.len..])) |c| {
			if (std.mem.eql(u8, c.typ, "fcTL")) {
				if (next_seq != 0) frame += 1;
				try std.testing.expectEqualSlices(u8, &control, c.data[4..]);
			}
			if (std.mem.eql(u8, c.typ, "fcTL") or std.mem.eql(u8, c.typ, "fdAT")) {
				try std.testing.expectEqual(next_seq, rdint_be(u32, c.data, 0));
				next_seq += 1;
			}
			if (std.mem.eql(u8, c.typ, "IDAT") or std.mem.eql(u8, c.typ, "fdAT")) {
				try std.testing.expect(c.data.len <= 8);
				if (frame == 0) idats += 1;
				try streams[frame].appendSlice(a, c.data[if (frame == 0) @as(usize, 0) else 4 ..]);
			}
			if (std.mem.eql(u8, c.typ, "tEXt")) {
				try std.testing.expectEqualStrings("note\x00unchanged", c.data);
				texts += 1;
			}
		}
		try std.testing.expect(idats > 1);
		try std.testing.expectEqual(2, texts);
		try std.testing.expectEqual(2, frame);
		for (streams) |joined| try std.testing.expectEqualSlices(u8, expected_stream, joined.items);
	}
}
