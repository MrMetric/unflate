//! RFC 1950 framing and Adler-32 validation around one DEFLATE stream.
const std = @import("std");
const deflate = @import("deflopt.zig");
const measure = @import("deflmeasure.zig");

const CM_DEFLATE = 8;
const MAX_CINFO = 7; // 32 KiB window
const FDICT = 0x20;

fn supportedHeader(header: *const [2]u8) bool {
	const cmf: u16 = header[0];
	const flg: u16 = header[1];
	return cmf & 15 == CM_DEFLATE and cmf >> 4 <= MAX_CINFO and (cmf * 256 + flg) % 31 == 0 and flg & FDICT == 0;
}

/// The declared window of a header, in bytes.
fn window(header: *const [2]u8) u32 {
	return @as(u32, 256) << @intCast(header[0] >> 4);
}

/// Raise the header's window until it holds `farthest`, the largest match
/// distance of the stream behind it, and recompute the check bits. A decoder
/// may keep only the history the header declares (libpng does) and then
/// rejects a longer distance, while the search uses any distance DEFLATE
/// allows whatever the input's encoder declared. A window that already holds
/// the stream is left as it was written.
fn coverWindow(header: *[2]u8, farthest: u32) void {
	if (farthest <= window(header)) return;
	var cinfo: u8 = header[0] >> 4;
	while (farthest > @as(u32, 256) << @intCast(cinfo)) cinfo += 1;
	std.debug.assert(cinfo <= MAX_CINFO);
	header[0] = cinfo << 4 | CM_DEFLATE;
	const level: u16 = header[1] & 0xc0;
	header[1] = @intCast(level | (31 - (@as(u16, header[0]) * 256 + level) % 31) % 31);
	std.debug.assert(supportedHeader(header) and farthest <= window(header));
}

/// Whether the stream has a match farther back than its header declares, so
/// that a decoder keeping only the declared history cannot decode it. False
/// for anything that is not a parseable stream behind a supported header.
/// `optimize` never returns such a stream, whatever it was given.
pub fn understatesWindow(data: []const u8) bool {
	if (data.len < 6 or !supportedHeader(data[0..2])) return false;
	if (data[0] >> 4 == MAX_CINFO) return false; // No distance exceeds it.
	const farthest = measure.farthestDistance(data[2 .. data.len - 4]) catch return false;
	return farthest > window(data[0..2]);
}

test "a window too small for the stream's matches is recognized" {
	// Fixed block: literal 'a', then length 3 at distance 300, end of block.
	// The copy reaches before the start of the output, which measurement
	// does not judge: only the distance against the declared window counts.
	var deflated: std.ArrayList(u8) = .empty;
	defer deflated.deinit(std.testing.allocator);
	var bits: @import("deflcommon.zig").BitWriter = .{ .out = &deflated, .alloc = std.testing.allocator };
	try bits.writeBits(0b011, 3); // final, fixed
	try bits.writeCode(0x30 + 'a', 8);
	try bits.writeCode(1, 7); // length symbol 257: length 3
	try bits.writeCode(16, 5); // distance symbol 16: 257..384, 7 extra bits
	try bits.writeBits(300 - 257, 7);
	try bits.writeCode(0, 7); // end of block
	try bits.alignByte();
	for (0..8) |declared| {
		var stream: std.ArrayList(u8) = .empty;
		defer stream.deinit(std.testing.allocator);
		var header: [2]u8 = .{ @intCast(declared << 4 | CM_DEFLATE), 0 };
		header[1] = @intCast((31 - @as(u16, header[0]) * 256 % 31) % 31);
		try stream.appendSlice(std.testing.allocator, &header);
		try stream.appendSlice(std.testing.allocator, deflated.items);
		try stream.appendSlice(std.testing.allocator, &.{ 0, 0, 0, 0 });
		try std.testing.expectEqual(@as(u32, 256) << @intCast(declared) < 300, understatesWindow(stream.items));
		// Cut inside the match: not a stream, so nothing is claimed of it.
		try std.testing.expect(!understatesWindow(stream.items[0..7]));
	}
}

/// The trailer is preserved, and the header unless its window is too small
/// for the result (`coverWindow`). Dictionary-dependent streams and extra
/// bytes between the final DEFLATE block and Adler-32 are refused.
pub fn optimize(a: std.mem.Allocator, in: []const u8, options: deflate.Options) deflate.StreamError![]u8 {
	if (in.len < 6 or !supportedHeader(in[0..2])) return error.Malformed;
	var out: std.ArrayList(u8) = .empty;
	try out.ensureTotalCapacity(a, in.len);
	try out.appendSlice(a, in[0..2]);
	const raw = in[2 .. in.len - 4];
	const result = try deflate.optimize(a, &out, raw, options, .adler32);
	if (result.consumed != raw.len or result.checksum != std.mem.readInt(u32, in[in.len - 4 ..][0..4], .big)) return error.Malformed;
	const farthest = measure.farthestDistance(out.items[2..]) catch @panic("the optimized stream does not parse");
	coverWindow(out.items[0..2], farthest);
	try out.appendSlice(a, in[in.len - 4 ..]);
	return out.items;
}

test "a header's window is raised to hold the farthest match and otherwise kept" {
	for ([_]u8{ 0x01, 0x5e, 0x9c, 0xda }) |flg| for (0..8) |declared| {
		// Any header of this level; the check bits are whatever makes it valid.
		var written: [2]u8 = .{ @intCast(declared << 4 | CM_DEFLATE), flg & 0xc0 };
		written[1] |= @intCast((31 - (@as(u16, written[0]) * 256 + written[1]) % 31) % 31);
		try std.testing.expect(supportedHeader(&written));
		for ([_]u32{ 0, 1, 255, 256, 257, 512, 513, 4096, 4097, 32767, 32768 }) |farthest| {
			var header = written;
			coverWindow(&header, farthest);
			try std.testing.expect(supportedHeader(&header));
			try std.testing.expect(farthest <= window(&header));
			try std.testing.expectEqual(written[1] & 0xc0, header[1] & 0xc0);
			if (farthest <= window(&written)) {
				try std.testing.expectEqual(written, header);
			} else {
				// The smallest window that holds it.
				try std.testing.expect(farthest > window(&header) / 2);
			}
		}
	};
}

/// Measure the payload without checking Adler-32.
pub fn count(data: []const u8) error{Malformed}!measure.Statistics {
	if (data.len < 8 or !supportedHeader(data[0..2])) return error.Malformed;
	return measure.count(data[2 .. data.len - 4]);
}
