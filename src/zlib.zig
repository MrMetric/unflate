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
