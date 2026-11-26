const std = @import("std");

/// IEEE CRC-32. Zig 0.17 names catalog entries by their standard names.
pub const Crc32 = if (@hasDecl(std.hash.crc, "Crc32"))
	std.hash.crc.Crc32
else
	std.hash.crc.@"CRC-32/ISO-HDLC";
