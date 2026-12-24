#!/usr/bin/env python3
"""Inject optimizer errors behind the real fuzz wrapper and driver.

The wrapper must abort on a verification failure and pass rejections on. The
driver must abort on a zlib stream that leaves its declared window.
"""
import os
import random
import resource
import signal
import struct
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path


STUB = '''const std = @import("std");
fn fail(len: usize) error{Malformed, OutOfMemory, VerificationFailed} {
    return switch (len) { 0 => error.Malformed, 1 => error.OutOfMemory, else => error.VerificationFailed };
}
pub const deflate = struct {
    pub const Options = struct { reparse: bool = true, min_dist_codes: u8 = 2 };
    pub fn optimize(_: std.mem.Allocator, _: *std.ArrayList(u8), data: []const u8, _: Options, _: enum { none }) !void {
        return fail(data.len);
    }
};
pub const Format = enum { gzip, png, zip };
extern "c" fn getenv([*:0]const u8) ?[*:0]const u8;
extern "c" fn fopen([*:0]const u8, [*:0]const u8) ?*anyopaque;
extern "c" fn fread([*]u8, usize, usize, *anyopaque) usize;
extern "c" fn fclose(*anyopaque) c_int;
// PNG output is the file the test names; the process handles one input.
var output: [1 << 20]u8 = undefined;
pub fn optimize(_: std.mem.Allocator, format: Format, data: []const u8, _: struct { stream: deflate.Options }) ![]const u8 {
    if (format != .png) return fail(data.len);
    const file = fopen(getenv("INJECTED_OUTPUT").?, "rb").?;
    defer _ = fclose(file);
    return output[0..fread(&output, 1, output.len, file)];
}
'''
CALL = '''import ctypes, resource, sys
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
lib = ctypes.CDLL(sys.argv[1])
fn = getattr(lib, 'unflate_fuzz_' + sys.argv[2])
types = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
fn.restype = ctypes.c_int64
args = [b'abc', int(sys.argv[3]), ctypes.create_string_buffer(3), 3]
if sys.argv[2] == 'container':
    types.insert(0, ctypes.c_int)
    args.insert(0, 1)
fn.argtypes = types
assert fn(*args) == -1
'''


def chunk(typ: bytes, data: bytes) -> bytes:
	return struct.pack('>I', len(data)) + typ + data + struct.pack('>I', zlib.crc32(typ + data))


def zlib_stream(distance: int, cinfo: int) -> bytes:
	"""Stored bytes, then one fixed block holding a single match of length 3."""
	rnd = random.Random(distance)
	# The match lies past the first `distance` bytes, so the window has moved.
	plain = rnd.randbytes(min(distance + 300, 0xffff))
	bits = 0b011  # final, fixed Huffman
	n = 3

	def put(value: int, width: int) -> None:
		nonlocal bits, n
		bits |= value << n
		n += width

	def code(value: int, width: int) -> None:
		put(int(f'{value:0{width}b}'[::-1], 2), width)

	code(1, 7)  # symbol 257: length 3
	extra = max(0, (distance - 1).bit_length() - 2)
	code(2 * extra + (distance - 1 >> extra), 5)
	put(distance - 1 & (1 << extra) - 1, extra)
	code(0, 7)  # end of block
	raw = b'\0' + struct.pack('<HH', len(plain), len(plain) ^ 0xffff) + plain + bits.to_bytes((n + 7) // 8, 'little')
	start = len(plain) - distance
	plain += plain[start:start + 3]
	assert zlib.decompress(raw, -15) == plain
	cmf = cinfo << 4 | 8
	return bytes([cmf, -(cmf << 8) % 31]) + raw + struct.pack('>I', zlib.adler32(plain))


def png(carrier: str, z: bytes, plain_idat: bytes) -> bytes:
	"""A PNG with `z` in the named kind of chunk; the image data need not match IHDR."""
	aux = {'zTXt': b'k\0\0', 'iCCP': b'k\0\0', 'iTXt': b'k\0\1\0en\0k\0'}
	out = b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', 1, 1, 8, 0, 0, 0, 0))
	if carrier in aux:
		out += chunk(carrier.encode(), aux[carrier] + z)
	out += chunk(b'IDAT', z if carrier == 'IDAT' else plain_idat)
	if carrier == 'fdAT':
		out += chunk(b'fdAT', struct.pack('>I', 0) + z[:9]) + chunk(b'fdAT', struct.pack('>I', 1) + z[9:])
	return out + chunk(b'IEND', b'')


def check_windows(driver: Path, directory: Path) -> None:
	"""Input and output differ only in the header of one zlib stream, so nothing
	but the window check can tell them apart."""
	before, after = directory / 'input.png', directory / 'output.png'
	idat = zlib.compress(b'\0\0')
	cases = [('IDAT', cinfo) for cinfo in range(8)]
	cases += [(carrier, cinfo) for carrier in ('fdAT', 'zTXt', 'iCCP', 'iTXt') for cinfo in (0, 6)]
	for carrier, cinfo in cases:
		window = 256 << cinfo
		for distance in (window, window + 1):
			if distance > 32768:
				continue
			before.write_bytes(png(carrier, zlib_stream(distance, 7), idat))
			after.write_bytes(png(carrier, zlib_stream(distance, cinfo), idat))
			p = subprocess.run([driver, before], capture_output=True,
				env={**os.environ, 'UNFLATE_FUZZ_TARGET': 'png', 'UNFLATE_FUZZ_FIXUP': '0', 'INJECTED_OUTPUT': str(after)})
			case = (carrier, cinfo, distance, p.returncode, p.stderr)
			if distance > window:
				assert p.returncode == -signal.SIGABRT, case
				assert b'exceeds its declared window' in p.stderr, case
			else:
				assert p.returncode == 0 and p.stderr == b'unflate-fuzz: ok\n', case


def check() -> None:
	resource.setrlimit(resource.RLIMIT_CORE, (0, 0))  # aborts are expected
	with tempfile.TemporaryDirectory() as td:
		stub = Path(td) / 'containers.zig'
		stub.write_text(STUB)
		library = Path(td) / 'libroot.so'  # Zig's soname for the root module
		harness = Path(__file__).resolve().with_name('harness.zig')
		subprocess.run(['zig', 'build-lib', '-dynamic', '-lc', '--dep', 'containers',
			'-OReleaseSafe', '-fPIC', '-fno-stack-check', '-fno-stack-protector', f'-Mroot={harness}',
			'-OReleaseSafe', '-fPIC', '-fno-stack-check', '-fno-stack-protector', f'-Mcontainers={stub}',
			f'-femit-bin={library}'], check=True)
		for target in ('deflate', 'container'):
			for length in range(3):
				p = subprocess.run([sys.executable, '-c', CALL, str(library), target, str(length)], capture_output=True)
				if length == 2:
					assert p.returncode == -signal.SIGABRT, (target, 'verification failure was swallowed', p.returncode, p.stderr)
					assert b'DEFLATE verification failed' in p.stderr, p.stderr
				else:
					assert p.returncode == 0, (target, length, p.stderr)
		print('Fuzz wrapper error classification: OK')
		driver = Path(td) / 'driver'
		subprocess.run(['cc', '-O1', '-o', driver, harness.with_name('driver.c'), library,
			f'-Wl,-rpath,{td}', '-lzip', '-lz'], check=True)
		check_windows(driver, Path(td))
	print('Fuzz driver zlib window check: OK')


if __name__ == '__main__':
	check()
