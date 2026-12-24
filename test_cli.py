#!/usr/bin/env python3
"""Exercise the built CLI, including failures before an in-place rewrite."""
import gzip
import io
import os
from pathlib import Path
import random
import resource
import signal
import struct
import subprocess
import sys
import tempfile
import zipfile
import zlib

BINARY = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent / 'zig-out/bin/unflate'


def run(*args: str, **kwargs: object) -> subprocess.CompletedProcess[bytes]:
	return subprocess.run([str(BINARY), *args], capture_output=True, **kwargs)


def chunk(kind: bytes, data: bytes) -> bytes:
	return struct.pack('>I', len(data)) + kind + data + struct.pack('>I', zlib.crc32(kind + data))


def containers() -> None:
	raw = b'container roundtrip\n' * 32
	gz = gzip.compress(raw, compresslevel=0, mtime=123456)
	archive = io.BytesIO()
	with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=0) as z:
		z.comment = b'archive comment'
		entry = zipfile.ZipInfo('entry.txt', (2020, 1, 2, 3, 4, 6))
		entry.comment = b'entry comment'
		entry.compress_type = zipfile.ZIP_DEFLATED
		z.writestr(entry, raw)
	zip_bytes = archive.getvalue()
	pixels = b'\0' + b'\x44' * 128
	ihdr = struct.pack('>IIBBBBB', 128, 1, 8, 0, 0, 0, 0)
	text = b'label\0preserved text'
	png = b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', ihdr) + chunk(b'tEXt', text) + chunk(b'IDAT', zlib.compress(pixels, 0)) + chunk(b'IEND', b'')
	for flags in ([], ['--fast']):
		for data in (gz, zip_bytes, png):
			r = run(*flags, input=data)
			assert r.returncode == 0, r.stderr
			assert len(r.stdout) <= len(data)
			if data == gz:
				assert gzip.decompress(r.stdout) == raw and r.stdout[:10] == gz[:10]
			elif data == zip_bytes:
				with zipfile.ZipFile(io.BytesIO(r.stdout)) as z:
					assert z.read('entry.txt') == raw and z.comment == b'archive comment'
					actual = z.getinfo('entry.txt')
					assert actual.comment == entry.comment and actual.date_time == entry.date_time
			else:
				pos, chunks = 8, {}
				while pos < len(r.stdout):
					n = struct.unpack_from('>I', r.stdout, pos)[0]
					kind, payload = r.stdout[pos+4:pos+8], r.stdout[pos+8:pos+8+n]
					assert zlib.crc32(kind + payload) == struct.unpack_from('>I', r.stdout, pos+8+n)[0]
					chunks[kind] = chunks.get(kind, b'') + payload
					pos += n + 12
				assert chunks[b'IHDR'] == ihdr and chunks[b'tEXt'] == text
				assert zlib.decompress(chunks[b'IDAT']) == pixels
			assert run(*flags, input=r.stdout).stdout == r.stdout, 'not a fixed point'


def idat_framing() -> None:
	"""The joined IDAT data is exactly one zlib stream; anything else is refused."""
	rows = b''.join(b'\0' + bytes((x * 13 + y * 7 + c * 40) & 255 for x in range(16) for c in range(3)) for y in range(16))
	z = zlib.compress(rows, 9)
	ihdr = chunk(b'IHDR', struct.pack('>IIBBBBB', 16, 16, 8, 2, 0, 0, 0))

	def png(idat: bytes) -> bytes:
		return b'\x89PNG\r\n\x1a\n' + ihdr + chunk(b'IDAT', idat) + chunk(b'IEND', b'')

	def zlib_header(cmf: int, flg: int) -> bytes:
		flg &= 0xe0
		return bytes([cmf, flg | (31 - (cmf * 256 + flg) % 31) % 31])

	cases = {
		# A complete stream followed by padding: libpng decodes it, so dropping
		# the padding with the real Adler-32 produced an undecodable file.
		'padding after the zlib stream': z + bytes(8),
		'bytes between the final block and Adler-32': z[:-4] + b'\0' + z[-4:],
		'wrong Adler-32': z[:-1] + bytes([z[-1] ^ 1]),
		'bad header check': bytes([z[0], z[1] ^ 1]) + z[2:],
		'preset dictionary': zlib_header(z[0], z[1] | 0x20) + z[2:],
		'not deflate': zlib_header(0x77, z[1]) + z[2:],
	}
	with tempfile.TemporaryDirectory() as td:
		path = Path(td) / 'input.png'
		for name, idat in cases.items():
			data = png(idat)
			for flags in ([], ['--fast']):
				r = run(*flags, input=data)
				assert r.returncode == 1 and r.stdout == b'', f'IDAT with {name} accepted'
				path.write_bytes(data)
				r = run(*flags, str(path))
				assert r.returncode == 1 and path.read_bytes() == data, f'IDAT with {name} rewritten in place'
				assert sorted(p.name for p in Path(td).iterdir()) == ['input.png'], 'refusal left files behind'


def within_window(z: bytes) -> bool:
	"""Whether a zlib stream decodes with only the history its header declares.

	One output byte per call: zlib otherwise copies from the output of the
	current call and accepts a distance the declared window does not hold."""
	d = zlib.decompressobj(wbits=0)
	try:
		while not d.eof:
			d.decompress(z, 1)
			z = d.unconsumed_tail
	except zlib.error:
		return False
	return True


def zlib_window() -> None:
	"""No match of an output lies beyond the window its zlib header declares.

	libpng keeps only the declared history and refuses such a file. A file
	that already has the fault is corrected even with nothing else to gain."""
	rng = random.Random(20261224)
	row = lambda: b'\0' + rng.randbytes(255)
	first = row()
	# The first row again 2,560 bytes later: beyond a 512-byte window.
	rows = first + b''.join(row() for _ in range(9)) + first + row()
	ihdr = chunk(b'IHDR', struct.pack('>IIBBBBB', 255, 12, 8, 0, 0, 0, 0))

	def png(idat: bytes) -> bytes:
		return b'\x89PNG\r\n\x1a\n' + ihdr + chunk(b'IDAT', idat) + chunk(b'IEND', b'')

	def idat_of(data: bytes) -> bytes:
		size = int.from_bytes(data[33:37], 'big')
		assert data[37:41] == b'IDAT' and 41 + size + 16 == len(data), 'one IDAT chunk expected'
		return data[41:41 + size]

	narrow = zlib.compressobj(9, zlib.DEFLATED, 9)
	z = narrow.compress(rows) + narrow.flush()
	assert z[0] == 0x18 and within_window(z), 'fixture must declare a 512-byte window and respect it'
	with tempfile.TemporaryDirectory() as td:
		path = Path(td) / 'image.png'
		path.write_bytes(png(z))
		r = run(str(path))
		good = path.read_bytes()
		assert r.returncode == 0 and len(good) < len(png(z)) - 200, 'the search must take the distant match'
		assert zlib.decompress(idat_of(good)) == rows and within_window(idat_of(good)), 'output match beyond its declared window'
		assert idat_of(good)[0] >> 4 == 4, 'the smallest window that holds the match'
		# The optimized stream behind the input's header: the fault, with nothing to gain.
		damaged = png(z[:2] + idat_of(good)[2:])
		assert len(damaged) == len(good) and not within_window(idat_of(damaged))
		for flags in ([], ['--fast']):
			path.write_bytes(damaged)
			r = run(*flags, str(path))
			fixed = path.read_bytes()
			assert r.returncode == 0 and b'repaired' in r.stdout and b'| 1 repaired |' in r.stdout, r
			assert len(fixed) == len(damaged) and within_window(idat_of(fixed)) and zlib.decompress(idat_of(fixed)) == rows
			assert sorted(p.name for p in Path(td).iterdir()) == ['image.png'], 'repair left files behind'
		path.write_bytes(good)
		before = path.stat().st_mtime_ns
		r = run('-v', str(path))
		assert r.returncode == 0 and b'already optimal' in r.stdout and b'repaired' not in r.stdout, r
		assert path.read_bytes() == good and path.stat().st_mtime_ns == before
		assert run(input=damaged).stdout == good


def whole_help() -> None:
	"""The help text is printed whole, by `--help` and by no arguments at a terminal."""
	r = run('--help')
	assert r.returncode == 0 and not r.stderr, r.stderr
	assert r.stdout.startswith(b'usage: unflate ') and len(r.stdout) > 4096, 'help text cut short'
	assert r.stdout.endswith(b'-jN, -iIN and -oOUT.\n'), r.stdout[-80:]
	controller, terminal = os.openpty()
	try:
		bare = run(stdin=terminal)
	finally:
		os.close(controller)
		os.close(terminal)
	assert bare.returncode == 1 and not bare.stderr and bare.stdout == r.stdout, bare.stdout[-80:]


def main() -> None:
	containers()
	idat_framing()
	zlib_window()
	whole_help()
	failures = []
	with tempfile.TemporaryDirectory() as td:
		root = Path(td)
		path = root / 'input.gz'
		original = gzip.compress(b'backup failure regression\n' * 32, compresslevel=0, mtime=0)
		path.write_bytes(original)
		backup = path.with_name(path.name + '.unflate-bak')
		backup.write_bytes(b'existing recovery data')
		r = run('-j1', str(path))
		assert r.returncode == 1 and path.read_bytes() == original
		assert backup.read_bytes() == b'existing recovery data'
		if b'EXIST' not in r.stdout + r.stderr:
			failures.append(f'backup collision lacks errno: {r.stdout!r} {r.stderr!r}')
		backup.unlink()
		before = path.stat()
		def limit_descriptors() -> None:
			resource.setrlimit(resource.RLIMIT_NOFILE, (4, resource.getrlimit(resource.RLIMIT_NOFILE)[1]))
		r = run('-j1', str(path), preexec_fn=limit_descriptors)
		assert r.returncode == 1 and path.read_bytes() == original
		assert b'MFILE' in r.stdout + r.stderr, r
		assert path.stat().st_ino == before.st_ino and path.stat().st_mtime_ns == before.st_mtime_ns
		if backup.exists():
			failures.append('failed backup preparation leaves a blocking backup')
			backup.unlink()
		def limit_backup_size() -> None:
			signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
			resource.setrlimit(resource.RLIMIT_FSIZE, (128, resource.getrlimit(resource.RLIMIT_FSIZE)[1]))
		r = run('-j1', str(path), preexec_fn=limit_backup_size)
		assert r.returncode == 1 and path.read_bytes() == original
		assert b'FBIG' in r.stdout + r.stderr, r
		if backup.exists():
			failures.append('partial backup write leaves a blocking backup')
			backup.unlink()
		if os.geteuid() != 0:
			path.chmod(0)
			try:
				r = run('-j1', str(path))
				assert r.returncode == 1 and b'ACCES' in r.stdout + r.stderr, r
			finally:
				path.chmod(0o600)
			path.chmod(0o444)
			try:
				before = path.stat()
				for _ in range(2):
					r = run('-j1', str(path))
					assert r.returncode == 1 and b'ACCES' in r.stdout + r.stderr, r
					assert not backup.exists(), 'refused truncation leaves a blocking backup'
					assert path.read_bytes() == original
					assert path.stat().st_ino == before.st_ino and path.stat().st_mtime_ns == before.st_mtime_ns
			finally:
				path.chmod(0o600)
		for args in ((str(path / 'child'),), ('-i', str(path / 'child'), '-o', '/dev/null')):
			r = run(*args)
			assert r.returncode != 0 and b'NOTDIR' in r.stderr, r
		# A directory descriptor reliably makes read(2) fail with EISDIR.
		fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
		try:
			r = run(stdin=fd)
		finally:
			os.close(fd)
		if r.returncode == 0 or r.stdout or b'ISDIR' not in r.stderr:
			failures.append(f'filter read failure swallowed: {r.stdout!r} {r.stderr!r}')
		# Even a complete gzip must not be emitted if the following read fails.
		reader, writer = os.pipe2(os.O_NONBLOCK)
		try:
			os.write(writer, original)
			r = run(stdin=reader)
		finally:
			os.close(reader)
			os.close(writer)
		assert r.returncode == 1 and not r.stdout and b'AGAIN' in r.stderr, r
		# Successful in-place rewrite preserves file identity and metadata.
		path.chmod(0o640)
		os.utime(path, ns=(1234567890000000000, 1234567891000000000))
		os.setxattr(path, 'user.unflate-test', b'preserved')
		before = path.stat()
		alias = root / 'alias.gz'
		os.link(path, alias)
		r = run('-r', '-j2', str(root))
		assert r.returncode == 0 and b'1 file(s)' in r.stdout, r
		after = path.stat()
		for field in ('st_ino', 'st_mode', 'st_uid', 'st_gid', 'st_mtime_ns'):
			assert getattr(before, field) == getattr(after, field), field
		assert os.getxattr(alias, 'user.unflate-test') == b'preserved'
		assert gzip.decompress(alias.read_bytes()) == gzip.decompress(original)
		assert after.st_size < before.st_size and not backup.exists()
		assert run('-i', str(path), '-o', '/dev/null').returncode == 0
		output = root / 'output.gz'
		output.write_bytes(b'keep me')
		assert run('-i', str(path), '-o', str(output)).returncode != 0
		assert output.read_bytes() == b'keep me'
		bad = run(input=original[:-5])
		assert bad.returncode != 0 and not bad.stdout
	assert not failures, '\n'.join(failures)
	print('CLI checks passed')


if __name__ == '__main__':
	main()
