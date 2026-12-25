# Fuzzing

AFL++ harness for the optimizer. It looks for crashes (panics, failed
assertions and safety checks, signals) and for outputs whose content differs
from the input.

## Oracle

`driver.c` runs every input through the optimizer and checks the result with
decoders that share no code with it: zlib for DEFLATE, gzip and PNG zlib
streams, libzip for ZIP (CRC-checked). The optimizer's own roundtrip check
uses `std.compress.flate`. For inputs the reference accepts, any accepted
optimizer output must satisfy these checks:

- the output must decode to the same content: the plaintext for deflate and
  gzip; for PNG the chunk sequence with IDAT runs joined and decoded (as
  libpng decodes them: bytes after the zlib stream are ignored), APNG frames
  (fdAT runs) likewise, and compressed text decoded; for ZIP the entry names,
  CRCs and contents (an entry may change from deflated to stored);
- a container output must not be larger than its input;
- every zlib stream of an output (IDAT, APNG frames, zTXt, iCCP, compressed
  iTXt; only PNG has them) must keep its match distances within the window its
  header declares. libpng keeps no more history than that and rejects a longer
  distance. The driver decodes such a stream a second time with the header's
  window and one output byte per call, because zlib otherwise accepts any
  distance that reaches into the output of the current call. Inputs may
  violate this; outputs may not. Auxiliary and frame streams that do not
  decode are kept verbatim and are not checked.

The PNG comparison leaves out what the optimizer changes by design: the split
into IDAT and fdAT chunks, iDOT, and sequence numbers. fcTL numbers and the
first number of each frame are compared after subtracting the preceding fdAT
chunks; numbers inside a frame are not compared.

Optimizer verification failures always abort. Ordinary input rejections do not
fail the harness by default. With
`UNFLATE_FUZZ_STRICT=1`, rejecting reference-accepted input or changing
reference-rejected input aborts. This also flags deliberate refusals, such
as padded IDAT streams. The deflate target calls the raw `deflopt.optimize`
interface, including its decoded-equality check. The C driver independently
verifies the result.

`python3 fuzz/test_harness.py` injects optimizer errors: verification failures
must abort and rejections must not, and an output that differs from its input
only by a zlib header whose window is one byte too small for the farthest
match must abort. It requires Zig, a C compiler, zlib and libzip, but not AFL++.

Before each run the driver recomputes gzip CRC/ISIZE/FHCRC, PNG chunk CRCs
and zlib FCHECK/Adler-32, APNG frames included (ZIP CRCs are left alone).
Without this, nearly
every mutant fails a checksum and never reaches the DEFLATE code or the
content check. `UNFLATE_FUZZ_FIXUP=0` runs inputs unmodified.

Persistent mode runs many inputs in one process, so the optimizer's memo
tables carry entries between unrelated inputs; a stale hit would show up as
a content mismatch. Those memos are also why AFL reports stability below
100%.

## Build and run

Requires AFL++ built with LTO (`afl-clang-lto`), zlib and libzip.

```sh
sh fuzz/build.sh                                   # zig-out/fuzz/
python3 fuzz/make_seeds.py WORK/seeds [FILE ...]   # optional extra seed files
sh fuzz/campaign.sh start WORK 8                   # detached instances
afl-whatsup -s WORK/deflate                        # also gzip, png, zip
sh fuzz/campaign.sh stop WORK
```

`campaign.sh` lists the instances in order of priority; `JOBS` keeps the first
`JOBS` of them. Secondary instances vary `--fast`, the distance-code floor,
CmpLog, strict mode and fixup.

Driver settings (environment):

| Variable | Values |
| --- | --- |
| `UNFLATE_FUZZ_TARGET` | `deflate` (default), `gzip`, `png`, `zip` |
| `UNFLATE_FUZZ_FAST` | `1` = `--fast` |
| `UNFLATE_FUZZ_MIN_DIST_CODES` | `0`, `1`, `2` (default) |
| `UNFLATE_FUZZ_STRICT` | `1` = abort on acceptance disagreement (see above) |
| `UNFLATE_FUZZ_FIXUP` | `0` = no checksum fixup |

## Triage

The repro binary takes the same environment as the instance that found the
input (see the instance name in the campaign plan) and reads one input:

```sh
UNFLATE_FUZZ_TARGET=gzip zig-out/fuzz/unflate-repro WORK/gzip/main/crashes/id:...
```

It prints the outcome or the failed check, with a Zig stack trace for
panics. `UNFLATE_FUZZ_WRITE_FIXED=PATH` writes the input after checksum
fixup, which reproduces with `unflate` itself (raw deflate inputs need a
gzip wrapper).

Instances in `campaign.sh` read seeds from `WORK/seeds/<target>`. Seeds are
capped at 4 KiB to limit optimization time.
