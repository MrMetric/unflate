# Using unflate

Written by Claude Fable 5.2. Every example below was run; the outputs are real.

unflate makes existing PNG, gzip and ZIP files smaller without changing what
they decode to. It never makes a file larger, and a file it cannot improve is
left exactly as it was. Run it last, after any other compressor or optimizer.

The examples assume `unflate` is on your `PATH`; after `zig build` it is at
`./zig-out/bin/unflate`.

## Optimize files in place

```sh
unflate image.png notes.gz library.jar
```

```
notes.gz: 13332 B -> 12898 B (saved 434 B, gzip)
library.jar: 63721 B -> 62053 B (saved 1668 B, zip)
image.png: 1694443 B -> 1494328 B (saved 200115 B, png)
3 file(s) | 3 optimized (saved 202217 B) | 0 already optimal | 0 skipped | 0 error(s)
```

Each file is rewritten in place: same inode (hard links see the new content),
same modification time, owner and permissions. While a file is being
rewritten, a copy of the original sits beside it as `NAME.unflate-bak`; it is
removed when the rewrite is complete, so you only ever see one after a crash
or power loss. That copy is then your original: keep it until you have checked
the file. unflate will not overwrite it, and refuses the file with
`ERROR EXIST` while it is there.

A file that something else changes while unflate is working on it is reported
as an error and left as it is.

Running the same command again changes nothing:

```
3 file(s) | 0 optimized (saved 0 B) | 3 already optimal | 0 skipped | 0 error(s)
```

Add `-v` to list the files that were already optimal or skipped.

### PNGs written by older builds

A build made from sources before commit
`5e341a2dd8a510b76092c4b28df404102f90057d` (2026-12-24), whenever it was built,
could write a PNG that programs reading PNG through libpng
(ImageMagick among them) refuse with `invalid distance too far back`, while
other programs show it normally. It happened to images whose first encoder
declared a small compression window (optipng does for some images, and
libpng-based encoders do for small icons) and that were optimized without
`--fast`.
The image data in such a file is intact; two header bytes are wrong. Running
the current unflate over the same files corrects them, at the same size:

```
image.png: repaired a zlib header that declared too small a window (100411 B unchanged, png)
1 file(s) | 0 optimized (saved 0 B) | 1 repaired | 0 already optimal | 0 skipped | 0 error(s)
```

A file that was not affected is reported as already optimal and not touched.

### Whole directories

```sh
unflate -r site/
```

```
site/data.gz: 76247 B -> 72894 B (saved 3353 B, gzip)
site/img/a.png: 650871 B -> 650528 B (saved 343 B, png)
2 file(s) | 2 optimized (saved 3696 B) | 0 already optimal | 1 skipped | 0 error(s)
```

`-r` descends into directories and takes every PNG, gzip and ZIP file it
finds. Other files are counted as skipped; a directory or file it cannot read
is reported as an error, and the rest is still processed.

## Write to another file, or use it as a filter

```sh
unflate -i in.gz -o out.gz        # refuses to overwrite out.gz; add -y to allow it
unflate < in.gz > out.gz
```

```
in.gz: 76247 B -> 72894 B (saved 3353 B, gzip) -> out.gz
```

The output must be a different file from the input; to rewrite a file in place,
name it alone: `unflate in.gz`. With `-i`/`-o`, no output file is written when
there is nothing to gain. As a
filter, the input is passed through unchanged in that case, so the output is
always a valid file.

## What it reads

Files are recognized by their content, not their name.

| Format | What is optimized | What is kept |
| --- | --- | --- |
| PNG, APNG | image data, and compressed text and colour-profile chunks | pixels and metadata; consecutive image-data chunks are merged, and Apple's `iDOT` decoding hint, which a rewrite invalidates, is dropped |
| gzip | each member's stream | headers (name, time, comment) and trailers, byte for byte |
| ZIP (also jar, apk, docx, epub, ...) | each deflated entry | entry names, order, dates, attributes and comments, and any bytes after an entry's stream; entries stored another way are copied as they are. An entry's method can change from deflated to stored, see [below](#zip-entries-that-do-not-compress) |
| raw DEFLATE | the stream | any bytes after it |

Three kinds of file are passed through unchanged because rewriting would
break them: BGZF (blocked gzip), Zip64 archives, and APKs with a signing
block.

Raw DEFLATE has no signature, so it must be named: `unflate --format deflate
stream.bin`. `--format` also accepts `gzip`, `png` and `zip` to insist on one
format; `--report-format` prints what was detected.

A file argument in another format is skipped and is not an error; as standard
input or `-i` it is one. A damaged file, or one whose structure unflate does
not know well enough to rewrite (a PNG with an unknown critical chunk, a ZIP
with its directory in front of its entries), is an error: it is reported, left
untouched, and the other files are still processed.

```sh
unflate broken.gz image.png
```

```
broken.gz: ERROR  Malformed
2 file(s) | 0 optimized (saved 0 B) | 1 already optimal | 0 skipped | 1 error(s)
```

The exit status is 0 when every file was optimized, already optimal or
skipped, and 1 if any file had an error or the command line was wrong.

### ZIP entries that do not compress

A deflated ZIP entry that would be smaller without compression is stored
instead: its method changes from 8 (deflated) to 0 (stored). That is the case
for a file that does not compress (5 bytes saved per 64 KiB) and for an empty
one (2 bytes). What an unzipper extracts is the same, but a listing such as
`unzip -v` shows the new method, and these header fields change with it:

- flag bits 1 and 2, which describe the compression, are cleared;
- flag bit 3 is cleared, and the data descriptor it announces (the entry's
  checksum and sizes, written behind its data) is removed, which saves 12 to 16
  bytes more. The checksum and sizes are in the entry's local header instead.
  Several programs that read an archive front to back refuse a stored entry
  that has a descriptor.

unflate never turns a stored entry back into a deflated one. `--no-zip-store`
keeps every entry's method, flags and descriptor.

Optimize an APK before running `zipalign` on it, not after: a newly stored
entry is in general not aligned to 4 bytes, which `zipalign -c` reports.

## How hard to try

| Option | What it adds | Size | Time |
| --- | --- | ---: | ---: |
| `--fast` | rebuilds the Huffman codes; looks for no new matches | 76,209 B | 0.05 s |
| (default) | also searches for better matches and splits blocks where the data changes | 72,894 B | 0.42 s |
| `--slow` | moves block boundaries, tries more starting points, searches longer | 72,785 B | 13 s |
| `--god` | the same, searching until nothing is left to try or memory runs short | 72,771 B | 134 s |

The figures are for one 272 KB source file compressed with `gzip -6` (76,247 B)
on a Ryzen 9 5950X. They show the shape, not a promise: the gain and the time
both depend on the file and on what compressed it. `--god` can take hours on a
large file and uses more memory the longer it runs (175 MB here).

The pieces of `--slow` can be switched on separately: `--boundary-search`,
`--multi-start`, and `--search-budget N` (64 in `--slow`).

Splitting blocks is part of every row but `--fast`. A one-pass compressor such
as zlib ends a block when its buffer is full, not where the data changes;
unflate looks for those places and gives each piece its own Huffman code. On
the file above that finds nothing. On a file made of unlike parts it can be
most of the gain, and it costs time, so `--no-split` turns it off and
`--fast --split` adds it to the fast search:

| One 33 KB Java class file as it sits in a jar (18,216 B) | Size | Time |
| --- | ---: | ---: |
| `--fast` | 18,184 B | 0.03 s |
| `--fast --split` | 16,080 B | 0.12 s |
| `--no-split` | 18,123 B | 0.11 s |
| (default) | 16,037 B | 0.59 s |
| `--slow` | 16,026 B | 8.7 s |

After a compressor that chooses its own block boundaries there is less for it
to find: the same file from `zopfli --i50` (16,051 B) ends at 16,033 B with or
without it.

unflate is meant as the last step. After a strong compressor there is less
left, but usually something:

```sh
oxipng -o 2 photo.png && unflate photo.png
zopfli --i15 notes.txt && unflate notes.txt.gz
```

```
photo.png: 1474625 B -> 1473893 B (saved 732 B, png)
notes.txt.gz: 2881 B -> 2876 B (saved 5 B, gzip)
```

## Threads and memory

`-j N` sets the number of threads; the default is half the cores. Threads work
on different files, and spare ones help with the blocks of a file in progress.
The output is the same for every `-j`:

```sh
unflate -j1 image.png    # 14.6 s
unflate -j8 image.png    #  2.2 s, identical file
```

`--memory M` aims to keep the whole process near M MiB by starting less work at
once. It is not a hard limit: the memory a block needs is estimated before work
on it starts, one block is always worked on even if it alone needs more than M,
and files waiting their turn take some memory too. The default is half of the
memory available at start; `--memory 0` removes the limit.

## Other options

- `--min-dist-codes N` trades a few bits for compatibility. The default, 2,
  writes streams every decoder reads. 1 and 0 allow shorter forms that zlib
  (1.2.2 and later) reads but the ZIP unpacker in Windows Explorer can reject.
- `--allow-growth` writes the result even when it is not smaller in bytes
  (a stream can shrink by a few bits without the file losing a byte).
- `--no-zip-store` keeps every deflated ZIP entry deflated. By default an entry
  that is smaller without compression is stored, see
  [ZIP entries that do not compress](#zip-entries-that-do-not-compress);
  `--zip-store` says so explicitly, and the later of the two wins.
- `--discard-unsafe-chunks` lets a PNG rewrite drop unknown ancillary chunks
  that are marked unsafe to copy. Without it, a file whose image data would
  change is reported as an error and left untouched.
- `--` ends the options, for files whose names start with a dash. Options
  that take a value also accept `--name=value`, `-jN`, `-iIN` and `-oOUT`.
- `--version` prints the build's commit; `--help` lists every option,
  including the ones for research and diagnostics that are not described
  here.
