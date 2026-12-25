# unflate

unflate makes DEFLATE streams smaller. It's intended for use on PNG files, ZIP files, and similar formats. It isn't *guaranteed* to improve things, but in my real-world usage, it almost always does. No improvement at all is very rare. It also takes care to never write a larger file, which some tools unfortunately *don't* actually check as you'd want them to (looking at you, defluff!).

My motivation is the widespread use of old tools like [DeflOpt.exe](https://web.archive.org/web/20140209022101/www.walbeehm.com/download/) and [defluff](https://encode.su/threads/1214-defluff-a-deflate-huffman-optimizer), which used to have no real alternatives despite both of them sucking. In the AI era, there are now several better options, and unflate is among them.

Headline results:
 * almost always smaller output than running defluff and DeflOpt.exe repeatedly
 * way slower than either of them
 * much easier to use than either of them
 * has fewer bugs than they do (methinks that'd make a fun blog post)
 * works great even after using tools like [oxipng](https://github.com/oxipng/oxipng), ZopfliPNG, [ECT](https://github.com/fhanau/Efficient-Compression-Tool), [Turtledeflate](https://github.com/rwillenbacher/turtledeflate), ...

unflate is designed to Just Work™ by default without you needing to read any of its command-line flags documentation, while still being fully configurable if you do have a use-case that needs something specific. You can simply run `unflate *.png` and nothing bad will happen. If you want it to compress more, pass `--slow`. If you want it to go faster, pass `--fast` instead. If you're compressionmaxxing, pass `--god` and wait a while (this one can take *days* to complete and is massive overkill in most situations with *very* diminishing returns versus using `--slow`).

unflate makes reasonable attempts to preserve information it doesn't need to change. Unlike some tools, it doesn't surprise you by stripping "useless" metadata (any such options are opt-in only!). It always preserves the file modification time by default, like oxipng's non-default `-p` and DeflOpt.exe's non-default `/d`, and unlike them, *also* keeps the same file inode. Sounds like overkill? Not if you're the kind of person who keeps track of things with the `stat` command and actually reads the file's *birth* time, which is normally considered unimportant by other programs.

For the same reason, it doesn't write valid DEFLATE streams that Windows Explorer or older zlib (<1.2.2) can't decode. These cases are very small gains, but if your use-case doesn't care about those broken decoders, check the `--min-dist-codes` flag's documentation to save another byte or few.

There are some other tricky cases like that, too. *Be careful* if you try to use this on something that's only *technically* a ZIP file (Java's JAR files, Android's APK packages, MS Office's DOCX files, etc.). It'll probably work, but it might not, and something could go wrong in a way you can't easily detect (such as APK alignment, which is an Android performance feature — would you notice the app having slightly reduced performance?). The flag `--no-zip-store` exists for those tricky cases, but can't on its own magically solve all your issues, so you'll *need* to dig into the technical details yourself (or have an AI do it for you).

## How to build

Building unflate needs Zig 0.17.1, or *maybe* 0.17.0. Older versions definitely won't work.
```sh
zig build
./zig-out/bin/unflate image.png archive.gz library.jar
./zig-out/bin/unflate --fast image.png
./zig-out/bin/unflate < input.gz > output.gz
```

I have made no attempt to build or run this anywhere but my Arch Linux PC.

The rest of this document was written by OpenAI GPT AIs and Anthropic Claude AIs. Hate clankers and vibeslop and want artisanal human-only software? I *dare* you to outperform unflate. Do it, weenie — make something better than the humanslop unflate replaces.

## Usage

[USAGE.md](USAGE.md) is the user guide: every mode and the options that matter,
with examples and their output. Claude Fable 5.2 wrote it.

## Initial measurements

One sequential sample per stage on an AMD Ryzen 9 5950X running Linux.
The sweep uses gzip `-9 -n`, Zopfli with 1, 5, 15 and 30 iterations, and ECT levels 1–9.
All recompressors start from the gzip seed; baseline pipeline times include
creating that seed. Each unflate mode starts from the baseline independently;
its time is additional, and given twice: on one thread (`-j1`), like every
other time here, and with unflate's default thread count, 16 on this machine.
Both runs write the same bytes. Canterbury totals sum its eleven separately
compressed files. Sizes include the fixed 18-byte gzip envelope, with no
filename or timestamp. The compressor and legacy-tool figures are from
2026-10-16; the unflate figures were measured again on 2026-12-24 from the
same saved baselines.

The [evaluator](evaluate.py) generates the [complete results](evaluation-results.json),
including tool versions, CPU model, and each run's input, flags, size and time.
[Reproduction instructions](EVALUATION.md) cover downloads, custom inputs,
and compressor chains. Python is needed only for this evaluation tooling.

**Bold** marks the smallest size in each row; *italics* mark sizes larger than
that row's compressor baseline.

### enwik8

| Baseline | Gzip bytes | Pipeline s | +unflate bytes | Added s, 1 thread | Added s, 16 threads | +fast bytes | Added s, 1 thread | Added s, 16 threads |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| gzip -9 | 36,445,241 | 5.16 | **35,065,622** | 224.04 | 24.72 | 36,438,451 | 25.62 | 4.31 |
| Zopfli --i1 | 35,102,371 | 71.39 | **34,991,245** | 209.89 | 30.73 | 35,091,714 | 28.82 | 5.06 |
| Zopfli --i5 | 34,983,757 | 105.26 | **34,947,632** | 171.19 | 26.55 | 34,978,077 | 27.91 | 4.83 |
| Zopfli --i15 | 34,966,078 | 189.57 | **34,937,030** | 169.77 | 24.67 | 34,961,958 | 26.94 | 4.59 |
| Zopfli --i30 | 34,961,453 | 314.70 | **34,934,273** | 169.10 | 25.55 | 34,957,423 | 27.05 | 4.91 |
| ECT -1 | 36,445,241 | 8.44 | **35,065,622** | 223.62 | 24.90 | 36,438,451 | 25.58 | 4.43 |
| ECT -2 | 35,019,433 | 17.44 | **34,966,151** | 162.91 | 26.48 | 35,016,756 | 25.58 | 4.61 |
| ECT -3 | 35,014,536 | 18.48 | **34,956,889** | 177.39 | 26.26 | 35,011,758 | 25.79 | 4.61 |
| ECT -4 | 34,963,574 | 20.86 | **34,952,786** | 83.86 | 19.17 | 34,962,182 | 25.18 | 9.13 |
| ECT -5 | 34,942,789 | 25.04 | **34,938,766** | 85.75 | 24.51 | 34,942,030 | 24.31 | 8.50 |
| ECT -6 | 34,943,936 | 38.09 | **34,940,826** | 87.15 | 19.76 | 34,943,042 | 23.28 | 8.33 |
| ECT -7 | 34,942,341 | 49.68 | **34,939,773** | 86.50 | 19.99 | 34,941,480 | 23.30 | 8.47 |
| ECT -8 | 34,941,118 | 111.49 | **34,938,743** | 84.49 | 20.00 | 34,940,309 | 23.26 | 8.38 |
| ECT -9 | 34,937,774 | 157.90 | **34,935,434** | 85.83 | 19.95 | 34,936,957 | 23.66 | 8.28 |

### Turtledeflate on enwik8 (separate experiment)

Turtledeflate `--9`, followed by one default unflate run, produces:

| Baseline | Gzip bytes | +unflate bytes | Saved bytes | Added s |
| --- | ---: | ---: | ---: | ---: |
| Turtledeflate --9 | 34,932,504 | **34,927,428** | 5,076 | 163.12 |

The Turtledeflate input came from an earlier run using a 16-worker wrapper with
1,000,000-byte superblocks, taking about 22m51s wall time. Unflate was measured
separately on that saved output. Both files decode to the original enwik8 and
use the same fixed 18-byte gzip envelope. This experiment is outside
`evaluate.py` and `evaluation-results.json`; the evaluator does not reproduce it.

### Synthesized enwik8 (research result)

Our smallest verified enwik8 gzip so far is **34,872,561 bytes**: 54,867 bytes
below the Turtledeflate → unflate result above. It is assembled from a pool of
128,458 candidate blocks from 21,406 saved encoder and optimizer outputs:
Turtledeflate, Zopfli, ECT, libdeflate and 7-Zip on several block layouts, their
post-optimized forms, and 1 MB pieces searched again with unflate's extended
budgets (up to 65,536 extra steps; about 330 CPU-hours). A shortest path selects
blocks that join at matching decoded offsets, preserving their byte history. Two
mixers then recombine candidates below block level, one splicing runs of tokens
and one reparsing under each candidate's codebooks.

The file has 2,330 blocks. 23 of them use a distance code with a single 1-bit
codeword, which zlib 1.2.2 and later accept; unflate avoids these by default and
permits them with `--min-dist-codes 1`. GNU gzip 1.15 accepts the file, and it
decodes byte-for-byte to enwik8. This combines many compressor runs and lab
experiments; `evaluate.py` does not reproduce the synthesis.

### Canterbury totals

| Baseline | Gzip bytes | Pipeline s | +unflate bytes | Added s, 1 thread | Added s, 16 threads | +fast bytes | Added s, 1 thread | Added s, 16 threads |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| gzip -9 | 730,625 | 0.56 | **671,585** | 8.27 | 3.56 | 729,272 | 0.78 | 0.38 |
| Zopfli --i1 | 677,355 | 8.65 | **669,838** | 9.74 | 4.30 | 676,754 | 0.78 | 0.45 |
| Zopfli --i5 | 670,993 | 10.05 | **668,535** | 7.68 | 2.99 | 670,760 | 0.70 | 0.39 |
| Zopfli --i15 | 669,501 | 13.45 | **667,967** | 8.31 | 4.99 | 669,316 | 0.69 | 0.46 |
| Zopfli --i30 | 668,866 | 18.01 | **667,544** | 8.16 | 3.52 | 668,680 | 0.67 | 0.42 |
| ECT -1 | 727,922 | 0.67 | **671,756** | 8.66 | 3.28 | 726,482 | 0.79 | 0.36 |
| ECT -2 | 691,346 | 1.06 | **679,691** | 33.54 | 5.91 | 689,761 | 1.73 | 0.68 |
| ECT -3 | 690,407 | 1.21 | **679,514** | 33.31 | 5.96 | 689,255 | 1.66 | 0.64 |
| ECT -4 | 684,432 | 1.30 | **679,504** | 33.84 | 5.91 | 683,480 | 1.64 | 0.63 |
| ECT -5 | 680,566 | 1.65 | **678,876** | 30.94 | 5.48 | 679,948 | 1.50 | 0.55 |
| ECT -6 | 678,947 | 2.94 | **677,986** | 29.83 | 4.71 | 678,425 | 1.45 | 0.57 |
| ECT -7 | 677,216 | 3.30 | **676,118** | 29.64 | 4.55 | 676,610 | 1.43 | 0.56 |
| ECT -8 | 673,683 | 5.42 | **672,578** | 30.12 | 5.00 | 673,155 | 1.27 | 0.57 |
| ECT -9 | 673,213 | 7.89 | **672,147** | 30.60 | 4.94 | 672,705 | 1.25 | 0.57 |

### Original defluff and DeflOpt

Each tool starts independently from the same baseline as unflate. “Legacy best”
explores both original executables in every reachable ordering until no new
outputs remain, including equal-size and larger intermediates. It retains the
smallest result, including the baseline. Search time sums every legacy call,
including Wine startup for DeflOpt; verification and working copies are excluded.
Unflate uses one call; its added times are in the tables above. Individual legacy
call times and the winning chains are available in the JSON.

defluff can increase size: its Canterbury totals after ECT levels 3–9 exceed
their baselines, as the italicized results show.

Across these 168 baseline/file combinations, default unflate is strictly smaller
than the exhaustive legacy best every time. Fast mode is smaller in 166 and ties
in two. This is an observation on these inputs, not a guarantee for every stream.

enwik8

| Baseline | +defluff bytes | +DeflOpt bytes | Legacy best bytes | Search s | +unflate bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| gzip -9 | 36,444,728 | 36,444,655 | 36,444,593 | 34.93 | **35,065,622** |
| Zopfli --i1 | 35,095,848 | 35,096,040 | 35,095,823 | 48.69 | **34,991,245** |
| Zopfli --i5 | 34,981,096 | 34,981,203 | 34,981,081 | 31.51 | **34,947,632** |
| Zopfli --i15 | 34,964,329 | 34,964,430 | 34,964,315 | 31.27 | **34,937,030** |
| Zopfli --i30 | 34,959,728 | 34,959,829 | 34,959,715 | 37.44 | **34,934,273** |
| ECT -1 | 36,444,728 | 36,444,655 | 36,444,593 | 34.77 | **35,065,622** |
| ECT -2 | 35,018,694 | 35,018,854 | 35,018,673 | 31.27 | **34,966,151** |
| ECT -3 | 35,014,073 | 35,014,255 | 35,014,057 | 28.78 | **34,956,889** |
| ECT -4 | 34,963,280 | 34,963,471 | 34,963,279 | 14.34 | **34,952,786** |
| ECT -5 | 34,942,735 | 34,942,772 | 34,942,733 | 17.02 | **34,938,766** |
| ECT -6 | 34,943,917 | 34,943,923 | 34,943,915 | 14.10 | **34,940,826** |
| ECT -7 | 34,942,320 | 34,942,326 | 34,942,318 | 14.12 | **34,939,773** |
| ECT -8 | 34,941,088 | 34,941,106 | 34,941,083 | 16.88 | **34,938,743** |
| ECT -9 | 34,937,743 | 34,937,762 | 34,937,737 | 19.62 | **34,935,434** |

Canterbury totals

| Baseline | +defluff bytes | +DeflOpt bytes | Legacy best bytes | Search s | +unflate bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| gzip -9 | 730,165 | 729,989 | 729,970 | 6.44 | **671,585** |
| Zopfli --i1 | 677,111 | 677,107 | 677,097 | 4.66 | **669,838** |
| Zopfli --i5 | 670,965 | 670,954 | 670,952 | 4.44 | **668,535** |
| Zopfli --i15 | 669,465 | 669,456 | 669,451 | 4.80 | **667,967** |
| Zopfli --i30 | 668,828 | 668,819 | 668,816 | 4.75 | **667,544** |
| ECT -1 | 727,446 | 727,269 | 727,245 | 6.57 | **671,756** |
| ECT -2 | 691,138 | 691,253 | 691,118 | 7.21 | **679,691** |
| ECT -3 | *690,567* | 690,360 | 690,357 | 4.92 | **679,514** |
| ECT -4 | *684,682* | 684,411 | 684,405 | 3.95 | **679,504** |
| ECT -5 | *680,925* | 680,553 | 680,553 | 3.67 | **678,876** |
| ECT -6 | *679,252* | 678,941 | 678,941 | 3.46 | **677,986** |
| ECT -7 | *677,401* | 677,165 | 677,165 | 4.63 | **676,118** |
| ECT -8 | *673,736* | 673,622 | 673,622 | 4.29 | **672,578** |
| ECT -9 | *673,244* | 673,138 | 673,138 | 4.81 | **672,147** |
