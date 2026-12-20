# unflate

unflate reduces the size of existing PNG, gzip and ZIP files. It optimizes
DEFLATE codebooks and searches for alternative LZ77 parses while preserving
decoded content and container metadata. It can improve streams produced by
other compressors, and never increases the input file's byte size.

GPT-6 Astra wrote that paragraph. It's accurate, though. And, yes, the code was
written by AIs. I did attempt to make it not a total disaster, though, and you
won't get these results from a lazy oneshot prompt. Code is cheap. Show me the tests. :^)

My motivation is the widespread use of old tools like [DeflOpt.exe](https://web.archive.org/web/20140209022101/www.walbeehm.com/download/) and [defluff](https://encode.su/threads/1214-defluff-a-deflate-huffman-optimizer), which used to have no real alternatives despite both of them sucking. In the AI era, there are now several better options, and unflate is among them.

Headline results:
 * almost always smaller output than running defluff and DeflOpt.exe repeatedly
 * way slower than either of them
 * has fewer bugs than they do (methinks that'd make a fun blog post)
 * works great even after using things like [oxipng](https://github.com/oxipng/oxipng), zopfli, [ECT](https://github.com/fhanau/Efficient-Compression-Tool), [Turtledeflate](https://github.com/rwillenbacher/turtledeflate)
 * doesn't strip metadata, keeps file mtimes, even keeps the same inode :)

Building it needs Zig 0.17.1, or *maybe* 0.17.0. Older versions definitely won't work.
```sh
zig build
./zig-out/bin/unflate image.png archive.gz library.jar
./zig-out/bin/unflate --fast image.png
./zig-out/bin/unflate < input.gz > output.gz
```

I have made no attempt to build or run this anywhere but my Arch Linux PC.

Alright, that's the end of the human touch for now. The rest of this was written by GPT-6 Astra.

## Usage

[USAGE.md](USAGE.md) is the user guide: every mode and the options that matter,
with examples and their output. Claude Fable 5.2 wrote it.

## Initial measurements

One sequential sample per stage on an AMD Ryzen 9 5950X running Linux.
The sweep uses gzip `-9 -n`, Zopfli with 1, 5, 15 and 30 iterations, and ECT levels 1–9.
All recompressors start from the gzip seed; baseline pipeline times include
creating that seed. Each unflate mode starts from the baseline independently;
its time is additional. Canterbury totals sum its eleven separately compressed
files. Sizes include the fixed 18-byte gzip envelope, with no filename or timestamp.
The compressor and legacy-tool figures are from 2026-10-16; the unflate figures
were measured again on 2026-12-02 from the same saved baselines.

The [evaluator](evaluate.py) generates the [complete results](evaluation-results.json),
including tool versions, CPU model, and each run's input, flags, size and time.
[Reproduction instructions](EVALUATION.md) cover downloads, custom inputs,
and compressor chains. Python is needed only for this evaluation tooling.

**Bold** marks the smallest size in each row; *italics* mark sizes larger than
that row's compressor baseline.

### enwik8

| Baseline | Gzip bytes | Pipeline s | +unflate bytes | Added s | +fast bytes | Added s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| gzip -9 | 36,445,241 | 5.16 | **35,071,629** | 230.10 | 36,438,451 | 31.33 |
| Zopfli --i1 | 35,102,371 | 71.39 | **34,991,444** | 227.99 | 35,091,714 | 36.24 |
| Zopfli --i5 | 34,983,757 | 105.26 | **34,947,895** | 182.33 | 34,978,077 | 34.86 |
| Zopfli --i15 | 34,966,078 | 189.57 | **34,937,278** | 180.60 | 34,961,958 | 33.80 |
| Zopfli --i30 | 34,961,453 | 314.70 | **34,934,546** | 180.75 | 34,957,423 | 34.03 |
| ECT -1 | 36,445,241 | 8.44 | **35,071,629** | 230.00 | 36,438,451 | 31.32 |
| ECT -2 | 35,019,433 | 17.44 | **34,966,755** | 166.89 | 35,016,756 | 28.68 |
| ECT -3 | 35,014,536 | 18.48 | **34,956,938** | 187.18 | 35,011,758 | 31.08 |
| ECT -4 | 34,963,574 | 20.86 | **34,952,834** | 82.17 | 34,962,182 | 30.18 |
| ECT -5 | 34,942,789 | 25.04 | **34,938,804** | 78.75 | 34,942,030 | 29.08 |
| ECT -6 | 34,943,936 | 38.09 | **34,940,876** | 88.77 | 34,943,042 | 28.62 |
| ECT -7 | 34,942,341 | 49.68 | **34,939,823** | 88.01 | 34,941,480 | 28.67 |
| ECT -8 | 34,941,118 | 111.49 | **34,938,772** | 85.97 | 34,940,309 | 28.77 |
| ECT -9 | 34,937,774 | 157.90 | **34,935,456** | 88.39 | 34,936,957 | 29.46 |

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

| Baseline | Gzip bytes | Pipeline s | +unflate bytes | Added s | +fast bytes | Added s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| gzip -9 | 730,625 | 0.56 | **672,471** | 8.56 | 729,272 | 1.22 |
| Zopfli --i1 | 677,355 | 8.65 | **670,004** | 10.79 | 676,814 | 1.40 |
| Zopfli --i5 | 670,993 | 10.05 | **668,589** | 8.93 | 670,760 | 1.22 |
| Zopfli --i15 | 669,501 | 13.45 | **667,967** | 10.08 | 669,316 | 1.24 |
| Zopfli --i30 | 668,866 | 18.01 | **667,544** | 9.82 | 668,680 | 1.17 |
| ECT -1 | 727,922 | 0.67 | **672,773** | 8.97 | 726,482 | 1.26 |
| ECT -2 | 691,346 | 1.06 | **679,907** | 46.08 | 689,790 | 4.49 |
| ECT -3 | 690,407 | 1.21 | **679,609** | 46.24 | 689,256 | 4.45 |
| ECT -4 | 684,432 | 1.30 | **679,572** | 47.09 | 683,480 | 4.45 |
| ECT -5 | 680,566 | 1.65 | **678,933** | 43.12 | 679,948 | 4.04 |
| ECT -6 | 678,947 | 2.94 | **677,986** | 42.07 | 678,425 | 3.81 |
| ECT -7 | 677,216 | 3.30 | **676,118** | 41.79 | 676,610 | 3.77 |
| ECT -8 | 673,683 | 5.42 | **672,578** | 41.86 | 673,155 | 3.17 |
| ECT -9 | 673,213 | 7.89 | **672,147** | 42.18 | 672,705 | 3.11 |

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
| gzip -9 | 36,444,728 | 36,444,655 | 36,444,593 | 34.93 | **35,071,629** |
| Zopfli --i1 | 35,095,848 | 35,096,040 | 35,095,823 | 48.69 | **34,991,444** |
| Zopfli --i5 | 34,981,096 | 34,981,203 | 34,981,081 | 31.51 | **34,947,895** |
| Zopfli --i15 | 34,964,329 | 34,964,430 | 34,964,315 | 31.27 | **34,937,278** |
| Zopfli --i30 | 34,959,728 | 34,959,829 | 34,959,715 | 37.44 | **34,934,546** |
| ECT -1 | 36,444,728 | 36,444,655 | 36,444,593 | 34.77 | **35,071,629** |
| ECT -2 | 35,018,694 | 35,018,854 | 35,018,673 | 31.27 | **34,966,755** |
| ECT -3 | 35,014,073 | 35,014,255 | 35,014,057 | 28.78 | **34,956,938** |
| ECT -4 | 34,963,280 | 34,963,471 | 34,963,279 | 14.34 | **34,952,834** |
| ECT -5 | 34,942,735 | 34,942,772 | 34,942,733 | 17.02 | **34,938,804** |
| ECT -6 | 34,943,917 | 34,943,923 | 34,943,915 | 14.10 | **34,940,876** |
| ECT -7 | 34,942,320 | 34,942,326 | 34,942,318 | 14.12 | **34,939,823** |
| ECT -8 | 34,941,088 | 34,941,106 | 34,941,083 | 16.88 | **34,938,772** |
| ECT -9 | 34,937,743 | 34,937,762 | 34,937,737 | 19.62 | **34,935,456** |

Canterbury totals

| Baseline | +defluff bytes | +DeflOpt bytes | Legacy best bytes | Search s | +unflate bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| gzip -9 | 730,165 | 729,989 | 729,970 | 6.44 | **672,471** |
| Zopfli --i1 | 677,111 | 677,107 | 677,097 | 4.66 | **670,004** |
| Zopfli --i5 | 670,965 | 670,954 | 670,952 | 4.44 | **668,589** |
| Zopfli --i15 | 669,465 | 669,456 | 669,451 | 4.80 | **667,967** |
| Zopfli --i30 | 668,828 | 668,819 | 668,816 | 4.75 | **667,544** |
| ECT -1 | 727,446 | 727,269 | 727,245 | 6.57 | **672,773** |
| ECT -2 | 691,138 | 691,253 | 691,118 | 7.21 | **679,907** |
| ECT -3 | *690,567* | 690,360 | 690,357 | 4.92 | **679,609** |
| ECT -4 | *684,682* | 684,411 | 684,405 | 3.95 | **679,572** |
| ECT -5 | *680,925* | 680,553 | 680,553 | 3.67 | **678,933** |
| ECT -6 | *679,252* | 678,941 | 678,941 | 3.46 | **677,986** |
| ECT -7 | *677,401* | 677,165 | 677,165 | 4.63 | **676,118** |
| ECT -8 | *673,736* | 673,622 | 673,622 | 4.29 | **672,578** |
| ECT -9 | *673,244* | 673,138 | 673,138 | 4.81 | **672,147** |
