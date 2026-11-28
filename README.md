# png-squeeze-01-run-20261127

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/MARUGAMIII/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/MARUGAMIII/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

A lossless PNG minimiser for 1280x720 RGBA screenshots, entered on [make.fun](https://make.fun/bounty/png-squeeze-01-run-20261127).

## What it does

`node main.ts` reads each instance from `/input/<id>/image.png` and writes the smallest lossless PNG it can to `/output/<id>/image.png`, inside one 60-second run for the whole set of 8.

- **Forms**: every exact form that can hold the image — palette (colour type 3, in count, luminance and nearest-neighbour entry orders), grey / grey+alpha / RGB / RGBA, with a tRNS key when a single transparent value exists.
- **Filters**: fixed 0–4, minimum-sum, fewest-distinct-pairs, and per-row brute force against the real compressor, screened with zlib.
- **Deflate**: a zopfli-style optimal-parsing compressor written from scratch (hash-chain LZ77 with a Pareto frontier of matches, shortest-path parse, length-limited dynamic Huffman, block splitting), verified by re-inflating its own stream and falling back to zlib level 9 whenever that is smaller or the stream fails verification.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22, standard library only, no dependencies, no network. Deterministic: the same input always produces the same bytes.
