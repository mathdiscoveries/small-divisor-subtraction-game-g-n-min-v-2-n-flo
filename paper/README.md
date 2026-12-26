# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computations for the small-divisor subtraction game. | Sections 1, 4, 6 | 4 s |
| `paper/figures/make_discovery_architecture.py` | Discovery and proof architecture of the small-divisor game result. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Hero figure: Sprague-Grundy values of the small-divisor game for r = 2. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-17-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7135dc806a2b4a4e42001e107548030917f2f75aa066c06164380fcf6bddcf0d`; of this copy: `bac8a293b61c4b63ac65f549491055f5de70e301e0ca873285dbfd0552e91200`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `bda7676bbe43d1ccdd6b6627e655f58838c33075c968c3b869b0c6642070d46c`; of this copy: `6a9017265ab3ce40d5604a5a45cbcb8289c502727bebeaac2df77744ee1c31d8`.
