# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact and numerical checks for the follower-load column paper. | Section 12 | 1 s |
| `paper/figures/make_fig_spectrum.py` | Eigenvalue branches of the n=3 witness at the extremal positions. | Section 12 | 3 s |
| `paper/figures/make_hero.py` | Wide page-1 hero: sandwich for the supremal load and the horizon bound. | Section 12 | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, mpmath, numpy, scipy.

These files belong to the edition 2026-12-31-v4 of the paper.
<!-- edition folder 2026-12-31-v6 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `bc467785da1f558dae76e06eacf4d33e3c2c8fc0d0b6cc36cf1bd720fc9e0134`; of this copy: `62351731a60c65d0de5c2c19b75d42cd457176e852a8084c87c7a66866b019a8`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
