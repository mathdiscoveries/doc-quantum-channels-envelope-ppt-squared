# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib exact rational and empirical verifier for DOC PPT-squared criteria. | Section 4 | 3 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.15.
The Python import scan found no third-party imports.

## Copies with changes

Programs supplied with changes:

- `compute.py`: a copy; the description of the sampling names its last step, a rescaling of B and C; no line of code differs. SHA-256 of the original: `3542bf11df361ecb1301fc5b0b14863d0bfdc39e11ccb9df3621342f867f4675`; of this copy: `0b783bdd47b74d3abadcfb11474d01f78ddc14bfdb7680c8261cc4e9335d124a`.

These files belong to the edition 2026-12-28-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `3ffbacd29c17ed6f1cf7bff7df39ebb9edce31532acdc43f40df9539e88e36fb`; of this copy: `03fe9d64f4d749ab074e5db23bfee33c676084d1825ae973ad85b8f2369c4dc5`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
