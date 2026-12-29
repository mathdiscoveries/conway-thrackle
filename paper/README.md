# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification and number emission for conway-thrackle (Draft 4). | Sections 2, 4, 7 | 11 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-27-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `01c574f25fd7af88c1640de87c31aef17f856236bf5439e30203b8d61c7c033d`; of this copy: `29d53d2ae564b902bc54c2a4f0d27a6eee02a580ca93cc7844946bb0b8f899ca`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `f6b5fbe3ae1a28e618a9076a7851b0608768215b4f5714981a3545f5d1b139d2`; of this copy: `6dd64fe14fead27238bcbce34130695eaa00384061f9c3ad73f78f78805e188b`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `b3f5cc0afa76cc67640d0332d79a3659dd86c1b9a896f13cdd58947e03bc0daf`; of this copy: `29d53d2ae564b902bc54c2a4f0d27a6eee02a580ca93cc7844946bb0b8f899ca`.
