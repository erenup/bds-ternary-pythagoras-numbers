# Verification

The uniform theorem is proved in `paper/main.tex`, with the complete accepted plain-text proof preserved in
`verification/core/proofs/MAIN_PROOF.md`. The model four-fold extension is preserved in
`verification/core/proofs/EXTENSION_PROOF.md` and assembled in the paper's extension section.

The exact checkers are standard-library Python programs. The baseline and final checkers cover the uniform proof, the
extension checker covers the model four-fold package, and the lower-bound checker covers the four-point unique-Gram
argument and its two negative controls. Their recorded outputs are kept beside the checker sources.

Run both:

```sh
python3 -I verification/run.py
python3 -I -O verification/run.py
```

The runner fails closed if a checker source hash differs, a checker exits nonzero, its stdout differs from the recorded
output, the recorded output hash differs, or any expected file is missing. A temporary mutation of a checker or output
must therefore produce exit status 1.

## Source hashes

| copied source | SHA-256 |
|---|---|
| accepted uniform proof source | `0d022e7bf1eec5d82857d5bca54d5e050fdb125906b0b269929bed8e6391ded2` |
| accepted extension proof source | `416e641373d54a57af760980421fa1c068b32db052f9ffa1e81251ecc4e3b9ba` |
| accepted baseline checker source | `57319b4930352b2826ce3680594559f88e892727be457d3070b0affb1a2c8b54` |
| accepted final checker source | `0a3f8c6ed815f73c163694c3410e132c60681ac423a7b6627bb06d7e0b1da751` |
| accepted extension checker source | `5d9b3aabc934cd934bdcd04a3734d2e2317a349cecc7563483a5c5c8779b0479` |
| public baseline checker source | `c5b9e62788584b3c2fa8d47f67727ccd89fb0d4590438ecff01342a96c482d55` |
| public final checker source | `d6d3e249e6b39e7c4cde58424c8ef547a3b6acdd5d55f97fb90309642de50e47` |
| public extension checker source | `3abc46a7511f137951642ae03e4db8f00056d344d76931f057557c3987d2b316` |
| public lower-bound checker source | `e38965e3d3a3dfdc82f6781ae083ef59f0fcdb6811c958a32cd77c5e21b56c2c` |

## Recorded output hashes

| checker output | SHA-256 |
|---|---|
| `verification/core/checkers/baseline/out_I.txt` and `out_IO.txt` | `6600d6f10895ed043e3f134e781549a8ced3f823b1752d000ea0a66fe879e82d` |
| `verification/core/checkers/final/out_I.txt` and `out_IO.txt` | `e04dcdcb0e954784d06e2f7aa25597eac20e9113c60a38b0c5d0f26360b587d9` |
| `verification/core/checkers/extension/out_plain.txt` and `out_IO.txt` | `9187b825c8746c6dcbf19c6a8d4fb86483628e9a3f787f8f5b0733a7b732323d` |
| `verification/core/checkers/extension/lower_bound_out_I.txt` and `lower_bound_out_IO.txt` | `9a207ad892787066ca4b2fca178babd1316e46073bd4ac4c4881fc7332b2507a` |
