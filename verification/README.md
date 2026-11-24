# Exact verification

`run.py` is the single entry point. It runs four standard-library exact checkers twice, once with `python3 -I` and once with `python3 -I -O`; it checks each checker-source hash, exit status, stderr, byte-for-byte stdout, and recorded-output hash.

The uniform proof uses `BASELINE_CHECKER.py` and `FINAL_CHECKER.py`; the extension uses `EXTENSION_CHECKER.py`; the four-point lower bound uses `lower_bound.py`. The lower-bound checker has items [LB], [NC3] (three points), and [NCX] (four points with a common x). All checkers are assertion-free and fail closed.

The scrubbed public proof and checker copies retain the accepted mathematics and exact logic. The proof-copy regeneration
script used this substitution list: private proof-package suffixes were removed; the companion-source label became `[EXT]`;
private proof and checker paths became `MAIN_PROOF.md`, `EXTENSION_PROOF.md`, `BASELINE_CHECKER.py`, `FINAL_CHECKER.py`,
and `EXTENSION_CHECKER.py`; screening-script paths became the neutral phrase "the screening scripts"; and the two
source-only status headers became neutral public descriptions. No theorem, proof step, numerical value, section, or
revision-note item was removed. The historical open statement in `EXTENSION_PROOF.md` is explicitly marked as settled by
the uniform proof. Re-recorded outputs are byte-identical to the prior outputs for the unchanged mathematical checkers
after their label substitutions.

## Source-to-public hashes

| public file | public SHA-256 | accepted source | source SHA-256 |
|---|---|---|---|
| `core/proofs/MAIN_PROOF.md` | `57f8c874b9adcd7effd81fa64c8097b9135255bd31dd3e6a8d24972f5f87ce19` | accepted uniform proof | `0d022e7bf1eec5d82857d5bca54d5e050fdb125906b0b269929bed8e6391ded2` |
| `core/proofs/EXTENSION_PROOF.md` | `067abefbff2cdb8accc0df79f76e61cc6db1f88f2d51b012f2d200ca74ca5107` | accepted extension proof | `416e641373d54a57af760980421fa1c068b32db052f9ffa1e81251ecc4e3b9ba` |
| `core/checkers/baseline/BASELINE_CHECKER.py` | `c5b9e62788584b3c2fa8d47f67727ccd89fb0d4590438ecff01342a96c482d55` | accepted baseline checker | `57319b4930352b2826ce3680594559f88e892727be457d3070b0affb1a2c8b54` |
| `core/checkers/final/FINAL_CHECKER.py` | `d6d3e249e6b39e7c4cde58424c8ef547a3b6acdd5d55f97fb90309642de50e47` | accepted final checker | `0a3f8c6ed815f73c163694c3410e132c60681ac423a7b6627bb06d7e0b1da751` |
| `core/checkers/extension/EXTENSION_CHECKER.py` | `3abc46a7511f137951642ae03e4db8f00056d344d76931f057557c3987d2b316` | accepted extension checker | `5d9b3aabc934cd934bdcd04a3734d2e2317a349cecc7563483a5c5c8779b0479` |
| `core/checkers/extension/lower_bound.py` | `e38965e3d3a3dfdc82f6781ae083ef59f0fcdb6811c958a32cd77c5e21b56c2c` | repository-owned checker | — |

## Recorded output hashes

| checker output | SHA-256 |
|---|---|
| `baseline/out_I.txt`, `out_IO.txt` | `6600d6f10895ed043e3f134e781549a8ced3f823b1752d000ea0a66fe879e82d` |
| `final/out_I.txt`, `out_IO.txt` | `e04dcdcb0e954784d06e2f7aa25597eac20e9113c60a38b0c5d0f26360b587d9` |
| `extension/out_plain.txt`, `out_IO.txt` | `9187b825c8746c6dcbf19c6a8d4fb86483628e9a3f787f8f5b0733a7b732323d` |
| `extension/lower_bound_out_I.txt`, `lower_bound_out_IO.txt` | `9a207ad892787066ca4b2fca178babd1316e46073bd4ac4c4881fc7332b2507a` |

The written proofs, quoted theorems, and the geometric arguments are not replaced by machine output.
