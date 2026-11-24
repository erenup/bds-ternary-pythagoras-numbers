**FINAL verdict on v3: ACCEPT WITH MINOR CORRECTIONS.** v3 fixes my v2 items 2–5 fully. Item 6 is fixed apart from a new false status line. Item 1, the (B2) segment argument, is not fixed. One unrequested edit also breaks a definition. No statement or proof step of Theorem 4 changed, so the mathematics stands as in the accepted v1 plus the v2 clarifications.

Three text corrections are needed:
- **Dangling U (introduced by v3).** (B1) now defines `H := span(h_k)` instead of `U`, which nobody asked for. §1 (line 110: "U J_d = (J²)_{2d}") and §6 (lines 239, 254, 259: "U … as in §1", "U ⊂ J_d has no common zero (B1)") still use `U`, which is now undefined there. Revert line 70 to `U := span(h_k)`. The clash I flagged was only the BDS-local "U ⊂ M", which v3 correctly renamed to 𝒰.
- **(B2) segment sentence.** v3 dropped v2's correct (if compressed) conclusion that near generic p, im Φ_d is the closed side of M. In its place it says "the inward segment on the closed side of M remains in im Φ_d near p; applying the local-minimum inequality along that segment gives Q + εR ⪰ 0". That does not follow:
  - It argues the wrong direction (closed side ⊂ im Φ_d). What is needed is that every g ∈ im Φ_d near p is separated from q by M.
  - The second-order condition comes from the curve t ↦ Φ_d(h+ta), not from a segment.
  - The cl(B) ∩ M dimension count is now left unused.

  Suggested replacement:
  > Since `im Phi_d` is closed (`Phi_d` is proper) and `p` lies outside `cl(B)`, near `p` the set `im Phi_d` equals `cl(int im Phi_d)`, the closed side of the hypersurface `M`; the point `q = p + epsilon f` of BDS Prop. 3.1 lies on the open side. For `g in im Phi_d` near `p` the segment `[q,g]` meets `M` at some `g' in mathcal U` with `||q-g'|| <= ||q-g||`, so `p` minimizes `||q-g||` over `im Phi_d` near `p`. The second-order term of `||q - Phi_d(h+ta)||^2` is `4Q(a) + epsilon R(a)`, hence `Q + epsilon R >= 0` for all sufficiently small `epsilon > 0`.

  The other parts of item 1 are done: Q and R are defined, 𝒰 and B are renamed, closedness is stated, and Qv = 0 is explicit.
- **Status line.** It says "v2 was accepted by both referees". The referees accepted v1 (`7f5f789b…`), so change it to v1.

## Hashes
- `sha256sum -c SHA256SUMS` passes for both the v3 and v2 packages, before and after; neither was modified.

| file | sha256 |
|---|---|
| PYG_MAIN_v3.md | `c4b8da8d6f5f411681f00824b6c33e358f9dea0e33ec59dd8c61620c2f8b2135` |
| check_pyg_v3.py | `0a3f8c6ed815f73c163694c3410e132c60681ac423a7b6627bb06d7e0b1da751` |
| V3_NOTE.md | `56bfacc6e4ade5d2cefa8b83a47e67ebfed8f456b1fe84ba39a591f2ea46246e` |
| v3 output, `-I` and `-I -O` | `772630117a7211438a0a9365527b317529936af280f740376a53810401603f8e` (matches V3_NOTE and the hash written into §9) |

- **Provenance gap (does not affect this audit).** V3_NOTE gives "prior package v2" hashes `f10569dd…` and `198fddae…`. These do not match the frozen v2 (`0e5ba302…` / `00b5726d…`), and I could not find those files. I diffed against the frozen v2, and that diff contains only the changes listed below.

## Item status (v2 → v3: 104 diff lines)

| item | status |
|---|---|
| 1. (B2) | **PARTIAL**: segment sentence wrong, see above |
| 2. [T1] | **FIXED**: four matched pairs. For each g, the ternary rows transported by adj(g) give exact inertia (3,9,0) and violate the bound; their binary twins give (1,11,0) and satisfy it |
| 3. [A] | **FIXED**: wording corrected and the tautological test removed. "Gaussian-rational" is technically true but misleading, since the example's C is real and integer (cosmetic) |
| 4. Theorem 2 sharpness | **FIXED**: stated in Remark 7.3 and §9, plus a check confirming that no generic [IDX] instance reaches either final bound |
| 5. Probe provenance | **FIXED** |
| 6. Leftovers | **FIXED** except the new false status line (version placeholder, checker name, in-file hashes and docstring all done). Revision-note item 2 still says "U subset M" (cosmetic) |

Anything else changed?
- **Proof:** only the U → H rename in (B1). It was not requested and causes the dangling reference.
- **Checker:** a re-added v1 point-sum block, labelled "LEGACY" and kept out of the [T1] evidence. It was not requested but is harmless.

## Runs
Run from the review copy. `python3 -I` and `python3 -I -O` both give **140 checks, 0 failed**, exit 0, byte-identical output. Compared with v2, the only removed lines are the two old [A] checks. The added lines are:
- 1 merged [A] check;
- 4 NC and 4 T1 matched-pair checks, plus 1 pair summary;
- 1 LEGACY check;
- 1 Theorem 2 non-sharpness check.

## Mutants

| mutant | result |
|---|---|
| **M1**: random-family weights ternary | **passes** |
| **M1b**: random-family pencil weights + c·l₃^k | **passes** |
| M1t: binary twins left unstripped | 4 FAIL |
| M1all: random family and twins both ternary | 4 FAIL |
| M1nc: ternary controls stripped to binary | 4 FAIL |
| M1w: transported by g instead of adj(g) | 7 FAIL |
| M1t2: twins with x3-coefficient 1 | passes (inertia stays (1,11,0)) |
| M2: [T1] bound lowered to s−1 | FAIL |
| M4: Theorem 2 bound lowered by n₊ | passes (non-sharpness is disclosed) |
| M7: wrong [A] factor | FAIL |
| M8: inertia sign swap | 12 FAIL |

M1 and M1b cannot fail on v3, contrary to your expectation. They mutate only the random pencil family, which v3 left unchanged, and that family does not detect ternary weights at all (0 violations in 1200 exact instances, from my v2 audit). The new matched pairs are what detect ternary weights: any mutant that gives the twins their ternary rows fails (M1t, M1all).

So v3's sentence "thus a ternary-weight mutant fails" is true for the twins but not for the random family. Optionally reword it: "a ternary mutant of the binary twins fails; the random pencil family checks only the bound and that it is attained (9 of 24)". M1t2 passing shows that small ternary perturbations need not violate the bound. That is expected and no defect.

This is the v3 delta report. Files are in the referee's scratch directory:
- `check_pyg_v3.py` (copy)
- `out_I.txt`, `out_IO.txt`
- `mutate_v3.py` (`c38c894c…`)
- `mutants_summary.txt` (`ced398e9…`)
- `mutants/` (11 mutants with their outputs)

---
## FINAL verdict on the fourth version (PYG_MAIN_v4.md fd470440, check_pyg_v4.py 0a3f8c6e = v3): ACCEPT
- The fourth version contains exactly three text fixes: the U definition is reverted, the (B2) paragraph is replaced, and the status line is corrected.
- The checker is unchanged: 140 checks, 0 failed.
- Caveat: the auditor wrote the new (B2) paragraph, so that paragraph still needs one independent check.
