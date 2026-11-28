# PNTF

Lean 4 formalization of *Pythagoras Numbers of Ternary Forms* (the paper in `../paper/`). See
`../FORMALIZATION.md` for the statements, the build and audit commands, the trust base and the
correspondence with the paper.

- **Theorem 1.1** (`PNTF.py_eq`, the Blekherman–Dunbar–Sinn conjecture): `py(3, 2d) = d + 1` for
  every `d ≥ 2`. Fully proved: it depends on no `sorry` and on no axiom other than `propext`,
  `Classical.choice`, `Quot.sound`.
- **Theorem 1.2** (`PNTF.Fourfold.model_fourfold`): fully proved, with the same trust base. The
  textbook theorems of semialgebraic geometry it uses, among them the projection theorem, the
  dimension of unions, the fact that semialgebraic maps do not increase dimension, and
  semialgebraic Sard, are proved in `PNTF/RealAlgebraic/`.
- All eight textbook theorems of semialgebraic geometry are proved (Tarski–Seidenberg, dimension
  of unions, closures, images and of `closure S \ S`, Sard, choice, smooth charts).
- The library contains no `sorry` and no axiom. The Buchsbaum–Eisenbud structure theorem and the
  Eagon–Northcott bound, inputs of the paper's proof of Proposition 2.3, are not formalized: they
  are stated as propositions and taken as explicit hypotheses in `PNTF/BuchsbaumEisenbud.lean`,
  which neither main theorem uses (see `PNTF/External.lean`).
- Check: `lake build && lake env lean Audit.lean`.

## Building from the sources

The sources are about 1.3 MB; a built tree is about 9 GB, almost all of it Mathlib and compiled
`.olean` files, which are regenerated. With [elan](https://github.com/leanprover/elan) installed
(it reads the toolchain from `lean-toolchain`):

```
lake exe cache get   # download prebuilt Mathlib for the pinned revision (lake-manifest.json)
lake build           # build this project
lake env lean Audit.lean
```

Do not run `lake update`: it would move Mathlib away from the revision pinned in `lake-manifest.json`.

## Layout

| Path | Content |
|---|---|
| `PNTF/MainTheorem.lean` | Theorem 1.1 |
| `PNTF/FourfoldMain.lean` | Theorem 1.2 |
| `PNTF/Literature/` | the four results cited from the literature, one module each |
| `PNTF/RealAlgebraic/` | real algebraic geometry: Sturm–Tarski, Tarski–Seidenberg (`QE/`), local tools (smooth local sections, rank loci, injective maps), the good boundary chart, dimension theory and semialgebraic Sard |
| `PNTF/HilbertMiddle/` | an elementary proof of the two consequences of Proposition 2.3 used by the main proof (Remark 2.9 of the paper), without Buchsbaum–Eisenbud |
| `PNTF/TernaryGoodChart.lean` | boundary data from a counterexample (`PNTF.exists_boundaryData`) |
| `PNTF/External.lean` | index of the results from the literature and of the classical theorems of semialgebraic geometry, with their status (no declarations) |
| `PNTF/TernaryGoodSetDim.lean`, `PNTF/TernaryBoundarySelectionDim.lean`, `PNTF/BuchsbaumEisenbud.lean` | a second construction of the boundary data (dimension count) and the paper's proof of Proposition 2.3 (with Buchsbaum–Eisenbud and Eagon–Northcott as hypotheses); not used by Theorem 1.1 |
| `Audit.lean` | checks the trust base of both main theorems |

## Changes with respect to the paper's proof

The complete list is in `../FORMALIZATION.md`. The main ones:

- Hilbert's theorem on ternary quartics is not an input: the boundary argument is carried out for
  every `d ≥ 2`, and `py(3, 4) ≤ 3` is its case `d = 2`.
- Scheiderer's lower bound is replaced by an explicit witness `∑ q_i²`, `q_i` the products of `d`
  of `d + 1` real lines in general position.
- The two consequences of Proposition 2.3 used by the main proof are proved by restriction to a
  line and Gorenstein duality instead of the Buchsbaum–Eisenbud structure theorem.
- The generic boundary point of §2.1 is constructed from the projection theorem alone (a smooth
  graph chart of the main boundary, avoiding the thin part and the critical values), instead of
  semialgebraic dimension theory and Nash stratification.
