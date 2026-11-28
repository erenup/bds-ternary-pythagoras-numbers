import PNTF.Literature.ScheidererLowerBound
import PNTF.Literature.BuchsbaumEisenbud
import PNTF.Literature.EagonNorthcott
import PNTF.RealAlgebraic.TarskiSeidenberg
import PNTF.RealAlgebraic.Dimension
import PNTF.RealAlgebraic.Sard
import PNTF.RealAlgebraic.Choice
import PNTF.RealAlgebraic.SmoothChart

/-!
# Results from the literature and classical theorems: index

This module contains no declarations. It only imports the modules in which the classical results
cited by the paper are stated, one module per result (or per group of results). Shared definitions
live outside these modules (`PNTF/Forms.lean`, `PNTF/Semialgebraic.lean`, `PNTF/BEData.lean`).

**The library contains no `sorry` and no axiom** (`Audit.lean` checks this for every declaration of
the project). All eight textbook theorems of semialgebraic geometry below are proved. The two
commutative-algebra results from the literature (Buchsbaum–Eisenbud, Eagon–Northcott) are not
formalized: they are stated as propositions and taken as explicit hypotheses by the paper's
proof of Proposition 2.3 (`PNTF/BuchsbaumEisenbud.lean`). Neither Theorem 1.1
(`PNTF.py_eq`) nor Theorem 1.2 (`PNTF.Fourfold.model_fourfold`) uses them.

Four results from the literature, each in its own module (`PNTF/Literature/`):

| Lean name | Content | Status |
|---|---|---|
| `hilbert_ternary_quartic` | `py(3, 4) ≤ 3` (Hilbert 1888) | proved: the case `d = 2` of the main argument (`HilbertQuartic.lean`, downstream of `MainTheorem`, not imported here) |
| `scheiderer_lower_bound` | `py(3, 2d) ≥ d + 1` (Scheiderer [3]) | proved: a line-arrangement witness (`ScheidererLowerBound.lean`) |
| `BuchsbaumEisenbudStatement` | Buchsbaum–Eisenbud structure theorem [2] | not formalized: a proposition, taken as a hypothesis by `DT_nonneg_via_BE`, `hasCommonComplexZero_via_BE` (`BuchsbaumEisenbud.lean`); the main theorems use only the two consequences of Proposition 2.3 proved elementarily in `PNTF/HilbertMiddle/` (Remark 2.9 of the paper) |
| `EagonNorthcottStatement` | common zero of maximal minors (Eagon–Northcott) | not formalized: a proposition, taken as a hypothesis by `hasCommonComplexZero_via_BE` (`EagonNorthcott.lean`); not used by the main theorems |

Eight textbook theorems of semialgebraic geometry (namespace `PNTF.Semialgebraic`), grouped by
topic in `PNTF/RealAlgebraic/`:

| Lean name | Content | Status |
|---|---|---|
| `isSemialgebraic_image_fst` | Tarski–Seidenberg [BCR, Thm. 2.2.1] | proved from Sturm–Tarski (`TarskiSeidenberg.lean`, `QE/`, `SturmTarski.lean`) |
| `dim_union`, `dim_closure` | dimension of unions and closures [BCR, §2.8] | proved (`Dimension.lean`, `DimUnionClosure.lean`); `dim_union` is used by Theorem 1.2 |
| `dim_image_le` | semialgebraic maps do not increase dimension [BCR, Thm. 2.8.8] | proved with smooth local sections and the inverse function theorem (`Dimension.lean`, `DimImage.lean`, `LocalSection.lean`, `InjectiveRank.lean`); used by Theorem 1.2 |
| `dim_closure_diff_lt` | `dim (closure S \ S) < dim S` [BCR, §2.8] | proved by straightening a smooth section and Baire (`Dimension.lean`, `FrontierDim.lean`); not used by the main theorems |
| `dim_image_finrank_range_le` | semialgebraic Sard [BCR, Thm. 9.6.2] | proved with smooth local sections (`Sard.lean`, `LocalSection.lean`, `RankLocus.lean`); used by Theorem 1.2 |
| `exists_isSemialgebraicOn_section` | semialgebraic choice [BCR, §2.4] | proved: semialgebraic sets are projections of closed ones, then minimal-norm points and the compact-fibre case (`Choice.lean`, `ClosedProj.lean`, `CompactSection.lean`); not used by the main theorems |
| `exists_smooth_chart_with_section` | smooth chart with a smooth section [BCR, §9.1] | proved from smooth local sections and `dim_closure_diff_lt` (`SmoothChart.lean`, `SmoothChartProof.lean`); not used by the main theorems (replaced by `GoodChart.lean`) |

References: [1] G. Blekherman, A. Dunbar, R. Sinn, *Pythagoras numbers for ternary forms*,
arXiv:2410.17123. [2] D. A. Buchsbaum, D. Eisenbud, *Algebra structures for finite free resolutions,
and some structure theorems for ideals of codimension 3*, Amer. J. Math. 99 (1977).
[3] C. Scheiderer, *Sum of squares length of real forms*, Math. Z. 286 (2017).
[BCR] J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer 1998.
-/
