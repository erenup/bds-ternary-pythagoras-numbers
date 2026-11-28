import PNTF.FourfoldDimension
import PNTF.FourfoldF8

/-!
# Theorem 4.1 and Theorem 1.2: `py(X) = 7` for the model four-fold

Theorem 4.1 (`isSumSqLen_seven`) follows from the boundary framework of §4.1
(`PNTF.exists_boundaryDataX`, proved here from `PNTF.exists_boundary_point` (`PNTF/FourfoldDimension.lean`,
which rests on four textbook theorems of semialgebraic geometry in `PNTF/External.lean`) and the
reduction `nonempty_boundaryDataX_of_point`) and F8 (`BoundaryDataX.elim`, `PNTF/FourfoldF8.lean`). Corollary 4.2 and
Theorem 1.2 follow from Theorem 4.1 and Proposition 4.3 (`PNTF.Fourfold.exists_not_isSumSqLen_six`,
`PNTF/FourfoldLower.lean`).

FORMALIZATION NOTE: Theorem 4.1 is stated here rather than in `PNTF/Fourfold.lean`, because its
proof uses `PNTF.exists_boundaryDataX`, whose statement
depends on the definitions of `PNTF/FourfoldBoundary.lean`, downstream of `PNTF/Fourfold.lean`.
-/

/-- The boundary data of §4.1 exist if `S₇ ≠ Σ_X`: a good boundary point
(`PNTF.exists_boundary_point`) and the reduction `PNTF.Fourfold.nonempty_boundaryDataX_of_point`. -/
theorem PNTF.exists_boundaryDataX
    (hbad : ∃ f ∈ PNTF.Fourfold.sosCone, ¬ PNTF.Fourfold.IsSumSqLen 7 f) :
    Nonempty PNTF.Fourfold.BoundaryDataX := by
  obtain ⟨r₀, h, h7, hbd, hint, hrank, hgen⟩ := PNTF.exists_boundary_point hbad
  exact PNTF.Fourfold.nonempty_boundaryDataX_of_point h7 h hbd hint hrank hgen

namespace PNTF.Fourfold

/-- **Theorem 4.1** (Theorem F): every sum of squares of elements of `R₁` is a sum of at most
seven squares. -/
theorem isSumSqLen_seven : ∀ f ∈ sosCone, IsSumSqLen 7 f := by
  by_contra h
  push Not at h
  obtain ⟨B⟩ := exists_boundaryDataX h
  exact B.elim

/-- **Corollary 4.2**: for the model four-fold, `py(X) = 7`. -/
theorem py_eq_seven : py = 7 :=
  py_eq_succ isSumSqLen_seven exists_not_isSumSqLen_six

/-- **Theorem 1.2** (model four-fold): every sum of squares of bilinear forms on `X` is a sum of at
most seven squares; in fact `py(X) = 7`. -/
theorem model_fourfold : (∀ f ∈ sosCone, IsSumSqLen 7 f) ∧ py = 7 :=
  ⟨isSumSqLen_seven, py_eq_seven⟩

end PNTF.Fourfold
