import PNTF.RealAlgebraic.QE.Projection

/-!
# Tarski–Seidenberg: projections of semialgebraic sets are semialgebraic

The projection theorem `PNTF.Semialgebraic.isSemialgebraic_image_fst` [BCR, Thm. 2.2.1]. It is
proved in `PNTF/RealAlgebraic/QE/` by elimination of one variable at a time, from the Sturm–Tarski
theorem (`PNTF/RealAlgebraic/SturmTarski.lean`). Its consequences (images under polynomial maps,
interior, closure) are in `PNTF/SemialgebraicTS.lean`.
-/

noncomputable section

namespace PNTF.Semialgebraic

variable {n m : ℕ}

/-- **Tarski–Seidenberg**: the projection of a semialgebraic relation is semialgebraic.
[BCR, Thm. 2.2.1]. -/
theorem isSemialgebraic_image_fst {R : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    (hR : IsSemialgebraicRel R) : IsSemialgebraic (Prod.fst '' R) :=
  isSemialgebraic_image_fst_of_sturmTarski hR

end PNTF.Semialgebraic
