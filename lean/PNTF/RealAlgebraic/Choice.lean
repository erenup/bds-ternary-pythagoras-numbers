import PNTF.RealAlgebraic.ClosedProj

/-!
# Semialgebraic choice

A semialgebraic relation with nonempty fibres has a semialgebraic section ([BCR, §2.4]). Proved in
`PNTF/RealAlgebraic/ClosedProj.lean` from the compact-fibre case
(`PNTF/RealAlgebraic/CompactSection.lean`): lift the relation to one with closed fibres and keep
the points of minimal norm. The main theorems only use the compact-fibre case.

References: [BCR] J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer 1998.
-/

noncomputable section

namespace PNTF.Semialgebraic

open scoped ContDiff

variable {n m : ℕ}

/-- **Semialgebraic choice**: a semialgebraic relation with nonempty fibres over a
semialgebraic `X` has a semialgebraic section over `X` (no continuity); a consequence of cylindrical decomposition, see [BCR]. -/
theorem exists_isSemialgebraicOn_section {X : Set (Fin n → ℝ)}
    {R : Set ((Fin n → ℝ) × (Fin m → ℝ))} (hX : IsSemialgebraic X) (hR : IsSemialgebraicRel R)
    (hne : ∀ x ∈ X, ∃ y, (x, y) ∈ R) :
    ∃ s : (Fin n → ℝ) → (Fin m → ℝ), IsSemialgebraicOn s X ∧ ∀ x ∈ X, (x, s x) ∈ R :=
  exists_isSemialgebraicOn_section_of_rel hX hR hne

end PNTF.Semialgebraic
