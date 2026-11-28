import PNTF.RealAlgebraic.SmoothChartProof

/-!
# A smooth top-dimensional chart with a smooth section

Local consequence of the Nash stratification compatible with a semialgebraic map ([BCR, §9.1]).
Proved in `PNTF/RealAlgebraic/SmoothChartProof.lean` from smooth local sections and
`dim_closure_diff_lt`. The proof of Theorem 1.1 uses the direct construction of
`PNTF/RealAlgebraic/GoodChart.lean` instead and does not depend on this statement.

References: [BCR] J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer 1998.
-/

noncomputable section

namespace PNTF.Semialgebraic

open scoped ContDiff

variable {n m : ℕ}

/-- **A smooth chart of top dimension, with a section smooth in it** (local consequence
of the Nash stratification compatible with a semialgebraic map; see [BCR]). For a nonempty semialgebraic `S` of dimension `q` and a map `s`
semialgebraic on `S`: an open `U ⊆ ℝ^q` and an open `W ⊆ ℝⁿ`, with `φ` mapping `U` onto `S ∩ W` and
`ψ` mapping `S ∩ W` back into `U`, mutually inverse between `U` and `S ∩ W`; `φ` is smooth and
semialgebraic on `U`, `ψ` is smooth and semialgebraic on the ambient open set `W`, and `s ∘ φ` is
smooth on `U`. Only one nonempty chart
is asserted (the top-dimensional part need not be dense in `S`: a line plus a point off it). -/
theorem exists_smooth_chart_with_section {q : ℕ} {S : Set (Fin n → ℝ)}
    {s : (Fin n → ℝ) → (Fin m → ℝ)} (hS : IsSemialgebraic S) (hne : S.Nonempty)
    (hdim : dim S = (q : WithBot ℕ)) (hs : IsSemialgebraicOn s S) :
    ∃ (U : Set (Fin q → ℝ)) (W : Set (Fin n → ℝ)) (x₀ : Fin q → ℝ)
      (φ : (Fin q → ℝ) → (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin q → ℝ)),
      IsOpen U ∧ IsSemialgebraic U ∧ x₀ ∈ U ∧
      IsOpen W ∧ IsSemialgebraic W ∧
      φ '' U = S ∩ W ∧
      Set.MapsTo ψ (S ∩ W) U ∧
      (∀ x ∈ U, ψ (φ x) = x) ∧
      (∀ y ∈ S ∩ W, φ (ψ y) = y) ∧
      ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ W ∧
      IsSemialgebraicOn φ U ∧ IsSemialgebraicOn ψ W ∧
      ContDiffOn ℝ ∞ (s ∘ φ) U :=
  exists_smooth_chart_with_section_of hS hne hdim hs

end PNTF.Semialgebraic
