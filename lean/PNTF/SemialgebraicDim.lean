import PNTF.SemialgebraicTS
import PNTF.RealAlgebraic.Dimension

/-!
# Dimension bounds for ranges of polynomial maps and finite unions

Consequences of the dimension theorems of `PNTF/RealAlgebraic/Dimension.lean` (used by the
dimension count of Theorem 1.2).

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open MvPolynomial

namespace PNTF.Semialgebraic

section PolyBridge

open PNTF.PolyMap

/-- The range of a polynomial map from `ℝⁿ` is semialgebraic of dimension `≤ n`. -/
lemma range_polyMap {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic (Set.range (polyMap F)) ∧ dim (Set.range (polyMap F)) ≤ n := by
  have h : Set.range (polyMap F) = polyMap F '' Set.univ := Set.image_univ.symm
  rw [h]
  exact ⟨isSemialgebraic_univ.image_polyMap F,
    (dim_image_le isSemialgebraic_univ (isSemialgebraicOn_polyMap isSemialgebraic_univ F)).trans
      (dim_le _)⟩

/-- The range of a polynomial map from `σ → ℝ` to `ℝᵐ` is semialgebraic of dimension `≤ card σ`. -/
lemma range_isPolyIn {σ : Type*} [Fintype σ] {m : ℕ} {f : (σ → ℝ) → (Fin m → ℝ)}
    (hf : IsPolyIn f) : IsSemialgebraic (Set.range f) ∧ dim (Set.range f) ≤ Fintype.card σ := by
  obtain ⟨F, hF⟩ := exists_polyMap_of_isPolyIn hf
  rw [range_eq_range_polyMap_of_reindex hF]
  exact range_polyMap F

/-- Finite unions of semialgebraic sets of dimension `≤ d`. -/
lemma iUnion_fintype {n : ℕ} {ι : Type*} [Fintype ι] {S : ι → Set (Fin n → ℝ)}
    (hS : ∀ i, IsSemialgebraic (S i)) (d : ℕ) (hd : ∀ i, dim (S i) ≤ d) :
    IsSemialgebraic (⋃ i, S i) ∧ dim (⋃ i, S i) ≤ d := by
  classical
  have key : ∀ s : Finset ι, IsSemialgebraic (⋃ i ∈ s, S i) ∧ dim (⋃ i ∈ s, S i) ≤ d := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : (⋃ i ∈ (∅ : Finset ι), S i) = (Set.univ : Set (Fin n → ℝ))ᶜ := by simp
      rw [h]
      refine ⟨IsSemialgebraic.compl isSemialgebraic_univ, ?_⟩
      simp [dim]
    | insert a s ha ih =>
      have h : (⋃ i ∈ insert a s, S i) = S a ∪ ⋃ i ∈ s, S i := by simp
      rw [h]
      refine ⟨(hS a).union ih.1, ?_⟩
      rw [dim_union (hS a) ih.1]
      exact max_le (hd a) ih.2
  simpa using key Finset.univ

end PolyBridge

end PNTF.Semialgebraic
