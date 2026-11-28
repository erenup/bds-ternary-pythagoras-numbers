import PNTF.RealAlgebraic.ZeroSets

/-!
# Dimension of finite unions and of closures, from the projection theorem

With the projection definition of `PNTF.Semialgebraic.dim`, the formulas
`dim (S ∪ T) = max (dim S) (dim T)` and `dim (closure S) = dim S` for semialgebraic sets follow from
one fact: a semialgebraic set with empty interior is nowhere dense
(`IsSemialgebraic.interior_closure_eq_empty`), applied to linear images.

FORMALIZATION NOTE: not statements of the paper. These are the proofs of `dim_union` and
`dim_closure` of `PNTF/RealAlgebraic/Dimension.lean`.
-/

noncomputable section

open MvPolynomial Set

namespace PNTF.Semialgebraic

variable {n : ℕ}

/-- Linear images of semialgebraic sets are semialgebraic. -/
lemma IsSemialgebraic.image_linearMap {k : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) : IsSemialgebraic (π '' S) := by
  obtain ⟨F, hF⟩ := (PNTF.PolyMap.isPolyIn_linear π).exists_polys
  have h : (π : (Fin n → ℝ) → (Fin k → ℝ)) = polyMap F := by
    funext x
    rw [hF x]
    rfl
  rw [h]
  exact hS.image_polyMap F

/-- For a semialgebraic set, an interior point of the closure gives an interior point. -/
lemma IsSemialgebraic.interior_nonempty_of_closure {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (h : (_root_.interior (_root_.closure S)).Nonempty) :
    (_root_.interior S).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [hS.interior_closure_eq_empty hempty] at h
  exact Set.not_nonempty_empty h

/-- The dimension of a nonempty set is attained by a linear map. -/
lemma exists_linearMap_dim_eq {S : Set (Fin n → ℝ)} (hne : S.Nonempty) :
    ∃ (k : ℕ) (π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)),
      dim S = (k : WithBot ℕ) ∧ (interior (π '' S)).Nonempty := by
  have hmem := Nat.sSup_mem (s := {k : ℕ | ∃ π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ),
    (interior (π '' S)).Nonempty}) ⟨0, sad_zero_mem hne⟩ (sad_bddAbove S)
  obtain ⟨π, hπ⟩ := hmem
  exact ⟨_, π, sad_dim_of_ne_empty hne.ne_empty, hπ⟩

/-- The closure of a semialgebraic set has the same dimension. -/
theorem dim_closure_of_isSemialgebraic {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    dim (closure S) = dim S := by
  refine le_antisymm ?_ (dim_mono subset_closure)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨k, π, hk, hπ⟩ := exists_linearMap_dim_eq (hne.mono subset_closure)
  rw [hk]
  refine le_dim_of_interior_image π ((hS.image_linearMap π).interior_nonempty_of_closure ?_)
  exact hπ.mono (interior_mono
    (image_closure_subset_closure_image π.continuous_of_finiteDimensional))

/-- The dimension of a union of two semialgebraic sets is the maximum of their dimensions. -/
theorem dim_union_of_isSemialgebraic {S T : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (hT : IsSemialgebraic T) : dim (S ∪ T) = max (dim S) (dim T) := by
  refine le_antisymm ?_ (max_le (dim_mono subset_union_left) (dim_mono subset_union_right))
  rcases (S ∪ T).eq_empty_or_nonempty with h | hne
  · rw [h, sad_dim_empty]
    exact bot_le
  obtain ⟨k, π, hk, hπ⟩ := exists_linearMap_dim_eq hne
  rw [hk]
  rw [image_union] at hπ
  by_cases hs : (interior (π '' S)).Nonempty
  · exact (le_dim_of_interior_image π hs).trans (le_max_left _ _)
  · have hempty : interior (closure (π '' S)) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun h =>
        hs ((hS.image_linearMap π).interior_nonempty_of_closure h)
    have hne' : (interior (closure (π '' T) ∪ closure (π '' S))).Nonempty := by
      rw [union_comm]
      exact hπ.mono (interior_mono (union_subset_union subset_closure subset_closure))
    rw [interior_union_isClosed_of_interior_empty isClosed_closure hempty] at hne'
    exact (le_dim_of_interior_image π
      ((hT.image_linearMap π).interior_nonempty_of_closure hne')).trans (le_max_right _ _)

end PNTF.Semialgebraic
