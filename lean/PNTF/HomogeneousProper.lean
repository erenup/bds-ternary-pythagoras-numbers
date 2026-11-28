import Mathlib

/-!
# Proper homogeneous quadratic maps

Let `f : E → F` be a continuous map between real normed spaces, `E` finite-dimensional, which is
homogeneous of degree two (`f (t • x) = t ^ 2 • f x`) and vanishes only at `0`. Then

* `exists_pos_mul_norm_sq_le`: `c ‖x‖² ≤ ‖f x‖` for some `c > 0`;
* `isProperMap`: `f` is a proper map;
* `isClosedMap`, `isClosed_range`: `f` is a closed map, in particular its range is closed.

This is the step "the maps `Φ_r` are proper, so `S_r` is closed" of §4.1 (and of the boundary
framework of §2), once the sum-of-squares maps are read in coordinates and their zero fibre is shown
to be `{0}`. It is shared by the boundary frameworks of Theorems 1.1 and 1.2.

FORMALIZATION NOTE: not a statement of the paper; a general fact the paper uses without proof.
Proof: the unit sphere is compact and `‖f‖` has a positive minimum on it; homogeneity gives the
quadratic lower bound, so preimages of bounded sets are bounded (the case `E = 0` is trivial).
-/

namespace PNTF.HomogeneousProper

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous quadratic-homogeneous map vanishing only at `0` grows quadratically. -/
lemma exists_pos_mul_norm_sq_le (f : E → F) (hf : Continuous f)
    (hhom : ∀ (t : ℝ) (x : E), f (t • x) = t ^ 2 • f x) (h0 : ∀ x, f x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ ‖f x‖ := by
  by_cases hE : Subsingleton E
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := Subsingleton.elim _ _
    subst this
    simp
  · have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      rw [not_subsingleton_iff_nontrivial] at hE
      exact NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x0, hx0, hmin⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hne (hf.norm.continuousOn)
    have hx0n : ‖x0‖ = 1 := by simpa using hx0
    have hpos : 0 < ‖f x0‖ := by
      rw [norm_pos_iff]
      intro h
      have := h0 _ h
      rw [this] at hx0n
      simp at hx0n
    refine ⟨‖f x0‖, hpos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      have := hhom 0 (0 : E)
      simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, hxn.ne']
      have h1 := hmin hs
      simp only [Set.mem_ofPred_eq] at h1
      have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      have h2 : ‖f x‖ = ‖x‖ ^ 2 * ‖f (‖x‖⁻¹ • x)‖ := by
        conv_lhs => rw [hx_eq, hhom, norm_smul]
        simp
      rw [h2, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- A continuous quadratic-homogeneous map vanishing only at `0` is proper. -/
lemma isProperMap (f : E → F) (hf : Continuous f)
    (hhom : ∀ (t : ℝ) (x : E), f (t • x) = t ^ 2 • f x) (h0 : ∀ x, f x = 0 → x = 0) :
    IsProperMap f := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_sq_le f hf hhom h0
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf, fun K hK => ?_⟩
  apply Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hf)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (R / c), fun x hx => ?_⟩
  have h1 : c * ‖x‖ ^ 2 ≤ R := (hle x).trans (hR _ hx)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc]
  linarith

/-- A continuous quadratic-homogeneous map vanishing only at `0` is a closed map. -/
lemma isClosedMap (f : E → F) (hf : Continuous f)
    (hhom : ∀ (t : ℝ) (x : E), f (t • x) = t ^ 2 • f x) (h0 : ∀ x, f x = 0 → x = 0) :
    IsClosedMap f := by
  exact (isProperMap f hf hhom h0).isClosedMap

/-- The range of a continuous quadratic-homogeneous map vanishing only at `0` is closed. -/
lemma isClosed_range (f : E → F) (hf : Continuous f)
    (hhom : ∀ (t : ℝ) (x : E), f (t • x) = t ^ 2 • f x) (h0 : ∀ x, f x = 0 → x = 0) :
    IsClosed (Set.range f) := by
  exact (isClosedMap f hf hhom h0).isClosed_range

end PNTF.HomogeneousProper
