import Mathlib

/-!
# Constant-rank slices and local kernel sections

Shared finite-dimensional tools for the two boundary frameworks:
* rank-nullity and open constant-rank slices, including finitely many families;
* local C¹ sections through prescribed kernel vectors;
* the resulting tangent-to-image identities.

These are general auxiliary results. No semialgebraic hypothesis and no other result of the
project is used. Neither main theorem imports this file.
-/

noncomputable section
open Module Filter Topology

namespace PNTF.ConstantRank

/-- FORMALIZATION NOTE: the rank-nullity argument underlying the direct
surjectivity proof. Applications supply the image inclusion, the kernel
dimension bound, and the dimension identity separately. -/
lemma range_eq_of_ker_bound
    {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (D : V →ₗ[K] W) (P : Submodule K W) (n : ℕ)
    (himage : LinearMap.range D ≤ P)
    (hker : finrank K (LinearMap.ker D) ≤ n)
    (hdim : finrank K V = finrank K P + n) :
    LinearMap.range D = P := by
  apply Submodule.eq_of_le_of_finrank_eq himage
  have hrank := D.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono himage
  omega

/-- FORMALIZATION NOTE: a bounded natural-valued function that cannot decrease
near a point has a constant nonempty open slice in every nonempty open set.
For matrix rank, `eventually_rank_le` supplies this local lower bound. -/
lemma exists_open_constant_slice
    {X : Type*} [TopologicalSpace X] (r : X → ℕ) (bound : ℕ)
    (hbound : ∀ x, r x ≤ bound)
    (hlower : ∀ x, ∀ᶠ y in 𝓝 x, r x ≤ r y)
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
      ∃ k : ℕ, ∀ x ∈ t, r x = k := by
  have hb : BddAbove (r '' s) := by
    refine ⟨bound, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hbound x
  obtain ⟨k, hk, hmax⟩ := hb.exists_isGreatest_of_nonempty (hne.image r)
  obtain ⟨x, hxs, rfl⟩ := hk
  obtain ⟨u, hu, huOpen, hxu⟩ := mem_nhds_iff.mp (hlower x)
  refine ⟨s ∩ u, hs.inter huOpen, ⟨x, hxs, hxu⟩,
    Set.inter_subset_left, r x, ?_⟩
  intro y hy
  exact le_antisymm (hmax ⟨y, hy.1, rfl⟩) (hu hy.2)

/-- FORMALIZATION NOTE: Mathlib proves openness of the rank lower-bound loci.
This converts its cardinal-valued statement to finite dimensions. -/
lemma eventually_rank_le
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : X → E →L[ℝ] F) (hA : Continuous A) (x : X) :
    ∀ᶠ y in 𝓝 x,
      finrank ℝ (LinearMap.range (A x).toLinearMap) ≤
        finrank ℝ (LinearMap.range (A y).toLinearMap) := by
  have ho : IsOpen {B : E →L[ℝ] F |
      finrank ℝ (LinearMap.range (A x).toLinearMap) ≤
        finrank ℝ (LinearMap.range B.toLinearMap)} := by
    simpa only [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le] using
      (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F)
        (finrank ℝ (LinearMap.range (A x).toLinearMap)))
  exact hA.continuousAt.eventually (ho.mem_nhds (by
    simp only [Set.mem_ofPred_eq]
    exact le_rfl))

/-- FORMALIZATION NOTE: a continuous family of finite-dimensional linear maps
has constant rank on a nonempty open subpiece of any nonempty open set. -/
lemma exists_open_constant_rank_slice
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : X → E →L[ℝ] F) (hA : Continuous A)
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
      ∃ k : ℕ, ∀ x ∈ t, finrank ℝ (LinearMap.range (A x).toLinearMap) = k := by
  exact exists_open_constant_slice
    (fun x => finrank ℝ (LinearMap.range (A x).toLinearMap)) (finrank ℝ F)
    (fun x => (LinearMap.range (A x).toLinearMap).finrank_le)
    (eventually_rank_le A hA) hs hne

/-- FORMALIZATION NOTE: successive shrinking gives one common nonempty open
slice for finitely many rank-like functions. This supplies simultaneous local
constancy without an intersection-of-independent-maxima assumption. -/
lemma exists_open_simultaneous_constant_slice
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (r : ι → X → ℕ) (bound : ι → ℕ)
    (hbound : ∀ i x, r i x ≤ bound i)
    (hlower : ∀ i x, ∀ᶠ y in 𝓝 x, r i x ≤ r i y)
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
      ∃ k : ι → ℕ, ∀ i, ∀ x ∈ t, r i x = k i := by
  classical
  have hfinite (I : Finset ι) : ∀ s : Set X, IsOpen s → s.Nonempty →
      ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
        ∀ i ∈ I, ∀ x ∈ t, ∀ y ∈ t, r i x = r i y := by
    induction I using Finset.induction_on with
    | empty =>
      intro s hs hne
      exact ⟨s, hs, hne, Set.Subset.rfl, by simp⟩
    | @insert i I hi ih =>
      intro s hs hne
      obtain ⟨t, ht, htne, hts, hconst⟩ := ih s hs hne
      obtain ⟨v, hv, hvne, hvt, k, hk⟩ :=
        exists_open_constant_slice (r i) (bound i) (hbound i) (hlower i) ht htne
      refine ⟨v, hv, hvne, hvt.trans hts, ?_⟩
      intro j hj x hx y hy
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hk x hx).trans (hk y hy).symm
      · exact hconst j hj x (hvt hx) y (hvt hy)
  obtain ⟨t, ht, htne, hts, hc⟩ := hfinite Finset.univ s hs hne
  obtain ⟨x₀, hx₀⟩ := htne
  exact ⟨t, ht, ⟨x₀, hx₀⟩, hts, fun i => r i x₀,
    fun i x hx => hc i (Finset.mem_univ i) x hx x₀ hx₀⟩

/-- FORMALIZATION NOTE: simultaneous constant rank for a finite collection of
continuous families, allowing different source and target spaces in each degree. -/
lemma exists_open_simultaneous_constant_rank
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (C : ∀ i, X → E i →L[ℝ] F i) (hC : ∀ i, Continuous (C i))
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
      ∃ k : ι → ℕ, ∀ i, ∀ x ∈ t,
        finrank ℝ (LinearMap.range (C i x).toLinearMap) = k i := by
  exact exists_open_simultaneous_constant_slice
    (fun i x => finrank ℝ (LinearMap.range (C i x).toLinearMap))
    (fun i => finrank ℝ (F i))
    (fun i x => (LinearMap.range (C i x).toLinearMap).finrank_le)
    (fun i => eventually_rank_le (C i) (hC i)) hs hne

/-- FORMALIZATION NOTE: the algebraic correction step for a local kernel section. -/
lemma correction_mem_ker
    {E F H : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (A : E →ₗ[ℝ] F) (i : H →ₗ[ℝ] E) (Q : F →ₗ[ℝ] H)
    (e : H ≃ₗ[ℝ] H) (he : e.toLinearMap = Q.comp (A.comp i))
    (hrank : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ H)
    (v : E) : A (v - i (e.symm (Q (A v)))) = 0 := by
  have hcomp : Function.Injective (Q.comp (A.comp i)) := by
    rw [← he]
    exact e.injective
  have hinj : Function.Injective (A.comp i) := Function.Injective.of_comp (f := Q) hcomp
  have hrange : LinearMap.range (A.comp i) = LinearMap.range A :=
    Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range i A)
      (by rw [LinearMap.finrank_range_of_inj hinj, hrank])
  obtain ⟨w, hw⟩ : ∃ w : H, A (i w) = A v := by
    have hv : A v ∈ LinearMap.range (A.comp i) := by
      rw [hrange]
      exact LinearMap.mem_range.mpr ⟨v, rfl⟩
    simpa [LinearMap.comp_apply] using LinearMap.mem_range.mp hv
  have hQ : e w = Q (A v) := by
    have he' : e w = Q (A (i w)) := by
      simpa [LinearMap.comp_apply] using congrArg (fun f : H →ₗ[ℝ] H => f w) he
    exact he'.trans (congrArg Q hw)
  have hw' : w = e.symm (Q (A v)) := by
    rw [← hQ]
    exact (e.symm_apply_apply w).symm
  rw [map_sub, ← hw', hw, sub_self]

/-- FORMALIZATION NOTE: a C¹ inverse family near the identity, used in the
explicit construction of local kernel sections. -/
lemma exists_contDiffOn_inverse
    {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (B : X → H →L[ℝ] H) {U : Set X} {x₀ : X}
    (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) (hx : x₀ ∈ U)
    (h0 : B x₀ = ContinuousLinearMap.id ℝ H) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ b : X → H →L[ℝ] H, ContDiffOn ℝ 1 b V ∧
        ∀ x ∈ V, (B x).comp (b x) = ContinuousLinearMap.id ℝ H ∧
          (b x).comp (B x) = ContinuousLinearMap.id ℝ H := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  let S : Set (H →L[ℝ] H) := {T | T.IsInvertible}
  have hS_open : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hid : (ContinuousLinearMap.id ℝ H).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ H)
  have hx₀S : B x₀ ∈ S := by rw [h0]; exact hid
  refine ⟨U ∩ B ⁻¹' S, ?_, ?_, Set.inter_subset_left, ?_⟩
  · exact hB.continuousOn.isOpen_inter_preimage hU hS_open
  · exact ⟨hx, hx₀S⟩
  · refine ⟨fun x => (B x).inverse, ?_, ?_⟩
    · have hinv : ContDiffOn ℝ 1 ContinuousLinearMap.inverse S := by
        intro T hT
        exact (hT.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).contDiffWithinAt
      exact hinv.comp_inter hB
    · intro x hxV
      have hxS : (B x).IsInvertible := hxV.2
      exact ⟨hxS.self_comp_inverse, hxS.inverse_comp_self⟩

/-- FORMALIZATION NOTE: a fixed complement and normalized left inverse for
constructing kernel sections by correction along the complement. -/
lemma exists_normalized_complement
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →L[ℝ] F) :
    ∃ H : Submodule ℝ E, ∃ Q : F →L[ℝ] H,
      Q.comp (A.comp H.subtypeL) = ContinuousLinearMap.id ℝ H ∧
        Module.finrank ℝ H = Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
  obtain ⟨H, hH⟩ := (LinearMap.ker A.toLinearMap).exists_isCompl
  let e := A.toLinearMap.kerComplementEquivRange hH.symm
  let f : H →ₗ[ℝ] F := A.toLinearMap.comp H.subtype
  have hf : Function.Injective f := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    exact h
  obtain ⟨q, hq⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨H, q.toContinuousLinearMap, ?_, e.finrank_eq⟩
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.congr_fun hq x

/-- FORMALIZATION NOTE: the classical local kernel-section theorem for a C¹
constant-rank family between finite-dimensional real spaces. Stated in existing
Mathlib types, with no vector bundle definitions. -/
lemma exists_contDiffOn_kernel_section
    {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (C : X → E →L[ℝ] F) {U : Set X} {x₀ : X}
    (hU : IsOpen U) (hC : ContDiffOn ℝ 1 C U) (hx : x₀ ∈ U)
    (hrank : ∀ x ∈ U, Module.finrank ℝ (LinearMap.range (C x).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (C x₀).toLinearMap))
    (u₀ : E) (hu₀ : C x₀ u₀ = 0) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ u : X → E, ContDiffOn ℝ 1 u V ∧ u x₀ = u₀ ∧
        ∀ x ∈ V, C x (u x) = 0 := by
  obtain ⟨H, Q, hQ, hdim⟩ := exists_normalized_complement (C x₀)
  let B : X → H →L[ℝ] H := fun x => Q.comp ((C x).comp H.subtypeL)
  have hB : ContDiffOn ℝ 1 B U :=
    contDiffOn_const.clm_comp (hC.clm_comp contDiffOn_const)
  obtain ⟨V, hV, hxV, hVU, b, hb, hbinv⟩ :=
    exists_contDiffOn_inverse B hU hB hx hQ
  let u : X → E := fun x => u₀ - H.subtypeL (b x (Q (C x u₀)))
  refine ⟨V, hV, hxV, hVU, u, ?_, ?_, ?_⟩
  · exact contDiffOn_const.sub
      (H.subtypeL.contDiff.comp_contDiffOn
        (hb.clm_apply (Q.contDiff.comp_contDiffOn
          ((hC.mono hVU).clm_apply contDiffOn_const))))
  · simp [u, hu₀]
  · intro x hxV'
    have hright := congrArg ContinuousLinearMap.toLinearMap (hbinv x hxV').1
    have hleft := congrArg ContinuousLinearMap.toLinearMap (hbinv x hxV').2
    let e : H ≃ₗ[ℝ] H := LinearEquiv.ofLinearMap
      (B x).toLinearMap (b x).toLinearMap hright hleft
    exact correction_mem_ker (C x).toLinearMap H.subtype Q.toLinearMap e rfl
      ((hrank x (hVU hxV')).trans hdim.symm) u₀

/-- FORMALIZATION NOTE: differentiating a supplied kernel section yields the
tangent-to-image condition, without a finite-dimensionality assumption. -/
lemma deriv_mem_range_of_kernel_section
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → E →L[ℝ] F) (A' : E →L[ℝ] F) (u : ℝ → E) (u' : E)
    (hA : HasDerivAt A A' 0) (hu : HasDerivAt u u' 0)
    (hker : ∀ᶠ t in 𝓝 (0 : ℝ), A t (u t) = 0) :
    A' (u 0) ∈ LinearMap.range (A 0).toLinearMap := by
  have hz : HasDerivAt (fun t => A t (u t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq hker
  have heq : A' (u 0) + A 0 u' = 0 := (hA.clm_apply hu).unique hz
  refine ⟨-u', ?_⟩
  change A 0 (-u') = A' (u 0)
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left heq).symm

/-- FORMALIZATION NOTE: the tangent-to-image consequence needed for kernel
deformations. This follows from the local constant-rank kernel-section theorem. -/
lemma deriv_apply_mem_range_of_constant_rank
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (C : ℝ → E →L[ℝ] F) {U : Set ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (hC : ContDiffOn ℝ 1 C U) (ht : t₀ ∈ U)
    (hrank : ∀ t ∈ U, Module.finrank ℝ (LinearMap.range (C t).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (C t₀).toLinearMap))
    (u₀ : E) (hu₀ : C t₀ u₀ = 0) :
    deriv C t₀ u₀ ∈ LinearMap.range (C t₀).toLinearMap := by
  obtain ⟨V, hV, htV, _, u, hu, hu0, huker⟩ :=
    exists_contDiffOn_kernel_section C hU hC ht hrank u₀ hu₀
  have hdC := hC.differentiableOn_one.differentiableAt (hU.mem_nhds ht)
  have hdu := hu.differentiableOn_one.differentiableAt (hV.mem_nhds htV)
  have hzero : (fun t => C t (u t)) =ᶠ[𝓝 t₀] (fun _ => (0 : F)) := by
    filter_upwards [hV.mem_nhds htV] with t ht'
    exact huker t ht'
  have hz : HasDerivAt (fun t => C t (u t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : F)).congr_of_eventuallyEq hzero
  have heq := (hdC.hasDerivAt.clm_apply hdu.hasDerivAt).unique hz
  rw [hu0] at heq
  refine ⟨-deriv u t₀, ?_⟩
  change C t₀ (-deriv u t₀) = deriv C t₀ u₀
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left heq).symm

end PNTF.ConstantRank
