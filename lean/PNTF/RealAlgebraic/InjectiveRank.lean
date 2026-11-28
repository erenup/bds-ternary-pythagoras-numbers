import Mathlib

/-!
# An injective `C¹` map has an injective differential somewhere

Let `σ` be `C¹` and injective on a nonempty open set `B ⊆ ℝᵉ`. Then the differential of `σ` is
injective at some point of `B` (`exists_injective_fderiv_of_injOn`).

Proof: take `y₀ ∈ B` where the rank `r` of `dσ` is maximal, and suppose `r < e`. Split
`ℝᵉ = C ⊕ K` with `K = ker dσ(y₀)`, and choose `P` with `P ∘ dσ(y₀) = id` on `C`. The map
`Φ y = (P (σ y), y_K)` has invertible differential at `y₀`; let `Ψ` be its local inverse. Near
`Φ y₀`, `G = σ ∘ Ψ` satisfies `P ∘ G = fst`, and its differential has rank `≤ r = dim C` (maximality
of `r`), so it vanishes on `0 × K` (linear algebra, `ir_apply_inr_eq_zero`). Hence `G` is constant
along `K ≠ 0`, while `Ψ` is injective: a contradiction with the injectivity of `σ`.

FORMALIZATION NOTE: not a statement of the paper. Used for the dimension of images of
semialgebraic maps (`PNTF/RealAlgebraic/DimImage.lean`).
-/

noncomputable section

open Set Filter
open scoped Topology

namespace PNTF.Semialgebraic

/-- Linear algebra: if `P ∘ T = fst` on `C × K` and `rank T ≤ dim C`, then `T` vanishes on
`0 × K`. -/
lemma ir_apply_inr_eq_zero {C K W : Type*} [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (T : C × K →ₗ[ℝ] W) (P : W →ₗ[ℝ] C) (hP : P ∘ₗ T = LinearMap.fst ℝ C K)
    (hr : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ C) (k : K) : T (0, k) = 0 := by
  set T₁ := T ∘ₗ LinearMap.inl ℝ C K with hT₁
  have e1 : ∀ c, P (T₁ c) = c := fun c => by
    have := LinearMap.congr_fun hP (c, 0)
    simpa [T₁] using this
  have hinj : Function.Injective T₁ := by
    intro c c' h
    have := congrArg P h
    rwa [e1, e1] at this
  have hle : LinearMap.range T₁ ≤ LinearMap.range T := LinearMap.range_comp_le_range _ _
  have hfin : Module.finrank ℝ (LinearMap.range T₁) = Module.finrank ℝ C :=
    LinearMap.finrank_range_of_inj hinj
  have heq : LinearMap.range T₁ = LinearMap.range T :=
    Submodule.eq_of_le_of_finrank_le hle (hfin ▸ hr)
  have hmem : T (0, k) ∈ LinearMap.range T₁ := heq ▸ LinearMap.mem_range_self T (0, k)
  obtain ⟨c, hc⟩ := hmem
  have h2 : P (T (0, k)) = 0 := by
    have := LinearMap.congr_fun hP (0, k)
    simpa using this
  rw [← hc, e1] at h2
  rw [← hc, h2, map_zero]

/-- **An injective `C¹` map on an open set has an injective differential at some point.** -/
theorem exists_injective_fderiv_of_injOn {e n : ℕ} {B : Set (Fin e → ℝ)} (hB : IsOpen B)
    (hne : B.Nonempty) {σ : (Fin e → ℝ) → (Fin n → ℝ)} (hσ : ContDiffOn ℝ 1 σ B)
    (hinj : InjOn σ B) : ∃ y ∈ B, Function.Injective (fderiv ℝ σ y) := by
  classical
  have h10 : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hσa : ∀ y ∈ B, ContDiffAt ℝ 1 σ y := fun y hy => hσ.contDiffAt (hB.mem_nhds hy)
  -- a point of maximal rank
  let rk : (Fin e → ℝ) → ℕ := fun y =>
    Module.finrank ℝ (LinearMap.range (fderiv ℝ σ y).toLinearMap)
  have hbdd : BddAbove (rk '' B) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    have := Submodule.finrank_le (LinearMap.range (fderiv ℝ σ y).toLinearMap)
    simpa using this
  obtain ⟨y₀, hy₀B, hy₀⟩ : ∃ y₀ ∈ B, ∀ y ∈ B, rk y ≤ rk y₀ := by
    obtain ⟨y₀, hy₀, hy⟩ := Nat.sSup_mem (hne.image rk) hbdd
    exact ⟨y₀, hy₀, fun y hy' => hy ▸ le_csSup hbdd ⟨y, hy', rfl⟩⟩
  refine ⟨y₀, hy₀B, ?_⟩
  by_contra hninj
  set A₀ := fderiv ℝ σ y₀ with hA₀
  set Ks := LinearMap.ker A₀.toLinearMap with hKs
  have hK : Ks ≠ ⊥ := fun h => hninj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨Cs, hKC⟩ := Submodule.exists_isCompl Ks
  have hCK : IsCompl Cs Ks := hKC.symm
  have hfinC : Module.finrank ℝ Cs = rk y₀ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hCK
    have h2 : Module.finrank ℝ (LinearMap.range A₀.toLinearMap) + Module.finrank ℝ Ks = _ :=
      LinearMap.finrank_range_add_finrank_ker A₀.toLinearMap
    change Module.finrank ℝ Cs = Module.finrank ℝ (LinearMap.range A₀.toLinearMap)
    omega
  -- a left inverse of `A₀` on `C`
  have hinjC : LinearMap.ker (A₀.toLinearMap ∘ₗ Cs.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hcK : (c : Fin e → ℝ) ∈ Ks := LinearMap.mem_ker.mpr hc
    exact Subtype.ext (Submodule.disjoint_def.mp hCK.disjoint _ c.2 hcK)
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective _ hinjC
  set Es := (Cs.prodEquivOfIsCompl Ks hCK).symm with hEs
  have hkey : ∀ y, P (A₀ y) = (Es y).1 := by
    intro y
    have hy : y = ((Es y).1 : Fin e → ℝ) + ((Es y).2 : Fin e → ℝ) := by
      have := (Cs.prodEquivOfIsCompl Ks hCK).apply_symm_apply y
      rw [Submodule.coe_prodEquivOfIsCompl'] at this
      exact this.symm
    have hK2 : A₀ ((Es y).2 : Fin e → ℝ) = 0 := (Es y).2.2
    have hC : P (A₀ ((Es y).1 : Fin e → ℝ)) = (Es y).1 := LinearMap.congr_fun hP (Es y).1
    conv_lhs => rw [hy]
    rw [map_add, hK2, add_zero, hC]
  -- the map `Φ` and its local inverse
  let PL : (Fin n → ℝ) →L[ℝ] Cs := LinearMap.toContinuousLinearMap P
  let EsL : (Fin e → ℝ) ≃L[ℝ] Cs × Ks := Es.toContinuousLinearEquiv
  let SL : (Fin e → ℝ) →L[ℝ] Ks := (ContinuousLinearMap.snd ℝ Cs Ks).comp (EsL : _ →L[ℝ] _)
  let Φ : (Fin e → ℝ) → Cs × Ks := fun y => (PL (σ y), SL y)
  have hσd : HasFDerivAt σ A₀ y₀ := ((hσa y₀ hy₀B).differentiableAt h10).hasFDerivAt
  have hΦc : ContDiffAt ℝ 1 Φ y₀ :=
    (PL.contDiff.contDiffAt.comp y₀ (hσa y₀ hy₀B)).prodMk SL.contDiff.contDiffAt
  have hΦd : HasFDerivAt Φ (EsL : (Fin e → ℝ) →L[ℝ] Cs × Ks) y₀ := by
    have h : HasFDerivAt Φ ((PL.comp A₀).prod SL) y₀ :=
      (PL.hasFDerivAt.comp y₀ hσd).prodMk SL.hasFDerivAt
    have hD : (PL.comp A₀).prod SL = (EsL : (Fin e → ℝ) →L[ℝ] Cs × Ks) := by
      ext1 y
      refine Prod.ext ?_ rfl
      exact hkey y
    rwa [hD] at h
  -- the local inverse `Ψ` of `Φ` near `z₀ = Φ y₀`
  set Ψ := (hΦc.hasStrictFDerivAt hΦd h10).localInverse Φ EsL y₀ with hΨ
  set z₀ := Φ y₀ with hz₀
  have hΨc : ContDiffAt ℝ 1 Ψ z₀ := hΦc.to_localInverse hΦd h10
  have hΨy₀ : Ψ z₀ = y₀ := (hΦc.hasStrictFDerivAt hΦd h10).localInverse_apply_image
  have hright : ∀ᶠ z in 𝓝 z₀, Φ (Ψ z) = z :=
    (hΦc.hasStrictFDerivAt hΦd h10).eventually_right_inverse
  have hdiff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ Ψ z :=
    (hΨc.eventually (by simp)).mono fun z hz => hz.differentiableAt h10
  have hmemB : ∀ᶠ z in 𝓝 z₀, Ψ z ∈ B :=
    hΨc.continuousAt.preimage_mem_nhds (by rw [hΨy₀]; exact hB.mem_nhds hy₀B)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hright.and hdiff).and hmemB)
  -- on the ball, `σ ∘ Ψ` has differential vanishing on `0 × K`
  have hzero : ∀ z ∈ Metric.ball z₀ ε, ∀ k : Ks,
      ((fderiv ℝ σ (Ψ z)).comp (fderiv ℝ Ψ z)) (0, k) = 0 := by
    intro z hz k
    obtain ⟨⟨-, hzd⟩, hzB⟩ := hball z hz
    set DG := (fderiv ℝ σ (Ψ z)).comp (fderiv ℝ Ψ z) with hDG
    have hGd : HasFDerivAt (σ ∘ Ψ) DG z :=
      ((hσa _ hzB).differentiableAt h10).hasFDerivAt.comp z hzd.hasFDerivAt
    have hPG : HasFDerivAt (fun w => PL ((σ ∘ Ψ) w)) (PL.comp DG) z :=
      PL.hasFDerivAt.comp z hGd
    have hfst : (fun w => PL ((σ ∘ Ψ) w)) =ᶠ[𝓝 z] Prod.fst := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact congrArg Prod.fst (hball w hw).1.1
    have hPGfst : PL.comp DG = ContinuousLinearMap.fst ℝ Cs Ks :=
      (hPG.congr_of_eventuallyEq hfst.symm).unique (hasFDerivAt_fst)
    have hrk : Module.finrank ℝ (LinearMap.range DG.toLinearMap) ≤ Module.finrank ℝ Cs := by
      rw [hfinC]
      refine le_trans ?_ (hy₀ _ hzB)
      show Module.finrank ℝ (LinearMap.range
        ((fderiv ℝ σ (Ψ z)).toLinearMap ∘ₗ (fderiv ℝ Ψ z).toLinearMap)) ≤ _
      exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have hP' : P ∘ₗ DG.toLinearMap = LinearMap.fst ℝ Cs Ks :=
      LinearMap.ext fun w => DFunLike.congr_fun hPGfst w
    exact ir_apply_inr_eq_zero DG.toLinearMap P hP' hrk k
  -- hence `k ↦ σ (Ψ (c₀, k))` is constant near `z₀.2`
  set c₀ := z₀.1 with hc₀
  let g : Ks → Fin n → ℝ := fun k => σ (Ψ (c₀, k))
  have hgmem : ∀ k ∈ Metric.ball z₀.2 ε, (c₀, k) ∈ Metric.ball z₀ ε := by
    intro k hk
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [hc₀, dist_self]
    rw [max_eq_right dist_nonneg]
    exact hk
  have hgd : ∀ k ∈ Metric.ball z₀.2 ε, HasFDerivAt g (0 : Ks →L[ℝ] (Fin n → ℝ)) k := by
    intro k hk
    have hz := hgmem k hk
    obtain ⟨⟨-, hzd⟩, hzB⟩ := hball _ hz
    have h1 : HasFDerivAt (σ ∘ Ψ) ((fderiv ℝ σ (Ψ (c₀, k))).comp (fderiv ℝ Ψ (c₀, k)))
        (c₀, k) :=
      ((hσa _ hzB).differentiableAt h10).hasFDerivAt.comp _ hzd.hasFDerivAt
    have h2 := h1.comp k (hasFDerivAt_prodMk_right c₀ k)
    refine h2.congr_fderiv ?_
    ext1 k'
    exact hzero _ hz k'
  have hconst : ∀ k ∈ Metric.ball z₀.2 ε, g k = g z₀.2 := by
    intro k hk
    refine (convex_ball z₀.2 ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hk
      (Metric.mem_ball_self hε)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    exact (hgd x hx).fderiv
  -- a nonzero vector of `K` gives two points with the same image
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff Ks).mp hK
  set k₁ : Ks := ⟨x, hxK⟩ with hk₁def
  have hk₁ : k₁ ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hnorm : 0 < ‖k₁‖ := norm_pos_iff.mpr hk₁
  set t : ℝ := ε / (2 * ‖k₁‖) with ht_def
  have ht : 0 < t := by positivity
  set k₂ := z₀.2 + t • k₁ with hk₂_def
  have hk₂ : k₂ ∈ Metric.ball z₀.2 ε := by
    rw [Metric.mem_ball, dist_eq_norm, hk₂_def, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    have h : t * ‖k₁‖ = ε / 2 := by
      rw [ht_def]
      field_simp
    linarith
  have hz₂ := hball _ (hgmem k₂ hk₂)
  have hz₁ := hball _ (hgmem z₀.2 (Metric.mem_ball_self hε))
  have hΨeq : Ψ (c₀, k₂) = Ψ (c₀, z₀.2) := hinj hz₂.2 hz₁.2 (hconst k₂ hk₂)
  have hpair : ((c₀, k₂) : Cs × Ks) = (c₀, z₀.2) :=
    calc ((c₀, k₂) : Cs × Ks) = Φ (Ψ (c₀, k₂)) := hz₂.1.1.symm
      _ = Φ (Ψ (c₀, z₀.2)) := by rw [hΨeq]
      _ = (c₀, z₀.2) := hz₁.1.1
  have hk : t • k₁ = 0 := by
    have h := congrArg Prod.snd hpair
    simp only [hk₂_def] at h
    simpa using h
  exact hk₁ ((smul_eq_zero.mp hk).resolve_left ht.ne')

end PNTF.Semialgebraic
