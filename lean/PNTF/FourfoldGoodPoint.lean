import PNTF.FourfoldParam

/-!
# §4.1: what remains of the good boundary point, before dimension theory

The good boundary point `PNTF.exists_boundary_point` (`PNTF/FourfoldDimension.lean`) is a boundary
point of `S_{r₀}` in `int Σ_X`
with a representation of differential rank `47`, outside `Z_X`. This file reduces it to finding one
point `P ∈ ∂S₇ ∩ int Σ_X` outside two "bad" sets, and proves the inputs that need no dimension theory:

* `sumSqC r`: `Φ_r` in coordinates, `(Fin r × Fin 11 → ℝ) → (Fin 48 → ℝ)`, a polynomial map
  (`isPolyIn_sumSqC`) with range `S_r` (`range_sumSqC`);
* `finrank_range_fderiv_sumSqC`: the rank of its differential at `x` is `dim U R₁`, `U = ⟨h_k⟩`
  (the bridge to semialgebraic Sard, which is stated with `fderiv`);
* `sardBad r`: the images of the points where this rank is `≤ 46` (dimension `≤ 46` by Sard);
* `exists_rank47`: a point of `S_r`, not interior, outside `sardBad r`, has a representation of
  differential rank exactly `47`;
* `exists_mem_interior_SigmaC_diff`, `inter_interior_nonempty`: if `S₇ ≠ Σ_X`, `int Σ_X` meets both
  `int S₇` and the complement of `S₇` (the hypotheses of `le_dim_frontier_inter`, giving
  `dim (∂S₇ ∩ int Σ_X) ≥ 47`);
* `exists_boundary_point_of_mem`: **assembly**. A point of `∂S₇ ∩ int Σ_X` outside `sardBad 7` and
  outside `Z_X` gives the conclusion of `exists_boundary_point` (with `r₀ = 7`).

The rest, in `PNTF/FourfoldDimension.lean`, is dimension theory only: `dim (∂S₇ ∩ int Σ_X) ≥ 47`, `dim (sardBad 7) ≤ 46`,
`dim (coordR2 '' Z_X) ≤ 46` (`zx_subset`, `zxSetS_subset`, …, polynomial images), and finite unions.

FORMALIZATION NOTE: not statements of the paper. The paper takes the largest `r₀`; `r₀ = 7` suffices.
-/

noncomputable section

open MvPolynomial Matrix PNTF.PolyMap

namespace PNTF.Fourfold

/-- The tuple `h ∈ R₁^r` with coordinates `x (k, ·)`. -/
def tupleOf (r : ℕ) (x : Fin r × Fin 11 → ℝ) : Fin r → R1 :=
  fun k => coordR1.symm fun i => x (k, i)

/-- `Φ_r` in coordinates. -/
def sumSqC (r : ℕ) (x : Fin r × Fin 11 → ℝ) : Fin 48 → ℝ :=
  coordR2 (∑ k, mul (tupleOf r x k) (tupleOf r x k))

/-- The critical values of rank `≤ 46`. -/
def sardBad (r : ℕ) : Set (Fin 48 → ℝ) :=
  sumSqC r '' {x | Module.finrank ℝ (LinearMap.range (fderiv ℝ (sumSqC r) x).toLinearMap) ≤ 46}

lemma range_sumSqC (r : ℕ) : Set.range (sumSqC r) = SrC r := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨tupleOf r x, rfl⟩, rfl⟩
  · rintro ⟨f, ⟨g, rfl⟩, rfl⟩
    refine ⟨fun p => coordR1 (g p.1) p.2, ?_⟩
    simp [sumSqC, tupleOf]

lemma isPolyIn_sumSqC (r : ℕ) : IsPolyIn (sumSqC r) :=
  (isPolyIn_sumSq r).map coordR2.toLinearMap

lemma gpa_sumSqC_eq (r : ℕ) (x : Fin r × Fin 11 → ℝ) :
    sumSqC r x = sqB r (fun k i => x (k, i)) (fun k i => x (k, i)) := by
  rw [sqB_apply]
  rfl

lemma differentiable_sumSqC (r : ℕ) : Differentiable ℝ (sumSqC r) := by
  have hc : Differentiable ℝ (fun (x : Fin r × Fin 11 → ℝ) (k : Fin r) (i : Fin 11) => x (k, i)) := by
    fun_prop
  have : sumSqC r = fun x => sqB r (fun k i => x (k, i)) (fun k i => x (k, i)) :=
    funext (gpa_sumSqC_eq r)
  rw [this]
  exact (((sqB r).differentiable.comp hc)).clm_apply hc

/-- The rank of the differential of `Φ_r` at `h` is `dim U R₁`. -/
lemma finrank_range_fderiv_sumSqC (r : ℕ) (x : Fin r × Fin 11 → ℝ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (sumSqC r) x).toLinearMap) =
      Module.finrank ℝ (Submodule.span ℝ {f | ∃ k b, f = mul (tupleOf r x k) b}) := by
  set c : (Fin r × Fin 11 → ℝ) ≃L[ℝ] (Fin r → Fin 11 → ℝ) :=
    (LinearEquiv.curry ℝ ℝ (Fin r) (Fin 11)).toContinuousLinearEquiv with hc
  have hcx : ∀ y, c y = fun k => coordR1 (tupleOf r y k) := by
    intro y
    funext k i
    simp [c, tupleOf]
  have hfun : sumSqC r = (fun v => sqB r v v) ∘ c := by
    funext y
    simp only [Function.comp_apply, hcx, rdq_sqB_coord]
    rfl
  have hD : HasFDerivAt (sumSqC r)
      (((2 : ℝ) • sqB r (c x)).comp (c : (Fin r × Fin 11 → ℝ) →L[ℝ] (Fin r → Fin 11 → ℝ))) x := by
    rw [hfun]
    exact (PNTF.QuadraticOpen.qo_aux_hasStrictFDerivAt (sqB r) (sqB_symm r) (c x)).hasFDerivAt.comp
      x c.hasFDerivAt
  rw [hD.fderiv]
  have hrange : LinearMap.range (((2 : ℝ) • sqB r (c x)).comp
      (c : (Fin r × Fin 11 → ℝ) →L[ℝ] (Fin r → Fin 11 → ℝ))).toLinearMap =
      (Submodule.span ℝ {f | ∃ k b, f = mul (tupleOf r x k) b}).map coordR2.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      FunLike.coe_smul, Pi.smul_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(2 : ℝ) • ∑ k, mul (tupleOf r x k) (tupleOf r z k),
        Submodule.smul_mem _ _ ((rdq_mem_span_iff _ _).2 ⟨_, rfl⟩), ?_⟩
      rw [hcx, hcx, rdq_sqB_coord, map_smul]
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, rfl⟩ := (rdq_mem_span_iff _ _).1 hf
      refine ⟨c.symm fun k => coordR1 ((2 : ℝ)⁻¹ • a k), ?_⟩
      rw [ContinuousLinearEquiv.apply_symm_apply, hcx, rdq_sqB_coord, ← map_smul,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]
  rw [hrange, LinearEquiv.finrank_map_eq]

/-- A non-interior point of `S_r` outside `sardBad r` has a representation of rank exactly `47`. -/
lemma exists_rank47 {r : ℕ} {P : Fin 48 → ℝ} (hP : P ∈ SrC r) (hbd : P ∉ interior (SrC r))
    (hgood : P ∉ sardBad r) :
    ∃ h : Fin r → R1, coordR2 (∑ k, mul (h k) (h k)) = P ∧
      Module.finrank ℝ (Submodule.span ℝ {f | ∃ k b, f = mul (h k) b}) = 47 := by
  obtain ⟨x, hx⟩ := (range_sumSqC r).symm ▸ hP
  have hPx : coordR2 (∑ k, mul (tupleOf r x k) (tupleOf r x k)) = P := hx
  refine ⟨tupleOf r x, hPx, ?_⟩
  have hne := span_mul_ne_top_of_not_mem_interior (tupleOf r x) (by rw [hPx]; exact hbd)
  have : FiniteDimensional ℝ R2 := Module.finite_of_finrank_pos (by rw [finrank_R2]; norm_num)
  have hlt := Submodule.finrank_lt hne
  rw [finrank_R2] at hlt
  by_contra hne47
  have h46 : Module.finrank ℝ (Submodule.span ℝ {f | ∃ k b, f = mul (tupleOf r x k) b}) ≤ 46 := by
    omega
  apply hgood
  refine ⟨x, ?_, hx⟩
  show Module.finrank ℝ _ ≤ 46
  rw [finrank_range_fderiv_sumSqC]
  exact h46

lemma SrC_subset_SigmaC (r : ℕ) : SrC r ⊆ SigmaC :=
  Set.image_mono fun _ hf => ⟨r, hf⟩

/-- `int S₇` meets `int Σ_X`. -/
lemma inter_interior_nonempty : (interior (SrC 7) ∩ interior SigmaC).Nonempty := by
  obtain ⟨P, hP⟩ := interior_SrC_seven_nonempty
  exact ⟨P, hP, interior_mono (SrC_subset_SigmaC 7) hP⟩

/-- If `S₇ ≠ Σ_X`, some interior point of `Σ_X` is not in `S₇` (`S₇` closed, `Σ_X` convex with
interior points). -/
lemma exists_mem_interior_SigmaC_diff (hbad : ∃ f ∈ sosCone, ¬ IsSumSqLen 7 f) :
    (interior SigmaC \ SrC 7).Nonempty := by
  by_contra hne
  have hsub : interior SigmaC ⊆ SrC 7 := by
    intro y hy
    by_contra h
    exact hne ⟨y, hy, h⟩
  obtain ⟨f, hf, hnf⟩ := hbad
  have hcl : closure (interior SigmaC) = closure SigmaC :=
    convex_SigmaC.closure_interior_eq_closure_of_nonempty_interior
      (inter_interior_nonempty.mono Set.inter_subset_right)
  have h1 : SigmaC ⊆ SrC 7 := by
    calc SigmaC ⊆ closure SigmaC := subset_closure
      _ = closure (interior SigmaC) := hcl.symm
      _ ⊆ SrC 7 := closure_minimal hsub (isClosed_SrC 7)
  obtain ⟨g, hg, hgf⟩ := h1 ⟨f, hf, rfl⟩
  have : g = f := coordR2.injective hgf
  exact hnf (this ▸ hg)

/-- **Assembly**: a point of `∂S₇ ∩ int Σ_X` outside `sardBad 7` and `Z_X` is a good boundary point
(the conclusion of `PNTF.exists_boundary_point`, with `r₀ = 7`). -/
lemma exists_boundary_point_of_mem {P : Fin 48 → ℝ} (hfr : P ∈ frontier (SrC 7))
    (hint : P ∈ interior SigmaC) (hsard : P ∉ sardBad 7) (hZ : P ∉ coordR2 '' ZX) :
    ∃ (r₀ : ℕ) (h : Fin r₀ → R1), 7 ≤ r₀ ∧
      coordR2 (∑ k, mul (h k) (h k)) ∉ interior (SrC r₀) ∧
      coordR2 (∑ k, mul (h k) (h k)) ∈ interior SigmaC ∧
      Module.finrank ℝ (Submodule.span ℝ {f | ∃ k b, f = mul (h k) b}) = 47 ∧
      ∑ k, mul (h k) (h k) ∉ ZX := by
  have hS : P ∈ SrC 7 := (isClosed_SrC 7).frontier_subset hfr
  have hbd : P ∉ interior (SrC 7) := by
    rw [frontier, Set.mem_sdiff] at hfr
    exact hfr.2
  obtain ⟨h, hh, hr⟩ := exists_rank47 hS hbd hsard
  refine ⟨7, h, le_refl _, ?_, ?_, hr, ?_⟩
  · rw [hh]; exact hbd
  · rw [hh]; exact hint
  · intro hm
    exact hZ ⟨_, hm, hh⟩

end PNTF.Fourfold
