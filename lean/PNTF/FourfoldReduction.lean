import PNTF.FourfoldZX
import PNTF.FourfoldSumSq
import PNTF.HomogeneousProper
import PNTF.QuadraticOpen

/-!
# §4.1 in coordinates, and reduction of the boundary data to one boundary point

This file proves the parts of §4.1 that need no semialgebraic geometry, in the coordinates
`R₁ ≅ ℝ¹¹`, `R₂ ≅ ℝ⁴⁸`:

* `sqB r`: the symmetric bilinear map `(v, w) ↦ ∑_k v_k w_k` on `R₁^r`, so that `S_r` (`SrC r`) is
  the range of `v ↦ sqB r v v`;
* `isClosed_SrC`: `S_r` is closed (`HomogeneousProper`, and `∑ h_k² = 0 ⇒ h = 0`);
* `SigmaC_eq`: `Σ_X = S₄₈` (Carathéodory), so `Σ_X` is closed; it is a convex cone;
* `interior_SrC_seven_nonempty`: `S₇` has interior points (`QuadraticOpen`, first order, and the
  explicit 7-tuple with surjective differential);
* `span_mul_ne_top_of_not_mem_interior`: at a point of `S_r` outside its interior every
  representation is critical (first order);
* `syz_sign_of_not_mem_interior`: and if the differential has the hyperplane `ker Λ` as image, then
  `Λ(∑ a_k²)` has one sign on the syzygies (second order, F1);
* `nonempty_boundaryDataX_of_point`: **reduction**. A representation `P = ∑_{k < r₀} h_k²`,
  `r₀ ≥ 7`, with `P` outside the interior of `S_{r₀}`, inside the interior of `Σ_X`, differential of
  rank `47`, and `P ∉ Z_X`, gives `BoundaryDataX`.

The existence of such a point when `S₇ ≠ Σ_X` is `PNTF.exists_boundary_point`
(`PNTF/FourfoldDimension.lean`), proved with `r₀ = 7` by a dimension count (`dim M_X = 47`,
semialgebraic Sard, `dim Z_X ≤ 46`).

FORMALIZATION NOTE: these are formalization lemmas, not statements of the paper; they make the
analytic and linear-algebra steps of §4.1 explicit.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-! ### Coordinates -/

/-- Coordinates on `R₁` (in the basis `zxBasis`). -/
def coordR1 : R1 ≃ₗ[ℝ] (Fin 11 → ℝ) := zxBasis.equivFun

/-- A fixed basis of `R₂`. -/
def basisR2 : Module.Basis (Fin 48) ℝ R2 :=
  haveI : Module.Finite ℝ R2 := Module.finite_of_finrank_pos (by rw [finrank_R2]; norm_num)
  Module.finBasisOfFinrankEq ℝ R2 finrank_R2

/-- Coordinates on `R₂`. -/
def coordR2 : R2 ≃ₗ[ℝ] (Fin 48 → ℝ) := basisR2.equivFun

/-- `(v, w) ↦ ∑_k v_k w_k` on `R₁^r`, in coordinates (as a linear map). -/
def sqBlin (r : ℕ) : (Fin r → Fin 11 → ℝ) →ₗ[ℝ] (Fin r → Fin 11 → ℝ) →ₗ[ℝ] (Fin 48 → ℝ) :=
  ∑ k : Fin r, (mul.compl₁₂ (coordR1.symm.toLinearMap ∘ₗ LinearMap.proj k)
    (coordR1.symm.toLinearMap ∘ₗ LinearMap.proj k)).compr₂ coordR2.toLinearMap

/-- `(v, w) ↦ ∑_k v_k w_k` on `R₁^r`, in coordinates (as a continuous bilinear map). -/
def sqB (r : ℕ) : (Fin r → Fin 11 → ℝ) →L[ℝ] (Fin r → Fin 11 → ℝ) →L[ℝ] (Fin 48 → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Fin r → Fin 11 → ℝ) →ₗ[ℝ] (Fin 48 → ℝ)) ≃ₗ[ℝ] _).toLinearMap
      ∘ₗ sqBlin r)

/-- `S_r` in coordinates. -/
def SrC (r : ℕ) : Set (Fin 48 → ℝ) := coordR2 '' {f | IsSumSqLen r f}

/-- `Σ_X` in coordinates. -/
def SigmaC : Set (Fin 48 → ℝ) := coordR2 '' sosCone

lemma sqB_apply (r : ℕ) (v w : Fin r → Fin 11 → ℝ) :
    sqB r v w = coordR2 (∑ k, mul (coordR1.symm (v k)) (coordR1.symm (w k))) := by
  simp [sqB, sqBlin, map_sum]

lemma sqB_symm (r : ℕ) (v w : Fin r → Fin 11 → ℝ) : sqB r v w = sqB r w v := by
  rw [sqB_apply, sqB_apply]
  simp only [mul_symm (coordR1.symm (v _))]

lemma range_sqB_diag (r : ℕ) : Set.range (fun v => sqB r v v) = SrC r := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨∑ k, mul (coordR1.symm (v k)) (coordR1.symm (v k)), ⟨fun k => coordR1.symm (v k), rfl⟩, ?_⟩
    exact (sqB_apply r v v).symm
  · rintro ⟨f, ⟨g, rfl⟩, rfl⟩
    refine ⟨fun k => coordR1 (g k), ?_⟩
    simp only [sqB_apply, LinearEquiv.symm_apply_apply]

/-! ### `S_r` and `Σ_X` -/

lemma isClosed_SrC (r : ℕ) : IsClosed (SrC r) := by
  rw [← range_sqB_diag]
  apply PNTF.HomogeneousProper.isClosed_range (fun v : Fin r → Fin 11 → ℝ => sqB r v v)
  · exact ((sqB r).continuous.comp continuous_id).clm_apply continuous_id
  · intro t x
    simp [smul_smul, sq]
  · intro v hv
    have hv' : sqB r v v = 0 := hv
    rw [sqB_apply] at hv'
    have h0 := coordR2.map_eq_zero_iff.mp hv'
    have := eq_zero_of_sum_mul_self_eq_zero (fun k => coordR1.symm (v k)) h0
    funext k
    have hk := congrFun this k
    simpa using hk

lemma SrC_mono {r s : ℕ} (h : r ≤ s) : SrC r ⊆ SrC s := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, hf.mono h, rfl⟩

lemma SigmaC_eq : SigmaC = SrC 48 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, isSumSqLen_48 f hf, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, ⟨48, hf⟩, rfl⟩

lemma rdt_convex_sosCone : Convex ℝ sosCone := by
  rintro f ⟨r, g, rfl⟩ f' ⟨s, g', rfl⟩ a b ha hb hab
  refine ⟨r + s, Fin.append (fun i => Real.sqrt a • g i) (fun i => Real.sqrt b • g' i), ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, map_smul, LinearMap.smul_apply, smul_smul,
    Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Finset.smul_sum]

lemma convex_SigmaC : Convex ℝ SigmaC :=
  rdt_convex_sosCone.linear_image coordR2.toLinearMap

/-- The span of the products `h_k b` is the set of sums `∑ h_k a_k`. -/
lemma rdq_mem_span_iff {r : ℕ} (h : Fin r → R1) (f : R2) :
    f ∈ Submodule.span ℝ {f | ∃ k b, f = mul (h k) b} ↔
      ∃ a : Fin r → R1, ∑ k, mul (h k) (a k) = f := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, b, rfl⟩ := hx
      refine ⟨Pi.single k b, ?_⟩
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨a', rfl⟩ := hy
      exact ⟨a + a', by simp [Finset.sum_add_distrib]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, by simp [Finset.smul_sum]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨k, a k, rfl⟩

/-- `sqB r` at the coordinates of `h` and `a`. -/
lemma rdq_sqB_coord {r : ℕ} (h a : Fin r → R1) :
    sqB r (fun k => coordR1 (h k)) (fun k => coordR1 (a k)) = coordR2 (∑ k, mul (h k) (a k)) := by
  rw [sqB_apply]
  simp only [LinearEquiv.symm_apply_apply]

/-- If the differential at `h` is surjective, `∑ h_k²` is an interior point of `S_r`. -/
lemma rdq_mem_interior_of_surjective {r : ℕ} (h : Fin r → R1)
    (hsurj : Function.Surjective fun a : Fin r → R1 => ∑ k, mul (h k) (a k)) :
    coordR2 (∑ k, mul (h k) (h k)) ∈ interior (SrC r) := by
  rw [← rdq_sqB_coord, ← range_sqB_diag]
  refine PNTF.QuadraticOpen.mem_interior_range_of_surjective (sqB r) (sqB_symm r) _ fun y => ?_
  obtain ⟨a, ha⟩ := hsurj (coordR2.symm y)
  refine ⟨fun k => coordR1 (a k), ?_⟩
  rw [rdq_sqB_coord]
  simp only at ha
  rw [ha, LinearEquiv.apply_symm_apply]

/-- `S₇` has interior points. -/
lemma interior_SrC_seven_nonempty : (interior (SrC 7)).Nonempty := by
  obtain ⟨h, hsurj⟩ := exists_surjective_differential
  exact ⟨_, rdq_mem_interior_of_surjective h hsurj⟩

/-- An interior point of `Σ_X` is an algebraic interior point. -/
lemma exists_add_smul_mem_sosCone {P : R2} (hP : coordR2 P ∈ interior SigmaC) (f : R2) :
    ∃ ε : ℝ, 0 < ε ∧ P + ε • f ∈ sosCone := by
  have hnhds : SigmaC ∈ nhds (coordR2 P) := mem_interior_iff_mem_nhds.mp hP
  have hcont : Continuous fun ε : ℝ => coordR2 P + ε • coordR2 f := by fun_prop
  have h1 : ∀ᶠ ε in nhds (0 : ℝ), coordR2 P + ε • coordR2 f ∈ SigmaC := by
    apply hcont.continuousAt.eventually_mem (by simpa using hnhds)
  obtain ⟨ε, hε, hpos⟩ := ((eventually_nhdsWithin_of_eventually_nhds h1 :
    ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), _).and self_mem_nhdsWithin).exists
  obtain ⟨x, hx, hxe⟩ := hε
  refine ⟨ε, hpos, ?_⟩
  have : x = P + ε • f := coordR2.injective (by rw [hxe]; simp)
  rwa [← this]

/-! ### First and second order at a point outside the interior of `S_r` -/

/-- First order: if `P = ∑ h_k²` is not an interior point of `S_r`, the differential
`a ↦ 2 ∑ h_k a_k` is not surjective. -/
lemma span_mul_ne_top_of_not_mem_interior {r : ℕ} (h : Fin r → R1)
    (hP : coordR2 (∑ k, mul (h k) (h k)) ∉ interior (SrC r)) :
    Submodule.span ℝ {f | ∃ k b, f = mul (h k) b} ≠ ⊤ := by
  intro htop
  refine hP (rdq_mem_interior_of_surjective h fun f => ?_)
  exact (rdq_mem_span_iff h f).1 (htop ▸ Submodule.mem_top)

/-- A subspace of codimension one is the kernel of a nonzero functional. -/
lemma exists_dual_ker_eq {W : Submodule ℝ R2} (hW : Module.finrank ℝ W = 47) :
    ∃ Λ : Module.Dual ℝ R2, Λ ≠ 0 ∧ LinearMap.ker Λ = W := by
  have : Module.Finite ℝ R2 := Module.finite_of_finrank_pos (by rw [finrank_R2]; norm_num)
  have h1 : Module.finrank ℝ (R2 ⧸ W) = 1 := by
    have := Submodule.finrank_quotient_add_finrank W
    rw [finrank_R2, hW] at this
    omega
  have e : (R2 ⧸ W) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by rw [h1]; simp)
  refine ⟨(e : (R2 ⧸ W) →ₗ[ℝ] ℝ) ∘ₗ W.mkQ, ?_, ?_⟩
  · intro h
    have h2 : Module.finrank ℝ (R2 ⧸ W) = 1 := h1
    obtain ⟨x, hx⟩ : ∃ x : R2 ⧸ W, x ≠ 0 := by
      by_contra hc
      push Not at hc
      have : Subsingleton (R2 ⧸ W) := ⟨fun a b => by rw [hc a, hc b]⟩
      have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := R2 ⧸ W)
      omega
    obtain ⟨y, rfl⟩ := W.mkQ_surjective x
    apply hx
    have := congrArg (fun φ => φ y) h
    simp at this
    simpa using this
  · rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]

/-- Second order (F1): if `P = ∑ h_k²` is not an interior point of `S_r` and the image of the
differential is `ker Λ`, then `Λ(∑ a_k²)` has a constant sign on the syzygies `∑ a_k h_k = 0`. -/
lemma syz_sign_of_not_mem_interior {r : ℕ} (h : Fin r → R1) (Λ : Module.Dual ℝ R2)
    (hΛ : LinearMap.ker Λ = Submodule.span ℝ {f | ∃ k b, f = mul (h k) b})
    (hP : coordR2 (∑ k, mul (h k) (h k)) ∉ interior (SrC r)) :
    (∀ a : Fin r → R1, ∑ k, mul (a k) (h k) = 0 → Λ (∑ k, mul (a k) (a k)) ≤ 0) ∨
      (∀ a : Fin r → R1, ∑ k, mul (a k) (h k) = 0 → 0 ≤ Λ (∑ k, mul (a k) (a k))) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨a₁, ha₁, hpos⟩ := h1
  obtain ⟨a₂, ha₂, hneg⟩ := h2
  apply hP
  rw [← rdq_sqB_coord, ← range_sqB_diag]
  let Λ' : (Fin 48 → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Λ ∘ₗ coordR2.symm.toLinearMap)
  have hΛ' : ∀ y, Λ' y = Λ (coordR2.symm y) := fun y => rfl
  have hsyz : ∀ a : Fin r → R1, ∑ k, mul (a k) (h k) = 0 →
      sqB r (fun k => coordR1 (h k)) (fun k => coordR1 (a k)) = 0 := by
    intro a ha
    rw [rdq_sqB_coord]
    simp_rw [mul_symm (h _)]
    rw [ha, map_zero]
  refine PNTF.QuadraticOpen.mem_interior_range_of_indefinite (sqB r) (sqB_symm r) _ Λ' ?_
    (fun k => coordR1 (a₁ k)) (fun k => coordR1 (a₂ k)) (hsyz a₁ ha₁) (hsyz a₂ ha₂) ?_ ?_
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΛ']
    rw [← LinearMap.mem_ker, hΛ, rdq_mem_span_iff]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨fun k => coordR1.symm (w k), ?_⟩
      rw [sqB_apply, LinearEquiv.symm_apply_apply]
      simp only [LinearEquiv.symm_apply_apply]
    · rintro ⟨a, ha⟩
      refine ⟨fun k => coordR1 (a k), ?_⟩
      rw [rdq_sqB_coord, ha, LinearEquiv.apply_symm_apply]
  · rw [hΛ', rdq_sqB_coord, LinearEquiv.symm_apply_apply]
    exact hpos
  · rw [hΛ', rdq_sqB_coord, LinearEquiv.symm_apply_apply]
    exact hneg

/-! ### Reduction -/

/-- **Reduction of the boundary data to one boundary point.** -/
lemma nonempty_boundaryDataX_of_point {r₀ : ℕ} (h7 : 7 ≤ r₀) (h : Fin r₀ → R1)
    (hbd : coordR2 (∑ k, mul (h k) (h k)) ∉ interior (SrC r₀))
    (hint : coordR2 (∑ k, mul (h k) (h k)) ∈ interior SigmaC)
    (hrank : Module.finrank ℝ (Submodule.span ℝ {f | ∃ k b, f = mul (h k) b}) = 47)
    (hgen : ∑ k, mul (h k) (h k) ∉ ZX) : Nonempty BoundaryDataX := by
  obtain ⟨Λ₀, hne, hker⟩ := exists_dual_ker_eq hrank
  rcases syz_sign_of_not_mem_interior h Λ₀ hker hbd with hs | hs
  · exact ⟨BoundaryDataX.mk r₀ h7 h Λ₀ hne hker (exists_add_smul_mem_sosCone hint) hs hgen⟩
  · refine ⟨BoundaryDataX.mk r₀ h7 h (-Λ₀) (neg_ne_zero.mpr hne) ((LinearMap.ker_neg Λ₀).trans hker)
      (exists_add_smul_mem_sosCone hint) ?_ hgen⟩
    intro a ha
    rw [LinearMap.neg_apply, neg_nonpos]
    exact hs a ha

end PNTF.Fourfold
