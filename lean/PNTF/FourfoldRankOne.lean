import PNTF.FourfoldF1

/-!
# F1: `V(ℂ)` contains no rank-one matrix

Proof of `BoundaryDataX.no_rank_one`. If `x yᵀ ∈ V(ℂ)` with `x, y ≠ 0`, then `z = (x, y)` lies on
the (complex) cone over `X`, and evaluation at `z` kills `K` (the pairing of `x yᵀ` with a bilinear
form is its value at `z`), hence kills `K R₁ = ker Λ`. So `ev_z = μ Λ` on `R₂` with `μ ≠ 0`, and
for `b₁, b₂` with `Λ(b₁²) < 0 < Λ(b₂²)` the identity `ev_z(b₁b₂)² = ev_z(b₁²) ev_z(b₂²)` gives
`Λ(b₁b₂)² = Λ(b₁²) Λ(b₂²) < 0`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-! ### Bilinear forms -/

lemma rankOne_expXY_apply_inl (i i' : Fin 3) (j : Fin 4) :
    expXY i j (Sum.inl i') = if i = i' then 1 else 0 := by
  simp [expXY, Finsupp.single_apply]

lemma rankOne_expXY_apply_inr (i : Fin 3) (j j' : Fin 4) :
    expXY i j (Sum.inr j') = if j = j' then 1 else 0 := by
  simp [expXY, Finsupp.single_apply]

/-- An exponent of bidegree `(1, 1)` is the exponent of some `x_i y_j`. -/
lemma rankOne_exists_expXY {d : (Fin 3 ⊕ Fin 4) →₀ ℕ} (hd : Finsupp.weight bideg d = (1, 1)) :
    ∃ i j, d = expXY i j := by
  rw [dims_weight_bideg, Prod.mk.injEq, Fin.sum_univ_three, Fin.sum_univ_four] at hd
  obtain ⟨hx, hy⟩ := hd
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ∀ i', d (Sum.inl i') = if i = i' then 1 else 0 := by
    rcases (by omega : (d (.inl 0) = 1 ∧ d (.inl 1) = 0 ∧ d (.inl 2) = 0) ∨
        (d (.inl 0) = 0 ∧ d (.inl 1) = 1 ∧ d (.inl 2) = 0) ∨
        (d (.inl 0) = 0 ∧ d (.inl 1) = 0 ∧ d (.inl 2) = 1)) with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨0, fun i' => by fin_cases i' <;> simp [h0, h1, h2]⟩
    · exact ⟨1, fun i' => by fin_cases i' <;> simp [h0, h1, h2]⟩
    · exact ⟨2, fun i' => by fin_cases i' <;> simp [h0, h1, h2]⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, ∀ j', d (Sum.inr j') = if j = j' then 1 else 0 := by
    rcases (by omega : (d (.inr 0) = 1 ∧ d (.inr 1) = 0 ∧ d (.inr 2) = 0 ∧ d (.inr 3) = 0) ∨
        (d (.inr 0) = 0 ∧ d (.inr 1) = 1 ∧ d (.inr 2) = 0 ∧ d (.inr 3) = 0) ∨
        (d (.inr 0) = 0 ∧ d (.inr 1) = 0 ∧ d (.inr 2) = 1 ∧ d (.inr 3) = 0) ∨
        (d (.inr 0) = 0 ∧ d (.inr 1) = 0 ∧ d (.inr 2) = 0 ∧ d (.inr 3) = 1)) with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact ⟨0, fun j' => by fin_cases j' <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨1, fun j' => by fin_cases j' <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨2, fun j' => by fin_cases j' <;> simp [h0, h1, h2, h3]⟩
    · exact ⟨3, fun j' => by fin_cases j' <;> simp [h0, h1, h2, h3]⟩
  refine ⟨i, j, Finsupp.ext fun a => ?_⟩
  rcases a with i' | j'
  · rw [hi, rankOne_expXY_apply_inl]
  · rw [hj, rankOne_expXY_apply_inr]

lemma rankOne_monomial_expXY (i : Fin 3) (j : Fin 4) (c : ℝ) :
    (monomial (expXY i j) c : T) = C c * (X (Sum.inl i) * X (Sum.inr j)) := by
  rw [expXY, X, X, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one]

/-- The value of a form of bidegree `(1, 1)` at `z` is `∑ f_{ij} z_{x_i} z_{y_j}`. -/
lemma rankOne_aeval_eq {A : Type*} [CommRing A] [Algebra ℝ A] (z : Fin 3 ⊕ Fin 4 → A) {f : T}
    (hf : f ∈ Bihom 1 1) :
    aeval z f =
      ∑ i, ∑ j, algebraMap ℝ A (f.coeff (expXY i j)) * (z (Sum.inl i) * z (Sum.inr j)) := by
  have hsupp : f.support ⊆
      (Finset.univ ×ˢ Finset.univ).image (fun p : Fin 3 × Fin 4 => expXY p.1 p.2) := by
    intro d hd
    rw [mem_support_iff] at hd
    obtain ⟨i, j, rfl⟩ :=
      rankOne_exists_expXY ((mem_weightedHomogeneousSubmodule _ _ _ _).mp hf hd)
    exact Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Finset.sum_subset hsupp (fun d _ hd => by
      rw [notMem_support_iff.mp hd, monomial_zero, map_zero]),
    Finset.sum_image (fun p _ p' _ h => Prod.ext_iff.mpr (pairing_expXY_eq_iff.mp h)),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [rankOne_monomial_expXY]
  simp

/-! ### Complex evaluation on `R₁`, `R₂` -/

/-- Evaluation of `R₁` at a complex point `z` of the cone over `X`. -/
def rankOne_evalR1 (z : Fin 3 ⊕ Fin 4 → ℂ) (hz : aeval z q = 0) : R1 →ₗ[ℝ] ℂ :=
  ideal1.liftQ ((aeval z).toLinearMap ∘ₗ (Bihom 1 1).subtype) fun f hf => by
    obtain ⟨c, _, hcf⟩ := hf
    simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply] at hcf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply, ← hcf, map_mul, hz, zero_mul]

/-- Evaluation of `R₂` at a complex point `z` of the cone over `X`. -/
def rankOne_evalR2 (z : Fin 3 ⊕ Fin 4 → ℂ) (hz : aeval z q = 0) : R2 →ₗ[ℝ] ℂ :=
  ideal2.liftQ ((aeval z).toLinearMap ∘ₗ (Bihom 2 2).subtype) fun f hf => by
    obtain ⟨c, _, hcf⟩ := hf
    simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply] at hcf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply, ← hcf, map_mul, hz, zero_mul]

@[simp] lemma rankOne_evalR1_mk (z : Fin 3 ⊕ Fin 4 → ℂ) (hz : aeval z q = 0) (f : Bihom 1 1) :
    rankOne_evalR1 z hz (Submodule.Quotient.mk f) = aeval z (f : T) := by
  simp [rankOne_evalR1]

@[simp] lemma rankOne_evalR2_mk (z : Fin 3 ⊕ Fin 4 → ℂ) (hz : aeval z q = 0) (f : Bihom 2 2) :
    rankOne_evalR2 z hz (Submodule.Quotient.mk f) = aeval z (f : T) := by
  simp [rankOne_evalR2]

lemma rankOne_evalR2_mul (z : Fin 3 ⊕ Fin 4 → ℂ) (hz : aeval z q = 0) (a b : R1) :
    rankOne_evalR2 z hz (mul a b) = rankOne_evalR1 z hz a * rankOne_evalR1 z hz b := by
  induction a using Submodule.Quotient.induction_on with
  | H f =>
    induction b using Submodule.Quotient.induction_on with
    | H g => simp [map_mul]

/-! ### Linear conditions on `V(ℂ)` -/

/-- A `ℂ`-linear form on `ℂ^{3×4}` vanishing on `V` vanishes on `V(ℂ)`. -/
lemma rankOne_map_VC_eq_zero {Λ : Module.Dual ℝ R2} (φ : Matrix (Fin 3) (Fin 4) ℂ →ₗ[ℂ] ℂ)
    (hφ : ∀ W ∈ Vsub Λ, φ (W.map (algebraMap ℝ ℂ)) = 0) {Z : Matrix (Fin 3) (Fin 4) ℂ}
    (hZ : Z ∈ VC Λ) : φ Z = 0 := by
  have : VC Λ ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr (by rintro _ ⟨W, hW, rfl⟩; exact hφ W hW)
  exact this hZ

/-- `Z ↦ ∑ Z_{ij} c_{ij}` on complex matrices, for a real matrix `c`. -/
def rankOne_pairC (c : Matrix (Fin 3) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 4) ℂ →ₗ[ℂ] ℂ where
  toFun Z := ∑ i, ∑ j, Z i j * (c i j : ℂ)
  map_add' Z₁ Z₂ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a Z := by simp [Finset.mul_sum, mul_assoc]

/-- `Z ↦ Z₁₁ + Z₂₂ + Z₃₃` on complex matrices. -/
def rankOne_trC : Matrix (Fin 3) (Fin 4) ℂ →ₗ[ℂ] ℂ where
  toFun Z := Z 0 0 + Z 1 1 + Z 2 2
  map_add' Z₁ Z₂ := by simp only [Matrix.add_apply]; ring
  map_smul' c Z := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `V` annihilates the representatives of `K`. -/
lemma rankOne_pairT_eq_zero {Λ : Module.Dual ℝ R2} {W : Matrix (Fin 3) (Fin 4) ℝ}
    (hW : W ∈ Vsub Λ) {f : Bihom 1 1} (hf : Submodule.Quotient.mk f ∈ Kker Λ) :
    ∑ i, ∑ j, W i j * (f : T).coeff (expXY i j) = 0 := by
  have := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hW).2 f) hf
  simpa [pairT] using this

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- F1: `V(ℂ)` contains no rank-one matrix. -/
theorem no_rank_one (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    vecMulVec x y ∉ VC B.Λ := by
  intro hZ
  set z : Fin 3 ⊕ Fin 4 → ℂ := Sum.elim x y
  -- `z` lies on the cone over `X`, as `x yᵀ ∈ V(ℂ) ⊆ H(ℂ)`.
  have hq : aeval z q = 0 := by
    have := rankOne_map_VC_eq_zero rankOne_trC (fun W hW => ?_) hZ
    · simpa [rankOne_trC, vecMulVec_apply, q, Fin.sum_univ_three, z] using this
    · have : trq W = 0 := (Submodule.mem_inf.mp hW).1
      simp only [trq, LinearMap.coe_mk, AddHom.coe_mk] at this
      simp [rankOne_trC]
      exact_mod_cast this
  -- Evaluation at `z` kills `K`.
  have hK : ∀ k ∈ Kker B.Λ, rankOne_evalR1 z hq k = 0 := by
    intro k hk
    induction k using Submodule.Quotient.induction_on with
    | H f =>
      have := rankOne_map_VC_eq_zero (rankOne_pairC (of fun i j => (f : T).coeff (expXY i j)))
        (fun W hW => ?_) hZ
      · rw [rankOne_evalR1_mk, rankOne_aeval_eq z f.2]
        simpa [rankOne_pairC, vecMulVec_apply, z, mul_comm, mul_left_comm] using this
      · have := rankOne_pairT_eq_zero hW hk
        simp [rankOne_pairC]
        exact_mod_cast this
  -- Hence it kills `K R₁ = ker Λ`.
  have hker : LinearMap.ker B.Λ ≤ LinearMap.ker (rankOne_evalR2 z hq) := by
    rw [B.ker_eq_span_Kker, Submodule.span_le]
    rintro _ ⟨k, hk, b, rfl⟩
    simp [LinearMap.mem_ker, rankOne_evalR2_mul, hK k hk]
  -- So `Λ(v) ev_z = ev_z(v) Λ` for a fixed `v` with `Λ(v) ≠ 0`.
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp B.Λ_ne_zero
  rw [LinearMap.zero_apply] at hv
  have hprop : ∀ w, (B.Λ v : ℂ) * rankOne_evalR2 z hq w = B.Λ w * rankOne_evalR2 z hq v := by
    intro w
    have h0 : B.Λ v • w - B.Λ w • v ∈ LinearMap.ker B.Λ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
        sub_self]
    have := hker h0
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, Complex.real_smul,
      Complex.real_smul] at this
    linear_combination this
  -- `ev_z(v) ≠ 0`, as `ev_z` does not vanish on `(x_a y_b)²` when `x_a y_b ≠ 0`.
  have hE : rankOne_evalR2 z hq v ≠ 0 := by
    intro hE
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hy
    have h1 := hprop (mul (uxy a b) (uxy a b))
    rw [hE, mul_zero, rankOne_evalR2_mul] at h1
    have h2 : rankOne_evalR1 z hq (uxy a b) = x a * y b := by simp [uxy, z]
    rw [h2] at h1
    have hv' : (B.Λ v : ℂ) ≠ 0 := by exact_mod_cast hv
    exact mul_ne_zero hv' (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero ha hb)) h1
  -- Compare `ev_z(b₁ b₂)² = ev_z(b₁²) ev_z(b₂²)` with `Λ(b₁ b₂)² ≥ 0 > Λ(b₁²) Λ(b₂²)`.
  obtain ⟨⟨b₁, hn⟩, ⟨b₂, hp⟩⟩ := B.exists_neg_and_pos
  have h11 := hprop (mul b₁ b₁)
  have h22 := hprop (mul b₂ b₂)
  have h12 := hprop (mul b₁ b₂)
  rw [rankOne_evalR2_mul] at h11 h22 h12
  have key : (((B.Λ (mul b₁ b₂)) ^ 2 - B.Λ (mul b₁ b₁) * B.Λ (mul b₂ b₂) : ℝ) : ℂ) *
      rankOne_evalR2 z hq v ^ 2 = 0 := by
    push_cast
    linear_combination (-(B.Λ (mul b₁ b₂) * rankOne_evalR2 z hq v +
        B.Λ v * (rankOne_evalR1 z hq b₁ * rankOne_evalR1 z hq b₂))) * h12 +
      (B.Λ v * (rankOne_evalR1 z hq b₂ * rankOne_evalR1 z hq b₂)) * h11 +
      (B.Λ (mul b₁ b₁) * rankOne_evalR2 z hq v) * h22
  have key' := (mul_eq_zero.mp key).resolve_right (pow_ne_zero 2 hE)
  rw [Complex.ofReal_eq_zero] at key'
  nlinarith [sq_nonneg (B.Λ (mul b₁ b₂)), mul_neg_of_neg_of_pos hn hp]

end BoundaryDataX

end PNTF.Fourfold
