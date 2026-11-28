import PNTF.Fourfold

/-!
# The four-point lower bound (Proposition 4.3)

The proof of Proposition 4.3: the four real points `z₁, …, z₄` lie on `X`; the subspace `W ⊆ R₁` of
forms vanishing at them has dimension `7`, and `Sym² W → R₂` is injective. For a basis `w₁, …, w₇`
of `W`, `f = ∑ wᵢ²` is not a sum of six squares: in a representation `f = ∑ⱼ gⱼ²` every `gⱼ`
vanishes at the `z_t`, hence lies in `W`, and comparing coefficients gives `I₇ = ∑ⱼ cⱼ cⱼᵀ`, a
matrix of rank `7`.

* `evalR1`, `evalR2`: evaluation of `R₁`, `R₂` at a real point of `X`.
* `zpt`: the four points; `wT`, `wR`: an explicit basis `w₁, …, w₇` of `W`; `Wsub`: `W`.
* `sym2_injective`: `Sym² W → R₂` is injective. The paper refers to an exact computation; here it
  is checked by evaluating at `28` rational points of `X` (explicit in the proof; the points and the
  coefficients of the linear combinations were found and checked by an exact rational computation).
* `le_of_sum_mul_self_eq`: the rank argument.
* `Wsub_eq_span`: `W` is spanned by `w₁, …, w₇` (a dimension count).
* `exists_not_isSumSqLen_six`: Proposition 4.3.
-/

noncomputable section

open MvPolynomial

namespace PNTF.Fourfold

/-! ### Evaluation at real points of `X` -/

/-- Evaluation `T → ℝ` at `z`, as a linear map. -/
def evalT (z : Fin 3 ⊕ Fin 4 → ℝ) : T →ₗ[ℝ] ℝ := (aeval z).toLinearMap

@[simp] lemma evalT_apply (z : Fin 3 ⊕ Fin 4 → ℝ) (f : T) : evalT z f = eval z f := by
  simp [evalT]

/-- Evaluation of `R₁` at a real point `z` of the cone over `X` (that is, `q(z) = 0`). -/
def evalR1 (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) : R1 →ₗ[ℝ] ℝ :=
  ideal1.liftQ (evalT z ∘ₗ (Bihom 1 1).subtype) fun f hf => by
    obtain ⟨c, _, hcf⟩ := hf
    simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply] at hcf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, evalT_apply, ← hcf,
      map_mul, hz, zero_mul]

/-- Evaluation of `R₂` at a real point `z` of the cone over `X`. -/
def evalR2 (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) : R2 →ₗ[ℝ] ℝ :=
  ideal2.liftQ (evalT z ∘ₗ (Bihom 2 2).subtype) fun f hf => by
    obtain ⟨c, _, hcf⟩ := hf
    simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply] at hcf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, evalT_apply, ← hcf,
      map_mul, hz, zero_mul]

@[simp] lemma evalR1_mk (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) (f : Bihom 1 1) :
    evalR1 z hz (Submodule.Quotient.mk f) = eval z (f : T) := by
  simp [evalR1]

@[simp] lemma evalR2_mk (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) (f : Bihom 2 2) :
    evalR2 z hz (Submodule.Quotient.mk f) = eval z (f : T) := by
  simp [evalR2]

lemma evalR2_mul (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) (a b : R1) :
    evalR2 z hz (mul a b) = evalR1 z hz a * evalR1 z hz b := by
  induction a using Submodule.Quotient.induction_on with
  | H f =>
    induction b using Submodule.Quotient.induction_on with
    | H g => simp [map_mul]

/-- The multiplication of `R` is commutative. -/
lemma mul_symm (a b : R1) : mul a b = mul b a := by
  induction a using Submodule.Quotient.induction_on with
  | H f =>
    induction b using Submodule.Quotient.induction_on with
    | H g =>
      simp only [mul_mk]
      congr 1
      exact Subtype.ext (by simp [mul_comm])

/-- At a real point of `X`, a sum of squares vanishes only if every summand vanishes. -/
lemma evalR1_eq_zero_of_sum (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) {r : ℕ} (g : Fin r → R1)
    (h : evalR2 z hz (∑ j, mul (g j) (g j)) = 0) (j : Fin r) : evalR1 z hz (g j) = 0 := by
  rw [map_sum] at h
  simp only [evalR2_mul] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (evalR1 z hz (g j))).mp h j
    (Finset.mem_univ j)
  exact mul_self_eq_zero.mp this

/-! ### The four points and the subspace `W` -/

/-- The four real points of `X` in Proposition 4.3, as `Sum.elim x y`:
`((1,0,0), (0,1,0,0))`, `((0,1,0), (0,0,1,0))`, `((0,0,1), (1,0,0,0))`, `((1,1,1), (1,-1,0,1))`. -/
def zpt : Fin 4 → Fin 3 ⊕ Fin 4 → ℝ :=
  ![Sum.elim ![1, 0, 0] ![0, 1, 0, 0], Sum.elim ![0, 1, 0] ![0, 0, 1, 0],
    Sum.elim ![0, 0, 1] ![1, 0, 0, 0], Sum.elim ![1, 1, 1] ![1, -1, 0, 1]]

lemma zpt_onX (t : Fin 4) : eval (zpt t) q = 0 := by
  fin_cases t <;> simp [zpt, q, Fin.sum_univ_succ]

lemma xy_mem (i : Fin 3) (j : Fin 4) : (X (.inl i) * X (.inr j) : T) ∈ Bihom 1 1 :=
  mul_mem_Bihom (X_inl_mem i) (X_inr_mem j)

/-- An explicit basis `w₁, …, w₇` of `W`, as bilinear forms (`xᵢ = X (.inl (i-1))`,
`yⱼ = X (.inr (j-1))`): `x₁y₃`, `x₁y₁ - x₂y₁`, `x₂y₁ - x₁y₄`, `x₁y₄ - x₂y₄`, `x₂y₄ - x₃y₄`,
`x₃y₄ + x₂y₂`, `x₂y₂ - x₃y₂`. -/
def wT : Fin 7 → T :=
  ![X (.inl 0) * X (.inr 2),
    X (.inl 0) * X (.inr 0) - X (.inl 1) * X (.inr 0),
    X (.inl 1) * X (.inr 0) - X (.inl 0) * X (.inr 3),
    X (.inl 0) * X (.inr 3) - X (.inl 1) * X (.inr 3),
    X (.inl 1) * X (.inr 3) - X (.inl 2) * X (.inr 3),
    X (.inl 2) * X (.inr 3) + X (.inl 1) * X (.inr 1),
    X (.inl 1) * X (.inr 1) - X (.inl 2) * X (.inr 1)]

lemma wT_mem (i : Fin 7) : wT i ∈ Bihom 1 1 := by
  fin_cases i
  · exact xy_mem 0 2
  · exact sub_mem (xy_mem 0 0) (xy_mem 1 0)
  · exact sub_mem (xy_mem 1 0) (xy_mem 0 3)
  · exact sub_mem (xy_mem 0 3) (xy_mem 1 3)
  · exact sub_mem (xy_mem 1 3) (xy_mem 2 3)
  · exact add_mem (xy_mem 2 3) (xy_mem 1 1)
  · exact sub_mem (xy_mem 1 1) (xy_mem 2 1)

/-- The basis `w₁, …, w₇` of `W`, in `R₁`. -/
def wR (i : Fin 7) : R1 := Submodule.Quotient.mk ⟨wT i, wT_mem i⟩

/-- Evaluation at the four points, `R₁ → ℝ⁴`. -/
def evalMap : R1 →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.pi fun t => evalR1 (zpt t) (zpt_onX t)

/-- `W ⊆ R₁`: the elements of `R₁` vanishing at the four points. -/
def Wsub : Submodule ℝ R1 := LinearMap.ker evalMap

/-! ### The four ingredients -/

/-- The `wᵢ` vanish at the four points. -/
lemma wR_mem_Wsub (i : Fin 7) : wR i ∈ Wsub := by
  rw [Wsub, LinearMap.mem_ker]
  funext t
  fin_cases i <;> fin_cases t <;> simp [evalMap, wR, wT, zpt]

/-- The class of `x_i y_j` in `R₁`. -/
def uxy (i : Fin 3) (j : Fin 4) : R1 :=
  Submodule.Quotient.mk (⟨(X (Sum.inl i) * X (Sum.inr j) : T), xy_mem i j⟩ : Bihom 1 1)

lemma evalMap_uxy (i : Fin 3) (j : Fin 4) (t : Fin 4) :
    evalMap (uxy i j) t = eval (zpt t) (X (Sum.inl i) * X (Sum.inr j) : T) := by
  simp [evalMap, uxy]

/-- Evaluation at the four points is onto `ℝ⁴`. -/
lemma evalMap_surjective : Function.Surjective evalMap := by
  intro a
  refine ⟨a 0 • uxy 0 1 + a 1 • uxy 1 2 + a 2 • uxy 2 0 + (a 3 + a 0 - a 2) • uxy 0 3, ?_⟩
  funext t
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases t <;> simp [evalMap_uxy, zpt]

/-- Evaluating `∑ c_{ik} wᵢ wₖ = 0` at a real point `z` of `X`. -/
lemma sym2Indep_key (c : Fin 7 → Fin 7 → ℝ) (h : ∑ i, ∑ k, c i k • mul (wR i) (wR k) = 0)
    (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) :
    ∑ i, ∑ k, c i k * (eval z (wT i) * eval z (wT k)) = 0 := by
  have := congrArg (evalR2 z hz) h
  simpa [map_sum, map_smul, evalR2_mul, wR, evalR1_mk] using this

/-- `sym2Indep_key` at the point `((x0, x1, x2), (y0, y1, y2, y3))`, written out. -/
lemma sym2Indep_key7 (c : Fin 7 → Fin 7 → ℝ) (h : ∑ i, ∑ k, c i k • mul (wR i) (wR k) = 0)
    (x0 x1 x2 y0 y1 y2 y3 : ℝ) (hz : x0 * y0 + x1 * y1 + x2 * y2 = 0) :
      c 0 0 * ((x0 * y2) * (x0 * y2)) +
      c 0 1 * ((x0 * y2) * (x0 * y0 - x1 * y0)) +
      c 0 2 * ((x0 * y2) * (x1 * y0 - x0 * y3)) +
      c 0 3 * ((x0 * y2) * (x0 * y3 - x1 * y3)) +
      c 0 4 * ((x0 * y2) * (x1 * y3 - x2 * y3)) +
      c 0 5 * ((x0 * y2) * (x2 * y3 + x1 * y1)) +
      c 0 6 * ((x0 * y2) * (x1 * y1 - x2 * y1)) +
      c 1 0 * ((x0 * y0 - x1 * y0) * (x0 * y2)) +
      c 1 1 * ((x0 * y0 - x1 * y0) * (x0 * y0 - x1 * y0)) +
      c 1 2 * ((x0 * y0 - x1 * y0) * (x1 * y0 - x0 * y3)) +
      c 1 3 * ((x0 * y0 - x1 * y0) * (x0 * y3 - x1 * y3)) +
      c 1 4 * ((x0 * y0 - x1 * y0) * (x1 * y3 - x2 * y3)) +
      c 1 5 * ((x0 * y0 - x1 * y0) * (x2 * y3 + x1 * y1)) +
      c 1 6 * ((x0 * y0 - x1 * y0) * (x1 * y1 - x2 * y1)) +
      c 2 0 * ((x1 * y0 - x0 * y3) * (x0 * y2)) +
      c 2 1 * ((x1 * y0 - x0 * y3) * (x0 * y0 - x1 * y0)) +
      c 2 2 * ((x1 * y0 - x0 * y3) * (x1 * y0 - x0 * y3)) +
      c 2 3 * ((x1 * y0 - x0 * y3) * (x0 * y3 - x1 * y3)) +
      c 2 4 * ((x1 * y0 - x0 * y3) * (x1 * y3 - x2 * y3)) +
      c 2 5 * ((x1 * y0 - x0 * y3) * (x2 * y3 + x1 * y1)) +
      c 2 6 * ((x1 * y0 - x0 * y3) * (x1 * y1 - x2 * y1)) +
      c 3 0 * ((x0 * y3 - x1 * y3) * (x0 * y2)) +
      c 3 1 * ((x0 * y3 - x1 * y3) * (x0 * y0 - x1 * y0)) +
      c 3 2 * ((x0 * y3 - x1 * y3) * (x1 * y0 - x0 * y3)) +
      c 3 3 * ((x0 * y3 - x1 * y3) * (x0 * y3 - x1 * y3)) +
      c 3 4 * ((x0 * y3 - x1 * y3) * (x1 * y3 - x2 * y3)) +
      c 3 5 * ((x0 * y3 - x1 * y3) * (x2 * y3 + x1 * y1)) +
      c 3 6 * ((x0 * y3 - x1 * y3) * (x1 * y1 - x2 * y1)) +
      c 4 0 * ((x1 * y3 - x2 * y3) * (x0 * y2)) +
      c 4 1 * ((x1 * y3 - x2 * y3) * (x0 * y0 - x1 * y0)) +
      c 4 2 * ((x1 * y3 - x2 * y3) * (x1 * y0 - x0 * y3)) +
      c 4 3 * ((x1 * y3 - x2 * y3) * (x0 * y3 - x1 * y3)) +
      c 4 4 * ((x1 * y3 - x2 * y3) * (x1 * y3 - x2 * y3)) +
      c 4 5 * ((x1 * y3 - x2 * y3) * (x2 * y3 + x1 * y1)) +
      c 4 6 * ((x1 * y3 - x2 * y3) * (x1 * y1 - x2 * y1)) +
      c 5 0 * ((x2 * y3 + x1 * y1) * (x0 * y2)) +
      c 5 1 * ((x2 * y3 + x1 * y1) * (x0 * y0 - x1 * y0)) +
      c 5 2 * ((x2 * y3 + x1 * y1) * (x1 * y0 - x0 * y3)) +
      c 5 3 * ((x2 * y3 + x1 * y1) * (x0 * y3 - x1 * y3)) +
      c 5 4 * ((x2 * y3 + x1 * y1) * (x1 * y3 - x2 * y3)) +
      c 5 5 * ((x2 * y3 + x1 * y1) * (x2 * y3 + x1 * y1)) +
      c 5 6 * ((x2 * y3 + x1 * y1) * (x1 * y1 - x2 * y1)) +
      c 6 0 * ((x1 * y1 - x2 * y1) * (x0 * y2)) +
      c 6 1 * ((x1 * y1 - x2 * y1) * (x0 * y0 - x1 * y0)) +
      c 6 2 * ((x1 * y1 - x2 * y1) * (x1 * y0 - x0 * y3)) +
      c 6 3 * ((x1 * y1 - x2 * y1) * (x0 * y3 - x1 * y3)) +
      c 6 4 * ((x1 * y1 - x2 * y1) * (x1 * y3 - x2 * y3)) +
      c 6 5 * ((x1 * y1 - x2 * y1) * (x2 * y3 + x1 * y1)) +
      c 6 6 * ((x1 * y1 - x2 * y1) * (x1 * y1 - x2 * y1)) = 0 := by
  have H := sym2Indep_key c h (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3])
    (by simp [q, Fin.sum_univ_succ]; linear_combination hz)
  have e0 : eval (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3]) (wT 0) = x0 * y2 := by
    simp [wT]
  have e1 : eval (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3]) (wT 1) = x0 * y0 - x1 * y0 := by
    simp [wT]
  have e2 : eval (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3]) (wT 2) = x1 * y0 - x0 * y3 := by
    simp [wT]
  have e3 : eval (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3]) (wT 3) = x0 * y3 - x1 * y3 := by
    simp [wT]
  have e4 : eval (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3]) (wT 4) = x1 * y3 - x2 * y3 := by
    simp [wT]
  have e5 : eval (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3]) (wT 5) = x2 * y3 + x1 * y1 := by
    simp [wT]
  have e6 : eval (Sum.elim ![x0, x1, x2] ![y0, y1, y2, y3]) (wT 6) = x1 * y1 - x2 * y1 := by
    simp [wT]
  simp only [Fin.sum_univ_seven, e0, e1, e2, e3, e4, e5, e6] at H
  linear_combination H

/-- `Sym² W → R₂` is injective: if `∑ c_{ik} wᵢ wₖ = 0` in `R₂`, the symmetric part of `c`
vanishes. -/
lemma sym2_injective (c : Fin 7 → Fin 7 → ℝ) (h : ∑ i, ∑ k, c i k • mul (wR i) (wR k) = 0) :
    ∀ i k, c i k + c k i = 0 := by
  -- `E l`: evaluation at the `l`-th point of the certificate.
  have hE :
      (c 0 0 = 0) ∧
      (c 6 6 = 0) ∧
      (c 5 5 = 0) ∧
      (c 3 3 = 0) ∧
      (c 2 2 - c 2 3 - c 3 2 + c 3 3 = 0) ∧
      (c 1 1 - c 1 2 - c 2 1 + c 2 2 = 0) ∧
      (c 3 3 - c 3 4 - c 4 3 + c 4 4 = 0) ∧
      (c 4 4 - c 4 5 - c 5 4 + c 5 5 = 0) ∧
      (c 2 2 - c 2 4 - c 4 2 + c 4 4 = 0) ∧
      (c 3 3 - c 3 5 - c 5 3 + c 5 5 = 0) ∧
      (c 2 2 - c 2 5 - c 5 2 + c 5 5 = 0) ∧
      (c 0 0 - c 0 1 - c 1 0 + c 1 1 = 0) ∧
      (c 0 0 + c 0 1 + c 1 0 + c 1 1 = 0) ∧
      (c 0 0 - c 0 2 - c 2 0 + c 2 2 = 0) ∧
      (c 0 0 - c 0 5 - c 5 0 + c 5 5 = 0) ∧
      (c 0 0 + c 0 2 + c 2 0 + c 2 2 = 0) ∧
      (c 5 5 + 2 * c 5 6 + 2 * c 6 5 + 4 * c 6 6 = 0) ∧
      (4 * c 1 1 - 4 * c 1 3 - 4 * c 3 1 + 4 * c 3 3 = 0) ∧
      (c 0 0 - c 0 2 + c 0 3 - c 2 0 + c 2 2 - c 2 3 + c 3 0 - c 3 2 + c 3 3 = 0) ∧
      (c 4 4 - c 4 5 + c 4 6 - c 5 4 + c 5 5 - c 5 6 + c 6 4 - c 6 5 + c 6 6 = 0) ∧
      (c 2 2 - c 2 5 - c 2 6 - c 5 2 + c 5 5 + c 5 6 - c 6 2 + c 6 5 + c 6 6 = 0) ∧
      (c 0 0 - c 0 2 + c 0 4 - c 2 0 + c 2 2 - c 2 4 + c 4 0 - c 4 2 + c 4 4 = 0) ∧
      (c 0 0 - c 0 1 + c 0 6 - c 1 0 + c 1 1 - c 1 6 + c 6 0 - c 6 1 + c 6 6 = 0) ∧
      (c 0 0 + c 0 1 + c 0 6 + c 1 0 + c 1 1 + c 1 6 + c 6 0 + c 6 1 + c 6 6 = 0) ∧
      (c 1 1 - c 1 2 - c 1 5 - c 2 1 + c 2 2 + c 2 5 - c 5 1 + c 5 2 + c 5 5 = 0) ∧
      (c 0 0 + 2 * c 0 4 - c 0 5 + 2 * c 4 0 + 4 * c 4 4 - 2 * c 4 5 - c 5 0 - 2 * c 5 4 + c 5 5 = 0) ∧
      (c 3 3 + c 3 4 - 2 * c 3 6 + c 4 3 + c 4 4 - 2 * c 4 6 - 2 * c 6 3 - 2 * c 6 4 + 4 * c 6 6 = 0) ∧
      (c 1 1 - c 1 2 + c 1 3 - c 1 4 - c 2 1 + c 2 2 - c 2 3 + c 2 4 + c 3 1 - c 3 2 + c 3 3 - c 3 4 - c 4 1 + c 4 2 - c 4 3 + c 4 4 = 0) :=
    ⟨by linear_combination sym2Indep_key7 c h (-1) 0 0 0 0 (-1) 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 0 (-1) 0 (-1) 0 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) (-1) 0 (-1) 1 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) (-1) 0 (-1) 1 1 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) 0 0 0 0 0 (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) 0 (-1) 0 0 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) 0 0 0 0 (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 0 (-1) 0 0 0 (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) 0 0 0 0 (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) (-1) 0 0 0 (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) (-1) 0 0 0 (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) 0 (-1) (-1) 0 1 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) 0 1 (-1) 0 (-1) 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) (-1) (-1) 0 1 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) (-1) 0 (-1) 1 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) 1 (-1) 0 (-1) 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) 1 0 (-1) (-1) 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) 1 1 (-1) (-1) 0 1 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) 0 0 0 0 (-1) (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 0 (-1) 0 (-1) 0 (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) 0 (-1) 1 0 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) 0 0 0 (-1) (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) 0 (-1) (-1) (-1) 1 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) 0 1 (-1) (-1) (-1) 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) (-1) (-1) (-1) 1 0 (by norm_num),
     by linear_combination sym2Indep_key7 c h (-1) (-1) 1 (-1) 0 (-1) (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 1 2 0 2 (-1) (-1) (by norm_num),
     by linear_combination sym2Indep_key7 c h 0 (-1) 0 (-1) 0 0 (-1) (by norm_num)⟩
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27⟩ := hE
  have u00 : c 0 0 + c 0 0 = 0 := by
    linear_combination 2 * E0
  have u01 : c 0 1 + c 1 0 = 0 := by
    linear_combination (-1/2) * E11 + (1/2) * E12
  have u02 : c 0 2 + c 2 0 = 0 := by
    linear_combination (-1/2) * E13 + (1/2) * E15
  have u03 : c 0 3 + c 3 0 = 0 := by
    linear_combination (-1) * E0 + (-1) * E4 + (-1/2) * E13 + (1/2) * E15 + E18
  have u04 : c 0 4 + c 4 0 = 0 := by
    linear_combination (-1) * E0 + (-1) * E8 + (-1/2) * E13 + (1/2) * E15 + E21
  have u05 : c 0 5 + c 5 0 = 0 := by
    linear_combination E0 + E2 + (-1) * E14
  have u06 : c 0 6 + c 6 0 = 0 := by
    linear_combination (-1) * E1 + (-1/2) * E11 + (-1/2) * E12 + (1/2) * E22 + (1/2) * E23
  have u11 : c 1 1 + c 1 1 = 0 := by
    linear_combination (-2) * E0 + E11 + E12
  have u12 : c 1 2 + c 2 1 = 0 := by
    linear_combination (-2) * E0 + (-1) * E5 + (1/2) * E11 + (1/2) * E12 + (1/2) * E13 + (1/2) * E15
  have u13 : c 1 3 + c 3 1 = 0 := by
    linear_combination (-1) * E0 + E3 + (1/2) * E11 + (1/2) * E12 + (-1/4) * E17
  have u14 : c 1 4 + c 4 1 = 0 := by
    linear_combination E2 + E4 + E5 + E6 + (-1) * E7 + (1/2) * E11 + (1/2) * E12 + (1/2) * E13 + (-1/2) * E14 + (-1/2) * E15 + (-1/4) * E17 + (-1) * E21 + (1/2) * E25 + (-1) * E27
  have u15 : c 1 5 + c 5 1 = 0 := by
    linear_combination (-1) * E0 + 2 * E2 + E5 + (-1) * E10 + (1/2) * E13 + (1/2) * E15 + (-1) * E24
  have u16 : c 1 6 + c 6 1 = 0 := by
    linear_combination (1/2) * E11 + (-1/2) * E12 + (-1/2) * E22 + (1/2) * E23
  have u22 : c 2 2 + c 2 2 = 0 := by
    linear_combination (-2) * E0 + E13 + E15
  have u23 : c 2 3 + c 3 2 = 0 := by
    linear_combination (-1) * E0 + E3 + (-1) * E4 + (1/2) * E13 + (1/2) * E15
  have u24 : c 2 4 + c 4 2 = 0 := by
    linear_combination E2 + (-1) * E7 + E13 + (-1/2) * E14 + (-1) * E21 + (1/2) * E25
  have u25 : c 2 5 + c 5 2 = 0 := by
    linear_combination (-1) * E0 + E2 + (-1) * E10 + (1/2) * E13 + (1/2) * E15
  have u26 : c 2 6 + c 6 2 = 0 := by
    linear_combination (-1) * E1 + (-1/2) * E2 + E10 + (1/2) * E16 + (-1) * E20
  have u33 : c 3 3 + c 3 3 = 0 := by
    linear_combination 2 * E3
  have u34 : c 3 4 + c 4 3 = 0 := by
    linear_combination E0 + E2 + E3 + (-1) * E6 + (-1) * E7 + E8 + (1/2) * E13 + (-1/2) * E14 + (-1/2) * E15 + (-1) * E21 + (1/2) * E25
  have u35 : c 3 5 + c 5 3 = 0 := by
    linear_combination E2 + E3 + (-1) * E9
  have u36 : c 3 6 + c 6 3 = 0 := by
    linear_combination E0 + 5 * E1 + (3/2) * E2 + E3 + (-1/2) * E6 + E8 + (1/2) * E13 + (-1/2) * E14 + (-1/2) * E15 + (-1/2) * E16 + (-1) * E19 + (-1) * E21 + (1/2) * E25 + (-1/2) * E26
  have u44 : c 4 4 + c 4 4 = 0 := by
    linear_combination 2 * E0 + 2 * E2 + (-2) * E7 + 2 * E8 + E13 + (-1) * E14 + (-1) * E15 + (-2) * E21 + E25
  have u45 : c 4 5 + c 5 4 = 0 := by
    linear_combination E0 + 2 * E2 + (-2) * E7 + E8 + (1/2) * E13 + (-1/2) * E14 + (-1/2) * E15 + (-1) * E21 + (1/2) * E25
  have u46 : c 4 6 + c 6 4 = 0 := by
    linear_combination (-3) * E1 + (-1/2) * E2 + (-1) * E7 + (1/2) * E16 + E19
  have u55 : c 5 5 + c 5 5 = 0 := by
    linear_combination 2 * E2
  have u56 : c 5 6 + c 6 5 = 0 := by
    linear_combination (-2) * E1 + (-1/2) * E2 + (1/2) * E16
  have u66 : c 6 6 + c 6 6 = 0 := by
    linear_combination 2 * E1
  have u10 : c 1 0 + c 0 1 = 0 := (add_comm _ _).trans u01
  have u20 : c 2 0 + c 0 2 = 0 := (add_comm _ _).trans u02
  have u21 : c 2 1 + c 1 2 = 0 := (add_comm _ _).trans u12
  have u30 : c 3 0 + c 0 3 = 0 := (add_comm _ _).trans u03
  have u31 : c 3 1 + c 1 3 = 0 := (add_comm _ _).trans u13
  have u32 : c 3 2 + c 2 3 = 0 := (add_comm _ _).trans u23
  have u40 : c 4 0 + c 0 4 = 0 := (add_comm _ _).trans u04
  have u41 : c 4 1 + c 1 4 = 0 := (add_comm _ _).trans u14
  have u42 : c 4 2 + c 2 4 = 0 := (add_comm _ _).trans u24
  have u43 : c 4 3 + c 3 4 = 0 := (add_comm _ _).trans u34
  have u50 : c 5 0 + c 0 5 = 0 := (add_comm _ _).trans u05
  have u51 : c 5 1 + c 1 5 = 0 := (add_comm _ _).trans u15
  have u52 : c 5 2 + c 2 5 = 0 := (add_comm _ _).trans u25
  have u53 : c 5 3 + c 3 5 = 0 := (add_comm _ _).trans u35
  have u54 : c 5 4 + c 4 5 = 0 := (add_comm _ _).trans u45
  have u60 : c 6 0 + c 0 6 = 0 := (add_comm _ _).trans u06
  have u61 : c 6 1 + c 1 6 = 0 := (add_comm _ _).trans u16
  have u62 : c 6 2 + c 2 6 = 0 := (add_comm _ _).trans u26
  have u63 : c 6 3 + c 3 6 = 0 := (add_comm _ _).trans u36
  have u64 : c 6 4 + c 4 6 = 0 := (add_comm _ _).trans u46
  have u65 : c 6 5 + c 5 6 = 0 := (add_comm _ _).trans u56
  intro i k
  fin_cases i <;> fin_cases k <;> assumption

/-- The rank argument: if `Sym² V → R₂` is injective for `V = span(v₁, …, vₙ)` and
`∑ᵢ vᵢ² = ∑ⱼ gⱼ²` with every `gⱼ ∈ V`, then `n ≤ r`. -/
lemma le_of_sum_mul_self_eq {n r : ℕ} (v : Fin n → R1)
    (hv : ∀ c : Fin n → Fin n → ℝ, ∑ i, ∑ k, c i k • mul (v i) (v k) = 0 → ∀ i k, c i k + c k i = 0)
    (g : Fin r → R1) (hg : ∀ j, g j ∈ Submodule.span ℝ (Set.range v))
    (h : ∑ i, mul (v i) (v i) = ∑ j, mul (g j) (g j)) : n ≤ r := by
  have hC : ∀ j, ∃ c : Fin n → ℝ, ∑ i, c i • v i = g j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hg j)
  choose C hC using hC
  -- C j i : coefficient
  have hgg : ∀ j, mul (g j) (g j) = ∑ i, ∑ k, (C j i * C j k) • mul (v i) (v k) := by
    intro j
    rw [← hC j]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  set c : Fin n → Fin n → ℝ := fun i k => (if i = k then 1 else 0) - ∑ j, C j i * C j k with hc
  have h0 : ∑ i, ∑ k, c i k • mul (v i) (v k) = 0 := by
    have e1 : ∑ i, ∑ k, c i k • mul (v i) (v k)
        = ∑ i, mul (v i) (v i) - ∑ j, mul (g j) (g j) := by
      simp only [hc, hgg, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      exact Finset.sum_comm
    rw [e1, h, sub_self]
  have hs := hv c h0
  have hsym : ∀ i k, c i k = c k i := by
    intro i k
    simp only [hc]
    have : (if i = k then (1:ℝ) else 0) = if k = i then 1 else 0 := by
      by_cases h : i = k <;> simp [h, eq_comm]
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hz : ∀ i k, c i k = 0 := fun i k => by
    have := hs i k; rw [← hsym i k] at this; linarith
  let M : Matrix (Fin r) (Fin n) ℝ := Matrix.of C
  have hM : (Matrix.transpose M) * M = 1 := by
    ext i k
    have := hz i k
    simp only [hc] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
    linarith
  have h1 := Matrix.rank_mul_le_left (Matrix.transpose M) M
  rw [hM, Matrix.rank_one] at h1
  have h2 : M.rank ≤ r := by simpa using Matrix.rank_le_height M
  simp at h1
  omega

/-! ### Proposition 4.3 -/

/-- The `wᵢ` are linearly independent in `R₁`. -/
lemma linearIndependent_wR : LinearIndependent ℝ wR := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 : ∑ j, ∑ k, (if k = i then a j else 0) • mul (wR j) (wR k) = 0 := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have key : ∑ j, a j • mul (wR j) (wR i) = mul (∑ j, a j • wR j) (wR i) := by
      simp [map_sum, LinearMap.sum_apply]
    rw [key, ha, map_zero, LinearMap.zero_apply]
  have := sym2_injective (fun j k => if k = i then a j else 0) h0 i i
  simp only [ite_true] at this
  linarith

/-- `W` is spanned by `w₁, …, w₇`: both have dimension `7`. -/
lemma Wsub_eq_span : Wsub = Submodule.span ℝ (Set.range wR) := by
  have : FiniteDimensional ℝ R1 := Module.finite_of_finrank_pos (by rw [finrank_R1]; norm_num)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact wR_mem_Wsub i
  · rw [finrank_span_eq_card linearIndependent_wR, Fintype.card_fin]
    have h1 := LinearMap.finrank_range_add_finrank_ker evalMap
    rw [LinearMap.range_eq_top.mpr evalMap_surjective, finrank_top, Module.finrank_fin_fun,
      finrank_R1] at h1
    change 7 = Module.finrank ℝ (LinearMap.ker evalMap)
    omega

/-- **Proposition 4.3** (four-point lower bound): `py(X) ≥ 7`; that is, some element of `Σ_X` is
not a sum of six squares. -/
theorem exists_not_isSumSqLen_six : ∃ f ∈ sosCone, ¬ IsSumSqLen 6 f := by
  refine ⟨∑ i, mul (wR i) (wR i), ⟨7, wR, rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  have hgW : ∀ j, g j ∈ Submodule.span ℝ (Set.range wR) := by
    intro j
    rw [← Wsub_eq_span]
    show evalMap (g j) = 0
    funext t
    apply evalR1_eq_zero_of_sum (zpt t) (zpt_onX t) g _ j
    rw [← hg, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : evalMap (wR i) t = 0 := congrFun (wR_mem_Wsub i) t
    rw [evalR2_mul]
    have : evalR1 (zpt t) (zpt_onX t) (wR i) = 0 := hi
    rw [this, zero_mul]
  have := le_of_sum_mul_self_eq wR sym2_injective g hgW hg
  omega

end PNTF.Fourfold
