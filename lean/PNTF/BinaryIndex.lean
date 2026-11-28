import PNTF.Apolar
import PNTF.Signature

/-!
# The binary index lemma (Theorem 2.1) and graded binary factorization (Lemma 3.1)

* `PNTF.graded_binary_factorization` (Lemma 3.1): a Hermitian matrix of complex binary forms with
  `Π_{ij}` of degree `k_i + k_j`, positive definite at every nonzero real point, factors as
  `Π = C^* C` with column `i` of `C` of degree `k_i`.
* `PNTF.binary_index_lemma` (Theorem 2.1): for a positive semidefinite symmetric matrix `Π` of real
  binary forms of degrees `k_i + k_j`, the form `q(e) = L(∑ Π_{ij} e_i e_j)` on `⊕_i S_{d-k_i}`
  satisfies `pos(q) ≤ s · pos(Q_L)` and `neg(q) ≤ s · neg(Q_L)`.
-/

noncomputable section

open MvPolynomial
open scoped ComplexOrder

namespace PNTF

/-! ### Lemma 3.1 -/

/-- Complex binary forms: `ℂ[x₁, x₂]`. -/
abbrev BC : Type := MvPolynomial (Fin 2) ℂ

/-- Complex conjugation of coefficients on `ℂ[x₁, x₂]`. -/
def conjBC : BC →+* BC := MvPolynomial.map (starRingEnd ℂ)

section Lemma31

open scoped Matrix


/-! ### Roots and the factor theorem for binary forms -/

section Field

variable {K : Type*} [Field K]

lemma weight_one_fin_two (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- A binary form of degree `n` whose coefficient at `d` is nonzero has `d 0 + d 1 = n`. -/
lemma add_eq_of_coeff_ne_zero_of_isHomogeneous {F : MvPolynomial (Fin 2) K} {n : ℕ}
    (hF : F.IsHomogeneous n) {d : Fin 2 →₀ ℕ} (hd : F.coeff d ≠ 0) : d 0 + d 1 = n := by
  rw [← weight_one_fin_two]
  exact hF hd

/-- A binary form vanishing at `(0, 1)` is divisible by `X 0`. -/
lemma exists_eq_X_zero_mul_of_eval_eq_zero {F : MvPolynomial (Fin 2) K} {n : ℕ}
    (hF : F.IsHomogeneous n) (h0 : eval ![0, 1] F = 0) :
    ∃ H : MvPolynomial (Fin 2) K, H.IsHomogeneous (n - 1) ∧ F = X 0 * H := by
  classical
  have key : ∀ d : Fin 2 →₀ ℕ, d 0 = 0 → F.coeff d = 0 := by
    intro d hd
    by_contra hne
    have hdeg := add_eq_of_coeff_ne_zero_of_isHomogeneous hF hne
    apply hne
    rw [← h0, eval_eq', Finset.sum_eq_single d]
    · simp [Fin.prod_univ_two, hd]
    · intro b hb hbd
      have hb0 : b 0 ≠ 0 := by
        intro hb0
        have hbdeg := add_eq_of_coeff_ne_zero_of_isHomogeneous hF (mem_support_iff.mp hb)
        apply hbd
        ext i
        fin_cases i <;> simp <;> omega
      simp [Fin.prod_univ_two, zero_pow hb0]
    · intro hd'
      exact absurd (mem_support_iff.mpr hne) hd'
  refine ⟨F.divMonomial (Finsupp.single 0 1), ?_, ?_⟩
  · intro d hd
    rw [coeff_divMonomial] at hd
    have h := add_eq_of_coeff_ne_zero_of_isHomogeneous hF hd
    rw [weight_one_fin_two]
    simp at h
    omega
  · have hmod : F.modMonomial (Finsupp.single 0 1) = 0 := by
      ext d
      rw [show (0 : MvPolynomial (Fin 2) K).coeff d = 0 from rfl]
      by_cases hle : Finsupp.single 0 1 ≤ d
      · exact coeff_modMonomial_of_le _ hle
      · rw [coeff_modMonomial_of_not_le _ hle]
        apply key
        by_contra hd0
        apply hle
        intro i
        fin_cases i
        · simp; omega
        · simp
    conv_lhs => rw [← divMonomial_add_modMonomial_single F 0]
    rw [hmod, add_zero]

/-- Factor theorem for binary forms over an arbitrary field. -/
theorem exists_eq_linear_mul_of_eval_eq_zero_of_field {f : MvPolynomial (Fin 2) K} {n : ℕ}
    (hf : f.IsHomogeneous n) {τ : Fin 2 → K} (hτ : τ ≠ 0) (h0 : eval τ f = 0) :
    ∃ g : MvPolynomial (Fin 2) K,
      g.IsHomogeneous (n - 1) ∧ f = (C (τ 1) * X 0 - C (τ 0) * X 1) * g := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 2 → K, u 0 * τ 1 - u 1 * τ 0 = 1 := by
    by_cases h1 : τ 1 = 0
    · have h0' : τ 0 ≠ 0 := fun h => hτ (by ext i; fin_cases i <;> simp [h, h1])
      exact ⟨![0, -(τ 0)⁻¹], by simp [h1, h0']⟩
    · exact ⟨![(τ 1)⁻¹, 0], by simp [h1]⟩
  have huC : C (u 0) * C (τ 1) - C (u 1) * C (τ 0) = (1 : MvPolynomial (Fin 2) K) := by
    rw [← map_mul, ← map_mul, ← map_sub, hu, map_one]
  -- the substitution `X i ↦ u i X₀ + τ i X₁` and its inverse
  let v : Fin 2 → MvPolynomial (Fin 2) K := fun i => C (u i) * X 0 + C (τ i) * X 1
  let w : Fin 2 → MvPolynomial (Fin 2) K :=
    ![C (τ 1) * X 0 - C (τ 0) * X 1, C (u 0) * X 1 - C (u 1) * X 0]
  have hwv : (aeval w).comp (aeval v) = AlgHom.id K _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · simp [v, w]
      linear_combination (X 0 : MvPolynomial (Fin 2) K) * huC
    · simp [v, w]
      linear_combination (X 1 : MvPolynomial (Fin 2) K) * huC
  have hv : ∀ i, (v i).IsHomogeneous 1 := fun i =>
    (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  have hw : ∀ i, (w i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have hF : (aeval v f).IsHomogeneous n := by
    simpa using hf.aeval v hv
  have hF0 : eval ![0, 1] (aeval v f) = 0 := by
    have := comp_aeval_apply (f := v) (aeval (R := K) ![(0 : K), 1]) f
    simp only [aeval_eq_eval] at this
    have hfun : (fun i => eval ![(0 : K), 1] (v i)) = τ := by
      ext i
      fin_cases i <;> simp [v]
    rw [this, hfun, h0]
  obtain ⟨H, hH, hFH⟩ := exists_eq_X_zero_mul_of_eval_eq_zero hF hF0
  refine ⟨aeval w H, by simpa using hH.aeval w hw, ?_⟩
  have : f = aeval w (aeval v f) := by
    rw [← AlgHom.comp_apply, hwv, AlgHom.id_apply]
  rw [this, hFH, map_mul, aeval_X]
  rfl

end Field

/-- A homogeneous binary form of positive degree over an algebraically closed field has a
nontrivial zero. -/
theorem exists_ne_zero_eval_eq_zero_of_isHomogeneous_of_isAlgClosed {K : Type*} [Field K]
    [IsAlgClosed K] {f : MvPolynomial (Fin 2) K} {n : ℕ}
    (hf : f.IsHomogeneous n) (hn : 0 < n) : ∃ τ : Fin 2 → K, τ ≠ 0 ∧ eval τ f = 0 := by
  classical
  by_contra H
  push Not at H
  -- restriction to a line through a univariate polynomial
  have hres : ∀ (g : Fin 2 → Polynomial K) (t : K),
      (aeval g f).eval t = eval (fun i => (g i).eval t) f := by
    intro g t
    have := comp_aeval_apply (f := g) (Polynomial.aeval (R := K) t) f
    simpa [Polynomial.coe_aeval_eq_eval] using this
  -- a univariate polynomial without roots is constant
  have hconst : ∀ g : Fin 2 → Polynomial K, (∀ t, eval (fun i => (g i).eval t) f ≠ 0) →
      ∀ t, eval (fun i => (g i).eval t) f = eval (fun i => (g i).eval 0) f := by
    intro g hg t
    have hdeg : (aeval g f).degree = 0 := by
      by_contra hd
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
      exact hg x (by rw [← hres]; exact hx)
    rw [← hres, ← hres, Polynomial.eq_C_of_degree_eq_zero hdeg]
    simp
  have e1 : ∀ t : K, (fun i => Polynomial.eval t (![Polynomial.X, 1] i)) = ![t, 1] := by
    intro t; ext i; fin_cases i <;> simp
  have e2 : ∀ t : K, (fun i => Polynomial.eval t (![1, Polynomial.X] i)) = ![1, t] := by
    intro t; ext i; fin_cases i <;> simp
  have h1 : ∀ t : K, eval ![t, 1] f = eval ![0, 1] f := by
    intro t
    have := hconst ![Polynomial.X, 1]
      (fun s => by rw [e1]; exact H _ (by intro h; simpa using congrFun h 1)) t
    rwa [e1, e1] at this
  have h2 : ∀ t : K, eval ![1, t] f = eval ![1, 0] f := by
    intro t
    have := hconst ![1, Polynomial.X]
      (fun s => by rw [e2]; exact H _ (by intro h; simpa using congrFun h 0)) t
    rwa [e2, e2] at this
  have hc : eval ![(0 : K), 1] f ≠ 0 := H _ (by intro h; simpa using congrFun h 1)
  have hcd : eval ![(1 : K), 0] f = eval ![0, 1] f := by rw [← h2 1, h1 1]
  have hpow : ∀ s : K, s ≠ 0 → s ^ n = 1 := by
    intro s hs
    have e : (![1, s] : Fin 2 → K) = s • ![s⁻¹, 1] := by
      ext i; fin_cases i <;> simp [hs]
    have := hf.eval_smul s ![s⁻¹, 1]
    rw [← e, h2 s, h1 s⁻¹, hcd] at this
    exact mul_right_cancel₀ hc (this.symm.trans (one_mul _).symm)
  obtain ⟨s, hs⟩ :=
    Infinite.exists_notMem_finset (insert (0 : K) (Polynomial.nthRootsFinset n (1 : K)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset hn] at hs
  exact hs.2 (hpow s hs.1)

/-- A homogeneous binary form of positive degree over `ℂ` has a nontrivial zero. -/
theorem exists_ne_zero_eval_eq_zero_of_isHomogeneous {f : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hf : f.IsHomogeneous n) (hn : 0 < n) : ∃ τ : Fin 2 → ℂ, τ ≠ 0 ∧ eval τ f = 0 :=
  exists_ne_zero_eval_eq_zero_of_isHomogeneous_of_isAlgClosed hf hn

/-- Factor theorem for binary forms: if a binary form `f` of degree `n` vanishes at `τ ≠ 0`, then
`f = l_τ · g` with `l_τ = τ₁ x₀ - τ₀ x₁` (the linear form vanishing at `τ`) and `g` homogeneous of
degree `n - 1`. -/
theorem exists_eq_linear_mul_of_eval_eq_zero {f : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hf : f.IsHomogeneous n) {τ : Fin 2 → ℂ} (hτ : τ ≠ 0) (h0 : eval τ f = 0) :
    ∃ g : MvPolynomial (Fin 2) ℂ,
      g.IsHomogeneous (n - 1) ∧ f = (C (τ 1) * X 0 - C (τ 0) * X 1) * g :=
  exists_eq_linear_mul_of_eval_eq_zero_of_field hf hτ h0

/-! ### Complex conjugation of binary forms -/

lemma conjBC_conjBC (f : BC) : conjBC (conjBC f) = f := by
  have h : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := RingHom.ext fun z => by simp
  simp only [conjBC, MvPolynomial.map_map, h, MvPolynomial.map_id]

lemma conjBC_C (c : ℂ) : conjBC (C c) = C (star c) := map_C _ _

lemma conjBC_X (i : Fin 2) : conjBC (X i) = X i := map_X _ _

lemma IsHomogeneous.conjBC {f : BC} {n : ℕ} (hf : f.IsHomogeneous n) :
    (conjBC f).IsHomogeneous n :=
  hf.map _

lemma eval_conjBC (x : Fin 2 → ℂ) (f : BC) :
    eval (fun i => star (x i)) (conjBC f) = star (eval x f) := by
  rw [show star (eval x f) = starRingEnd ℂ (eval x f) from rfl, map_eval]
  rfl

lemma eval_ofReal_conjBC (a : Fin 2 → ℝ) (f : BC) :
    eval (fun i => (a i : ℂ)) (conjBC f) = star (eval (fun i => (a i : ℂ)) f) := by
  simpa using eval_conjBC (fun i => (a i : ℂ)) f

lemma conjBC_linear (τ : Fin 2 → ℂ) :
    conjBC (C (τ 1) * X 0 - C (τ 0) * X 1) = C (star (τ 1)) * X 0 - C (star (τ 0)) * X 1 := by
  simp [conjBC_C, conjBC_X]

lemma map_eval_conjTranspose {m n : Type*} (a : Fin 2 → ℝ) (E : Matrix m n BC) :
    (E.transpose.map conjBC).map (eval fun i => (a i : ℂ)) =
      (E.map (eval fun i => (a i : ℂ))).conjTranspose := by
  ext i j
  simp [Matrix.conjTranspose_apply, eval_ofReal_conjBC]

/-! ### Homogeneity bookkeeping -/

lemma isHomogeneous_det {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j)) :
    P.det.IsHomogeneous (2 * ∑ i, k i) := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : (∏ i, P (σ i) i).IsHomogeneous (∑ i, (k (σ i) + k i)) :=
    IsHomogeneous.prod _ _ _ fun i _ => hhom _ _
  have hdeg : ∑ i, (k (σ i) + k i) = 2 * ∑ i, k i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ k]
    ring
  rw [hdeg] at hprod
  have hc : (((Equiv.Perm.sign σ : ℤ) : BC)).IsHomogeneous 0 := by
    rw [← map_intCast (C : ℂ →+* BC)]
    exact isHomogeneous_C _ _
  simpa using hc.mul hprod

lemma eval_eq_of_isHomogeneous_zero {f : BC} (hf : f.IsHomogeneous 0) (x y : Fin 2 → ℂ) :
    eval x f = eval y f := by
  by_cases h : f = 0
  · simp [h]
  rw [totalDegree_eq_zero_iff_eq_C.mp (hf.totalDegree h)]
  simp

/-- Column-degree bookkeeping for a product of matrices of forms. -/
lemma isHomogeneous_mul_apply {s : ℕ} (k k' : Fin s → ℕ) (A B : Matrix (Fin s) (Fin s) BC)
    (hA : ∀ a b, (A a b).IsHomogeneous (k b))
    (hB : ∀ b j, B b j ≠ 0 → k b ≤ k' j ∧ (B b j).IsHomogeneous (k' j - k b)) (a j : Fin s) :
    ((A * B) a j).IsHomogeneous (k' j) := by
  rw [Matrix.mul_apply]
  refine IsHomogeneous.sum _ _ _ fun b _ => ?_
  by_cases h : B b j = 0
  · rw [h, mul_zero]
    exact isHomogeneous_zero _ _ _
  · obtain ⟨hle, hB'⟩ := hB b j h
    have := (hA a b).mul hB'
    rwa [Nat.add_sub_cancel' hle] at this

/-! ### The root `τ` is not proportional to a real point -/

/-- If `P` is positive definite at every nonzero real point, then `det P` does not vanish at any
nonzero complex multiple of a nonzero real point. -/
lemma det_eval_smul_ne_zero {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hpd : ∀ a : Fin 2 → ℝ, a ≠ 0 → (P.map (eval fun i => (a i : ℂ))).PosDef)
    (a : Fin 2 → ℝ) (ha : a ≠ 0) (μ : ℂ) (hμ : μ ≠ 0) :
    (P.map (eval (μ • fun i => (a i : ℂ)))).det ≠ 0 := by
  have h : P.map (eval (μ • fun i => (a i : ℂ))) = Matrix.diagonal (fun i => μ ^ k i) *
      P.map (eval fun i => (a i : ℂ)) * Matrix.diagonal (fun i => μ ^ k i) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, (hhom i j).eval_smul,
      pow_add]
    ring
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have h1 : ∏ i, μ ^ k i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hμ
  exact mul_ne_zero (mul_ne_zero h1 (hpd a ha).det_pos.ne') h1

/-- A zero of `det P` is not a complex multiple of a nonzero real point. -/
lemma ne_smul_ofReal_of_det {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hpd : ∀ a : Fin 2 → ℝ, a ≠ 0 → (P.map (eval fun i => (a i : ℂ))).PosDef)
    {τ : Fin 2 → ℂ} (hτ0 : τ ≠ 0) (hτ : (P.map (eval τ)).det = 0) :
    ∀ a : Fin 2 → ℝ, a ≠ 0 → ∀ μ : ℂ, τ ≠ μ • fun i => (a i : ℂ) := by
  intro a ha μ heq
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact hτ0 (by rw [heq, zero_smul])
  exact det_eval_smul_ne_zero k P hhom hpd a ha μ hμ (heq ▸ hτ)

/-- If `τ` is not proportional to a nonzero real point, then `l_τ = τ₁ x₀ - τ₀ x₁` does not vanish
at any nonzero real point. -/
lemma linear_ne_zero_of_real {τ : Fin 2 → ℂ}
    (hτ : ∀ a : Fin 2 → ℝ, a ≠ 0 → ∀ μ : ℂ, τ ≠ μ • fun i => (a i : ℂ))
    (a : Fin 2 → ℝ) (ha : a ≠ 0) : τ 1 * a 0 - τ 0 * a 1 ≠ 0 := by
  intro h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := fun h1 => ha (funext fun i => by fin_cases i <;> simp [h0, h1])
    have h1' : (a 1 : ℂ) ≠ 0 := by exact_mod_cast h1
    apply hτ a ha (τ 1 / a 1)
    have hτ0 : τ 0 = 0 := by
      have : τ 0 * a 1 = 0 := by rw [h0] at h; simpa using h
      exact (mul_eq_zero.mp this).resolve_right h1'
    funext i
    fin_cases i
    · simp [h0, hτ0]
    · simp [h1']
  · have h0' : (a 0 : ℂ) ≠ 0 := by exact_mod_cast h0
    apply hτ a ha (τ 0 / a 0)
    funext i
    fin_cases i
    · simp [h0']
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

/-- If `τ ≠ 0` is not proportional to a nonzero real point, then `l_τ(τ̄) ≠ 0`. -/
lemma linear_conj_ne_zero {τ : Fin 2 → ℂ} (hτ0 : τ ≠ 0)
    (hτ : ∀ a : Fin 2 → ℝ, a ≠ 0 → ∀ μ : ℂ, τ ≠ μ • fun i => (a i : ℂ)) :
    τ 1 * star (τ 0) - τ 0 * star (τ 1) ≠ 0 := by
  intro h
  by_cases h0 : τ 0 = 0
  · have h1 : τ 1 ≠ 0 := fun h1 => hτ0 (funext fun i => by fin_cases i <;> simp [h0, h1])
    apply hτ ![0, 1] (by intro h; simpa using congrFun h 1) (τ 1)
    funext i
    fin_cases i <;> simp [h0]
  · set ρ := τ 1 / τ 0 with hρ
    have hρr : (ρ.re : ℂ) = ρ := by
      rw [← Complex.conj_eq_iff_re, hρ, map_div₀]
      have h0' : (starRingEnd ℂ) (τ 0) ≠ 0 := by simpa using h0
      field_simp
      simp only [Complex.star_def] at h
      linear_combination -h
    apply hτ ![1, ρ.re] (by intro h; simpa using congrFun h 0) (τ 0)
    funext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hρr, hρ]
      field_simp

/-! ### A kernel vector of `P(τ)` and its leading index -/

lemma exists_kernel_vector {s : ℕ} (k : Fin s → ℕ) (M : Matrix (Fin s) (Fin s) ℂ)
    (hM : M.det = 0) :
    ∃ (v : Fin s → ℂ) (i₀ : Fin s), M *ᵥ v = 0 ∧ v i₀ = 1 ∧ ∀ i, v i ≠ 0 → k i ≤ k i₀ := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ k hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmax
  refine ⟨(v i₀)⁻¹ • v, i₀, by rw [Matrix.mulVec_smul, hv, smul_zero], by simp [hi₀],
    fun i hi => hmax i ?_⟩
  simpa [hi₀] using hi

/-- The leading index of a kernel vector of `P(τ)` has positive degree. -/
lemma pos_of_kernel {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hpd : ∀ a : Fin 2 → ℝ, a ≠ 0 → (P.map (eval fun i => (a i : ℂ))).PosDef)
    (τ : Fin 2 → ℂ) (v : Fin s → ℂ) (i₀ : Fin s) (hv : P.map (eval τ) *ᵥ v = 0)
    (hv1 : v i₀ = 1) (hmax : ∀ i, v i ≠ 0 → k i ≤ k i₀) : 0 < k i₀ := by
  by_contra h0
  have hk : ∀ i, v i ≠ 0 → k i = 0 := fun i hi => by have := hmax i hi; omega
  have ha : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 0
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  have hpos := (hpd _ ha).dotProduct_mulVec_pos hv0
  have heq : star v ⬝ᵥ (P.map (eval fun i => ((![1, 0] : Fin 2 → ℝ) i : ℂ)) *ᵥ v) =
      star v ⬝ᵥ (P.map (eval τ) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : v i = 0
    · simp [hi]
    by_cases hj : v j = 0
    · simp [hj]
    have := hhom i j
    rw [hk i hi, hk j hj] at this
    simp only [Matrix.map_apply]
    rw [eval_eq_of_isHomogeneous_zero this _ τ]
  rw [heq, hv, dotProduct_zero] at hpos
  exact lt_irrefl _ hpos

lemma exists_linear_eval_eq_one {τ : Fin 2 → ℂ} (hτ : τ ≠ 0) :
    ∃ ℓ : BC, ℓ.IsHomogeneous 1 ∧ eval τ ℓ = 1 := by
  by_cases h0 : τ 0 = 0
  · have h1 : τ 1 ≠ 0 := fun h1 => hτ (funext fun i => by fin_cases i <;> simp [h0, h1])
    exact ⟨C (τ 1)⁻¹ * X 1, isHomogeneous_C_mul_X _ _, by simp [h1]⟩
  · exact ⟨C (τ 0)⁻¹ * X 0, isHomogeneous_C_mul_X _ _, by simp [h0]⟩

/-! ### The elementary matrices of the reduction step -/

/-- `U` is the identity with column `i₀` replaced by `w` (where `w i₀ = 1`), and `V` is its
inverse. -/
lemma U_mul_V {R : Type*} [CommRing R] {s : ℕ} (i₀ : Fin s) (w : Fin s → R) (hw : w i₀ = 1)
    (U V : Matrix (Fin s) (Fin s) R)
    (hU : ∀ i j, U i j = if j = i₀ then w i else if i = j then 1 else 0)
    (hV : ∀ i j, V i j = if j = i₀ then (if i = i₀ then 1 else -w i) else if i = j then 1 else 0) :
    U * V = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j = i₀
  · subst hj
    rw [Fintype.sum_eq_add_sum_compl j]
    have h : ∀ b ∈ ({j}ᶜ : Finset (Fin s)), U i b * V b j = if i = b then -w b else 0 := by
      intro b hb
      rw [Finset.mem_compl, Finset.mem_singleton] at hb
      by_cases hib : i = b <;> simp [hU, hV, hb, hib]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
    by_cases hi : i = j <;> simp [hU, hV, hi, hw]
  · simp [hU, hV, hj]

/-- The key congruence: `Uᴴ P U = Dᴴ P' D`, where `U` has column `i₀` equal to `w`,
`D = diag(1, …, l, …, 1)` and `P'` is the reduced matrix. -/
lemma conj_U_P_U {s : ℕ} (P : Matrix (Fin s) (Fin s) BC) (hherm : ∀ i j, P j i = conjBC (P i j))
    (i₀ : Fin s) (w q : Fin s → BC) (l r : BC)
    (hq : ∀ i, (P *ᵥ w) i = l * q i) (hr : ∑ i, conjBC (w i) * (P *ᵥ w) i = conjBC l * r * l)
    (U P' : Matrix (Fin s) (Fin s) BC)
    (hU : ∀ i j, U i j = if j = i₀ then w i else if i = j then 1 else 0)
    (hP' : ∀ i j, P' i j = if i = i₀ then (if j = i₀ then r else conjBC (q j))
      else (if j = i₀ then q i else P i j)) :
    U.transpose.map conjBC * P * U =
      (Matrix.diagonal fun i => if i = i₀ then l else 1).transpose.map conjBC * P' *
        Matrix.diagonal fun i => if i = i₀ then l else 1 := by
  have hPU : ∀ a j, (P * U) a j = if j = i₀ then (P *ᵥ w) a else P a j := by
    intro a j
    by_cases hj : j = i₀
    · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, hj]
    · simp [Matrix.mul_apply, hU, hj]
  have hconj : ∀ j, ∑ a, conjBC (w a) * P a j = conjBC l * conjBC (q j) := by
    intro j
    rw [← map_mul, ← hq j]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hherm j a, mul_comm]
  rw [Matrix.diagonal_transpose, Matrix.diagonal_map (map_zero _), Matrix.mul_assoc]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Matrix.map_apply, Matrix.transpose_apply, hU, hPU, hP']
  by_cases hi : i = i₀
  · by_cases hj : j = i₀
    · simpa [hi, hj] using hr
    · simpa [hi, hj] using hconj j
  · by_cases hj : j = i₀
    · simp [hi, hj, hq, mul_comm]
    · simp [hi, hj]

/-- Combining `U V = 1` with the congruence `Uᴴ P U = Dᴴ P' D` gives `P = (D V)ᴴ P' (D V)`. -/
lemma eq_conj_of_conj {s : ℕ} (P P' U V D : Matrix (Fin s) (Fin s) BC) (hUV : U * V = 1)
    (h : U.transpose.map conjBC * P * U = D.transpose.map conjBC * P' * D) :
    P = (D * V).transpose.map conjBC * P' * (D * V) := by
  have key : ∀ A B : Matrix (Fin s) (Fin s) BC,
      (A * B).transpose.map conjBC = B.transpose.map conjBC * A.transpose.map conjBC := by
    intro A B
    rw [Matrix.transpose_mul, Matrix.map_mul]
  calc P = (U * V).transpose.map conjBC * P * (U * V) := by
        rw [hUV, Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
          Matrix.mul_one]
    _ = V.transpose.map conjBC * (U.transpose.map conjBC * P * U) * V := by
        rw [key]
        simp only [Matrix.mul_assoc]
    _ = V.transpose.map conjBC * (D.transpose.map conjBC * P' * D) * V := by rw [h]
    _ = (D * V).transpose.map conjBC * P' * (D * V) := by
        rw [key]
        simp only [Matrix.mul_assoc]

/-- `D V` is invertible at every point where `l` does not vanish. -/
lemma isUnit_D_mul_V_eval {s : ℕ} (i₀ : Fin s) (l : BC) (U V : Matrix (Fin s) (Fin s) BC)
    (hUV : U * V = 1) (x : Fin 2 → ℂ) (hx : eval x l ≠ 0) :
    IsUnit (((Matrix.diagonal fun i => if i = i₀ then l else 1) * V).map (eval x)) := by
  rw [Matrix.map_mul]
  refine IsUnit.mul ?_ ?_
  · rw [Matrix.diagonal_map (map_zero _), Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    by_cases hi : i = i₀
    · simpa [hi] using hx
    · simp [hi]
  · have h : U.map (eval x) * V.map (eval x) = 1 := by
      rw [← Matrix.map_mul, hUV, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse h)

/-- Column degrees of `C' D V`: if column `j` of `C'` has degree `k' j` (with `k' i₀ = k i₀ - 1`
and `k' = k` elsewhere), then column `j` of `C' D V` has degree `k j`. -/
lemma isHomogeneous_mul_D_mul_V {s : ℕ} (k : Fin s → ℕ) (i₀ : Fin s) (hm : 0 < k i₀)
    (w : Fin s → BC) (l : BC) (hw_hom : ∀ i, (w i).IsHomogeneous (k i₀ - k i))
    (hw_le : ∀ i, w i ≠ 0 → k i ≤ k i₀) (hl_hom : l.IsHomogeneous 1)
    (V : Matrix (Fin s) (Fin s) BC)
    (hV : ∀ i j, V i j = if j = i₀ then (if i = i₀ then 1 else -w i) else if i = j then 1 else 0)
    (C' : Matrix (Fin s) (Fin s) BC)
    (hC' : ∀ i j, (C' i j).IsHomogeneous (if j = i₀ then k i₀ - 1 else k j)) (a j : Fin s) :
    ((C' * ((Matrix.diagonal fun i => if i = i₀ then l else 1) * V)) a j).IsHomogeneous (k j) := by
  rw [← Matrix.mul_assoc]
  refine isHomogeneous_mul_apply k k _ V ?_ ?_ a j
  · intro a b
    refine isHomogeneous_mul_apply (fun i => if i = i₀ then k i₀ - 1 else k i) k C' _ hC' ?_ a b
    intro b j hne
    rw [Matrix.diagonal_apply] at hne ⊢
    by_cases hbj : b = j
    · subst hbj
      by_cases hb : b = i₀
      · subst hb
        refine ⟨by simp, ?_⟩
        simpa [show k b - (k b - 1) = 1 by omega] using hl_hom
      · simpa [hb] using isHomogeneous_one _ _
    · simp [hbj] at hne
  · intro b j hne
    rw [hV] at hne ⊢
    by_cases hj : j = i₀
    · subst hj
      by_cases hb : b = j
      · subst hb
        simpa using isHomogeneous_one _ _
      · simp only [hb, ite_true, ite_false] at hne ⊢
        have hw0 : w b ≠ 0 := fun h => hne (by rw [h, neg_zero])
        exact ⟨hw_le b hw0, (hw_hom b).neg⟩
    · by_cases hbj : b = j
      · subst hbj
        simpa [hj] using isHomogeneous_one _ _
      · simp [hj, hbj] at hne

/-! ### The reduction step -/

/-- The algebraic half of the reduction step: from the data `i₀, w, q, l, r` produce a reduced
matrix `P'` (with the degree of index `i₀` lowered by one) and a matrix `E` with `P = Eᴴ P' E`. -/
lemma reduction_of_data {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hherm : ∀ i j, P j i = conjBC (P i j))
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hpd : ∀ a : Fin 2 → ℝ, a ≠ 0 → (P.map (eval fun i => (a i : ℂ))).PosDef)
    (i₀ : Fin s) (w q : Fin s → BC) (l r : BC) (hm : 0 < k i₀) (hw : w i₀ = 1)
    (hw_hom : ∀ i, (w i).IsHomogeneous (k i₀ - k i)) (hw_le : ∀ i, w i ≠ 0 → k i ≤ k i₀)
    (hl_hom : l.IsHomogeneous 1)
    (hl : ∀ a : Fin 2 → ℝ, a ≠ 0 → eval (fun i => (a i : ℂ)) l ≠ 0)
    (hq_hom : ∀ i, (q i).IsHomogeneous (k i + k i₀ - 1)) (hq : ∀ i, (P *ᵥ w) i = l * q i)
    (hr_hom : r.IsHomogeneous (2 * k i₀ - 2)) (hr_conj : conjBC r = r)
    (hr : ∑ i, conjBC (w i) * (P *ᵥ w) i = conjBC l * r * l) :
    ∃ (k' : Fin s → ℕ) (P' E : Matrix (Fin s) (Fin s) BC), ∑ i, k' i < ∑ i, k i ∧
      (∀ i j, P' j i = conjBC (P' i j)) ∧ (∀ i j, (P' i j).IsHomogeneous (k' i + k' j)) ∧
      (∀ a : Fin 2 → ℝ, a ≠ 0 → (P'.map (eval fun i => (a i : ℂ))).PosDef) ∧
      P = E.transpose.map conjBC * P' * E ∧
      ∀ C' : Matrix (Fin s) (Fin s) BC, (∀ i j, (C' i j).IsHomogeneous (k' j)) →
        ∀ i j, ((C' * E) i j).IsHomogeneous (k j) := by
  let U : Matrix (Fin s) (Fin s) BC :=
    Matrix.of fun i j => if j = i₀ then w i else if i = j then 1 else 0
  let V : Matrix (Fin s) (Fin s) BC :=
    Matrix.of fun i j => if j = i₀ then (if i = i₀ then 1 else -w i) else if i = j then 1 else 0
  let P' : Matrix (Fin s) (Fin s) BC := Matrix.of fun i j =>
    if i = i₀ then (if j = i₀ then r else conjBC (q j)) else (if j = i₀ then q i else P i j)
  have hUV : U * V = 1 := U_mul_V i₀ w hw U V (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin s) (Fin s) BC,
      E = (Matrix.diagonal fun i => if i = i₀ then l else 1) * V := ⟨_, rfl⟩
  have hPE : P = E.transpose.map conjBC * P' * E := by
    rw [hE]
    exact eq_conj_of_conj P P' U V _ hUV
      (conj_U_P_U P hherm i₀ w q l r hq hr U P' (fun _ _ => rfl) (fun _ _ => rfl))
  refine ⟨fun i => if i = i₀ then k i₀ - 1 else k i, P', E, ?_, ?_, ?_, ?_, hPE, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ k (Finset.mem_univ i₀)]
    have : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then k i₀ - 1 else k x) =
        ∑ x ∈ Finset.univ.erase i₀, k x :=
      Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [this]
    simp only [ite_true]
    omega
  · intro i j
    simp only [P', Matrix.of_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;>
      simp [hi, hj, hr_conj, conjBC_conjBC, hherm i j]
  · intro i j
    simp only [P', Matrix.of_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · simp only [hi, hj, ite_true]
      convert hr_hom using 1
      omega
    · simp only [hi, hj, ite_true, ite_false]
      convert IsHomogeneous.conjBC (hq_hom j) using 1
      omega
    · simp only [hi, hj, ite_true, ite_false]
      convert hq_hom i using 1
      omega
    · simp only [hi, hj, ite_false]
      exact hhom i j
  · intro a ha
    have hunit : IsUnit (E.map (eval fun i => (a i : ℂ))) := by
      rw [hE]
      exact isUnit_D_mul_V_eval i₀ l U V hUV _ (hl a ha)
    have h := congrArg (fun M => M.map (eval fun i => (a i : ℂ))) hPE
    rw [Matrix.map_mul, Matrix.map_mul, map_eval_conjTranspose] at h
    refine (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mp ?_
    rw [Matrix.star_eq_conjTranspose, ← h]
    exact hpd a ha
  · intro C' hC' i j
    rw [hE]
    exact isHomogeneous_mul_D_mul_V k i₀ hm w l hw_hom hw_le hl_hom V (fun _ _ => rfl) C' hC' i j

/-- The analytic half of the reduction step: a nontrivial zero `τ` of `det P`, a kernel vector of
`P(τ)` lifted to a vector of forms `w`, and the factorizations `P w = l_τ q`,
`wᴴ P w = l̄_τ r l_τ`. -/
lemma exists_reduction_data {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hherm : ∀ i j, P j i = conjBC (P i j))
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hpd : ∀ a : Fin 2 → ℝ, a ≠ 0 → (P.map (eval fun i => (a i : ℂ))).PosDef)
    (hK : 0 < ∑ i, k i) :
    ∃ (i₀ : Fin s) (w q : Fin s → BC) (l r : BC), 0 < k i₀ ∧ w i₀ = 1 ∧
      (∀ i, (w i).IsHomogeneous (k i₀ - k i)) ∧ (∀ i, w i ≠ 0 → k i ≤ k i₀) ∧
      l.IsHomogeneous 1 ∧ (∀ a : Fin 2 → ℝ, a ≠ 0 → eval (fun i => (a i : ℂ)) l ≠ 0) ∧
      (∀ i, (q i).IsHomogeneous (k i + k i₀ - 1)) ∧ (∀ i, (P *ᵥ w) i = l * q i) ∧
      r.IsHomogeneous (2 * k i₀ - 2) ∧ conjBC r = r ∧
      ∑ i, conjBC (w i) * (P *ᵥ w) i = conjBC l * r * l := by
  classical
  -- a nontrivial zero `τ` of `det P`
  obtain ⟨τ, hτ0, hτ⟩ :=
    exists_ne_zero_eval_eq_zero_of_isHomogeneous (isHomogeneous_det k P hhom) (by omega)
  have hdet : (P.map (eval τ)).det = 0 := by rw [← hτ, RingHom.map_det]; rfl
  have hnr := ne_smul_ofReal_of_det k P hhom hpd hτ0 hdet
  set l : BC := C (τ 1) * X 0 - C (τ 0) * X 1 with hl_def
  have hl_hom : l.IsHomogeneous 1 := (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have hl_eval : ∀ x : Fin 2 → ℂ, eval x l = τ 1 * x 0 - τ 0 * x 1 := fun x => by simp [hl_def]
  have hl_real : ∀ a : Fin 2 → ℝ, a ≠ 0 → eval (fun i => (a i : ℂ)) l ≠ 0 := fun a ha => by
    rw [hl_eval]
    exact linear_ne_zero_of_real hnr a ha
  have hl_conj : eval (fun i => star (τ i)) l ≠ 0 := by
    rw [hl_eval]
    exact linear_conj_ne_zero hτ0 hnr
  have hlτ : eval τ l = 0 := by rw [hl_eval]; ring
  have hl0 : l ≠ 0 := fun h =>
    hl_real ![1, 0] (by intro h; simpa using congrFun h 0) (by rw [h, map_zero])
  have hcl0 : conjBC l ≠ 0 := fun h => hl0 (by rw [← conjBC_conjBC l, h, map_zero])
  -- a kernel vector `v` with leading index `i₀`
  obtain ⟨v, i₀, hv, hv1, hmax⟩ := exists_kernel_vector k _ hdet
  have hm : 0 < k i₀ := pos_of_kernel k P hhom hpd τ v i₀ hv hv1 hmax
  -- the vector of forms `w` lifting `v`
  obtain ⟨ℓ, hℓ_hom, hℓτ⟩ := exists_linear_eval_eq_one hτ0
  set w : Fin s → BC := fun i => C (v i) * ℓ ^ (k i₀ - k i) with hw_def
  have hw_hom : ∀ i, (w i).IsHomogeneous (k i₀ - k i) := fun i => by
    simpa using (isHomogeneous_C _ (v i)).mul (hℓ_hom.pow (k i₀ - k i))
  have hw_le : ∀ i, w i ≠ 0 → k i ≤ k i₀ := fun i hi =>
    hmax i fun h => hi (by simp [hw_def, h])
  have hw1 : w i₀ = 1 := by simp [hw_def, hv1]
  have hw_eval : ∀ i, eval τ (w i) = v i := fun i => by simp [hw_def, hℓτ]
  -- `P w` vanishes at `τ`
  have hPw_hom : ∀ i, ((P *ᵥ w) i).IsHomogeneous (k i + k i₀) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    by_cases hj : w j = 0
    · rw [hj, mul_zero]
      exact isHomogeneous_zero _ _ _
    · have := (hhom i j).mul (hw_hom j)
      have hle := hw_le j hj
      convert this using 1
      omega
  have hPw_eval : ∀ i, eval τ ((P *ᵥ w) i) = 0 := by
    intro i
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hw_eval]
    exact this
  choose q hq_hom hq using fun i =>
    exists_eq_linear_mul_of_eval_eq_zero (hPw_hom i) hτ0 (hPw_eval i)
  -- `F = wᴴ P w` is real and divisible by `l` and `l̄`
  set G : BC := ∑ i, conjBC (w i) * q i with hG_def
  have hF : ∑ i, conjBC (w i) * (P *ᵥ w) i = l * G := by
    simp only [hG_def, Finset.mul_sum, hq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hG_hom : G.IsHomogeneous (2 * k i₀ - 1) := by
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    by_cases hi : w i = 0
    · rw [hi, map_zero, zero_mul]
      exact isHomogeneous_zero _ _ _
    · have := (IsHomogeneous.conjBC (hw_hom i)).mul (hq_hom i)
      have hle := hw_le i hi
      convert this using 1
      omega
  have hF_conj : conjBC (∑ i, conjBC (w i) * (P *ᵥ w) i) = ∑ i, conjBC (w i) * (P *ᵥ w) i := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, conjBC_conjBC, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hherm]
    ring
  have hGc : eval (fun i => star (τ i)) G = 0 := by
    have h1 : eval (fun i => star (τ i)) (l * G) = 0 := by
      rw [← hF, ← hF_conj, eval_conjBC, hF, map_mul, hlτ, zero_mul, star_zero]
    rw [map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hl_conj
  have hτc : (fun i => star (τ i)) ≠ 0 := fun h =>
    hτ0 (funext fun i => by simpa using congrFun h i)
  obtain ⟨r, hr_hom, hGr⟩ := exists_eq_linear_mul_of_eval_eq_zero hG_hom hτc hGc
  have hGr' : G = conjBC l * r := by
    rw [hGr, hl_def, conjBC_linear]
  have hr : ∑ i, conjBC (w i) * (P *ᵥ w) i = conjBC l * r * l := by
    rw [hF, hGr']
    ring
  have hr_conj : conjBC r = r := by
    have h := hF_conj
    rw [hr, map_mul, map_mul, conjBC_conjBC] at h
    have h2 : (conjBC l * l) * (conjBC r - r) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hcl0 hl0))
  refine ⟨i₀, w, q, l, r, hm, hw1, hw_hom, hw_le, hl_hom, hl_real, hq_hom, hq, ?_, hr_conj, hr⟩
  simpa [show 2 * k i₀ - 1 - 1 = 2 * k i₀ - 2 by omega] using hr_hom

/-! ### The base case and the main theorem -/

lemma eq_C_eval_of_isHomogeneous_zero {f : BC} (hf : f.IsHomogeneous 0) (x : Fin 2 → ℂ) :
    f = C (eval x f) := by
  by_cases h : f = 0
  · simp [h]
  have hC := totalDegree_eq_zero_iff_eq_C.mp (hf.totalDegree h)
  rw [hC]
  simp

/-- Base case: all `k i = 0`, so `P` is a constant positive definite matrix. -/
lemma graded_binary_factorization_base {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hpd : ∀ a : Fin 2 → ℝ, a ≠ 0 → (P.map (eval fun i => (a i : ℂ))).PosDef)
    (hK : ∑ i, k i = 0) :
    ∃ C : Matrix (Fin s) (Fin s) BC,
      (∀ i j, (C i j).IsHomogeneous (k j)) ∧ P = C.transpose.map conjBC * C := by
  have hk : ∀ i, k i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hK) i (Finset.mem_univ i)
  have ha : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 0
  set P₀ := P.map (eval fun i => ((![1, 0] : Fin 2 → ℝ) i : ℂ)) with hP₀
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin s) (Fin s) ℂ, P₀ = B.conjTranspose * B := by
    open scoped MatrixOrder in
    refine ⟨CFC.sqrt P₀, ?_⟩
    have h0 : 0 ≤ P₀ := (hpd _ ha).posSemidef.nonneg
    have hsa : IsSelfAdjoint (CFC.sqrt P₀) := (CFC.sqrt_nonneg P₀).isSelfAdjoint
    rw [← Matrix.star_eq_conjTranspose, hsa.star_eq, CFC.sqrt_mul_sqrt_self P₀ h0]
  refine ⟨B.map C, fun i j => by rw [hk j]; exact isHomogeneous_C _ _, ?_⟩
  refine Matrix.ext fun i j => ?_
  have hij : P i j = C (P₀ i j) :=
    eq_C_eval_of_isHomogeneous_zero (by simpa [hk] using hhom i j) _
  rw [hij, hB]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, conjBC_C, map_sum]

/-- **Lemma 3.1** (graded binary factorization). Let `Π = (Π_{ij})` be a Hermitian `s × s` matrix
whose `(i, j)` entry is a complex binary form of degree `k_i + k_j`. If `Π(a)` is positive definite
for every real `a ∈ ℝ² \ {0}`, then `Π = C^* C` for an `s × s` matrix `C` of complex binary forms
whose column `j` has degree `k_j`. -/
theorem graded_binary_factorization {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) BC)
    (hherm : ∀ i j, P j i = conjBC (P i j))
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hpd : ∀ a : Fin 2 → ℝ, a ≠ 0 → (P.map (eval fun i => (a i : ℂ))).PosDef) :
    ∃ C : Matrix (Fin s) (Fin s) BC,
      (∀ i j, (C i j).IsHomogeneous (k j)) ∧ P = C.transpose.map conjBC * C := by
  obtain ⟨K, hK⟩ : ∃ K, ∑ i, k i = K := ⟨_, rfl⟩
  induction K using Nat.strong_induction_on generalizing k P with
  | _ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exact graded_binary_factorization_base k P hhom hpd hK
    obtain ⟨i₀, w, q, l, r, hm, hw, hw_hom, hw_le, hl_hom, hl, hq_hom, hq, hr_hom, hr_conj, hr⟩ :=
      exists_reduction_data k P hherm hhom hpd (hK ▸ hpos)
    obtain ⟨k', P', E, hlt, hherm', hhom', hpd', hPE, hdeg⟩ :=
      reduction_of_data k P hherm hhom hpd i₀ w q l r hm hw hw_hom hw_le hl_hom hl hq_hom hq
        hr_hom hr_conj hr
    obtain ⟨C', hC'deg, hC'⟩ := ih _ (hK ▸ hlt) k' P' hherm' hhom' hpd' rfl
    refine ⟨C' * E, hdeg C' hC'deg, ?_⟩
    rw [hPE, hC', Matrix.transpose_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]

end Lemma31

/-! ### Theorem 2.1 -/

/-- A ternary form that only involves `x₁, x₂`, i.e. a binary form in the linear forms `x₁, x₂`. -/
def IsBinary (p : S) : Prop := ∀ m ∈ p.support, m 2 = 0

variable {d : ℕ}

/-- The bilinear form `(e, e') ↦ L(∑_{i,j} Π_{ij} e_i e'_j)` on `E = ⊕_i S_{d - k_i}`. -/
def binaryBilin (L : Functional d) {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) S) :
    LinearMap.BilinForm ℝ (∀ i, Sk (d - k i)) :=
  LinearMap.mk₂ ℝ (fun e e' => ∑ i, ∑ j, L.ev (P i j * (e i : S) * (e' j : S)))
    (fun e₁ e₂ e' => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c e e' => by simp [Finset.mul_sum])
    (fun e e₁ e₂ => by simp [mul_add, Finset.sum_add_distrib])
    (fun c e e' => by simp [Finset.mul_sum])

/-- The quadratic form `q(e) = L(∑_{i,j} Π_{ij} e_i e_j)` on `E = ⊕_i S_{d - k_i}`. -/
def binaryForm (L : Functional d) {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) S) :
    QuadraticForm ℝ (∀ i, Sk (d - k i)) :=
  LinearMap.BilinMap.toQuadraticMap (binaryBilin L k P)

section Theorem21

open Matrix


/-! ### Helper lemmas -/

/-- A real positive definite matrix stays positive definite over `ℂ`. -/
lemma posDef_map_ofReal {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    (M.map ((↑) : ℝ → ℂ)).PosDef := by
  have hsymm : ∀ i j, M j i = M i j := fun i j => by
    simpa using congrFun (congrFun hM.isHermitian i) j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [hsymm]
  obtain ⟨u, v, rfl⟩ : ∃ u v : n → ℝ, x = fun i => (u i : ℂ) + (v i : ℂ) * Complex.I :=
    ⟨fun i => (x i).re, fun i => (x i).im, funext fun i => (Complex.re_add_im (x i)).symm⟩
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact hx (funext fun i => by simp)
  have hS : ∑ i, ∑ j, M i j * (u i * v j - v i * u j) = 0 := by
    have h : ∑ i, ∑ j, M i j * (u i * v j - v i * u j) =
        -∑ i, ∑ j, M i j * (u i * v j - v i * u j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm i j]
      ring
    linarith
  have hsum : star (fun i => (u i : ℂ) + (v i : ℂ) * Complex.I) ⬝ᵥ
      (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (u i : ℂ) + (v i : ℂ) * Complex.I) =
      ((∑ i, ∑ j, M i j * (u i * u j + v i * v j) : ℝ) : ℂ) +
        Complex.I * ((∑ i, ∑ j, M i j * (u i * v j - v i * u j) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
      Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(M i j : ℂ) * v i * v j) * Complex.I_sq
  have hq : ∀ w : n → ℝ, star w ⬝ᵥ (M *ᵥ w) = ∑ i, ∑ j, M i j * (w i * w j) := fun w => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hre : ∑ i, ∑ j, M i j * (u i * u j + v i * v j) =
      star u ⬝ᵥ (M *ᵥ u) + star v ⬝ᵥ (M *ᵥ v) := by
    rw [hq, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, hS, Complex.ofReal_zero, mul_zero, add_zero, Complex.zero_lt_real, hre]
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hu)
      (hM.posSemidef.dotProduct_mulVec_nonneg v)
  · exact add_pos_of_nonneg_of_pos (hM.posSemidef.dotProduct_mulVec_nonneg u)
      (hM.dotProduct_mulVec_pos hv)

/-- A ternary form not involving `x₃` is the image of a polynomial in two variables. -/
lemma exists_rename_of_isBinary {p : S} (hp : IsBinary p) :
    ∃ q : MvPolynomial (Fin 2) ℝ, rename Fin.castSucc q = p := by
  refine exists_rename_eq_of_vars_subset_range p _ (Fin.castSucc_injective 2) fun i hi => ?_
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hi
  obtain ⟨m, hm, hi⟩ := hi
  have h2 : i ≠ 2 := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hi) (hp m hm)
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact absurd rfl h2

/-- Real and imaginary parts of a complex binary form, with homogeneity preserved. -/
lemma exists_re_im (q : BC) : ∃ u v : MvPolynomial (Fin 2) ℝ,
    q = map Complex.ofRealHom u + C Complex.I * map Complex.ofRealHom v ∧
      ∀ n, q.IsHomogeneous n → u.IsHomogeneous n ∧ v.IsHomogeneous n := by
  let u : MvPolynomial (Fin 2) ℝ :=
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange Complex.re Complex.zero_re q.coeff)
  let v : MvPolynomial (Fin 2) ℝ :=
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange Complex.im Complex.zero_im q.coeff)
  have hu : ∀ m, u.coeff m = (q.coeff m).re := fun m => rfl
  have hv : ∀ m, v.coeff m = (q.coeff m).im := fun m => rfl
  refine ⟨u, v, ?_, fun n hn => ⟨fun m hm => hn ?_, fun m hm => hn ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun m => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_map, coeff_map, hu, hv,
      Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe, mul_comm]
    exact (Complex.re_add_im _).symm
  · intro h
    apply hm
    rw [hu, h, Complex.zero_re]
  · intro h
    apply hm
    rw [hv, h, Complex.zero_im]

/-- Uniqueness of the decomposition into real and imaginary parts. -/
lemma re_im_unique {x y x' y' : MvPolynomial (Fin 2) ℝ}
    (h : map Complex.ofRealHom x + C Complex.I * map Complex.ofRealHom y =
      map Complex.ofRealHom x' + C Complex.I * map Complex.ofRealHom y') :
    x = x' ∧ y = y' := by
  have hc : ∀ m, (x.coeff m : ℂ) + Complex.I * y.coeff m =
      x'.coeff m + Complex.I * y'.coeff m := by
    intro m
    have := congrArg (fun p : BC => p.coeff m) h
    simpa [coeff_map, coeff_C_mul] using this
  refine ⟨MvPolynomial.ext _ _ fun m => ?_, MvPolynomial.ext _ _ fun m => ?_⟩
  · simpa using congrArg Complex.re (hc m)
  · simpa using congrArg Complex.im (hc m)

lemma conjBC_map_ofReal (u : MvPolynomial (Fin 2) ℝ) :
    conjBC (map Complex.ofRealHom u) = map Complex.ofRealHom u := by
  rw [conjBC, MvPolynomial.map_map]
  congr 1

lemma conjBC_C_I : conjBC (C Complex.I) = -C Complex.I := by
  simp [conjBC]

/-! ### The real factorization -/

/-- Real form of Lemma 3.1: a symmetric matrix of real binary forms, positive definite at every
real point with `(x₁, x₂) ≠ 0`, is `C₁ᵀ C₁ + C₂ᵀ C₂` with `C₁ᵀ C₂ = C₂ᵀ C₁`, where column `j` of
`C₁` and `C₂` has degree `k j`. -/
theorem exists_real_factorization {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) S)
    (hsymm : P.IsSymm) (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hbin : ∀ i j, IsBinary (P i j))
    (hpd : ∀ a : Fin 3 → ℝ, (a 0 ≠ 0 ∨ a 1 ≠ 0) → (P.map (eval a)).PosDef) :
    ∃ C₁ C₂ : Matrix (Fin s) (Fin s) S,
      (∀ i j, (C₁ i j).IsHomogeneous (k j) ∧ (C₂ i j).IsHomogeneous (k j)) ∧
      P = C₁.transpose * C₁ + C₂.transpose * C₂ ∧
      C₁.transpose * C₂ = C₂.transpose * C₁ := by
  classical
  have hr_inj : Function.Injective (rename Fin.castSucc : MvPolynomial (Fin 2) ℝ → S) :=
    rename_injective _ (Fin.castSucc_injective 2)
  choose P0 hP0 using fun i j => exists_rename_of_isBinary (hbin i j)
  have hP0symm : ∀ i j, P0 j i = P0 i j := fun i j =>
    hr_inj (by rw [hP0, hP0]; exact hsymm.apply i j)
  have hP0hom : ∀ i j, (P0 i j).IsHomogeneous (k i + k j) := fun i j =>
    (IsHomogeneous.rename_isHomogeneous_iff (Fin.castSucc_injective 2)).mp
      (by rw [hP0]; exact hhom i j)
  obtain ⟨Cm, hChom, hCeq⟩ := graded_binary_factorization k
    (Matrix.of fun i j => map Complex.ofRealHom (P0 i j))
    (fun i j => by
      simp only [Matrix.of_apply]
      rw [hP0symm i j, conjBC_map_ofReal])
    (fun i j => (hP0hom i j).map _)
    (fun a ha => by
      have hpt : (![a 0, a 1, 0] : Fin 3 → ℝ) ∘ Fin.castSucc = a := by
        funext i
        fin_cases i <;> rfl
      have h := hpd ![a 0, a 1, 0] (by
        by_contra h
        simp only [not_or, not_not] at h
        obtain ⟨h0, h1⟩ := h
        refine ha (funext fun i => ?_)
        fin_cases i
        · simpa using h0
        · simpa using h1)
      convert posDef_map_ofReal h using 1
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply]
      rw [← hP0 i j, eval_rename, hpt, eval_map, ← Complex.ofRealHom_eq_coe, eval₂_comp]
      rfl)
  choose A B hAB hABhom using fun i j => exists_re_im (Cm i j)
  have hI : (C Complex.I : BC) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  have key : ∀ i j, P0 i j = ∑ l, (A l i * A l j + B l i * B l j) ∧
      0 = ∑ l, (A l i * B l j - B l i * A l j) := by
    intro i j
    apply re_im_unique
    have h := congrFun (congrFun hCeq i) j
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [map_zero, mul_zero, add_zero, h, map_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hAB l i, hAB l j]
    simp only [map_add, map_mul, map_sub, conjBC_map_ofReal, conjBC_C_I]
    linear_combination
      (-(map Complex.ofRealHom (B l i) * map Complex.ofRealHom (B l j))) * hI
  refine ⟨Matrix.of fun i j => rename Fin.castSucc (A i j),
    Matrix.of fun i j => rename Fin.castSucc (B i j), fun i j => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hABhom i j (k j) (hChom i j)
    exact ⟨h1.rename_isHomogeneous, h2.rename_isHomogeneous⟩
  · refine Matrix.ext fun i j => ?_
    rw [← hP0 i j, (key i j).1]
    simp [Matrix.mul_apply, map_sum, map_add, map_mul, Finset.sum_add_distrib]
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← map_mul,
      ← map_sum]
    congr 1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact (key i j).2.symm


/-! ### A matrix identity -/

lemma dotProduct_mulVec_mulVec {R : Type*} [CommRing R] {s : ℕ} (A B : Matrix (Fin s) (Fin s) R)
    (x y : Fin s → R) : (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]

/-- The identity behind the map `G` of Theorem 2.1: if `C₁ᵀ C₂ = C₂ᵀ C₁` then
`‖C₁x - C₂y‖² + ‖C₂x + C₁y‖² = xᵀ Π x + yᵀ Π y` with `Π = C₁ᵀ C₁ + C₂ᵀ C₂`. -/
lemma sq_add_sq_eq_of_comm {R : Type*} [CommRing R] {s : ℕ} (C₁ C₂ : Matrix (Fin s) (Fin s) R)
    (hc : C₁ᵀ * C₂ = C₂ᵀ * C₁) (x y : Fin s → R) :
    (C₁ *ᵥ x - C₂ *ᵥ y) ⬝ᵥ (C₁ *ᵥ x - C₂ *ᵥ y) + (C₂ *ᵥ x + C₁ *ᵥ y) ⬝ᵥ (C₂ *ᵥ x + C₁ *ᵥ y) =
      x ⬝ᵥ ((C₁ᵀ * C₁ + C₂ᵀ * C₂) *ᵥ x) + y ⬝ᵥ ((C₁ᵀ * C₁ + C₂ᵀ * C₂) *ᵥ y) := by
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_mulVec_mulVec, add_mulVec]
  rw [hc]
  ring

/-! ### Theorem 2.1 given a real factorization -/

lemma binaryForm_apply (L : Functional d) {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) S)
    (e : ∀ i, Sk (d - k i)) :
    binaryForm L k P e = L.ev ((fun i => (e i : S)) ⬝ᵥ (P *ᵥ fun i => (e i : S))) := by
  change ∑ i, ∑ j, L.ev (P i j * (e i : S) * (e j : S)) = _
  simp only [← map_sum]
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma QL_apply (L : Functional d) (x : Sk d) : QL L x = L.ev ((x : S) * x) := rfl

/-- `e ↦ C e : ⊕_j S_{d - k_j} → S_d^s`, for a matrix whose column `j` has degree `k j`. -/
private def colMul {s : ℕ} (k : Fin s → ℕ) (hk : ∀ i, k i ≤ d) (C : Matrix (Fin s) (Fin s) S)
    (hC : ∀ i j, (C i j).IsHomogeneous (k j)) : (∀ j, Sk (d - k j)) →ₗ[ℝ] (Fin s → Sk d) :=
  LinearMap.pi fun l =>
    (∑ j, (LinearMap.mulLeft ℝ (C l j)) ∘ₗ (Sk (d - k j)).subtype ∘ₗ LinearMap.proj j).codRestrict
      (Sk d) fun e => by
        rw [LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun j _ => ?_
        have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (hC l j)) (e j).2
        rw [show k j + (d - k j) = d by have := hk j; omega] at this
        exact this

private lemma colMul_apply {s : ℕ} (k : Fin s → ℕ) (hk : ∀ i, k i ≤ d)
    (C : Matrix (Fin s) (Fin s) S) (hC : ∀ i j, (C i j).IsHomogeneous (k j))
    (e : ∀ j, Sk (d - k j)) (l : Fin s) :
    (colMul k hk C hC e l : S) = (C *ᵥ fun j => (e j : S)) l := by
  simp [colMul, mulVec, dotProduct]

/-- The map `G(e, e') = (C₁e - C₂e', C₂e + C₁e')` of the proof of Theorem 2.1. -/
private def mapG {s : ℕ} (k : Fin s → ℕ) (hk : ∀ i, k i ≤ d) (C₁ C₂ : Matrix (Fin s) (Fin s) S)
    (hC₁ : ∀ i j, (C₁ i j).IsHomogeneous (k j)) (hC₂ : ∀ i j, (C₂ i j).IsHomogeneous (k j)) :
    (∀ j, Sk (d - k j)) × (∀ j, Sk (d - k j)) →ₗ[ℝ] (Fin s → Sk d) × (Fin s → Sk d) :=
  (colMul k hk C₁ hC₁ ∘ₗ LinearMap.fst _ _ _ - colMul k hk C₂ hC₂ ∘ₗ LinearMap.snd _ _ _).prod
    (colMul k hk C₂ hC₂ ∘ₗ LinearMap.fst _ _ _ + colMul k hk C₁ hC₁ ∘ₗ LinearMap.snd _ _ _)

private lemma mapG_fst {s : ℕ} (k : Fin s → ℕ) (hk : ∀ i, k i ≤ d)
    (C₁ C₂ : Matrix (Fin s) (Fin s) S) (hC₁ : ∀ i j, (C₁ i j).IsHomogeneous (k j))
    (hC₂ : ∀ i j, (C₂ i j).IsHomogeneous (k j)) (e e' : ∀ j, Sk (d - k j)) :
    (fun l => ((mapG k hk C₁ C₂ hC₁ hC₂ (e, e')).1 l : S)) =
      C₁ *ᵥ (fun j => (e j : S)) - C₂ *ᵥ (fun j => (e' j : S)) := by
  funext l
  simp [mapG, colMul_apply]

private lemma mapG_snd {s : ℕ} (k : Fin s → ℕ) (hk : ∀ i, k i ≤ d)
    (C₁ C₂ : Matrix (Fin s) (Fin s) S) (hC₁ : ∀ i j, (C₁ i j).IsHomogeneous (k j))
    (hC₂ : ∀ i j, (C₂ i j).IsHomogeneous (k j)) (e e' : ∀ j, Sk (d - k j)) :
    (fun l => ((mapG k hk C₁ C₂ hC₁ hC₂ (e, e')).2 l : S)) =
      C₂ *ᵥ (fun j => (e j : S)) + C₁ *ᵥ (fun j => (e' j : S)) := by
  funext l
  simp [mapG, colMul_apply]

lemma pi_QL_apply (L : Functional d) {s : ℕ} (y : Fin s → Sk d) :
    (QuadraticMap.pi fun _ : Fin s => QL L) y =
      L.ev ((fun l => (y l : S)) ⬝ᵥ (fun l => (y l : S))) := by
  rw [QuadraticMap.pi_apply, dotProduct, map_sum]
  rfl

/-- **Theorem 2.1**, the case where `Π = C₁ᵀ C₁ + C₂ᵀ C₂` with `C₁ᵀ C₂ = C₂ᵀ C₁` and column `j`
of `C₁, C₂` of degree `k j` (the paper's `C = C₁ + √-1 C₂` with `C^* C = Π`). -/
theorem binary_index_of_factorization (L : Functional d) {s : ℕ} (k : Fin s → ℕ)
    (hk : ∀ i, k i ≤ d) (C₁ C₂ : Matrix (Fin s) (Fin s) S)
    (hC : ∀ i j, (C₁ i j).IsHomogeneous (k j) ∧ (C₂ i j).IsHomogeneous (k j))
    (hc : C₁ᵀ * C₂ = C₂ᵀ * C₁) :
    sigPos (binaryForm L k (C₁ᵀ * C₁ + C₂ᵀ * C₂)) ≤ s * sigPos (QL L) ∧
      sigNeg (binaryForm L k (C₁ᵀ * C₁ + C₂ᵀ * C₂)) ≤ s * sigNeg (QL L) := by
  have hC₁ : ∀ i j, (C₁ i j).IsHomogeneous (k j) := fun i j => (hC i j).1
  have hC₂ : ∀ i j, (C₂ i j).IsHomogeneous (k j) := fun i j => (hC i j).2
  have hG : (binaryForm L k (C₁ᵀ * C₁ + C₂ᵀ * C₂)).prod (binaryForm L k (C₁ᵀ * C₁ + C₂ᵀ * C₂)) =
      ((QuadraticMap.pi fun _ : Fin s => QL L).prod (QuadraticMap.pi fun _ : Fin s => QL L)).comp
        (mapG k hk C₁ C₂ hC₁ hC₂) := by
    ext ⟨e, e'⟩
    rw [QuadraticMap.prod_apply, QuadraticMap.comp_apply, QuadraticMap.prod_apply,
      pi_QL_apply, pi_QL_apply, mapG_fst, mapG_snd, binaryForm_apply, binaryForm_apply,
      ← map_add, ← map_add, sq_add_sq_eq_of_comm C₁ C₂ hc]
  have hle := sigPos_comp_le
    ((QuadraticMap.pi fun _ : Fin s => QL L).prod (QuadraticMap.pi fun _ : Fin s => QL L))
    (mapG k hk C₁ C₂ hC₁ hC₂)
  have hle' := sigNeg_comp_le
    ((QuadraticMap.pi fun _ : Fin s => QL L).prod (QuadraticMap.pi fun _ : Fin s => QL L))
    (mapG k hk C₁ C₂ hC₁ hC₂)
  rw [← hG, sigPos_prod, sigPos_prod, sigPos_pi (Mᵢ := fun _ => Sk d)] at hle
  rw [← hG, sigNeg_prod, sigNeg_prod, sigNeg_pi (Mᵢ := fun _ => Sk d)] at hle'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle hle'
  constructor <;> omega

/-! ### Binary forms -/

lemma isBinary_iff_vars_subset {p : S} : IsBinary p ↔ p.vars ⊆ {0, 1} := by
  constructor
  · intro hp i hi
    obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).mp hi
    have h2 := hp m hm
    fin_cases i
    · simp
    · simp
    · exact absurd h2 (Finsupp.mem_support_iff.mp him)
  · intro hp m hm
    by_contra h2
    have := hp ((mem_vars_iff_mem_support 2).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h2⟩)
    simp at this

lemma IsBinary.add {p q : S} (hp : IsBinary p) (hq : IsBinary q) : IsBinary (p + q) := by
  rw [isBinary_iff_vars_subset] at *
  exact (vars_add_subset p q).trans (Finset.union_subset hp hq)

lemma IsBinary.smul {p : S} (hp : IsBinary p) (c : ℝ) : IsBinary (c • p) := by
  intro m hm
  exact hp m (support_smul hm)

lemma isBinary_zero : IsBinary (0 : S) := by
  intro m hm
  simp at hm

lemma isBinary_sumSq_pow (n : ℕ) : IsBinary ((X 0 ^ 2 + X 1 ^ 2 : S) ^ n) := by
  rw [isBinary_iff_vars_subset]
  refine (vars_pow _ n).trans ((vars_add_subset _ _).trans (Finset.union_subset ?_ ?_))
  · exact (vars_pow _ 2).trans (by rw [vars_X]; simp)
  · exact (vars_pow _ 2).trans (by rw [vars_X]; simp)

/-! ### The perturbation `Π + ε diag((x₁² + x₂²)^{k_i})` -/

/-- `D = diag((x₁² + x₂²)^{k_i})`. -/
private abbrev diagD {s : ℕ} (k : Fin s → ℕ) : Matrix (Fin s) (Fin s) S :=
  Matrix.diagonal fun i => (X 0 ^ 2 + X 1 ^ 2) ^ (k i)

lemma binaryForm_add_smul (L : Functional d) {s : ℕ} (k : Fin s → ℕ)
    (P D : Matrix (Fin s) (Fin s) S) (ε : ℝ) :
    binaryForm L k (P + ε • D) = binaryForm L k P + ε • binaryForm L k D := by
  ext e
  rw [add_apply, smul_apply, binaryForm_apply, binaryForm_apply,
    binaryForm_apply, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, map_add,
    map_smul, smul_eq_mul]

private lemma perturbed_hyps {s : ℕ} (k : Fin s → ℕ) (P : Matrix (Fin s) (Fin s) S)
    (hsymm : P.IsSymm) (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j))
    (hbin : ∀ i j, IsBinary (P i j)) (hpsd : ∀ a : Fin 3 → ℝ, (P.map (eval a)).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    (P + ε • diagD k).IsSymm ∧
      (∀ i j, ((P + ε • diagD k) i j).IsHomogeneous (k i + k j)) ∧
      (∀ i j, IsBinary ((P + ε • diagD k) i j)) ∧
      ∀ a : Fin 3 → ℝ, (a 0 ≠ 0 ∨ a 1 ≠ 0) → ((P + ε • diagD k).map (eval a)).PosDef := by
  refine ⟨hsymm.add ((Matrix.isSymm_diagonal _).smul ε), fun i j => ?_, fun i j => ?_, ?_⟩
  · rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_C_mul]
    refine (hhom i j).add ?_
    by_cases hij : i = j
    · subst hij
      have h := (isHomogeneous_C (Fin 3) ε).mul
        (((isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 2).add
          (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2)).pow (k i))
      rw [show k i + k i = 0 + 2 * k i by ring]
      simpa [diagD] using h
    · simp only [diagD, Matrix.diagonal_apply_ne _ hij, mul_zero]
      exact isHomogeneous_zero _ _ _
  · rw [Matrix.add_apply, Matrix.smul_apply]
    refine (hbin i j).add (IsBinary.smul ?_ ε)
    by_cases hij : i = j
    · subst hij
      simpa using isBinary_sumSq_pow (k i)
    · simpa [hij] using isBinary_zero
  · intro a ha
    rw [Matrix.map_add _ (map_add _)]
    refine Matrix.PosDef.posSemidef_add (hpsd a) ?_
    have hdiag : (ε • diagD k).map (eval a) =
        Matrix.diagonal fun i => ε * (a 0 ^ 2 + a 1 ^ 2) ^ (k i) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [smul_eq_C_mul]
      · simp [hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i
    have : 0 < a 0 ^ 2 + a 1 ^ 2 := by
      rcases ha with h | h
      · have := pow_pos (abs_pos.mpr h) 2
        nlinarith [sq_abs (a 0), sq_nonneg (a 1)]
      · have := pow_pos (abs_pos.mpr h) 2
        nlinarith [sq_abs (a 1), sq_nonneg (a 0)]
    positivity

/-- **Theorem 2.1** (binary index lemma). Let `L ∈ S_{2d}^*`, `0 ≤ k_i ≤ d`, and let `Π` be a
symmetric `s × s` matrix whose `(i, j)` entry is a form of degree `k_i + k_j` in `x₁, x₂`, with
`Π(x₁, x₂)` positive semidefinite for every real `(x₁, x₂)`. Then
`pos(q) ≤ s · pos(Q_L)` and `neg(q) ≤ s · neg(Q_L)`. -/
theorem binary_index_lemma (L : Functional d) {s : ℕ} (k : Fin s → ℕ) (hk : ∀ i, k i ≤ d)
    (P : Matrix (Fin s) (Fin s) S) (hsymm : P.IsSymm)
    (hhom : ∀ i j, (P i j).IsHomogeneous (k i + k j)) (hbin : ∀ i j, IsBinary (P i j))
    (hpsd : ∀ a : Fin 3 → ℝ, (P.map (eval a)).PosSemidef) :
    sigPos (binaryForm L k P) ≤ s * sigPos (QL L) ∧
      sigNeg (binaryForm L k P) ≤ s * sigNeg (QL L) := by
  have key : ∀ ε : ℝ, 0 < ε →
      sigPos (binaryForm L k (P + ε • diagD k)) ≤ s * sigPos (QL L) ∧
        sigNeg (binaryForm L k (P + ε • diagD k)) ≤ s * sigNeg (QL L) := by
    intro ε hε
    obtain ⟨h1, h2, h3, h4⟩ := perturbed_hyps k P hsymm hhom hbin hpsd hε
    obtain ⟨C₁, C₂, hC, hP, hc⟩ := exists_real_factorization k _ h1 h2 h3 h4
    rw [hP]
    exact binary_index_of_factorization L k hk C₁ C₂ hC hc
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_sigPos_le_add_smul (binaryForm L k P) (binaryForm L k (diagD k))
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_sigNeg_le_add_smul (binaryForm L k P) (binaryForm L k (diagD k))
  have hε : 0 < min ε₁ ε₂ / 2 := by positivity
  have hlt₁ : |min ε₁ ε₂ / 2| < ε₁ := by
    rw [abs_of_pos hε]
    linarith [min_le_left ε₁ ε₂]
  have hlt₂ : |min ε₁ ε₂ / 2| < ε₂ := by
    rw [abs_of_pos hε]
    linarith [min_le_right ε₁ ε₂]
  obtain ⟨k₁, k₂⟩ := key _ hε
  rw [binaryForm_add_smul] at k₁ k₂
  exact ⟨(h₁ _ hlt₁).trans k₁, (h₂ _ hlt₂).trans k₂⟩

end Theorem21

end PNTF
