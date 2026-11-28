import PNTF.RealAlgebraic.QE.SignDetermined
import PNTF.RealAlgebraic.SturmTarski

/-!
# Parametric Sturm sequences

For polynomials `P Q` in one variable whose coefficients are polynomials in parameters
`x ∈ ℝⁿ`, the signs at `±∞` of the entries of the Sturm sequence of the specializations
`P_x, Q_x` only depend on the signs at `x` of finitely many polynomials in the parameters
(`signDetermined_sturmSeq`). With the Sturm–Tarski theorem, the same holds for the Tarski query
`taq P_x W_x` (`signDetermined_taq`).
-/

noncomputable section

open Polynomial

namespace PNTF.SturmTarski

/-- The pair of signs of a real polynomial near `-∞` and near `+∞`. -/
def sig (r : ℝ[X]) : SignType × SignType := (signAtBot r, signAtTop r)

/-! ### Dependence on the signs of the coefficients -/

lemma natDegree_eq_of_coeff_sign_eq {p q : ℝ[X]}
    (h : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) :
    p.natDegree = q.natDegree := by
  have key : ∀ {p q : ℝ[X]}, (∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) →
      p.natDegree ≤ q.natDegree := by
    intro p q h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h0 : q.coeff N = 0 := coeff_eq_zero_of_natDegree_lt hN
    have := h N
    rw [h0, sign_zero, sign_eq_zero_iff] at this
    exact this
  exact le_antisymm (key h) (key fun i => (h i).symm)

lemma sig_eq_of_coeff_sign_eq {p q : ℝ[X]}
    (h : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) : sig p = sig q := by
  have hd := natDegree_eq_of_coeff_sign_eq h
  have hl : SignType.sign p.leadingCoeff = SignType.sign q.leadingCoeff := by
    show SignType.sign (p.coeff p.natDegree) = SignType.sign (q.coeff q.natDegree)
    rw [hd]
    exact h _
  simp only [sig, signAtBot, signAtTop, sign_mul, hd, hl]

lemma eq_zero_eq_of_coeff_sign_eq {p q : ℝ[X]}
    (h : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) : (p = 0) = (q = 0) := by
  have key : ∀ {p q : ℝ[X]}, (∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) →
      p = 0 → q = 0 := by
    intro p q h hp
    ext i
    have := h i
    rw [hp, coeff_zero, sign_zero, eq_comm, sign_eq_zero_iff] at this
    rw [this, coeff_zero]
  exact propext ⟨key h, key fun i => (h i).symm⟩

/-! ### Positive scalings -/

lemma signAtTop_C_mul {a : ℝ} (ha : 0 < a) (p : ℝ[X]) : signAtTop (C a * p) = signAtTop p := by
  unfold signAtTop
  rw [leadingCoeff_mul, leadingCoeff_C, sign_mul, sign_pos ha, one_mul]

lemma signAtBot_C_mul {a : ℝ} (ha : 0 < a) (p : ℝ[X]) : signAtBot (C a * p) = signAtBot p := by
  unfold signAtBot
  rw [natDegree_C_mul ha.ne', leadingCoeff_mul, leadingCoeff_C, mul_left_comm, sign_mul,
    sign_pos ha, one_mul]

lemma sig_C_mul {a : ℝ} (ha : 0 < a) (p : ℝ[X]) : sig (C a * p) = sig p := by
  simp only [sig, signAtTop_C_mul ha, signAtBot_C_mul ha]

lemma C_mul_mod (a : ℝ) (p q : ℝ[X]) : (C a * p) % q = C a * (p % q) := by
  rw [mod_def, mod_def]
  have := smul_modByMonic (q := q * C q.leadingCoeff⁻¹) a p
  rwa [smul_eq_C_mul, smul_eq_C_mul] at this

lemma mod_C_mul {b : ℝ} (hb : b ≠ 0) (p q : ℝ[X]) : p % (C b * q) = p % q := by
  rw [mod_def, mod_def]
  congr 1
  rw [leadingCoeff_mul, leadingCoeff_C, mul_inv, C_mul]
  have hbb : C b * C b⁻¹ = (1 : ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ hb, C_1]
  calc C b * q * (C b⁻¹ * C q.leadingCoeff⁻¹)
      = (C b * C b⁻¹) * (q * C q.leadingCoeff⁻¹) := by ring
    _ = q * C q.leadingCoeff⁻¹ := by rw [hbb, one_mul]

/-- Multiplying the two arguments of a Sturm sequence by positive constants does not change the
signs at `±∞` of its entries. -/
lemma map_sig_sturmSeq_C_mul (p q : ℝ[X]) : ∀ a b : ℝ, 0 < a → 0 < b →
    (sturmSeq (C a * p) (C b * q)).map sig = (sturmSeq p q).map sig := by
  induction p, q using sturmSeq.induct
  next q =>
    intro a b _ _
    simp
  next p q hp ih =>
    intro a b ha hb
    have hap : C a * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha.ne') hp
    have hmod : -(C a * p) % (C b * q) = C a * (-p % q) := by
      rw [mod_C_mul hb.ne', ← mul_neg, C_mul_mod]
    rw [sturmSeq_cons hap, sturmSeq_cons hp, List.map_cons, List.map_cons, hmod, ih b a hb ha,
      sig_C_mul ha]

/-- The remainder of `-p` by `q`, from a pseudo-division of `p` by `q`. -/
lemma neg_mod_eq_of_pseudo {p q u r : ℝ[X]} {e : ℝ} (he : 0 < e) (h : C e * p = u * q + r)
    (hr : r.degree < q.degree) : -p % q = C e⁻¹ * (-r) := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hr
  have hC : C e⁻¹ * C e = (1 : ℝ[X]) := by rw [← C_mul, inv_mul_cancel₀ he.ne', C_1]
  have hdeg : (C e⁻¹ * (-r)).degree < q.degree := by
    rwa [degree_C_mul (inv_ne_zero he.ne'), degree_neg]
  refine (mod_eq_of_dvd_sub (p₂ := C e⁻¹ * (-r)) ⟨C e⁻¹ * (-u), ?_⟩).trans
    ((mod_eq_self_iff hq).mpr hdeg)
  linear_combination (-C e⁻¹) * h + p * hC

lemma map_sig_sturmSeq_of_pseudo {p q u r : ℝ[X]} {e : ℝ} (he : 0 < e)
    (h : C e * p = u * q + r) (hr : r.degree < q.degree) (hp : p ≠ 0) :
    (sturmSeq p q).map sig = sig p :: (sturmSeq q (-r)).map sig := by
  rw [sturmSeq_cons hp, List.map_cons, neg_mod_eq_of_pseudo he h hr]
  have := map_sig_sturmSeq_C_mul q (-r) 1 e⁻¹ one_pos (inv_pos.mpr he)
  rw [C_1, one_mul] at this
  rw [this]

/-! ### Pseudo-division -/

/-- Pseudo-division by a polynomial `Q` of formal degree `N`: an even power of the formal leading
coefficient `Q.coeff N` times `P` is a multiple of `Q` plus a remainder of degree `< N`. -/
lemma exists_pseudo_rem {A : Type*} [CommRing A] (Q : A[X]) (N : ℕ)
    (hQ : ∀ m, N < m → Q.coeff m = 0) :
    ∀ (M : ℕ) (P : A[X]), (∀ m, M ≤ m → P.coeff m = 0) →
      ∃ (k : ℕ) (U R : A[X]), C (Q.coeff N ^ (2 * k)) * P = U * Q + R ∧
        ∀ m, N ≤ m → R.coeff m = 0 := by
  intro M
  induction M with
  | zero =>
    intro P hP
    exact ⟨0, 0, P, by simp, fun m _ => hP m (Nat.zero_le m)⟩
  | succ M ih =>
    intro P hP
    by_cases hMN : M < N
    · exact ⟨0, 0, P, by simp, fun m hm => hP m (by omega)⟩
    · have hNM : N ≤ M := not_lt.mp hMN
      have hP' : ∀ m, M ≤ m →
          (C (Q.coeff N) * P - C (P.coeff M) * (X ^ (M - N) * Q)).coeff m = 0 := by
        intro m hm
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega)]
        rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · have hsub : M - (M - N) = N := by omega
          rw [hsub]
          ring
        · rw [hP m (by omega), hQ (m - (M - N)) (by omega)]
          ring
      obtain ⟨k, U, R, hk, hR⟩ := ih _ hP'
      refine ⟨k + 1, C (Q.coeff N) * (U + C (Q.coeff N ^ (2 * k)) * (C (P.coeff M) * X ^ (M - N))),
        C (Q.coeff N) * R, ?_, ?_⟩
      · have hpow : (C (Q.coeff N ^ (2 * (k + 1))) : A[X]) =
            C (Q.coeff N ^ (2 * k)) * C (Q.coeff N) * C (Q.coeff N) := by
          rw [← C_mul, ← C_mul]
          congr 1
          ring
        rw [hpow]
        linear_combination (C (Q.coeff N)) * hk
      · intro m hm
        rw [coeff_C_mul, hR m hm, mul_zero]

end PNTF.SturmTarski

namespace PNTF.Semialgebraic

open PNTF.SturmTarski

variable {n : ℕ}

/-- Specialization of the parameters of a polynomial with coefficients in `ℝ[x₁, …, xₙ]`. -/
abbrev spec (x : Fin n → ℝ) (P : (MvPolynomial (Fin n) ℝ)[X]) : ℝ[X] :=
  P.map (MvPolynomial.eval x)

lemma coeff_spec (x : Fin n → ℝ) (P : (MvPolynomial (Fin n) ℝ)[X]) (i : ℕ) :
    (spec x P).coeff i = MvPolynomial.eval x (P.coeff i) := coeff_map _ _

/-- The signs of the coefficients of the specialization are sign-determined. -/
lemma signDetermined_coeff_sign (P : (MvPolynomial (Fin n) ℝ)[X]) :
    SignDetermined (fun x : Fin n → ℝ => fun i : ℕ => SignType.sign ((spec x P).coeff i)) := by
  classical
  refine ⟨(Finset.range (P.natDegree + 1)).image P.coeff, fun x x' hs => ?_⟩
  funext i
  show SignType.sign ((spec x P).coeff i) = SignType.sign ((spec x' P).coeff i)
  rw [coeff_spec, coeff_spec]
  by_cases hi : i ≤ P.natDegree
  · exact hs _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    simp only [map_zero]

lemma signDetermined_sig (P : (MvPolynomial (Fin n) ℝ)[X]) :
    SignDetermined (fun x : Fin n → ℝ => sig (spec x P)) :=
  (signDetermined_coeff_sign P).of_imp fun _ _ h =>
    sig_eq_of_coeff_sign_eq fun i => congrFun h i

lemma signDetermined_eq_zero (P : (MvPolynomial (Fin n) ℝ)[X]) :
    SignDetermined (fun x : Fin n → ℝ => spec x P = 0) :=
  (signDetermined_coeff_sign P).of_imp fun _ _ h =>
    eq_zero_eq_of_coeff_sign_eq fun i => congrFun h i

lemma signDetermined_eval_eq_zero (g : MvPolynomial (Fin n) ℝ) :
    SignDetermined (fun x : Fin n → ℝ => MvPolynomial.eval x g = 0) :=
  ((signDetermined_sign_eval g).comp (· = 0)).congr fun x => by
    simp [sign_eq_zero_iff]

/-- The signs at `±∞` of the Sturm sequence of the specializations of `P` and `Q` are
sign-determined; induction on a bound `N` for the degree of `Q`. -/
theorem signDetermined_sturmSeq_aux (N : ℕ) : ∀ (P Q : (MvPolynomial (Fin n) ℝ)[X]),
    (∀ m, N ≤ m → Q.coeff m = 0) →
    SignDetermined (fun x : Fin n → ℝ => (sturmSeq (spec x P) (spec x Q)).map sig) := by
  induction N with
  | zero =>
    intro P Q hQ
    have hQ0 : Q = 0 := by
      ext m
      rw [hQ m (Nat.zero_le m), coeff_zero]
    subst hQ0
    refine SignDetermined.of_cases (signDetermined_eq_zero P) (SignDetermined.const [])
      ((signDetermined_sig P).comp (fun s => [s])) (fun x hx => ?_) (fun x hx => ?_)
    · rw [hx, sturmSeq_zero_left, List.map_nil]
    · have h0 : spec x (0 : (MvPolynomial (Fin n) ℝ)[X]) = 0 := Polynomial.map_zero _
      rw [h0, sturmSeq_zero_right, ite_eq_right hx, List.map_cons, List.map_nil]
  | succ N ih =>
    intro P Q hQ
    obtain ⟨k, U, R, hk, hR⟩ := exists_pseudo_rem Q N (fun m hm => hQ m hm) (P.natDegree + 1) P
      (fun m hm => coeff_eq_zero_of_natDegree_lt (by omega))
    have h₁ := ih P (Q.erase N) (fun m hm => by
      rw [coeff_erase]
      split_ifs with h
      · rfl
      · exact hQ m (by omega))
    have h₂ := ih Q (-R) (fun m hm => by rw [coeff_neg, hR m hm, neg_zero])
    have h₃ : SignDetermined (fun x : Fin n → ℝ => if spec x P = 0 then [] else
        sig (spec x P) :: (sturmSeq (spec x Q) (spec x (-R))).map sig) :=
      SignDetermined.of_cases (signDetermined_eq_zero P) (SignDetermined.const [])
        ((signDetermined_sig P).map₂ List.cons h₂) (fun x hx => ite_eq_left hx)
        (fun x hx => ite_eq_right hx)
    refine SignDetermined.of_cases (signDetermined_eval_eq_zero (Q.coeff N)) h₁ h₃
      (fun x hx => ?_) (fun x hx => ?_)
    · -- the formal leading coefficient vanishes at `x`
      have hQx : spec x Q = spec x (Q.erase N) := by
        ext i
        rw [coeff_spec, coeff_spec, coeff_erase]
        split_ifs with h
        · rw [h, hx, map_zero]
        · rfl
      rw [hQx]
    · -- the formal leading coefficient does not vanish at `x`
      by_cases hP : spec x P = 0
      · rw [ite_eq_left hP, hP, sturmSeq_zero_left, List.map_nil]
      · rw [ite_eq_right hP]
        have he : 0 < MvPolynomial.eval x (Q.coeff N) ^ (2 * k) := (even_two_mul k).pow_pos hx
        have hspec : C (MvPolynomial.eval x (Q.coeff N) ^ (2 * k)) * spec x P =
            spec x U * spec x Q + spec x R := by
          have := congrArg (spec x) hk
          simpa [spec] using this
        have hQne : spec x Q ≠ 0 := by
          intro h0
          apply hx
          rw [← coeff_spec, h0, coeff_zero]
        have hQdeg : (spec x Q).natDegree = N := by
          apply natDegree_eq_of_le_of_coeff_ne_zero
          · rw [natDegree_le_iff_coeff_eq_zero]
            intro m hm
            rw [coeff_spec, hQ m hm, map_zero]
          · rw [coeff_spec]
            exact hx
        have hdeg : (spec x R).degree < (spec x Q).degree := by
          rw [degree_eq_natDegree hQne, hQdeg, degree_lt_iff_coeff_zero]
          intro m hm
          rw [coeff_spec, hR m hm, map_zero]
        rw [map_sig_sturmSeq_of_pseudo he hspec hdeg hP]
        have hneg : spec x (-R) = -spec x R := Polynomial.map_neg _
        rw [hneg]

/-- The signs at `±∞` of the Sturm sequence of the specializations of `P` and `Q` are
sign-determined. -/
theorem signDetermined_sturmSeq (P Q : (MvPolynomial (Fin n) ℝ)[X]) :
    SignDetermined (fun x : Fin n → ℝ => (sturmSeq (spec x P) (spec x Q)).map sig) :=
  signDetermined_sturmSeq_aux (Q.natDegree + 1) P Q fun _ hm =>
    coeff_eq_zero_of_natDegree_lt (by omega)

/-- Sturm–Tarski in terms of `sig`, valid for `p = 0` too. -/
lemma taq_eq_of_sig (p q : ℝ[X]) : taq p q =
    ((((sturmSeq p (derivative p * q)).map sig).map Prod.fst).signVariations : ℤ) -
      ((((sturmSeq p (derivative p * q)).map sig).map Prod.snd).signVariations : ℤ) := by
  by_cases hp : p = 0
  · subst hp
    simp [taq]
  · rw [taq_eq_signVariations p q hp, List.map_map, List.map_map]
    rfl

/-- The Tarski query of the specializations is sign-determined. -/
theorem signDetermined_taq (P W : (MvPolynomial (Fin n) ℝ)[X]) :
    SignDetermined (fun x : Fin n → ℝ => taq (spec x P) (spec x W)) := by
  have h := signDetermined_sturmSeq P (derivative P * W)
  refine (h.comp (fun l => ((l.map Prod.fst).signVariations : ℤ) -
    ((l.map Prod.snd).signVariations : ℤ))).congr fun x => ?_
  have hd : spec x (derivative P * W) = derivative (spec x P) * spec x W := by
    simp [spec, derivative_map]
  rw [taq_eq_of_sig, hd]

end PNTF.Semialgebraic
