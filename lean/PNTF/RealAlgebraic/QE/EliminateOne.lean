import PNTF.RealAlgebraic.QE.ParametricSturm
import PNTF.RealAlgebraic.QE.RootCount

/-!
# Elimination of one variable

For polynomials `P, Q₁, …, Q_k` in one variable `t` with coefficients in `ℝ[x₁, …, xₙ]`, the set of
parameters `x` for which there is a real `t` with `P_x(t) = 0` and `Q_{i,x}(t) > 0` for all `i` is
sign-determined (`signDetermined_exists_root_forall_pos`), hence semialgebraic. Consequently the
projection of a semialgebraic subset of `ℝⁿ⁺¹` to `ℝⁿ` is semialgebraic
(`isSemialgebraic_exists_cons`).
-/

noncomputable section

open Polynomial

namespace PNTF.Semialgebraic

open PNTF.SturmTarski

variable {n : ℕ}

/-- The weighted counts of the specializations are sign-determined. -/
theorem signDetermined_cnt (Qs : List (MvPolynomial (Fin n) ℝ)[X]) :
    ∀ P W : (MvPolynomial (Fin n) ℝ)[X],
      SignDetermined (fun x : Fin n → ℝ => cnt (spec x P) (Qs.map (spec x)) (spec x W)) := by
  induction Qs with
  | nil =>
    intro P W
    exact (signDetermined_taq P W).congr fun x => by rw [List.map_nil, cnt_nil]
  | cons Q Qs ih =>
    intro P W
    refine ((ih P (W * Q ^ 2)).map₂ (fun a b : ℤ => (a + b) / 2) (ih P (W * Q))).congr
      fun x => ?_
    have h := two_mul_cnt_cons (spec x P) (spec x Q) (Qs.map (spec x)) (spec x W)
    have e1 : spec x (W * Q ^ 2) = spec x W * spec x Q ^ 2 := by simp [spec]
    have e2 : spec x (W * Q) = spec x W * spec x Q := by simp [spec]
    show cnt (spec x P) ((Q :: Qs).map (spec x)) (spec x W) =
      (cnt (spec x P) (Qs.map (spec x)) (spec x (W * Q ^ 2)) +
        cnt (spec x P) (Qs.map (spec x)) (spec x (W * Q))) / 2
    rw [List.map_cons, e1, e2, ← h]
    omega

lemma spec_list_prod (x : Fin n → ℝ) (Qs : List (MvPolynomial (Fin n) ℝ)[X]) :
    spec x Qs.prod = (Qs.map (spec x)).prod := Polynomial.map_list_prod _ _

lemma spec_derivative (x : Fin n → ℝ) (P : (MvPolynomial (Fin n) ℝ)[X]) :
    spec x (derivative P) = derivative (spec x P) := (derivative_map P _).symm

/-- Conditions on the signs at `±∞` of all the specializations of a list are sign-determined. -/
lemma signDetermined_forall_sig (Qs : List (MvPolynomial (Fin n) ℝ)[X])
    (s : SignType × SignType → Prop) :
    SignDetermined (fun x : Fin n → ℝ => ∀ q ∈ Qs.map (spec x), s (sig q)) := by
  refine (SignDetermined.forall_mem_list Qs (p := fun Q x => s (sig (spec x Q)))
    fun Q _ => (signDetermined_sig Q).comp s).congr fun x => ?_
  exact propext List.forall_mem_map

/-- The existence of a point at which all the specializations of a list are positive is
sign-determined. -/
theorem signDetermined_exists_forall_pos (Qs : List (MvPolynomial (Fin n) ℝ)[X]) :
    SignDetermined (fun x : Fin n → ℝ => ∃ t : ℝ, ∀ q ∈ Qs.map (spec x), 0 < q.eval t) := by
  have hTop := signDetermined_forall_sig Qs (fun s => s.2 = 1)
  have hBot := signDetermined_forall_sig Qs (fun s => s.1 = 1)
  have hD := (signDetermined_eq_zero (derivative Qs.prod)).not
  have hcnt := (signDetermined_cnt Qs (derivative Qs.prod) 1).comp (fun c : ℤ => 0 < c)
  refine (hTop.or (hBot.or (hD.and hcnt))).congr fun x => ?_
  have e1 : spec x (derivative Qs.prod) = derivative (Qs.map (spec x)).prod := by
    rw [spec_derivative, spec_list_prod]
  have e2 : spec x (1 : (MvPolynomial (Fin n) ℝ)[X]) = 1 := Polynomial.map_one _
  show (∃ t : ℝ, ∀ q ∈ Qs.map (spec x), 0 < q.eval t) =
    ((∀ q ∈ Qs.map (spec x), signAtTop q = 1) ∨ (∀ q ∈ Qs.map (spec x), signAtBot q = 1) ∨
      (¬ spec x (derivative Qs.prod) = 0 ∧
        0 < cnt (spec x (derivative Qs.prod)) (Qs.map (spec x)) (spec x 1)))
  rw [e1, e2]
  exact propext (exists_forall_pos_iff (Qs.map (spec x)))

/-- The existence of a root of `P_x` at which all the `Q_x`, `Q ∈ Qs`, are positive is
sign-determined. -/
theorem signDetermined_exists_root_forall_pos (P : (MvPolynomial (Fin n) ℝ)[X])
    (Qs : List (MvPolynomial (Fin n) ℝ)[X]) :
    SignDetermined (fun x : Fin n → ℝ =>
      ∃ t : ℝ, (spec x P).eval t = 0 ∧ ∀ q ∈ Qs.map (spec x), 0 < q.eval t) := by
  have hcnt := (signDetermined_cnt Qs P 1).comp (fun c : ℤ => 0 < c)
  refine SignDetermined.of_cases (signDetermined_eq_zero P)
    (signDetermined_exists_forall_pos Qs) hcnt (fun x hx => ?_) (fun x hx => ?_)
  · rw [exists_root_forall_pos_iff, ite_eq_left hx]
  · have e2 : spec x (1 : (MvPolynomial (Fin n) ℝ)[X]) = 1 := Polynomial.map_one _
    show (∃ t : ℝ, (spec x P).eval t = 0 ∧ ∀ q ∈ Qs.map (spec x), 0 < q.eval t) =
      (0 < cnt (spec x P) (Qs.map (spec x)) (spec x 1))
    rw [exists_root_forall_pos_iff, ite_eq_right hx, e2]

/-- A finite list of sign conditions on the values of polynomials at `t` is equivalent to the
vanishing of one polynomial together with the positivity of a list of polynomials. -/
lemma exists_normal_form (L : List ((MvPolynomial (Fin n) ℝ)[X] × SignType)) :
    ∃ (P : (MvPolynomial (Fin n) ℝ)[X]) (Qs : List (MvPolynomial (Fin n) ℝ)[X]),
      (∀ (x : Fin n → ℝ) (t : ℝ), 0 ≤ (spec x P).eval t) ∧
      ∀ (x : Fin n → ℝ) (t : ℝ),
        (∀ fs ∈ L, SignType.sign ((spec x fs.1).eval t) = fs.2) ↔
          ((spec x P).eval t = 0 ∧ ∀ q ∈ Qs.map (spec x), 0 < q.eval t) := by
  induction L with
  | nil =>
    refine ⟨0, [], fun x t => ?_, fun x t => ?_⟩
    · have e0 : spec x (0 : (MvPolynomial (Fin n) ℝ)[X]) = 0 := Polynomial.map_zero _
      rw [e0, eval_zero]
    · have e0 : spec x (0 : (MvPolynomial (Fin n) ℝ)[X]) = 0 := Polynomial.map_zero _
      rw [e0, eval_zero]
      simp
  | cons fs L ih =>
    obtain ⟨P, Qs, hP, hiff⟩ := ih
    obtain ⟨f, s⟩ := fs
    obtain rfl | rfl | rfl : s = 0 ∨ s = -1 ∨ s = 1 := by cases s <;> decide
    · -- `f = 0`: add `f ^ 2` to `P`
      refine ⟨P + f ^ 2, Qs, fun x t => ?_, fun x t => ?_⟩
      · have e : spec x (P + f ^ 2) = spec x P + spec x f ^ 2 := by simp [spec]
        rw [e, eval_add, eval_pow]
        exact add_nonneg (hP x t) (sq_nonneg _)
      · have e : spec x (P + f ^ 2) = spec x P + spec x f ^ 2 := by simp [spec]
        have hcons : (∀ fs ∈ (f, (0 : SignType)) :: L,
            SignType.sign ((spec x fs.1).eval t) = fs.2) ↔
            (SignType.sign ((spec x f).eval t) = 0 ∧
              ∀ fs ∈ L, SignType.sign ((spec x fs.1).eval t) = fs.2) := List.forall_mem_cons
        rw [hcons, hiff x t, e, eval_add, eval_pow, sign_eq_zero_iff]
        have h0 := hP x t
        constructor
        · rintro ⟨hf, hp, hq⟩
          refine ⟨?_, hq⟩
          rw [hf, hp]
          norm_num
        · rintro ⟨hsum, hq⟩
          have hsq := sq_nonneg ((spec x f).eval t)
          have hf2 : (spec x f).eval t ^ 2 = 0 := by linarith
          have hp : (spec x P).eval t = 0 := by linarith
          exact ⟨(pow_eq_zero_iff two_ne_zero).mp hf2, hp, hq⟩
    · -- `f < 0`: add `-f` to `Qs`
      refine ⟨P, -f :: Qs, hP, fun x t => ?_⟩
      have hcons : (∀ fs ∈ (f, (-1 : SignType)) :: L,
          SignType.sign ((spec x fs.1).eval t) = fs.2) ↔
          (SignType.sign ((spec x f).eval t) = -1 ∧
            ∀ fs ∈ L, SignType.sign ((spec x fs.1).eval t) = fs.2) := List.forall_mem_cons
      have hcons' : (∀ q ∈ (-f :: Qs).map (spec x), 0 < q.eval t) ↔
          (0 < (spec x (-f)).eval t ∧ ∀ q ∈ Qs.map (spec x), 0 < q.eval t) := by
        rw [List.map_cons]
        exact List.forall_mem_cons
      have e : (spec x (-f)).eval t = -(spec x f).eval t := by
        have hneg : spec x (-f) = -spec x f := Polynomial.map_neg _
        rw [hneg, eval_neg]
      rw [hcons, hcons', hiff x t, e, sign_eq_neg_one_iff, neg_pos]
      tauto
    · -- `f > 0`: add `f` to `Qs`
      refine ⟨P, f :: Qs, hP, fun x t => ?_⟩
      have hcons : (∀ fs ∈ (f, (1 : SignType)) :: L,
          SignType.sign ((spec x fs.1).eval t) = fs.2) ↔
          (SignType.sign ((spec x f).eval t) = 1 ∧
            ∀ fs ∈ L, SignType.sign ((spec x fs.1).eval t) = fs.2) := List.forall_mem_cons
      have hcons' : (∀ q ∈ (f :: Qs).map (spec x), 0 < q.eval t) ↔
          (0 < (spec x f).eval t ∧ ∀ q ∈ Qs.map (spec x), 0 < q.eval t) := by
        rw [List.map_cons]
        exact List.forall_mem_cons
      rw [hcons, hcons', hiff x t, sign_eq_one_iff]
      tauto

/-- The existence of a point `t` at which the specializations of finitely many polynomials have
prescribed signs is sign-determined. -/
theorem signDetermined_exists_sign_eq (L : List ((MvPolynomial (Fin n) ℝ)[X] × SignType)) :
    SignDetermined (fun x : Fin n → ℝ =>
      ∃ t : ℝ, ∀ fs ∈ L, SignType.sign ((spec x fs.1).eval t) = fs.2) := by
  obtain ⟨P, Qs, -, hiff⟩ := exists_normal_form L
  refine (signDetermined_exists_root_forall_pos P Qs).congr fun x => ?_
  exact propext (exists_congr fun t => hiff x t)

/-- **Elimination of one variable**: the projection of a semialgebraic subset of `ℝⁿ⁺¹` along the
first coordinate is semialgebraic. -/
theorem isSemialgebraic_exists_cons {T : Set (Fin (n + 1) → ℝ)} (hT : IsSemialgebraic T) :
    IsSemialgebraic {x : Fin n → ℝ | ∃ t : ℝ, (Fin.cons t x : Fin (n + 1) → ℝ) ∈ T} := by
  classical
  obtain ⟨F, hF⟩ := hT.signDetermined
  have hmem : ∀ z : Fin (n + 1) → ℝ, z ∈ T ↔
      ∃ σ : {σ : ↥F → SignType //
          ∃ z ∈ T, ∀ g : ↥F, SignType.sign (MvPolynomial.eval z g.1) = σ g},
        ∀ g : ↥F, SignType.sign (MvPolynomial.eval z g.1) = σ.1 g := by
    intro z
    constructor
    · intro hz
      exact ⟨⟨fun g => SignType.sign (MvPolynomial.eval z g.1), z, hz, fun g => rfl⟩,
        fun g => rfl⟩
    · rintro ⟨⟨σ, z', hz', hz'σ⟩, hz⟩
      have hzz : SameSigns F z z' := fun g hg => by
        have h1 := hz ⟨g, hg⟩
        have h2 := hz'σ ⟨g, hg⟩
        exact h1.trans h2.symm
      exact (hF z z' hzz).mpr hz'
  have hproj : {x : Fin n → ℝ | ∃ t : ℝ, (Fin.cons t x : Fin (n + 1) → ℝ) ∈ T} =
      ⋃ σ : {σ : ↥F → SignType //
          ∃ z ∈ T, ∀ g : ↥F, SignType.sign (MvPolynomial.eval z g.1) = σ g},
        {x : Fin n → ℝ | ∃ t : ℝ, ∀ g : ↥F,
          SignType.sign (MvPolynomial.eval (Fin.cons t x : Fin (n + 1) → ℝ) g.1) = σ.1 g} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨σ, hσ⟩ := (hmem _).mp ht
      exact ⟨σ, t, hσ⟩
    · rintro ⟨σ, t, hσ⟩
      exact ⟨t, (hmem _).mpr ⟨σ, hσ⟩⟩
  rw [hproj]
  refine isSemialgebraic_iUnion_of_finite fun σ => ?_
  apply SignDetermined.isSemialgebraic
  refine (signDetermined_exists_sign_eq (F.attach.toList.map fun g =>
    (MvPolynomial.finSuccEquiv ℝ n g.1, σ.1 g))).congr fun x => ?_
  apply propext
  show (∃ t : ℝ, ∀ g : ↥F,
    SignType.sign (MvPolynomial.eval (Fin.cons t x : Fin (n + 1) → ℝ) g.1) = σ.1 g) ↔ _
  refine exists_congr fun t => ?_
  constructor
  · intro h fs hfs
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hfs
    show SignType.sign (Polynomial.eval t (Polynomial.map (MvPolynomial.eval x)
      (MvPolynomial.finSuccEquiv ℝ n g.1))) = σ.1 g
    rw [← MvPolynomial.eval_eq_eval_mv_eval']
    exact h g
  · intro h g
    have hg := h (MvPolynomial.finSuccEquiv ℝ n g.1, σ.1 g)
      (List.mem_map.mpr ⟨g, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact hg

end PNTF.Semialgebraic
