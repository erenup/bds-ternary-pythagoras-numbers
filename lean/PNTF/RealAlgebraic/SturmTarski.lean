import Mathlib

/-!
# The Sturm–Tarski theorem on the whole real line

For real polynomials `p ≠ 0` and `q`, the Tarski query
`taq p q = ∑_{t : p(t) = 0} sign q(t)` (sum over the distinct real roots of `p`) equals the
difference of the numbers of sign variations at `-∞` and at `+∞` of the signed remainder sequence
`Polynomial.sturmSeq p (p' * q)`.

This file is the shared interface between the univariate real analysis (the proof of
`taq_eq_signVariations`) and its consumers (quantifier elimination).

## Structure of the proof

* `two_mul_sum_signJump`: for a nonzero real polynomial `r`, the sum over the real roots `x` of `r`
  of the sign changes of `r` at `x` is `signAtTop r - signAtBot r` (both sides doubled). This is
  the only analytic input (intermediate value theorem and asymptotics at `±∞`).
* `two_mul_ind_add_ind`: the inversion formula for the Cauchy index `ind p q` of `q / p` on the
  whole real line, `2 * (ind p q + ind q p) = signAtTop (p * q) - signAtBot (p * q)`.
* `ind_eq_signVariations`: by induction along the Euclidean algorithm, `ind p q` is the difference
  of the numbers of sign variations of `sturmSeq p q` at `-∞` and at `+∞`.
* `taq_eq_signVariations`: the Tarski query is the Cauchy index of `p' * q / p`
  (`RatFunc.jump_derivative_mul_div`).
-/

noncomputable section

open Polynomial

namespace PNTF.SturmTarski

/-- The Tarski query of `q` at the roots of `p`: `∑ sign q(t)` over the distinct real roots `t`
of `p`. -/
def taq (p q : ℝ[X]) : ℤ := ∑ t ∈ p.roots.toFinset, (SignType.sign (q.eval t) : ℤ)

/-- The sign of a real polynomial near `+∞`. -/
def signAtTop (r : ℝ[X]) : SignType := SignType.sign r.leadingCoeff

/-- The sign of a real polynomial near `-∞`. -/
def signAtBot (r : ℝ[X]) : SignType := SignType.sign ((-1 : ℝ) ^ r.natDegree * r.leadingCoeff)

section Helpers

open Set Filter Topology SignType

/-! ### Signs at infinity -/

private lemma signAtTop_mul (p q : ℝ[X]) : signAtTop (p * q) = signAtTop p * signAtTop q := by
  rw [signAtTop, signAtTop, signAtTop, leadingCoeff_mul, sign_mul]

private lemma signAtBot_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    signAtBot (p * q) = signAtBot p * signAtBot q := by
  rw [signAtBot, signAtBot, signAtBot, natDegree_mul hp hq, leadingCoeff_mul, ← sign_mul]
  congr 1
  ring

private lemma signAtTop_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : signAtTop p ≠ 0 := by
  rw [signAtTop, ne_eq, sign_eq_zero_iff, leadingCoeff_eq_zero]
  exact hp

private lemma signAtBot_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : signAtBot p ≠ 0 := by
  rw [signAtBot, ne_eq, sign_eq_zero_iff]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (leadingCoeff_ne_zero.mpr hp)

private lemma eventually_sign_atTop (r : ℝ[X]) :
    ∀ᶠ y in atTop, sign (r.eval y) = signAtTop r := by
  obtain ⟨φ, hφ, h⟩ := r.isEquivalent_atTop_lead.exists_eq_mul
  have hφ' : ∀ᶠ y in atTop, 0 < φ y := hφ.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [h, hφ', eventually_gt_atTop (0 : ℝ)] with y hy hφy hy0
  have hy' : eval y r = φ y * (r.leadingCoeff * y ^ r.natDegree) := hy
  rw [hy', sign_mul, sign_mul, sign_pos hφy, one_mul, sign_pow, sign_pos hy0, one_pow, mul_one,
    signAtTop]

private lemma eventually_sign_atBot (r : ℝ[X]) :
    ∀ᶠ y in atBot, sign (r.eval y) = signAtBot r := by
  obtain ⟨φ, hφ, h⟩ := r.isEquivalent_atBot_lead.exists_eq_mul
  have hφ' : ∀ᶠ y in atBot, 0 < φ y := hφ.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [h, hφ', eventually_lt_atBot (0 : ℝ)] with y hy hφy hy0
  have hy' : eval y r = φ y * (r.leadingCoeff * y ^ r.natDegree) := hy
  rw [hy', sign_mul, sign_mul, sign_pos hφy, one_mul, sign_pow, _root_.sign_neg hy0, signAtBot,
    sign_mul, sign_pow, _root_.sign_neg (by norm_num : (-1 : ℝ) < 0), mul_comm]

/-! ### Constancy of the sign between roots -/

/-- A real polynomial without roots between `y₁` and `y₂` has the same sign at both points. -/
private lemma sign_eval_eq_of_no_root {r : ℝ[X]} {y₁ y₂ : ℝ}
    (h : ∀ z ∈ uIcc y₁ y₂, r.eval z ≠ 0) :
    sign (r.eval y₁) = sign (r.eval y₂) := by
  by_contra hne
  have h1 : r.eval y₁ ≠ 0 := h _ left_mem_uIcc
  have h2 : r.eval y₂ ≠ 0 := h _ right_mem_uIcc
  have h0 : (0 : ℝ) ∈ uIcc (r.eval y₁) (r.eval y₂) := by
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
    · exact absurd (by rw [_root_.sign_neg h1, _root_.sign_neg h2]) hne
    · exact mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨h2.le, h1.le⟩)
    · exact absurd (by rw [sign_pos h1, sign_pos h2]) hne
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (f := fun y => r.eval y)
    r.continuous.continuousOn h0
  exact h z hz hz0

/-- If the sign of `r` is eventually `s₁` along `F` and eventually `s₂` along `G`, and both
filters contain an order-connected set on which `r` has no roots, then `s₁ = s₂`. -/
private lemma sign_eq_of_eventually {r : ℝ[X]} {F G : Filter ℝ} [F.NeBot] [G.NeBot]
    {s₁ s₂ : SignType} {I : Set ℝ} (hI : I.OrdConnected) (hroot : ∀ z ∈ I, r.eval z ≠ 0)
    (hF : I ∈ F) (hG : I ∈ G) (h₁ : ∀ᶠ y in F, sign (r.eval y) = s₁)
    (h₂ : ∀ᶠ y in G, sign (r.eval y) = s₂) : s₁ = s₂ := by
  obtain ⟨y₁, hy₁, hy₁I⟩ := (h₁.and hF).exists
  obtain ⟨y₂, hy₂, hy₂I⟩ := (h₂.and hG).exists
  rw [← hy₁, ← hy₂]
  exact sign_eval_eq_of_no_root fun z hz => hroot z (hI.uIcc_subset hy₁I hy₂I hz)

/-! ### The sign immediately to the left of a point -/

/-- The sign of `r` immediately to the left of `x`. -/
private def signLeft (x : ℝ) (r : ℝ[X]) : SignType :=
  (-1) ^ rootMultiplicity x r * signRight x r

private lemma eventually_sign_eq_signLeft (x : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    ∀ᶠ y in 𝓝[<] x, sign (eval y p) = signLeft x p := by
  unfold signLeft
  set m := rootMultiplicity x p
  set g := p /ₘ (X - C x) ^ m
  have hg : g.eval x ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero x hp
  have hpg : p = (X - C x) ^ m * g := (pow_mul_divByMonic_rootMultiplicity_eq p x).symm
  have hsign : signRight x p = sign (g.eval x) := by
    rw [hpg, signRight_mul, signRight_X_sub_C_pow, one_mul, signRight_of_eval_ne_zero hg]
  have hg_near := (continuousAt_sign_of_ne_zero hg).tendsto.comp (g.continuous.tendsto x)
  rw [nhds_discrete SignType, tendsto_pure] at hg_near
  filter_upwards [hg_near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hxy
  have hy' : sign (eval y g) = sign (eval x g) := hy
  have hxy' : y - x < 0 := sub_neg.mpr hxy
  rw [hsign, hpg, eval_mul, sign_mul, eval_pow, eval_sub, eval_X, eval_C, sign_pow,
    _root_.sign_neg hxy', hy']

/-! ### The sum of the sign changes of a polynomial -/

/-- The sign change of `r` at `x`: `1` if `r` goes from negative to positive, `-1` if it goes from
positive to negative, and `0` if `r` does not change sign at `x`. -/
private def signJump (r : ℝ[X]) (x : ℝ) : ℤ :=
  if Odd (rootMultiplicity x r) then (signRight x r : ℤ) else 0

private lemma two_mul_signJump (r : ℝ[X]) (x : ℝ) :
    2 * signJump r x = (signRight x r : ℤ) - (signLeft x r : ℤ) := by
  unfold signJump signLeft
  rcases Nat.even_or_odd (rootMultiplicity x r) with h | h
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr h), SignType.pow_even _ h (by decide), one_mul]
    ring
  · rw [ite_eq_left h, SignType.pow_odd _ h, neg_one_mul, SignType.coe_neg]
    ring

private lemma two_mul_sum_signJump_Iio {r : ℝ[X]} (hr : r ≠ 0) (n : ℕ) :
    ∀ t : ℝ, (r.roots.toFinset.filter (· < t)).card = n →
      2 * ∑ x ∈ r.roots.toFinset.filter (· < t), signJump r x =
        (signLeft t r : ℤ) - (signAtBot r : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hn
    have hmem : ∀ z, z ∈ r.roots.toFinset.filter (· < t) ↔ r.eval z = 0 ∧ z < t := by
      intro z
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hr, IsRoot.def]
    rcases (r.roots.toFinset.filter (· < t)).eq_empty_or_nonempty with hempty | hne
    · have hroot : ∀ z ∈ Iio t, r.eval z ≠ 0 := by
        intro z hz h0
        have hz' : z ∈ r.roots.toFinset.filter (· < t) := (hmem z).mpr ⟨h0, hz⟩
        rw [hempty] at hz'
        exact Finset.notMem_empty _ hz'
      have hs : signLeft t r = signAtBot r :=
        sign_eq_of_eventually ordConnected_Iio hroot self_mem_nhdsWithin (Iio_mem_atBot t)
          (eventually_sign_eq_signLeft t hr) (eventually_sign_atBot r)
      rw [hempty, Finset.sum_empty, mul_zero, hs, sub_self]
    · obtain ⟨m, hm⟩ : ∃ m, m = (r.roots.toFinset.filter (· < t)).max' hne := ⟨_, rfl⟩
      have hmS : m ∈ r.roots.toFinset.filter (· < t) := hm ▸ Finset.max'_mem _ hne
      have hmax : ∀ z ∈ r.roots.toFinset.filter (· < t), z ≤ m := fun z hz =>
        hm ▸ Finset.le_max' _ z hz
      have hmt : m < t := ((hmem m).mp hmS).2
      have hSm : r.roots.toFinset.filter (· < t) =
          insert m (r.roots.toFinset.filter (· < m)) := by
        ext x
        rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hx, hxt⟩
          rcases (hmax x (Finset.mem_filter.mpr ⟨hx, hxt⟩)).eq_or_lt with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        · rintro (rfl | ⟨hx, hxm⟩)
          · exact Finset.mem_filter.mp hmS
          · exact ⟨hx, hxm.trans hmt⟩
      have hnotin : m ∉ r.roots.toFinset.filter (· < m) := by
        rw [Finset.mem_filter]
        exact fun h => lt_irrefl _ h.2
      have hcard : (r.roots.toFinset.filter (· < m)).card < n := by
        rw [← hn, hSm, Finset.card_insert_of_notMem hnotin]
        exact Nat.lt_succ_self _
      have ih' := ih _ hcard m rfl
      have hroot : ∀ z ∈ Ioo m t, r.eval z ≠ 0 := by
        intro z hz h0
        exact absurd (hmax z ((hmem z).mpr ⟨h0, hz.2⟩)) (not_le.mpr hz.1)
      have hs : signRight m r = signLeft t r :=
        sign_eq_of_eventually ordConnected_Ioo hroot (Ioo_mem_nhdsGT hmt) (Ioo_mem_nhdsLT hmt)
          (eventually_sign_eq_signRight m r) (eventually_sign_eq_signLeft t hr)
      rw [hSm, Finset.sum_insert hnotin, mul_add, ih', two_mul_signJump, hs]
      ring

/-- For a nonzero real polynomial, the sum of its sign changes over the real line is the
difference of its signs at `+∞` and `-∞` (up to a factor `2`). -/
private lemma two_mul_sum_signJump {r : ℝ[X]} (hr : r ≠ 0) :
    2 * ∑ x ∈ r.roots.toFinset, signJump r x = (signAtTop r : ℤ) - (signAtBot r : ℤ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x ∈ r.roots.toFinset, x < B := by
    obtain ⟨B, hB⟩ := r.roots.toFinset.bddAbove
    exact ⟨B + 1, fun x hx => (hB (Finset.mem_coe.mpr hx)).trans_lt (lt_add_one B)⟩
  have hfilter : r.roots.toFinset.filter (· < B + 1) = r.roots.toFinset :=
    Finset.filter_true_of_mem fun x hx => (hB x hx).trans (lt_add_one B)
  have h := two_mul_sum_signJump_Iio hr _ (B + 1) rfl
  rw [hfilter] at h
  have hroot : ∀ z ∈ Ioi B, r.eval z ≠ 0 := by
    intro z hz h0
    have hz' : z ∈ r.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hr]
      exact h0
    exact absurd (hB z hz') (not_lt.mpr (le_of_lt hz))
  have hs : signLeft (B + 1) r = signAtTop r :=
    sign_eq_of_eventually ordConnected_Ioi hroot
      (mem_of_superset (Ioo_mem_nhdsLT (lt_add_one B)) Ioo_subset_Ioi_self) (Ioi_mem_atTop B)
      (eventually_sign_eq_signLeft (B + 1) hr) (eventually_sign_atTop r)
  rw [h, hs]

/-! ### The Cauchy index on the whole real line -/

/-- The Cauchy index of the rational function `q / p` on the whole real line: the sum of its jumps
at the real roots of `p`. -/
private def ind (p q : ℝ[X]) : ℤ :=
  ∑ x ∈ p.roots.toFinset,
    RatFunc.jump (algebraMap ℝ[X] (RatFunc ℝ) q / algebraMap ℝ[X] (RatFunc ℝ) p) x

private lemma jump_add_jump {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    RatFunc.jump (algebraMap ℝ[X] (RatFunc ℝ) q / algebraMap ℝ[X] (RatFunc ℝ) p) x +
      RatFunc.jump (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) x =
      signJump (p * q) x := by
  rw [RatFunc.jump_div, RatFunc.jump_div, signJump, rootMultiplicity_mul (mul_ne_zero hp hq),
    mul_comm q p]
  split_ifs with h1 h2 h3 <;> simp only [Nat.odd_iff] at * <;> omega

private lemma ind_eq_sum_roots_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ind p q = ∑ x ∈ (p * q).roots.toFinset,
      RatFunc.jump (algebraMap ℝ[X] (RatFunc ℝ) q / algebraMap ℝ[X] (RatFunc ℝ) p) x := by
  unfold ind
  refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => ?_)
  · rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def] at hx
    rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hp hq), IsRoot.def, eval_mul, hx, zero_mul]
  · rw [Multiset.mem_toFinset, mem_roots hp] at hx
    rw [RatFunc.jump_div, rootMultiplicity_eq_zero hx, Nat.zero_sub, ite_eq_right (by decide)]

/-- The inversion formula for the Cauchy index on the whole real line. -/
private lemma two_mul_ind_add_ind {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    2 * (ind p q + ind q p) = (signAtTop (p * q) : ℤ) - (signAtBot (p * q) : ℤ) := by
  have h2 : ind q p = ∑ x ∈ (p * q).roots.toFinset,
      RatFunc.jump (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) x := by
    rw [mul_comm p q]
    exact ind_eq_sum_roots_mul hq hp
  rw [ind_eq_sum_roots_mul hp hq, h2, ← Finset.sum_add_distrib,
    ← two_mul_sum_signJump (mul_ne_zero hp hq)]
  congr 1
  exact Finset.sum_congr rfl fun x _ => jump_add_jump hp hq x

private lemma jump_mod_div {p : ℝ[X]} (hp : p ≠ 0) (q : ℝ[X]) (x : ℝ) :
    RatFunc.jump (algebraMap ℝ[X] (RatFunc ℝ) (q % p) / algebraMap ℝ[X] (RatFunc ℝ) p) x =
      RatFunc.jump (algebraMap ℝ[X] (RatFunc ℝ) q / algebraMap ℝ[X] (RatFunc ℝ) p) x := by
  rw [← RatFunc.jump_add_algebraMap _ (q / p), div_add' _ _ _ (RatFunc.algebraMap_ne_zero hp),
    ← map_mul, ← map_add, EuclideanDomain.mod_add_div']

private lemma ind_neg_mod {p : ℝ[X]} (hp : p ≠ 0) (q : ℝ[X]) : ind p (-q % p) = -ind p q := by
  unfold ind
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [jump_mod_div hp, map_neg, neg_div, RatFunc.jump_neg]

private lemma two_mul_variation (a b : SignType) (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * ((if sign a = sign b then 0 else 1 : ℕ) : ℤ) = 1 - (a : ℤ) * (b : ℤ) := by
  cases a <;> cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | decide

/-- The Cauchy index of `q / p` on the whole real line is the difference of the numbers of sign
variations of the Sturm sequence of `p` and `q` at `-∞` and at `+∞`. -/
private theorem ind_eq_signVariations (p q : ℝ[X]) :
    ind p q =
      (((sturmSeq p q).map signAtBot).signVariations : ℤ) -
        (((sturmSeq p q).map signAtTop).signVariations : ℤ) := by
  induction p, q using sturmSeq.induct with
  | case1 q => simp [ind]
  | case2 p q hp ih =>
    rw [sturmSeq_cons hp]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [ind]
    · have hinv := two_mul_ind_add_ind hp hq
      rw [ind_neg_mod hq p, sturmSeq_cons hq] at ih
      rw [sturmSeq_cons hq]
      simp only [List.map_cons] at ih ⊢
      rw [List.signVariations_cons_cons_of_ne_zero _ (signAtBot_ne_zero hp) (signAtBot_ne_zero hq),
        List.signVariations_cons_cons_of_ne_zero _ (signAtTop_ne_zero hp) (signAtTop_ne_zero hq)]
      have e1 := two_mul_variation _ _ (signAtBot_ne_zero hp) (signAtBot_ne_zero hq)
      have e2 := two_mul_variation _ _ (signAtTop_ne_zero hp) (signAtTop_ne_zero hq)
      rw [signAtTop_mul, signAtBot_mul hp hq] at hinv
      push_cast at hinv e1 e2 ih ⊢
      linarith

end Helpers

/-- **Sturm–Tarski** on `(-∞, +∞)`. -/
theorem taq_eq_signVariations (p q : ℝ[X]) (hp : p ≠ 0) :
    taq p q =
      (((sturmSeq p (derivative p * q)).map signAtBot).signVariations : ℤ) -
        (((sturmSeq p (derivative p * q)).map signAtTop).signVariations : ℤ) := by
  rw [← ind_eq_signVariations]
  unfold taq ind
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Multiset.mem_toFinset, mem_roots hp] at hx
  rw [RatFunc.jump_derivative_mul_div hp hx q]

end PNTF.SturmTarski
