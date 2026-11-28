import PNTF.RealAlgebraic.SturmTarski

/-!
# Counting roots with sign conditions

Univariate real analysis for the elimination of one variable:

* `cnt p qs w`: the sum of the signs of `w` at the real roots of `p` at which all the polynomials
  of the list `qs` are positive; it reduces to Tarski queries (`cnt_nil`, `two_mul_cnt_cons`);
* `exists_root_forall_pos_iff`: there is a root of `p` at which all `q ∈ qs` are positive iff
  `0 < cnt p qs 1` (for `p ≠ 0`);
* `exists_forall_pos_iff`: there is a point at which all `q ∈ qs` are positive iff all the `q` are
  positive near `+∞`, or all are positive near `-∞`, or there is such a point among the roots of
  the derivative of the product of the `q` (Rolle).
-/

noncomputable section

open Polynomial

namespace PNTF.SturmTarski

/-- The sum of the signs of `w` at the real roots of `p` at which all the polynomials of `qs` are
positive. -/
def cnt (p : ℝ[X]) (qs : List ℝ[X]) (w : ℝ[X]) : ℤ :=
  ∑ t ∈ p.roots.toFinset,
    if ∀ q ∈ qs, 0 < q.eval t then (SignType.sign (w.eval t) : ℤ) else 0

lemma cnt_nil (p w : ℝ[X]) : cnt p [] w = taq p w := by
  simp [cnt, taq]

private lemma sign_identity (a b : ℝ) :
    (2 : ℤ) * (if 0 < b then (SignType.sign a : ℤ) else 0) =
      (SignType.sign (a * b ^ 2) : ℤ) + (SignType.sign (a * b) : ℤ) := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have h1 : SignType.sign (a * b ^ 2) = SignType.sign a := by
      rw [sign_mul, sign_pos (Even.pow_pos even_two hb.ne), mul_one]
    have h2 : SignType.sign (a * b) = -SignType.sign a := by
      rw [sign_mul, sign_neg hb, mul_neg, mul_one]
    rw [ite_eq_right (not_lt.mpr hb.le), h1, h2, SignType.coe_neg]
    ring
  · subst hb
    simp
  · have h1 : SignType.sign (a * b ^ 2) = SignType.sign a := by
      rw [sign_mul, sign_pos (pow_pos hb 2), mul_one]
    have h2 : SignType.sign (a * b) = SignType.sign a := by
      rw [sign_mul, sign_pos hb, mul_one]
    rw [ite_eq_left hb, h1, h2]
    ring

/-- Removing one positivity condition from a weighted count. -/
lemma two_mul_cnt_cons (p q : ℝ[X]) (qs : List ℝ[X]) (w : ℝ[X]) :
    2 * cnt p (q :: qs) w = cnt p qs (w * q ^ 2) + cnt p qs (w * q) := by
  unfold cnt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hqs : ∀ q' ∈ qs, 0 < q'.eval t
  · have hiff : (∀ q' ∈ q :: qs, 0 < q'.eval t) ↔ 0 < q.eval t := by
      rw [List.forall_mem_cons]
      exact and_iff_left hqs
    rw [ite_eq_left hqs, ite_eq_left hqs, eval_mul, eval_mul, eval_pow]
    simp only [hiff]
    exact sign_identity _ _
  · have hcons : ¬ ∀ q' ∈ q :: qs, 0 < q'.eval t := fun h =>
      hqs (List.forall_mem_cons.mp h).2
    rw [ite_eq_right hqs, ite_eq_right hqs, ite_eq_right hcons, mul_zero, add_zero]

/-- For `p ≠ 0`: there is a root of `p` at which all `q ∈ qs` are positive iff the count of such
roots is positive. -/
lemma cnt_one_pos_iff {p : ℝ[X]} (hp : p ≠ 0) (qs : List ℝ[X]) :
    0 < cnt p qs 1 ↔ ∃ t : ℝ, p.eval t = 0 ∧ ∀ q ∈ qs, 0 < q.eval t := by
  constructor
  · intro h
    by_contra hcon
    have h0 : cnt p qs 1 = 0 := by
      unfold cnt
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [ite_eq_right]
      intro hall
      exact hcon ⟨t, (mem_roots hp).mp (Multiset.mem_toFinset.mp ht), hall⟩
    rw [h0] at h
    exact lt_irrefl _ h
  · rintro ⟨t, ht, hall⟩
    unfold cnt
    refine Finset.sum_pos' (fun s _ => ?_) ⟨t, ?_, ?_⟩
    · split_ifs <;> simp
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ht)
    · rw [ite_eq_left hall]
      simp

/-- A root of `p` at which all `q ∈ qs` are positive, in terms of counts. -/
theorem exists_root_forall_pos_iff (p : ℝ[X]) (qs : List ℝ[X]) :
    (∃ t : ℝ, p.eval t = 0 ∧ ∀ q ∈ qs, 0 < q.eval t) ↔
      if p = 0 then ∃ t : ℝ, ∀ q ∈ qs, 0 < q.eval t else 0 < cnt p qs 1 := by
  split_ifs with hp
  · subst hp
    simp
  · exact (cnt_one_pos_iff hp qs).symm

/-! ### Signs at infinity -/

/-- A polynomial with positive leading coefficient is eventually positive. -/
lemma eventually_pos_of_leadingCoeff_pos {q : ℝ[X]} (h : 0 < q.leadingCoeff) :
    ∀ᶠ t in Filter.atTop, 0 < q.eval t := by
  by_cases hdeg : 0 < q.degree
  · exact (q.tendsto_atTop_of_leadingCoeff_nonneg hdeg h.le).eventually_gt_atTop 0
  · have hC : q = C (q.coeff 0) := eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have hpos : 0 < q.coeff 0 := by
      have h' := h
      rw [hC, leadingCoeff_C] at h'
      exact h'
    refine Filter.Eventually.of_forall fun t => ?_
    rw [hC, eval_C]
    exact hpos

lemma exists_forall_pos_of_signAtTop {qs : List ℝ[X]} (h : ∀ q ∈ qs, signAtTop q = 1) :
    ∃ t : ℝ, ∀ q ∈ qs, 0 < q.eval t := by
  have key : ∀ᶠ t in Filter.atTop, ∀ q ∈ qs, 0 < q.eval t := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have h1 : ∀ᶠ t in Filter.atTop, 0 < q.eval t :=
        eventually_pos_of_leadingCoeff_pos (sign_eq_one_iff.mp (h q List.mem_cons_self))
      have h2 := ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      filter_upwards [h1, h2] with t ht1 ht2
      exact List.forall_mem_cons.mpr ⟨ht1, ht2⟩
  exact key.exists

lemma signAtBot_eq_signAtTop_comp (q : ℝ[X]) : signAtBot q = signAtTop (q.comp (-X)) := by
  unfold signAtBot signAtTop
  rw [comp_neg_X_leadingCoeff_eq]

lemma exists_forall_pos_of_signAtBot {qs : List ℝ[X]} (h : ∀ q ∈ qs, signAtBot q = 1) :
    ∃ t : ℝ, ∀ q ∈ qs, 0 < q.eval t := by
  have h' : ∀ q ∈ qs.map (fun q => q.comp (-X)), signAtTop q = 1 := by
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [← signAtBot_eq_signAtTop_comp]
    exact h q₀ hq₀
  obtain ⟨t, ht⟩ := exists_forall_pos_of_signAtTop h'
  refine ⟨-t, fun q hq => ?_⟩
  have := ht _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  simpa [eval_comp] using this

lemma signAtTop_eq_one_of_roots_lt {q : ℝ[X]} {t₀ : ℝ} (hpos : 0 < q.eval t₀)
    (hroots : ∀ y, q.eval y = 0 → y < t₀) : signAtTop q = 1 := by
  unfold signAtTop
  rw [sign_eq_one_iff]
  by_contra hlc
  have := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos (P := q) (x := t₀)
    (fun y hy => hroots y hy) (not_lt.mp hlc)
  exact lt_asymm hpos this

lemma signAtBot_eq_one_of_lt_roots {q : ℝ[X]} {t₀ : ℝ} (hpos : 0 < q.eval t₀)
    (hroots : ∀ y, q.eval y = 0 → t₀ < y) : signAtBot q = 1 := by
  rw [signAtBot_eq_signAtTop_comp]
  apply signAtTop_eq_one_of_roots_lt (t₀ := -t₀)
  · simpa [eval_comp] using hpos
  · intro y hy
    have hy' : q.eval (-y) = 0 := by simpa [eval_comp] using hy
    have := hroots _ hy'
    linarith

/-! ### Rolle -/

/-- Between two consecutive roots `a < b` of the product of the `q ∈ qs`, if all `q` are positive
somewhere in `(a, b)` then they are all positive at a root of the derivative of the product. -/
lemma exists_derivative_root_of_between {qs : List ℝ[X]} {t₀ a b : ℝ}
    (hpos : ∀ q ∈ qs, 0 < q.eval t₀) (ha : a < t₀) (hb : t₀ < b)
    (hFa : qs.prod.eval a = 0) (hFb : qs.prod.eval b = 0)
    (hno : ∀ s, a < s → s < b → qs.prod.eval s ≠ 0) :
    ∃ c : ℝ, (derivative qs.prod).eval c = 0 ∧ ∀ q ∈ qs, 0 < q.eval c := by
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero (f := fun t => qs.prod.eval t) (ha.trans hb)
    qs.prod.continuous.continuousOn (by simp only [hFa, hFb])
  refine ⟨c, ?_, fun q hq => ?_⟩
  · rw [Polynomial.deriv] at hc'
    exact hc'
  · by_contra hle
    have hle' : q.eval c ≤ 0 := not_lt.mp hle
    have hmem : (0 : ℝ) ∈ Set.uIcc (q.eval t₀) (q.eval c) :=
      Set.mem_uIcc.mpr (Or.inr ⟨hle', (hpos q hq).le⟩)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (f := fun t => q.eval t)
      q.continuous.continuousOn hmem
    have hsab : a < s ∧ s < b := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ha.trans_le h1, h2.trans_lt hc.2⟩
      · exact ⟨hc.1.trans_le h1, h2.trans_lt hb⟩
    refine hno s hsab.1 hsab.2 ?_
    rw [eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, hs0⟩)

/-- If all `q ∈ qs` are positive at `t₀`, then they are all positive near `+∞`, or near `-∞`, or
at a root of the derivative of their product. -/
lemma of_forall_pos {qs : List ℝ[X]} {t₀ : ℝ} (hpos : ∀ q ∈ qs, 0 < q.eval t₀) :
    (∀ q ∈ qs, signAtTop q = 1) ∨ (∀ q ∈ qs, signAtBot q = 1) ∨
      (derivative qs.prod ≠ 0 ∧
        ∃ t : ℝ, (derivative qs.prod).eval t = 0 ∧ ∀ q ∈ qs, 0 < q.eval t) := by
  have hFt₀ : 0 < qs.prod.eval t₀ := by
    rw [eval_list_prod]
    refine List.prod_pos fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact hpos q hq
  have hF0 : qs.prod ≠ 0 := by
    intro h
    rw [h, eval_zero] at hFt₀
    exact lt_irrefl _ hFt₀
  have hroot : ∀ q ∈ qs, ∀ y, q.eval y = 0 → qs.prod.eval y = 0 := by
    intro q hq y hy
    rw [eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, hy⟩)
  by_cases hA : ∀ y, qs.prod.eval y = 0 → y < t₀
  · left
    intro q hq
    exact signAtTop_eq_one_of_roots_lt (hpos q hq) fun y hy => hA y (hroot q hq y hy)
  by_cases hB : ∀ y, qs.prod.eval y = 0 → t₀ < y
  · right; left
    intro q hq
    exact signAtBot_eq_one_of_lt_roots (hpos q hq) fun y hy => hB y (hroot q hq y hy)
  right; right
  push Not at hA hB
  obtain ⟨yb, hyb0, hyb⟩ := hA
  obtain ⟨ya, hya0, hya⟩ := hB
  have hZ : ∀ y, y ∈ qs.prod.roots.toFinset ↔ qs.prod.eval y = 0 := fun y => by
    rw [Multiset.mem_toFinset, mem_roots hF0, IsRoot.def]
  have hZb : (qs.prod.roots.toFinset.filter (fun y => t₀ ≤ y)).Nonempty :=
    ⟨yb, Finset.mem_filter.mpr ⟨(hZ yb).mpr hyb0, hyb⟩⟩
  have hZa : (qs.prod.roots.toFinset.filter (fun y => y ≤ t₀)).Nonempty :=
    ⟨ya, Finset.mem_filter.mpr ⟨(hZ ya).mpr hya0, hya⟩⟩
  obtain ⟨b, hbmem, hbmin⟩ : ∃ b ∈ qs.prod.roots.toFinset.filter (fun y => t₀ ≤ y),
      ∀ s ∈ qs.prod.roots.toFinset.filter (fun y => t₀ ≤ y), b ≤ s :=
    ⟨_, Finset.min'_mem _ hZb, fun s hs => Finset.min'_le _ s hs⟩
  obtain ⟨a, hamem, hamax⟩ : ∃ a ∈ qs.prod.roots.toFinset.filter (fun y => y ≤ t₀),
      ∀ s ∈ qs.prod.roots.toFinset.filter (fun y => y ≤ t₀), s ≤ a :=
    ⟨_, Finset.max'_mem _ hZa, fun s hs => Finset.le_max' _ s hs⟩
  rw [Finset.mem_filter] at hbmem hamem
  have hFb : qs.prod.eval b = 0 := (hZ b).mp hbmem.1
  have hFa : qs.prod.eval a = 0 := (hZ a).mp hamem.1
  have hbt : t₀ < b := by
    refine lt_of_le_of_ne hbmem.2 fun h => ?_
    rw [← h] at hFb
    exact hFt₀.ne' hFb
  have hat : a < t₀ := by
    refine lt_of_le_of_ne hamem.2 fun h => ?_
    rw [h] at hFa
    exact hFt₀.ne' hFa
  have hno : ∀ s, a < s → s < b → qs.prod.eval s ≠ 0 := by
    intro s has hsb hs0
    rcases le_total t₀ s with h | h
    · have hbs : b ≤ s := hbmin s (Finset.mem_filter.mpr ⟨(hZ s).mpr hs0, h⟩)
      exact absurd hsb (not_lt.mpr hbs)
    · have hsa : s ≤ a := hamax s (Finset.mem_filter.mpr ⟨(hZ s).mpr hs0, h⟩)
      exact absurd has (not_lt.mpr hsa)
  refine ⟨fun hD => ?_, exists_derivative_root_of_between hpos hat hbt hFa hFb hno⟩
  have hC : qs.prod = C (qs.prod.coeff 0) := eq_C_of_derivative_eq_zero hD
  have h1 : qs.prod.coeff 0 = 0 := by
    have h := hFa
    rw [hC, eval_C] at h
    exact h
  have h2 : 0 < qs.prod.coeff 0 := by
    have h := hFt₀
    rw [hC, eval_C] at h
    exact h
  rw [h1] at h2
  exact lt_irrefl _ h2

/-- A point at which all `q ∈ qs` are positive, in terms of signs at infinity and counts. -/
theorem exists_forall_pos_iff (qs : List ℝ[X]) :
    (∃ t : ℝ, ∀ q ∈ qs, 0 < q.eval t) ↔
      (∀ q ∈ qs, signAtTop q = 1) ∨ (∀ q ∈ qs, signAtBot q = 1) ∨
        (derivative qs.prod ≠ 0 ∧ 0 < cnt (derivative qs.prod) qs 1) := by
  constructor
  · rintro ⟨t₀, hpos⟩
    rcases of_forall_pos hpos with h | h | ⟨hD, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hD, (cnt_one_pos_iff hD qs).mpr h⟩)
  · rintro (h | h | ⟨hD, h⟩)
    · exact exists_forall_pos_of_signAtTop h
    · exact exists_forall_pos_of_signAtBot h
    · obtain ⟨t, -, ht⟩ := (cnt_one_pos_iff hD qs).mp h
      exact ⟨t, ht⟩

end PNTF.SturmTarski
