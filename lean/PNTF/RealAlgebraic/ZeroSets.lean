import PNTF.SemialgebraicTS

/-!
# Zero sets of polynomials, polynomial balls and frontiers of semialgebraic sets

Shared elementary tools for the local study of semialgebraic sets:

* `sqBall c r`: the open ball `{x | ∑ (x i - c i)² < r}`, which is open, convex and semialgebraic;
* a nonzero polynomial does not vanish on a nonempty open set;
* the frontier of a semialgebraic set is contained in the zero set of a nonzero polynomial, hence
  a semialgebraic set with empty interior is nowhere dense;
* the derivative of a polynomial function along a coordinate is `MvPolynomial.pderiv`.

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open MvPolynomial Set
open scoped ContDiff

namespace PNTF.Semialgebraic

variable {n : ℕ}

/-! ### Polynomial balls -/

/-- The open ball `{x | ∑ (x i - c i)² < r}` (note: `r` is the squared radius). -/
def sqBall (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) := {x | ∑ i, (x i - c i) ^ 2 < r}

lemma mem_sqBall {c x : Fin n → ℝ} {r : ℝ} : x ∈ sqBall c r ↔ ∑ i, (x i - c i) ^ 2 < r := Iff.rfl

lemma isOpen_sqBall (c : Fin n → ℝ) (r : ℝ) : IsOpen (sqBall c r) := by
  show IsOpen {x : Fin n → ℝ | ∑ i, (x i - c i) ^ 2 < r}
  exact isOpen_lt (by fun_prop) continuous_const

lemma mem_sqBall_self {c : Fin n → ℝ} {r : ℝ} (hr : 0 < r) : c ∈ sqBall c r := by
  rw [mem_sqBall]
  simpa using hr

lemma isSemialgebraic_sqBall (c : Fin n → ℝ) (r : ℝ) : IsSemialgebraic (sqBall c r) := by
  have h := IsSemialgebraic.posSet (C r - ∑ i, (X i - C (c i)) ^ 2 : MvPolynomial (Fin n) ℝ)
  have heq : sqBall c r = {x : Fin n → ℝ | 0 < eval x (C r - ∑ i, (X i - C (c i)) ^ 2)} := by
    ext x
    rw [mem_sqBall]
    simp only [Set.mem_ofPred_eq, map_sub, map_sum, map_pow, eval_X, eval_C, sub_pos]
  rw [heq]
  exact h

lemma convex_sqBall (c : Fin n → ℝ) (r : ℝ) : Convex ℝ (sqBall c r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sqBall] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  have key : ∀ i, ((a • x + (1 - a) • y) i - c i) ^ 2 ≤
      a * (x i - c i) ^ 2 + (1 - a) * (y i - c i) ^ 2 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  have hsum : ∑ i, ((a • x + (1 - a) • y) i - c i) ^ 2 ≤
      a * ∑ i, (x i - c i) ^ 2 + (1 - a) * ∑ i, (y i - c i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => key i
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using hy
  · have h1 : a * ∑ i, (x i - c i) ^ 2 < a * r := mul_lt_mul_of_pos_left hx ha'
    have h2 : (1 - a) * ∑ i, (y i - c i) ^ 2 ≤ (1 - a) * r :=
      mul_le_mul_of_nonneg_left hy.le hb
    linarith

/-- Every neighbourhood of a point contains a polynomial ball around it. -/
lemma exists_sqBall_subset {U : Set (Fin n → ℝ)} (hU : IsOpen U) {c : Fin n → ℝ} (hc : c ∈ U) :
    ∃ r : ℝ, 0 < r ∧ sqBall c r ⊆ U := by
  have h : c ∈ interior U := by rwa [hU.interior_eq]
  obtain ⟨ε, hε, h⟩ := sat_mem_interior_iff.mp h
  exact ⟨ε, hε, fun y hy => h y hy⟩

/-- Polynomial balls around the same centre are nested. -/
lemma sqBall_subset_sqBall {c : Fin n → ℝ} {r r' : ℝ} (h : r ≤ r') : sqBall c r ⊆ sqBall c r' :=
  fun _ hx => lt_of_lt_of_le hx h

/-! ### Zero sets -/

/-- A polynomial vanishing on a nonempty open set is zero. -/
theorem eq_zero_of_eval_eq_zero_of_isOpen {P : MvPolynomial (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, eval x P = 0) : P = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  refine MvPolynomial.funext_set (fun i => Set.Ioo (x i - ε) (x i + ε))
    (fun i => Set.Ioo_infinite (by linarith)) fun y hy => ?_
  rw [map_zero]
  apply h
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  have hi := hy i (Set.mem_univ i)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hi.1, hi.2]

/-- The zero set of a nonzero polynomial has empty interior. -/
theorem interior_zeroSet_eq_empty {P : MvPolynomial (Fin n) ℝ} (hP : P ≠ 0) :
    interior {x : Fin n → ℝ | eval x P = 0} = ∅ := by
  by_contra hne
  exact hP (eq_zero_of_eval_eq_zero_of_isOpen isOpen_interior (Set.ne_empty_iff_nonempty.mp hne)
    fun x hx => interior_subset hx)

/-- The frontier of a semialgebraic set lies in the zero set of a nonzero polynomial. -/
theorem IsSemialgebraic.exists_frontier_subset_zeroSet {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ frontier S ⊆ {x | eval x P = 0} := by
  induction hS with
  | zeroSet p =>
    by_cases hp : p = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      subst hp
      simp
    · refine ⟨p, hp, ?_⟩
      have hcl : IsClosed {x : Fin n → ℝ | eval x p = 0} :=
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
      exact hcl.frontier_subset
  | posSet p =>
    by_cases hp : p = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      subst hp
      simp
    · refine ⟨p, hp, ?_⟩
      have hop : IsOpen {x : Fin n → ℝ | 0 < eval x p} :=
        isOpen_lt continuous_const (MvPolynomial.continuous_eval p)
      intro x hx
      rw [hop.frontier_eq] at hx
      have hsub : {x : Fin n → ℝ | 0 < eval x p} ⊆ {x : Fin n → ℝ | 0 ≤ eval x p} :=
        fun y (hy : 0 < eval y p) => le_of_lt hy
      have h1 : x ∈ {x : Fin n → ℝ | 0 ≤ eval x p} :=
        closure_minimal hsub
          (isClosed_le continuous_const (MvPolynomial.continuous_eval p)) hx.1
      have h1' : 0 ≤ eval x p := h1
      have h2 : ¬ 0 < eval x p := hx.2
      exact le_antisymm (not_lt.mp h2) h1'
  | compl _ ih =>
    obtain ⟨P, hP, h⟩ := ih
    exact ⟨P, hP, by rwa [frontier_compl]⟩
  | inter _ _ ih1 ih2 =>
    obtain ⟨P, hP, h1⟩ := ih1
    obtain ⟨Q, hQ, h2⟩ := ih2
    refine ⟨P * Q, mul_ne_zero hP hQ, ?_⟩
    intro x hx
    show eval x (P * Q) = 0
    rw [map_mul]
    rcases frontier_inter_subset _ _ hx with ⟨hx1, -⟩ | ⟨-, hx2⟩
    · have : eval x P = 0 := h1 hx1
      rw [this, zero_mul]
    · have : eval x Q = 0 := h2 hx2
      rw [this, mul_zero]

/-- A semialgebraic set with empty interior lies in the zero set of a nonzero polynomial. -/
theorem IsSemialgebraic.exists_subset_zeroSet {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (h : _root_.interior S = ∅) : ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ S ⊆ {x | eval x P = 0} := by
  obtain ⟨P, hP, hfr⟩ := hS.exists_frontier_subset_zeroSet
  refine ⟨P, hP, fun x hx => hfr ?_⟩
  have hfS : _root_.frontier S = _root_.closure S := by
    rw [_root_.frontier, h, Set.sdiff_empty]
  rw [hfS]
  exact _root_.subset_closure hx

/-- A semialgebraic set with empty interior is nowhere dense. -/
theorem IsSemialgebraic.interior_closure_eq_empty {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (h : _root_.interior S = ∅) : _root_.interior (_root_.closure S) = ∅ := by
  obtain ⟨P, hP, hsub⟩ := hS.exists_subset_zeroSet h
  have hcl : IsClosed {x : Fin n → ℝ | eval x P = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval P) continuous_const
  have h1 : _root_.closure S ⊆ {x : Fin n → ℝ | eval x P = 0} := closure_minimal hsub hcl
  exact Set.subset_empty_iff.mp
    ((interior_mono h1).trans (interior_zeroSet_eq_empty hP).subset)

/-! ### Polynomial functions -/

/-- Polynomial functions are smooth. -/
theorem contDiff_eval (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

/-- Polynomial maps are smooth. -/
theorem contDiff_polyMap {m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (polyMap F) :=
  contDiff_pi.mpr fun j => contDiff_eval (F j)

/-- The derivative of a polynomial function along the `j`-th coordinate is `pderiv j`. -/
theorem hasDerivAt_eval_update (P : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => eval (Function.update y j τ) P)
      (eval (Function.update y j t) (pderiv j P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, pderiv_X_self, map_one, mul_one]
      have h := hp.mul (hasDerivAt_id' t)
      simp only [mul_one] at h
      exact h
    · simp only [Function.update_of_ne hij, pderiv_X_of_ne hij, map_zero, mul_zero, add_zero]
      exact hp.mul_const (y i)

/-- A nonzero partial derivative has smaller total degree. -/
private lemma totalDegree_pderiv_lt {P : MvPolynomial (Fin n) ℝ} (j : Fin n)
    (h : pderiv j P ≠ 0) : (pderiv j P).totalDegree < P.totalDegree := by
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup (pderiv j P).support (support_nonempty.mpr h)
    (fun s => s.sum fun _ e => e)
  have hcoeff : P.coeff (s + Finsupp.single j 1) ≠ 0 := by
    rw [mem_support_iff, coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have hle := le_totalDegree (mem_support_iff.mpr hcoeff)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  have htd : (pderiv j P).totalDegree = s.sum fun _ e => e := hsup
  omega

private lemma iterate_pderiv_zero (j : Fin n) (d : ℕ) :
    (pderiv j)^[d] (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, map_zero, ih]

private lemma iterate_pderiv_eq_zero_of_totalDegree_lt (j : Fin n) :
    ∀ (d : ℕ) (P : MvPolynomial (Fin n) ℝ), P.totalDegree < d → (pderiv j)^[d] P = 0 := by
  intro d
  induction d with
  | zero =>
    intro P h
    exact absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro P h
    rw [Function.iterate_succ_apply]
    by_cases h0 : pderiv j P = 0
    · rw [h0]
      exact iterate_pderiv_zero j d
    · have hlt := totalDegree_pderiv_lt j h0
      exact ih _ (by omega)

/-- Some iterated `j`-th partial derivative of a nonzero polynomial is nonzero and does not depend
on the `j`-th variable. -/
theorem exists_iterate_pderiv_ne_zero {P : MvPolynomial (Fin n) ℝ} (hP : P ≠ 0) (j : Fin n) :
    ∃ m : ℕ, (pderiv j)^[m] P ≠ 0 ∧ pderiv j ((pderiv j)^[m] P) = 0 := by
  classical
  have hex : ∃ m : ℕ, (pderiv j)^[m] P = 0 :=
    ⟨P.totalDegree + 1, iterate_pderiv_eq_zero_of_totalDegree_lt j _ P (Nat.lt_succ_self _)⟩
  have hfind := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hfind
    exact hP hfind
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨m, ?_, ?_⟩
  · exact Nat.find_min hex (by omega)
  · rw [hm, Function.iterate_succ_apply'] at hfind
    exact hfind

/-- A nonzero polynomial with a zero has a nonzero partial derivative of smaller total degree. -/
theorem exists_pderiv_ne_zero_of_eval_eq_zero {P : MvPolynomial (Fin n) ℝ} (hP : P ≠ 0)
    {x : Fin n → ℝ} (hx : eval x P = 0) :
    ∃ j : Fin n, pderiv j P ≠ 0 ∧ (pderiv j P).totalDegree < P.totalDegree := by
  have htd : P.totalDegree ≠ 0 := by
    intro h0
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hC, eval_C] at hx
    rw [hx, C_0] at hC
    exact hP hC
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun s => s.sum fun _ e => e)
  have hsd : (s.sum fun _ e => e) ≠ 0 := fun h => htd (hsup.trans h)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hsd Finsupp.sum_zero_index
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hs0 (Finsupp.ext hcon)
  have hne : pderiv j P ≠ 0 := by
    intro h0
    have hsj : s - Finsupp.single j 1 + Finsupp.single j 1 = s := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hij]
    have hz : (pderiv j P).coeff (s - Finsupp.single j 1) = 0 := by
      rw [h0]
      simp
    rw [coeff_pderiv, hsj] at hz
    have hcs : P.coeff s ≠ 0 := mem_support_iff.mp hs
    exact mul_ne_zero hcs (by positivity) hz
  exact ⟨j, hne, totalDegree_pderiv_lt j hne⟩

end PNTF.Semialgebraic
