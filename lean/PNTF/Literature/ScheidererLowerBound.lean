import PNTF.Forms

/-!
# The lower bound `py(3, 2d) ≥ d + 1` via a real line arrangement

For `k = 0, …, d` let `line k = k² x - k y + z`.  These are `d + 1` real lines in general position:
`line i` and `line j` (`i ≠ j`) meet in the node `nd i j = (1 : i + j : i j)`, and
`line k (nd i j) = (k - i) (k - j)`.  Let `q i = ∏_{k ≠ i} line k` (a form of degree `d`) and
`f = ∑ i, q i ^ 2`.  We show that `f` is not a sum of `d` squares of forms of degree `d`.

* every form of degree `d` vanishing at all the nodes `nd i j`, `i < j`, is a linear combination of
  the `q i` (`LineArrangement.mem_span_q`, by a dimension count);
* a relation `∑ c i k • (q i * q k) = 0` forces `c i k + c k i = 0`
  (`LineArrangement.gram_antisymm`);
* hence a representation `f = ∑_{j < d} g j ^ 2` would give a `d × (d + 1)` real matrix `A` with
  `Aᵀ * A = 1`, which is impossible by rank.
-/

noncomputable section

open MvPolynomial Finset

open scoped Matrix

namespace PNTF

namespace LineArrangement

/-- The line `k² x - k y + z = 0`. -/
def line (k : ℕ) : S := C ((k : ℝ) ^ 2) * X 0 - C (k : ℝ) * X 1 + X 2

/-- The point `(1 : i + j : i j)`; for `i ≠ j` it is the intersection of `line i` and `line j`. -/
def nd (i j : ℕ) : Fin 3 → ℝ := ![1, (i : ℝ) + j, (i : ℝ) * j]

lemma eval_line (i j k : ℕ) : eval (nd i j) (line k) = ((k : ℝ) - i) * ((k : ℝ) - j) := by
  have h0 : nd i j 0 = 1 := rfl
  have h1 : nd i j 1 = (i : ℝ) + j := rfl
  have h2 : nd i j 2 = (i : ℝ) * j := rfl
  simp only [line, map_add, map_sub, map_mul, eval_C, eval_X, h0, h1, h2]
  ring

lemma line_mem (k : ℕ) : line k ∈ Sk 1 := by
  have h0 : (X 0 : S) ∈ Sk 1 := isHomogeneous_X _ _
  have h1 : (X 1 : S) ∈ Sk 1 := isHomogeneous_X _ _
  have h2 : (X 2 : S) ∈ Sk 1 := isHomogeneous_X _ _
  unfold line
  rw [C_mul', C_mul']
  exact Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)) h2

/-- The product of the lines indexed by `s`. -/
def P (s : Finset ℕ) : S := ∏ k ∈ s, line k

lemma P_mem (s : Finset ℕ) : P s ∈ Sk s.card := by
  have h := IsHomogeneous.prod s line (fun _ => 1) (fun k _ => line_mem k)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

lemma eval_P_eq_zero (s : Finset ℕ) (a b : ℕ) :
    eval (nd a b) (P s) = 0 ↔ a ∈ s ∨ b ∈ s := by
  unfold P
  rw [eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [eval_line, mul_eq_zero, sub_eq_zero, sub_eq_zero, Nat.cast_inj, Nat.cast_inj] at h
    rcases h with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h | h)
    · exact ⟨a, h, by rw [eval_line, sub_self, zero_mul]⟩
    · exact ⟨b, h, by rw [eval_line, sub_self, mul_zero]⟩

lemma P_ne_zero (s : Finset ℕ) : P s ≠ 0 := by
  intro h
  have h1 : eval ![0, 0, 1] (P s) = 1 := by
    unfold P
    rw [eval_prod]
    refine Finset.prod_eq_one fun k _ => ?_
    have e0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
    have e1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
    have e2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [line, map_add, map_sub, map_mul, eval_C, eval_X, e0, e1, e2]
    ring
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The product of all the lines `0, …, d` except `line i`. -/
def q (d : ℕ) (i : Fin (d + 1)) : S := P ((range (d + 1)).erase (i : ℕ))

lemma q_mem (d : ℕ) (i : Fin (d + 1)) : q d i ∈ Sk d := by
  have h := P_mem ((range (d + 1)).erase (i : ℕ))
  rwa [card_erase_of_mem (mem_range.mpr i.2), card_range, Nat.add_sub_cancel] at h

lemma eval_q_diag_ne (d : ℕ) (i : Fin (d + 1)) : eval (nd i i) (q d i) ≠ 0 := by
  rw [q, Ne, eval_P_eq_zero, mem_erase]
  intro h
  rcases h with h | h <;> exact h.1 rfl

lemma eval_q_diag_eq (d : ℕ) {i k : Fin (d + 1)} (h : k ≠ i) : eval (nd i i) (q d k) = 0 := by
  rw [q, eval_P_eq_zero]
  left
  rw [mem_erase, mem_range]
  exact ⟨fun h' => h (Fin.ext h'.symm), i.2⟩

lemma eval_q_offdiag (d : ℕ) {a b : ℕ} (ha : a < d + 1) (hb : b < d + 1) (hab : a ≠ b)
    (k : Fin (d + 1)) : eval (nd a b) (q d k) = 0 := by
  rw [q, eval_P_eq_zero, mem_erase, mem_erase, mem_range, mem_range]
  by_cases h : a = k
  · right
    exact ⟨fun h' => hab (h.trans h'.symm), hb⟩
  · left
    exact ⟨h, ha⟩

lemma linearIndependent_q (d : ℕ) : LinearIndependent ℝ (q d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (eval (nd i i)) hc
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [smul_eval] at h
    exact (mul_eq_zero.mp h).resolve_right (eval_q_diag_ne d i)
  · intro k _ hk
    rw [smul_eval, eval_q_diag_eq d hk, mul_zero]
  · intro h'
    exact absurd (mem_univ i) h'

/-! ### Interpolation at the nodes -/

/-- Index type for the pairs `j < i ≤ d`, i.e. for the nodes `nd j i` of the arrangement. -/
abbrev Pairs (d : ℕ) : Type := Σ i : Fin (d + 1), Fin (i : ℕ)

lemma pairs_ext {d : ℕ} {p p' : Pairs d} (h1 : (p.1 : ℕ) = p'.1) (h2 : (p.2 : ℕ) = p'.2) :
    p = p' := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  dsimp only at h1 h2
  obtain rfl : i = i' := Fin.ext h1
  obtain rfl : j = j' := Fin.ext h2
  rfl

lemma card_pairs (d : ℕ) : Fintype.card (Pairs d) = (d + 1) * d / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) (d + 1), Finset.sum_range_id, Nat.add_sub_cancel]

/-- Evaluation of forms of degree `d` at the nodes `nd j i`, `j < i ≤ d`. -/
def evalMap (d : ℕ) : Sk d →ₗ[ℝ] (Pairs d → ℝ) where
  toFun g p := eval (nd p.2 p.1) (g : S)
  map_add' g h := by
    ext p
    simp
  map_smul' c g := by
    ext p
    simp [smul_eval]

lemma evalMap_apply (d : ℕ) (g : Sk d) (p : Pairs d) :
    evalMap d g p = eval (nd p.2 p.1) (g : S) := rfl

/-- The form `x · ∏_{k ∉ {i, j}} line k`, which vanishes at all the nodes except `nd j i`. -/
def w (d : ℕ) (p : Pairs d) : S :=
  X 0 * P (((range (d + 1)).erase (p.1 : ℕ)).erase (p.2 : ℕ))

lemma w_mem (d : ℕ) (p : Pairs d) : w d p ∈ Sk d := by
  have hi : (p.1 : ℕ) < d + 1 := p.1.2
  have hj : (p.2 : ℕ) < p.1 := p.2.2
  have h1 : (X 0 : S) ∈ Sk 1 := isHomogeneous_X _ _
  have h2 := P_mem (((range (d + 1)).erase (p.1 : ℕ)).erase (p.2 : ℕ))
  rw [card_erase_of_mem (mem_erase.mpr ⟨hj.ne, mem_range.mpr (by omega)⟩),
    card_erase_of_mem (mem_range.mpr hi), card_range] at h2
  have h3 := mul_mem_Sk h1 h2
  have h4 : 1 + (d + 1 - 1 - 1) = d := by omega
  rw [h4] at h3
  exact h3

lemma eval_w (d : ℕ) (p : Pairs d) (a b : ℕ) :
    eval (nd a b) (w d p) =
      eval (nd a b) (P (((range (d + 1)).erase (p.1 : ℕ)).erase (p.2 : ℕ))) := by
  have h0 : nd a b 0 = 1 := rfl
  rw [w, map_mul, eval_X, h0, one_mul]

lemma eval_w_self_ne (d : ℕ) (p : Pairs d) : eval (nd p.2 p.1) (w d p) ≠ 0 := by
  rw [eval_w, Ne, eval_P_eq_zero]
  simp only [mem_erase]
  intro h
  rcases h with h | h
  · exact h.1 rfl
  · exact h.2.1 rfl

lemma eval_w_other (d : ℕ) {p p' : Pairs d} (h : p' ≠ p) :
    eval (nd p'.2 p'.1) (w d p) = 0 := by
  rw [eval_w, eval_P_eq_zero]
  by_contra hcon
  apply h
  have hi : (p.1 : ℕ) < d + 1 := p.1.2
  have hj : (p.2 : ℕ) < p.1 := p.2.2
  have hi' : (p'.1 : ℕ) < d + 1 := p'.1.2
  have hj' : (p'.2 : ℕ) < p'.1 := p'.2.2
  rw [not_or, mem_erase, mem_erase, mem_erase, mem_erase, mem_range, mem_range] at hcon
  apply pairs_ext <;> omega

lemma evalMap_surjective (d : ℕ) : Function.Surjective (evalMap d) := by
  intro v
  refine ⟨∑ p, (v p / eval (nd p.2 p.1) (w d p)) • (⟨w d p, w_mem d p⟩ : Sk d), ?_⟩
  ext p'
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single p']
  · rw [map_smul, Pi.smul_apply, smul_eq_mul, evalMap_apply]
    exact div_mul_cancel₀ _ (eval_w_self_ne d p')
  · intro p _ hp
    rw [map_smul, Pi.smul_apply, smul_eq_mul, evalMap_apply]
    exact mul_eq_zero_of_right _ (eval_w_other d hp.symm)
  · intro h
    exact absurd (mem_univ p') h

lemma finrank_ker_evalMap (d : ℕ) :
    Module.finrank ℝ (LinearMap.ker (evalMap d)) = d + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (evalMap d)
  rw [LinearMap.range_eq_top.mpr (evalMap_surjective d), finrank_top,
    Module.finrank_fintype_fun_eq_card, card_pairs, finrank_Sk] at h
  have h2 : (d + 1) * (d + 2) = (d + 1) * d + 2 * (d + 1) := by ring
  rw [h2] at h
  generalize (d + 1) * d = m at h
  omega

/-- The forms `q i` as elements of `Sk d`. -/
def qs (d : ℕ) (i : Fin (d + 1)) : Sk d := ⟨q d i, q_mem d i⟩

lemma linearIndependent_qs (d : ℕ) : LinearIndependent ℝ (qs d) :=
  LinearIndependent.of_comp (Sk d).subtype (linearIndependent_q d)

/-- Interpolation: a form of degree `d` vanishing at all the nodes `nd a b`, `a < b ≤ d`, is a
linear combination of the `q i`. -/
lemma mem_span_q (d : ℕ) {g : S} (hg : g ∈ Sk d)
    (hvan : ∀ a b : ℕ, a < b → b < d + 1 → eval (nd a b) g = 0) :
    ∃ c : Fin (d + 1) → ℝ, g = ∑ i, c i • q d i := by
  have hle : Submodule.span ℝ (Set.range (qs d)) ≤ LinearMap.ker (evalMap d) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext p
    rw [evalMap_apply]
    have hi : (p.1 : ℕ) < d + 1 := p.1.2
    have hj : (p.2 : ℕ) < p.1 := p.2.2
    exact eval_q_offdiag d (by omega) hi hj.ne i
  have heq : Submodule.span ℝ (Set.range (qs d)) = LinearMap.ker (evalMap d) := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card (linearIndependent_qs d), Fintype.card_fin, finrank_ker_evalMap]
  have hmem : (⟨g, hg⟩ : Sk d) ∈ LinearMap.ker (evalMap d) := by
    rw [LinearMap.mem_ker]
    ext p
    rw [evalMap_apply]
    exact hvan _ _ p.2.2 p.1.2
  rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  have h := congrArg (Sk d).subtype hc
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

/-! ### The Gram matrix argument -/

/-- The product of all the lines except `line a` and `line b`. -/
def o (d : ℕ) (a b : Fin (d + 1)) : S := P (((range (d + 1)).erase (a : ℕ)).erase (b : ℕ))

lemma o_comm (d : ℕ) (a b : Fin (d + 1)) : o d a b = o d b a := by
  rw [o, o, erase_right_comm]

lemma q_mul_q (d : ℕ) {a b : Fin (d + 1)} (hab : a ≠ b) :
    q d a * q d b = P (range (d + 1)) * o d a b := by
  have h1 : line a * q d a = P (range (d + 1)) :=
    Finset.mul_prod_erase (range (d + 1)) line (mem_range.mpr a.2)
  have h2 : line a * o d b a = q d b :=
    Finset.mul_prod_erase ((range (d + 1)).erase (b : ℕ)) line
      (mem_erase.mpr ⟨fun h => hab (Fin.ext h), mem_range.mpr a.2⟩)
  rw [← h1, ← h2, o_comm d b a]
  ring

lemma eval_o_ne_zero (d : ℕ) (i k : Fin (d + 1)) : eval (nd i k) (o d i k) ≠ 0 := by
  rw [o, Ne, eval_P_eq_zero, mem_erase, mem_erase, mem_erase]
  intro h
  rcases h with h | h
  · exact h.2.1 rfl
  · exact h.1 rfl

lemma eval_o_eq_zero (d : ℕ) {i k a b : Fin (d + 1)} (hik : i ≠ k)
    (h1 : ¬ (a = i ∧ b = k)) (h2 : ¬ (a = k ∧ b = i)) : eval (nd i k) (o d a b) = 0 := by
  rw [o, eval_P_eq_zero, mem_erase, mem_erase, mem_erase, mem_erase, mem_range, mem_range]
  have hi : (i : ℕ) < d + 1 := i.2
  have hk : (k : ℕ) < d + 1 := k.2
  have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
  simp only [Fin.ext_iff] at h1 h2
  omega

/-- Key lemma: a linear relation among the products `q i * q k` has antisymmetric
coefficients. -/
lemma gram_antisymm (d : ℕ) (c : Fin (d + 1) → Fin (d + 1) → ℝ)
    (hc : ∑ i, ∑ k, c i k • (q d i * q d k) = 0) (i k : Fin (d + 1)) :
    c i k + c k i = 0 := by
  -- the diagonal coefficients vanish: evaluate at the points `nd a a`
  have hdiag : ∀ a, c a a = 0 := by
    intro a
    have h := congrArg (eval (nd a a)) hc
    rw [map_sum, map_zero, Finset.sum_eq_single a] at h
    · rw [map_sum, Finset.sum_eq_single a] at h
      · rw [smul_eval, map_mul] at h
        have hne := eval_q_diag_ne d a
        exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hne hne)
      · intro b _ hb
        rw [smul_eval, map_mul, eval_q_diag_eq d hb, mul_zero, mul_zero]
      · intro h'
        exact absurd (mem_univ a) h'
    · intro b _ hb
      rw [map_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [smul_eval, map_mul, eval_q_diag_eq d hb, zero_mul, mul_zero]
    · intro h'
      exact absurd (mem_univ a) h'
  by_cases hik : i = k
  · subst hik
    rw [hdiag, add_zero]
  -- factor out the product of all the lines
  have hfac : ∀ a b : Fin (d + 1),
      c a b • (q d a * q d b) = P (range (d + 1)) * (c a b • o d a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [hdiag, zero_smul, zero_smul, mul_zero]
    · rw [q_mul_q d hab, mul_smul_comm]
  have hsum : P (range (d + 1)) * ∑ a, ∑ b, c a b • o d a b = 0 := by
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (hfac a b).symm
  have hzero : ∑ a, ∑ b, c a b • o d a b = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (P_ne_zero _)
  -- evaluate at the node `nd i k`
  have h := congrArg (eval (nd i k)) hzero
  rw [map_zero, map_sum] at h
  have hi : eval (nd i k) (∑ b, c i b • o d i b) = c i k * eval (nd i k) (o d i k) := by
    rw [map_sum, Finset.sum_eq_single k]
    · rw [smul_eval]
    · intro b _ hb
      rw [smul_eval, eval_o_eq_zero d hik (fun h' => hb h'.2) (fun h' => hik h'.1), mul_zero]
    · intro h'
      exact absurd (mem_univ k) h'
  have hk : eval (nd i k) (∑ b, c k b • o d k b) = c k i * eval (nd i k) (o d i k) := by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [smul_eval, o_comm]
    · intro b _ hb
      rw [smul_eval, eval_o_eq_zero d hik (fun h' => hik h'.1.symm) (fun h' => hb h'.2),
        mul_zero]
    · intro h'
      exact absurd (mem_univ i) h'
  have hother : ∀ a ∈ (univ : Finset (Fin (d + 1))), a ≠ i ∧ a ≠ k →
      eval (nd i k) (∑ b, c a b • o d a b) = 0 := by
    intro a _ ha
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [smul_eval, eval_o_eq_zero d hik (fun h' => ha.1 h'.1) (fun h' => ha.2 h'.1), mul_zero]
  rw [Finset.sum_eq_add i k hik hother (fun h' => absurd (mem_univ i) h')
    (fun h' => absurd (mem_univ k) h'), hi, hk, ← add_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (eval_o_ne_zero d i k)

/-- The form `∑ i, q i ^ 2` is not a sum of `d` squares of forms of degree `d`. -/
theorem not_isSumSqLen (d : ℕ) : ¬ IsSumSqLen d d (∑ i, q d i ^ 2) := by
  rintro ⟨g, hg, hfg⟩
  -- every `g j` vanishes at the nodes `nd a b`, `a < b ≤ d`
  have hvan : ∀ (j : Fin d) (a b : ℕ), a < b → b < d + 1 → eval (nd a b) (g j) = 0 := by
    intro j a b hab hb
    have h := congrArg (eval (nd a b)) hfg
    rw [map_sum, map_sum] at h
    have h0 : ∑ i, eval (nd a b) (q d i ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_pow, eval_q_offdiag d (by omega) hb hab.ne i]
      exact zero_pow two_ne_zero
    rw [h0] at h
    simp only [map_pow] at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (eval (nd a b) (g i)))).mp h.symm j (mem_univ j)
    exact (pow_eq_zero_iff two_ne_zero).mp h1
  -- hence every `g j` is a combination of the `q i`
  choose c hC using fun j => mem_span_q d (hg j) (hvan j)
  let A : Matrix (Fin d) (Fin (d + 1)) ℝ := Matrix.of c
  -- the Gram relation
  have e1 : ∑ i, ∑ k, (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i k • (q d i * q d k)
      = ∑ i, q d i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, one_smul, sq]
    · intro k _ hk
      rw [Matrix.one_apply_ne hk.symm, zero_smul]
    · intro h
      exact absurd (mem_univ i) h
  have e2 : ∑ i, ∑ k, (Aᵀ * A) i k • (q d i * q d k) = ∑ j, g j ^ 2 := by
    calc ∑ i, ∑ k, (Aᵀ * A) i k • (q d i * q d k)
        = ∑ i, ∑ k, ∑ j, (c j i * c j k) • (q d i * q d k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
          rfl
      _ = ∑ i, ∑ j, ∑ k, (c j i * c j k) • (q d i * q d k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ j, ∑ i, ∑ k, (c j i * c j k) • (q d i * q d k) := Finset.sum_comm
      _ = ∑ j, g j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hC j, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [smul_mul_smul_comm]
  have hrel : ∑ i, ∑ k, ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) - Aᵀ * A) i k •
      (q d i * q d k) = 0 := by
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [e1, e2, ← hfg, sub_self]
  have hanti := gram_antisymm d
    (fun i k => ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) - Aᵀ * A) i k) hrel
  have hsymm : ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) - Aᵀ * A)ᵀ = 1 - Aᵀ * A := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  have hone : Aᵀ * A = 1 := by
    ext i k
    have h1 : ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) - Aᵀ * A) i k
        + ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) - Aᵀ * A) k i = 0 := hanti i k
    have h2 : ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) - Aᵀ * A) k i
        = ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) - Aᵀ * A) i k :=
      congrFun (congrFun hsymm i) k
    rw [h2, Matrix.sub_apply] at h1
    linarith
  -- contradiction by rank
  have hr : (Aᵀ * A).rank ≤ d :=
    (Matrix.rank_mul_le_right Aᵀ A).trans (Matrix.rank_le_height A)
  rw [hone, Matrix.rank_one, Fintype.card_fin] at hr
  omega

end LineArrangement

/-- Lower bound `py(3, 2d) ≥ d + 1`: some sum of squares of ternary forms of degree `d` is not a
sum of `d` squares. -/
theorem scheiderer_lower_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ f ∈ sosCone d, ¬ IsSumSqLen d d f := by
  have _ := hd
  exact ⟨∑ i, LineArrangement.q d i ^ 2,
    ⟨d + 1, LineArrangement.q d, LineArrangement.q_mem d, rfl⟩,
    LineArrangement.not_isSumSqLen d⟩

end PNTF
