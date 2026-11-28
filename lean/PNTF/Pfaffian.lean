import Mathlib

/-!
# Pfaffians

This file is general linear algebra (no content specific to the
paper).

For a square matrix `A` indexed by a linearly ordered type `ι` and a finite set `s : Finset ι`,
`PNTF.pfOn A s` is the Pfaffian of the principal submatrix of `A` on `s` (rows and columns listed
in increasing order), defined by the classical expansion along the row of the least element `m`:
`pfOn A s = ∑_{b ∈ s \ {m}} (-1)^(rank_s(b) + 1) · A m b · pfOn A (s \ {m, b})`, with
`pfOn A ∅ = 1`, where `rank_s(b)` is the number of elements of `s` below `b`. Only the entries
`A i j` with `i < j` are used; the Pfaffian of a set of odd cardinality is `0`.

The two facts used in the proof of Proposition 2.3 are stated here:

* `PNTF.pfOn_eq_zero_of_zero_block`: if `A` vanishes on `B × B` for some `B ⊆ s` with
  `2 |B| > |s|`, then `pfOn A s = 0` (every perfect matching of `s` pairs two elements of `B`).
* `PNTF.pfOn_eq_det_of_zero_block`: if `A` is alternating, `s = P ∪ B` disjointly with
  `|P| = |B|` and `A` vanishes on `B × B`, then `pfOn A s = ± det (A|_{P × B})`.

A Lean development of Pfaffians with these kinds of results exists in the Apache-2.0 licensed
repository `RBarish-UTokyo/Kasteleyn-Pfaffian-WordRAM-Lean4`; the definition below follows the same
classical expansion.
-/

noncomputable section

open Finset

namespace PNTF

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- The number of elements of `s` below `b`. -/
def rankIn (s : Finset ι) (b : ι) : ℕ := (s.filter (· < b)).card

/-- Auxiliary function for `pfOn`: expansion along the least element, with a fuel parameter `n`
(`n = s.card` is always enough, since each step removes two elements). -/
def pfAux (A : Matrix ι ι R) : ℕ → Finset ι → R
  | 0, s => if s = ∅ then 1 else 0
  | n + 1, s =>
    if h : s.Nonempty then
      ∑ b ∈ s.erase (s.min' h),
        (-1) ^ (rankIn s b + 1) * A (s.min' h) b * pfAux A n ((s.erase (s.min' h)).erase b)
    else 1

/-- The Pfaffian of the principal submatrix of `A` on the rows and columns in `s`. -/
def pfOn (A : Matrix ι ι R) (s : Finset ι) : R := pfAux A s.card s

/-- The Pfaffian of a square matrix indexed by a finite linearly ordered type. -/
def pfaffian [Fintype ι] (A : Matrix ι ι R) : R := pfOn A univ

/-! ### Sanity checks of the definition -/

@[simp] lemma pfOn_empty (A : Matrix ι ι R) : pfOn A ∅ = 1 := by
  simp [pfOn, pfAux]

lemma pfOn_singleton (A : Matrix ι ι R) (a : ι) : pfOn A {a} = 0 := by
  simp [pfOn, pfAux]

lemma pfOn_pair (A : Matrix ι ι R) {a b : ι} (hab : a < b) : pfOn A {a, b} = A a b := by
  have hne : a ≠ b := ne_of_lt hab
  have hmin : ({a, b} : Finset ι).min' (insert_nonempty a {b}) = a := by
    apply le_antisymm
    · exact min'_le _ _ (mem_insert_self a {b})
    · simp [hab.le]
  have hrank : rankIn {a, b} b = 1 := by
    simp [rankIn, filter_insert, hab, filter_singleton]
  have herase : ({a, b} : Finset ι).erase a = {b} :=
    erase_insert (show a ∉ ({b} : Finset ι) by simpa using hne)
  rw [pfOn, card_pair hne]
  simp [pfAux, hmin, herase, hrank]

/-! ### Zero blocks -/

/-! ### Fuel independence and the expansion along the least element -/

/-- The fuel parameter of `pfAux` is irrelevant as soon as it is at least the cardinality. -/
lemma pfAux_fuel (A : Matrix ι ι R) :
    ∀ (n m : ℕ) (s : Finset ι), s.card ≤ n → s.card ≤ m → pfAux A n s = pfAux A m s := by
  intro n
  induction n with
  | zero =>
    intro m s hn hm
    obtain rfl : s = ∅ := card_eq_zero.mp (Nat.le_zero.mp hn)
    cases m <;> simp [pfAux]
  | succ n ih =>
    intro m s hn hm
    cases m with
    | zero =>
      obtain rfl : s = ∅ := card_eq_zero.mp (Nat.le_zero.mp hm)
      simp [pfAux]
    | succ m =>
      simp only [pfAux]
      split_ifs with h
      · refine sum_congr rfl fun b hb => ?_
        have h1 := card_erase_le (s := s.erase (s.min' h)) (a := b)
        have h2 := card_erase_of_mem (min'_mem s h)
        rw [ih m _ (by omega) (by omega)]
      · rfl

/-- Expansion of `pfOn` along the least element. -/
lemma pfOn_expand (A : Matrix ι ι R) {s : Finset ι} (h : s.Nonempty) :
    pfOn A s = ∑ b ∈ s.erase (s.min' h),
      (-1) ^ (rankIn s b + 1) * A (s.min' h) b * pfOn A ((s.erase (s.min' h)).erase b) := by
  obtain ⟨c, hc⟩ : ∃ c, s.card = c + 1 := ⟨s.card - 1, by have := h.card_pos; omega⟩
  rw [pfOn, hc]
  simp only [pfAux, dite_eq_left h]
  refine sum_congr rfl fun b hb => ?_
  have h1 := card_erase_le (s := s.erase (s.min' h)) (a := b)
  have h2 := card_erase_of_mem (min'_mem s h)
  rw [pfOn, pfAux_fuel A c _ _ (by omega) le_rfl]

/-! ### Zero blocks -/

/-- If `A` vanishes on `B × B` for some `B ⊆ s` with `2 |B| > |s|`, then `pfOn A s = 0`. -/
theorem pfOn_eq_zero_of_zero_block (A : Matrix ι ι R) {s B : Finset ι} (hBs : B ⊆ s)
    (hz : ∀ i ∈ B, ∀ j ∈ B, A i j = 0) (hcard : s.card < 2 * B.card) : pfOn A s = 0 := by
  suffices H : ∀ n (s B : Finset ι), s.card = n → B ⊆ s → (∀ i ∈ B, ∀ j ∈ B, A i j = 0) →
      s.card < 2 * B.card → pfOn A s = 0 from H _ s B rfl hBs hz hcard
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s B hn hBs hz hcard
  rcases s.eq_empty_or_nonempty with rfl | h
  · obtain rfl : B = ∅ := subset_empty.mp hBs
    simp at hcard
  rw [pfOn_expand A h]
  refine sum_eq_zero fun b hb => ?_
  have hms : s.min' h ∈ s := min'_mem s h
  by_cases hmb : s.min' h ∈ B ∧ b ∈ B
  · rw [hz _ hmb.1 b hmb.2]; ring
  · have h1 := card_erase_of_mem hb
    have h2 := card_erase_of_mem hms
    have h3 : 0 < (s.erase (s.min' h)).card := card_pos.mpr ⟨b, hb⟩
    have hB' : B.card ≤ ((B.erase (s.min' h)).erase b).card + 1 := by
      by_cases hm : s.min' h ∈ B
      · have hb' : b ∉ B.erase (s.min' h) := fun h' => hmb ⟨hm, mem_of_mem_erase h'⟩
        rw [erase_eq_of_notMem hb', card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]
        have := pred_card_le_card_erase (s := B) (a := b)
        omega
    rw [ih _ (by omega) _ ((B.erase (s.min' h)).erase b) rfl
      (erase_subset_erase _ (erase_subset_erase _ hBs))
      (fun i hi j hj => hz i (mem_of_mem_erase (mem_of_mem_erase hi)) j
        (mem_of_mem_erase (mem_of_mem_erase hj))) (by omega)]
    ring

/-! ### Auxiliary facts on `rankIn`, `orderEmbOfFin` and signs -/

lemma neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

lemma rankIn_union {P B : Finset ι} (h : Disjoint P B) (q : ι) :
    rankIn (P ∪ B) q = rankIn P q + rankIn B q := by
  unfold rankIn
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma rankIn_erase {s : Finset ι} {x : ι} (hx : x ∈ s) (q : ι) :
    rankIn s q = rankIn (s.erase x) q + if x < q then 1 else 0 := by
  unfold rankIn
  rw [filter_erase]
  split_ifs with h
  · have hmem : x ∈ s.filter (· < q) := mem_filter.mpr ⟨hx, h⟩
    rw [card_erase_of_mem hmem]
    have := card_pos.mpr ⟨x, hmem⟩
    omega
  · have hmem : x ∉ s.filter (· < q) := fun hmem => h (mem_filter.mp hmem).2
    rw [erase_eq_of_notMem hmem]
    simp

lemma rankIn_eq_zero_of_le {s : Finset ι} {m : ι} (hm : ∀ x ∈ s, m ≤ x) : rankIn s m = 0 := by
  unfold rankIn
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun x hx => not_lt.mpr (hm x hx)

lemma sum_rankIn_erase_erase {s Q : Finset ι} {x z : ι} (hx : x ∈ s) (hz : z ∈ s) (hxz : x ≠ z)
    (hxQ : ∀ q ∈ Q, x < q) :
    ∑ q ∈ Q, rankIn s q =
      ∑ q ∈ Q, rankIn ((s.erase x).erase z) q + Q.card + (Q.filter (z < ·)).card := by
  have hz' : z ∈ s.erase x := mem_erase.mpr ⟨hxz.symm, hz⟩
  rw [card_filter, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [rankIn_erase hx q, rankIn_erase hz' q, ite_eq_left (hxQ q hq)]
  ring

lemma card_filter_gt_add_card_filter_lt {Q : Finset ι} {z : ι} (hz : z ∉ Q) :
    (Q.filter (z < ·)).card + (Q.filter (· < z)).card = Q.card := by
  rw [card_filter, card_filter, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ≠ z := fun h => hz (h ▸ hq)
  rcases lt_or_gt_of_ne hq' with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

lemma rankIn_orderEmbOfFin (s : Finset ι) {k : ℕ} (h : s.card = k) (j : Fin k) :
    rankIn s (s.orderEmbOfFin h j) = j := by
  have : s.filter (· < s.orderEmbOfFin h j) = (Iio j).map (s.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      have : x ∈ Set.range (s.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, (s.orderEmbOfFin h).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨orderEmbOfFin_mem s h i, (s.orderEmbOfFin h).lt_iff_lt.mpr hi⟩
  rw [rankIn, this, card_map, Fin.card_Iio]

lemma orderEmbOfFin_erase (s : Finset ι) {k : ℕ} (h : s.card = k + 1) (j : Fin (k + 1)) {x : ι}
    (hx : s.orderEmbOfFin h j = x) (h' : (s.erase x).card = k) :
    ⇑((s.erase x).orderEmbOfFin h') = (s.orderEmbOfFin h) ∘ j.succAbove := by
  subst hx
  symm
  apply orderEmbOfFin_unique
  · intro i
    simp only [Function.comp_apply, mem_erase, ne_eq, orderEmbOfFin_mem, and_true]
    rw [(s.orderEmbOfFin h).injective.eq_iff]
    exact Fin.succAbove_ne j i
  · exact (s.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j)

lemma sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] (s : Finset ι) {k : ℕ} (h : s.card = k)
    (f : ι → M) : ∑ x ∈ s, f x = ∑ j : Fin k, f (s.orderEmbOfFin h j) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ s h]
  rw [sum_map]
  rfl

/-! ### Zero block of half size: the determinant formula -/

/-- Explicit-sign version of `pfOn_eq_det_of_zero_block`: the sign is
`(-1) ^ ∑_{p ∈ P} rank_{P ∪ B}(p)`. -/
lemma pfOn_eq_sign_mul_det (A : Matrix ι ι R) (hA : ∀ i j, A j i = -A i j) :
    ∀ (k : ℕ) (P B : Finset ι) (hP : P.card = k) (hB : B.card = k), Disjoint P B →
    (∀ i ∈ B, ∀ j ∈ B, A i j = 0) →
    pfOn A (P ∪ B) = (-1) ^ (∑ p ∈ P, rankIn (P ∪ B) p) *
      (A.submatrix (P.orderEmbOfFin hP) (B.orderEmbOfFin hB)).det := by
  intro k
  induction k with
  | zero =>
    intro P B hP hB _ _
    obtain rfl : P = ∅ := card_eq_zero.mp hP
    obtain rfl : B = ∅ := card_eq_zero.mp hB
    simp
  | succ k ih =>
    intro P B hP hB hPB hz
    have hPne : P.Nonempty := card_pos.mp (by omega)
    have hs : (P ∪ B).Nonempty := hPne.mono subset_union_left
    have hm_min : ∀ x ∈ P ∪ B, (P ∪ B).min' hs ≤ x := fun x hx => min'_le _ x hx
    have hms : (P ∪ B).min' hs ∈ P ∪ B := min'_mem _ hs
    rw [pfOn_expand A hs]
    generalize (P ∪ B).min' hs = m at hm_min hms ⊢
    have hm0 : rankIn (P ∪ B) m = 0 := rankIn_eq_zero_of_le hm_min
    rcases mem_union.mp hms with hmP | hmB
    · -- case `m ∈ P`: expand the determinant along its first row
      have hmB : m ∉ B := disjoint_left.mp hPB hmP
      have hserase : (P ∪ B).erase m = P.erase m ∪ B := by
        rw [erase_union_distrib, erase_eq_of_notMem hmB]
      rw [hserase, sum_union (disjoint_of_subset_left (erase_subset _ _) hPB)]
      rw [sum_eq_zero (s := P.erase m) ?_, zero_add]
      swap
      · intro b hb
        have hbB : b ∉ B := disjoint_left.mp hPB (mem_of_mem_erase hb)
        have h1 := card_erase_of_mem hb
        have h2 := card_erase_of_mem hmP
        rw [erase_union_distrib, erase_eq_of_notMem hbB,
          pfOn_eq_zero_of_zero_block A subset_union_right hz ?_, mul_zero]
        rw [card_union_of_disjoint (disjoint_of_subset_left
          ((erase_subset _ _).trans (erase_subset _ _)) hPB)]
        omega
      have hP0 : P.orderEmbOfFin hP 0 = m := by
        rw [show (0 : Fin (k + 1)) = ⟨0, by omega⟩ from rfl, orderEmbOfFin_zero hP (by omega)]
        exact le_antisymm (min'_le P m hmP) (hm_min _ (mem_union_left _ (min'_mem P _)))
      rw [Matrix.det_succ_row_zero, mul_sum, sum_orderEmbOfFin B hB]
      refine sum_congr rfl fun j _ => ?_
      have hbB : B.orderEmbOfFin hB j ∈ B := orderEmbOfFin_mem B hB j
      have e6 : rankIn B (B.orderEmbOfFin hB j) = j := rankIn_orderEmbOfFin B hB j
      generalize hb : B.orderEmbOfFin hB j = b at hbB e6 ⊢
      have hbP : b ∉ P := disjoint_right.mp hPB hbB
      have hmb : m < b :=
        lt_of_le_of_ne (hm_min b (mem_union_right _ hbB)) (fun h => hmB (h ▸ hbB))
      have hP' : (P.erase m).card = k := by rw [card_erase_of_mem hmP, hP]; rfl
      have hB' : (B.erase b).card = k := by rw [card_erase_of_mem hbB, hB]; rfl
      have hset : (P.erase m ∪ B).erase b = P.erase m ∪ B.erase b := by
        rw [erase_union_distrib, erase_eq_of_notMem (fun h => hbP (mem_of_mem_erase h))]
      have hPB' : Disjoint (P.erase m) (B.erase b) :=
        disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) hPB)
      rw [hset, ih (P.erase m) (B.erase b) hP' hB' hPB'
        (fun i hi j hj => hz i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)),
        orderEmbOfFin_erase P hP 0 hP0 hP', orderEmbOfFin_erase B hB j hb hB']
      have hsign : (-1 : R) ^ (rankIn (P ∪ B) b + 1) *
          (-1) ^ (∑ p ∈ P.erase m, rankIn (P.erase m ∪ B.erase b) p) =
          (-1) ^ (∑ p ∈ P, rankIn (P ∪ B) p) * (-1) ^ (j : ℕ) := by
        rw [← pow_add, ← pow_add]
        apply neg_one_pow_congr
        have e1 : ∑ p ∈ P, rankIn (P ∪ B) p =
            rankIn (P ∪ B) m + ∑ p ∈ P.erase m, rankIn (P ∪ B) p :=
          (add_sum_erase P _ hmP).symm
        have e2 := sum_rankIn_erase_erase (s := P ∪ B) (Q := P.erase m) hms
          (mem_union_right _ hbB) (ne_of_lt hmb) (fun q hq => lt_of_le_of_ne
            (hm_min q (mem_union_left _ (mem_of_mem_erase hq))) (Ne.symm (ne_of_mem_erase hq)))
        rw [hserase, hset] at e2
        have e3 := card_filter_gt_add_card_filter_lt (Q := P.erase m) (z := b)
          (fun h => hbP (mem_of_mem_erase h))
        have e4 : ((P.erase m).filter (· < b)).card + 1 = rankIn P b := by
          have hmem : m ∈ P.filter (· < b) := mem_filter.mpr ⟨hmP, hmb⟩
          rw [filter_erase, card_erase_of_mem hmem, rankIn]
          have := card_pos.mpr ⟨m, hmem⟩
          omega
        have e5 := rankIn_union hPB b
        omega
      simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Fin.succAbove_zero, hP0, hb]
      linear_combination (A m b * (A.submatrix (⇑(P.orderEmbOfFin hP) ∘ Fin.succ)
        (⇑(B.orderEmbOfFin hB) ∘ j.succAbove)).det) * hsign
    · -- case `m ∈ B`: expand the determinant along its first column
      have hmP : m ∉ P := disjoint_right.mp hPB hmB
      have hserase : (P ∪ B).erase m = P ∪ B.erase m := by
        rw [erase_union_distrib, erase_eq_of_notMem hmP]
      rw [hserase, sum_union (disjoint_of_subset_right (erase_subset _ _) hPB)]
      rw [sum_eq_zero (s := B.erase m) ?_, add_zero]
      swap
      · intro b hb
        rw [hz m hmB b (mem_of_mem_erase hb)]
        ring
      have hB0 : B.orderEmbOfFin hB 0 = m := by
        rw [show (0 : Fin (k + 1)) = ⟨0, by omega⟩ from rfl, orderEmbOfFin_zero hB (by omega)]
        exact le_antisymm (min'_le B m hmB) (hm_min _ (mem_union_right _ (min'_mem B _)))
      rw [Matrix.det_succ_column_zero, mul_sum, sum_orderEmbOfFin P hP]
      refine sum_congr rfl fun i _ => ?_
      have hpP : P.orderEmbOfFin hP i ∈ P := orderEmbOfFin_mem P hP i
      have e6 : rankIn P (P.orderEmbOfFin hP i) = i := rankIn_orderEmbOfFin P hP i
      generalize hp : P.orderEmbOfFin hP i = p at hpP e6 ⊢
      have hpB : p ∉ B := disjoint_left.mp hPB hpP
      have hmp : m < p :=
        lt_of_le_of_ne (hm_min p (mem_union_left _ hpP)) (fun h => hmP (h ▸ hpP))
      have hP' : (P.erase p).card = k := by rw [card_erase_of_mem hpP, hP]; rfl
      have hB' : (B.erase m).card = k := by rw [card_erase_of_mem hmB, hB]; rfl
      have hset : (P ∪ B.erase m).erase p = P.erase p ∪ B.erase m := by
        rw [erase_union_distrib, erase_eq_of_notMem (fun h => hpB (mem_of_mem_erase h))]
      have hPB' : Disjoint (P.erase p) (B.erase m) :=
        disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) hPB)
      rw [hset, ih (P.erase p) (B.erase m) hP' hB' hPB'
        (fun i hi j hj => hz i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)),
        orderEmbOfFin_erase P hP i hp hP', orderEmbOfFin_erase B hB 0 hB0 hB']
      have hsign : (-1 : R) ^ (rankIn (P ∪ B) p + 1) *
          (-1) ^ (∑ q ∈ P.erase p, rankIn (P.erase p ∪ B.erase m) q) * (-1) =
          (-1) ^ (∑ q ∈ P, rankIn (P ∪ B) q) * (-1) ^ (i : ℕ) := by
        rw [← pow_add, ← pow_succ, ← pow_add]
        apply neg_one_pow_congr
        have e1 : ∑ q ∈ P, rankIn (P ∪ B) q =
            rankIn (P ∪ B) p + ∑ q ∈ P.erase p, rankIn (P ∪ B) q :=
          (add_sum_erase P _ hpP).symm
        have e2 := sum_rankIn_erase_erase (s := P ∪ B) (Q := P.erase p) hms
          (mem_union_left _ hpP) (ne_of_lt hmp) (fun q hq => lt_of_le_of_ne
            (hm_min q (mem_union_left _ (mem_of_mem_erase hq)))
            (fun h => hmP (h ▸ mem_of_mem_erase hq)))
        rw [hserase, hset] at e2
        have e3 := card_filter_gt_add_card_filter_lt (Q := P.erase p) (z := p)
          (notMem_erase p P)
        have e4 : ((P.erase p).filter (· < p)).card = rankIn P p := by
          rw [filter_erase, erase_eq_of_notMem (a := p) (s := P.filter (· < p)) (by simp),
            rankIn]
        omega
      simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Fin.succAbove_zero, hB0, hp]
      rw [hA p m]
      linear_combination (A p m * (A.submatrix (⇑(P.orderEmbOfFin hP) ∘ i.succAbove)
        (⇑(B.orderEmbOfFin hB) ∘ Fin.succ)).det) * hsign

/-- If `A` is alternating, `s = P ∪ B` with `P`, `B` disjoint of the same size, and `A` vanishes on
`B × B`, then `pfOn A s` is, up to sign, the determinant of the `P × B` block. -/
theorem pfOn_eq_det_of_zero_block (A : Matrix ι ι R) (hA : ∀ i j, A j i = -A i j)
    {P B : Finset ι} (hPB : Disjoint P B) {k : ℕ} (hP : P.card = k) (hB : B.card = k)
    (hz : ∀ i ∈ B, ∀ j ∈ B, A i j = 0) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      pfOn A (P ∪ B) = ε * (A.submatrix (P.orderEmbOfFin hP) (B.orderEmbOfFin hB)).det :=
  ⟨_, neg_one_pow_eq_or R _, pfOn_eq_sign_mul_det A hA k P B hP hB hPB hz⟩

end PNTF
