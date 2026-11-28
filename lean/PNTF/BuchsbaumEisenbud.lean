import PNTF.Duality
import PNTF.Literature.BuchsbaumEisenbud
import PNTF.Literature.EagonNorthcott

/-!
# Proposition 2.3 via the Buchsbaum–Eisenbud structure theorem

FORMALIZATION NOTE: the two results from the literature below are not formalized; they are stated
as propositions and taken as explicit hypotheses `hBE`, `hEN` by the glue theorems. Neither main
theorem imports this file.

This file splits Proposition 2.3 (`PNTF/HilbertFunction.lean`) into

* two **results from the literature**, not formalized, stated as propositions in the standard form
  of the literature (`PNTF/Literature/`; `PNTF.S1J`, `PNTF.BEData` are defined in
  `PNTF/BEData.lean`):
  * `PNTF.BuchsbaumEisenbudStatement`: the Buchsbaum–Eisenbud structure theorem for the
    codimension-three Gorenstein ideal `J = I(L)` (graded form), packaged as `PNTF.BEData`;
  * `PNTF.EagonNorthcottStatement`: an `(m+1) × m` graded matrix of forms in three
    variables without constant entries has maximal minors with a common zero in `ℙ²(ℂ)`
    (Eagon–Northcott height bound for maximal minors + projective dimension count; this is the
    paper's "determinantal variety of codimension two + affine dimension theorem" step);
* the **paper's own argument**, as lemmas about `BEData`:
  * `PNTF.BEData.two_mul_DT`: `2 DT(d) = #{q_i ≤ d+1} - #{q_i ≥ d+2} - 1`;
  * `PNTF.BEData.card_high_lt_card_low`: `#{q_i ≥ d+2} < #{q_i ≤ d+1}` (zero-block Pfaffian argument);
  * `PNTF.BEData.hasCommonComplexZero_low`: if `DT(d) = 0`, the generators of degree `≤ d+1` have a
    common zero in `ℙ²(ℂ)` (Pfaffian = maximal minor, then Eagon–Northcott);
  * `PNTF.BEData.exists_eq_sum_mul_g`: every element of `J_e` is an `S`-combination of the
    generators of degree `≤ e`;
* the **glue** (proved): `PNTF.DT_nonneg_via_BE` and `PNTF.hasCommonComplexZero_via_BE` have the
  statements of the two consequences of Proposition 2.3 in `PNTF/HilbertFunction.lean`, under the
  hypotheses `BuchsbaumEisenbudStatement` (and `EagonNorthcottStatement` for the second).

New objects:
* `PNTF.S1J L e`: `S₁ J_{e-1} = x₁J_{e-1} + x₂J_{e-1} + x₃J_{e-1} ⊆ S_e`; the number of minimal
  generators of `J` in degree `e` is `dim J_e - dim S₁J_{e-1}` (graded Nakayama).
* `PNTF.BEData L`: the data provided by Buchsbaum–Eisenbud (see its docstring).
-/

noncomputable section

open MvPolynomial Finset

namespace PNTF

variable {d : ℕ}

/-! ### The paper's argument (Proposition 2.3) -/

namespace BEData

variable {L : Functional d}

/-- **Proposition 2.3**, the identity: `2 DT(d) = #{q_i ≤ d+1} - #{q_i ≥ d+2} - 1`
(the Hilbert function identity at `k = d + 1` and the symmetry of `T`). -/
theorem two_mul_DT (B : BEData L) :
    2 * DT L d = ((univ.filter fun i => B.q i ≤ d + 1).card : ℤ) -
      (univ.filter fun i => d + 2 ≤ B.q i).card - 1 := by
  have hh := B.hilbert (d + 1) (by omega)
  have hfilt : (univ.filter fun i => 2 * d + 3 ≤ (d + 1) + B.q i) =
      univ.filter fun i => d + 2 ≤ B.q i := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [hfilt] at hh
  have hs := T_symm L ((d : ℤ) + 1)
  rw [show 2 * (d : ℤ) - ((d : ℤ) + 1) = (d : ℤ) - 1 by ring] at hs
  simp only [D2T, DT] at hh ⊢
  push_cast at hh
  rw [show (d : ℤ) + 1 - 1 = d by ring, show (d : ℤ) + 1 - 2 = d - 1 by ring] at hh
  linarith

/-- `x` is an `S`-combination of the generators of degree `≤ e`. -/
private def IsComb (B : BEData L) (e : ℕ) (x : S) : Prop :=
  ∃ m : Fin B.n → S, (∀ i, B.q i ≤ e ∨ m i = 0) ∧ x = ∑ i, m i * B.g i

private lemma isComb_zero (B : BEData L) (e : ℕ) : B.IsComb e 0 :=
  ⟨0, fun _ => Or.inr rfl, by simp⟩

private lemma IsComb.add {B : BEData L} {e : ℕ} {x y : S} (hx : B.IsComb e x)
    (hy : B.IsComb e y) : B.IsComb e (x + y) := by
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨m', hm', rfl⟩ := hy
  refine ⟨m + m', fun i => ?_, by simp [add_mul, Finset.sum_add_distrib]⟩
  rcases hm i with h | h
  · exact Or.inl h
  rcases hm' i with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by simp [h, h'])

private lemma IsComb.mul_left {B : BEData L} {e : ℕ} {x : S} (hx : B.IsComb e x) (c : S) :
    B.IsComb e (c * x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  refine ⟨fun i => c * m i, fun i => ?_, by simp [Finset.mul_sum, mul_assoc]⟩
  rcases hm i with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [h])

private lemma IsComb.smul {B : BEData L} {e : ℕ} {x : S} (hx : B.IsComb e x) (c : ℝ) :
    B.IsComb e (c • x) := by
  rw [smul_eq_C_mul]
  exact hx.mul_left _

private lemma IsComb.mono {B : BEData L} {e e' : ℕ} {x : S} (hx : B.IsComb e x) (h : e ≤ e') :
    B.IsComb e' x := by
  obtain ⟨m, hm, rfl⟩ := hx
  exact ⟨m, fun i => (hm i).imp_left (fun hi => hi.trans h), rfl⟩

private lemma isComb_g (B : BEData L) (i : Fin B.n) : B.IsComb (B.q i) (B.g i) := by
  classical
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · exact Or.inl (by rw [hj])
    · exact Or.inr (by simp [hj])
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

private lemma isComb_of_mem_span (B : BEData L) {e : ℕ} {x : S}
    (hx : x ∈ Submodule.span ℝ {x | ∃ i, B.q i = e ∧ x = B.g i}) : B.IsComb e x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact hi ▸ B.isComb_g i
  | zero => exact B.isComb_zero e
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ _ h => exact h.smul c

/-- Every element of `J_e` is an `S`-combination of the generators of degree `≤ e`. -/
private lemma isComb_of_mem_J (B : BEData L) (e : ℕ) :
    ∀ u : J L e, B.IsComb e ((u : Sk e) : S) := by
  induction e with
  | zero =>
    intro u
    have hu : ((u : Sk 0) : S) ∈ (J L 0).map (Sk 0).subtype := Submodule.mem_map_of_mem u.2
    rw [B.span_eq 0] at hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hu
    have hy0 : y = 0 := by
      obtain ⟨y', hy', rfl⟩ := hy
      simp only [S1J] at hy'
      rw [SetLike.mem_coe, Submodule.mem_bot] at hy'
      simp [hy']
    rw [← hyz, hy0, zero_add]
    exact B.isComb_of_mem_span hz
  | succ e ih =>
    intro u
    have hu : ((u : Sk (e + 1)) : S) ∈ (J L (e + 1)).map (Sk (e + 1)).subtype :=
      Submodule.mem_map_of_mem u.2
    rw [B.span_eq (e + 1)] at hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hu
    rw [← hyz]
    refine IsComb.add ?_ (B.isComb_of_mem_span hz)
    obtain ⟨y', hy', rfl⟩ := hy
    clear hyz hu
    simp only [S1J] at hy'
    rw [SetLike.mem_coe] at hy'
    induction hy' using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, v, hfv⟩ := hf
      rw [Submodule.subtype_apply, hfv]
      exact ((ih v).mul_left (X a)).mono (Nat.le_succ e)
    | zero => simpa using B.isComb_zero (e + 1)
    | add _ _ _ _ h₁ h₂ => simpa using h₁.add h₂
    | smul c _ _ h => simpa using h.smul c

/-- Every element of `J_e` is an `S`-combination of the generators of degree `≤ e`
(from `span_eq`, by induction on `e`). -/
theorem exists_eq_sum_mul_g (B : BEData L) {e : ℕ} (u : J L e) :
    ∃ m : Fin B.n → S, (∀ i, B.q i ≤ e ∨ m i = 0) ∧ ((u : Sk e) : S) = ∑ i, m i * B.g i :=
  B.isComb_of_mem_J e u

end BEData

section Prop23Helpers

variable {L : Functional d}


/-- `(k + 1)(k + 2)/2 < (k + 3)(k + 4)/2`. -/
private lemma tri_lt (k : ℕ) : (k + 1) * (k + 2) / 2 < (k + 1 + 1 + 1) * (k + 1 + 1 + 2) / 2 := by
  have h : (k + 1 + 1 + 1) * (k + 1 + 1 + 2) = (k + 1) * (k + 2) + (2 * k + 5) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]
  omega

/-- Some generator has degree `≤ d + 1`: otherwise `J_{d+1} = 0`, so `T(d+1) = dim S_{d+1}`,
which exceeds `dim S_{d-1} ≥ T(d-1) = T(d+1)`. -/
private lemma BEData.exists_q_le (B : BEData L) : ∃ i, B.q i ≤ d + 1 := by
  by_contra h
  push Not at h
  have hJ : J L (d + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨m, hm, hu'⟩ := B.exists_eq_sum_mul_g ⟨u, hu⟩
    have h0 : ((u : Sk (d + 1)) : S) = 0 := by
      rw [show ((u : Sk (d + 1)) : S) = (((⟨u, hu⟩ : J L (d + 1)) : Sk (d + 1)) : S) from rfl, hu']
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases hm i with hq | h0
      · exact absurd hq (by have := h i; omega)
      · rw [h0, zero_mul]
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have hA : Module.finrank ℝ (A L (d + 1)) = Module.finrank ℝ (Sk (d + 1)) := by
    have h1 : Module.finrank ℝ (A L (d + 1)) + Module.finrank ℝ (J L (d + 1)) =
        Module.finrank ℝ (Sk (d + 1)) := Submodule.finrank_quotient_add_finrank (J L (d + 1))
    have h2 : Module.finrank ℝ (J L (d + 1)) = 0 := by
      rw [hJ]
      exact finrank_bot ℝ _
    omega
  have hT : ∀ m : ℕ, T L (m : ℤ) = Module.finrank ℝ (A L m) := by
    intro m
    rw [T, Int.toNat_natCast]
    split_ifs with hm
    · omega
    · rfl
  have hs := T_symm L ((d : ℤ) + 1)
  rw [show 2 * (d : ℤ) - ((d : ℤ) + 1) = (d : ℤ) - 1 by ring,
    show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by push_cast; ring, hT, hA, finrank_Sk] at hs
  cases d with
  | zero =>
    simp [T] at hs
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) by push_cast; ring, hT] at hs
    have hs' : (k + 1 + 1 + 1) * (k + 1 + 1 + 2) / 2 = Module.finrank ℝ (A L k) := by
      exact_mod_cast hs
    have h2 : Module.finrank ℝ (A L k) ≤ Module.finrank ℝ (Sk k) :=
      Submodule.finrank_quotient_le (J L k)
    rw [finrank_Sk] at h2
    have h3 := tri_lt k
    clear hs hA hT
    generalize (k + 1) * (k + 2) = P at h2 h3
    generalize (k + 1 + 1 + 1) * (k + 1 + 1 + 2) = Q at hs' h3
    omega


/-- Deleting the `a`-th element of `s` and listing the rest in increasing order is the same as
listing `s` in increasing order and skipping the index `a`. -/
lemma orderEmbOfFin_erase_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ}
    (hs : s.card = m + 1) (a : Fin (m + 1)) (h : (s.erase (s.orderEmbOfFin hs a)).card = m) :
    ((s.erase (s.orderEmbOfFin hs a)).orderEmbOfFin h : Fin m → α) =
      fun x => s.orderEmbOfFin hs (a.succAbove x) := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro x
    rw [mem_erase]
    exact ⟨fun hx => Fin.succAbove_ne a x ((s.orderEmbOfFin hs).injective hx),
      orderEmbOfFin_mem _ _ _⟩
  · exact (s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove a)

/-- If `Ψ` is alternating, vanishes on `H × H`, `|Lo| = |H| + 1` with `Lo`, `H` disjoint, and `z`
is a common zero of the maximal minors of the (complexified) `Lo × H` block, then `z` is a zero of
the Pfaffian of `Ψ` on `(Lo \ {i}) ∪ H` for every `i ∈ Lo`. -/
lemma aeval_pfOn_erase_union_eq_zero {n m : ℕ} (Ψ : Matrix (Fin n) (Fin n) S)
    (hskew : ∀ i j, Ψ j i = -Ψ i j) {Lo H : Finset (Fin n)} (hLo : Lo.card = m + 1)
    (hH : H.card = m) (hdisj : Disjoint Lo H) (hzero : ∀ i ∈ H, ∀ j ∈ H, Ψ i j = 0)
    (z : Fin 3 → ℂ)
    (hz : ∀ a : Fin (m + 1), eval z (((Ψ.submatrix (Lo.orderEmbOfFin hLo)
      (H.orderEmbOfFin hH)).map (map (algebraMap ℝ ℂ))).submatrix a.succAbove id).det = 0)
    {i : Fin n} (hi : i ∈ Lo) : aeval z (pfOn Ψ (Lo.erase i ∪ H)) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, Lo.orderEmbOfFin hLo a = i := by
    have : i ∈ Set.range (Lo.orderEmbOfFin hLo) := by
      rw [range_orderEmbOfFin]
      exact hi
    exact this
  have hP : (Lo.erase (Lo.orderEmbOfFin hLo a)).card = m := by
    rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), hLo, Nat.add_sub_cancel]
  obtain ⟨ε, -, hε⟩ := pfOn_eq_det_of_zero_block Ψ hskew
    (disjoint_of_subset_left (erase_subset _ _) hdisj) hP hH hzero
  have hdet : aeval z (Ψ.submatrix ((Lo.erase (Lo.orderEmbOfFin hLo a)).orderEmbOfFin hP)
      (H.orderEmbOfFin hH)).det = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, RingHom.map_det_submatrix,
      orderEmbOfFin_erase_orderEmbOfFin hLo a hP]
    exact hz a
  rw [hε, map_mul, hdet, mul_zero]

namespace BEData

/-- If `L ≠ 0`, `J` is not generated by a single (necessarily constant) generator. -/
lemma n_ne_one (hL : L ≠ 0) (B : BEData L) : B.n ≠ 1 := by
  intro hn
  have i₀ : Fin B.n := ⟨0, by omega⟩
  have hempty : (univ : Finset (Fin B.n)).erase i₀ = ∅ := by
    rw [← card_eq_zero, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hn]
  obtain ⟨c, hc, hg⟩ := B.g_eq i₀
  rw [hempty, pfOn_empty] at hg
  obtain ⟨u, hu, hgu⟩ := Submodule.mem_map.mp (B.g_mem i₀)
  have hgC : ((u : Sk (B.q i₀)) : S) = C c := by
    rw [Submodule.subtype_apply] at hgu
    rw [hgu, hg, smul_eq_C_mul, mul_one]
  have hq : B.q i₀ = 0 := by
    have h1 := (mem_homogeneousSubmodule _ _).mp u.2
    rw [hgC] at h1
    have h2 := h1.totalDegree (by simpa using hc)
    rw [totalDegree_C] at h2
    exact h2.symm
  apply hL
  ext f
  have key := hu (by omega) (f : S) (by rw [hq, Nat.sub_zero]; exact f.2)
  rw [hgC, ← smul_eq_C_mul, map_smul, smul_eq_mul] at key
  have hev : L.ev (f : S) = L f := by
    simp only [Functional.ev, LinearMap.comp_apply]
    congr 1
    ext1
    simp [proj_apply_coe, homogeneousComponent_of_mem f.2]
  rw [hev] at key
  simpa [hc] using key

lemma low_disjoint_high (B : BEData L) :
    Disjoint (univ.filter fun i => B.q i ≤ d + 1) (univ.filter fun i => d + 2 ≤ B.q i) := by
  rw [disjoint_filter]
  intro i _ h1 h2
  omega

lemma card_low_add_card_high (B : BEData L) :
    (univ.filter fun i => B.q i ≤ d + 1).card + (univ.filter fun i => d + 2 ≤ B.q i).card =
      B.n := by
  rw [← card_union_of_disjoint B.low_disjoint_high]
  have : ((univ.filter fun i => B.q i ≤ d + 1) ∪ (univ.filter fun i => d + 2 ≤ B.q i)) =
      univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  rw [this, card_univ, Fintype.card_fin]

lemma card_low_eq_of_DT_eq_zero (B : BEData L) (h : DT L d = 0) :
    (univ.filter fun i => B.q i ≤ d + 1).card = (univ.filter fun i => d + 2 ≤ B.q i).card + 1 := by
  have := B.two_mul_DT
  rw [h] at this
  omega

lemma one_le_card_high (hL : L ≠ 0) (B : BEData L) (h : DT L d = 0) :
    1 ≤ (univ.filter fun i => d + 2 ≤ B.q i).card := by
  have h1 := B.card_low_eq_of_DT_eq_zero h
  have h2 := B.card_low_add_card_high
  have h3 := B.n_ne_one hL
  omega

lemma Ψ_eq_zero_of_high (B : BEData L) :
    ∀ i ∈ (univ.filter fun i => d + 2 ≤ B.q i), ∀ j ∈ (univ.filter fun i => d + 2 ≤ B.q i),
      B.Ψ i j = 0 := by
  intro i hi j hj
  simp only [mem_filter, mem_univ, true_and] at hi hj
  exact B.eq_zero_of_le i j (by omega)

lemma erase_eq_low_erase_union_high (B : BEData L) {i : Fin B.n} (hi : B.q i ≤ d + 1) :
    (univ : Finset (Fin B.n)).erase i =
      (univ.filter fun j => B.q j ≤ d + 1).erase i ∪ univ.filter fun j => d + 2 ≤ B.q j := by
  ext j
  simp only [mem_erase, mem_union, mem_filter, mem_univ, true_and, and_true]
  constructor
  · intro hj
    by_cases hq : B.q j ≤ d + 1
    · exact Or.inl ⟨hj, hq⟩
    · right
      omega
  · rintro (⟨hj, -⟩ | hj)
    · exact hj
    · rintro rfl
      omega

/-- The complexified entries of `Ψ` satisfy the degree hypothesis of
`EagonNorthcottStatement` with row weights `2d + 3 - q i` and column weights `-q j`. -/
lemma map_Ψ_eq_zero_or_isHomogeneous (B : BEData L) (i j : Fin B.n) :
    map (algebraMap ℝ ℂ) (B.Ψ i j) = 0 ∨
      (0 < (2 * (d : ℤ) + 3 - B.q i) + -(B.q j : ℤ) ∧
        (map (algebraMap ℝ ℂ) (B.Ψ i j)).IsHomogeneous
          ((2 * (d : ℤ) + 3 - B.q i) + -(B.q j : ℤ)).toNat) := by
  by_cases hle : 2 * d + 3 ≤ B.q i + B.q j
  · left
    rw [B.eq_zero_of_le i j hle, map_zero]
  · right
    refine ⟨by omega, ?_⟩
    have := (B.hom i j).map (algebraMap ℝ ℂ)
    convert this using 1
    omega

end BEData

end Prop23Helpers

namespace BEData

variable {L : Functional d}

/-- **Proposition 2.3**, the inequality `#{q_i ≥ d+2} ≤ #{q_i ≤ d+1} - 1`: otherwise deleting a row
and column in `{q_i ≤ d+1}` leaves a Pfaffian with a zero principal block larger than half its
size, contradicting the minimality of the corresponding generator. -/
theorem card_high_lt_card_low (hL : L ≠ 0) (B : BEData L) :
    (univ.filter fun i => d + 2 ≤ B.q i).card < (univ.filter fun i => B.q i ≤ d + 1).card := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := B.exists_q_le
  have hcard : (univ.filter fun i => B.q i ≤ d + 1).card +
      (univ.filter fun i => d + 2 ≤ B.q i).card = B.n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin B.n)))
      (fun i => B.q i ≤ d + 1)
    have hfn : (univ.filter fun i => ¬ B.q i ≤ d + 1) = univ.filter fun i => d + 2 ≤ B.q i := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [hfn, card_univ, Fintype.card_fin] at this
    exact this
  have hLo_pos : 1 ≤ (univ.filter fun i => B.q i ≤ d + 1).card :=
    Finset.card_pos.mpr ⟨i₀, by simp [hi₀]⟩
  -- The Pfaffian of `Ψ` with row and column `i₀` deleted vanishes (zero block on `H`).
  have hpf : pfOn B.Ψ (univ.erase i₀) = 0 := by
    refine pfOn_eq_zero_of_zero_block B.Ψ (B := univ.filter fun i => d + 2 ≤ B.q i) ?_ ?_ ?_
    · intro i hi
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      rintro rfl
      simp only [mem_filter, mem_univ, true_and] at hi
      omega
    · intro i hi j hj
      apply B.eq_zero_of_le
      simp only [mem_filter, mem_univ, true_and] at hi hj
      omega
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
  have hg0 : B.g i₀ = 0 := by
    obtain ⟨c, -, hc⟩ := B.g_eq i₀
    rw [hc, hpf, smul_zero]
  -- Minimality in degree `e = q i₀`.
  set e := B.q i₀ with he
  set G : Finset S := ((univ.filter fun i => B.q i = e).erase i₀).image B.g with hG
  have hspan : Submodule.span ℝ {x | ∃ i, B.q i = e ∧ x = B.g i} ≤
      Submodule.span ℝ (G : Set S) := by
    rw [Submodule.span_le]
    rintro x ⟨i, hi, rfl⟩
    by_cases h : i = i₀
    · subst h
      rw [hg0]
      exact zero_mem _
    · apply Submodule.subset_span
      rw [hG, coe_image]
      exact Set.mem_image_of_mem _ (by simp [hi, h])
  have hle : (J L e).map (Sk e).subtype ≤
      (S1J L e).map (Sk e).subtype ⊔ Submodule.span ℝ (G : Set S) := by
    rw [B.span_eq e]
    exact sup_le_sup_left hspan _
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank ((S1J L e).map (Sk e).subtype)
    (Submodule.span ℝ (G : Set S))
  have h3 : Module.finrank ℝ (Submodule.span ℝ (G : Set S)) ≤ G.card :=
    finrank_span_finset_le_card G
  have h4 : G.card ≤ (univ.filter fun i => B.q i = e).card - 1 := by
    calc G.card ≤ ((univ.filter fun i => B.q i = e).erase i₀).card := card_image_le
      _ = _ := card_erase_of_mem (by simp [he])
  have h5 := B.card_eq e
  have h6 : 1 ≤ (univ.filter fun i => B.q i = e).card :=
    Finset.card_pos.mpr ⟨i₀, by simp [he]⟩
  rw [Submodule.finrank_map_subtype_eq] at h1 h2
  omega

/-- **Proposition 2.3**, the equality case: if `DT(d) = 0`, the generators of degree `≤ d + 1` have
a common zero in `ℙ²(ℂ)` (their Pfaffians are the maximal minors of the block of `Ψ` joining
`{q_i ≤ d+1}` to `{q_i ≥ d+2}`). -/
theorem hasCommonComplexZero_low (hEN : EagonNorthcottStatement) (hL : L ≠ 0) (B : BEData L)
    (h : DT L d = 0) :
    HasCommonComplexZero {f | ∃ i, B.q i ≤ d + 1 ∧ f = B.g i} := by
  have hLo := B.card_low_eq_of_DT_eq_zero h
  obtain ⟨z, hz0, hz⟩ := hEN _ (B.one_le_card_high hL h)
    ((B.Ψ.submatrix ((univ.filter fun i => B.q i ≤ d + 1).orderEmbOfFin hLo)
      ((univ.filter fun i => d + 2 ≤ B.q i).orderEmbOfFin rfl)).map (map (algebraMap ℝ ℂ)))
    (fun a => 2 * (d : ℤ) + 3 - B.q ((univ.filter fun i => B.q i ≤ d + 1).orderEmbOfFin hLo a))
    (fun b => -(B.q ((univ.filter fun i => d + 2 ≤ B.q i).orderEmbOfFin rfl b) : ℤ))
    (fun a b => B.map_Ψ_eq_zero_or_isHomogeneous _ _)
  refine ⟨z, hz0, ?_⟩
  rintro f ⟨i, hi, rfl⟩
  obtain ⟨c, -, hc⟩ := B.g_eq i
  rw [hc, B.erase_eq_low_erase_union_high hi, map_smul,
    aeval_pfOn_erase_union_eq_zero B.Ψ B.skew hLo rfl B.low_disjoint_high B.Ψ_eq_zero_of_high z
      hz (by simpa using hi), smul_zero]

end BEData

/-! ### Glue: the two consequences of Proposition 2.3 -/

/-- Same statement as `PNTF.DT_nonneg` (`PNTF/HilbertFunction.lean`), assuming the
Buchsbaum–Eisenbud structure theorem. -/
theorem DT_nonneg_via_BE (hBE : BuchsbaumEisenbudStatement) (L : Functional d) (hL : L ≠ 0) :
    0 ≤ DT L d := by
  obtain ⟨B⟩ := hBE d L hL
  have h1 := B.two_mul_DT
  have h2 : ((univ.filter fun i => d + 2 ≤ B.q i).card : ℤ) <
      (univ.filter fun i => B.q i ≤ d + 1).card := by
    exact_mod_cast B.card_high_lt_card_low hL
  omega

/-- Same statement as `PNTF.hasCommonComplexZero_of_DT_eq_zero` (`PNTF/HilbertFunction.lean`),
assuming the Buchsbaum–Eisenbud structure theorem and the Eagon–Northcott bound. -/
theorem hasCommonComplexZero_via_BE (hBE : BuchsbaumEisenbudStatement)
    (hEN : EagonNorthcottStatement) (L : Functional d) (hL : L ≠ 0) (h : DT L d = 0) :
    HasCommonComplexZero {f | ∃ u : J L d, f = ((u : Sk d) : S)} := by
  obtain ⟨B⟩ := hBE d L hL
  obtain ⟨z, hz0, hz⟩ := B.hasCommonComplexZero_low hEN hL h
  refine ⟨z, hz0, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨m, hm, hu⟩ := B.exists_eq_sum_mul_g u
  rw [hu, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hm i with hq | h0
  · rw [map_mul, hz _ ⟨i, by omega, rfl⟩, mul_zero]
  · rw [h0, zero_mul, map_zero]

end PNTF
