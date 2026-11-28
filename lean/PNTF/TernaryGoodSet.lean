import PNTF.TernaryCoordinates
import PNTF.SemialgebraicTS
import PNTF.QuadraticOpen
import PNTF.PolyMap
import PNTF.RealAlgebraic.RankLocus

/-!
# The good set on the boundary of the sums of `d + 1` squares (ternary forms)

Shared ingredients of the selection of a good boundary point (§2.1), in coordinates
`e : S_{2d} ≅ ℝⁿ`, with `Sq = squareImage e` (sums of `d + 1` squares) and
`Σ = sosConeCoordinates e`. They are used by the construction of a good boundary chart in
`PNTF/TernaryGoodChart.lean` (the route of the main theorem) and by the dimension-count version
`exists_goodSet` in `PNTF/TernaryGoodSetDim.lean`.

Ingredients:

* `exists_tuple_surjective`: for `d ≥ 2` some `d + 1` forms generate `S_{2d}` in degree `2d`
  (monomials `x^d, y^d, z^d, x^{3j} y^{d-2-3j} z²`), so `Sq` has interior points;
* Carathéodory: `Σ = ` sums of `dim S_{2d}` squares, hence semialgebraic and convex;
* the critical values of rank `≤ k` (`critVal`) are semialgebraic of dimension `≤ k`
  (rank condition as a projection; semialgebraic Sard);
* the dimension count: `dim (∂(int Sq) ∩ int Σ) ≥ n - 1` (`le_dim_frontier_inter`), the thin part
  meets the main boundary in dimension `≤ n - 2` (`dim_closure_diff_lt`), `closure (critVal (n-2))`
  has dimension `≤ n - 2` (`dim_closure`).

FORMALIZATION NOTE: not statements of the paper; they make the semialgebraic part of §2.1 explicit.
The paper cites [1, Lemma 2.1 and the proof of Proposition 2.2] for the interior points of `Sq` and
the boundary; here the interior points come from an explicit monomial tuple.
-/

noncomputable section

open MvPolynomial Set PNTF.Semialgebraic PNTF.PolyMap
open PNTF.TernarySumSqDraft PNTF.BoundarySecondOrderDraft PNTF.BoundaryNearestPointDraft
  PNTF.BoundaryNormalDraft PNTF.BoundaryIndexDraft

namespace PNTF.Ternary

/-! ### Interior points of the sums of `d + 1` squares -/

/-- FORMALIZATION NOTE: the monomial `x^a y^b z^c` is a form of degree `a + b + c`. -/
lemma tgm_mon_mem {a b c n : ℕ} (h : a + b + c = n) :
    (X 0 ^ a * X 1 ^ b * X 2 ^ c : S) ∈ Sk n := by
  subst h
  exact mul_mem_Sk (mul_mem_Sk ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X_pow _ _))
    ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X_pow _ _)))
    ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X_pow _ _))

/-- FORMALIZATION NOTE: divisibility of ternary monomials by exponentwise comparison. -/
lemma tgm_mon_factor {a b c A B C : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    (X 0 ^ A * X 1 ^ B * X 2 ^ C : S) =
      (X 0 ^ a * X 1 ^ b * X 2 ^ c) * (X 0 ^ (A - a) * X 1 ^ (B - b) * X 2 ^ (C - c)) := by
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le hc
  simp only [Nat.add_sub_cancel_left, pow_add]
  ring

/-- FORMALIZATION NOTE: a multiple `h_k q` lies in the range of the tuple product with `h`. -/
lemma tgm_mem_range {d : ℕ} (h : Fin (d + 1) → Sk d) (k : Fin (d + 1)) {q : S}
    (hq : q ∈ Sk d) :
    (h k : S) * q ∈ LinearMap.range ((Sk (2 * d)).subtype ∘ₗ tupleProduct d (d + 1) h) := by
  refine ⟨Pi.single k ⟨q, hq⟩, ?_⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply, tupleProduct_coe,
    Finset.sum_eq_single k
      (fun i _ hi => by rw [Pi.single_eq_of_ne hi, Submodule.coe_zero, mul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same]

/-- FORMALIZATION NOTE: the forms of degree `n` are spanned by the monomials of degree `n`. -/
lemma tgm_mem_of_monomials {n : ℕ} (M : Submodule ℝ S)
    (hM : ∀ a b c : ℕ, a + b + c = n → (X 0 ^ a * X 1 ^ b * X 2 ^ c : S) ∈ M)
    {p : S} (hp : p ∈ Sk n) : p ∈ M := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hdeg : s 0 + s 1 + s 2 = n := by
    have := ((mem_homogeneousSubmodule _ _).1 hp) (mem_support_iff.1 hs)
    rw [show (Finsupp.weight (1 : Fin 3 → ℕ)) = Finsupp.degree from
      Finsupp.degree_eq_weight_one.symm, Finsupp.degree_eq_sum, Fin.sum_univ_three] at this
    exact this
  have hmon : monomial s (p.coeff s) = p.coeff s • (X 0 ^ s 0 * X 1 ^ s 1 * X 2 ^ s 2 : S) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three,
      smul_eq_C_mul]
  rw [hmon]
  exact M.smul_mem _ (hM _ _ _ hdeg)

/-- FORMALIZATION NOTE: if every monomial of degree `2d` is divisible by one of the monomials
`x^{a_k} y^{b_k} z^{c_k}` of degree `d`, these monomials generate in degree `2d`. -/
lemma tgm_surjective_of_cover {d : ℕ} (ea eb ec : ℕ → ℕ)
    (hsum : ∀ k, ea k + eb k + ec k = d)
    (hcov : ∀ A B C : ℕ, A + B + C = 2 * d →
      ∃ k, k < d + 1 ∧ ea k ≤ A ∧ eb k ≤ B ∧ ec k ≤ C) :
    Function.Surjective (tupleProduct d (d + 1)
      (fun k : Fin (d + 1) => ⟨X 0 ^ ea k * X 1 ^ eb k * X 2 ^ ec k, tgm_mon_mem (hsum k)⟩)) := by
  intro p
  have hp : (p : S) ∈ LinearMap.range ((Sk (2 * d)).subtype ∘ₗ tupleProduct d (d + 1)
      (fun k : Fin (d + 1) => ⟨X 0 ^ ea k * X 1 ^ eb k * X 2 ^ ec k, tgm_mon_mem (hsum k)⟩)) := by
    refine tgm_mem_of_monomials _ (fun A B C hABC => ?_) p.2
    obtain ⟨k, hk, hka, hkb, hkc⟩ := hcov A B C hABC
    rw [tgm_mon_factor hka hkb hkc]
    exact tgm_mem_range _ ⟨k, hk⟩ (tgm_mon_mem (by have := hsum k; omega))
  obtain ⟨a, ha⟩ := hp
  exact ⟨a, Subtype.ext ha⟩

/-- FORMALIZATION NOTE: the covering fact for the monomials `x^d, y^d, z^d, x^{3j} y^{d-2-3j} z²`:
every exponent vector of degree `2d` dominates one of them. -/
lemma tgm_cover {d A B C : ℕ} (hd : 2 ≤ d) (h : A + B + C = 2 * d) :
    d ≤ A ∨ d ≤ B ∨ d ≤ C ∨
      ∃ j, 3 + j < d + 1 ∧ 3 * j ≤ d - 2 ∧ 3 * j ≤ A ∧ d - 2 - 3 * j ≤ B ∧ 2 ≤ C := by
  by_cases hA : d ≤ A
  · exact Or.inl hA
  by_cases hB : d ≤ B
  · exact Or.inr (Or.inl hB)
  by_cases hC : d ≤ C
  · exact Or.inr (Or.inr (Or.inl hC))
  refine Or.inr (Or.inr (Or.inr ⟨(d - B) / 3, ?_, ?_, ?_, ?_, ?_⟩)) <;> omega

/-- For `d ≥ 2`, some `d + 1` forms of degree `d` generate all forms of degree `2d`. -/
lemma exists_tuple_surjective {d : ℕ} (hd : 2 ≤ d) :
    ∃ h : Fin (d + 1) → Sk d, Function.Surjective (tupleProduct d (d + 1) h) := by
  refine ⟨_, tgm_surjective_of_cover
    (fun k => if k = 0 then d else if k ≤ 2 then 0 else min (3 * (k - 3)) (d - 2))
    (fun k => if k = 1 then d else if k ≤ 2 then 0 else d - 2 - min (3 * (k - 3)) (d - 2))
    (fun k => if k = 2 then d else if k ≤ 2 then 0 else 2)
    (fun k => by split_ifs <;> omega) ?_⟩
  intro A B C hABC
  rcases tgm_cover hd hABC with hA | hB | hC | ⟨j, hj, hj2, hjA, hjB, hC⟩
  · exact ⟨0, by omega, by norm_num [hA]⟩
  · exact ⟨1, by omega, by norm_num [hB]⟩
  · exact ⟨2, by omega, by norm_num [hC]⟩
  · exact ⟨3 + j, hj, by refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega⟩

/-- For `d ≥ 2`, the sums of `d + 1` squares have interior points. -/
lemma interior_squareImage_nonempty {d n : ℕ} (hd : 2 ≤ d) (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    (interior (squareImage e)).Nonempty := by
  obtain ⟨h, hsurj⟩ := exists_tuple_surjective hd
  let b := Module.finBasis ℝ (Sk d)
  let u : Fin (d + 1) → Fin (Module.finrank ℝ (Sk d)) → ℝ := fun k => b.equivFun (h k)
  have hB : Function.Surjective (coordinateTupleProduct b e (d + 1) u) := by
    intro y
    obtain ⟨a, ha⟩ := hsurj (e.symm y)
    refine ⟨fun k => b.equivFun (a k), ?_⟩
    simp only [u, coordinateTupleProduct_apply, LinearEquiv.symm_apply_apply]
    change e (tupleProduct d (d + 1) h a) = y
    rw [ha, LinearEquiv.apply_symm_apply]
  refine ⟨coordinateTupleProduct b e (d + 1) u u, ?_⟩
  rw [← range_coordinate_square b e]
  exact PNTF.QuadraticOpen.mem_interior_range_of_surjective _
    (coordinateTupleProduct_symm b e) u hB

/-! ### The cone of sums of squares -/

lemma tgc_step {d : ℕ} (m : ℕ) (hm : Module.finrank ℝ (Sk (2 * d)) ≤ m) (f : S)
    (hf : IsSumSqLen d (m + 1) f) : IsSumSqLen d m f := by
  obtain ⟨h, hh, rfl⟩ := hf
  set v : Fin (m + 1) → Sk (2 * d) := fun i => formProduct d ⟨h i, hh i⟩ ⟨h i, hh i⟩ with hv
  have hvc : ∀ i, (v i : S) = h i ^ 2 := fun i => by
    simp only [hv, formProduct_coe, pow_two]
  have hnl : ¬ LinearIndependent ℝ v := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hnl
  obtain ⟨c0, hc0, j, hj⟩ := hnl
  obtain ⟨c, hc, hpos⟩ : ∃ c : Fin (m + 1) → ℝ, ∑ i, c i • v i = 0 ∧ ∃ i, 0 < c i := by
    rcases lt_or_gt_of_ne hj with h | h
    · refine ⟨fun i => - c0 i, ?_, j, by simpa using h⟩
      show ∑ i, (-c0 i) • v i = 0
      rw [Finset.sum_congr rfl (fun i _ => neg_smul (c0 i) (v i))]; simp [hc0]
    · exact ⟨c0, hc0, j, h⟩
  have hcS : ∑ i, c i • h i ^ 2 = 0 := by
    have := congrArg (fun x : Sk (2 * d) => (x : S)) hc
    simpa [hvc] using this
  obtain ⟨k, hk⟩ := hpos
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ c ⟨k, Finset.mem_univ _⟩
  have hci : 0 < c i₀ := lt_of_lt_of_le hk (hi₀ k (Finset.mem_univ _))
  set a : Fin (m + 1) → ℝ := fun i => 1 - c i / c i₀ with ha
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i
    have : c i / c i₀ ≤ 1 := by
      rw [div_le_one hci]; exact hi₀ i (Finset.mem_univ _)
    simp only [ha]; linarith
  have hai : a i₀ = 0 := by simp [ha, div_self hci.ne']
  have hsum : ∑ i, h i ^ 2 = ∑ i, (Real.sqrt (a i) • h i) ^ 2 := by
    have h1 : ∑ i, (c i / c i₀) • h i ^ 2 = 0 := by
      simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hcS, smul_zero]
    have h2 : ∑ i, a i • h i ^ 2 = ∑ i, h i ^ 2 := by
      simp only [ha, sub_smul, one_smul, Finset.sum_sub_distrib, h1, sub_zero]
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, Real.sq_sqrt (ha0 i)]
  refine ⟨fun j => Real.sqrt (a (i₀.succAbove j)) • h (i₀.succAbove j), ?_, ?_⟩
  · intro j
    exact Submodule.smul_mem _ _ (hh _)
  · rw [hsum, Fin.sum_univ_succAbove _ i₀, hai]
    simp

lemma tgc_aux {d : ℕ} : ∀ n (f : S), IsSumSqLen d (n + Module.finrank ℝ (Sk (2 * d))) f →
    IsSumSqLen d (Module.finrank ℝ (Sk (2 * d))) f := by
  intro n
  induction n with
  | zero => intro f h; simpa using h
  | succ n ih =>
    intro f h
    exact ih f (tgc_step (n + Module.finrank ℝ (Sk (2 * d))) (by omega) f
      (by simpa [add_assoc, add_comm, add_left_comm] using h))

/-- Carathéodory: a sum of squares is a sum of `dim S_{2d}` squares. -/
lemma isSumSqLen_finrank {d : ℕ} {f : S} (hf : f ∈ sosCone d) :
    IsSumSqLen d (Module.finrank ℝ (Sk (2 * d))) f := by
  obtain ⟨r, hr⟩ := hf
  by_cases h : r ≤ Module.finrank ℝ (Sk (2 * d))
  · exact hr.mono h
  · obtain ⟨n, hn⟩ : ∃ n, r = n + Module.finrank ℝ (Sk (2 * d)) := ⟨r - Module.finrank ℝ (Sk (2 * d)), by omega⟩
    subst hn
    exact tgc_aux n f hr

lemma squareImage_subset_sosConeCoordinates {d n : ℕ} (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    squareImage e ⊆ sosConeCoordinates e := by
  rintro _ ⟨h, rfl⟩
  refine ⟨tupleProduct d (d + 1) h h, ?_, rfl⟩
  refine ⟨d + 1, fun i => (h i : S), fun i => (h i).2, ?_⟩
  rw [tupleProduct_coe]
  simp [pow_two]

lemma tgc_add {d r s : ℕ} {f g : S} (hf : IsSumSqLen d r f) (hg : IsSumSqLen d s g) :
    IsSumSqLen d (r + s) (f + g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  refine ⟨Fin.append a b, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using ha j
    · simpa using hb j
  · rw [Fin.sum_univ_add]
    simp

lemma tgc_smul {d r : ℕ} {f : S} (hf : IsSumSqLen d r f) {t : ℝ} (ht : 0 ≤ t) :
    IsSumSqLen d r (t • f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine ⟨fun i => Real.sqrt t • a i, fun i => Submodule.smul_mem _ _ (ha i), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, Real.sq_sqrt ht]

lemma convex_sosConeCoordinates {d n : ℕ} (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    Convex ℝ (sosConeCoordinates e) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  refine ⟨a • p + b • q, ?_, by simp⟩
  obtain ⟨r, hr⟩ := hp
  obtain ⟨s, hs⟩ := hq
  exact ⟨r + s, by simpa using tgc_add (tgc_smul hr ha) (tgc_smul hs hb)⟩

/-! ### Semialgebraicity -/

lemma tgc_isPolyIn {σ : Type*} [Fintype σ] {d m n r : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) (L : (σ → ℝ) →ₗ[ℝ] (Fin r → Fin m → ℝ)) :
    IsPolyIn (fun x : σ → ℝ => coordinateTupleProduct b e r (L x) (L x)) := by
  have hL : IsPolyIn (fun x : σ → ℝ => L x) := isPolyIn_linear L
  exact IsPolyIn.bilin hL hL
    ((ContinuousLinearMap.coeLM ℝ).comp
      ((coordinateTupleProduct b e r : (Fin r → Fin m → ℝ) →L[ℝ] (Fin r → Fin m → ℝ) →L[ℝ]
        (Fin n → ℝ)) : (Fin r → Fin m → ℝ) →ₗ[ℝ] ((Fin r → Fin m → ℝ) →L[ℝ] (Fin n → ℝ))))

lemma isPolyIn_coordinateTupleProduct {d m n r : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsPolyIn (fun x : Fin r × Fin m → ℝ =>
      coordinateTupleProduct b e r (fun k i => x (k, i)) (fun k i => x (k, i))) :=
  tgc_isPolyIn b e (LinearMap.pi (fun k => LinearMap.pi (fun i => LinearMap.proj (k, i))))

lemma tgc_range {d n r : ℕ} (b : Module.Basis (Fin (Module.finrank ℝ (Sk d))) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    Set.range (fun x : Fin r × Fin (Module.finrank ℝ (Sk d)) → ℝ =>
      coordinateTupleProduct b e r (fun k i => x (k, i)) (fun k i => x (k, i))) =
    Set.range (fun h : Fin r → Sk d => e (tupleProduct d r h h)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => b.equivFun.symm (fun i => x (k, i)), by
      simp only [coordinateTupleProduct_apply]⟩
  · rintro ⟨h, rfl⟩
    refine ⟨fun p => b.equivFun (h p.1) p.2, ?_⟩
    simp only [coordinateTupleProduct_apply, LinearEquiv.symm_apply_apply]

lemma isSemialgebraic_squareImage {d n : ℕ} (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsSemialgebraic (squareImage e) := by
  have h := isSemialgebraic_range_isPolyIn (isPolyIn_coordinateTupleProduct (r := d + 1)
    (Module.finBasis ℝ (Sk d)) e)
  rwa [tgc_range] at h

lemma isSemialgebraic_sosConeCoordinates {d n : ℕ} (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsSemialgebraic (sosConeCoordinates e) := by
  have h := isSemialgebraic_range_isPolyIn (isPolyIn_coordinateTupleProduct
    (r := Module.finrank ℝ (Sk (2 * d))) (Module.finBasis ℝ (Sk d)) e)
  rw [tgc_range] at h
  convert h using 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨g, hg, hpg⟩ := isSumSqLen_finrank hp
    refine ⟨fun i => ⟨g i, hg i⟩, ?_⟩
    simp only
    congr 1
    apply Subtype.ext
    rw [tupleProduct_coe, hpg]
    simp [pow_two]
  · rintro ⟨g, rfl⟩
    refine ⟨tupleProduct d _ g g, ?_, rfl⟩
    refine ⟨Module.finrank ℝ (Sk (2 * d)), fun i => (g i : S), fun i => (g i).2, ?_⟩
    rw [tupleProduct_coe]
    simp [pow_two]

/-! ### Critical values -/

/-- The values of `Φ_{d+1}` at the points where its differential `2 B(u, ·)` has rank `≤ k`. -/
def critVal {d m n : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ))
    (k : ℕ) : Set (Fin n → ℝ) :=
  (fun u => coordinateTupleProduct b e (d + 1) u u) ''
    {u | Module.finrank ℝ (LinearMap.range
      ((coordinateTupleProduct b e (d + 1) u : (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ≤ k}

/-- Helper: `u ↦ B(u, u)` is a `polyMap` after a linear change of coordinates `L`, and the range
of the differential of this `polyMap` at `y` is the range of `B(L y, ·)`. -/
lemma tgr_polyMap {d m n : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    ∃ (N : ℕ) (F : Fin n → MvPolynomial (Fin N) ℝ)
      (L : (Fin N → ℝ) ≃L[ℝ] (Fin (d + 1) → Fin m → ℝ)),
      (∀ y, polyMap F y = coordinateTupleProduct b e (d + 1) (L y) (L y)) ∧
      ∀ y, LinearMap.range (fderiv ℝ (polyMap F) y).toLinearMap =
        LinearMap.range ((coordinateTupleProduct b e (d + 1) (L y) :
          (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
            (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  obtain ⟨F, hF⟩ := exists_polyMap_of_isPolyIn
    (isPolyIn_coordinateTupleProduct (r := d + 1) b e)
  let L : (Fin (Fintype.card (Fin (d + 1) × Fin m)) → ℝ) ≃L[ℝ] (Fin (d + 1) → Fin m → ℝ) :=
    ((LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (Fin (d + 1) × Fin m))).trans
      (LinearEquiv.curry ℝ ℝ (Fin (d + 1)) (Fin m))).toContinuousLinearEquiv
  have hPF : polyMap F = (fun u => coordinateTupleProduct b e (d + 1) u u) ∘ L :=
    funext fun y => by rw [hF]; rfl
  refine ⟨_, F, L, fun y => by rw [hPF]; rfl, fun y => ?_⟩
  have hD := (PNTF.QuadraticOpen.qo_aux_hasStrictFDerivAt (coordinateTupleProduct b e (d + 1))
    (coordinateTupleProduct_symm b e) (L y)).hasFDerivAt.comp y L.hasFDerivAt
  rw [hPF, hD.fderiv, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp_of_range_eq_top, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.range_smul _ _ two_ne_zero]
  exact LinearMap.range_eq_top.mpr L.surjective

lemma isSemialgebraic_critVal {d m n : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) (k : ℕ) : IsSemialgebraic (critVal b e k) := by
  obtain ⟨N, F, L, hF, -⟩ := tgr_polyMap b e
  have hset : critVal b e k = polyMap F '' {y | Module.finrank ℝ (LinearMap.range
      ((coordinateTupleProduct b e (d + 1) (L y) : (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ≤ k} := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨y, rfl⟩ := L.surjective u
      exact ⟨y, hu, hF y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨L y, hy, (hF y).symm⟩
  rw [hset]
  refine IsSemialgebraic.image_polyMap ?_ F
  refine isSemialgebraic_finrank_range_le (Module.finBasis ℝ (Fin (d + 1) → Fin m → ℝ))
    (Module.finBasis ℝ (Fin (d + 1) → Fin m → ℝ)).span_eq _ (fun s j => ?_) k
  have h1 := isPolyIn_linear
    (((coordinateTupleProduct b e (d + 1) (Module.finBasis ℝ (Fin (d + 1) → Fin m → ℝ) s) :
      (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
      (L : (Fin N → ℝ) →ₗ[ℝ] (Fin (d + 1) → Fin m → ℝ)))
  have h2 := isPolyIn_real_iff.mp (isPolyIn_pi_iff.mp h1 j)
  convert h2 using 2 with y
  exact congrFun (coordinateTupleProduct_symm b e (L y) _) j

/-- The rank-`≤ κ` locus of `y ↦ B(L y, ·)` is semialgebraic. -/
lemma isSemialgebraic_rankLocus {d m n N : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ))
    (L : (Fin N → ℝ) ≃L[ℝ] (Fin (d + 1) → Fin m → ℝ)) (κ : ℕ) :
    IsSemialgebraic {y : Fin N → ℝ | Module.finrank ℝ (LinearMap.range
      ((coordinateTupleProduct b e (d + 1) (L y) : (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ≤ κ} := by
  refine isSemialgebraic_finrank_range_le (Module.finBasis ℝ (Fin (d + 1) → Fin m → ℝ))
    (Module.finBasis ℝ (Fin (d + 1) → Fin m → ℝ)).span_eq _ (fun s j => ?_) κ
  have h1 := isPolyIn_linear
    (((coordinateTupleProduct b e (d + 1) (Module.finBasis ℝ (Fin (d + 1) → Fin m → ℝ) s) :
      (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
      (L : (Fin N → ℝ) →ₗ[ℝ] (Fin (d + 1) → Fin m → ℝ)))
  have h2 := isPolyIn_real_iff.mp (isPolyIn_pi_iff.mp h1 j)
  convert h2 using 2 with y
  exact congrFun (coordinateTupleProduct_symm b e (L y) _) j

/-- The rank-`≤ κ` locus of `y ↦ B(L y, ·)` is closed (the rank is lower semicontinuous). -/
lemma isClosed_rankLocus {d m n N : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ))
    (L : (Fin N → ℝ) ≃L[ℝ] (Fin (d + 1) → Fin m → ℝ)) (κ : ℕ) :
    IsClosed {y : Fin N → ℝ | Module.finrank ℝ (LinearMap.range
      ((coordinateTupleProduct b e (d + 1) (L y) : (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ≤ κ} := by
  have hopen := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Fin (d + 1) → Fin m → ℝ)
    (F := Fin n → ℝ) (κ + 1)).preimage
    ((coordinateTupleProduct b e (d + 1)).continuous.comp L.continuous)
  convert hopen.isClosed_compl using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Function.comp_apply]
  rw [LinearMap.rank, ← Module.finrank_eq_rank]
  norm_cast
  omega

/-- The rank of the differential of `u ↦ B(u, u)` is the rank of `B(u, ·)`. -/
lemma finrank_range_fderiv_eq {d m n : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) (u : Fin (d + 1) → Fin m → ℝ) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u) u).toLinearMap) =
    Module.finrank ℝ (LinearMap.range
      ((coordinateTupleProduct b e (d + 1) u : (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))) := by
  have hD := (PNTF.QuadraticOpen.qo_aux_hasStrictFDerivAt (coordinateTupleProduct b e (d + 1))
    (coordinateTupleProduct_symm b e) u).hasFDerivAt
  rw [hD.fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.range_smul _ _ two_ne_zero]

/-! ### Representations in flattened coordinates (for the semialgebraic choice) -/

/-- Flattening `Fin (d+1) → Fin m → ℝ ≃ Fin ((d+1) * m) → ℝ`. -/
def flatTuple (r m : ℕ) : (Fin r → Fin m → ℝ) ≃ₗ[ℝ] (Fin (r * m) → ℝ) :=
  (LinearEquiv.curry ℝ ℝ (Fin r) (Fin m)).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm)

/-- The representation relation `{(p, u) | Φ(u) = p}` is semialgebraic. -/
lemma isSemialgebraicRel_repr {d m n : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsSemialgebraicRel {z : (Fin n → ℝ) × (Fin ((d + 1) * m) → ℝ) |
      coordinateTupleProduct b e (d + 1) ((flatTuple (d + 1) m).symm z.2)
        ((flatTuple (d + 1) m).symm z.2) = z.1} := by
  obtain ⟨P, hP⟩ := (tgc_isPolyIn (σ := Fin ((d + 1) * m)) b e
    (flatTuple (d + 1) m).symm.toLinearMap).exists_polys
  unfold IsSemialgebraicRel
  have hJ := sas_iInter_fin (A := fun j : Fin n =>
    {w : Fin (n + (d + 1) * m) → ℝ | eval w (MvPolynomial.X (Fin.castAdd ((d + 1) * m) j) -
      rename (Fin.natAdd n) (P j)) = 0}) (fun j => IsSemialgebraic.zeroSet _)
  convert hJ using 1
  ext w
  constructor
  · rintro ⟨⟨p, u⟩, hz, rfl⟩
    simp only [Set.mem_ofPred_eq] at hz
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro j
    have := congrFun (hP u) j
    simp only [LinearEquiv.coe_toLinearMap] at this
    simp [eval_rename, Function.comp_def, ← this, ← hz]
  · intro h
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h
    refine ⟨(fun i => w (Fin.castAdd _ i), fun j => w (Fin.natAdd n j)), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      funext j
      have := congrFun (hP (fun j => w (Fin.natAdd n j))) j
      have h2 := h j
      simp only [LinearEquiv.coe_toLinearMap] at this
      simp [eval_rename, Function.comp_def, sub_eq_zero] at h2
      rw [this]
      exact h2.symm
    · funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp

end PNTF.Ternary
