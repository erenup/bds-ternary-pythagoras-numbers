import Mathlib
import PNTF.Apolar
import PNTF.Duality
import PNTF.HilbertMiddle.Field
import PNTF.HilbertMiddle.Complexify

/-!
# The Hilbert function of an apolar ideal in the middle degree

For a nonzero functional `L ∈ S_{2d}^*` with apolar (Gorenstein) ideal `J = I(L)` and Hilbert
function `T(i) = dim (S/J)_i`:

* `PNTF.HilbertMiddle.DT_nonneg`: `T(d) ≥ T(d - 1)`;
* `PNTF.HilbertMiddle.hasCommonComplexZero_of_DT_eq_zero`: if `T(d) = T(d - 1)`, then the forms
  in `J_d` have a common zero in `ℙ²(ℂ)`.

The proofs are elementary (restriction to a line and linear algebra); see `Binary.lean`,
`Line.lean`, `Field.lean` and `Complexify.lean`.
-/

noncomputable section

open Module MvPolynomial

namespace PNTF.HilbertMiddle

variable {d : ℕ}

/-! ### Dictionary between the project's `J L k`, `T L` and `ann`, `N` -/

lemma ev_apply_coe (L : Functional d) (x : Sk (2 * d)) : L.ev (x : S) = L x := by
  unfold Functional.ev
  rw [LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  rw [proj_apply_coe]
  exact homogeneousComponent_eq_self x.2

lemma Sk_two_mul (d : ℕ) : Sk (2 * d) = Sk d * Sk d := by
  show homogeneousSubmodule (Fin 3) ℝ (2 * d) =
    homogeneousSubmodule (Fin 3) ℝ d * homogeneousSubmodule (Fin 3) ℝ d
  rw [← homogeneousSubmodule_one_pow ℝ (2 * d), two_mul, pow_add, homogeneousSubmodule_one_pow]

/-- If `L ≠ 0` then `A_d ≠ 0`. -/
lemma one_le_finrank_A (L : Functional d) (hL : L ≠ 0) : 1 ≤ finrank ℝ (A L d) := by
  by_contra hcon
  have h0 : finrank ℝ (A L d) = 0 := by omega
  have h1 := Submodule.finrank_quotient_add_finrank (J L d)
  rw [h0, zero_add] at h1
  have htop : J L d = ⊤ := Submodule.eq_top_of_finrank_eq h1
  have hprod : ∀ f ∈ Sk d, ∀ g ∈ Sk d, L.ev (f * g) = 0 := by
    intro f hf g hg
    have hmem : (⟨f, hf⟩ : Sk d) ∈ J L d := by
      rw [htop]
      exact Submodule.mem_top
    have hg' : g ∈ Sk (2 * d - d) := by rwa [show 2 * d - d = d by omega]
    exact (mem_J.mp hmem) (by omega) g hg'
  apply hL
  apply LinearMap.ext
  intro x
  rw [← ev_apply_coe, LinearMap.zero_apply]
  have hx : (x : S) ∈ Sk d * Sk d := by
    rw [← Sk_two_mul]
    exact x.2
  exact Submodule.mul_induction_on (C := fun r => L.ev r = 0) hx hprod
    (fun a b ha hb => by
      have ha' : L.ev a = 0 := ha
      have hb' : L.ev b = 0 := hb
      show L.ev (a + b) = 0
      rw [map_add, ha', hb', add_zero])

lemma map_J_eq_ann (L : Functional d) (k : ℕ) (hk : k ≤ 2 * d) :
    (J L k).map (Sk k).subtype = ann L.ev k (2 * d - k) := by
  ext f
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, fun g hg => (mem_J.mp hu) hk g hg⟩
  · rintro ⟨hf, hf'⟩
    exact ⟨⟨f, hf⟩, mem_J.mpr fun _ g hg => hf' g hg, rfl⟩

lemma finrank_J_eq (L : Functional d) (k m : ℕ) (hkm : k + m = 2 * d) :
    finrank ℝ (J L k) = finrank ℝ (ann L.ev k m) := by
  obtain rfl : m = 2 * d - k := by omega
  rw [← map_J_eq_ann L k (by omega), Submodule.finrank_map_subtype_eq]

lemma coe_mem_ann (L : Functional d) (k m : ℕ) (hkm : k + m = 2 * d) (u : J L k) :
    ((u : Sk k) : S) ∈ ann L.ev k m := by
  obtain rfl : m = 2 * d - k := by omega
  rw [← map_J_eq_ann L k (by omega)]
  exact Submodule.mem_map_of_mem u.2

lemma finrank_A_add (L : Functional d) (k : ℕ) :
    finrank ℝ (A L k) + finrank ℝ (J L k) = N k :=
  (Submodule.finrank_quotient_add_finrank (J L k)).trans (finrank_Hk (K := ℝ) k)

lemma T_natCast (L : Functional d) (k : ℕ) : T L (k : ℤ) = (finrank ℝ (A L k) : ℤ) := by
  have h : ¬ ((k : ℤ) < 0) := by omega
  simp only [T, h, ↓reduceIte, Int.toNat_natCast]

lemma T_neg_one (L : Functional d) : T L (((0 : ℕ) : ℤ) - 1) = 0 := by
  have h : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
  simp only [T, h, ↓reduceIte]

/-- Symmetry `T(d + 1) = T(d - 1)` for `d = e + 1`. -/
lemma finrank_A_symm (e : ℕ) (L : Functional (e + 1)) :
    finrank ℝ (A L (e + 2)) = finrank ℝ (A L e) := by
  have h := finrank_A_eq (L := L) (e := e + 2) (by omega)
  rwa [show 2 * (e + 1) - (e + 2) = e by omega] at h

/-! ### The two theorems -/

/-- `T(d) ≥ T(d - 1)` for the Hilbert function of the apolar ideal of `L ≠ 0`. -/
theorem DT_nonneg (L : Functional d) (hL : L ≠ 0) : 0 ≤ DT L d := by
  obtain rfl | ⟨e, rfl⟩ : d = 0 ∨ ∃ e, d = e + 1 := by
    cases d with
    | zero => exact Or.inl rfl
    | succ e => exact Or.inr ⟨e, rfl⟩
  · rw [DT, T_natCast, T_neg_one]
    omega
  · have hcast : ((e + 1 : ℕ) : ℤ) - 1 = ((e : ℕ) : ℤ) := by omega
    rw [DT, hcast, T_natCast, T_natCast]
    have ha0 := finrank_A_add L (e + 1)
    have ham := finrank_A_add L e
    have hap := finrank_A_add L (e + 2)
    have hsym := finrank_A_symm e L
    have hjm := finrank_J_eq L e (e + 2) (by omega)
    have hj0 := finrank_J_eq L (e + 1) (e + 1) (by omega)
    have hjp := finrank_J_eq L (e + 2) e (by omega)
    have hsymm : finrank ℝ (ann L.ev (e + 2) e) + N e =
        finrank ℝ (ann L.ev e (e + 2)) + N (e + 2) := by omega
    have hA : finrank ℝ (ann L.ev (e + 1) (e + 1)) + N e ≤
        finrank ℝ (ann L.ev e (e + 2)) + N (e + 1) := theoremA (K := ℝ) L.ev e hsymm
    omega

/-- If `T(d) = T(d - 1)`, the forms of degree `d` in the apolar ideal of `L ≠ 0` have a common
zero in `ℙ²(ℂ)`. -/
theorem hasCommonComplexZero_of_DT_eq_zero (L : Functional d) (hL : L ≠ 0) (h : DT L d = 0) :
    HasCommonComplexZero {f | ∃ u : J L d, f = ((u : Sk d) : S)} := by
  have hpos := one_le_finrank_A L hL
  obtain rfl | ⟨e, rfl⟩ : d = 0 ∨ ∃ e, d = e + 1 := by
    cases d with
    | zero => exact Or.inl rfl
    | succ e => exact Or.inr ⟨e, rfl⟩
  · exfalso
    rw [DT, T_natCast, T_neg_one] at h
    omega
  · have hcast : ((e + 1 : ℕ) : ℤ) - 1 = ((e : ℕ) : ℤ) := by omega
    rw [DT, hcast, T_natCast, T_natCast] at h
    have ha0 := finrank_A_add L (e + 1)
    have ham := finrank_A_add L e
    have hap := finrank_A_add L (e + 2)
    have hsym := finrank_A_symm e L
    have hjm := finrank_J_eq L e (e + 2) (by omega)
    have hj0 := finrank_J_eq L (e + 1) (e + 1) (by omega)
    have hjp := finrank_J_eq L (e + 2) e (by omega)
    have hcm := finrank_ann_complexify L.ev e (e + 2)
    have hc0 := finrank_ann_complexify L.ev (e + 1) (e + 1)
    have hcp := finrank_ann_complexify L.ev (e + 2) e
    have hm' : finrank ℂ (ann (complexify L.ev) e (e + 2)) + finrank ℝ (A L (e + 1)) = N e := by
      omega
    have h0' : finrank ℂ (ann (complexify L.ev) (e + 1) (e + 1)) + finrank ℝ (A L (e + 1)) =
        N (e + 1) := by omega
    have hp' : finrank ℂ (ann (complexify L.ev) (e + 2) e) + finrank ℝ (A L (e + 1)) =
        N (e + 2) := by omega
    obtain ⟨z, hz, hzero⟩ := theoremB (K := ℂ) (complexify L.ev) e (finrank ℝ (A L (e + 1)))
      hpos hm' h0' hp'
    unfold HasCommonComplexZero
    refine ⟨z, hz, ?_⟩
    rintro f ⟨u, rfl⟩
    rw [aeval_def, ← eval_map]
    exact hzero _ (toC_mem_ann (coe_mem_ann L (e + 1) (e + 1) (by omega) u))

end PNTF.HilbertMiddle
