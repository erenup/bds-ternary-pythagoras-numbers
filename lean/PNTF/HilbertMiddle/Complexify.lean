import Mathlib
import PNTF.HilbertMiddle.Line

/-!
# Complexification of a real functional on `ℝ[x₁, x₂, x₃]`

For `Λ : ℝ[x] → ℝ` linear, `complexify Λ : ℂ[x] → ℂ` is its `ℂ`-linear extension
`f ↦ Λ (re f) + Λ (im f) i`, where `re f`, `im f` are the coefficientwise real and imaginary parts.

Main results:
* `mem_ann_complexify`: `f ∈ ann Λ_ℂ k m ↔ re f ∈ ann Λ k m ∧ im f ∈ ann Λ k m`;
* `finrank_ann_complexify`: `dim_ℂ ann Λ_ℂ k m = dim_ℝ ann Λ k m`.
-/

noncomputable section

open Module

namespace PNTF.HilbertMiddle

section CoeffHelpers

variable {R : Type*}

lemma coeff_add' [CommSemiring R] (s : Fin 3 →₀ ℕ) (p q : MvPolynomial (Fin 3) R) :
    (p + q).coeff s = p.coeff s + q.coeff s :=
  map_add (MvPolynomial.coeffAddMonoidHom s) p q

lemma coeff_sub' [CommRing R] (s : Fin 3 →₀ ℕ) (p q : MvPolynomial (Fin 3) R) :
    (p - q).coeff s = p.coeff s - q.coeff s :=
  map_sub (MvPolynomial.coeffAddMonoidHom s) p q

lemma coeff_zero' [CommSemiring R] (s : Fin 3 →₀ ℕ) :
    (0 : MvPolynomial (Fin 3) R).coeff s = 0 :=
  map_zero (MvPolynomial.coeffAddMonoidHom s)

end CoeffHelpers

/-- Base change of polynomials from `ℝ` to `ℂ`. -/
abbrev toC : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ)

/-- Coefficientwise real part of a complex polynomial. -/
def reP (f : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s).re

/-- Coefficientwise imaginary part of a complex polynomial. -/
def imP (f : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s).im

lemma coeff_reP (f : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (reP f).coeff s = (f.coeff s).re := by
  classical
  rw [reP, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : s ∈ f.support
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_re]

lemma coeff_imP (f : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (imP f).coeff s = (f.coeff s).im := by
  classical
  rw [imP, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : s ∈ f.support
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_im]

lemma reP_add (f g : MvPolynomial (Fin 3) ℂ) : reP (f + g) = reP f + reP g := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_add', coeff_reP, coeff_reP, coeff_reP, coeff_add', Complex.add_re]

lemma imP_add (f g : MvPolynomial (Fin 3) ℂ) : imP (f + g) = imP f + imP g := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_add', coeff_imP, coeff_imP, coeff_imP, coeff_add', Complex.add_im]

lemma reP_smul (c : ℂ) (f : MvPolynomial (Fin 3) ℂ) :
    reP (c • f) = c.re • reP f - c.im • imP f := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_sub', MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, coeff_reP, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul, coeff_reP, coeff_imP, Complex.mul_re]

lemma imP_smul (c : ℂ) (f : MvPolynomial (Fin 3) ℂ) :
    imP (c • f) = c.re • imP f + c.im • reP f := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_add', MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, coeff_imP, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul, coeff_imP, coeff_reP, Complex.mul_im]

lemma reP_toC (g : MvPolynomial (Fin 3) ℝ) : reP (toC g) = g := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_reP, MvPolynomial.coeff_map]
  exact Complex.ofReal_re _

lemma imP_toC (g : MvPolynomial (Fin 3) ℝ) : imP (toC g) = 0 := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_imP, MvPolynomial.coeff_map, coeff_zero']
  exact Complex.ofReal_im _

lemma reP_smul_toC (c : ℂ) (g : MvPolynomial (Fin 3) ℝ) : reP (c • toC g) = c.re • g := by
  rw [reP_smul, reP_toC, imP_toC, smul_zero, sub_zero]

lemma imP_smul_toC (c : ℂ) (g : MvPolynomial (Fin 3) ℝ) : imP (c • toC g) = c.im • g := by
  rw [imP_smul, reP_toC, imP_toC, smul_zero, zero_add]

lemma toC_smul (r : ℝ) (g : MvPolynomial (Fin 3) ℝ) :
    toC (r • g) = algebraMap ℝ ℂ r • toC g := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]

/-- `f = re f + i · im f`. -/
lemma decomp (f : MvPolynomial (Fin 3) ℂ) :
    f = toC (reP f) + MvPolynomial.C Complex.I * toC (imP f) := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_add', MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, coeff_reP, coeff_imP, Complex.coe_algebraMap, mul_comm Complex.I,
    Complex.re_add_im]

/-- `reP` as an additive map. -/
def rePHom : MvPolynomial (Fin 3) ℂ →+ MvPolynomial (Fin 3) ℝ := AddMonoidHom.mk' reP reP_add

/-- `imP` as an additive map. -/
def imPHom : MvPolynomial (Fin 3) ℂ →+ MvPolynomial (Fin 3) ℝ := AddMonoidHom.mk' imP imP_add

/-- The `ℂ`-linear extension of a real functional `Λ` to complex polynomials. -/
def complexify (Λ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ) : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun f := (Λ (reP f) : ℂ) + (Λ (imP f) : ℂ) * Complex.I
  map_add' f g := by
    rw [reP_add, imP_add, map_add, map_add]
    push_cast
    ring
  map_smul' c f := by
    rw [reP_smul, imP_smul]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, RingHom.id_apply]
    apply Complex.ext <;> simp

variable {Λ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ}

lemma complexify_apply (Λ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ) (f : MvPolynomial (Fin 3) ℂ) :
    complexify Λ f = (Λ (reP f) : ℂ) + (Λ (imP f) : ℂ) * Complex.I := rfl

lemma complexify_toC (Λ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ) (g : MvPolynomial (Fin 3) ℝ) :
    complexify Λ (toC g) = (Λ g : ℂ) := by
  rw [complexify_apply, reP_toC, imP_toC, map_zero, Complex.ofReal_zero, zero_mul, add_zero]

lemma complexify_decomp (Λ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ) (g h : MvPolynomial (Fin 3) ℝ) :
    complexify Λ (toC g + MvPolynomial.C Complex.I * toC h) =
      (Λ g : ℂ) + (Λ h : ℂ) * Complex.I := by
  rw [map_add, ← MvPolynomial.smul_eq_C_mul, map_smul, complexify_toC, complexify_toC,
    smul_eq_mul, mul_comm Complex.I]

/-! ### Homogeneity -/

lemma toC_mem_Hk {k : ℕ} {g : MvPolynomial (Fin 3) ℝ} (hg : g ∈ Hk ℝ k) : toC g ∈ Hk ℂ k :=
  MvPolynomial.IsHomogeneous.map hg _

lemma reP_mem_Hk {k : ℕ} {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ Hk ℂ k) : reP f ∈ Hk ℝ k := by
  have hf' : f.IsHomogeneous k := hf
  show (reP f).IsHomogeneous k
  intro d hd
  apply hf'
  intro h0
  apply hd
  rw [coeff_reP, h0, Complex.zero_re]

lemma imP_mem_Hk {k : ℕ} {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ Hk ℂ k) : imP f ∈ Hk ℝ k := by
  have hf' : f.IsHomogeneous k := hf
  show (imP f).IsHomogeneous k
  intro d hd
  apply hf'
  intro h0
  apply hd
  rw [coeff_imP, h0, Complex.zero_im]

lemma mem_Hk_of_re_im {k : ℕ} {f : MvPolynomial (Fin 3) ℂ} (h1 : reP f ∈ Hk ℝ k)
    (h2 : imP f ∈ Hk ℝ k) : f ∈ Hk ℂ k := by
  rw [decomp f]
  exact Submodule.add_mem _ (toC_mem_Hk h1)
    (MvPolynomial.IsHomogeneous.C_mul (toC_mem_Hk h2) Complex.I)

/-! ### Annihilators -/

lemma mem_ann_complexify {k m : ℕ} {f : MvPolynomial (Fin 3) ℂ} :
    f ∈ ann (complexify Λ) k m ↔ reP f ∈ ann Λ k m ∧ imP f ∈ ann Λ k m := by
  constructor
  · rintro ⟨hf, hf'⟩
    have key : ∀ g ∈ Hk ℝ m, Λ (reP f * g) = 0 ∧ Λ (imP f * g) = 0 := by
      intro g hg
      have h1 := hf' (toC g) (toC_mem_Hk hg)
      have h2 : f * toC g =
          toC (reP f * g) + MvPolynomial.C Complex.I * toC (imP f * g) := by
        conv_lhs => rw [decomp f]
        simp only [map_mul]
        ring
      rw [h2, complexify_decomp] at h1
      have hre := congrArg Complex.re h1
      have him := congrArg Complex.im h1
      simp at hre him
      exact ⟨hre, him⟩
    exact ⟨⟨reP_mem_Hk hf, fun g hg => (key g hg).1⟩, ⟨imP_mem_Hk hf, fun g hg => (key g hg).2⟩⟩
  · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    refine ⟨mem_Hk_of_re_im h1 h2, fun G hG => ?_⟩
    have hre := reP_mem_Hk hG
    have him := imP_mem_Hk hG
    have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 3) ℂ) * MvPolynomial.C Complex.I =
        -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have h3 : f * G = toC (reP f * reP G - imP f * imP G) +
        MvPolynomial.C Complex.I * toC (reP f * imP G + imP f * reP G) := by
      conv_lhs => rw [decomp f, decomp G]
      simp only [map_sub, map_add, map_mul]
      linear_combination (toC (imP f) * toC (imP G)) * hI
    rw [h3, complexify_decomp, map_sub, map_add, h1' _ hre, h1' _ him, h2' _ hre, h2' _ him]
    simp

lemma toC_mem_ann {k m : ℕ} {g : MvPolynomial (Fin 3) ℝ} (hg : g ∈ ann Λ k m) :
    toC g ∈ ann (complexify Λ) k m := by
  rw [mem_ann_complexify, reP_toC, imP_toC]
  exact ⟨hg, Submodule.zero_mem _⟩

/-- Complexification does not change the dimension of the annihilator spaces. -/
theorem finrank_ann_complexify (Λ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ) (k m : ℕ) :
    finrank ℂ (ann (complexify Λ) k m) = finrank ℝ (ann Λ k m) := by
  obtain ⟨b⟩ : Nonempty (Basis (Fin (finrank ℝ (ann Λ k m))) ℝ (ann Λ k m)) :=
    ⟨Module.finBasis ℝ _⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin (finrank ℝ (ann Λ k m)) → MvPolynomial (Fin 3) ℂ,
      ∀ i, v i = toC (b i : MvPolynomial (Fin 3) ℝ) := ⟨_, fun i => rfl⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hre : ∑ i, (c i).re • b i = 0 := by
      have h1 := congrArg rePHom hc
      rw [map_sum, map_zero] at h1
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
      rw [hv, Submodule.coe_smul]
      exact (reP_smul_toC _ _).symm
    have him : ∑ i, (c i).im • b i = 0 := by
      have h1 := congrArg imPHom hc
      rw [map_sum, map_zero] at h1
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
      rw [hv, Submodule.coe_smul]
      exact (imP_smul_toC _ _).symm
    have h1 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hre
    have h2 := Fintype.linearIndependent_iff.mp b.linearIndependent _ him
    intro i
    exact Complex.ext (h1 i) (h2 i)
  have key : ∀ g ∈ ann Λ k m, toC g ∈ Submodule.span ℂ (Set.range v) := by
    intro g hg
    have h1 : (∑ i, b.repr ⟨g, hg⟩ i • b i : ↥(ann Λ k m)) = ⟨g, hg⟩ := b.sum_repr ⟨g, hg⟩
    have h3 : g = ∑ i, b.repr ⟨g, hg⟩ i • (b i : MvPolynomial (Fin 3) ℝ) := by
      have h4 := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h4
      exact h4.symm
    have h2 : toC g = ∑ i, algebraMap ℝ ℂ (b.repr ⟨g, hg⟩ i) • v i := by
      conv_lhs => rw [h3]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toC_smul, hv]
    rw [h2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : ann (complexify Λ) k m = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨hr, hi⟩ := mem_ann_complexify.mp hf
      rw [decomp f]
      refine Submodule.add_mem _ (key _ hr) ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (key _ hi)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hv]
      exact toC_mem_ann (b i).2
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

end PNTF.HilbertMiddle
