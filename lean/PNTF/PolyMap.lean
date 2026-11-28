import Mathlib

/-!
# Polynomial maps from a parameter space

Only depends on Mathlib. For a parameter type `σ` (the parameters are `x : σ → ℝ`):

* `IsPolyFun g`: `g : (σ → ℝ) → ℝ` is the evaluation of a polynomial in `MvPolynomial σ ℝ`;
* `IsPolyIn f`: `f : (σ → ℝ) → E` is polynomial, i.e. `ℓ ∘ f` is polynomial for every linear
  functional `ℓ` on `E` (no coordinates on `E` are needed).

Closure under sums, products, scalar multiples, linear maps and bilinear maps (for finite-dimensional
sources), and the description in coordinates (`IsPolyIn.exists_polys`: a polynomial map to `ι → ℝ`
is given by `|ι|` polynomials). Used to write the parametrizations of F6–F8 and the sum-of-squares
maps of §4.1 as polynomial maps (for "polynomial images do not increase dimension").

FORMALIZATION NOTE: not a statement of the paper.
-/

noncomputable section

open MvPolynomial

namespace PNTF.PolyMap

variable {σ : Type*}

/-- `g` is the evaluation of a polynomial in the parameters. -/
def IsPolyFun (g : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, ∀ x, g x = eval x p

/-- `f` is polynomial: every linear functional of `f` is the evaluation of a polynomial. -/
def IsPolyIn {E : Type*} [AddCommGroup E] [Module ℝ E] (f : (σ → ℝ) → E) : Prop :=
  ∀ ℓ : Module.Dual ℝ E, IsPolyFun fun x => ℓ (f x)

/-! ### Scalar polynomial functions -/

lemma isPolyFun_const (c : ℝ) : IsPolyFun (fun _ : σ → ℝ => c) := by
  exact ⟨C c, fun x => by simp⟩

lemma isPolyFun_apply (i : σ) : IsPolyFun (fun x : σ → ℝ => x i) := by
  exact ⟨X i, fun x => by simp⟩

lemma IsPolyFun.add {g h : (σ → ℝ) → ℝ} (hg : IsPolyFun g) (hh : IsPolyFun h) :
    IsPolyFun (fun x => g x + h x) := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  exact ⟨p + q, fun x => by simp [hp, hq]⟩

lemma IsPolyFun.mul {g h : (σ → ℝ) → ℝ} (hg : IsPolyFun g) (hh : IsPolyFun h) :
    IsPolyFun (fun x => g x * h x) := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

lemma IsPolyFun.neg {g : (σ → ℝ) → ℝ} (hg : IsPolyFun g) : IsPolyFun (fun x => -g x) := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨-p, fun x => by simp [hp]⟩

lemma IsPolyFun.sub {g h : (σ → ℝ) → ℝ} (hg : IsPolyFun g) (hh : IsPolyFun h) :
    IsPolyFun (fun x => g x - h x) := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hh
  exact ⟨p - q, fun x => by simp [hp, hq]⟩

lemma isPolyFun_sum {ι : Type*} (s : Finset ι) {g : ι → (σ → ℝ) → ℝ}
    (hg : ∀ i ∈ s, IsPolyFun (g i)) : IsPolyFun (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyFun_const (σ := σ) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-! ### Polynomial maps to a vector space -/

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

lemma isPolyIn_real_iff {g : (σ → ℝ) → ℝ} : IsPolyIn g ↔ IsPolyFun g := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h LinearMap.id
    exact ⟨p, fun x => by simpa using hp x⟩
  · intro h ℓ
    obtain ⟨p, hp⟩ := h
    have hℓ : ∀ y, ℓ y = y * ℓ 1 := fun y => by simpa using ℓ.map_smul y 1
    exact ⟨p * C (ℓ 1), fun x => by show ℓ (g x) = _; rw [hℓ (g x), hp x]; simp⟩

lemma isPolyIn_const (v : E) : IsPolyIn (fun _ : σ → ℝ => v) := by
  intro ℓ
  exact isPolyFun_const _

lemma IsPolyIn.add {f g : (σ → ℝ) → E} (hf : IsPolyIn f) (hg : IsPolyIn g) :
    IsPolyIn (fun x => f x + g x) := by
  intro ℓ
  simp only [map_add]
  exact (hf ℓ).add (hg ℓ)

lemma IsPolyIn.sub {f g : (σ → ℝ) → E} (hf : IsPolyIn f) (hg : IsPolyIn g) :
    IsPolyIn (fun x => f x - g x) := by
  intro ℓ
  simp only [map_sub]
  exact (hf ℓ).sub (hg ℓ)

lemma isPolyIn_sum {ι : Type*} (s : Finset ι) {f : ι → (σ → ℝ) → E}
    (hf : ∀ i ∈ s, IsPolyIn (f i)) : IsPolyIn (fun x => ∑ i ∈ s, f i x) := by
  intro ℓ
  simp only [map_sum]
  exact isPolyFun_sum s (fun i hi => hf i hi ℓ)

lemma IsPolyIn.smul {g : (σ → ℝ) → ℝ} {f : (σ → ℝ) → E} (hg : IsPolyFun g) (hf : IsPolyIn f) :
    IsPolyIn (fun x => g x • f x) := by
  intro ℓ
  simp only [map_smul, smul_eq_mul]
  exact hg.mul (hf ℓ)

lemma IsPolyIn.map {f : (σ → ℝ) → E} (hf : IsPolyIn f) (L : E →ₗ[ℝ] F) :
    IsPolyIn (fun x => L (f x)) := by
  intro ℓ
  exact hf (ℓ.comp L)

lemma IsPolyIn.bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : (σ → ℝ) → E}
    {g : (σ → ℝ) → F} (hf : IsPolyIn f) (hg : IsPolyIn g) (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    IsPolyIn (fun x => B (f x) (g x)) := by
  intro ℓ
  set b := Module.finBasis ℝ E
  set c := Module.finBasis ℝ F
  have key' : ∀ (u : E) (w : F), ℓ (B u w) =
      ∑ i, ∑ j, (b.coord i u * c.coord j w) * ℓ (B (b i) (c j)) := by
    intro u w
    conv_lhs => rw [← b.sum_repr u, ← c.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.mul_sum,
      smul_eq_mul, Module.Basis.coord_apply, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have key : ∀ x, ℓ (B (f x) (g x)) =
      ∑ i, ∑ j, (b.coord i (f x) * c.coord j (g x)) * ℓ (B (b i) (c j)) := fun x => key' _ _
  have : (fun x => ℓ (B (f x) (g x))) = fun x =>
      ∑ i, ∑ j, (b.coord i (f x) * c.coord j (g x)) * ℓ (B (b i) (c j)) := funext key
  rw [this]
  refine isPolyFun_sum _ fun i _ => isPolyFun_sum _ fun j _ => ?_
  exact ((hf (b.coord i)).mul (hg (c.coord j))).mul (isPolyFun_const _)

/-- A map into a finite product is polynomial iff each component is. -/
lemma isPolyIn_pi_iff {ι : Type*} [Fintype ι] {f : (σ → ℝ) → ι → E} :
    IsPolyIn f ↔ ∀ j, IsPolyIn (fun x => f x j) := by
  classical
  constructor
  · intro h j ℓ
    exact h (ℓ.comp (LinearMap.proj j))
  · intro h ℓ
    have key : ∀ v : ι → E, ℓ v = ∑ j, (ℓ ∘ₗ LinearMap.single ℝ (fun _ => E) j) (v j) := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      rfl
    have : (fun x => ℓ (f x)) = fun x =>
        ∑ j, (ℓ ∘ₗ LinearMap.single ℝ (fun _ => E) j) (f x j) := funext fun x => key (f x)
    rw [this]
    exact isPolyFun_sum _ fun j _ => h j _

/-- A linear map from a finite-dimensional parameter space is polynomial. -/
lemma isPolyIn_linear [Fintype σ] (L : (σ → ℝ) →ₗ[ℝ] E) : IsPolyIn (fun x => L x) := by
  classical
  intro ℓ
  have key : ∀ x, ℓ (L x) = ∑ i, x i * ℓ (L fun j => if i = j then 1 else 0) := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ L x]
    simp [map_sum]
  have : (fun x => ℓ (L x)) = fun x => ∑ i, x i * ℓ (L fun j => if i = j then 1 else 0) :=
    funext key
  rw [this]
  exact isPolyFun_sum _ fun i _ => (isPolyFun_apply i).mul (isPolyFun_const _)

/-- In coordinates, a polynomial map is given by polynomials. -/
lemma IsPolyIn.exists_polys {ι : Type*} [Fintype ι] {f : (σ → ℝ) → ι → ℝ} (hf : IsPolyIn f) :
    ∃ P : ι → MvPolynomial σ ℝ, ∀ x, f x = fun j => eval x (P j) := by
  have h1 := fun j => isPolyIn_real_iff.mp (isPolyIn_pi_iff.mp hf j)
  choose P hP using h1
  exact ⟨P, fun x => funext fun j => hP j x⟩

end PNTF.PolyMap
