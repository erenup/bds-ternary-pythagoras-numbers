import Mathlib
import PNTF.Apolar
import PNTF.HilbertMiddle.Binary
import PNTF.HilbertMiddle.LinAlg

/-!
# Restriction of ternary forms to a line, over a general field

For a field `K` we consider `S_K = K[x₁, x₂, x₃]`, the spaces `Hk K k` of forms of degree `k`, and
for a linear functional `Λ : S_K → K` the annihilator spaces
`ann Λ k m = {f ∈ S_k | Λ (f g) = 0 for all g ∈ S_m}`.

A `LineData K` consists of two points `P, Q` spanning a line `ℓ = 0` of `ℙ²`, the coefficient
vector `c` of `ℓ`, and two linear forms `a, b` restricting to the coordinates of the line. The
restriction map is `ρ f = f (X • P + Q) ∈ K[X]`.

Main results:
* `ρ_spec`, `eval_ρ`, `map_ρ_Hk`, `inf_ker_ρ`: basic properties of `ρ`;
* `C1`: `dim ρ(J₊) + dim J₀ + (e + 2) = dim ρ(J₀) + dim J₊`, where `J₀ = ann Λ (e+1) (e+1)` and
  `J₊ = ann Λ (e+2) e`;
* `C2`: `X • ρ(J₀) + ρ(J₀) ⊆ ρ(J₊)`.
-/

noncomputable section

open Module

open scoped Polynomial

namespace PNTF.HilbertMiddle

variable {K : Type*} [Field K]

/-! ### Forms of degree `k` and annihilators -/

/-- `S_k` over the field `K`: ternary forms of degree `k`. -/
abbrev Hk (K : Type*) [Field K] (k : ℕ) : Submodule K (MvPolynomial (Fin 3) K) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) K k

instance instFiniteHk (k : ℕ) : Module.Finite K (Hk K k) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 3) K k)

/-- `N k = dim S_k = (k + 1)(k + 2) / 2`. -/
def N (k : ℕ) : ℕ := (k + 2).choose 2

lemma N_succ (k : ℕ) : N (k + 1) = N k + (k + 2) := by
  simp only [N, Nat.choose_two_right]
  exact Nat.triangle_succ (k + 2)

lemma finrank_Hk (k : ℕ) : finrank K (Hk K k) = N k := by
  unfold N
  rw [PNTF.finrank_homogeneousSubmodule, Fintype.card_fin, show 3 + k - 1 = k + 2 by omega,
    Nat.choose_symm_add]

lemma mul_mem_Hk {a b : ℕ} {f g : MvPolynomial (Fin 3) K} (hf : f ∈ Hk K a) (hg : g ∈ Hk K b) :
    f * g ∈ Hk K (a + b) :=
  MvPolynomial.IsHomogeneous.mul hf hg

lemma mul_mem_Hk_succ {a : ℕ} {h f : MvPolynomial (Fin 3) K} (hh : h ∈ Hk K 1) (hf : f ∈ Hk K a) :
    h * f ∈ Hk K (a + 1) := by
  have := mul_mem_Hk hh hf
  rwa [add_comm] at this

/-- `ann Λ k m = {f ∈ S_k | Λ (f g) = 0 for all g ∈ S_m}`. -/
def ann (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (k m : ℕ) :
    Submodule K (MvPolynomial (Fin 3) K) where
  carrier := {f | f ∈ Hk K k ∧ ∀ g ∈ Hk K m, Λ (f * g) = 0}
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    exact ⟨Submodule.add_mem _ h₁ h₂, fun g hg => by
      rw [add_mul, map_add, h₁' g hg, h₂' g hg, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun g _ => by rw [zero_mul, map_zero]⟩
  smul_mem' := by
    rintro c f ⟨h, h'⟩
    exact ⟨Submodule.smul_mem _ c h, fun g hg => by
      rw [smul_mul_assoc, map_smul, h' g hg, smul_zero]⟩

variable {Λ : MvPolynomial (Fin 3) K →ₗ[K] K}

lemma mem_ann {k m : ℕ} {f : MvPolynomial (Fin 3) K} :
    f ∈ ann Λ k m ↔ f ∈ Hk K k ∧ ∀ g ∈ Hk K m, Λ (f * g) = 0 := Iff.rfl

lemma ann_le (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (k m : ℕ) : ann Λ k m ≤ Hk K k :=
  fun _ h => h.1

instance instFiniteAnn (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (k m : ℕ) :
    FiniteDimensional K (ann Λ k m) :=
  Submodule.finiteDimensional_of_le (ann_le Λ k m)

/-- Linear forms multiply `ann Λ k (m + 1)` into `ann Λ (k + 1) m`. -/
lemma mul_mem_ann {k m : ℕ} {h f : MvPolynomial (Fin 3) K} (hh : h ∈ Hk K 1)
    (hf : f ∈ ann Λ k (m + 1)) : h * f ∈ ann Λ (k + 1) m := by
  refine ⟨mul_mem_Hk_succ hh hf.1, fun g hg => ?_⟩
  have h1 := hf.2 (h * g) (mul_mem_Hk_succ hh hg)
  rwa [show h * f * g = f * (h * g) by ring]

lemma mulLeft_injective {ℓ : MvPolynomial (Fin 3) K} (hℓ : ℓ ≠ 0) :
    Function.Injective (LinearMap.mulLeft K ℓ) := fun p q h =>
  mul_left_cancel₀ hℓ (by simpa using h)

/-! ### Linear forms -/

/-- The linear form `∑ v i * x_i`. -/
def linForm (v : Fin 3 → K) : MvPolynomial (Fin 3) K :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

lemma linForm_mem (v : Fin 3 → K) : linForm v ∈ Hk K 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (v i) i

lemma eval_linForm (v w : Fin 3 → K) : MvPolynomial.eval w (linForm v) = ∑ i, v i * w i := by
  simp [linForm]

lemma linForm_ne_zero {v : Fin 3 → K} (hv : v ≠ 0) : linForm v ≠ 0 := by
  intro h
  apply hv
  ext i
  have h1 := eval_linForm v (Pi.single i 1)
  rw [h, map_zero] at h1
  simpa [Pi.single_apply] using h1.symm

/-! ### Lines -/

/-- Two points `P, Q` spanning a line of `ℙ²`, the coefficient vector `c` of the equation of the
line, and linear forms `a, b` dual to `P, Q`. -/
structure LineData (K : Type*) [Field K] where
  /-- first point of the line (the "point at infinity" of the affine chart) -/
  P : Fin 3 → K
  /-- second point of the line -/
  Q : Fin 3 → K
  /-- linear form with `a(P) = 1`, `a(Q) = 0` -/
  a : Fin 3 → K
  /-- linear form with `b(P) = 0`, `b(Q) = 1` -/
  b : Fin 3 → K
  /-- equation of the line -/
  c : Fin 3 → K
  aP : ∑ i, a i * P i = 1
  aQ : ∑ i, a i * Q i = 0
  bP : ∑ i, b i * P i = 0
  bQ : ∑ i, b i * Q i = 1
  cP : ∑ i, c i * P i = 0
  cQ : ∑ i, c i * Q i = 0
  c_ne : c ≠ 0

namespace LineData

variable (D : LineData K)

lemma P_ne_zero : D.P ≠ 0 := by
  intro h
  have h1 := D.aP
  simp [h] at h1

/-- Restriction to the line: `ρ f = f (X • P + Q)`. -/
def ρ : MvPolynomial (Fin 3) K →ₐ[K] K[X] :=
  MvPolynomial.aeval fun i => Polynomial.C (D.P i) * Polynomial.X + Polynomial.C (D.Q i)

lemma ρ_linForm (v : Fin 3 → K) :
    D.ρ (linForm v) =
      Polynomial.C (∑ i, v i * D.P i) * Polynomial.X + Polynomial.C (∑ i, v i * D.Q i) := by
  simp only [ρ, linForm, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  ring

lemma ρ_a : D.ρ (linForm D.a) = Polynomial.X := by
  rw [ρ_linForm, D.aP, D.aQ]
  simp

lemma ρ_b : D.ρ (linForm D.b) = 1 := by
  rw [ρ_linForm, D.bP, D.bQ]
  simp

lemma ρ_c : D.ρ (linForm D.c) = 0 := by
  rw [ρ_linForm, D.cP, D.cQ]
  simp

/-- `(ρ f)(t) = f (t • P + Q)`. -/
lemma eval_ρ (t : K) (f : MvPolynomial (Fin 3) K) :
    (D.ρ f).eval t = MvPolynomial.eval (fun i => t * D.P i + D.Q i) f := by
  have h : (Polynomial.evalRingHom t).comp (D.ρ : MvPolynomial (Fin 3) K →+* K[X]) =
      MvPolynomial.eval (fun i => t * D.P i + D.Q i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ρ]
    · intro i
      simp only [ρ, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, MvPolynomial.aeval_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, MvPolynomial.eval_X]
      ring
  simpa using RingHom.congr_fun h f

lemma ρ_monomial (d : Fin 3 →₀ ℕ) (r : K) :
    D.ρ (MvPolynomial.monomial d r) = Polynomial.C r *
      ∏ i, (Polynomial.C (D.P i) * Polynomial.X + Polynomial.C (D.Q i)) ^ d i := by
  rw [ρ, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype]
  intro i
  exact pow_zero _

end LineData

lemma prod_natDegree_coeff {ι : Type*} (s : Finset ι) (f : ι → K[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i s his ih h
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi := h i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert his, Finset.sum_insert his, Finset.prod_insert his]
    exact ⟨Polynomial.natDegree_mul_le_of_le hi h1, by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hi h1, h2]⟩

namespace LineData

variable (D : LineData K)

/-- For a form `f` of degree `k`, `ρ f` has degree `≤ k` and its coefficient of `X ^ k` is
`f(P)`. -/
lemma ρ_spec {k : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f ∈ Hk K k) :
    (D.ρ f).natDegree ≤ k ∧ (D.ρ f).coeff k = MvPolynomial.eval D.P f := by
  have hf' : f.IsHomogeneous k := hf
  clear hf
  induction hf' using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact Polynomial.natDegree_add_le_of_degree_le hp.1 hq.1
    · rw [map_add, map_add, Polynomial.coeff_add, hp.2, hq.2]
  | monomial d r hr =>
    have hk : ∑ i, d i = k := by
      rw [← hr, ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      rfl
    subst hk
    have h := prod_natDegree_coeff Finset.univ
      (fun i => (Polynomial.C (D.P i) * Polynomial.X + Polynomial.C (D.Q i)) ^ d i)
      (fun i => d i) (fun i _ =>
        (Polynomial.natDegree_pow_le_of_le (d i) Polynomial.natDegree_linear_le).trans_eq
          (mul_one _))
    rw [ρ_monomial]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans h.1, ?_⟩
    rw [Polynomial.coeff_C_mul, h.2, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := Polynomial.coeff_pow_of_natDegree_le (m := d i)
      (Polynomial.natDegree_linear_le (a := D.P i) (b := D.Q i))
    simpa using h1

lemma ρ_mem_degreeLT {k : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f ∈ Hk K k) :
    D.ρ f ∈ Polynomial.degreeLT K (k + 1) := by
  rw [mem_degreeLT_iff_coeff]
  intro m hm
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (D.ρ_spec hf).1) hm)

lemma map_ρ_le_degreeLT {k : ℕ} {J : Submodule K (MvPolynomial (Fin 3) K)} (hJ : J ≤ Hk K k) :
    J.map D.ρ.toLinearMap ≤ Polynomial.degreeLT K (k + 1) := by
  rintro _ ⟨f, hf, rfl⟩
  exact D.ρ_mem_degreeLT (hJ hf)

/-- `ρ` maps `S_k` onto the polynomials of degree `≤ k`. -/
lemma map_ρ_Hk (k : ℕ) : (Hk K k).map D.ρ.toLinearMap = Polynomial.degreeLT K (k + 1) := by
  classical
  apply le_antisymm (D.map_ρ_le_degreeLT le_rfl)
  rw [Polynomial.degreeLT_eq_span_X_pow, Submodule.span_le]
  intro p hp
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  refine ⟨linForm D.a ^ j * linForm D.b ^ (k - j), ?_, ?_⟩
  · have h := MvPolynomial.IsHomogeneous.mul
      (MvPolynomial.IsHomogeneous.pow (linForm_mem D.a) j)
      (MvPolynomial.IsHomogeneous.pow (linForm_mem D.b) (k - j))
    rw [show 1 * j + 1 * (k - j) = k by omega] at h
    exact h
  · simp [ρ_a, ρ_b]

/-- The forms of degree `k + 1` vanishing on the line are the multiples of its equation. -/
lemma inf_ker_ρ (k : ℕ) :
    Hk K (k + 1) ⊓ LinearMap.ker D.ρ.toLinearMap =
      (Hk K k).map (LinearMap.mulLeft K (linForm D.c)) := by
  symm
  have hle : (Hk K k).map (LinearMap.mulLeft K (linForm D.c)) ≤
      Hk K (k + 1) ⊓ LinearMap.ker D.ρ.toLinearMap := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨mul_mem_Hk_succ (linForm_mem D.c) hu, ?_⟩
    simp [ρ_c]
  have : FiniteDimensional K ↥(Hk K (k + 1) ⊓ LinearMap.ker D.ρ.toLinearMap) :=
    Submodule.finiteDimensional_of_le inf_le_left
  apply Submodule.eq_of_le_of_finrank_le hle
  have h1 := finrank_map_add_finrank_inf_ker D.ρ.toLinearMap (Hk K (k + 1))
  rw [map_ρ_Hk, finrank_degreeLT, finrank_Hk, N_succ] at h1
  rw [finrank_map_of_injective _ (mulLeft_injective (linForm_ne_zero D.c_ne)), finrank_Hk]
  omega

/-- For `J ⊆ S_{k+1}`: `dim ρ(J) + dim (J : ℓ) = dim J`, where `(J : ℓ) = {u ∈ S_k | ℓ u ∈ J}`. -/
lemma finrank_map_ρ_add {k : ℕ} {J : Submodule K (MvPolynomial (Fin 3) K)}
    (hJ : J ≤ Hk K (k + 1)) :
    finrank K (J.map D.ρ.toLinearMap) +
      finrank K ↥(Hk K k ⊓ J.comap (LinearMap.mulLeft K (linForm D.c))) = finrank K J := by
  have : FiniteDimensional K J := Submodule.finiteDimensional_of_le hJ
  have h1 := finrank_map_add_finrank_inf_ker D.ρ.toLinearMap J
  have h2 : J ⊓ LinearMap.ker D.ρ.toLinearMap =
      (Hk K k ⊓ J.comap (LinearMap.mulLeft K (linForm D.c))).map
        (LinearMap.mulLeft K (linForm D.c)) := by
    ext x
    constructor
    · rintro ⟨hxJ, hxk⟩
      have hx : x ∈ Hk K (k + 1) ⊓ LinearMap.ker D.ρ.toLinearMap := ⟨hJ hxJ, hxk⟩
      rw [inf_ker_ρ] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u, ⟨hu, hxJ⟩, rfl⟩
    · rintro ⟨u, ⟨_, huJ⟩, rfl⟩
      refine ⟨huJ, ?_⟩
      simp [ρ_c]
  rw [h2, finrank_map_of_injective _ (mulLeft_injective (linForm_ne_zero D.c_ne))] at h1
  exact h1

/-- **Key identity (C1).** -/
theorem C1 (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (e : ℕ) :
    finrank K ((ann Λ (e + 2) e).map D.ρ.toLinearMap) + finrank K (ann Λ (e + 1) (e + 1)) +
        (e + 2) =
      finrank K ((ann Λ (e + 1) (e + 1)).map D.ρ.toLinearMap) + finrank K (ann Λ (e + 2) e) := by
  have h0 := D.finrank_map_ρ_add (ann_le Λ (e + 1) (e + 1))
  have hp := D.finrank_map_ρ_add (ann_le Λ (e + 2) e)
  obtain ⟨β, hβ⟩ : ∃ β : MvPolynomial (Fin 3) K →ₗ[K] MvPolynomial (Fin 3) K →ₗ[K] K,
      ∀ u g, β u g = Λ (linForm D.c * (u * g)) :=
    ⟨(LinearMap.mul K (MvPolynomial (Fin 3) K)).compr₂ (Λ ∘ₗ LinearMap.mulLeft K (linForm D.c)),
      fun u g => rfl⟩
  have hG := finrank_add_finrank_rightKer β (Hk K e) (Hk K (e + 1))
    (Hk K e ⊓ (ann Λ (e + 1) (e + 1)).comap (LinearMap.mulLeft K (linForm D.c)))
    (Hk K (e + 1) ⊓ (ann Λ (e + 2) e).comap (LinearMap.mulLeft K (linForm D.c))) ?_ ?_
  · rw [finrank_Hk, finrank_Hk, N_succ] at hG
    omega
  · intro u
    constructor
    · rintro ⟨hu, hu'⟩
      refine ⟨hu, fun g hg => ?_⟩
      rw [hβ, ← mul_assoc]
      exact hu'.2 g hg
    · rintro ⟨hu, hu'⟩
      refine ⟨hu, ⟨mul_mem_Hk_succ (linForm_mem D.c) hu, fun g hg => ?_⟩⟩
      have h1 := hu' g hg
      rw [hβ, ← mul_assoc] at h1
      exact h1
  · intro g
    constructor
    · rintro ⟨hg, hg'⟩
      refine ⟨hg, fun u hu => ?_⟩
      rw [hβ, show linForm D.c * (u * g) = linForm D.c * g * u by ring]
      exact hg'.2 u hu
    · rintro ⟨hg, hg'⟩
      refine ⟨hg, ⟨mul_mem_Hk_succ (linForm_mem D.c) hg, fun u hu => ?_⟩⟩
      have h1 := hg' u hu
      rw [hβ, show linForm D.c * (u * g) = linForm D.c * g * u by ring] at h1
      exact h1

/-- **Growth (C2).** `X • ρ(J₀) + ρ(J₀) ⊆ ρ(J₊)`. -/
lemma C2 (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (e : ℕ) :
    ((ann Λ (e + 1) (e + 1)).map D.ρ.toLinearMap).map (mulX K) ⊔
        (ann Λ (e + 1) (e + 1)).map D.ρ.toLinearMap ≤
      (ann Λ (e + 2) e).map D.ρ.toLinearMap := by
  apply sup_le
  · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨linForm D.a * f, mul_mem_ann (linForm_mem D.a) hf, ?_⟩
    simp [ρ_a]
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨linForm D.b * f, mul_mem_ann (linForm_mem D.b) hf, ?_⟩
    simp [ρ_b]

end LineData

end PNTF.HilbertMiddle
