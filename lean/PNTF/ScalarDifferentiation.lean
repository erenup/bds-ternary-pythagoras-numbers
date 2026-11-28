import Mathlib

/-!
# Scalarwise differentiation of algebraic duals

Shared analytic tools for the two boundary frameworks. The source vector spaces
are algebraic: no global norm or topology on them is needed. Differentiation is
expressed through real-valued evaluations. Neither main theorem imports this file.
-/

noncomputable section

namespace PNTF.ScalarDifferentiation

/-- FORMALIZATION NOTE: the derivative of a scalarwise differentiable family of
linear functionals is itself a linear functional. This is a general auxiliary
lemma, used by the boundary lifting argument to construct its derivative data. -/
lemma exists_scalar_derivative
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : ℝ → Module.Dual ℝ E) {t₀ : ℝ}
    (hL : ∀ x : E, DifferentiableAt ℝ (fun t => L t x) t₀) :
    ∃ μ : Module.Dual ℝ E, ∀ x : E,
      HasDerivAt (fun t => L t x) (μ x) t₀ := by
  let μ : Module.Dual ℝ E :=
    { toFun := fun x => deriv (fun t => L t x) t₀
      map_add' := by
        intro x y
        have hfun : (fun t => L t (x + y)) =
            (fun t => L t x) + (fun t => L t y) := by
          funext t
          exact (L t).map_add x y
        rw [hfun]
        exact ((hL x).hasDerivAt.add (hL y).hasDerivAt).deriv
      map_smul' := by
        intro c x
        simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using
          ((hL x).hasDerivAt.const_mul c).deriv }
  exact ⟨μ, fun x => (hL x).hasDerivAt⟩

/-- FORMALIZATION NOTE: a finite-dimensional product rule phrased entirely in
scalar evaluations. This general auxiliary lemma differentiates a moving
functional on a moving vector without adding norms to project algebraic types. -/
lemma hasDerivAt_dual_apply_of_scalar
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : ℝ → Module.Dual ℝ E) (μ : Module.Dual ℝ E)
    (u : ℝ → E) (v : E) {t₀ : ℝ}
    (hL : ∀ x : E, HasDerivAt (fun t => L t x) (μ x) t₀)
    (hu : ∀ ν : Module.Dual ℝ E, HasDerivAt (fun t => ν (u t)) (ν v) t₀) :
    HasDerivAt (fun t => L t (u t)) (μ (u t₀) + L t₀ v) t₀ := by
  classical
  let b := Module.finBasis ℝ E
  have hexpand (ν : Module.Dual ℝ E) (x : E) :
      ν x = ∑ i, b.repr x i * ν (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hu (b.coord i)).mul (hL (b i)))
  simp only [Pi.mul_apply] at hd
  have heq : (fun t => ∑ i, b.coord i (u t) * L t (b i)) =
      (fun t => L t (u t)) := by
    funext t
    exact (hexpand (L t) (u t)).symm
  rw [heq] at hd
  convert hd using 1
  rw [hexpand μ (u t₀), hexpand (L t₀) v, Finset.sum_add_distrib]
  simp only [Module.Basis.coord_apply]
  ring

end PNTF.ScalarDifferentiation
