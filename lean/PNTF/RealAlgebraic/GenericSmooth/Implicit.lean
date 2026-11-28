import Mathlib

/-!
# A scalar implicit function lemma

A function which is continuous at a point and solves a smooth scalar equation `Φ (x, f x) = 0` with
`∂Φ/∂t ≠ 0` is smooth near that point. Helper for `PNTF/RealAlgebraic/GenericSmooth.lean`.

FORMALIZATION NOTE: not a statement of the paper.
-/

noncomputable section

open scoped Topology ContDiff

namespace PNTF.Semialgebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Helper: a function continuous at `x₀` solving a smooth scalar equation with nonvanishing
derivative in the value variable is smooth at `x₀` (it is the implicit function). -/
theorem gs_contDiffAt_of_implicit {Φ : E × ℝ → ℝ} {f : E → ℝ} {x₀ : E}
    (hΦ : ContDiffAt ℝ ∞ Φ (x₀, f x₀)) (hd : fderiv ℝ Φ (x₀, f x₀) (0, 1) ≠ 0)
    (hf : ContinuousAt f x₀) (heq : ∀ᶠ x in 𝓝 x₀, Φ (x, f x) = 0) :
    ContDiffAt ℝ ∞ f x₀ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set L : ℝ →L[ℝ] ℝ := fderiv ℝ Φ (x₀, f x₀) ∘L ContinuousLinearMap.inr ℝ E ℝ with hL
  have hL1 : L 1 = fderiv ℝ Φ (x₀, f x₀) (0, 1) := by simp [hL]
  have hc : L 1 ≠ 0 := by rw [hL1]; exact hd
  have key : ∀ t : ℝ, L t = t * L 1 := fun t => by
    have := L.map_smul t 1
    simpa using this
  have hinv : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply ContinuousLinearMap.ext_ring
      show L ((L 1)⁻¹ • (1 : ℝ)) = 1
      rw [smul_eq_mul, mul_one, key, inv_mul_cancel₀ hc]
    · apply ContinuousLinearMap.ext_ring
      show (L 1)⁻¹ • L 1 = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hc]
  have h0 : Φ (x₀, f x₀) = 0 := heq.self_of_nhds
  have hev := hΦ.eventually_apply_eq_iff_implicitFunction hn hinv
  have hcont : ContinuousAt (fun x => (x, f x)) x₀ := continuousAt_id.prodMk hf
  have hev' := hcont.tendsto.eventually hev
  have hfe : f =ᶠ[𝓝 x₀] hΦ.implicitFunction hn hinv := by
    filter_upwards [hev', heq] with x hx hx0
    exact (hx.1 (hx0.trans h0.symm)).symm
  exact (hΦ.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq hfe

/-- Helper: a function continuous at a point of an open set on which it solves a smooth scalar
equation with nonvanishing derivative in the value variable is smooth near that point. -/
theorem gs_eventually_contDiffAt_of_implicit {Φ : E × ℝ → ℝ} {f : E → ℝ} {x₀ : E} {V : Set E}
    (hV : IsOpen V) (hx₀ : x₀ ∈ V) (hΦ : ContDiff ℝ ∞ Φ)
    (hd : ∀ x ∈ V, fderiv ℝ Φ (x, f x) (0, 1) ≠ 0) (heq : ∀ x ∈ V, Φ (x, f x) = 0)
    (hf : ContinuousAt f x₀) : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x := by
  have h1 : ContDiffAt ℝ ∞ f x₀ :=
    gs_contDiffAt_of_implicit hΦ.contDiffAt (hd x₀ hx₀) hf
      (Filter.eventually_of_mem (hV.mem_nhds hx₀) heq)
  have h2 : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 f x :=
    (h1.of_le (by simp)).eventually (by simp)
  filter_upwards [h2, hV.mem_nhds hx₀] with x hx hxV
  exact gs_contDiffAt_of_implicit hΦ.contDiffAt (hd x hxV) hx.continuousAt
    (Filter.eventually_of_mem (hV.mem_nhds hxV) heq)

end PNTF.Semialgebraic
