import PNTF.RealAlgebraic.DimImage
import PNTF.RealAlgebraic.RankLocus

/-!
# Semialgebraic Sard theorem

The image of the rank-`≤ k` locus of a polynomial map has dimension `≤ k` ([BCR, Thm. 9.6.2]).
Used by the dimension count of Theorem 1.2; the proof of Theorem 1.1 does not depend on it.

Proof: let `π : ℝᵐ → ℝʲ` be linear with `π (F (C))` having interior points, where `C` is the
rank-`≤ k` locus (semialgebraic, `isSemialgebraic_rankLe_polyMap`). The polynomial map `G = π ∘ F`
has a smooth section `s` with values in `C` over a ball (`exists_smooth_local_section`), so
`dG(s v₀) ∘ ds(v₀) = id` and `dG(s v₀) = π ∘ dF(s v₀)` is surjective: `j ≤ rank dF(s v₀) ≤ k`.

References: [BCR] J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer 1998.
-/

noncomputable section

namespace PNTF.Semialgebraic

open scoped ContDiff Topology
open MvPolynomial Set Filter

variable {n m : ℕ}

/-- **Semialgebraic Sard**: for a polynomial map, the image of the set where the differential has
rank `≤ k` has dimension `≤ k` (see [BCR]). -/
theorem dim_image_finrank_range_le (F : Fin m → MvPolynomial (Fin n) ℝ) (k : ℕ) :
    dim (polyMap F '' {x | Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (polyMap F) x).toLinearMap) ≤ k}) ≤ k := by
  set C := {x | Module.finrank ℝ (LinearMap.range (fderiv ℝ (polyMap F) x).toLinearMap) ≤ k}
    with hCdef
  have hC : IsSemialgebraic C := isSemialgebraic_rankLe_polyMap F k
  refine dim_le_of_forall fun j π hπ => ?_
  -- `G = π ∘ F` as a polynomial map
  obtain ⟨Fπ, hFπ⟩ := exists_polyMap_eq_linearMap π
  let G : Fin j → MvPolynomial (Fin n) ℝ := fun i => aeval F (Fπ i)
  have hG : polyMap G = fun x => π (polyMap F x) := by
    funext x i
    rw [hFπ]
    exact sas_eval_aeval F x (Fπ i)
  have hGC : polyMap G '' C = π '' (polyMap F '' C) := by
    rw [image_image, hG]
  obtain ⟨v₀, ε, s, hε, hsm, hs⟩ := exists_smooth_local_section hC G (by rw [hGC]; exact hπ)
  have hv₀ : v₀ ∈ sqBall v₀ ε := mem_sqBall_self hε
  have hnhds : sqBall v₀ ε ∈ 𝓝 v₀ := (isOpen_sqBall v₀ ε).mem_nhds hv₀
  have hsd : DifferentiableAt ℝ s v₀ := (hsm.contDiffAt hnhds).differentiableAt (by simp)
  -- the differential of `G` at `s v₀` is surjective
  have hGd : HasFDerivAt (polyMap G) (fderiv ℝ (polyMap G) (s v₀)) (s v₀) :=
    ((contDiff_polyMap G).differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (polyMap G ∘ s)
      ((fderiv ℝ (polyMap G) (s v₀)).comp (fderiv ℝ s v₀)) v₀ := hGd.comp v₀ hsd.hasFDerivAt
  have heq : (polyMap G ∘ s) =ᶠ[𝓝 v₀] id := by
    filter_upwards [hnhds] with v hv
    exact (hs v hv).2
  have hcl : (fderiv ℝ (polyMap G) (s v₀)).comp (fderiv ℝ s v₀) =
      ContinuousLinearMap.id ℝ (Fin j → ℝ) :=
    (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id v₀)
  have hsurj : Function.Surjective (fderiv ℝ (polyMap G) (s v₀)) :=
    fun y => ⟨fderiv ℝ s v₀ y, DFunLike.congr_fun hcl y⟩
  -- and it is `π ∘ dF(s v₀)`
  let πL : (Fin m → ℝ) →L[ℝ] (Fin j → ℝ) := LinearMap.toContinuousLinearMap π
  have hFd : HasFDerivAt (polyMap F) (fderiv ℝ (polyMap F) (s v₀)) (s v₀) :=
    ((contDiff_polyMap F).differentiable (by simp) _).hasFDerivAt
  have hDG : fderiv ℝ (polyMap G) (s v₀) = πL.comp (fderiv ℝ (polyMap F) (s v₀)) := by
    have h : HasFDerivAt (fun x => πL (polyMap F x)) (πL.comp (fderiv ℝ (polyMap F) (s v₀)))
        (s v₀) := πL.hasFDerivAt.comp (s v₀) hFd
    rw [hG]
    exact h.fderiv
  have hrange : LinearMap.range (π ∘ₗ (fderiv ℝ (polyMap F) (s v₀)).toLinearMap) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    rw [hDG] at hx
    exact ⟨x, hx⟩
  have hsC : s v₀ ∈ C := (hs v₀ hv₀).1
  have hj : j ≤ k := by
    calc j = Module.finrank ℝ (Fin j → ℝ) := (Module.finrank_fin_fun ℝ).symm
      _ = Module.finrank ℝ (LinearMap.range
            (π ∘ₗ (fderiv ℝ (polyMap F) (s v₀)).toLinearMap)) := by
          rw [hrange, finrank_top]
      _ ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (polyMap F) (s v₀)).toLinearMap) := by
          rw [LinearMap.range_comp]
          exact Submodule.finrank_map_le _ _
      _ ≤ k := hsC
  exact WithBot.coe_le_coe.mpr hj

end PNTF.Semialgebraic
