import PNTF.FourfoldF3
import PNTF.FourfoldSlices

/-!
# F4 and F5: rank three is impossible; rank four forces a common kernel

* `BoundaryDataX.finrank_V_ne_three` (F4): `r ≠ 3`.
* `BoundaryDataX.exists_common_kernel` (F5): if `r = 4`, the matrices of `V` have a common nonzero
  real kernel vector `β₀ ∈ ℝ⁴`.

Proofs: elementary linear
algebra from the strong form of F2 (`f2_false_of_W_injective`, `f2_false_of_Y_injective`: no slice
`W(a)`, `Y(β)` is injective on `V(ℂ)`) and F1 (`no_rank_one`), replacing the paper's
algebraic-geometry steps (generic rank via rational maps, incidence dimension counts, constancy of
morphisms `P³ → P²`). `BoundaryDataX.exists_sliceData` packages these properties of `V(ℂ)` as a
`SliceData`, and the linear algebra is done in `PNTF/FourfoldSlices.lean`; F5 for `V(ℂ)` gives a
complex kernel vector, whose real or imaginary part is the required `β₀`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- `V(ℂ)` with the form `σ`, the map `m(a, β) = G(a βᵀ)`, F1 and F2 is a `SliceData`.

FORMALIZATION NOTE: not a statement of the paper; it collects (P1)–(P5) of the elementary proofs
of F4 and F5 (see `PNTF/FourfoldSlices.lean`). -/
lemma exists_sliceData : ∃ D : SliceData, D.V = VC B.Λ := by
  obtain ⟨σ, hσs, hσnd, hσG⟩ := f2_exists_form B.Λ
  have hVC := f2_VC_eq_range B.Λ
  refine ⟨{ V := LinearMap.range (f2_Gc B.Λ)
            σ := σ
            σ_symm := hσs
            σ_nondeg := hσnd
            m := (vecMulVecBilin ℂ ℂ).compr₂ (f2_Gc B.Λ).rangeRestrict
            σ_m := ?_
            bisymm := ?_
            no_rank_one := ?_
            W_not_inj := ?_
            Y_not_inj := ?_ }, hVC.symm⟩
  · intro a β Z
    rw [hσs]
    change σ Z ⟨f2_Gc B.Λ (vecMulVec a β), LinearMap.mem_range_self _ _⟩ = _
    rw [hσG, f2_pairC_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  · intro a a' β β'
    change σ _ ⟨f2_Gc B.Λ (vecMulVec a' β'), LinearMap.mem_range_self _ _⟩ =
      σ _ ⟨f2_Gc B.Λ (vecMulVec a' β), LinearMap.mem_range_self _ _⟩
    rw [hσG, hσG]
    exact f2_pairC_Gc_vecMulVec_swap B.Λ a a' β β'
  · intro x y hx hy h
    exact B.no_rank_one x y hx hy (hVC ▸ h)
  · intro a
    by_contra h
    push Not at h
    exact B.f2_false_of_W_injective a fun Z hZ hZa =>
      by_contra fun hZ0 => h Z (hVC ▸ hZ) hZ0 hZa
  · intro β
    by_contra h
    push Not at h
    exact B.f2_false_of_Y_injective β fun Z hZ hZβ =>
      by_contra fun hZ0 => h Z (hVC ▸ hZ) hZ0 hZβ

/-- F4: rank three is impossible. -/
theorem finrank_V_ne_three : Module.finrank ℝ (Vsub B.Λ) ≠ 3 := by
  obtain ⟨D, hD⟩ := B.exists_sliceData
  have := D.finrank_ne_three
  rwa [hD, f2_finrank_VC] at this

/-- F5: rank four forces a common kernel: if `r = 4`, there is a nonzero `β₀ ∈ ℝ⁴` with
`Z β₀ = 0` for every `Z ∈ V`. -/
theorem exists_common_kernel (hr : Module.finrank ℝ (Vsub B.Λ) = 4) :
    ∃ β₀ : Fin 4 → ℝ, β₀ ≠ 0 ∧ ∀ Z ∈ Vsub B.Λ, Z *ᵥ β₀ = 0 := by
  obtain ⟨D, hD⟩ := B.exists_sliceData
  obtain ⟨β, hβ0, hβ⟩ := D.exists_common_kernel (by rw [hD, f2_finrank_VC, hr])
  have hZ : ∀ Z ∈ Vsub B.Λ, ∀ i, ∑ j, (Z i j : ℂ) * β j = 0 := by
    intro Z hZ i
    have := congrFun (hβ (Z.map (algebraMap ℝ ℂ)) (hD ▸ Submodule.subset_span ⟨Z, hZ, rfl⟩)) i
    simpa [mulVec, dotProduct] using this
  by_cases hre : (fun j => (β j).re) = 0
  · refine ⟨fun j => (β j).im, fun him => hβ0 (funext fun j => Complex.ext ?_ ?_), ?_⟩
    · exact congrFun hre j
    · exact congrFun him j
    · intro Z hZ'
      funext i
      have := congrArg Complex.im (hZ Z hZ' i)
      simpa [mulVec, dotProduct, Complex.im_sum] using this
  · refine ⟨fun j => (β j).re, hre, ?_⟩
    intro Z hZ'
    funext i
    have := congrArg Complex.re (hZ Z hZ' i)
    simpa [mulVec, dotProduct, Complex.re_sum] using this

end BoundaryDataX

end PNTF.Fourfold
