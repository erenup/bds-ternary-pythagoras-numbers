import PNTF.FourfoldF7

/-!
# F8: conclusion

* `BoundaryDataX.elim` (F8): boundary data at a generic boundary point cannot exist.

In the paper, F8 compares dimensions: `r₀ = 7`, `r = 4`, every point of `M′_X` lies in the image of
`Sym²(V^⊥)` for some `V ∈ V_a ∪ V_b`, so `dim M′_X ≤ 18 + 28 = 46 < 47`.

FORMALIZATION NOTE: the dimension count is part of the field `generic` (`P ∉ Z_X`) of
`BoundaryDataX` (see `PNTF.exists_boundaryDataX`), so F8 is the statement that `P ∈ Z_X`: `r = 4`
by F1, F3 and F4; F5 gives a real common kernel vector `β₀`, so `V ∈ V_b` (F6, `β₀ = (β₀', 0)`) or
`V ∈ V_a` (F7); and `P = ∑ hₖ²` with `hₖ ∈ U ⊆ K ⊆ V^⊥`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-- Helper: `K ⊆ V^⊥`, as every `Z ∈ V` annihilates the representatives of the classes of `K`. -/
lemma f8_Kker_le_perpV (Λ : Module.Dual ℝ R2) : Kker Λ ≤ perpV (Vsub Λ) := by
  intro k hk
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ k
  refine ⟨f, ?_, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_iInf]
  intro Z
  rw [Submodule.mem_iInf]
  intro hZ
  have := (Submodule.mem_inf.1 hZ).2
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at this
  rw [LinearMap.mem_ker]
  simpa using this f hk

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- Helper: `hₖ ∈ K`. -/
lemma f8_h_mem_Kker (k : Fin B.r₀) : B.h k ∈ Kker B.Λ := by
  show QL B.Λ (B.h k) = 0
  refine LinearMap.ext fun b' => ?_
  simpa [QL] using B.Λ_mul_h k b'

/-- F8: boundary data at a generic boundary point cannot exist. -/
theorem elim (B : BoundaryDataX) : False := by
  have h2 := B.two_le_finrank_V
  have hle := B.finrank_V_add_le
  have h7 := B.seven_le
  have hne2 := B.finrank_V_ne_two
  have hne3 := B.finrank_V_ne_three
  have hr : Module.finrank ℝ (Vsub B.Λ) = 4 := by omega
  obtain ⟨β₀, hβ₀, hker⟩ := B.exists_common_kernel hr
  refine B.generic ⟨Vsub B.Λ, inf_le_left, hr, ?_, ?_⟩
  · by_cases h3 : β₀ 3 = 0
    · exact Or.inl ⟨β₀, hβ₀, h3, hker⟩
    · exact Or.inr (B.generalPos_of_kernel hr β₀ h3 hker)
  · refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_
    have hk := f8_Kker_le_perpV B.Λ (B.f8_h_mem_Kker k)
    exact ⟨B.h k, hk, B.h k, hk, rfl⟩

end BoundaryDataX

end PNTF.Fourfold
