import Mathlib

/-!
# Auxiliary linear algebra

* `PNTF.HilbertMiddle.finrank_map_add_finrank_inf_ker`: rank–nullity for the restriction of a
  linear map to a finite-dimensional subspace.
* `PNTF.HilbertMiddle.finrank_add_finrank_rightKer`: the left and right kernels of a bilinear
  pairing between finite-dimensional subspaces have the same codimension.
* `PNTF.HilbertMiddle.exists_singular_pencil`: over an algebraically closed field, a pencil of
  linear maps between two quotient spaces of the same positive dimension has a singular member.
-/

noncomputable section

open Module

namespace PNTF.HilbertMiddle

variable {K : Type*} [Field K]

section General

variable {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

/-- Rank–nullity for the restriction of a linear map to a finite-dimensional subspace. -/
lemma finrank_map_add_finrank_inf_ker (f : M →ₗ[K] M') (p : Submodule K M)
    [FiniteDimensional K p] :
    finrank K (p.map f) + finrank K ↥(p ⊓ LinearMap.ker f) = finrank K p := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  have hk : (LinearMap.ker (f.domRestrict p)).map p.subtype = p ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, LinearMap.mem_ker.mp hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx'), rfl⟩
  rw [← hk, Submodule.finrank_map_subtype_eq, ← LinearMap.range_domRestrict]
  exact h

/-- The ranks of a bilinear pairing and of its flip agree. -/
lemma finrank_range_flip {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [FiniteDimensional K V₂] (B : V₁ →ₗ[K] V₂ →ₗ[K] K) :
    finrank K (LinearMap.range B.flip) = finrank K (LinearMap.range B) := by
  have h : LinearMap.range B.flip = LinearMap.range B.dualMap := by
    change LinearMap.range (B.dualMap.comp (Module.evalEquiv K V₂).toLinearMap) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [h, LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- The left kernel `LK ⊆ A` and the right kernel `RK ⊆ B` of a bilinear pairing `A × B → K`
between finite-dimensional subspaces have the same codimension. -/
lemma finrank_add_finrank_rightKer (β : M →ₗ[K] M' →ₗ[K] K) (A : Submodule K M)
    (B : Submodule K M') [FiniteDimensional K A] [FiniteDimensional K B]
    (LK : Submodule K M) (RK : Submodule K M')
    (hLK : ∀ u, u ∈ LK ↔ u ∈ A ∧ ∀ g ∈ B, β u g = 0)
    (hRK : ∀ g, g ∈ RK ↔ g ∈ B ∧ ∀ u ∈ A, β u g = 0) :
    finrank K A + finrank K RK = finrank K B + finrank K LK := by
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₗ[K] B →ₗ[K] K, ∀ (u : A) (g : B), φ u g = β u g :=
    ⟨β.domRestrict₁₂ A B, fun u g => rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := LinearMap.finrank_range_add_finrank_ker φ.flip
  have h3 := finrank_range_flip φ
  have hL : (LinearMap.ker φ).map A.subtype = LK := by
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine (hLK _).mpr ⟨y.2, fun g hg => ?_⟩
      have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨g, hg⟩
      rw [hφ] at h
      exact h
    · intro hu
      obtain ⟨huA, hu'⟩ := (hLK u).mp hu
      refine ⟨⟨u, huA⟩, LinearMap.mem_ker.mpr (LinearMap.ext fun g => ?_), rfl⟩
      rw [hφ]
      exact hu' g g.2
  have hR : (LinearMap.ker φ.flip).map B.subtype = RK := by
    ext g
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine (hRK _).mpr ⟨y.2, fun u hu => ?_⟩
      have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨u, hu⟩
      rw [LinearMap.flip_apply, hφ] at h
      exact h
    · intro hg
      obtain ⟨hgB, hg'⟩ := (hRK g).mp hg
      refine ⟨⟨g, hgB⟩, LinearMap.mem_ker.mpr (LinearMap.ext fun u => ?_), rfl⟩
      rw [LinearMap.flip_apply, hφ]
      exact hg' u u.2
  rw [← hL, ← hR, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq]
  omega

end General

/-- Over an algebraically closed field, a pencil `α m₀ + β m₁` of linear maps inducing maps
`E / E₀ → F / F₀` between quotients of the same positive dimension has a singular member. -/
lemma exists_singular_pencil [IsAlgClosed K] {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (E₀ : Submodule K E) (F₀ : Submodule K F) (m₀ m₁ : E →ₗ[K] F)
    (h₀ : E₀ ≤ F₀.comap m₀) (h₁ : E₀ ≤ F₀.comap m₁)
    (hdim : finrank K (E ⧸ E₀) = finrank K (F ⧸ F₀)) (hpos : 0 < finrank K (E ⧸ E₀)) :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ ∃ u : E, u ∉ E₀ ∧ α • m₀ u + β • m₁ u ∈ F₀ := by
  by_cases hinj : Function.Injective (E₀.mapQ F₀ m₁ h₁)
  · have hbij : Function.Bijective (E₀.mapQ F₀ m₁ h₁) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    obtain ⟨e, he⟩ : ∃ e : (E ⧸ E₀) ≃ₗ[K] (F ⧸ F₀), ∀ x, e x = E₀.mapQ F₀ m₁ h₁ x :=
      ⟨LinearEquiv.ofBijective _ hbij, fun x => rfl⟩
    have : Nontrivial (E ⧸ E₀) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ E₀.mapQ F₀ m₀ h₀)
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx0 : x ≠ 0 := hx.2
    have hx1 : e.symm (E₀.mapQ F₀ m₀ h₀ x) = μ • x := hx.apply_eq_smul
    have hx2 : E₀.mapQ F₀ m₀ h₀ x = μ • E₀.mapQ F₀ m₁ h₁ x := by
      have h := congrArg e hx1
      rw [LinearEquiv.apply_symm_apply, map_smul, he] at h
      exact h
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective E₀ x
    refine ⟨1, -μ, Or.inl one_ne_zero, u, fun hu => hx0 ((Submodule.Quotient.mk_eq_zero _).mpr hu),
      ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply] at hx2
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hx2]
    module
  · rw [← LinearMap.ker_eq_bot] at hinj
    obtain ⟨x, hxk, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinj
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective E₀ x
    refine ⟨0, 1, Or.inr one_ne_zero, u, fun hu => hx0 ((Submodule.Quotient.mk_eq_zero _).mpr hu),
      ?_⟩
    have h := LinearMap.mem_ker.mp hxk
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h
    simpa using h

end PNTF.HilbertMiddle
