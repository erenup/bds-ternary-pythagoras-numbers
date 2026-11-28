import PNTF.RealAlgebraic.LocalSection
import PNTF.RealAlgebraic.InjectiveRank
import PNTF.RealAlgebraic.DimUnionClosure

/-!
# Semialgebraic maps do not increase dimension

Let `f` be semialgebraic on a semialgebraic set `X ⊆ ℝⁿ`, and let `π : ℝᵐ → ℝᵏ` be linear with
`π (f X)` having interior points. The set `Γ = {(x, π (f x)) | x ∈ X} ⊆ ℝⁿ⁺ᵏ` is semialgebraic and
its projection to `ℝᵏ` has interior points, so it has a smooth section `v ↦ (σ v, v)` over a ball
(`exists_smooth_local_section`). The map `σ` is smooth and injective (its values determine the
section), so its differential is injective at some point (`exists_injective_fderiv_of_injOn`); a
left inverse `L` of this differential makes `L ∘ σ` a local diffeomorphism there, so `L (X)` has
interior points and `dim X ≥ k` (`dim_image_le_of_isSemialgebraic`).

FORMALIZATION NOTE: not statements of the paper. This is the proof of `dim_image_le` of
`PNTF/RealAlgebraic/Dimension.lean` ([BCR, Thm. 2.8.8]).
-/

noncomputable section

open MvPolynomial Set Filter
open scoped ContDiff Topology

namespace PNTF.Semialgebraic

variable {n m : ℕ}

/-- To bound `dim S` from above, it suffices to test the linear maps sending `S` onto a set with
interior points. -/
lemma dim_le_of_forall {S : Set (Fin n → ℝ)} {d : WithBot ℕ}
    (h : ∀ (k : ℕ) (π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)), (interior (π '' S)).Nonempty →
      (k : WithBot ℕ) ≤ d) :
    dim S ≤ d := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sad_dim_empty]
    exact bot_le
  obtain ⟨π₀, hπ₀⟩ := sad_zero_mem hne
  have h0 := h 0 π₀ hπ₀
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe d =>
    rw [sad_dim_of_ne_empty hne.ne_empty]
    exact WithBot.coe_le_coe.mpr (csSup_le ⟨0, π₀, hπ₀⟩ fun k ⟨π, hπ⟩ =>
      WithBot.coe_le_coe.mp (h k π hπ))

/-- The linear map `(x, y) ↦ (x, π y)` on `ℝⁿ⁺ᵐ`. -/
def diGraphMap {k : ℕ} (π : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin (n + k) → ℝ) where
  toFun w := Fin.append (fun i => w (Fin.castAdd m i)) (π fun j => w (Fin.natAdd n j))
  map_add' w w' := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp
    · simp only [Fin.append_right, Pi.add_apply]
      exact congrFun (map_add π (fun j => w (Fin.natAdd n j)) (fun j => w' (Fin.natAdd n j))) b
  map_smul' c w := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact congrFun (map_smul π c (fun j => w (Fin.natAdd n j))) b

lemma diGraphMap_append {k : ℕ} (π : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (x : Fin n → ℝ)
    (y : Fin m → ℝ) : diGraphMap π (Fin.append x y) = Fin.append x (π y) := by
  simp [diGraphMap]

/-- The graph of `π ∘ f` over `X` is semialgebraic. -/
lemma isSemialgebraic_graph_comp {k : ℕ} {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : IsSemialgebraicOn f X) (π : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    IsSemialgebraic ((fun x => Fin.append x (π (f x))) '' X) := by
  have h := IsSemialgebraic.image_linearMap hf (diGraphMap π)
  convert h using 1
  ext w
  simp only [mem_image, Prod.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, f x, ⟨hx, rfl⟩, rfl⟩, diGraphMap_append π x (f x)⟩
  · rintro ⟨_, ⟨x, y, ⟨hx, hy⟩, rfl⟩, rfl⟩
    change y = f x at hy
    subst hy
    exact ⟨x, hx, (diGraphMap_append π x (f x)).symm⟩

/-- **Semialgebraic maps do not increase dimension.** -/
theorem dim_image_le_of_isSemialgebraic {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (_hX : IsSemialgebraic X) (hf : IsSemialgebraicOn f X) : dim (f '' X) ≤ dim X := by
  refine dim_le_of_forall fun k π hπ => ?_
  set Γ := (fun x => Fin.append x (π (f x))) '' X with hΓdef
  have hΓ : IsSemialgebraic Γ := isSemialgebraic_graph_comp hf π
  let ρ₁ : (Fin (n + k) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd k)
  let ρ₂ : (Fin (n + k) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.natAdd n)
  have hρ₁ : ∀ x y, ρ₁ (Fin.append x y) = x := fun x y => by
    funext i
    simp [ρ₁, LinearMap.funLeft_apply]
  have hρ₂ : ∀ x y, ρ₂ (Fin.append x y) = y := fun x y => by
    funext i
    simp [ρ₂, LinearMap.funLeft_apply]
  have hρΓ : ρ₂ '' Γ = π '' (f '' X) := by
    rw [hΓdef, image_image, image_image]
    simp only [hρ₂]
  obtain ⟨F, hF⟩ := exists_polyMap_eq_linearMap ρ₂
  obtain ⟨v₀, ε, s, hε, hsm, hs⟩ := exists_smooth_local_section hΓ F
    (by rw [← hF, hρΓ]; exact hπ)
  set B := sqBall v₀ ε with hBdef
  have hBo : IsOpen B := isOpen_sqBall v₀ ε
  set σ : (Fin k → ℝ) → (Fin n → ℝ) := fun v => ρ₁ (s v) with hσdef
  have hσsm : ContDiffOn ℝ 1 σ B :=
    ((LinearMap.toContinuousLinearMap ρ₁).contDiff.comp_contDiffOn hsm).of_le (by simp)
  have hσX : ∀ v ∈ B, σ v ∈ X ∧ s v = Fin.append (σ v) (π (f (σ v))) := by
    intro v hv
    obtain ⟨x, hx, hxs⟩ := (hs v hv).1
    have hσx : σ v = x := by
      simp only [hσdef, ← hxs, hρ₁]
    rw [hσx]
    exact ⟨hx, hxs.symm⟩
  have hρ₂s : ∀ v ∈ B, ρ₂ (s v) = v := by
    intro v hv
    rw [hF]
    exact (hs v hv).2
  have hinj : InjOn σ B := by
    intro v hv v' hv' h
    have hsv : s v = s v' := by
      rw [(hσX v hv).2, (hσX v' hv').2, h]
    rw [← hρ₂s v hv, ← hρ₂s v' hv', hsv]
  obtain ⟨y₀, hy₀, hinjD⟩ :=
    exists_injective_fderiv_of_injOn hBo ⟨v₀, mem_sqBall_self hε⟩ hσsm hinj
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ σ y₀).toLinearMap
    (LinearMap.ker_eq_bot.mpr hinjD)
  let LL : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap L
  have hσc : ContDiffAt ℝ 1 σ y₀ := hσsm.contDiffAt (hBo.mem_nhds hy₀)
  have hσd : HasFDerivAt σ (fderiv ℝ σ y₀) y₀ := (hσc.differentiableAt one_ne_zero).hasFDerivAt
  have hstrict : HasStrictFDerivAt (fun v => LL (σ v))
      ((ContinuousLinearEquiv.refl ℝ (Fin k → ℝ) : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) :
        (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) y₀ := by
    have h := (LL.contDiff.contDiffAt.comp y₀ hσc).hasStrictFDerivAt
      (LL.hasFDerivAt.comp y₀ hσd) one_ne_zero
    refine h.congr_fderiv ?_
    ext1 w
    exact LinearMap.congr_fun hL w
  have hmem : (fun v => LL (σ v)) '' B ∈ 𝓝 (LL (σ y₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (hBo.mem_nhds hy₀)
  have hsub : (fun v => LL (σ v)) '' B ⊆ L '' X := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨σ v, (hσX v hv).1, rfl⟩
  exact le_dim_of_interior_image L ⟨_, interior_mono hsub (mem_interior_iff_mem_nhds.mpr hmem)⟩

end PNTF.Semialgebraic
