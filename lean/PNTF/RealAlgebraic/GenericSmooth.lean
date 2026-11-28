import PNTF.RealAlgebraic.ZeroSets
import PNTF.RealAlgebraic.CompactSection
import PNTF.RealAlgebraic.GenericSmooth.Scalar

/-!
# Generic smoothness of semialgebraic maps on open sets

A map which is semialgebraic on a nonempty open set `U ⊆ ℝ^q` is smooth on some polynomial ball
inside `U`: each coordinate function satisfies a polynomial equation `R(x, f x) = 0`; choosing `R`
of minimal degree in the value variable makes `∂R/∂t (x, f x) ≠ 0` on a dense open subset; `f` has
a point of continuity there (Baire), and near it `f` is the implicit function of `R`.

As a consequence, a polynomial (or just differentiable) map `Ψ` admitting a semialgebraic family of
compact nonempty fibres over an open set has a point of that family where its differential is
surjective (a form of Sard's theorem sufficient for the proof of Theorem 1.1).

The scalar case and the implicit function lemma are in the helper files
`PNTF/RealAlgebraic/GenericSmooth/Scalar.lean` and `PNTF/RealAlgebraic/GenericSmooth/Implicit.lean`.

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open Set MvPolynomial
open scoped ContDiff Topology

namespace PNTF.Semialgebraic

/-- Helper: the graph of a coordinate of a map which is semialgebraic on `U` is semialgebraic
(projection theorem). -/
lemma gs_coord_graph {q N : ℕ} {U : Set (Fin q → ℝ)} {s : (Fin q → ℝ) → (Fin N → ℝ)}
    (hs : IsSemialgebraicOn s U) (j : Fin N) :
    IsSemialgebraic (gsGraph (fun x => s x j) U) := by
  have hs' : IsSemialgebraic ((fun z : (Fin q → ℝ) × (Fin N → ℝ) => Fin.append z.1 z.2) ''
      {z : (Fin q → ℝ) × (Fin N → ℝ) | z.1 ∈ U ∧ z.2 = s z.1}) := hs
  -- coordinates of `ℝ^((q + 1) + N)`: `w = (x, t)`, then `y`
  set F : Fin (q + N) → MvPolynomial (Fin ((q + 1) + N)) ℝ :=
    Fin.append (fun i : Fin q => X (Fin.castAdd N (Fin.castAdd 1 i)))
      (fun k : Fin N => X (Fin.natAdd (q + 1) k)) with hF
  set p : MvPolynomial (Fin ((q + 1) + N)) ℝ :=
    X (Fin.natAdd (q + 1) j) - X (Fin.castAdd N (gsV q)) with hp
  have hT : IsSemialgebraic (polyMap F ⁻¹' ((fun z : (Fin q → ℝ) × (Fin N → ℝ) =>
      Fin.append z.1 z.2) '' {z : (Fin q → ℝ) × (Fin N → ℝ) | z.1 ∈ U ∧ z.2 = s z.1}) ∩
      {u | eval u p = 0}) := (hs'.preimage_polyMap F).inter (.zeroSet p)
  have hF' : ∀ (w : Fin (q + 1) → ℝ) (y : Fin N → ℝ),
      polyMap F (Fin.append w y) = Fin.append (gsInit w) y := by
    intro w y
    funext k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simp [polyMap, hF, gsInit]
    · simp [polyMap, hF]
  have hp' : ∀ (w : Fin (q + 1) → ℝ) (y : Fin N → ℝ),
      eval (Fin.append w y) p = y j - w (gsV q) := by
    intro w y
    simp [hp]
  convert sat_exists hT using 1
  ext w
  constructor
  · rintro ⟨hw, hval⟩
    have hval' : w (gsV q) = s (gsInit w) j := hval
    refine ⟨s (gsInit w), ?_, ?_⟩
    · change polyMap F (Fin.append w (s (gsInit w))) ∈
        (fun z : (Fin q → ℝ) × (Fin N → ℝ) => Fin.append z.1 z.2) ''
          {z : (Fin q → ℝ) × (Fin N → ℝ) | z.1 ∈ U ∧ z.2 = s z.1}
      rw [hF']
      exact cs_mem_image_append.2 ⟨hw, rfl⟩
    · show eval (Fin.append w (s (gsInit w))) p = 0
      rw [hp', hval', sub_self]
  · rintro ⟨y, hy1, hy2⟩
    have hy1' : polyMap F (Fin.append w y) ∈ (fun z : (Fin q → ℝ) × (Fin N → ℝ) =>
        Fin.append z.1 z.2) '' {z : (Fin q → ℝ) × (Fin N → ℝ) | z.1 ∈ U ∧ z.2 = s z.1} := hy1
    have hy2' : eval (Fin.append w y) p = 0 := hy2
    rw [hF'] at hy1'
    rw [hp'] at hy2'
    obtain ⟨hwU, hys⟩ := cs_mem_image_append.1 hy1'
    have hwU' : gsInit w ∈ U := hwU
    have hys' : y = s (gsInit w) := hys
    refine ⟨hwU', ?_⟩
    show w (gsV q) = s (gsInit w) j
    rw [← hys']
    linarith

/-- **Generic smoothness.** A map semialgebraic on a nonempty open set is smooth on a ball. -/
theorem exists_sqBall_contDiffOn {q N : ℕ} {U : Set (Fin q → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) {s : (Fin q → ℝ) → (Fin N → ℝ)} (hs : IsSemialgebraicOn s U) :
    ∃ (x₀ : Fin q → ℝ) (ε : ℝ), 0 < ε ∧ sqBall x₀ ε ⊆ U ∧ ContDiffOn ℝ ∞ s (sqBall x₀ ε) := by
  have key : ∀ l : List (Fin N), ∃ (x₀ : Fin q → ℝ) (ε : ℝ), 0 < ε ∧ sqBall x₀ ε ⊆ U ∧
      ∀ j ∈ l, ContDiffOn ℝ ∞ (fun x => s x j) (sqBall x₀ ε) := by
    intro l
    induction l with
    | nil =>
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨r, hr, hrU⟩ := exists_sqBall_subset hU hx₀
      exact ⟨x₀, r, hr, hrU, fun j hj => absurd hj List.not_mem_nil⟩
    | cons j l ih =>
      obtain ⟨x₀, ε, hε, hεU, hl⟩ := ih
      have hΓ : IsSemialgebraic (gsGraph (fun x => s x j) (sqBall x₀ ε)) :=
        gsGraph_inter (gs_coord_graph hs j) (isSemialgebraic_sqBall x₀ ε) hεU
      obtain ⟨x₁, ε₁, hε₁, hsub, hsm⟩ := gs_exists_sqBall_contDiffOn_scalar
        (isOpen_sqBall x₀ ε) ⟨x₀, mem_sqBall_self hε⟩ hΓ
      refine ⟨x₁, ε₁, hε₁, hsub.trans hεU, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with hij | hi
      · rw [hij]
        exact hsm
      · exact (hl i hi).mono hsub
  obtain ⟨x₀, ε, hε, hεU, hl⟩ := key (List.finRange N)
  exact ⟨x₀, ε, hε, hεU, contDiffOn_pi.2 (fun j => hl j (List.mem_finRange j))⟩

/-- **A Sard-type statement.** If the fibres over a nonempty open semialgebraic set `U` of a
semialgebraic relation `R ⊆ U × ℝ^N` are compact and nonempty and `Ψ u = x` for `(x, u) ∈ R`, then
the differential of `Ψ` is surjective at some point of `R`. -/
theorem exists_surjective_fderiv_of_compact_fibers {k N : ℕ} {U : Set (Fin k → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (hUs : IsSemialgebraic U)
    {R : Set ((Fin k → ℝ) × (Fin N → ℝ))} (hR : IsSemialgebraicRel R)
    (hK : ∀ x ∈ U, IsCompact {u | (x, u) ∈ R}) (hfib : ∀ x ∈ U, ∃ u, (x, u) ∈ R)
    {Ψ : (Fin N → ℝ) → (Fin k → ℝ)} (hΨ : Differentiable ℝ Ψ)
    (hRΨ : ∀ x u, (x, u) ∈ R → Ψ u = x) :
    ∃ x ∈ U, ∃ u, (x, u) ∈ R ∧ Function.Surjective (fderiv ℝ Ψ u) := by
  obtain ⟨s, hs, hsR⟩ := exists_section_of_compact_fibers hUs hR hK hfib
  obtain ⟨x₀, ε, hε, hεU, hsm⟩ := exists_sqBall_contDiffOn hU hne hs
  have hx₀ : x₀ ∈ sqBall x₀ ε := mem_sqBall_self hε
  have hnhds : sqBall x₀ ε ∈ 𝓝 x₀ := (isOpen_sqBall x₀ ε).mem_nhds hx₀
  have hsd : DifferentiableAt ℝ s x₀ := (hsm.contDiffAt hnhds).differentiableAt (by simp)
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (s x₀)) (s x₀) := (hΨ (s x₀)).hasFDerivAt
  have hcomp : HasFDerivAt (Ψ ∘ s) ((fderiv ℝ Ψ (s x₀)).comp (fderiv ℝ s x₀)) x₀ :=
    hΨd.comp x₀ hsd.hasFDerivAt
  have heq : (Ψ ∘ s) =ᶠ[𝓝 x₀] id := by
    filter_upwards [hnhds] with x hx
    exact hRΨ x (s x) (hsR x (hεU hx))
  have hid : HasFDerivAt (id : (Fin k → ℝ) → (Fin k → ℝ))
      ((fderiv ℝ Ψ (s x₀)).comp (fderiv ℝ s x₀)) x₀ := hcomp.congr_of_eventuallyEq heq.symm
  have hcl : (fderiv ℝ Ψ (s x₀)).comp (fderiv ℝ s x₀) = ContinuousLinearMap.id ℝ (Fin k → ℝ) :=
    hid.unique (hasFDerivAt_id x₀)
  refine ⟨x₀, hεU hx₀, s x₀, hsR x₀ (hεU hx₀), fun y => ⟨fderiv ℝ s x₀ y, ?_⟩⟩
  exact DFunLike.congr_fun hcl y

end PNTF.Semialgebraic
