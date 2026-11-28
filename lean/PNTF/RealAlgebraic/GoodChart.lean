import PNTF.RealAlgebraic.OneSided
import PNTF.RealAlgebraic.GraphChart
import PNTF.RealAlgebraic.GenericSmooth

/-!
# A smooth chart of the boundary of the image of a proper polynomial map, with a smooth section

Let `Φ = polyMap F : ℝ^N → ℝ^(k+1)` be a proper polynomial map with image `K`, and suppose that the
main boundary `M = ∂(int K)` meets an open set `O`. Then (`exists_good_chart`) there are a box
`W ⊆ O` avoiding the closure of the thin part `K \ closure (int K)`, in which `M` is the graph of a
smooth function over a ball `U ⊆ ℝ^k`, and a smooth map `s : U → ℝ^N` with `Φ ∘ s` the graph
parametrization, such that the differential of `Φ` has rank exactly `k` at every point of the fibres
over `M ∩ W`.

The proof only uses the projection theorem (Tarski–Seidenberg), through:

* `exists_graphChart`: a smooth graph chart of `M`;
* `exists_notMem_closure_of_disjoint_graph`: the thin part does not accumulate on a whole graph;
* `exists_surjective_fderiv_of_compact_fibers`: the critical values of rank `< k` do not contain a
  whole graph (Sard);
* `exists_section_of_compact_fibers` and `exists_sqBall_contDiffOn`: a section, smooth on a ball.

FORMALIZATION NOTE: not a statement of the paper; it makes the selection of a generic boundary
point in §2.1 explicit, replacing semialgebraic dimension theory and Nash stratification.
-/

noncomputable section

open MvPolynomial Set
open scoped ContDiff

namespace PNTF.Semialgebraic

/-- Removing the `j`-th coordinate, as a continuous linear map. -/
def removeNthL {k : ℕ} (j : Fin (k + 1)) : (Fin (k + 1) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j.succAbove i)

@[simp] lemma removeNthL_apply {k : ℕ} (j : Fin (k + 1)) (y : Fin (k + 1) → ℝ) :
    removeNthL j y = j.removeNth y := by
  ext i
  simp [removeNthL, Fin.removeNth]

/-- If `L ∘ A` is onto `ℝ^k`, the rank of `A` is at least `k`. -/
lemma le_finrank_range_of_comp_surjective {k N : ℕ}
    (L : (Fin (k + 1) → ℝ) →L[ℝ] (Fin k → ℝ)) (A : (Fin N → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))
    (h : Function.Surjective (L.comp A)) :
    k ≤ Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
  have h1 : LinearMap.range (L.toLinearMap.comp A.toLinearMap) = ⊤ :=
    LinearMap.range_eq_top.mpr h
  rw [LinearMap.range_comp] at h1
  have h3 := Submodule.finrank_map_le L.toLinearMap (LinearMap.range A.toLinearMap)
  rw [h1, finrank_top, Module.finrank_fin_fun] at h3
  exact h3

/-- The parametrization of a graph chart only depends on its coordinate and height function. -/
lemma GraphChart.φ_congr {k : ℕ} {M : Set (Fin (k + 1) → ℝ)} {ch ch' : GraphChart k M}
    (hj : ch'.j = ch.j) (hγ : ch'.γ = ch.γ) : ch'.φ = ch.φ := by
  have key : ∀ (j j' : Fin (k + 1)) (γ γ' : (Fin k → ℝ) → ℝ), j = j' → γ = γ' →
      (fun x => (j.insertNth (γ x) x : Fin (k + 1) → ℝ)) = fun x => j'.insertNth (γ' x) x := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ hj hγ

/-- The relation `{(x, u) | u ∈ Z, Φ u ∈ B, Φ u lies over x}` is semialgebraic. -/
lemma isSemialgebraicRel_fibre {k N : ℕ} (F : Fin (k + 1) → MvPolynomial (Fin N) ℝ)
    (j : Fin (k + 1)) {Z : Set (Fin N → ℝ)} (hZ : IsSemialgebraic Z)
    {B : Set (Fin (k + 1) → ℝ)} (hB : IsSemialgebraic B) :
    IsSemialgebraicRel {z : (Fin k → ℝ) × (Fin N → ℝ) |
      z.2 ∈ Z ∧ j.removeNth (polyMap F z.2) = z.1 ∧ polyMap F z.2 ∈ B} := by
  -- coordinates of `ℝ^(k + N)`: `x`, then `u`
  let Pu : Fin N → MvPolynomial (Fin (k + N)) ℝ := fun i => X (Fin.natAdd k i)
  let PΦ : Fin (k + 1) → MvPolynomial (Fin (k + N)) ℝ := fun i => rename (Fin.natAdd k) (F i)
  have hu : ∀ (x : Fin k → ℝ) (u : Fin N → ℝ), polyMap Pu (Fin.append x u) = u := by
    intro x u
    funext i
    simp [polyMap, Pu]
  have hΦ : ∀ (x : Fin k → ℝ) (u : Fin N → ℝ), polyMap PΦ (Fin.append x u) = polyMap F u := by
    intro x u
    funext i
    have hc : (Fin.append x u ∘ Fin.natAdd k) = u := by
      funext i
      simp
    simp [polyMap, PΦ, eval_rename, hc]
  have hT : IsSemialgebraic ((polyMap Pu ⁻¹' Z) ∩
      (⋂ i : Fin k, {w : Fin (k + N) → ℝ |
        eval w (PΦ (j.succAbove i) - X (Fin.castAdd N i)) = 0}) ∩ (polyMap PΦ ⁻¹' B)) :=
    ((hZ.preimage_polyMap Pu).inter (sas_iInter_fin fun i => IsSemialgebraic.zeroSet _)).inter
      (hB.preimage_polyMap PΦ)
  have h := sat_rel_of (n := k) (m := N) hT
  convert h using 1
  ext ⟨x, u⟩
  have hΦi : ∀ i, eval (Fin.append x u) (PΦ i) = polyMap F u i := fun i => congrFun (hΦ x u) i
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, hu, hΦ,
    map_sub, eval_X, Fin.append_left, hΦi, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun i => congrFun h2 i⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, funext h2, h3⟩

/-- **A good boundary chart.** See the module docstring. -/
theorem exists_good_chart {N k : ℕ} (F : Fin (k + 1) → MvPolynomial (Fin N) ℝ)
    (hproper : IsProperMap (polyMap F))
    (D : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))
    (hD : ∀ u, HasFDerivAt (polyMap F) (D u) u)
    (hZs : IsSemialgebraic
      {u | Module.finrank ℝ (LinearMap.range (D u).toLinearMap) + 2 ≤ k + 1})
    (hZc : IsClosed {u | Module.finrank ℝ (LinearMap.range (D u).toLinearMap) + 2 ≤ k + 1})
    (hopen : ∀ u, Function.Surjective (D u) → polyMap F u ∈ interior (range (polyMap F)))
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsOpen O)
    (hne : (frontier (interior (range (polyMap F))) ∩ O).Nonempty) :
    ∃ (U : Set (Fin k → ℝ)) (W : Set (Fin (k + 1) → ℝ))
      (φ : (Fin k → ℝ) → (Fin (k + 1) → ℝ)) (ψ : (Fin (k + 1) → ℝ) → (Fin k → ℝ))
      (s : (Fin k → ℝ) → (Fin N → ℝ)),
      IsOpen U ∧ U.Nonempty ∧ IsOpen W ∧ W ⊆ O ∧
      Disjoint W (closure (range (polyMap F) \ closure (interior (range (polyMap F))))) ∧
      φ '' U = frontier (interior (range (polyMap F))) ∩ W ∧
      (∀ x ∈ U, ψ (φ x) = x) ∧
      ContDiffOn ℝ ∞ φ U ∧ ContDiff ℝ ∞ ψ ∧ ContDiffOn ℝ ∞ s U ∧
      (∀ x ∈ U, polyMap F (s x) = φ x) ∧
      (∀ x ∈ U, ∀ u, polyMap F u = φ x →
        Module.finrank ℝ (LinearMap.range (D u).toLinearMap) + 1 = k + 1) := by
  classical
  -- notation
  let Φ : (Fin N → ℝ) → (Fin (k + 1) → ℝ) := polyMap F
  let K : Set (Fin (k + 1) → ℝ) := range Φ
  let Ω : Set (Fin (k + 1) → ℝ) := interior K
  let M : Set (Fin (k + 1) → ℝ) := frontier Ω
  let T : Set (Fin (k + 1) → ℝ) := K \ closure Ω
  let Z : Set (Fin N → ℝ) :=
    {u | Module.finrank ℝ (LinearMap.range (D u).toLinearMap) + 2 ≤ k + 1}
  -- basic facts
  have hKc : IsClosed K := hproper.isClosedMap.isClosed_range
  have hKs : IsSemialgebraic K := isSemialgebraic_range_polyMap F
  have hΩs : IsSemialgebraic Ω := hKs.interior
  have hΩo : IsOpen Ω := isOpen_interior
  have hclΩK : closure Ω ⊆ K := closure_minimal interior_subset hKc
  have hreg : interior (closure Ω) = Ω :=
    subset_antisymm (interior_mono hclΩK) (interior_maximal subset_closure isOpen_interior)
  have hMs : IsSemialgebraic M := by
    have h : M = closure Ω ∩ Ωᶜ := by
      change frontier Ω = _
      rw [hΩo.frontier_eq, Set.sdiff_eq]
    rw [h]
    exact hΩs.closure.inter hΩs.compl
  have hMK : M ⊆ K := fun y hy => hclΩK (frontier_subset_closure hy)
  have hMΩ : ∀ y ∈ M, y ∉ Ω := by
    intro y hy
    have : y ∈ closure Ω \ Ω := by
      rw [← hΩo.frontier_eq]
      exact hy
    exact this.2
  -- the two polynomials
  obtain ⟨PM, hPM0, hPM⟩ := hΩs.exists_frontier_subset_zeroSet
  obtain ⟨PT, hPT0, hPT⟩ := hKs.exists_frontier_subset_zeroSet
  have hTfr : T ⊆ frontier K := by
    rintro y ⟨hyK, hycl⟩
    rw [hKc.frontier_eq]
    exact ⟨hyK, fun hyi => hycl (subset_closure hyi)⟩
  -- Step 1: a graph chart of `M` inside `O`
  obtain ⟨ch₁, hch₁⟩ := exists_graphChart hΩo hreg hO hne hPM0 (fun y hy => hPM hy.1)
  -- Step 2: avoid the closure of the thin part
  obtain ⟨x₂, hx₂, hx₂T⟩ := exists_notMem_closure_of_disjoint_graph ch₁.j ch₁.isOpen_U
    ⟨ch₁.c, ch₁.c_mem_U⟩ ch₁.continuousOn_γ hPT0 (E := T) (fun y hy => hPT (hTfr hy))
    (by
      intro y hy hyU heq
      have hyI : y ch₁.j ∈ Ioo ch₁.a ch₁.b := by
        rw [heq]
        exact ch₁.mem_Ioo _ hyU
      have hyM : y ∈ M := (ch₁.mem_iff y hyU hyI).mpr heq
      exact hy.2 (frontier_subset_closure hyM))
  obtain ⟨ch₂, hj₂, hγ₂, -, hU₂, hbox₂T, hbox₂⟩ :=
    ch₁.exists_restrict hx₂ isClosed_closure.isOpen_compl hx₂T
  -- Step 3: avoid the critical values of rank `< k`
  let C : Set (Fin (k + 1) → ℝ) := Φ '' Z
  have hCc : IsClosed C := hproper.isClosedMap _ hZc
  have hex : ∃ x₃ ∈ ch₂.U, ch₂.φ x₃ ∉ C := by
    by_contra hcon
    push Not at hcon
    let R : Set ((Fin k → ℝ) × (Fin N → ℝ)) :=
      {z | z.2 ∈ Z ∧ ch₂.j.removeNth (polyMap F z.2) = z.1 ∧ polyMap F z.2 ∈ M ∩ ch₂.box}
    have hR : IsSemialgebraicRel R :=
      isSemialgebraicRel_fibre F ch₂.j hZs (hMs.inter ch₂.isSemialgebraic_box)
    have hfibeq : ∀ x ∈ ch₂.U, {u | (x, u) ∈ R} = Z ∩ Φ ⁻¹' {ch₂.φ x} := by
      intro x hx
      ext u
      constructor
      · rintro ⟨hZu, hrem, hMu, hbu⟩
        refine ⟨hZu, ?_⟩
        change polyMap F u = ch₂.φ x
        have := (ch₂.mem_iff_eq_φ hbu).mp hMu
        rw [this, hrem]
      · rintro ⟨hZu, hΦu⟩
        have hΦu' : polyMap F u = ch₂.φ x := hΦu
        refine ⟨hZu, ?_, ?_, ?_⟩
        · change ch₂.j.removeNth (polyMap F u) = x
          rw [hΦu', ch₂.removeNth_φ]
        · change polyMap F u ∈ M
          rw [hΦu']
          exact ch₂.φ_mem hx
        · change polyMap F u ∈ ch₂.box
          rw [hΦu']
          exact ch₂.φ_mem_box hx
    have hKR : ∀ x ∈ ch₂.U, IsCompact {u | (x, u) ∈ R} := by
      intro x hx
      rw [hfibeq x hx]
      exact (hproper.isCompact_preimage isCompact_singleton).inter_left hZc
    have hfib : ∀ x ∈ ch₂.U, ∃ u, (x, u) ∈ R := by
      intro x hx
      obtain ⟨u, hu, hΦu⟩ := hcon x hx
      have : u ∈ {u | (x, u) ∈ R} := by
        rw [hfibeq x hx]
        exact ⟨hu, hΦu⟩
      exact ⟨u, this⟩
    have hΨd : Differentiable ℝ (fun u => removeNthL ch₂.j (polyMap F u)) := fun u =>
      ((removeNthL ch₂.j).hasFDerivAt.comp u (hD u)).differentiableAt
    obtain ⟨x, -, u, hu, hsurj⟩ := exists_surjective_fderiv_of_compact_fibers ch₂.isOpen_U
      ⟨ch₂.c, ch₂.c_mem_U⟩ ch₂.isSemialgebraic_U hR hKR hfib hΨd
      (fun x u h => by rw [removeNthL_apply]; exact h.2.1)
    have hder : fderiv ℝ (fun u => removeNthL ch₂.j (polyMap F u)) u =
        (removeNthL ch₂.j).comp (D u) :=
      ((removeNthL ch₂.j).hasFDerivAt.comp u (hD u)).fderiv
    rw [hder] at hsurj
    have h1 := le_finrank_range_of_comp_surjective _ _ hsurj
    have h2 : Module.finrank ℝ (LinearMap.range (D u).toLinearMap) + 2 ≤ k + 1 := hu.1
    omega
  obtain ⟨x₃, hx₃, hx₃C⟩ := hex
  obtain ⟨ch₃, hj₃, hγ₃, -, hU₃, hbox₃C, hbox₃⟩ :=
    ch₂.exists_restrict hx₃ hCc.isOpen_compl hx₃C
  -- Step 4: a section over the chart, smooth on a ball
  let R' : Set ((Fin k → ℝ) × (Fin N → ℝ)) :=
    {z | z.2 ∈ (univ : Set (Fin N → ℝ)) ∧ ch₃.j.removeNth (polyMap F z.2) = z.1 ∧
      polyMap F z.2 ∈ M ∩ ch₃.box}
  have hR' : IsSemialgebraicRel R' :=
    isSemialgebraicRel_fibre F ch₃.j isSemialgebraic_univ (hMs.inter ch₃.isSemialgebraic_box)
  have hfibeq' : ∀ x ∈ ch₃.U, {u | (x, u) ∈ R'} = Φ ⁻¹' {ch₃.φ x} := by
    intro x hx
    ext u
    constructor
    · rintro ⟨-, hrem, hMu, hbu⟩
      change polyMap F u = ch₃.φ x
      have := (ch₃.mem_iff_eq_φ hbu).mp hMu
      rw [this, hrem]
    · intro hΦu
      have hΦu' : polyMap F u = ch₃.φ x := hΦu
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · change ch₃.j.removeNth (polyMap F u) = x
        rw [hΦu', ch₃.removeNth_φ]
      · change polyMap F u ∈ M
        rw [hΦu']
        exact ch₃.φ_mem hx
      · change polyMap F u ∈ ch₃.box
        rw [hΦu']
        exact ch₃.φ_mem_box hx
  have hKR' : ∀ x ∈ ch₃.U, IsCompact {u | (x, u) ∈ R'} := by
    intro x hx
    rw [hfibeq' x hx]
    exact hproper.isCompact_preimage isCompact_singleton
  have hfib' : ∀ x ∈ ch₃.U, ∃ u, (x, u) ∈ R' := by
    intro x hx
    obtain ⟨u, hu⟩ := hMK (ch₃.φ_mem hx)
    have : u ∈ {u | (x, u) ∈ R'} := by
      rw [hfibeq' x hx]
      exact hu
    exact ⟨u, this⟩
  obtain ⟨s, hs, hsec⟩ :=
    exists_section_of_compact_fibers ch₃.isSemialgebraic_U hR' hKR' hfib'
  obtain ⟨x₄, ε, hε, hball, hsmooth⟩ :=
    exists_sqBall_contDiffOn ch₃.isOpen_U ⟨ch₃.c, ch₃.c_mem_U⟩ hs
  obtain ⟨ch₄, hj₄, hγ₄, hc₄, hr₄, hbox₄⟩ := ch₃.exists_restrict_ball hε hball
  have hU₄eq : ch₄.U = sqBall x₄ ε := by
    change sqBall ch₄.c ch₄.r = _
    rw [hc₄, hr₄]
  have hU₄ : ch₄.U ⊆ ch₃.U := hU₄eq ▸ hball
  have hφ₄ : ch₄.φ = ch₃.φ := GraphChart.φ_congr hj₄ hγ₄
  -- assemble
  refine ⟨ch₄.U, ch₄.box, ch₄.φ, removeNthL ch₄.j, s, ch₄.isOpen_U, ⟨ch₄.c, ch₄.c_mem_U⟩,
    ch₄.isOpen_box, ?_, ?_, ch₄.image_φ, ?_, ch₄.contDiffOn_φ, (removeNthL ch₄.j).contDiff, ?_,
    ?_, ?_⟩
  · exact fun y hy => hch₁ (hbox₂ (hbox₃ (hbox₄ hy)))
  · exact Set.disjoint_left.mpr fun y hy hyT => hbox₂T (hbox₃ (hbox₄ hy)) hyT
  · intro x _
    rw [removeNthL_apply, ch₄.removeNth_φ]
  · rw [hU₄eq]
    exact hsmooth
  · intro x hx
    have hx₃' : x ∈ ch₃.U := hU₄ hx
    have hmem : s x ∈ {u | (x, u) ∈ R'} := hsec x hx₃'
    rw [hfibeq' x hx₃'] at hmem
    rw [hφ₄]
    exact hmem
  · intro x hx u hu
    have hφx : ch₄.φ x ∈ ch₄.box := ch₄.φ_mem_box hx
    have hnotC : polyMap F u ∉ C := by
      rw [hu]
      exact hbox₃C (hbox₄ hφx)
    have hnotZ : u ∉ Z := fun hZu => hnotC ⟨u, hZu, rfl⟩
    have hge : ¬ (Module.finrank ℝ (LinearMap.range (D u).toLinearMap) + 2 ≤ k + 1) := hnotZ
    have hle : Module.finrank ℝ (LinearMap.range (D u).toLinearMap) ≤ k + 1 := by
      have := Submodule.finrank_le (LinearMap.range (D u).toLinearMap)
      rwa [Module.finrank_fin_fun] at this
    have hne' : Module.finrank ℝ (LinearMap.range (D u).toLinearMap) ≠ k + 1 := by
      intro heq
      have htop : LinearMap.range (D u).toLinearMap = ⊤ :=
        Submodule.eq_top_of_finrank_eq (heq.trans (Module.finrank_fin_fun ℝ).symm)
      have hsurj : Function.Surjective (D u) := LinearMap.range_eq_top.mp htop
      have hint := hopen u hsurj
      rw [hu] at hint
      exact hMΩ _ (ch₄.φ_mem hx) hint
    omega

end PNTF.Semialgebraic
