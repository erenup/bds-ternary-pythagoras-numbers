import PNTF.RealAlgebraic.LocalSection
import PNTF.RealAlgebraic.DimUnionClosure

/-!
# Operations on semialgebraic sets and maps

Bookkeeping lemmas used by the proofs of semialgebraic choice, of the dimension of
`closure S \ S` and of smooth charts:

* preimages of semialgebraic sets under linear maps and reindexings of coordinates;
* `appendLM f g`: the linear map `v ↦ Fin.append (f v) (g v)`;
* maps semialgebraic on a set: restriction (`IsSemialgebraicOn.mono`), images
  (`IsSemialgebraicOn.isSemialgebraic_image`), composition (`IsSemialgebraicOn.comp`), linear and
  polynomial maps, and `x ↦ (x, h x)` (`IsSemialgebraicOn.graphMap`).

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open MvPolynomial Set
open scoped ContDiff

namespace PNTF.Semialgebraic

variable {n m p : ℕ}

lemma append_comp_castAdd {α : Type*} (x : Fin n → α) (y : Fin m → α) :
    Fin.append x y ∘ Fin.castAdd m = x :=
  funext fun i => Fin.append_left x y i

lemma append_comp_natAdd {α : Type*} (x : Fin n → α) (y : Fin m → α) :
    Fin.append x y ∘ Fin.natAdd n = y :=
  funext fun i => Fin.append_right x y i

lemma append_castAdd_natAdd' {α : Type*} (w : Fin (n + m) → α) :
    Fin.append (w ∘ Fin.castAdd m) (w ∘ Fin.natAdd n) = w := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

/-- Preimages of semialgebraic sets under linear maps are semialgebraic. -/
lemma IsSemialgebraic.preimage_linearMap {k : ℕ} {S : Set (Fin k → ℝ)} (hS : IsSemialgebraic S)
    (π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) : IsSemialgebraic (π ⁻¹' S) := by
  obtain ⟨F, hF⟩ := exists_polyMap_eq_linearMap π
  rw [hF]
  exact hS.preimage_polyMap F

/-- Preimages under a reindexing of the coordinates are semialgebraic. -/
lemma IsSemialgebraic.preimage_reindex {k : ℕ} {S : Set (Fin k → ℝ)} (hS : IsSemialgebraic S)
    (e : Fin k → Fin n) : IsSemialgebraic ((fun w : Fin n → ℝ => w ∘ e) ⁻¹' S) :=
  hS.preimage_linearMap (LinearMap.funLeft ℝ ℝ e)

/-- The linear map `v ↦ Fin.append (f v) (g v)`. -/
def appendLM {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : ℕ} (f : V →ₗ[ℝ] (Fin a → ℝ))
    (g : V →ₗ[ℝ] (Fin b → ℝ)) : V →ₗ[ℝ] (Fin (a + b) → ℝ) where
  toFun v := Fin.append (f v) (g v)
  map_add' v w := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' c v := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

@[simp]
lemma appendLM_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : ℕ}
    (f : V →ₗ[ℝ] (Fin a → ℝ)) (g : V →ₗ[ℝ] (Fin b → ℝ)) (v : V) :
    appendLM f g v = Fin.append (f v) (g v) := rfl

/-- The coordinate projections of `ℝⁿ⁺ᵐ`. -/
abbrev fstLM (n m : ℕ) : (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd m)

abbrev sndLM (n m : ℕ) : (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.natAdd n)

@[simp]
lemma fstLM_append (x : Fin n → ℝ) (y : Fin m → ℝ) : fstLM n m (Fin.append x y) = x :=
  append_comp_castAdd x y

@[simp]
lemma sndLM_append (x : Fin n → ℝ) (y : Fin m → ℝ) : sndLM n m (Fin.append x y) = y :=
  append_comp_natAdd x y

/-- The graph of `f` over `X`, as a subset of `ℝⁿ⁺ᵐ`. -/
abbrev graphSet (f : (Fin n → ℝ) → (Fin m → ℝ)) (X : Set (Fin n → ℝ)) : Set (Fin (n + m) → ℝ) :=
  (fun z : (Fin n → ℝ) × (Fin m → ℝ) => Fin.append z.1 z.2) ''
    {z : (Fin n → ℝ) × (Fin m → ℝ) | z.1 ∈ X ∧ z.2 = f z.1}

lemma mem_graphSet {f : (Fin n → ℝ) → (Fin m → ℝ)} {X : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    {y : Fin m → ℝ} : Fin.append x y ∈ graphSet f X ↔ x ∈ X ∧ y = f x :=
  cs_mem_image_append

lemma mem_graphSet' {f : (Fin n → ℝ) → (Fin m → ℝ)} {X : Set (Fin n → ℝ)}
    {w : Fin (n + m) → ℝ} :
    w ∈ graphSet f X ↔ fstLM n m w ∈ X ∧ sndLM n m w = f (fstLM n m w) := by
  conv_lhs => rw [← append_castAdd_natAdd' w]
  exact mem_graphSet

lemma IsSemialgebraicOn.isSemialgebraic_graphSet {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {X : Set (Fin n → ℝ)} (hf : IsSemialgebraicOn f X) : IsSemialgebraic (graphSet f X) := hf

/-- The domain of a map semialgebraic on `X` is semialgebraic. -/
lemma IsSemialgebraicOn.isSemialgebraic_dom {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {X : Set (Fin n → ℝ)} (hf : IsSemialgebraicOn f X) : IsSemialgebraic X := by
  have h := IsSemialgebraic.image_linearMap hf.isSemialgebraic_graphSet (fstLM n m)
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨Fin.append x (f x), mem_graphSet.2 ⟨hx, rfl⟩, fstLM_append _ _⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_graphSet'.1 hw).1

/-- Images of maps semialgebraic on `X` are semialgebraic. -/
lemma IsSemialgebraicOn.isSemialgebraic_image {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {X : Set (Fin n → ℝ)} (hf : IsSemialgebraicOn f X) : IsSemialgebraic (f '' X) := by
  have h := IsSemialgebraic.image_linearMap hf.isSemialgebraic_graphSet (sndLM n m)
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Fin.append x (f x), mem_graphSet.2 ⟨hx, rfl⟩, sndLM_append _ _⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := mem_graphSet'.1 hw
    exact ⟨_, h1, h2.symm⟩

/-- Restriction of a semialgebraic map to a semialgebraic subset. -/
lemma IsSemialgebraicOn.mono {f : (Fin n → ℝ) → (Fin m → ℝ)} {X Y : Set (Fin n → ℝ)}
    (hf : IsSemialgebraicOn f X) (hY : IsSemialgebraic Y) (hYX : Y ⊆ X) :
    IsSemialgebraicOn f Y := by
  have h := hf.isSemialgebraic_graphSet.inter (hY.preimage_linearMap (fstLM n m))
  show IsSemialgebraic (graphSet f Y)
  convert h using 1
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_graphSet']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hYX h1, h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩
    exact ⟨h1, h2⟩

/-- Polynomial maps are semialgebraic on semialgebraic sets. -/
lemma IsSemialgebraicOn.of_linearMap {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    (π : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) : IsSemialgebraicOn π X := by
  obtain ⟨F, hF⟩ := exists_polyMap_eq_linearMap π
  rw [hF]
  exact isSemialgebraicOn_polyMap hX F

/-- Composition of semialgebraic maps. -/
lemma IsSemialgebraicOn.comp {f : (Fin n → ℝ) → (Fin m → ℝ)} {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {X : Set (Fin n → ℝ)} {Y : Set (Fin m → ℝ)} (hg : IsSemialgebraicOn g Y)
    (hf : IsSemialgebraicOn f X) (hXY : MapsTo f X Y) : IsSemialgebraicOn (g ∘ f) X := by
  -- coordinates of `ℝ^((n + p) + m)`: `x`, `z`, then `y`
  let e₁ : Fin (n + m) → Fin ((n + p) + m) :=
    Fin.append (fun i => Fin.castAdd m (Fin.castAdd p i)) (Fin.natAdd (n + p))
  let e₂ : Fin (m + p) → Fin ((n + p) + m) :=
    Fin.append (Fin.natAdd (n + p)) (fun j => Fin.castAdd m (Fin.natAdd n j))
  have h₁ : ∀ (x : Fin n → ℝ) (z : Fin p → ℝ) (y : Fin m → ℝ),
      Fin.append (Fin.append x z) y ∘ e₁ = Fin.append x y := by
    intro x z y
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [e₁]
  have h₂ : ∀ (x : Fin n → ℝ) (z : Fin p → ℝ) (y : Fin m → ℝ),
      Fin.append (Fin.append x z) y ∘ e₂ = Fin.append y z := by
    intro x z y
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [e₂]
  have hT : IsSemialgebraic
      ((fun w : Fin ((n + p) + m) → ℝ => w ∘ e₁) ⁻¹' graphSet f X ∩
        (fun w : Fin ((n + p) + m) → ℝ => w ∘ e₂) ⁻¹' graphSet g Y) :=
    (hf.isSemialgebraic_graphSet.preimage_reindex e₁).inter
      (hg.isSemialgebraic_graphSet.preimage_reindex e₂)
  have h := sat_exists hT
  show IsSemialgebraic (graphSet (g ∘ f) X)
  convert h using 1
  ext w
  obtain ⟨x, z, rfl⟩ : ∃ x z, w = Fin.append x z := ⟨_, _, (append_castAdd_natAdd' w).symm⟩
  simp only [mem_graphSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, h₁, h₂,
    Function.comp_apply]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨f x, ⟨hx, rfl⟩, hXY hx, rfl⟩
  · rintro ⟨y, ⟨hx, rfl⟩, -, rfl⟩
    exact ⟨hx, rfl⟩

/-- `x ↦ (x, h x)` is semialgebraic on `X` if `h` is. -/
lemma IsSemialgebraicOn.graphMap {h : (Fin n → ℝ) → (Fin m → ℝ)} {X : Set (Fin n → ℝ)}
    (hh : IsSemialgebraicOn h X) : IsSemialgebraicOn (fun x => Fin.append x (h x)) X := by
  let A : (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin (n + (n + m)) → ℝ) :=
    appendLM (fstLM n m) LinearMap.id
  have himg := IsSemialgebraic.image_linearMap hh.isSemialgebraic_graphSet A
  show IsSemialgebraic (graphSet (fun x => Fin.append x (h x)) X)
  convert himg using 1
  ext w
  obtain ⟨x, z, rfl⟩ : ∃ x z, w = Fin.append x z := ⟨_, _, (append_castAdd_natAdd' w).symm⟩
  rw [mem_graphSet]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨Fin.append x (h x), mem_graphSet.2 ⟨hx, rfl⟩, by simp [A]⟩
  · rintro ⟨u, hu, hAu⟩
    obtain ⟨x', y, rfl⟩ : ∃ x' y, u = Fin.append x' y := ⟨_, _, (append_castAdd_natAdd' u).symm⟩
    obtain ⟨hx', rfl⟩ := mem_graphSet.1 hu
    have h' : Fin.append x' (Fin.append x' (h x')) = Fin.append x z := by
      rw [← hAu]
      simp [A]
    obtain ⟨rfl, rfl⟩ := cs_append_inj h'
    exact ⟨hx', rfl⟩

/-- **Smooth semialgebraic local sections** (`exists_smooth_local_section` with the section also
semialgebraic on the ball). -/
theorem exists_smooth_local_section_sa {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (F : Fin m → MvPolynomial (Fin n) ℝ) (h : (interior (polyMap F '' S)).Nonempty) :
    ∃ (v₀ : Fin m → ℝ) (ε : ℝ) (s : (Fin m → ℝ) → (Fin n → ℝ)), 0 < ε ∧
      ContDiffOn ℝ ∞ s (sqBall v₀ ε) ∧ IsSemialgebraicOn s (sqBall v₀ ε) ∧
      ∀ v ∈ sqBall v₀ ε, s v ∈ S ∧ polyMap F (s v) = v := by
  obtain ⟨K, hKS, hKs, hKc, hKi⟩ := exists_compact_interior_image hS F h
  set U := interior (polyMap F '' K) with hU
  have hUs : IsSemialgebraic U := (hKs.image_polyMap F).interior
  set R := {z : (Fin m → ℝ) × (Fin n → ℝ) | z.2 ∈ K ∧ polyMap F z.2 = z.1} with hR
  have hRs : IsSemialgebraicRel R := isSemialgebraicRel_graph_polyMap F hKs
  have hfib : ∀ v ∈ U, IsCompact {u | (v, u) ∈ R} := by
    intro v _
    have h' : {u | (v, u) ∈ R} = K ∩ polyMap F ⁻¹' {v} := by
      ext u
      simp [hR]
    rw [h']
    exact hKc.inter_right (isClosed_singleton.preimage (contDiff_polyMap F).continuous)
  have hne : ∀ v ∈ U, ∃ u, (v, u) ∈ R := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := interior_subset hv
    exact ⟨u, hu, rfl⟩
  obtain ⟨s, hs, hsR⟩ := exists_section_of_compact_fibers hUs hRs hfib hne
  obtain ⟨v₀, ε, hε, hεU, hsm⟩ := exists_sqBall_contDiffOn isOpen_interior hKi hs
  refine ⟨v₀, ε, s, hε, hsm, hs.mono (isSemialgebraic_sqBall v₀ ε) hεU, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hsR v (hεU hv)
  exact ⟨hKS h1, h2⟩

end PNTF.Semialgebraic
