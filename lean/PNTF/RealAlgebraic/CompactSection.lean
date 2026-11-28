import PNTF.SemialgebraicTS

/-!
# Semialgebraic sections of relations with compact fibres

A semialgebraic relation with nonempty compact fibres over a semialgebraic set has a semialgebraic
section: minimize the coordinates of the fibre one at a time (extreme value theorem); each
minimization keeps the graph semialgebraic by the projection theorem.

FORMALIZATION NOTE: not a statement of the paper. This is the case of semialgebraic choice used in
the proof of Theorem 1.1.
-/

noncomputable section

open Set MvPolynomial

namespace PNTF.Semialgebraic

variable {n m : ℕ}

/-! ### Helpers: fibres and coordinatewise minimization -/

/-- Helper: `Fin.append` is injective in both arguments. -/
lemma cs_append_inj {x x' : Fin n → ℝ} {y y' : Fin m → ℝ}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' := by
  constructor
  · funext k
    have := congrFun h (Fin.castAdd m k)
    simpa using this
  · funext j
    have := congrFun h (Fin.natAdd n j)
    simpa using this

/-- Helper: membership in the image of a relation under `Fin.append`. -/
lemma cs_mem_image_append {R : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x : Fin n → ℝ}
    {y : Fin m → ℝ} :
    Fin.append x y ∈ (fun z : (Fin n → ℝ) × (Fin m → ℝ) => Fin.append z.1 z.2) '' R ↔
      (x, y) ∈ R := by
  constructor
  · rintro ⟨⟨x', y'⟩, hz, hxy⟩
    have hxy' : Fin.append x' y' = Fin.append x y := hxy
    obtain ⟨h1, h2⟩ := cs_append_inj hxy'
    rw [← h1, ← h2]
    exact hz
  · intro h
    exact ⟨(x, y), h, rfl⟩

/-- Helper: the fibre over `x` of a subset of `ℝⁿ⁺ᵐ`. -/
def csFib (A : Set (Fin (n + m) → ℝ)) (x : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {y | Fin.append x y ∈ A}

/-- Helper: the points of `A` whose `i`-th fibre coordinate is minimal in their fibre. -/
def csMin (A : Set (Fin (n + m) → ℝ)) (i : Fin m) : Set (Fin (n + m) → ℝ) :=
  {w | w ∈ A ∧ ∀ z : Fin m → ℝ, Fin.append (fun k => w (Fin.castAdd m k)) z ∈ A →
    w (Fin.natAdd n i) ≤ z i}

/-- Helper: minimizing a fibre coordinate keeps the set semialgebraic (projection theorem). -/
lemma csMin_semialgebraic {A : Set (Fin (n + m) → ℝ)} (hA : IsSemialgebraic A) (i : Fin m) :
    IsSemialgebraic (csMin A i) := by
  -- coordinates of `ℝ^((n + m) + m)`: `w = (x, y)`, then `z`
  set G : Fin (n + m) → MvPolynomial (Fin ((n + m) + m)) ℝ :=
    Fin.append (fun k : Fin n => X (Fin.castAdd m (Fin.castAdd m k)))
      (fun j : Fin m => X (Fin.natAdd (n + m) j)) with hG
  set p : MvPolynomial (Fin ((n + m) + m)) ℝ :=
    X (Fin.castAdd m (Fin.natAdd n i)) - X (Fin.natAdd (n + m) i) with hp
  have hT : IsSemialgebraic (polyMap G ⁻¹' A ∩ {u | 0 < eval u p}) :=
    (hA.preimage_polyMap G).inter (.posSet p)
  have hG' : ∀ (w : Fin (n + m) → ℝ) (z : Fin m → ℝ),
      polyMap G (Fin.append w z) = Fin.append (fun k => w (Fin.castAdd m k)) z := by
    intro w z
    funext k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simp [polyMap, hG]
    · simp [polyMap, hG]
  have hp' : ∀ (w : Fin (n + m) → ℝ) (z : Fin m → ℝ),
      eval (Fin.append w z) p = w (Fin.natAdd n i) - z i := by
    intro w z
    simp [hp]
  convert hA.inter (sat_exists hT).compl using 1
  ext w
  constructor
  · rintro ⟨hw, hmin⟩
    refine ⟨hw, ?_⟩
    rintro ⟨z, hz1, hz2⟩
    have hz1' : polyMap G (Fin.append w z) ∈ A := hz1
    have hz2' : 0 < eval (Fin.append w z) p := hz2
    rw [hG'] at hz1'
    rw [hp'] at hz2'
    have := hmin z hz1'
    linarith
  · rintro ⟨hw, hmin⟩
    refine ⟨hw, fun z hz => ?_⟩
    by_contra hlt
    apply hmin
    refine ⟨z, ?_, ?_⟩
    · show polyMap G (Fin.append w z) ∈ A
      rw [hG']
      exact hz
    · show 0 < eval (Fin.append w z) p
      rw [hp']
      linarith [not_le.1 hlt]

/-- Helper: the fibre of `csMin A i` over `x`. -/
lemma mem_csFib_csMin {A : Set (Fin (n + m) → ℝ)} {i : Fin m} {x : Fin n → ℝ}
    {y : Fin m → ℝ} :
    y ∈ csFib (csMin A i) x ↔ y ∈ csFib A x ∧ ∀ z ∈ csFib A x, y i ≤ z i := by
  have h1 : (fun k => Fin.append x y (Fin.castAdd m k)) = x := by
    funext k
    simp
  have h2 : Fin.append x y (Fin.natAdd n i) = y i := Fin.append_right x y i
  constructor
  · intro h
    have h' : Fin.append x y ∈ A ∧ ∀ z : Fin m → ℝ,
        Fin.append (fun k => Fin.append x y (Fin.castAdd m k)) z ∈ A →
          Fin.append x y (Fin.natAdd n i) ≤ z i := h
    rw [h1, h2] at h'
    exact ⟨h'.1, fun z hz => h'.2 z hz⟩
  · intro h
    have h' : Fin.append x y ∈ A ∧ ∀ z : Fin m → ℝ,
        Fin.append (fun k => Fin.append x y (Fin.castAdd m k)) z ∈ A →
          Fin.append x y (Fin.natAdd n i) ≤ z i := by
      rw [h1, h2]
      exact ⟨h.1, fun z hz => h.2 z hz⟩
    exact h'

/-- Helper: minimizing a coordinate on a nonempty compact fibre gives a nonempty compact fibre. -/
lemma csFib_csMin_compact {A : Set (Fin (n + m) → ℝ)} (i : Fin m) {x : Fin n → ℝ}
    (hc : IsCompact (csFib A x)) (hne : (csFib A x).Nonempty) :
    IsCompact (csFib (csMin A i) x) ∧ (csFib (csMin A i) x).Nonempty := by
  obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne
    (f := fun y : Fin m → ℝ => y i) (continuous_apply i).continuousOn
  have hmin' : ∀ z ∈ csFib A x, y₀ i ≤ z i := fun z hz => isMinOn_iff.1 hmin z hz
  have heq : csFib (csMin A i) x = csFib A x ∩ {y | y i ≤ y₀ i} := by
    ext y
    rw [mem_csFib_csMin]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, h y₀ hy₀⟩
    · rintro ⟨hy, h⟩
      have h' : y i ≤ y₀ i := h
      exact ⟨hy, fun z hz => le_trans h' (hmin' z hz)⟩
  refine ⟨?_, y₀, mem_csFib_csMin.2 ⟨hy₀, hmin'⟩⟩
  rw [heq]
  exact hc.inter_right (isClosed_le (continuous_apply i) continuous_const)

/-- Helper: minimizing the coordinates of a list one after the other. -/
lemma cs_exists_refine (l : List (Fin m)) : ∀ A : Set (Fin (n + m) → ℝ), IsSemialgebraic A →
    ∃ B : Set (Fin (n + m) → ℝ), IsSemialgebraic B ∧ B ⊆ A ∧
      (∀ x, IsCompact (csFib A x) → (csFib A x).Nonempty →
        IsCompact (csFib B x) ∧ (csFib B x).Nonempty) ∧
      (∀ x, ∀ y ∈ csFib B x, ∀ y' ∈ csFib B x, ∀ i ∈ l, y i = y' i) := by
  induction l with
  | nil =>
    intro A hA
    exact ⟨A, hA, subset_rfl, fun x hc hne => ⟨hc, hne⟩,
      fun x y _ y' _ i hi => absurd hi List.not_mem_nil⟩
  | cons i l ih =>
    intro A hA
    obtain ⟨B, hB, hBA, hBc, hBl⟩ := ih (csMin A i) (csMin_semialgebraic hA i)
    refine ⟨B, hB, fun w hw => (hBA hw).1, fun x hc hne => ?_, fun x y hy y' hy' j hj => ?_⟩
    · obtain ⟨hc', hne'⟩ := csFib_csMin_compact i hc hne
      exact hBc x hc' hne'
    · rcases List.mem_cons.1 hj with hji | hj
      · have hy1 : Fin.append x y ∈ B := hy
        have hy1' : Fin.append x y' ∈ B := hy'
        have h1 : y ∈ csFib (csMin A i) x := hBA hy1
        have h2 : y' ∈ csFib (csMin A i) x := hBA hy1'
        rw [mem_csFib_csMin] at h1 h2
        rw [hji]
        exact le_antisymm (h1.2 y' h2.1) (h2.2 y h1.1)
      · exact hBl x y hy y' hy' j hj

/-! ### The section -/

/-- **Semialgebraic choice for compact fibres.** -/
theorem exists_section_of_compact_fibers {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    {R : Set ((Fin n → ℝ) × (Fin m → ℝ))} (hR : IsSemialgebraicRel R)
    (hK : ∀ x ∈ X, IsCompact {y | (x, y) ∈ R}) (hne : ∀ x ∈ X, ∃ y, (x, y) ∈ R) :
    ∃ s : (Fin n → ℝ) → (Fin m → ℝ), IsSemialgebraicOn s X ∧ ∀ x ∈ X, (x, s x) ∈ R := by
  have hA : IsSemialgebraic
      ((fun z : (Fin n → ℝ) × (Fin m → ℝ) => Fin.append z.1 z.2) '' R) := hR
  have hfib : ∀ x : Fin n → ℝ,
      csFib ((fun z : (Fin n → ℝ) × (Fin m → ℝ) => Fin.append z.1 z.2) '' R) x =
        {y | (x, y) ∈ R} := by
    intro x
    ext y
    exact cs_mem_image_append
  obtain ⟨B, hB, hBA, hBc, hBl⟩ := cs_exists_refine (List.finRange m) _ hA
  have hBne : ∀ x ∈ X, (csFib B x).Nonempty := by
    intro x hx
    refine (hBc x ?_ ?_).2
    · rw [hfib]
      exact hK x hx
    · rw [hfib]
      exact hne x hx
  have hch : ∀ x : Fin n → ℝ, ∃ y : Fin m → ℝ, x ∈ X → Fin.append x y ∈ B := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨y, hy⟩ := hBne x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose s hsB using hch
  have huniq : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ), Fin.append x y ∈ B →
      ∀ y' : Fin m → ℝ, Fin.append x y' ∈ B → y = y' := by
    intro x y hy y' hy'
    funext i
    exact hBl x y hy y' hy' i (List.mem_finRange i)
  refine ⟨s, ?_, fun x hx => cs_mem_image_append.1 (hBA (hsB x hx))⟩
  unfold IsSemialgebraicOn IsSemialgebraicRel
  have hL := hX.preimage_polyMap (fun k : Fin n =>
    (MvPolynomial.X (Fin.castAdd m k) : MvPolynomial (Fin (n + m)) ℝ))
  have hLw : ∀ w : Fin (n + m) → ℝ, polyMap (fun k : Fin n =>
      (MvPolynomial.X (Fin.castAdd m k) : MvPolynomial (Fin (n + m)) ℝ)) w =
      fun k => w (Fin.castAdd m k) := fun w => by funext k; simp [polyMap]
  convert hL.inter hB using 1
  ext w
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp only at hx hy
    subst hy
    refine ⟨?_, hsB x hx⟩
    simp only [Set.mem_preimage, hLw, Fin.append_left]
    exact hx
  · rintro ⟨h1, h2⟩
    have hx : (fun k => w (Fin.castAdd m k)) ∈ X := by
      simpa only [Set.mem_preimage, hLw] using h1
    have hw : Fin.append (fun k => w (Fin.castAdd m k)) (fun j => w (Fin.natAdd n j)) = w :=
      Fin.append_castAdd_natAdd
    refine ⟨(fun k => w (Fin.castAdd m k), fun j => w (Fin.natAdd n j)), ⟨hx, ?_⟩, hw⟩
    show (fun j => w (Fin.natAdd n j)) = s (fun k => w (Fin.castAdd m k))
    apply huniq (fun k => w (Fin.castAdd m k))
    · rw [hw]
      exact h2
    · exact hsB _ hx

end PNTF.Semialgebraic
