import PNTF.Semialgebraic

/-!
# Sign-determined functions

A function `f` on `ℝⁿ` is *sign-determined* if there is a finite set `G` of polynomials such that
`f x` only depends on the signs of the elements of `G` at `x`. A subset of `ℝⁿ` is semialgebraic if
and only if its membership predicate is sign-determined
(`IsSemialgebraic.signDetermined`, `SignDetermined.isSemialgebraic`).

This is the bookkeeping device of the proof of the Tarski–Seidenberg theorem in
`PNTF/RealAlgebraic/QE/Projection.lean`.
-/

noncomputable section

open MvPolynomial

namespace PNTF.Semialgebraic

variable {n : ℕ}

/-- `x` and `x'` give the same sign to every polynomial of `G`. -/
def SameSigns (G : Finset (MvPolynomial (Fin n) ℝ)) (x x' : Fin n → ℝ) : Prop :=
  ∀ g ∈ G, SignType.sign (eval x g) = SignType.sign (eval x' g)

lemma SameSigns.mono {G G' : Finset (MvPolynomial (Fin n) ℝ)} {x x' : Fin n → ℝ}
    (h : G ⊆ G') (hs : SameSigns G' x x') : SameSigns G x x' := fun g hg => hs g (h hg)

/-- A function on `ℝⁿ` is *sign-determined* if its value at `x` only depends on the signs at `x`
of finitely many polynomials. -/
def SignDetermined {α : Type*} (f : (Fin n → ℝ) → α) : Prop :=
  ∃ G : Finset (MvPolynomial (Fin n) ℝ), ∀ x x', SameSigns G x x' → f x = f x'

namespace SignDetermined

variable {α β γ : Type*}

lemma const (a : α) : SignDetermined (fun _ : Fin n → ℝ => a) := ⟨∅, fun _ _ _ => rfl⟩

lemma of_imp {f : (Fin n → ℝ) → α} {g : (Fin n → ℝ) → β} (hf : SignDetermined f)
    (h : ∀ x x', f x = f x' → g x = g x') : SignDetermined g := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun x x' hs => h x x' (hG x x' hs)⟩

lemma comp {f : (Fin n → ℝ) → α} (hf : SignDetermined f) (g : α → β) :
    SignDetermined (fun x => g (f x)) :=
  hf.of_imp fun _ _ h => congrArg g h

lemma congr {f g : (Fin n → ℝ) → α} (hf : SignDetermined f) (h : ∀ x, g x = f x) :
    SignDetermined g := by
  have : g = f := funext h
  rw [this]; exact hf

lemma prodMk {f : (Fin n → ℝ) → α} {g : (Fin n → ℝ) → β} (hf : SignDetermined f)
    (hg : SignDetermined g) : SignDetermined (fun x => (f x, g x)) := by
  classical
  obtain ⟨G₁, h₁⟩ := hf
  obtain ⟨G₂, h₂⟩ := hg
  refine ⟨G₁ ∪ G₂, fun x x' hs => ?_⟩
  show (f x, g x) = (f x', g x')
  rw [h₁ x x' (hs.mono Finset.subset_union_left), h₂ x x' (hs.mono Finset.subset_union_right)]

lemma map₂ (φ : α → β → γ) {f : (Fin n → ℝ) → α} {g : (Fin n → ℝ) → β} (hf : SignDetermined f)
    (hg : SignDetermined g) : SignDetermined (fun x => φ (f x) (g x)) :=
  (hf.prodMk hg).comp (fun p => φ p.1 p.2)

/-- Definition by cases along a sign-determined condition. -/
lemma of_cases {c : (Fin n → ℝ) → Prop} (hc : SignDetermined c) {f g₁ g₂ : (Fin n → ℝ) → α}
    (h₁ : SignDetermined g₁) (h₂ : SignDetermined g₂) (e₁ : ∀ x, c x → f x = g₁ x)
    (e₂ : ∀ x, ¬ c x → f x = g₂ x) : SignDetermined f := by
  refine (hc.prodMk (h₁.prodMk h₂)).of_imp fun x x' h => ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨hc', hg₁, hg₂⟩ := h
  by_cases hx : c x
  · rw [e₁ x hx, e₁ x' (hc'.mp hx), hg₁]
  · rw [e₂ x hx, e₂ x' (fun h => hx (hc'.mpr h)), hg₂]

lemma and {p q : (Fin n → ℝ) → Prop} (hp : SignDetermined p) (hq : SignDetermined q) :
    SignDetermined (fun x => p x ∧ q x) := hp.map₂ And hq

lemma or {p q : (Fin n → ℝ) → Prop} (hp : SignDetermined p) (hq : SignDetermined q) :
    SignDetermined (fun x => p x ∨ q x) := hp.map₂ Or hq

lemma not {p : (Fin n → ℝ) → Prop} (hp : SignDetermined p) :
    SignDetermined (fun x => ¬ p x) := hp.comp Not

lemma forall_mem_list (l : List β) {p : β → (Fin n → ℝ) → Prop}
    (h : ∀ b ∈ l, SignDetermined (p b)) : SignDetermined (fun x => ∀ b ∈ l, p b x) := by
  induction l with
  | nil => exact (const True).congr fun x => by simp
  | cons a l ih =>
    refine ((h a List.mem_cons_self).and
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))).congr fun x => ?_
    simp

end SignDetermined

lemma signDetermined_sign_eval (g : MvPolynomial (Fin n) ℝ) :
    SignDetermined (fun x : Fin n → ℝ => SignType.sign (eval x g)) :=
  ⟨{g}, fun _ _ hs => hs g (Finset.mem_singleton_self g)⟩

/-- Membership in a semialgebraic set is sign-determined. -/
theorem IsSemialgebraic.signDetermined {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    SignDetermined (fun x => x ∈ S) := by
  induction hS with
  | zeroSet p =>
    exact ((signDetermined_sign_eval p).comp (· = 0)).congr fun x => by
      simp [sign_eq_zero_iff]
  | posSet p =>
    exact ((signDetermined_sign_eval p).comp (· = 1)).congr fun x => by
      simp [sign_eq_one_iff]
  | compl _ ih => exact ih.not.congr fun x => rfl
  | inter _ _ ih1 ih2 => exact (ih1.and ih2).congr fun x => rfl

lemma isSemialgebraic_empty : IsSemialgebraic (∅ : Set (Fin n → ℝ)) := by
  simpa using (isSemialgebraic_univ (n := n)).compl

lemma isSemialgebraic_iUnion_of_finite {ι : Type*} [Finite ι] {A : ι → Set (Fin n → ℝ)}
    (h : ∀ i, IsSemialgebraic (A i)) : IsSemialgebraic (⋃ i, A i) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ t : Finset ι, IsSemialgebraic (⋃ i ∈ t, A i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using isSemialgebraic_empty
    | insert a t _ ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact (h a).union ih
  simpa using key Finset.univ

lemma isSemialgebraic_iInter_of_finite {ι : Type*} [Finite ι] {A : ι → Set (Fin n → ℝ)}
    (h : ∀ i, IsSemialgebraic (A i)) : IsSemialgebraic (⋂ i, A i) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ t : Finset ι, IsSemialgebraic (⋂ i ∈ t, A i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using isSemialgebraic_univ
    | insert a t _ ih =>
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
      exact (h a).inter ih
  simpa using key Finset.univ

lemma isSemialgebraic_sign_eq (g : MvPolynomial (Fin n) ℝ) (s : SignType) :
    IsSemialgebraic {x : Fin n → ℝ | SignType.sign (eval x g) = s} := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = -1 ∨ s = 1 := by cases s <;> decide
  · convert IsSemialgebraic.zeroSet g using 1
    ext x; simp [sign_eq_zero_iff]
  · convert IsSemialgebraic.posSet (-g) using 1
    ext x; simp [sign_eq_neg_one_iff]
  · convert IsSemialgebraic.posSet g using 1
    ext x; simp [sign_eq_one_iff]

/-- A set saturated for `SameSigns G` is the union of the sign classes it contains. -/
lemma eq_iUnion_signClass {G : Finset (MvPolynomial (Fin n) ℝ)} {S : Set (Fin n → ℝ)}
    (hS : ∀ x x', SameSigns G x x' → (x ∈ S) = (x' ∈ S)) :
    S = ⋃ σ : {σ : ↥G → SignType // ∃ z ∈ S, ∀ g : ↥G, SignType.sign (eval z g.1) = σ g},
      {x | ∀ g : ↥G, SignType.sign (eval x g.1) = σ.1 g} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hx
    exact ⟨⟨fun g => SignType.sign (eval x g.1), x, hx, fun g => rfl⟩, fun g => rfl⟩
  · rintro ⟨⟨σ, z, hz, hzσ⟩, hx⟩
    have hxz : SameSigns G x z := fun g hg => by rw [hx ⟨g, hg⟩, hzσ ⟨g, hg⟩]
    rw [hS x z hxz]; exact hz

/-- A set whose membership predicate is sign-determined is semialgebraic. -/
theorem SignDetermined.isSemialgebraic {S : Set (Fin n → ℝ)}
    (hS : SignDetermined (fun x => x ∈ S)) : IsSemialgebraic S := by
  obtain ⟨G, hG⟩ := hS
  rw [eq_iUnion_signClass hG]
  refine isSemialgebraic_iUnion_of_finite fun σ => ?_
  have : {x : Fin n → ℝ | ∀ g : ↥G, SignType.sign (eval x g.1) = σ.1 g} =
      ⋂ g : ↥G, {x | SignType.sign (eval x g.1) = σ.1 g} := by
    ext x; simp
  rw [this]
  exact isSemialgebraic_iInter_of_finite fun g => isSemialgebraic_sign_eq _ _

theorem isSemialgebraic_iff_signDetermined {S : Set (Fin n → ℝ)} :
    IsSemialgebraic S ↔ SignDetermined (fun x => x ∈ S) :=
  ⟨IsSemialgebraic.signDetermined, SignDetermined.isSemialgebraic⟩

end PNTF.Semialgebraic
