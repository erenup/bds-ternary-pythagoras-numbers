import PNTF.RealAlgebraic.SAOps

/-!
# Semialgebraic choice

* Every semialgebraic set is the projection of a closed semialgebraic set
  (`IsSemialgebraic.isClosedProj`): `{q ≠ 0}` is the projection of `{q t = 1}`, `{q > 0}` that of
  `{q t² = 1}`, and the class is closed under finite unions and intersections; one proves the
  statement for a set and its complement simultaneously.
* **Semialgebraic choice** (`exists_isSemialgebraicOn_section_of_rel`): lift the relation to a
  relation with closed fibres, keep in each fibre its points of minimal norm (a compact nonempty
  set), and apply the compact-fibre case `exists_section_of_compact_fibers`.

FORMALIZATION NOTE: not statements of the paper. This is the proof of
`exists_isSemialgebraicOn_section` (`PNTF/RealAlgebraic/Choice.lean`).
-/

noncomputable section

open MvPolynomial Set

namespace PNTF.Semialgebraic

variable {n m : ℕ}

/-- `S` is the projection of a closed semialgebraic set. -/
def IsClosedProj (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (C : Set (Fin (n + k) → ℝ)), IsSemialgebraic C ∧ IsClosed C ∧
    S = {x | ∃ t : Fin k → ℝ, Fin.append x t ∈ C}

lemma continuous_append_right {k : ℕ} (x : Fin n → ℝ) :
    Continuous fun t : Fin k → ℝ => Fin.append x t := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact continuous_const
  · simp only [Fin.append_right]
    exact continuous_apply b

lemma continuous_comp_reindex {k : ℕ} (e : Fin k → Fin n) :
    Continuous fun w : Fin n → ℝ => w ∘ e :=
  (LinearMap.funLeft ℝ ℝ e).continuous_of_finiteDimensional

/-- Zero sets of polynomials in `x` and one extra variable. -/
lemma IsClosedProj.of_zeroSet (P : MvPolynomial (Fin (n + 1)) ℝ) :
    IsClosedProj {x : Fin n → ℝ | ∃ t : Fin 1 → ℝ, eval (Fin.append x t) P = 0} :=
  ⟨1, {w | eval w P = 0}, .zeroSet P, isClosed_eq (contDiff_eval P).continuous continuous_const,
    rfl⟩

lemma eval_append_rename (x : Fin n → ℝ) (t : Fin 1 → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval (Fin.append x t) (rename (Fin.castAdd 1) p) = eval x p := by
  rw [eval_rename, append_comp_castAdd]

lemma eval_append_last (x : Fin n → ℝ) (t : Fin 1 → ℝ) :
    eval (Fin.append x t) (X (Fin.natAdd n 0) : MvPolynomial (Fin (n + 1)) ℝ) = t 0 := by
  rw [eval_X, Fin.append_right]

lemma IsClosedProj.inter {S T : Set (Fin n → ℝ)} (hS : IsClosedProj S) (hT : IsClosedProj T) :
    IsClosedProj (S ∩ T) := by
  obtain ⟨k, C, hCs, hCc, rfl⟩ := hS
  obtain ⟨l, D, hDs, hDc, rfl⟩ := hT
  let eC : Fin (n + k) → Fin (n + (k + l)) :=
    Fin.append (Fin.castAdd (k + l)) (fun j => Fin.natAdd n (Fin.castAdd l j))
  let eD : Fin (n + l) → Fin (n + (k + l)) :=
    Fin.append (Fin.castAdd (k + l)) (fun j => Fin.natAdd n (Fin.natAdd k j))
  have hC : ∀ (x : Fin n → ℝ) (v : Fin (k + l) → ℝ),
      Fin.append x v ∘ eC = Fin.append x (v ∘ Fin.castAdd l) := by
    intro x v
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [eC]
  have hD : ∀ (x : Fin n → ℝ) (v : Fin (k + l) → ℝ),
      Fin.append x v ∘ eD = Fin.append x (v ∘ Fin.natAdd k) := by
    intro x v
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [eD]
  refine ⟨k + l, (fun w => w ∘ eC) ⁻¹' C ∩ (fun w => w ∘ eD) ⁻¹' D,
    (hCs.preimage_reindex eC).inter (hDs.preimage_reindex eD),
    (hCc.preimage (continuous_comp_reindex eC)).inter (hDc.preimage (continuous_comp_reindex eD)),
    ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hC, hD]
  constructor
  · rintro ⟨⟨t, ht⟩, ⟨u, hu⟩⟩
    exact ⟨Fin.append t u, by rwa [append_comp_castAdd], by rwa [append_comp_natAdd]⟩
  · rintro ⟨v, h1, h2⟩
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

lemma IsClosedProj.union {S T : Set (Fin n → ℝ)} (hS : IsClosedProj S) (hT : IsClosedProj T) :
    IsClosedProj (S ∪ T) := by
  obtain ⟨k, C, hCs, hCc, rfl⟩ := hS
  obtain ⟨l, D, hDs, hDc, rfl⟩ := hT
  let eC : Fin (n + k) → Fin (n + (k + l)) :=
    Fin.append (Fin.castAdd (k + l)) (fun j => Fin.natAdd n (Fin.castAdd l j))
  let eD : Fin (n + l) → Fin (n + (k + l)) :=
    Fin.append (Fin.castAdd (k + l)) (fun j => Fin.natAdd n (Fin.natAdd k j))
  have hC : ∀ (x : Fin n → ℝ) (v : Fin (k + l) → ℝ),
      Fin.append x v ∘ eC = Fin.append x (v ∘ Fin.castAdd l) := by
    intro x v
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [eC]
  have hD : ∀ (x : Fin n → ℝ) (v : Fin (k + l) → ℝ),
      Fin.append x v ∘ eD = Fin.append x (v ∘ Fin.natAdd k) := by
    intro x v
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [eD]
  refine ⟨k + l, (fun w => w ∘ eC) ⁻¹' C ∪ (fun w => w ∘ eD) ⁻¹' D,
    (hCs.preimage_reindex eC).union (hDs.preimage_reindex eD),
    (hCc.preimage (continuous_comp_reindex eC)).union (hDc.preimage (continuous_comp_reindex eD)),
    ?_⟩
  ext x
  simp only [mem_union, mem_ofPred_eq, mem_preimage, hC, hD]
  constructor
  · rintro (⟨t, ht⟩ | ⟨u, hu⟩)
    · exact ⟨Fin.append t 0, Or.inl (by rwa [append_comp_castAdd])⟩
    · exact ⟨Fin.append 0 u, Or.inr (by rwa [append_comp_natAdd])⟩
  · rintro ⟨v, h | h⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩

/-- Semialgebraic sets and their complements are projections of closed semialgebraic sets. -/
lemma IsSemialgebraic.isClosedProj_and_compl {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsClosedProj S ∧ IsClosedProj Sᶜ := by
  induction hS with
  | zeroSet p =>
    constructor
    · convert IsClosedProj.of_zeroSet (rename (Fin.castAdd 1) p) using 1
      ext x
      simp only [mem_ofPred_eq, eval_append_rename]
      exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
    · convert IsClosedProj.of_zeroSet (rename (Fin.castAdd 1) p * X (Fin.natAdd n 0) - 1)
        using 1
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, map_sub, map_mul, eval_append_rename,
        eval_append_last, map_one, sub_eq_zero]
      constructor
      · intro h
        exact ⟨fun _ => (eval x p)⁻¹, mul_inv_cancel₀ h⟩
      · rintro ⟨t, ht⟩ h
        rw [h, zero_mul] at ht
        exact zero_ne_one ht
  | posSet p =>
    constructor
    · convert IsClosedProj.of_zeroSet
        (rename (Fin.castAdd 1) p * X (Fin.natAdd n 0) ^ 2 - 1) using 1
      ext x
      simp only [mem_ofPred_eq, map_sub, map_mul, map_pow, eval_append_rename,
        eval_append_last, map_one, sub_eq_zero]
      constructor
      · intro h
        refine ⟨fun _ => (Real.sqrt (eval x p))⁻¹, ?_⟩
        rw [inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']
      · rintro ⟨t, ht⟩
        by_contra hle
        push Not at hle
        have : eval x p * t 0 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
        linarith
    · refine ⟨1, {w | 0 < eval w (rename (Fin.castAdd 1) p)}ᶜ,
        (IsSemialgebraic.posSet _).compl, ?_, ?_⟩
      · have : {w : Fin (n + 1) → ℝ | 0 < eval w (rename (Fin.castAdd 1) p)}ᶜ =
            {w | eval w (rename (Fin.castAdd 1) p) ≤ 0} := by
          ext w
          simp
        rw [this]
        exact isClosed_le (contDiff_eval _).continuous continuous_const
      · ext x
        simp only [mem_compl_iff, mem_ofPred_eq, eval_append_rename]
        exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  | compl _ ih =>
    rw [compl_compl]
    exact ih.symm
  | inter _ _ ih1 ih2 =>
    rw [compl_inter]
    exact ⟨ih1.1.inter ih2.1, ih1.2.union ih2.2⟩

/-- **Every semialgebraic set is the projection of a closed semialgebraic set.** -/
theorem IsSemialgebraic.isClosedProj {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsClosedProj S :=
  hS.isClosedProj_and_compl.1

/-! ### Choice -/

/-- The squared Euclidean norm. -/
def sqNorm {k : ℕ} (u : Fin k → ℝ) : ℝ := ∑ i, u i ^ 2

lemma continuous_sqNorm {k : ℕ} : Continuous (sqNorm (k := k)) := by
  unfold sqNorm
  fun_prop

lemma norm_le_sqrt_sqNorm {k : ℕ} (u : Fin k → ℝ) : ‖u‖ ≤ Real.sqrt (sqNorm u) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => u i ^ 2) (fun j _ => sq_nonneg (u j))
    (Finset.mem_univ i)

/-- `sqNorm` as a polynomial. -/
lemma sqNorm_eq_eval {k : ℕ} (u : Fin k → ℝ) :
    sqNorm u = eval u (∑ i : Fin k, X i ^ 2 : MvPolynomial (Fin k) ℝ) := by
  simp [sqNorm]

/-- In a closed nonempty set, the points of minimal norm form a compact nonempty set. -/
lemma exists_min_sqNorm {k : ℕ} {F : Set (Fin k → ℝ)} (hF : IsClosed F) (hne : F.Nonempty) :
    IsCompact {u ∈ F | ∀ u' ∈ F, sqNorm u ≤ sqNorm u'} ∧
      {u ∈ F | ∀ u' ∈ F, sqNorm u ≤ sqNorm u'}.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hbdd : ∀ c : ℝ, Bornology.IsBounded {u : Fin k → ℝ | sqNorm u ≤ c} := fun c =>
    (Metric.isBounded_closedBall (x := (0 : Fin k → ℝ)) (r := Real.sqrt c)).subset fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_sqrt_sqNorm u).trans (Real.sqrt_le_sqrt hu)
  have hK : IsCompact (F ∩ {u | sqNorm u ≤ sqNorm u₀}) :=
    Metric.isCompact_of_isClosed_isBounded (hF.inter (isClosed_le continuous_sqNorm
      continuous_const)) ((hbdd _).subset inter_subset_right)
  have hKne : (F ∩ {u | sqNorm u ≤ sqNorm u₀}).Nonempty := ⟨u₀, hu₀, le_refl (sqNorm u₀)⟩
  obtain ⟨u₁, ⟨hu₁F, hu₁le⟩, hmin⟩ := hK.exists_isMinOn hKne continuous_sqNorm.continuousOn
  have hu₁ : ∀ u' ∈ F, sqNorm u₁ ≤ sqNorm u' := by
    intro u' hu'
    by_cases h : sqNorm u' ≤ sqNorm u₀
    · exact hmin ⟨hu', h⟩
    · exact hu₁le.trans (le_of_not_ge h)
  refine ⟨?_, ⟨u₁, hu₁F, hu₁⟩⟩
  have hclosed : IsClosed {u ∈ F | ∀ u' ∈ F, sqNorm u ≤ sqNorm u'} := by
    have : {u ∈ F | ∀ u' ∈ F, sqNorm u ≤ sqNorm u'} =
        F ∩ ⋂ u' ∈ F, {u | sqNorm u ≤ sqNorm u'} := by
      ext u
      simp
    rw [this]
    exact hF.inter (isClosed_biInter fun u' _ => isClosed_le continuous_sqNorm continuous_const)
  exact Metric.isCompact_of_isClosed_isBounded hclosed
    ((hbdd (sqNorm u₀)).subset fun u hu => hu.2 u₀ hu₀)

/-- **Semialgebraic choice.** -/
theorem exists_isSemialgebraicOn_section_of_rel {X : Set (Fin n → ℝ)}
    {R : Set ((Fin n → ℝ) × (Fin m → ℝ))} (hX : IsSemialgebraic X) (hR : IsSemialgebraicRel R)
    (hne : ∀ x ∈ X, ∃ y, (x, y) ∈ R) :
    ∃ s : (Fin n → ℝ) → (Fin m → ℝ), IsSemialgebraicOn s X ∧ ∀ x ∈ X, (x, s x) ∈ R := by
  -- `append '' R` is the projection of a closed semialgebraic `C ⊆ ℝ^((n + m) + k)`
  obtain ⟨k, C, hCs, hCc, hCR⟩ := IsSemialgebraic.isClosedProj hR
  have hmemR : ∀ x y, (x, y) ∈ R ↔ ∃ t : Fin k → ℝ, Fin.append (Fin.append x y) t ∈ C := by
    intro x y
    rw [← cs_mem_image_append (R := R)]
    exact Set.ext_iff.1 hCR _
  -- the lifted relation `R₁ ⊆ ℝⁿ × ℝ^(m + k)`, with closed fibres
  let e : Fin ((n + m) + k) → Fin (n + (m + k)) := Fin.cast (Nat.add_assoc n m k)
  have he : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (t : Fin k → ℝ),
      Fin.append x (Fin.append y t) ∘ e = Fin.append (Fin.append x y) t :=
    fun x y t => (Fin.append_assoc x y t).symm
  let A₁ : Set (Fin (n + (m + k)) → ℝ) := (fun w => w ∘ e) ⁻¹' C
  have hA₁ : IsSemialgebraic A₁ := hCs.preimage_reindex e
  let R₁ : Set ((Fin n → ℝ) × (Fin (m + k) → ℝ)) := {z | Fin.append z.1 z.2 ∈ A₁}
  have hR₁ : IsSemialgebraicRel R₁ := sat_rel_of hA₁
  have hR₁c : ∀ x, IsClosed {u | (x, u) ∈ R₁} := fun x =>
    hCc.preimage ((continuous_comp_reindex e).comp (continuous_append_right x))
  have hR₁R : ∀ x u, (x, u) ∈ R₁ → (x, u ∘ Fin.castAdd k) ∈ R := by
    intro x u hu
    rw [hmemR]
    refine ⟨u ∘ Fin.natAdd m, ?_⟩
    rw [← he, append_castAdd_natAdd' u]
    exact hu
  have hRR₁ : ∀ x y, (x, y) ∈ R → ∃ u, (x, u) ∈ R₁ := by
    intro x y hxy
    obtain ⟨t, ht⟩ := (hmemR x y).1 hxy
    refine ⟨Fin.append y t, ?_⟩
    show Fin.append x (Fin.append y t) ∘ e ∈ C
    rw [he]
    exact ht
  -- keep the points of minimal norm
  let R₂ : Set ((Fin n → ℝ) × (Fin (m + k) → ℝ)) :=
    {z | z ∈ R₁ ∧ ∀ u', (z.1, u') ∈ R₁ → sqNorm z.2 ≤ sqNorm u'}
  have hR₂ : IsSemialgebraicRel R₂ := by
    -- the complement condition `∃ u', (x, u') ∈ R₁ ∧ |u'|² < |u|²`, by Tarski–Seidenberg
    let M := m + k
    let e₁ : Fin (n + M) → Fin ((n + M) + M) :=
      Fin.append (fun i => Fin.castAdd M (Fin.castAdd M i)) (Fin.natAdd (n + M))
    have he₁ : ∀ (x : Fin n → ℝ) (u u' : Fin M → ℝ),
        Fin.append (Fin.append x u) u' ∘ e₁ = Fin.append x u' := by
      intro x u u'
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [e₁]
    let q : MvPolynomial (Fin ((n + M) + M)) ℝ :=
      (∑ i : Fin M, MvPolynomial.X (Fin.castAdd M (Fin.natAdd n i)) ^ 2) -
        ∑ i : Fin M, MvPolynomial.X (Fin.natAdd (n + M) i) ^ 2
    have hq : ∀ (x : Fin n → ℝ) (u u' : Fin M → ℝ),
        eval (Fin.append (Fin.append x u) u') q = sqNorm u - sqNorm u' := by
      intro x u u'
      simp [q, sqNorm]
    have hT : IsSemialgebraic ((fun w => w ∘ e₁) ⁻¹' A₁ ∩ {w | 0 < eval w q}) :=
      (hA₁.preimage_reindex e₁).inter (.posSet q)
    have hBad := sat_exists hT
    have h := (sat_rel_of hA₁).inter
      (show IsSemialgebraic {w : Fin (n + M) → ℝ | ∃ u', Fin.append w u' ∈
        ((fun w => w ∘ e₁) ⁻¹' A₁ ∩ {w | 0 < eval w q})}ᶜ from hBad.compl)
    unfold IsSemialgebraicRel at h ⊢
    convert h using 1
    ext w
    obtain ⟨x, u, rfl⟩ : ∃ x u, w = Fin.append x u :=
      ⟨_, _, (append_castAdd_natAdd' w).symm⟩
    rw [cs_mem_image_append]
    have hA : Fin.append x u ∈ (fun z : (Fin n → ℝ) × (Fin (m + k) → ℝ) =>
        Fin.append z.1 z.2) '' {z | Fin.append z.1 z.2 ∈ A₁} ↔ Fin.append x u ∈ A₁ :=
      ⟨fun ⟨z, hz, hz'⟩ => hz' ▸ hz, fun h => ⟨(x, u), h, rfl⟩⟩
    rw [mem_inter_iff, hA, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hbad => ?_⟩
      have hbad' : ∃ u', Fin.append (Fin.append x u) u' ∈
          ((fun w => w ∘ e₁) ⁻¹' A₁ ∩ {w | 0 < eval w q}) := hbad
      obtain ⟨u', hu'A, hu'q⟩ := hbad'
      have hu'A' : Fin.append x u' ∈ A₁ := by
        have : Fin.append (Fin.append x u) u' ∘ e₁ ∈ A₁ := hu'A
        rwa [he₁] at this
      have hu'q' : 0 < eval (Fin.append (Fin.append x u) u') q := hu'q
      rw [hq] at hu'q'
      exact absurd (h2 u' hu'A') (not_le.mpr (sub_pos.mp hu'q'))
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u' hu' => ?_⟩
      by_contra hlt
      apply h2
      have hmem : ∃ u'', Fin.append (Fin.append x u) u'' ∈
          ((fun w => w ∘ e₁) ⁻¹' A₁ ∩ {w | 0 < eval w q}) := by
        refine ⟨u', ?_, ?_⟩
        · show Fin.append (Fin.append x u) u' ∘ e₁ ∈ A₁
          rw [he₁]
          exact hu'
        · show 0 < eval (Fin.append (Fin.append x u) u') q
          rw [hq]
          exact sub_pos.mpr (not_le.mp hlt)
      exact hmem
  have hfib : ∀ x, {u | (x, u) ∈ R₂} = {u ∈ {u | (x, u) ∈ R₁} |
      ∀ u' ∈ {u | (x, u) ∈ R₁}, sqNorm u ≤ sqNorm u'} := fun x => rfl
  have hK : ∀ x ∈ X, IsCompact {u | (x, u) ∈ R₂} := by
    intro x hx
    obtain ⟨y, hy⟩ := hne x hx
    rw [hfib]
    exact (exists_min_sqNorm (hR₁c x) (hRR₁ x y hy)).1
  have hne₂ : ∀ x ∈ X, ∃ u, (x, u) ∈ R₂ := by
    intro x hx
    obtain ⟨y, hy⟩ := hne x hx
    exact (exists_min_sqNorm (hR₁c x) (hRR₁ x y hy)).2
  obtain ⟨s₁, hs₁, hs₁R⟩ := exists_section_of_compact_fibers hX hR₂ hK hne₂
  -- truncate
  refine ⟨fun x => s₁ x ∘ Fin.castAdd k, ?_, fun x hx => hR₁R x _ (hs₁R x hx).1⟩
  exact (IsSemialgebraicOn.of_linearMap isSemialgebraic_univ
    (LinearMap.funLeft ℝ ℝ (Fin.castAdd k) : (Fin (m + k) → ℝ) →ₗ[ℝ] (Fin m → ℝ))).comp hs₁
    (mapsTo_univ _ _)

end PNTF.Semialgebraic
