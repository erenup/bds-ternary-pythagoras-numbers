import PNTF.RealAlgebraic.GenericSmooth

/-!
# Smooth local sections of polynomial maps over semialgebraic sets

If the image of a semialgebraic set `S` under a polynomial map `F` has interior points, then `F` has
a smooth section over a small ball with values in `S` (`exists_smooth_local_section`):

* every semialgebraic set is a countable union of compact semialgebraic sets
  (`IsSemialgebraic.exists_compact_iUnion`: it is `F_σ`, by induction on the definition, and one
  cuts with closed balls);
* by Baire, the image of one of these compact pieces `K` has interior points;
* the fibres of `F` over `K` are compact, so `F` has a semialgebraic section over the interior of
  `F '' K` (`exists_section_of_compact_fibers`), smooth on a ball (`exists_sqBall_contDiffOn`).

FORMALIZATION NOTE: not statements of the paper. Used for the dimension of images
(`PNTF/RealAlgebraic/DimImage.lean`) and the semialgebraic Sard theorem
(`PNTF/RealAlgebraic/Sard.lean`).
-/

noncomputable section

open MvPolynomial Set
open scoped ContDiff Topology

namespace PNTF.Semialgebraic

variable {n m : ℕ}

/-- Linear maps are polynomial maps. -/
lemma exists_polyMap_eq_linearMap {k : ℕ} (π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    ∃ F : Fin k → MvPolynomial (Fin n) ℝ, (π : (Fin n → ℝ) → (Fin k → ℝ)) = polyMap F := by
  obtain ⟨F, hF⟩ := (PNTF.PolyMap.isPolyIn_linear π).exists_polys
  refine ⟨F, funext fun x => ?_⟩
  rw [hF x]
  rfl

/-! ### Semialgebraic sets are countable unions of compact semialgebraic sets -/

/-- `S` is a countable union of closed semialgebraic sets. -/
def IsFσSA (S : Set (Fin n → ℝ)) : Prop :=
  ∃ K : ℕ → Set (Fin n → ℝ), (∀ i, IsSemialgebraic (K i) ∧ IsClosed (K i)) ∧ S = ⋃ i, K i

lemma IsFσSA.of_closed {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) (hc : IsClosed S) :
    IsFσSA S :=
  ⟨fun _ => S, fun _ => ⟨hS, hc⟩, (iUnion_const S).symm⟩

lemma IsFσSA.union {S T : Set (Fin n → ℝ)} (hS : IsFσSA S) (hT : IsFσSA T) : IsFσSA (S ∪ T) := by
  obtain ⟨K, hK, rfl⟩ := hS
  obtain ⟨L, hL, rfl⟩ := hT
  exact ⟨fun i => K i ∪ L i, fun i => ⟨(hK i).1.union (hL i).1, (hK i).2.union (hL i).2⟩,
    (iUnion_union_distrib K L).symm⟩

lemma IsFσSA.inter {S T : Set (Fin n → ℝ)} (hS : IsFσSA S) (hT : IsFσSA T) : IsFσSA (S ∩ T) := by
  obtain ⟨K, hK, rfl⟩ := hS
  obtain ⟨L, hL, rfl⟩ := hT
  refine ⟨fun i => K (Nat.unpair i).1 ∩ L (Nat.unpair i).2,
    fun i => ⟨(hK _).1.inter (hL _).1, (hK _).2.inter (hL _).2⟩, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using hi, by simpa [Nat.unpair_pair] using hj⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- An open sublevel description `{0 < p}` as an increasing union of closed sets `{1/(i+1) ≤ p}`. -/
lemma isFσSA_posSet (p : MvPolynomial (Fin n) ℝ) : IsFσSA {x | 0 < eval x p} := by
  refine ⟨fun i => {x | 1 / ((i : ℝ) + 1) ≤ eval x p}, fun i => ⟨?_, ?_⟩, ?_⟩
  · have h := (IsSemialgebraic.posSet (C (1 / ((i : ℝ) + 1)) - p)).compl
    convert h using 1
    ext x
    simp
  · exact isClosed_le continuous_const (contDiff_eval p).continuous
  · ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hx
      exact ⟨i, hi.le⟩
    · rintro ⟨i, hi⟩
      exact lt_of_lt_of_le (by positivity) hi

/-- Semialgebraic sets and their complements are countable unions of closed semialgebraic sets. -/
lemma IsSemialgebraic.isFσSA_and_compl {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsFσSA S ∧ IsFσSA Sᶜ := by
  induction hS with
  | zeroSet p =>
    refine ⟨.of_closed (.zeroSet p) (isClosed_eq (contDiff_eval p).continuous continuous_const),
      ?_⟩
    have h : {x : Fin n → ℝ | eval x p = 0}ᶜ = {x | 0 < eval x p} ∪ {x | 0 < eval x (-p)} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, mem_union, eval_neg, neg_pos]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    rw [h]
    exact (isFσSA_posSet p).union (isFσSA_posSet (-p))
  | posSet p =>
    refine ⟨isFσSA_posSet p, .of_closed (IsSemialgebraic.posSet p).compl ?_⟩
    have h : {x : Fin n → ℝ | 0 < eval x p}ᶜ = {x | eval x p ≤ 0} := by
      ext x
      simp
    rw [h]
    exact isClosed_le (contDiff_eval p).continuous continuous_const
  | compl _ ih =>
    rw [compl_compl]
    exact ih.symm
  | inter _ _ ih1 ih2 =>
    rw [compl_inter]
    exact ⟨ih1.1.inter ih2.1, ih1.2.union ih2.2⟩

/-- Closed balls of the sup norm centred at `0` are semialgebraic. -/
lemma isSemialgebraic_closedBall_zero (R : ℝ) (hR : 0 ≤ R) :
    IsSemialgebraic (Metric.closedBall (0 : Fin n → ℝ) R) := by
  have h := sas_iInter_fin (n := n) (m := n)
    (A := fun j => {x : Fin n → ℝ | 0 < eval x (X j ^ 2 - C (R ^ 2))}ᶜ)
    fun j => (IsSemialgebraic.posSet _).compl
  convert h using 1
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, mem_iInter, mem_compl_iff, mem_ofPred_eq,
    map_sub, map_pow, eval_X, eval_C, sub_pos, not_lt]
  rw [pi_norm_le_iff_of_nonneg hR]
  refine forall_congr' fun j => ?_
  rw [Real.norm_eq_abs, sq_le_sq, abs_of_nonneg hR]

/-- **Semialgebraic sets are countable unions of compact semialgebraic sets.** -/
theorem IsSemialgebraic.exists_compact_iUnion {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    ∃ K : ℕ → Set (Fin n → ℝ), (∀ i, IsSemialgebraic (K i) ∧ IsCompact (K i)) ∧
      S = ⋃ i, K i := by
  obtain ⟨K, hK, rfl⟩ := hS.isFσSA_and_compl.1
  refine ⟨fun i => K (Nat.unpair i).1 ∩ Metric.closedBall 0 ((Nat.unpair i).2 : ℝ),
    fun i => ⟨(hK _).1.inter (isSemialgebraic_closedBall_zero _ (Nat.cast_nonneg _)),
      (isCompact_closedBall 0 _).inter_left (hK _).2⟩, ?_⟩
  ext x
  simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    exact ⟨Nat.pair i R, by simpa [Nat.unpair_pair] using hi, by simpa [Nat.unpair_pair] using hR⟩
  · rintro ⟨k, h1, -⟩
    exact ⟨_, h1⟩

/-! ### Local sections -/

/-- If a countable union of closed sets has interior points, one of the sets has interior points. -/
lemma exists_nonempty_interior_of_iUnion_closed {N : ℕ} {f : ℕ → Set (Fin N → ℝ)}
    (hc : ∀ i, IsClosed (f i)) (h : (interior (⋃ i, f i)).Nonempty) :
    ∃ i, (interior (f i)).Nonempty := by
  set W := interior (⋃ i, f i)
  let g : Option ℕ → Set (Fin N → ℝ) := fun o => o.elim Wᶜ f
  have hg : ∀ o, IsClosed (g o) := by
    rintro (_ | i)
    · exact isOpen_interior.isClosed_compl
    · exact hc i
  have hU : ⋃ o, g o = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ W
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (interior_subset hx)
      exact mem_iUnion.2 ⟨some i, hi⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨x, hxW, hx⟩ := (dense_iUnion_interior_of_closed hg hU).inter_open_nonempty W
    isOpen_interior h
  obtain ⟨o, ho⟩ := mem_iUnion.1 hx
  rcases o with _ | i
  · exact absurd (interior_subset ho) (not_not.2 hxW)
  · exact ⟨i, x, ho⟩

/-- If the image of a semialgebraic set under a polynomial map has interior points, so does the
image of one of its compact semialgebraic subsets. -/
theorem exists_compact_interior_image {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (F : Fin m → MvPolynomial (Fin n) ℝ) (h : (interior (polyMap F '' S)).Nonempty) :
    ∃ K ⊆ S, IsSemialgebraic K ∧ IsCompact K ∧ (interior (polyMap F '' K)).Nonempty := by
  obtain ⟨K, hK, rfl⟩ := hS.exists_compact_iUnion
  rw [image_iUnion] at h
  obtain ⟨i, hi⟩ := exists_nonempty_interior_of_iUnion_closed
    (fun i => ((hK i).2.image (contDiff_polyMap F).continuous).isClosed) h
  exact ⟨K i, subset_iUnion K i, (hK i).1, (hK i).2, hi⟩

/-- The relation `{(v, u) | u ∈ K, F u = v}` is semialgebraic. -/
lemma isSemialgebraicRel_graph_polyMap (F : Fin m → MvPolynomial (Fin n) ℝ)
    {K : Set (Fin n → ℝ)} (hK : IsSemialgebraic K) :
    IsSemialgebraicRel {z : (Fin m → ℝ) × (Fin n → ℝ) | z.2 ∈ K ∧ polyMap F z.2 = z.1} := by
  -- coordinates of `ℝ^(m + n)`: `v`, then `u`
  let Pu : Fin n → MvPolynomial (Fin (m + n)) ℝ := fun i => X (Fin.natAdd m i)
  let PΦ : Fin m → MvPolynomial (Fin (m + n)) ℝ := fun j => rename (Fin.natAdd m) (F j)
  have hu : ∀ (v : Fin m → ℝ) (u : Fin n → ℝ), polyMap Pu (Fin.append v u) = u := by
    intro v u
    funext i
    simp [polyMap, Pu]
  have hΦ : ∀ (v : Fin m → ℝ) (u : Fin n → ℝ), polyMap PΦ (Fin.append v u) = polyMap F u := by
    intro v u
    funext j
    have hc : (Fin.append v u ∘ Fin.natAdd m) = u := by
      funext i
      simp
    simp [polyMap, PΦ, eval_rename, hc]
  have hT : IsSemialgebraic ((polyMap Pu ⁻¹' K) ∩
      (⋂ j : Fin m, {w : Fin (m + n) → ℝ | eval w (PΦ j - X (Fin.castAdd n j)) = 0})) :=
    (hK.preimage_polyMap Pu).inter (sas_iInter_fin fun j => IsSemialgebraic.zeroSet _)
  have h := sat_rel_of (n := m) (m := n) hT
  convert h using 1
  ext ⟨v, u⟩
  have hΦj : ∀ j, eval (Fin.append v u) (PΦ j) = polyMap F u j := fun j => congrFun (hΦ v u) j
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, hu,
    map_sub, eval_X, Fin.append_left, hΦj, sub_eq_zero]
  exact and_congr Iff.rfl funext_iff

/-- **Smooth local sections.** If the image of a semialgebraic set `S` under a polynomial map `F`
has interior points, then `F` has a smooth section with values in `S` over some ball. -/
theorem exists_smooth_local_section {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (F : Fin m → MvPolynomial (Fin n) ℝ) (h : (interior (polyMap F '' S)).Nonempty) :
    ∃ (v₀ : Fin m → ℝ) (ε : ℝ) (s : (Fin m → ℝ) → (Fin n → ℝ)), 0 < ε ∧
      ContDiffOn ℝ ∞ s (sqBall v₀ ε) ∧ ∀ v ∈ sqBall v₀ ε, s v ∈ S ∧ polyMap F (s v) = v := by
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
  refine ⟨v₀, ε, s, hε, hsm, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hsR v (hεU hv)
  exact ⟨hKS h1, h2⟩

end PNTF.Semialgebraic
