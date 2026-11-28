import PNTF.FourfoldBoundary

/-!
# The perfect pairing `H × R₁ → ℝ`

`R₁^*` is identified with `H` (traceless `3 × 4` matrices) via the coefficient pairing `pairT`
(`pairingEquiv`), and `V = K^⊥` corresponds to the annihilator of `K`, giving
`finrank_Vsub_add_finrank_Kker : dim V + dim K = 11`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-- `pairT` unfolded. -/
lemma pairing_pairT_apply (Z : Matrix (Fin 3) (Fin 4) ℝ) (f : T) :
    pairT Z f = ∑ i, ∑ j, Z i j * f.coeff (expXY i j) := rfl

/-- The exponents `expXY i j` are pairwise distinct. -/
lemma pairing_expXY_eq_iff {i i' : Fin 3} {j j' : Fin 4} :
    expXY i j = expXY i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (Sum.inl i)
    have h2 := DFunLike.congr_fun h (Sum.inr j)
    simp [expXY, Finsupp.single_apply] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `x_i y_j` as a monomial. -/
lemma pairing_X_mul_X (i : Fin 3) (j : Fin 4) :
    (X (.inl i) * X (.inr j) : T) = monomial (expXY i j) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul, expXY]

/-- `⟨Z, x_i y_j⟩ = Z_{ij}`. -/
lemma pairing_pairT_xy (Z : Matrix (Fin 3) (Fin 4) ℝ) (i : Fin 3) (j : Fin 4) :
    pairT Z (X (.inl i) * X (.inr j)) = Z i j := by
  rw [pairing_pairT_apply, pairing_X_mul_X]
  simp [coeff_monomial, pairing_expXY_eq_iff, ite_and, Finset.sum_ite_eq]

/-- `⟨Z, q⟩ = Z₁₁ + Z₂₂ + Z₃₃`. -/
lemma pairing_pairT_q (Z : Matrix (Fin 3) (Fin 4) ℝ) : pairT Z q = trq Z := by
  rw [q, map_sum, Fin.sum_univ_three, pairing_pairT_xy, pairing_pairT_xy, pairing_pairT_xy]
  rfl

/-- `1 ∈ T_{(0,0)}`. -/
lemma pairing_one_mem_Bihom00 : (1 : T) ∈ Bihom 0 0 :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_one ℝ bideg)

/-- The forms of bidegree `(0,0)` are the constants. -/
lemma pairing_eq_smul_one_of_mem_Bihom00 {c : T} (hc : c ∈ Bihom 0 0) :
    ∃ a : ℝ, c = a • (1 : T) := by
  have h1 : (⟨1, pairing_one_mem_Bihom00⟩ : Bihom 0 0) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  have hfr : Module.finrank ℝ (Bihom 0 0) = 1 := by rw [dims_finrank_Bihom]; rfl
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).mp hfr ⟨c, hc⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

/-- For `Z ∈ H`, `⟨Z, ·⟩` vanishes on `ℝ q`. -/
lemma pairing_pairT_ideal1 {Z : Matrix (Fin 3) (Fin 4) ℝ} (hZ : Z ∈ Hmat) {f : Bihom 1 1}
    (hf : f ∈ ideal1) : pairT Z f = 0 := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨a, rfl⟩ := pairing_eq_smul_one_of_mem_Bihom00 hc
  simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply] at hcf
  rw [← hcf, mul_smul_comm, mul_one, map_smul, pairing_pairT_q, LinearMap.mem_ker.mp hZ,
    smul_zero]

/-- `R₁` is finite-dimensional. -/
instance pairing_finiteDimensional_R1 : FiniteDimensional ℝ R1 :=
  Module.finite_of_finrank_pos (by rw [finrank_R1]; norm_num)

/-- The pairing `H × R₁ → ℝ` induced by `pairT`, as a map `H → R₁^*`. -/
def pairingR1 : Hmat →ₗ[ℝ] Module.Dual ℝ R1 :=
  (ideal1.liftQ ((pairT.compl₁₂ Hmat.subtype (Bihom 1 1).subtype).flip) fun f hf => by
    ext Z; exact pairing_pairT_ideal1 Z.2 hf).flip

@[simp] lemma pairingR1_mk (Z : Hmat) (f : Bihom 1 1) :
    pairingR1 Z (Submodule.Quotient.mk f) = pairT (Z : Matrix (Fin 3) (Fin 4) ℝ) f := rfl

/-- `H → R₁^*` is injective (test on the classes of `x_i y_j`). -/
lemma pairingR1_injective : Function.Injective pairingR1 := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Z hZ
  ext i j
  have := congrArg (fun φ => φ (Submodule.Quotient.mk ⟨_, xy_mem i j⟩)) hZ
  simpa [pairing_pairT_xy] using this

/-- `dim H = 11`. -/
lemma pairing_finrank_Hmat : Module.finrank ℝ Hmat = 11 := by
  have hs : Function.Surjective trq := fun a => ⟨Matrix.single 0 0 a, by simp [trq]⟩
  have h := LinearMap.finrank_range_add_finrank_ker trq
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_matrix] at h
  simp at h
  change Module.finrank ℝ (LinearMap.ker trq) = 11
  omega

/-- The perfect pairing `H ≃ R₁^*`. -/
def pairingEquiv : Hmat ≃ₗ[ℝ] Module.Dual ℝ R1 :=
  LinearEquiv.ofBijective pairingR1 ⟨pairingR1_injective, by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact pairingR1_injective
    · rw [Subspace.dual_finrank_eq, finrank_R1, pairing_finrank_Hmat]⟩

/-- `V = K^⊥`, transported to `H` via `H ≃ R₁^*`. -/
lemma pairing_Vsub_eq (Λ : Module.Dual ℝ R2) :
    Vsub Λ = ((Kker Λ).dualAnnihilator.comap pairingR1).map Hmat.subtype := by
  ext Z
  simp only [Vsub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply,
    Submodule.mem_map, Submodule.mem_comap, Submodule.mem_dualAnnihilator,
    Submodule.subtype_apply]
  constructor
  · rintro ⟨hZ, h⟩
    refine ⟨⟨Z, hZ⟩, ?_, rfl⟩
    intro k hk
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ k
    exact h f hk
  · rintro ⟨Z', hZ', rfl⟩
    exact ⟨Z'.2, fun f hf => hZ' _ hf⟩

/-- `dim V + dim K = 11`: the pairing `H × R₁ → ℝ` is perfect. -/
theorem finrank_Vsub_add_finrank_Kker (Λ : Module.Dual ℝ R2) :
    Module.finrank ℝ (Vsub Λ) + Module.finrank ℝ (Kker Λ) = 11 := by
  have h1 : Module.finrank ℝ (Vsub Λ) = Module.finrank ℝ (Kker Λ).dualAnnihilator := by
    rw [pairing_Vsub_eq,
      (Submodule.equivMapOfInjective _ Hmat.injective_subtype _).symm.finrank_eq]
    change Module.finrank ℝ ((Kker Λ).dualAnnihilator.comap
      (pairingEquiv : Hmat →ₗ[ℝ] Module.Dual ℝ R1)) = _
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [h1, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_R1]

end PNTF.Fourfold
