import PNTF.FourfoldLower

/-!
# The boundary framework for the model four-fold (§4.1; F1–F3)

Setting of §4: for a quadratic functional `Λ ∈ R₂^*`, `Q_Λ(b, b') = Λ(b b')` on `R₁`,
`K = ker Q_Λ`, `V = K^⊥ ⊆ R₁^*`, `r = dim V`. The dual `R₁^*` is identified with the space `H` of
real `3 × 4` matrices with `Z₁₁ + Z₂₂ + Z₃₃ = 0`; the cone over `X` is the rank-one locus in `H`.

## Definitions

* `pairT`: the pairing `⟨Z, f⟩ = ∑_{i,j} Z_{ij} · (coefficient of x_i y_j in f)` of a `3 × 4`
  matrix with a polynomial; `Hmat` (`H`) is the annihilator of `q = x · y'`.
* `QL Λ` (`Q_Λ`), `Kker Λ` (`K`), `Vsub Λ` (`V ⊆ H`), `VC Λ` (`V(ℂ)`).
* `perpV V` (`V^⊥ ⊆ R₁`), `sym2Image` (image of `Sym² → R₂`), `SpecialPos`, `GeneralPos` (the
  families `V_b`, `V_a` of F6, F7), `ZX` (the set of F8 that a generic boundary point avoids).
* `BoundaryDataX`: the data at a generic boundary point of `S_{r₀}` (§4.1), produced by
  `PNTF.exists_boundaryDataX` (from the good boundary point `PNTF.exists_boundary_point`,
  `PNTF/FourfoldDimension.lean`).

## Statements, proved in the files that follow

* `finrank_Vsub_add_finrank_Kker` (`PNTF/FourfoldPairing.lean`): `dim V + dim K = 11`.
* F1 (`PNTF/FourfoldF1.lean`): `exists_neg_and_pos` (`Q_Λ` indefinite), `linearIndependent_h`,
  `ker_eq_span_Kker` (`K R₁ = ker Λ`), `finrank_V_add_le` (`r ≤ 11 - r₀`), `two_le_finrank_V`;
  `no_rank_one` (`PNTF/FourfoldRankOne.lean`).
* F2 (`PNTF/FourfoldF2.lean`): `false_of_W_injective`, `false_of_Y_injective`.
* F3 (`PNTF/FourfoldF3.lean`): `finrank_V_ne_two`.

FORMALIZATION NOTE (definitions and statements):

1. `V = K^⊥` is defined inside `H` by testing against representatives in `T_{(1,1)}` of the classes
   in `K`, and `V^⊥ ⊆ R₁` as the image of the forms annihilated by `V`; neither definition needs the
   descent of the pairing to `R₁` (which holds on `H`). `V(ℂ)` is the complex span of `V`.
2. "`W(a₀) : V → I` is bijective" (F2) is stated as: `W(a₀)` is injective on `V(ℂ)`, maps `V(ℂ)`
   into `I`, and `dim I = dim V`; likewise for `Y(β) : V → A` when `r = 3`.
3. The family `V_a` of F7 is described in the original coordinates: `V` is killed by `β₀ = (w, 1)`
   (the coordinate change `y₄ ↦ y₄ + w · y'` makes `β₀` a multiple of `y₄`), and there is
   `Θ ≠ 0` with `Z' Θ` symmetric for every `Z ∈ V` (`Z'` the left `3 × 3` block), i.e. (6.2). The
   normalisation by `g = P_{m,3}^{1/2}` in F7 does not change the form of (6.2).
4. `BoundaryDataX` packages the output of §4.1 at a generic point: besides `ker Λ = U R₁`, it records
   that `P` is in the algebraic interior of `Σ_X` (which is all that F1 uses of `P ∈ int Σ_X`), the
   second-order condition of F1, and that `P ∉ Z_X`, which in the paper follows from
   `dim M′_X = 47` and the dimension counts of F6–F8. See `PNTF.exists_boundaryDataX`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-! ### `R₁^*` as traceless `3 × 4` matrices -/

/-- The exponent of the monomial `x_i y_j`. -/
def expXY (i : Fin 3) (j : Fin 4) : (Fin 3 ⊕ Fin 4) →₀ ℕ :=
  Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1

/-- The pairing `⟨Z, f⟩ = ∑_{i,j} Z_{ij} · (coefficient of x_i y_j in f)`. -/
def pairT : Matrix (Fin 3) (Fin 4) ℝ →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun (Z : Matrix (Fin 3) (Fin 4) ℝ) (f : T) => ∑ i, ∑ j, Z i j * f.coeff (expXY i j))
    (fun Z₁ Z₂ f => by simp [add_mul, Finset.sum_add_distrib])
    (fun c Z f => by simp [Finset.mul_sum, mul_assoc])
    (fun Z f₁ f₂ => by simp [mul_add, Finset.sum_add_distrib])
    (fun c Z f => by simp [Finset.mul_sum, mul_left_comm])

/-- `Z ↦ Z₁₁ + Z₂₂ + Z₃₃`, the pairing with `q = x · y'`. -/
def trq : Matrix (Fin 3) (Fin 4) ℝ →ₗ[ℝ] ℝ where
  toFun Z := Z 0 0 + Z 1 1 + Z 2 2
  map_add' Z₁ Z₂ := by simp only [Matrix.add_apply]; ring
  map_smul' c Z := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `H = {Z ∈ ℝ^{3×4} : Z₁₁ + Z₂₂ + Z₃₃ = 0}`, identified with `R₁^*` via `pairT`. -/
def Hmat : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ) := LinearMap.ker trq

/-! ### `Q_Λ`, `K`, `V` -/

/-- `Q_Λ(b, b') = Λ(b b')` on `R₁`. -/
def QL (Λ : Module.Dual ℝ R2) : LinearMap.BilinForm ℝ R1 := mul.compr₂ Λ

/-- `K = ker Q_Λ ⊆ R₁`. -/
def Kker (Λ : Module.Dual ℝ R2) : Submodule ℝ R1 := LinearMap.ker (QL Λ)

/-- `V = K^⊥ ⊆ H`: the matrices of `H` annihilating (representatives of) `K`. -/
def Vsub (Λ : Module.Dual ℝ R2) : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ) :=
  Hmat ⊓ ⨅ (f : Bihom 1 1) (_ : Submodule.Quotient.mk f ∈ Kker Λ),
    LinearMap.ker (pairT.flip (f : T))

/-- `V(ℂ)`: the complex span of `V` in `ℂ^{3×4}`. -/
def VC (Λ : Module.Dual ℝ R2) : Submodule ℂ (Matrix (Fin 3) (Fin 4) ℂ) :=
  Submodule.span ℂ ((fun Z : Matrix (Fin 3) (Fin 4) ℝ => Z.map (algebraMap ℝ ℂ)) '' Vsub Λ)

/-! ### The exceptional set `Z_X` of F6–F8 -/

/-- `V^⊥ ⊆ R₁`: the classes of the forms of bidegree `(1,1)` annihilated by every `Z ∈ V`. -/
def perpV (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)) : Submodule ℝ R1 :=
  ((⨅ Z ∈ V, LinearMap.ker (pairT Z)).comap (Bihom 1 1).subtype).map ideal1.mkQ

/-- The image of `Sym² K' → R₂`: the span of the products `a b` with `a, b ∈ K'`. -/
def sym2Image (K' : Submodule ℝ R1) : Submodule ℝ R2 :=
  Submodule.span ℝ {f | ∃ a ∈ K', ∃ b ∈ K', f = mul a b}

/-- F6, special position (`V_b`): `V` is killed by some `β₀ = (β₀', 0) ≠ 0`. -/
def SpecialPos (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)) : Prop :=
  ∃ β : Fin 4 → ℝ, β ≠ 0 ∧ β 3 = 0 ∧ ∀ Z ∈ V, Z *ᵥ β = 0

/-- F7, general position (`V_a`): `V` is killed by `β₀ = (w, 1)` and some `Θ ≠ 0` makes `Z' Θ`
symmetric for every `Z ∈ V`, where `Z'` is the left `3 × 3` block (condition (6.2)). -/
def GeneralPos (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)) : Prop :=
  ∃ (w : Fin 3 → ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ), Θ ≠ 0 ∧
    ∀ Z ∈ V, Z *ᵥ Fin.snoc (α := fun _ => ℝ) w 1 = 0 ∧ (Z.submatrix id Fin.castSucc * Θ).IsSymm

/-- `Z_X ⊆ R₂`: the union of the images of `Sym²(V^⊥)` over the four-dimensional `V ⊆ H` in special
or general position. By F6–F8 it has dimension at most `46`. -/
def ZX : Set R2 :=
  {P | ∃ V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ), V ≤ Hmat ∧ Module.finrank ℝ V = 4 ∧
    (SpecialPos V ∨ GeneralPos V) ∧ P ∈ sym2Image (perpV V)}

/-! ### Boundary data -/

/-- The data at a generic boundary point (§4.1), assuming `S₇ ≠ Σ_X`: an index `r₀` with `7 ≤ r₀` (the
paper takes the largest `r₀` with `S_{r₀} ≠ Σ_X`; the structure stores only `7 ≤ r₀`, which is all that
F8 uses, and the good boundary point `PNTF.exists_boundary_point` has `r₀ = 7`), a representation
`P = ∑_k h_k²` whose differential has rank `47`, and `Λ ≠ 0` with `ker Λ = U R₁`,
`U = ⟨h_1, …, h_{r₀}⟩`. See the formalization note in the module docstring. -/
structure BoundaryDataX where
  /-- An index `r₀ ≥ 7` (the good boundary point `PNTF.exists_boundary_point` has `r₀ = 7`). -/
  r₀ : ℕ
  seven_le : 7 ≤ r₀
  /-- The representation `P = ∑ h_k²`. -/
  h : Fin r₀ → R1
  /-- The functional `Λ` with kernel `U R₁`. -/
  Λ : Module.Dual ℝ R2
  Λ_ne_zero : Λ ≠ 0
  /-- `ker Λ = U R₁` (the differential of `Φ_{r₀}` at `h` has rank `47`). -/
  ker_eq : LinearMap.ker Λ = Submodule.span ℝ {f | ∃ k b, f = mul (h k) b}
  /-- `P = ∑ h_k²` lies in the (algebraic) interior of `Σ_X`. -/
  interior : ∀ f : R2, ∃ ε : ℝ, 0 < ε ∧ ∑ k, mul (h k) (h k) + ε • f ∈ sosCone
  /-- F1, second order: `Λ(∑ a_k²) ≤ 0` on the syzygies of `h`. -/
  syz_nonpos : ∀ a : Fin r₀ → R1, ∑ k, mul (a k) (h k) = 0 → Λ (∑ k, mul (a k) (a k)) ≤ 0
  /-- Genericity (§4.1 and F6–F8): `P ∉ Z_X`. -/
  generic : ∑ k, mul (h k) (h k) ∉ ZX

end PNTF.Fourfold
