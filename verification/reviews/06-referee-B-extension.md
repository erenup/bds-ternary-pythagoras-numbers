I found no counterexample and no logical gap: **verdict ACCEPT WITH MINOR CORRECTIONS** for py(3,14) = 8 and for Theorem F (py(X) ≤ 7). This assumes the quoted literature results hold. All nine corrections are missing sentences, not missing ideas. The full report follows; the review scripts and their outputs are in the referee's scratch directory.

## 0. Hashes

`sha256sum -c SHA256SUMS`: all files OK.

| file | sha256 |
|---|---|
| PYF_RESULTS.md | `416e641373d54a57af760980421fa1c068b32db052f9ffa1e81251ecc4e3b9ba` |
| check_pyf.py | `5d9b3aabc934cd934bdcd04a3734d2e2317a349cecc7563483a5c5c8779b0479` |
| MILESTONE.md | `536043bd77ee34421db65a4ed959cee421cefe199a352ac9b392b23f884a044e` |
| SHA256SUMS | `c2dafe292e243de3ee8edc245aba56ffc604e60f2400c29d7ece0826b16fc155` |
| checker stdout (plain and `-O`) | `9187b825c8746c6dcbf19c6a8d4fb86483628e9a3f787f8f5b0733a7b732323d` |

The stdout hash matches the value in MILESTONE.md and both earlier outputs.
I read the public arXiv v2 of the Blekherman–Dunbar–Sinn paper (BDS, 2410.17123) to check the quoted statements.

Lemma 2.1, Prop. 2.2, 3.1, 3.3, Lemma 3.4, Prop. 4.3, bound (5), Prop. 4.8, Thm. 4.10 and Thm. 5.1 all say what the proof file says. The BDS type lists for 2d = 8, 10, 12 (1, 3, 7 types) are the same as the checker's.


## 1. Verdicts

| item | verdict |
|---|---|
| 1. Theorem F, steps F1–F8 | ACCEPT WITH MINOR CORRECTIONS (presentation only) |
| 2. The 18 types at 2d = 14 | ACCEPT |
| 3. Exclusion rules (D1, Prop. E, Segre, common factor, F) | ACCEPT WITH MINOR CORRECTIONS |
| 4. Theorem A (scalar), Prop. B, Cor. B', Theorems C, D, Cor. D1 | ACCEPT WITH MINOR CORRECTIONS; the false matrix version is used nowhere |
| 5. Direct numerical tests | no counterexample (screening only) |
| 6. Checker | ACCEPT; what it does not check is listed in §6 |
| Theorem G overall | ACCEPT WITH MINOR CORRECTIONS |

Theorem G depends on the quoted results: the listed BDS items, Diesel, Stanley / Buchsbaum–Eisenbud, py(P²×P²) = 6 from Blekherman–Sinn–Smith–Velasco (BSSV, quoted as BDS Thm 5.1), py(3,10) = 6, and Scheiderer.

## 2. Item 1: Theorem F

**F1.**
- Φ_r is proper, so S_r is closed.
- M_X separates int Σ_X, so it has dimension 47.
- (a) The implicit-function argument works: the linear term in s cancels on Syz.
- (b), (c) The rotation in (c) keeps the sign of the second-order form, so (b) and (c) hold.
- (d) Λ is proportional to ev_z, and z is real.
- (e) Bisymmetry is the same as s being apolar to the 2×2 minors.

**F2.** N_a G = G N_aᵀ implies the N_a commute. A common eigenvector u then gives a rank-one matrix Z(u).

**F3–F5.** All cases check:
- the incidence counts: ≥ 4 against ≤ 3 in F4(ii), and point fibres in F5(ii);
- a morphism P³ → P² is constant;
- the required intersections are non-empty: P² with Segre(P¹×P²) in P⁵, P³ with Segre(P¹×P³) in P⁷, and P² with the 3-dimensional rank-one locus in P⁵.

**F6.** dim{Z ∈ H : Zβ₀ = 0} = 8 for every β₀ ≠ 0 (exact check), so dim V_b ≤ 18.

**F7.**
- The syzygy (x×w, 0, 0, 0, 0) and the identity Σa_k² = cᵀ(CᵀC)⁻¹c are correct.
- The g-normalisation is correct (x = g x̃, y' = g⁻ᵀỹ').
- The N + N' argument is correct.
- "ker n ≠ 0" correctly becomes "Z'Θ is symmetric".
- Exact dimensions of {Z' ∈ sl₃ : Z'Θ symmetric}: 5, 5, 6 for rank Θ = 3, 2, 1. So the true bound is dim V_a ≤ 15; the stated bound 18 < 19 still holds.

**F8.** The bound 18 + 28 = 46 < 47 is correct.

**Genericity.** No implicit genericity assumption is missing. Every step holds for every pair (P, h) with rank-47 differential. The only generic choices are β', a' inside the slice arguments, which needs (m1).

**Corrections:**
- **(m1)** In F4(i) and F5(i), cases dim L = 2 and dim L = 3: the map β' ↦ [a(β')] is rational on an irreducible variety. Its image is therefore irreducible and spans L, so "rank ≤ 1" holds on all of L, or three independent image points exist.
- **(m2)** (6.1) is derived for triples w of linear forms in all of y. The y₄-parts drop out because x_i y₄ ∈ K. The text writes w(y').
- **(m3)** For rank-2 Θ the dimension is 5, not "at most 6". This is harmless.
- **(m4)** Remark (2): for 4 general real points, Sym²W₄ → R₂ is injective numerically, so the Gram matrix is unique and has rank 7. BSSV Thm 5.1 also gives py(X) ≥ 7. So Theorem F is sharp: py(X) = 7. This is not needed for Theorem G.

## 3. Item 2: the type list

**Independent enumeration** (`enum_si.py`, exact integers). I enumerated all SI-sequences, which by Stanley / Buchsbaum–Eisenbud are exactly the codim-3 Gorenstein h-vectors. I took the fully cancelled degree set from (1−t)³H(t) and applied (B5)(i)–(v), with (iv) exactly as BDS bound (5).

| 2d | 8 | 10 | 12 | 14 | 16 |
|---|---|---|---|---|---|
| h-vectors with T(1) = 3 | 26 | 57 | 120 | 247 | 502 |
| admissible types | 1 | 3 | 7 | 18 | 48 |

- At 2d = 14 the 18 types and their dim J₇ are identical to the checker's.
- For 2d = 8, 10, 12 the lists are identical to BDS §5.
- h-vectors with T(1) ≤ 2 all fail condition (v).

**Realisability.** For every h-vector at every 2d checked, the fully cancelled degree set satisfies Diesel's condition (`diesel_all.py`). So D_min is the fully cancelled set, and no type can be gained or lost through ghost pairs.

**Existence.** Random Pfaffian ideals with the degree patterns of the four special types (the two common-factor types, {6,6,6,6,10}, {6,6,6,7,9}) have exactly the listed Hilbert functions (ranks mod 32003, `pfaff.py`).

## 4. Item 3: the exclusion rules

**D1 (13 types).** N(d−q₁) − e is 6, 2, 4, 5, 2, 3, 2, 3, 4, 5, 2, 3, 3, all ≥ 2. For the other five types it is 1, −2, 1, 0, 1, so D1 genuinely does not apply there.

**Prop. E ({5,5,7}).** It is a complete intersection with a + b = d + 3.
- J₇ = (f₁,f₂)₇ ⊕ R f₃.
- Γ is reduced by Cor. B'.
- L is a sum of point evaluations, since 2d ≥ a + b − 2.
- The Cayley–Bacharach codimension is 1.
- The bound (d−2)n₊ ≤ 2 fails for d = 7.

**Segre.**
- There is no relation of degree ≤ d, so dim S₁⟨f⟩ = 9 and dim(U ∩ S₁⟨f⟩) ≥ 7.
- py(P²×P²) = 6 follows from BSSV Thm 5.1(2): the Segre variety is ACM of degree 6 = codim + 2.

**Common factor.**
- The zero pattern of the degree matrix forces f_i = M₇₈·Δ_i for every generator of degree < 7. I verified this with explicit Pfaffians for both types; f₇ is not divisible.
- py(3,10) = 6 then gives 7 squares.

**Rule F.**
- dim J₆ = 4, there is one linear relation, and there is no generator of degree 7.
- The span argument is correct (a real common zero otherwise).
- ψ is well defined on R₁ and R₂.

**Corrections:**
- **(m5)** (B5)(ii): the case Σq < 2d+3 is excluded because then S_{2d} ⊂ J_{2d}. BDS Prop 4.3(2) covers only Σq > 2d+3. Add this line.
- **(m6)** Rule F and the common-factor rule use the D_min structure of the generic J (Cor. B'). Say so at that point.
- **(m7)** Common factor: state that the divisibility comes from the zero pattern. If f* also lies in gS₅ the conclusion still holds.

## 5. Item 4: Theorems A, C, D

**Theorem A.**
- The Hurwitz–Radon family is correct for all m.
- CᵀC = σI.
- The pull-back identity is correct, and a pull-back does not increase pos or neg.
- The quotient version holds.

**Lemma 3.1 and Theorem C.** Both are correct.

**Prop. B.**
- ker D = ker dγ ⊂ UJ_d, because v = 2Σh_k h_k'(0).
- So rank dγ ≥ dim N^⊥ ≥ rank D.

**Cor. B'.** Correct, using complex smooth points of PGor(T) (dense by Diesel's irreducibility) and lower semicontinuity of dim (I(L')²)_{2d}.

**Theorem D.**
- Both second-order expansions of L_t(p) are valid.
- φ ↦ β(u_g) is linear.
- F restricted to N^⊥ is the pull-back of a direct sum of scalar forms b ↦ L(σ_g b²).

**Matrix version.** It is never used. Prop. E uses point evaluations, not Theorem A, and Theorem F uses no index lemma.

**Corrections:**
- **(m8)** "Pure dimension N_{2d}−1" in §1 is not a quoted statement and is not needed; only a non-empty (N_{2d}−1)-dimensional part is used.
- **(m9)** Derive ⟨h⟩_{2d} = T_pM explicitly from BDS Prop 3.3(1), where L is the normal at p, plus generic rank N_{2d}−1.

## 6. Item 6: checker audit

**Runs.** I ran the copy in the referee's scratch directory (same sha256) with `python3 -I` and `python3 -I -O` on Python 3.12.10. Both give 48 checks, 0 failed, exit 0, and byte-identical stdout.

**Code.**
- Standard library only: sys, fractions, itertools.
- No `assert`, no file I/O, deterministic.
- Fails closed: exit 1 if any check fails or none ran.
- Negative controls are present.

**Routines** (`audit_checker.py`, exact):
- `inertia()` agreed with numpy on all 400 random symmetric matrices, including low-rank and zero-diagonal ones.
- `rank_q()` and `nullspace_q()` had 0 failures on 300 random matrices.

**Mutation tests.**
- Relabelling {6,6,6,6,10} as D1, or perturbing `hilbert()`, is detected (2 failures each).
- Perturbing one entry of `Z_EX` gives 0 failures. [XE] checks generic properties of an example, so it is an illustration, not a certificate.

**Cosmetic.** The check "no type is left open" is computed from the hard-coded `EXPECT`, not from `rule()`. It is redundant because the preceding check enforces `got == EXPECT[d]`.

**What it does NOT check:**
- Prop. B, Cor. B', Theorems C and D, Cor. D1.
- Prop. E, including the Cayley–Bacharach count.
- All of F1–F8, including the dimension counts in F6/F7 (I checked those exactly).
- Completeness of the enumeration against all SI-sequences; its own `candidates()` parametrisation is not obviously equivalent, though I confirmed it matches for 2d = 8 to 16.
- Diesel realisability of D_min.
- The mathematical content of Rules E, Segre, common factor and F: `rule()` is a pattern matcher with weak side conditions for E and common factor.
- Second-order failure of [XE] over all metrics; it tests only the identity metric.
- Every quoted theorem.
- Sharpness of Theorem F.

## 7. Item 5 and attacks on Theorem F (all screening)

**Minimal SOS length on X** (least squares, many random starts):
- I tested SOS whose real zeros force the Gram matrix onto a subspace W: 0, 1, 2 or 3 points, three kinds of lines, and line + point, with random and ill-conditioned Gram matrices.
- All are sums of 6 squares.
- Control: forms vanishing at 4 real points succeed at r = 7 and fail at r = 6 and r = 5, so the method does detect non-representability.

**Structure of zero-forced subspaces.**
- Every zero-forced W of dimension 8 has Gram kernel ≥ 3 (3 points: 3; conic: 5; line + point: 4; planes: 6 and 9). Such forms are therefore always ≤ 7 squares.
- A counterexample would need a forced W of dimension ≥ 9, and those are 6 squares above.

**F2–F5 classification** (`classify_V2.py`). I searched directly for r-dimensional V carrying a nondegenerate bisymmetric form of fixed signature:
- r = 2: 20/20 solutions have a complex rank-one point.
- r = 3: 20/20 have a complex rank-one point.
- r = 4, signature (2,2): 14 rank-one, 6 with a common kernel β₀ and no rank-one point.
- r = 4, signature (3,1): 15 rank-one, 5 with β₀.
- No solution has neither, which is exactly the dichotomy of F2–F5.

**Second-order LMI over all metrics** (`second_order.py`):
- Generic members of the 19-dimensional F7 family, V_b samples, and the checker's [XE] functional all have optimal τ = 0 within 5e-9. No positive-definite metric passes, as F7 predicts.
- The V_a samples are not even corank-one critical (dim K·R₁ = 44 or 45).

**Live wall.** On the real boundary of S₆ inside int Σ_X (found by bisection), F1(a)–(c) all hold:
- corank 1 (σ₄₈ = 8e-7);
- Q_Λ has rank 5 and is indefinite, inertia (4,1);
- the second-order form is semidefinite;
- h is independent.

**Direct test at 2d = 14.**
- Forms through 28 points need exactly 8 squares (control; the Gram matrix is unique).
- Forms through m = 27, 26, 25, 24, 23, 22, 20, 15 or 0 real points are all sums of 7 squares.
- SOS from type-{6,6,6,6,10} spaces J₇' are sums of 6 squares of elements of J₇'.
- No form needing 9 squares was found.
