
# Second referee report: py(3,2d) = d+1 for all d ≥ 2 (uniform proof package)

**Overall verdict: ACCEPT WITH MINOR CORRECTIONS.** I tried to break every step and found no mathematical gap and no counterexample. The argument depends on the quoted inputs: the BDS framework (B1)–(B4), the companion extension proof's Lemma 3.1, Proposition B and Theorem C, and Buchsbaum–Eisenbud. Every correction below concerns presentation or the checker; none changes a statement.

## 0. Hashes
`sha256sum -c SHA256SUMS`: all OK, both before and after the review.

| file | sha256 |
|---|---|
| proofs/PYG_MAIN.md | 7f5f789bbec4242dad82e40ebaf9ab62463ec828aedfc910b051009d4bb27aba |
| checkers/check_pyg.py | 57319b4930352b2826ce3680594559f88e892727be457d3070b0affb1a2c8b54 |
| refs/PYF_RESULTS.md | 5717f7faaa300542a20caf8f5accfb87b9a335ffee47556b1b7721d907165de5 |
| MILESTONE.md | 6ded29b46ce50649eb3d19710db800bc663c18cb0f97ac95e05d5469cdd23da5 |
| N01_key_idea.md | 1c5b75ab370f9703501709cee09edfbd5453269a5ca0701cb7138efc338c4855 |
| SHA256SUMS | afe30a16dea053ed595f42a6956ccb45fcde9c4623dcc6d6f915ae225602a935 |
| checker stdout (-I, -I -O, plain) | f2eb84e82242be8e2b8da93f912d1a47a4c0883ac7c430e770f90be07c8176bd (equals the MILESTONE value) |

**Companion extension version.** I diffed the earlier extension proof (5717f7fa…) against the companion extension proof (416e6413…). They differ only in the remark after Proposition B and in the last lines of the proof of Corollary B′. Lemma 3.1, Proposition B and Theorem C are identical in both.

My own library and scripts are independent of the package checker; they use python-flint for exact work.

## Verdicts

| item | verdict |
|---|---|
| 1. Theorem 1 (binary index lemma, Lemma A) | ACCEPT |
| 2. Theorem 2, Lemma 3.1, Corollary 3.2, the counts | ACCEPT |
| 3. §6(i): S-linearity of β via Proposition B; genericity | ACCEPT WITH MINOR CORRECTION (add one remark) |
| 4. Direct falsification at 2d = 16, 18 | No counterexample (screening only) |
| 5. Logic ("proves too much"?) | ACCEPT |
| 6. Checker | ACCEPT as an exact companion, with corrections |
| Proposition 3 and Theorem 4 | ACCEPT |

## 1. Theorem 1

**Proof checked line by line.**
- **Lemma A** (induction on K = Σk_i) is correct:
  - the zero τ of det Π is not real;
  - m ≥ 1;
  - (Πw)_i is divisible by l, (w*Π)_i by l̄, and w*Πw by l·l̄;
  - E⁻¹ is the identity except column i₀, which is w/l;
  - Π′ has entries of degree k′_i + k′_j, with k′_{i₀} = m−1;
  - Π′ stays positive definite at real points, since det E = l does not vanish there;
  - the columns of C = C′E have degrees k_i.
- **(2.1) and the doubling identity** are correct. Equivalently, pos(q) is the positive index of the Hermitian form e ↦ Σ_j L(|(Ce)_j|²), which is a pull-back under the complex-linear map e ↦ Ce.
- **Step 0** (perturbing to the positive definite case) is correct by lower semicontinuity.

**Is "two linear forms" the hypothesis really used?** Yes, through Lemma A, which is a one-variable statement. In §4 the coefficients m_ki lie in R_c = R[x₁,x₂], because the a_i generate M_c as an R_c-module and (M_c)_d = m₁J_{d−1}. The a_i themselves involve x₃; that is harmless, since they enter only through e_i = β(a_i).

**Tests.**
- **Targeted search** (L = L_CX, column degrees (1,1), 3 rows, 20 starts each):
  - ternary weights: 17/20 starts beat the bound;
  - binary weights: 0/20; the best normalised score is 5e-17, so the bound is reached but never exceeded.
  - One ternary hit, rounded to integers, has exact inertia (3,9,0). This is a new ternary counterexample with a general 3×2 weight matrix. Dropping x₃ from the same rows gives (2,10,0).
- **Arbitrary pencils** (L_CX composed with a random g ∈ GL₃): ternary weights beat the bound in 3 of 13 settings; binary weights in 0 of 5 settings (6 starts each), best score about 1e-16.
- **Exact (flint) tests:**
  - 650 random integer instances with arbitrary rational pencils, 1–3 columns, up to 4 rows, including rank-one rows as in the companion extension proof's §8.
  - 0 violations. The bound is attained in 237 of them, so it is sharp.
  - Ternary control: 38 of 60 integer perturbations of the companion extension proof's §8 example violate the bound.
- **Caution.** If L is a sum of point evaluations with μ positive weights, then pos(q) ≤ s·μ for any weights, ternary included. Such functionals cannot test Theorem 1 (see §6, mutation M1).

## 2. Theorem 2 and the counts

**Proof checked.**
- Lemma 3.1 is correct: the Tor sequence, the Euler characteristic of the Koszul complex, the duality (0:_A m)_j ≅ (A/mA)_{2d−j}*, and the vanishing criterion at c.
- Corollary 3.2 is correct: graded Nakayama, (mM_c)_i = m₁(M_c)_{i−1}, and (M_c)_d = m₁J_{d−1}.
- The counts r ≥ d + D²T(d), σ = d − DT(d−1) and r − σ ≥ DT(d) are correct.
- The pull-back argument is correct.

For my tests I used the identification Hom_S(J,A)₀ ≅ (J_{2d}/(J²)_{2d})* (via β ↦ L∘β on J_{2d}). This gives F(λ) = Σ_k ψ_k(λ)ᵀ Ḡ⁻¹ ψ_k(λ), so F can be computed on Hom directly, independently of N^⊥.

**Exact tests** (random integer Pfaffian matrices with the type's degree matrix; Hilbert function checked equal to the target in every case):
- **All 18 admissible types at 2d = 14 and all 48 at 2d = 16:**
  - at 4 real points c per type: Lemma 3.1 for i = 0, …, d+2, σ, dim m₁J_{d−1}, r ≥ d + D²T(d) and r − σ ≥ DT(d);
  - pos(F) and neg(F) on Hom_S(J,A)₀ (dimension up to 111);
  - 0 violations; the largest ratio pos(F)/bound is 0.50.
- **Small n₊ (the stringent case):** point-evaluation functionals at rational points on 1–4 lines plus extra points, with 1–2 positive weights, random U and a random non-orthogonal metric. 107 configurations at 2d = 8, 10, 12, 14: 0 violations.
- **Special real points c:**
  - complete intersections whose two low-degree generators are products of rational lines: (5,5,7), (3,7,7), (4,6,7) at 2d = 14 and (3,8,8), (6,6,7), (5,7,7) at 2d = 16;
  - 23 to 32 special points per type, including every rational common zero of the two low-degree generators. There all of J_{≤d−1} vanishes at c, while some element of J_d does not;
  - Lemma 3.1 and all counts are exact; 0 failures. Three degenerate draws (DT(d) = 0, or L a point evaluation) were excluded.

**Do the r elements factor through σ generators with binary coefficients?** Yes, by construction (Corollary 3.2(b)). I computed m₁J_{d−1} = l₁J_{d−1} + l₂J_{d−1} and σ independently, and the package checker verifies h_k = Σ m_ki a_i exactly on its instances.

## 3. §6(i): S-linearity and genericity

The image of β ↦ (β(h_k))_k from Hom_S(J,A)₀ to W is the set of φ ∈ N^⊥ whose λ_φ vanishes on (J²)_{2d}. So (i) is *equivalent* to U·J_d = (J²)_{2d}.
- The B′ control is exactly a U with U·J_d ≠ J_d·J_d.
- At points p ∈ M′, Proposition B forces D(T_pM) = N^⊥: D(T_pM) ⊂ N^⊥, ker D = ker dγ ⊂ U·J_d, and dim T_pM = N_{2d} − 1. Each D(v) comes from a curve in Gor(T), so the corresponding β is S-linear (su(t) lifts su).
- Hence U·J_d = (J²)_{2d} at every point of M′, so B′-type U cannot occur at the points the argument uses. Only points of M′ are used, and M′ is open dense in the (N_{2d}−1)-dimensional part of M. **Genericity is justified.**

Side observation (not needed): for 8 of 18 types at 2d = 14 and 30 of 48 at 2d = 16, a generic U ⊂ J_d of dimension d+1 has U·J_d ⊊ (J²)_{2d}. Theorem 2 still holds for all of them.

**(B2) strictness.** Theorem C needs (B2) in its strict form (negative *definite* on N). BDS Prop 3.3(2) states this. The printed proof of BDS Lemma 3.2 ("Rv = 0 since R ⪰ 0 on ker Q") skips a step, but the statement is true: from Q + εR ⪰ 0 on the whole space, a vector v with vᵀQv = vᵀRv = 0 lies in the kernel of the positive semidefinite form, so Rv = 0. The paper should state this one-line justification.

## 4. Direct falsification at 2d = 16, 18 (screening only)

- **Forms with m generic real zeros** (Gram matrices supported on the forms through the points, random positive definite Gram matrices):
  - 2d = 16, m ∈ {36, …, 0}: 30 forms; 2d = 18, m ∈ {45, …, 0}: 28 forms.
  - All are sums of d+1 squares. Whenever w ≥ d+2, they are even sums of d squares.
  - Control: at w = d+1 (unique Gram matrix), d squares fail (residual 2e-4 to 5e-5) and d+1 succeed (residual 1e-15).
- **Special point configurations** (conic, nodal cubic, 2–4 lines, complete-intersection grids): 46 forms at 2d = 16 and 46 at 2d = 18, all sums of d+1 squares. One numerical non-convergence at d+1 squares was an artifact: that same form had been found as a sum of d squares.
- **SDP over all metrics on U** (can (B2) hold for some metric?):
  - 2d = 14, all 18 types: no positive-definite metric works. For 11 types the SDP is infeasible. For 7 types τ* ≤ 1.2e-9, attained only at rank-1 or rank-2 metrics; these are degenerate one- or two-square limits from a kernel of Y ↦ M(Y), as in complete intersections.
  - 2d = 16, 8 of 48 types run: the same picture on the 5 reliable ones. 3 types carried a float syzygy-rank-gap warning and are discounted. This run is partial.
  - Positive control: a degenerate draw where L was a point evaluation gives τ* = 1/6, i.e. feasible, as it must be.

## 5. Logic

- **Sums of d squares.** The same count gives r − σ ≥ DT(d) − 1, so a contradiction would need DT(d) ≥ 2; Remark 7.5 is correct. I tested this at genuine 4-square wall points in int Σ₈, found by bisection plus Gauss–Newton refinement (2 clean seeds out of 4; the other 2 did not converge):
  - the differential has corank exactly 1 (σ_min ≈ 1e-17 against 4e-4);
  - T(3) = 10 and T(4) = 11 (exactly 4 zero singular values of the catalecticant, gap about 1e12), so DT(4) = 1;
  - the second-order form on the syzygies has 10 negative and 6 zero (Koszul) eigenvalues, so (B2) holds strictly;
  - n₊ = 1.
  - So Theorem C gives d·n₊ = 4 and the bound gives (d+1−DT)·n₊ = 4: equality. The method is sharp here and does not contradict Scheiderer. Attempts at d = 5 failed at setup, so that case is inconclusive.
- **Four or more variables.** The argument does not extend:
  - at a point of P^{n−1} the coefficient ring has n−1 ≥ 3 variables, where Theorem 1 is false;
  - a line instead of a point keeps binary coefficients but breaks the vanishing in Lemma 3.1;
  - Proposition 3 relies on the codimension-3 Buchsbaum–Eisenbud structure.
- **No bound below d+1** follows from anything in the argument.
- I also re-checked Proposition 3 in full: the formula, |Lo| ≠ ∅, the Pfaffian rank bound, the reduction to maximal minors, and the codimension-2 preimage giving a common zero.

## 6. Checker audit

- **Runs.** In the referee's scratch directory (identical sha256), `python3 -I`, `-I -O` and plain each give 88 checks, 0 failed, exit 0, byte-identical output, about 5 s each.
- **Code.** Standard library only (`sys`, `fractions`, `math.gcd`); no assert; a fixed LCG as the only pseudo-randomness; no file I/O; exit 1 if any check fails or none ran. The inertia routine is a correct congruence elimination.
- **Mutation tests** (in the referee's scratch directory):

| mutation | result |
|---|---|
| M2: Lemma 3.1 off by one at i = d | 4 FAIL (caught) |
| M3: degenerate pencil l₂ = l₁ | 13 FAIL (caught) |
| M4: inertia returns (neg, pos) | 4 FAIL (caught) |
| M6: Theorem 1 bound lowered to (σ−1)n₊ | 4 FAIL (caught) |
| M1: ternary weights in the 24 random [T1] instances | 0 FAIL: these instances do not test the binary hypothesis |
| M5: Theorem 2 bound lowered by n₊ | 0 FAIL: the [IDX] instances have slack |

- **Not checked by the checker:** the proofs, Lemma A, and the quoted theorems. Its [IDX] instances are complete intersections only, and it computes F on N^⊥ rather than on Hom; the two agree because it verifies U·J_d = J_d·J_d = (J²)_{2d} on those instances.

## Minor corrections
1. Add the one-line justification of (B2) strictness (the BDS Lemma 3.2 step); the paper depends on strictness through Theorem C.
2. State Hom_S(J,A)₀ ≅ (J_{2d}/(J²)_{2d})*, and that §6(i) is equivalent to U·J_d = (J²)_{2d}. This makes clear that B′ is exactly the non-generic case excluded by Proposition B.
3. Checker [T1]: replace the point-sum functionals with compositions of L_CX with g ∈ GL₃ and arbitrary pencils, since the current random instances are vacuous (M1).
4. Checker [IDX]: add non-complete-intersection types and an instance that attains the bound.
5. §6(ii): replace "the real point (0:0:1)" with "any real point c".
6. Theorem 2: say explicitly that dim J_d ≥ d+1 is implicit in the hypothesis.
7. Remark 7.3: Theorem 2 is checked on N^⊥, not on Hom. §10 cites probe files that are not in the package (screening only).

## Main files (in the referee's scratch directory)
- Library: `lib_rev2.py`
- Theorem 1: `t1_target.py`, `t1_pencil.py`, `t1_exact.py`, `t1_certify_hit.py`
- Theorem 2 and counts: `t2_types.py` (outputs `t2_adm14.txt`, `t2_adm16.txt`), `t2_points.py`, `t2_special_c.py`
- SDP screen: `t_lmi.py`, `t_lmi_fast.py`
- Direct falsification: `t4_minrank.py`, `t4_special.py`
- d-square walls: `t5_dwall.py`
- Checker copy and mutants: `run/`, `mutants/`

All my jobs are stopped.
