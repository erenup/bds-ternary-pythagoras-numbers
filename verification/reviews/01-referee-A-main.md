
# First referee report: py(3,2d) = d+1 for all d ≥ 2 (uniform proof package)

## Overall verdict: ACCEPT WITH MINOR CORRECTIONS

I find no mathematical gap in §§2–6 or Appendix A. Before reading the proof file I derived the argument myself from the framework, and my derivation matches the file step for step: the binary index lemma, the count over R[x1,x2], and the gain DT(d) closed off by Buchsbaum–Eisenbud.

The proof depends on its declared inputs: BDS (B1)–(B4), and the companion extension proof's Lemma 3.1, Proposition B and Theorem C. Both extension referees accepted those items, and I re-derived them here. Two of the BDS arguments it quotes are worded loosely in BDS itself (non-real base points; local minimality over im Φ_d). Both conclusions are correct and the fixes are standard. The paper should state them, because the final contradiction rests exactly on (B1) and (B2).

| Item | Verdict | Remark |
|---|---|---|
| Theorem 1 (incl. Lemma A) | **ACCEPT** | Lemma A's induction and the doubling identity are correct. The classical matrix Fejér–Riesz theorem also applies. |
| Lemma 3.1 / Cor. 3.2 (Tor count) | **ACCEPT** | Valid at every point c that is not a base point of J_d. |
| Theorem 2 | **ACCEPT** | Pure linear algebra; S-linearity of β is used correctly. |
| Proposition 3 | **ACCEPT** | Base point freeness alone forces DT(d) ≥ 1. |
| Theorem 4 | **ACCEPT WITH MINOR CORRECTIONS** | The logic is complete. Add the corrected (B1)/(B2) arguments and cite the companion extension proof. |
| **Overall** | **ACCEPT WITH MINOR CORRECTIONS** | Depends only on BDS (B1)–(B4) and the companion extension proof's Proposition B / Theorem C, all re-checked here. |

## 0. Hashes

`sha256sum -c SHA256SUMS`: all 5 files OK.

| File | sha256 |
|---|---|
| PYG_MAIN.md | `7f5f789bbec4242dad82e40ebaf9ab62463ec828aedfc910b051009d4bb27aba` |
| check_pyg.py | `57319b4930352b2826ce3680594559f88e892727be457d3070b0affb1a2c8b54` |
| refs/PYF_RESULTS.md | `5717f7faaa300542a20caf8f5accfb87b9a335ffee47556b1b7721d907165de5` |
| N01_key_idea.md | `1c5b75ab370f9703501709cee09edfbd5453269a5ca0701cb7138efc338c4855` |
| MILESTONE.md | `6ded29b46ce50649eb3d19710db800bc663c18cb0f97ac95e05d5469cdd23da5` |
| SHA256SUMS | `afe30a16dea053ed595f42a6956ccb45fcde9c4623dcc6d6f915ae225602a935` |
| Checker stdout (both runs) | `f2eb84e82242be8e2b8da93f912d1a47a4c0883ac7c430e770f90be07c8176bd` (same as MILESTONE) |
| Companion extension proof | `416e641373d54a57af760980421fa1c068b32db052f9ffa1e81251ecc4e3b9ba` |
| BDS v2 PDF | `ddb47b8de1afbb87d24dc222bee9cd24a525feec2beed0f1f78caf95518675b2` (same file the companion extension referees used) |

A `diff` of the companion extension proof against the earlier copy shows only two changes: a 3-line remark after Proposition B (about rotating h), and the last 4 lines of Corollary B′. Lemma 3.1, Proposition B (statement and proof) and Theorem C are identical in both. The uniform proof does not need the new remark.

## 1. My derivation before reading

At a wall, F_W = ΣQ̄_L on A_d^{d+1}, and Theorem C gives pos(F_W|N^⊥) = (d+1)n₊. To beat this, one must write F_W|N^⊥ as a pull-back of fewer than d+1 forms, each of index at most n₊.

The matrix version of the index lemma fails in three variables. For binary weights it holds, because Π = C*C with C a *square* complex matrix: the complexification of q is a sum of s pull-backs of H_L(w) = L(w̄w), each of index n₊.

The count, with ℓ₁, ℓ₂ the linear forms vanishing at c:
- (J : (ℓ₁,ℓ₂))_{e−2} = J_{e−2} for e ≤ d+2. Via the dual form, w∘F is a multiple of c^{[k]} and is killed by any u ∈ J_d with u(c) ≠ 0.
- So μ_e = 1 − D²T(e), σ = d − DT(d−1), and r − σ ≥ DT(d).

Where it could break:
1. A real factorization would need 2s rows, so the complex square factor (or the doubling trick) is essential.
2. β must exist on all of N^⊥. This is equivalent to U·J_d = (J²)_{2d}, i.e. the companion extension proof's Corollary B′ / Proposition B.
3. DT(d) = 0 does occur for Gorenstein h-vectors (BDS Lemma 4.9). So the last step needs an argument that DT(d) = 0 forces base points. I found this via Buchsbaum–Eisenbud: the low generators become the maximal minors of a k×(k−1) block, which generate an ideal of height ≤ 2.

The file does exactly this.

## 2. Are the BDS inputs quoted as BDS state them?

Yes:
- **(B1)**: Prop. 2.2 and its proof, and Prop. 3.3(1).
- **(B2)**: Prop. 3.1 and 3.3(2), with the same sign convention L = ⟨q−p,·⟩ and the equality case a_i ∈ I(L)_d.
- **(B3)**: Prop. 3.3(3). This correctly gives n₊ ≥ 1 and n₋ ≥ 1.
- **(B4)**: Prop. 3.3(4) and Lemma 3.4 (applied to −L).
- Lemma 2.1 and Sinn's codimension-1 result give a nonempty (N−1)-dimensional part of M. M is defined as BDS define it.

Two loose spots are in BDS's own text:

**(a) Non-real base points (proof of BDS Prop. 2.2).** BDS write that "the set of polynomials which vanish at both z and z̄ is codimension 2". As written this is not an argument: z depends on p, and every real form vanishes at non-real points. The correct argument:
- A common zero z of the h_k is a *singular* point of p = Σh_k².
- For fixed non-real z, being singular there is 6 independent real conditions (for 2d ≥ 3), and z ranges over a 4-dimensional set. So forms singular at some non-real point have codimension ≥ 2.
- Generic p in the (N−1)-dimensional M avoids that set. Real zeros are excluded by p ∈ int Σ.
- Also a typo: BDS write V_C(h₁,…,h_d) and omit h₀.

The conclusion (B1) is right, but the uniform proof's §6(iii) contradicts exactly this statement, so the corrected argument belongs in the paper.

**(b) Local minimality (BDS Prop. 3.1 → 3.3).** Prop. 3.1 gives a minimizer over U ⊂ M; Prop. 3.3 then perturbs inside im Φ_d. For generic p the two agree:
- F := im Φ_d ∖ cl(int im Φ_d) has dimension ≤ N−1 and does not meet M.
- So cl(F) ∩ M has dimension ≤ N−2, and near generic p, im Φ_d is the closed side of M.
- This gives Q + εR ⪰ 0 for all small ε, hence the strict form of (B2) that Theorem C needs.

## 3. Theorem 1 and Lemma A

**The classical theorem.** If P(t) is an s×s matrix polynomial of degree ≤ 2m, Hermitian and positive semidefinite for all real t, then P = Q*Q for an s×s matrix polynomial Q of degree ≤ m. Sources: Jakubovič (1970); Rosenblum–Rovnyak, *Hardy Classes and Operator Theory* (1985); the Dritschel–Rovnyak survey (2010); Hachez–Woerdeman (2007) for a constructive circle version. I give no theorem numbers because I did not re-check them, and the uniform proof does not rely on these sources.

**Does it apply to binary forms?** Yes:
- Dehomogenize at x₂ = 1.
- For mixed degrees (Π_ij of degree k_i + k_j), *any* factor automatically has column j of degree ≤ k_j, because Σ_r |Q_rj(t)|² t^{−2k_j} = Π_jj(t) t^{−2k_j} stays bounded as t → ±∞.
- So the columns homogenize correctly, and the classical theorem would give Lemma A directly.

**Lemma A, checked line by line.**
- det Π has degree 2K and a non-real zero τ; l and l̄ are coprime.
- m ≥ 1, by the constant positive definite block Π_ZZ.
- l divides (Πw)_i; l̄ divides (w*Π)_i; l·l̄ divides w*Πw.
- The inverse of E is as stated (I checked E(w/l) = e_{i₀}). The degrees of Π′ are right, Π′ is positive definite at real points, and K drops by one.
- Column i₀ of C′E has degree k_{i₀}.

**Theorem 1.** Step 0 (lower semicontinuity of pos) is right. In identity (2.1) and the doubling identity, the cross term is 2eᵀ(C₂ᵀC₁ − C₁ᵀC₂)e′ = 0. So q⊕q is the pull-back of Q_L^{⊕2s}. Remark (1) on quotients is right.

## 4. §6(i): the S-linear map β and companion extension Proposition B

- C¹ lifts u(t) ∈ J(t)_e exist because the rank is constant.
- The relation L(u′(0)g) = λ_φ(ug) makes β well defined, S-linear, and linear in φ, with β(h_k) = φ_k.
- I re-derived Prop. B: D(v) ∈ N^⊥; D(v) = 0 exactly when L₀′ ∈ ℝL; and ker dγ ⊂ U·J_d. Hence D maps onto N^⊥.

It is valid exactly where it is used: p ∈ M′ with h = σ(p).

My own equivalent form: Hom_S(J,A)₀ ≅ (J_{2d}/(J²)_{2d})*. So §6(i) is equivalent to U·J_d = (J²)_{2d}, which is the content of the companion extension proof's Corollary B′. The file is formally right that it "does not use Cor. B′", but the identity is the same. The checker's control B′ (a special U with U·J_d ≠ J_d·J_d) is consistent with this: such U cannot occur at points of M′.

## 5. Lemma 3.1 and the count

- The Tor sequence is exact on the left because S is free over R_c.
- The Koszul complex computes Tor, with Euler characteristic D²T(i).
- Tor₂ = (0 :_A m)_{i−2}, which is dual to (A/mA)_{2d−i+2}. It vanishes for i ≤ d+2 (use y^{e−d}·u).
- σ = d − DT(d−1) by graded Nakayama. The codimension of m₁J_{d−1} in J_d is 1 − D²T(d). So r ≥ d + D²T(d) and r − σ ≥ DT(d).
- This holds at every point that is not a base point of J_d. Only one real c is needed. Rotations within U keep the binary-coefficient form.

## 6. Proposition 3

- The identity 2·DT(d) = #Lo − #Hi − 1 is correct.
- **DT ≥ 0.** Lo is nonempty; the Hi×Hi block is zero; a rank bound then kills the Pfaffian. This is also Stanley's unimodality, which could be cited.
- **DT = 0.** The low generators are ±det Y_i, the maximal minors of Y. The rank-deficient locus has codimension 2 and is irreducible. Its preimage has a component of dimension ≥ 1 through 0, which gives a common zero.
- So base point freeness alone gives DT(d) ≥ 1. This is consistent with checker item [P3]: 2035 of 4079 h-vectors are flat (DT(d) = 0), and none of them is admissible.

## 7. Theorem 4

- pos(F_W|N^⊥) ≤ pos(F) ≤ (d+1−DT)n₊.
- Theorem C gives exactly (d+1)n₊, using strict (B2).
- With n₊ ≥ 1 from (B3) and DT ≥ 1 from Prop. 3 with (B1), this is a contradiction.
- d ≥ 3 is needed for BDS Lemma 2.1; d = 2 is Hilbert's theorem.

## 8. Sanity checks

- **Known cases.** The argument is uniform for d ≥ 3, so it reproves 2d = 6, 8, 10, 12 and 14 with no type enumeration, consistent with everything known.
- **Sums of d squares, where walls do exist.** The same count needs DT(d) ≥ 2 (Remark 7.5, which I re-derived). So the argument does not prove the false bound py ≤ d. It is also self-consistent: if T(d−1) = N_{d−1}, then DT(d) ≤ 1 automatically.
- **Quaternary forms.** S/(ℓ₁,ℓ₂) is 2-dimensional, so there is no gain (r = σ = 0 for d = 2), and a point of P³ would need ternary weights, where Theorem 1 is false. So it does not "prove" a false statement for py(4,4) = 5.
- **Three-variable weights.** I reproduced the companion extension proof's counterexample independently: Q_L inertia (1,9,0); ternary weights give (3,9,0), above the bound 2; binary weights give (1,11,0).
- **Real walls of d squares: inconclusive.** I tried to test the whole chain there numerically and abandoned it. The region of forms needing d+1 squares near forms through N_{d−1} points is extremely thin: adding ε|x|^{2d} already makes them sums of d squares for ε ≥ 3e−6 at 2d = 8 and ε ≥ 1e−3 at 2d = 10. The walls found were too ill-conditioned to draw any conclusion.

## 9. Checker

**Runs.** `python3 -I` and `python3 -I -O` on the copy used for this report (Python 3.12.10): both report **88 checks, 0 failed**, exit 0, byte-identical output.

**Audit.**
- Only `sys`, `fractions` and `math.gcd`; all arithmetic exact.
- No assert, no try/except, no I/O; deterministic.
- Exit is 1 if any check fails or none ran, so it fails closed. There are 8 negative controls.

**Mutation tests:**

| Mutant | Result |
|---|---|
| Theorem 1 bound replaced by (s−1)n₊ | FAIL |
| Lemma 3.1 formula perturbed | 4 FAIL |
| inertia pos/neg swapped | 4 FAIL |
| Proposition 3 identity sign changed | FAIL |
| special hyperplane B′ replaced by the generic one | the negative control fails |
| instance A perturbed | FAIL |
| **Theorem 2 bound tightened by one n₊** | **still passes** |

The last one is expected. The [IDX] instances are complete intersections where (B2) fails, so they are not walls, and pos(F) is far below the bound (3 ≤ 4, 19 ≤ 35, 28 ≤ 60). These checks are therefore consistency checks, not sharp certificates. The [T1] instances do attain the Theorem 1 bound.

**Not covered by the checker:** any of the proofs, Lemma A, Prop. B / Thm. C and the BDS inputs, Lemma 3.1 for non-complete-intersection ideals, and of course no real wall.

## 10. My own floating-point screening (not part of any proof)

- **Theorem 1:** 400 trials (d = 3–5, dense and low-n₊ functionals, s ≤ 4 columns of mixed degrees, up to 3s+2 rows). No violations; the bound is attained (excess 0).
- **Lemma A:** I implemented the induction literally and ran it on 60 random matrices. C*C matches Π to 7e−12, every division is exact to 2e−11, and column degrees are respected.
- **Theorem 2 and Lemma 3.1:** random Pfaffian ideals of 15 non-complete-intersection types, 2d = 12–16, two seeds each:
  - Lemma 3.1 and σ = d − DT(d−1) hold in all 30 runs; DT(d) is 1 or 2 throughout.
  - Theorem 2 holds in 60 of 60 cases, including adversarial U chosen to make r as large as possible. For example, type {4,4,6,6,10} with adversarial U gives r = 7 and pos(F) = 3 ≤ 21.


## 11. Novelty

- **arXiv.** The three papers citing BDS (2411.02208, 2506.13247, 2606.22401) do not treat py(3,2d). Keyword searches found only unrelated work, e.g. biquadratic fields and 2611.03057 on universality of monomial square forms over ℤ.
- **Hexagon.** All 1152 works: nothing on Pythagoras numbers or SOS length of ternary forms.
- **external catalogue.** No "Pythagoras" anywhere in the catalogue files, and no SOS-length entry.
- **Zenodo.** Only the three 2026-11-08 biquadratic/Segre records already known from the companion extension review (10.5281/zenodo.24055900, .24051362, .24036320), plus one on biquadratic number fields.
- **Conclusion:** I found no earlier proof or disproof of the conjecture for 2d ≥ 14. The result and its uniform argument appear new.

## 12. Corrections requested

1. **(B1):** give the corrected base-point argument from §2(a) instead of only citing BDS's sentence.
2. **(B2):** add the sentence on local minimality over im Φ_d from §2(b).
3. **Companion extension version:** cite the 416e6413… copy, or keep the note that the copy used differs only in the remark after Prop. B (not used) and the end of Cor. B′.
4. **Theorem 2:** name the space as Hom_S(J,A)₀ ≅ (J_{2d}/(J²)_{2d})*, and remark that §6(i) amounts to U·J_d = (J²)_{2d} at points of M′.
5. **Proposition 3 (optional):** cite Stanley's unimodality for DT ≥ 0 and the affine dimension theorem for the preimage step.
6. **Lemma A (optional):** add the observation that any factor automatically has the right column degrees.
7. **Checker:**
   - Say that [IDX] is not sharp.
   - Add an exact non-complete-intersection instance, e.g. {6,6,6,6,10}.
   - Add an exact run of Lemma A on one example.

## 13. Files (all in the referee's scratch directory)

- **Checker copy and outputs:** `check_pyg.py`, `out_I.txt`, `out_IO.txt` (f2eb84e8…).
- **Mutants:** `mutants/` (7 mutants with their outputs).
- **Screening scripts:**
  - `rv1_common.py` (20f3433a…)
  - `rv1_thm1.py` (de650d2f…)
  - `rv1_nc3.py` (bc80fcd6…)
  - `rv1_lemmaA.py` (d18bac28…)
  - `rv1_thm2.py` (408cc097…)
  - `run_thm2.sh` (81153727…)
  - `rv1_wall.py` (59f08fa7…, the abandoned wall test)
- **Screening outputs:** `out_thm1.txt` (89176a13…), `out_nc3.txt` (b77e292a…), `out_lemmaA.txt` (ffbed17e…), `out_thm2.txt` (8505e78e…).
- **Downloads:** `dl_bds/` (BDS PDF and text), `dl_novelty/`, `hex_fetch.py`.

