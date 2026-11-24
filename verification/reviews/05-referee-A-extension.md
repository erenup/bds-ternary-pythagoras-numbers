
# First referee report: py(3,14) = 8 (Theorem G) and py(X) ≤ 7 (Theorem F)

## Overall verdict: ACCEPT WITH MINOR CORRECTIONS

I found no mathematical gap. Every step of §§2–7 checks out line by line. The finite claims (type list, rule margins, Pfaffian structure, F6/F7 dimensions, the counterexample [CX3]) agree with my own independent code. All corrections concern presentation or citations; none changes a statement.

| Item | Verdict |
|---|---|
| 1. Framework (B1)–(B5) and the 18-type list at 2d = 14 | ACCEPT WITH MINOR CORRECTIONS |
| 2a. Rule D1 (13 types) | ACCEPT |
| 2b. Proposition E, type {5,5,7} | ACCEPT |
| 2c. Segre rule, {6,6,6,7,9} (and {5,5,5} at 2d = 12) | ACCEPT |
| 2d. Common-factor rule, {4,5,5,7,8,11,11} and {5,5,5,5,7,8,11,11,11} | ACCEPT (the checker only tests a stand-in condition) |
| 2e. Rule F reduction: J_7 is the image of the linear forms on X | ACCEPT |
| 3. Theorem F, steps F1–F8 | ACCEPT WITH MINOR CORRECTIONS |
| 4. Theorems A, C, D; Proposition B; Corollaries B′ and D1 | ACCEPT WITH MINOR CORRECTIONS |
| 4′. Only the scalar index lemma is used | Confirmed |
| 5. Checker | 48/48 pass, identical in both runs; exact and fail-closed; limited coverage |
| 6. Novelty | No earlier proof or claim of py(3,14) found |

## Hashes
- `sha256sum -c SHA256SUMS`: all OK.
- PYF_RESULTS.md: `416e641373d54a57af760980421fa1c068b32db052f9ffa1e81251ecc4e3b9ba`
- check_pyf.py: `5d9b3aabc934cd934bdcd04a3734d2e2317a349cecc7563483a5c5c8779b0479`
- MILESTONE.md: `536043bd77ee34421db65a4ed959cee421cefe199a352ac9b392b23f884a044e`
- SHA256SUMS: `c2dafe292e243de3ee8edc245aba56ffc604e60f2400c29d7ece0826b16fc155`
- Checker stdout (both runs): `9187b825c8746c6dcbf19c6a8d4fb86483628e9a3f787f8f5b0733a7b732323d`, the same value as in MILESTONE.
- BDS arXiv v2 PDF as downloaded: `ddb47b8d…`
- My scripts: `my_enum.py` (59157232…), `my_rules.py` (ce6834a0…), `my_cx3.py` (2233fa78…).

## 1. Framework and type list

The author's (B1)–(B5) match BDS v2 (Prop 2.2, 3.1, 3.3, Lemma 3.4, Prop 4.3, 4.8, bound (5), Thm 4.10), with three small issues:

- **Three generators of degree ≤ d.** BDS Prop 4.3(2) only rules out a degree sum greater than 2d+3. The author requires the sum to equal 2d+3, which is correct, but the case "sum < 2d+3" needs a one-line argument the text omits: the three generators form a base-point-free complete intersection with socle degree < 2d, which would put all of S_{2d} into J.
- **BDS's "22 types at 2d = 14".** The public BDS script tests `sum ≤ 2d+3`. That admits 4 extra types, which the argument above rules out: {4,4,6,8,12}, {4,6,6,8,10}, {5,5,5,8,11}, {5,5,6,8,10}. A copy of the checker with `!=` changed to `>` also prints 22. The paper should explain why it has 18 where BDS say 22.
- **Bound (5) and the set M.** BDS write "larger than" for bound (5); the author's "≥" is correct, and I re-derived the bound. §1 defines M as the boundary of int(im Φ_d); it should use BDS's ∂cl(int im Φ_d) ∩ int Σ.

**My own derivation of the list.** I enumerated Gorenstein Hilbert functions as SI-sequences (Stanley / Buchsbaum–Eisenbud), took D_min from the net third difference of T, and applied (i)–(v). Separately I enumerated Diesel partitions with pair cancellation. The two methods give the same Hilbert functions (26, 57, 120, 247, 502 for 2d = 8, …, 16) and the same D_min for every T.
- Admissible types: 1, 3, 7, **18**, 48 for 2d = 8, 10, 12, 14, 16.
- At 2d = 14 the list is identical to the author's. Rules: D1 for {3,7,7}, {4,4,7,7,12}, {4,6,7}, {4,7,7,7,9}, {5,5,7,7,7,9,11}, {5,5,7,7,8,8,11}, {5,6,6}, {5,6,7,7,9}, {5,7,7,7,7,9,9}, {5,7,7,7,8}, {6,6,7,7,7,9,9}, {6,6,7,7,8}, {6,7,7,7,7,7,9,9,9}; common factor ×2; E for {5,5,7}; F for {6,6,6,6,10}; Segre for {6,6,6,7,9}.
- Every one of the five conditions removes at least one type that the others keep. In particular the quoted Blekherman bound (v) is the only thing removing {4,4,4,7,8,12,12} (rule D1 would not).

## 2. Exclusion rules

- **D1.** The rule fires exactly when N_{d−q} − e ≥ 2. It removes exactly the 13 marked types. The remaining five have margins 1, −2, 1, 0, 1, so D1 does not reach them.
  - Side benefit: D1 alone handles 2d = 8 and 10, so the use of py(3,10) = 6 in the common-factor rule is not circular.
- **Proposition E.** Every step holds:
  - Γ = V(f₁, f₂) is reduced for generic J (via Corollary B′).
  - L = Σ w_z ev_z, because H_Γ(14) = 25.
  - The codimension of ev(S_7) is H_Γ(0) = 1 (Cayley–Bacharach).
  - μ₊ ≤ n₊ + 1.
  - Positive index: at most 2 for each real point with w > 0 (the form there is PSD), 0 for w < 0, at most 2 for each conjugate pair.
  - Conclusion: (d−2)n₊ ≤ 2, impossible for d ≥ 5.

  No matrix index inequality is used.
- **Segre.** The relation degrees are {8,10,11,11,11}, so there is no relation in degree ≤ 7. Hence J_7 = S₁⟨f₁,f₂,f₃⟩ ⊕ ℝf_*. py(P²×P²) = 6 holds (aCM, degree = codimension + 2), which gives 7 squares.
- **Common factor.** I checked the Buchsbaum–Eisenbud zero pattern mechanically. For every low generator, every perfect matching that avoids zero entries contains the quadric entry g joining the degree-7 and degree-8 generators: 2 matchings each in type 1, 6 each in type 2. A control (the Pfaffian of the degree-7 generator) has none containing g. So f_i = gΔ_i, J_7 = gW ⊕ ℝf_*, and py(3,10) = 6 gives 7 squares.
- **Rule F.**
  - From T: dim J_6 = 4, dim J_7 = 11, so there is exactly one linear relation and no degree-7 generator.
  - The l_i span S₁:
    - A one-term relation is impossible.
    - A two-dimensional span forces all of J in degree ≤ 9 to vanish at the real point (0:0:1), via the dual form.
  - So x₁F₁ + x₂F₂ + x₃F₃ = 0, and ψ maps R₁ onto J_7 (in fact isomorphically, 11 = 11). So J_7 is indeed the image of the linear forms on X, and Theorem F applies.

## 3. Theorem F

- **F1.** Correct.
  - The second-order step (implicit function theorem plus intermediate value theorem) works, including g₊(0) = g₋(0).
  - The facts U ⊂ K, rank ≤ 4 and K R₁ = ker Λ hold.
  - The no-rank-one argument holds: a rank-one matrix forces Λ ∝ ev_z with z real, contradicting indefiniteness.
  - The symmetry property holds.
  - "Largest r0" is never used.
- **F2 (commuting operators).** Correct.
- **F3.** Correct in both cases.
- **F4.** Correct. The cases dim L_A = 2 and 3 could be merged, since two slices of rank ≤ 1 already give a rank-one matrix.
- **F5 (support on a hyperplane section).** Correct. Please state that β₀ can be taken real; the common kernel is defined over ℝ, and F7 needs a real coordinate change.
- **F6.** Correct. I recomputed that the matrices killed by β₀ form an 8-dimensional space, so dim V_b ≤ 18.
- **F7.** Correct:
  - the coordinate change;
  - U = K;
  - the transfer of the (x × w) syzygies with weight (CᵀC)⁻¹;
  - the identity (gu)×(gv) = det(g)·g⁻ᵀ(u×v), verified exactly;
  - the averaging identity Σᵢ|x × eᵢ|² = 2|x|²;
  - F ≤ 0 on N + N′;
  - n′ is injective;
  - non-injective n gives (6.2).

  On the dimension of V_a: the set of traceless Z′ with Z′Θ symmetric has dimension 5, 5, 6 for Θ of rank 3, 2, 1. The author's "at most 6" for rank 2 is safe but not sharp, so actually dim V_a ≤ 15. V_b, at 18, is the family that matters.
- **F8.** Correct: r0 = 7, rank 4, and 18 + 28 = 46 < 47.
- **Plausibility.** By Blekherman–Sinn–Smith–Velasco, py(X) ≥ 7, so Theorem F is sharp.

## 4. Theorems A, C, D and related results

- **Theorem A.** Correct. I checked the Hurwitz–Radon family by hand (JX + XJ = 0), and C^T C = σI. The letter m is used for two different things.
- **Theorem C and Lemma 3.1.** Correct.
- **Proposition B.** Correct: D(v) lies in N^perp, ker D = ker dγ, and ker dγ ⊂ UJ_d.
- **Corollary B′.** Correct in substance, but it should spell out the real-versus-complex dimension step: a real semialgebraic set of real dimension ≥ dim_ℂ PGor(T) is Zariski dense in it.
- **Theorem D and Corollary D1.** Correct.
- **Scalar lemma only — confirmed.**
  - Theorem D pulls back a direct sum of G scalar forms.
  - Proposition E uses point evaluations.
  - Theorem F does not use Theorem A.
- **The matrix counterexample [CX3].** I recomputed it with my own matrix construction and an exact characteristic-polynomial inertia count. The forms have inertia (1,9,0) and (3,9,0), so the matrix version really is false. Each scalar piece has inertia (1,5,0), consistent with Theorem A.

## Minor corrections
1. Add the "sum < 2d+3" argument and the explanation of 18 vs. BDS's 22.
2. Use BDS's definition of M.
3. Spell out the real/complex dimension step in Corollary B′.
4. In F5, say β₀ is real; in F1, drop "largest r0".
5. In F7, rank-2 Θ gives exactly 5; in F4, the two cases can be merged.
6. Fix the double use of m in Theorem A.
7. In Rule F, the linear change of x is unnecessary.
8. In the checker, add the perfect-matching test for the common-factor types.

## 5. Checker results
- `python3 -I -O check_pyf.py` and plain `python3 check_pyf.py`, run in the referee's scratch directory with Python 3.12.10: both exit 0 with "48 checks, 0 failed". The two outputs are byte-identical.
- **Audit:**
  - Standard library only. Every division is between exact fractions, so no floats.
  - No assert, no try/except, no randomness. The inertia, rank and nullspace routines are exact.
  - It fails closed, and there are 13 negative-control lines.
- **Mutation tests** (in the referee's scratch directory):
  - Changing the expected rule for {6,6,6,6,10} makes it fail with exit 1.
  - Changing one matrix entry of the explicit [XE] example makes it fail.
  - Changing `!=` to `>` in the three-generator filter makes it fail, and the count becomes 22.
  - Swapping the inertia output makes it fail.
  - Perturbing one moment of the [CX3] functional by 1 still passes, which is expected because the counterexample is robust.
- **Covers:** the Hurwitz–Radon identities, the counterexamples, the type enumeration with its rule side conditions, the dimensions of R₁ and R₂, a regular point of Φ₇, the identities of F7, and the explicit [XE] functional.
- **Does not cover:** any of the proofs, the Pfaffian zero pattern, or the quoted theorems.

## 6. Novelty
- **arXiv.** Papers citing BDS: 2411.02208, 2506.13247, 2606.22401. None treats py(3,14). Keyword searches from Oct 2024 to Nov 2026 found nothing relevant. BDS themselves call 2d = 14 open.
- **Hexagon.** I fetched all 1147 works through the API; nothing relevant.
- **external catalogue.** Nothing on Pythagoras numbers or on sums of squares of ternary forms.
- **Zenodo.** Three single-author, unrefereed records from 2026-11-08 on biquadratic forms (Segre varieties): 10.5281/zenodo.24051362, .24055900 and .24036320. They use the same BDS boundary method with a similar classification of low-rank functionals. They do not touch ternary forms; at most they would give py(X) ≤ 8, which is weaker than Theorem F. They are worth citing as related work.
- **Conclusion:** py(3,14) = 8 is not previously known or claimed, and Theorem F appears new.

Sources: [arXiv 2410.17123](https://arxiv.org/abs/2410.17123), [BDS script repository](https://github.com/Alex-Dunbar/pythagoras-numbers-ternary-forms), [arXiv 2506.13247](https://arxiv.org/abs/2506.13247), [arXiv 2606.22401](https://arxiv.org/abs/2606.22401), [arXiv 2411.02208](https://arxiv.org/abs/2411.02208), and [Zenodo records](https://zenodo.org/api/records).

Files are in the referee's scratch directory:
- my_enum.py
- my_rules.py
- my_cx3.py
- out_IO.txt
- out_plain.txt
- mutants/
- dl_bds/
- dl_bdsgit/
- dl_novelty/
