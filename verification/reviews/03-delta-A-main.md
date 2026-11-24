
**Verdict: ACCEPT WITH MINOR CORRECTIONS.**

Every requested change to the mathematics is made, and each new passage is correct. No statement changed. The only proof step replaced is the requested one: "(0:0:1)" became "any real point c" in §6(ii). The v2 checker gives the same output under `-I` and `-I -O`. What is left concerns the checker and presentation, and none of it touches the proof of Theorem 4:
- **[T1]:** the new instances do not detect ternary weights. A ternary-weight mutant still passes, so second-review item 3 is done in form only.
- **[A]:** this item does not run the Lemma A induction, although v2 §9 says it does.

## 0. Hashes

| item | sha256 |
|---|---|
| PYG_MAIN_v1.md | `7f5f789bbec4242dad82e40ebaf9ab62463ec828aedfc910b051009d4bb27aba` |
| PYG_MAIN_v2.md | `0e5ba302671e15e538ec29eaac6c448a47388bdeb49bdb49302e2253011fd369` |
| check_pyg_v1.py | `57319b4930352b2826ce3680594559f88e892727be457d3070b0affb1a2c8b54` |
| check_pyg_v2.py | `00b5726d2ae40f2141cb8c34a3dd36733b2f96414417e4646baac7c88661f416` |
| V2_NOTE.md | `8cc0c2c5bbd623e4d8c8ed62310e51d8b95954c31b21dc230bc1b6ddfb6736aa` |
| v2 output, `-I` and `-I -O` (byte-identical) | `2a74d96a8e789f9152d65da2ba74c5b301a624216ab9413321a67db4c6423a4c` (matches the recorded value) |
| v1 output, re-run | `f2eb84e82242be8e2b8da93f912d1a47a4c0883ac7c430e770f90be07c8176bd` (matches both referees) |
| accepted extension proof source | `416e641373d54a57af760980421fa1c068b32db052f9ffa1e81251ecc4e3b9ba` (recomputed; matches the v2 citation) |

## 1. What the diff touches

The diff is 125 lines.
- **Statements:** Theorems 1–4, Proposition 3, Lemma 3.1, Corollary 3.2, Lemma A and the quoted (B1)–(B4) and companion extension items are byte-identical. The one exception is Theorem 2, which gains a parenthetical "dim J_d ≥ d+1"; its content is unchanged.
- **Proofs:** §2, §3, §4, §6(i), §6(iii) and the proof of Lemma A are unchanged.
- **Everything else is additions:**
  - the (B1) and (B2) paragraphs;
  - the Hom paragraph;
  - one sentence each on Stanley and the affine dimension theorem;
  - Remark 7.3;
  - new §9/§10 text;
  - the Lemma A degree remark;
  - the revision note.

## 2. Correction status

| item | status | remark |
|---|---|---|
| first-review item 1 (B1) | DONE, correct | §3.1 |
| first-review item 2 (B2) local minimality | DONE, correct in substance | Q and R are undefined; "U ⊂ M" and "F" clash with U = span(h_k) and F(β)/F_W; the segment step is compressed |
| first-review item 3 companion extension citation | DONE, verified | full hash matches; the 5717↔416e diff is only the remark after Prop. B and the end of the Cor. B′ proof |
| first-review item 4 / second-review item 2 Hom identification | DONE, correct | optional: quote the isomorphism part of companion extension Lemma 3.1, which "exactly when" uses |
| first-review item 5 (optional) | DONE | Stanley named but not added to the bibliography |
| first-review item 6 (optional) | DONE, correct | |
| first-review item 7a: say [IDX] is not sharp | DONE in proof §9 | not marked in the checker output or its docstring |
| first-review item 7b: exact {6,6,6,6,10} instance | DONE, verified | Hilbert function (1,3,6,10,15,21,24,25,24,21,15,10,6,3,1) |
| first-review item 7c: exact run of Lemma A | **PARTIAL** | `item_A` only checks CᵀC = (x1²+x2²)I₂ for a C typed in by hand. No induction is run, and the "positive definite" test is the tautology `s == [1,0,1]`. §9's wording "an exact one-example run of the induction" is inaccurate |
| second-review item 1 strictness of (B2) | DONE, correct | |
| second-review item 3 [T1] | **DONE IN FORM, NOT IN EFFECT** | a ternary mutant passes (§4); §9's "test the strict binary hypothesis" is false |
| second-review item 4 [IDX] | **PARTIAL, disclosed** | one non-CI type added. Only the Theorem 1 column bound is attained (instance A: pos(q) = σn₊ = 1). No instance reaches the Theorem 2 bound (A gives 3 against 4), so the second report's M5 still passes |
| second-review item 5 "any real point c" | DONE, correct | |
| second-review item 6 dim J_d ≥ d+1 | DONE | |
| second-review item 7 N^⊥ vs Hom; probes screening-only | DONE, provenance wrong | the two probe files are labelled "referee-only records", but they are the author's own screening scripts in the author's working directory |

## 3. New mathematics, checked

### 3.1 (B1) argument
- A common zero z of the h_k is a singular point of p = Σh_k².
- At a non-real z, singularity gives 3 complex conditions, hence 6 real ones.
- These 6 are independent exactly when the two double points 2z and 2z̄ impose independent conditions in that degree, which happens from degree 3 on. In degree 2 the double line through z and z̄ breaks it.
- I checked this exactly at four non-real points (`b1_rank.py`): rank 5 in degree 2, rank 6 in every degree 3–8.
- The count is right: the incidence set has dimension 4 + (N−6) = N−2, so such forms have codimension ≥ 2, and so does their closure.
- Real zeros are excluded because p ∈ int Σ is strictly positive.
- The argument holds for any representation of p.
- The h₀ remark is right: BDS's display omits h₀.

**Correct.**

### 3.2 (B2) argument
These steps are all correct:
- F := im Φ_d ∖ cl(int im Φ_d) has dimension ≤ N−1 and does not meet M.
- cl(F) ∩ M ⊂ cl F ∖ F, so it has dimension ≤ N−2.
- Near a p outside cl(F), im Φ_d is one closed side of M. This uses that im Φ_d is closed (Φ_d is proper), which v2 does not state.

"Therefore Q + εR ⪰ 0" is valid but skips a step:
- q = p + εf lies on the open side.
- For g in im Φ_d near p, the segment [q,g] meets M at a point g′ with ‖q−g′‖ ≤ ‖q−g‖. So p is a local minimizer over im Φ_d, not only over the neighbourhood in M.
- The second-order expansion then gives the inequality.

The strictness one-liner fills exactly the gap in BDS's printed proof of Lemma 3.2. BDS write "Rv = 0 since R ⪰ 0 on ker Q", which only gives Rv ⊥ ker Q. The full step:
- Q ⪰ 0 and vᵀQv = 0 give Qv = 0.
- Q + εR ⪰ 0 and vᵀ(Q+εR)v = 0 give (Q+εR)v = 0, hence Rv = 0.

**Correct.** The presentation defects are those listed in §2.

### 3.3 Hom identification
The map is β ↦ L∘β on J_{2d}.
- **Well defined:** for u ∈ J_e and v ∈ J_{2d−e}, L(vβ(u)) = 0, so L∘β vanishes on (J²)_{2d}.
- **Injective:** by the perfect pairing.
- **Surjective:** given λ vanishing on (J²)_{2d}, define β(u) by L(gβ(u)) = λ(gu). This is well defined because gu ∈ (J²)_{2d} when g ∈ J, and it is S-linear.

The consequence "a lift exists for every φ ∈ N^⊥ ⇔ U J_d = (J²)_{2d}" is right. It needs the fact that the λ_φ fill (J_{2d}/U J_d)*, which companion extension Lemma 3.1 states. **Correct.**

### 3.4 Any real point c; Lemma A remark; Stanley; affine dimension theorem
- **Any real point c:** follows directly from (B1).
- **Lemma A remark:** Π_jj(t) = Σ_r|C_rj(t)|² bounds the degree of each column, so homogenizing reproduces Π.
- **Stanley:** codimension-3 Gorenstein h-vectors are SI-sequences, hence unimodal.
- **Affine dimension theorem:** intersect the graph of Y with C³ × D; every component has dimension ≥ 1.

All **correct.**

### 3.5 companion extension citation
The hash and the "differs only in…" claim were both re-verified by diff. Lemma 3.1, Prop. B and Thm. C are identical in both versions.

## 4. Checker runs and mutation tests

**Runs (Python 3.12.10):**
- `python3 -I` and `python3 -I -O`: both give 130 checks, 0 failed, exit 0, byte-identical output, about 55 s each.
- v1 re-run: 88 checks, 0 failed.
- The only v1 line missing from v2 is the replaced [T1] summary. v2 adds 44 lines:
  - [A]: 2
  - [T1]: 24 invertibility lines (4 distinct matrices, each checked 6 times) and 1 summary
  - A sharp-column check: 1
  - non-CI: 15
  - the count line: 1

**Static audit:**
- Imports only `sys`, `Fraction` and `gcd`.
- No assert, no try/except, no file I/O; the only randomness is a fixed LCG.
- Fail-closed: every failing mutant exits 1.

**New items as run:**
- [T1]: inertia (1,9,0) for all four g; the bound is attained in 9 of 24 instances.
- Non-CI instance, 2d = 14:
  - σ = 4, r = 5, r − σ = 1 = DT;
  - pos(q) = 44 ≤ 48;
  - pos(F|N^⊥) = 35 ≤ 84, against 96 at a wall;
  - U J_d = J_d J_d (48 = 48), which equals (J²)_{14} for this type.

| mutant | result |
|---|---|
| **M1** [T1] weights are random ternary forms | **passes, 130/0 — not detected** |
| **M1b** [T1] pencil weights plus c·l₃^k | **passes — not detected** |
| M1c [T1] rows replaced by the companion extension ternary rows | FAIL (caught) |
| M2 [T1] bound lowered to (s−1) | FAIL (caught) |
| M3 one g made singular | 6 FAIL (caught) |
| M3b degenerate pencil l₂ = l₁ | passes (still a legitimate binary family) |
| **M4** [IDX] Theorem 2 bound lowered by n₊ | **passes** (no [IDX] instance is sharp for Theorem 2) |
| M5 / M5b [IDX] Theorem 1 bound lowered / sharp check off by one | 5 FAIL / 1 FAIL (caught) |
| M6 non-CI matrix not antisymmetric | passes — equivalent mutant (only X[i][j] with i<j is ever read) |
| M6b / M6c non-CI generator perturbed / Pfaffian sign error | 2 FAIL each (caught) |
| M7 / M7b [A] wrong factor / wrong target | 2 FAIL each (caught) |
| M8 inertia returns (neg, pos) | 4 FAIL (caught) |

**Ternary rate (exact, `t1_ternary_rate.py`):**
- 1200 random ternary-weight instances on the four v2 functionals: **0 violate the bound**, and 467 attain pos = s.
- So random draws from this family cannot tell binary weights from ternary ones. The only sensitivity is still the single unchanged [NC3] control.
- **A fix that works:** for each g, transport the companion extension ternary rows by adj(g). Each g then gives (3,9,0), a violation, while the binary-stripped twin gives (1,11,0), within the bound. Verified exactly for all four g.

## 5. Minor corrections requested
1. **(B2) paragraph:**
   - define Q(a) = ‖Σa_kh_k‖² and R;
   - rename the local symbols U and F;
   - add the one-sentence segment argument, including that im Φ_d is closed;
   - optionally, write "Qv = 0 since Q ⪰ 0" in the strictness line.
2. **[T1]:** add the matched ternary/binary pairs, or delete the "tests the strict binary hypothesis" claim from §9 and the revision note.
3. **[A]:** run the induction exactly (Gaussian rationals are enough), or reword §9 to "checks the factor identity CᵀC = Π on one example". Drop the tautological positive-definiteness test.
4. **second-review item 4:** add an instance that reaches the Theorem 2 bound, or state that no [IDX] instance is sharp for Theorem 2. The non-CI one has slack too (35 against 84).
5. **Provenance:** in §9/§10, call the two probe files the author's screening scripts, not "referee-only records".
6. **Leftovers:**
   - remove the unresolved placeholder in revision-note item 1;
   - the obsolete review-status wording remains;
   - the header names `check_pyg.py`, while §9 names `check_pyg_v2.py`;
   - "hashes in a separate note": put the hashes in the file itself;
   - the checker docstring is still v1's.
7. **Optional:**
   - quote the isomorphism part of companion extension Lemma 3.1;
   - add a Stanley reference;
   - deduplicate the 24 invertibility checks.

Items 2–4 affect checker coverage only. The review-history text, including the revision note, must come out of any paper version.

## 6. Files in the referee's scratch directory
| file | sha256 |
|---|---|
| `check_pyg_v2.py`, `check_pyg_v1.py` | copies; hashes as in §0 |
| `out_I.txt`, `out_IO.txt` | `2a74d96a…` |
| `out_v1_I.txt` | `f2eb84e8…` |
| `mutate_v2.py` | `83d9f0e8d002b53fde0e23f82a6fdf8bd847935e612b0f3d08a41c17edbfc295` |
| `mutants_summary.txt` | `b42824b8496baf629f8bba519d9c585c527695b6b0665351dfaad2418e402aa8` |
| `mutants/` | 15 mutant sources with their outputs |
| `t1_ternary_rate.py` | `ee7bf022fc160dcab8c0783a77155ff3af1bd68ba752d4f066545fac1efe4eba` |
| `out_t1_ternary_rate.txt` | `daa263afa73b8c134441a4d43a2960d624fe335ba4ce3b2881d453db71080c4a` |
| `b1_rank.py` | `dd8c4137d6828c99938919c0abfc07c943ea2c946ff325b1bca8cf6fe5eebddd` |
| `out_b1_rank.txt` | `06f9f2dbad74aa3dcaf9492ee5117ee6e9db6a09cd58c294fb701b6e55dc12ae` |

