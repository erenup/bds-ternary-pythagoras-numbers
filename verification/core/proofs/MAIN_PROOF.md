# Pythagoras numbers of ternary forms: py(3,2d) = d+1 for all d

This is a complete written proof. It uses published results and three statements from the companion extension proof;
the exact checker is `verification/core/checkers/final/FINAL_CHECKER.py` (what it checks: §9). Floating-point work is
screening only (§10).

Notation. `S = R[x1,x2,x3]`, `S_k` = forms of degree `k`, `N_k = dim S_k = (k+1)(k+2)/2` (`N_k = 0` for `k < 0`).
`Sigma_{2d}` = cone of sums of squares in `S_{2d}`; `Phi_d : S_d^{d+1} -> S_{2d}`, `Phi_d(h) = sum_k h_k^2`;
`py(3,2d)` = least `r` such that every element of `Sigma_{2d}` is a sum of `r` squares.
For `L in S_{2d}^*`, `L != 0`: `Q_L(a,b) = L(ab)` on `S_d`; `J = I(L)` = the Gorenstein ideal of `L`
(`J_e = {f in S_e : L(f S_{2d-e}) = 0}` for `e <= 2d`, `J_e = S_e` for `e > 2d`); `A = S/J`; `T(i) = dim A_i`
(so `T(i) = T(2d-i)`, `T(2d) = 1`, and the pairings `A_i x A_{2d-i} -> R`, `(a,b) -> L(ab)`, are perfect);
`DT(i) = T(i) - T(i-1)`, `D2T(i) = T(i) - 2T(i-1) + T(i-2)` (`T(i) = 0` for `i < 0`).
`(n_+, n_-)` = inertia of the nondegenerate form induced by `Q_L` on `A_d`.
For a real quadratic form `q`: `pos(q)`, `neg(q)` = positive, negative index.

## 0. Results

**Theorem 1 (binary index lemma).** Let `L in S_{2d}^*`, let `k_1..k_s` be integers with `0 <= k_i <= d`, and let
`Pi = (Pi_{ij})` be a symmetric `s x s` matrix whose entry `Pi_{ij}` is a form of degree `k_i + k_j` in **two**
linear forms `x1, x2` only, such that `Pi(x1,x2)` is positive semidefinite for all real `(x1,x2)`. Then the quadratic
form

  `q(e) = L( sum_{i,j} Pi_{ij} e_i e_j )`  on  `E = (+)_i S_{d-k_i}`

satisfies `pos(q) <= s * pos(Q_L)` and `neg(q) <= s * neg(Q_L)`.
(For weights `Pi` in three variables the statement is false: the extension proof, §8; checker item [NC3].)

**Theorem 2 (index bound).** Let `L in S_{2d}^*`, `L != 0`, `J = I(L)`, and assume that `J_d` contains a form that
does not vanish at some real point `c` of `P^2`. Let `h_0..h_d in J_d` be linearly independent (so the hypothesis
implicitly includes `dim J_d >= d+1`), `U = span(h_k)`, and let `beta` range over the `S`-linear maps `J -> A` of
degree `0`. Then the quadratic form

  `F(beta) = sum_{k=0}^d L( beta(h_k)^2 )`

has `pos(F) <= (d + 1 - DT(d)) n_+` and `neg(F) <= (d + 1 - DT(d)) n_-`, where `DT(d) = T(d) - T(d-1)`.

**Proposition 3.** Let `J = I(L)` be a Gorenstein ideal of `S` with socle degree `2d`, with minimal generators of
degrees `q_1..q_s`. Then `2 DT(d) = #{i : q_i <= d+1} - #{i : q_i >= d+2} - 1 >= 0`; and if `DT(d) = 0`, the
generators of degree `<= d+1` have a common zero in `P^2(C)`.

**Theorem 4 (main).** `py(3,2d) = d+1` for every `d >= 2`.
(Known before: `d+1 <= py(3,2d) <= d+2` [Sch]; equality `d+1` for `2d <= 12` [BDS]; `2d = 14` in the companion extension proof.)

The proof of Theorem 4 uses: the lower bound [Sch]; Hilbert's theorem for `2d = 4`; the boundary framework of
[BDS] (items (B1)–(B4) below); from the companion extension proof only Lemma 3.1, Proposition B and Theorem C (not Theorems A, D, F,
not Corollary B', not the enumeration of types); the Buchsbaum–Eisenbud structure theorem [BE]. The factorization
of positive definite matrices of binary forms that is needed for Theorem 1 is proved in Appendix A.
No case distinction over degree types is made.

## 1. Quoted results

[BDS] Blekherman, Dunbar, Sinn, *Pythagoras numbers for ternary forms*, arXiv:2410.17123 (Proc. AMS 2025).
[Sch] Scheiderer, *Sum of squares length of real forms*, Math. Z. 286 (2017).
[BE] Buchsbaum, Eisenbud, *Algebra structures for finite free resolutions, and some structure theorems for ideals of
codimension 3*, Amer. J. Math. 99 (1977).
[EXT] the companion extension proof. The version read for this file has sha256 `5717f7fa…165de5`; the refereed
version in the extension-proof reports has sha256
`416e641373d54a57af760980421fa1c068b32db052f9ffa1e81251ecc4e3b9ba`. The two differ only in a remark after the
statement of Proposition B and in the last lines of the proof of Corollary B'; Lemma 3.1, Proposition B (statement
and proof) and Theorem C, the only items used here, are the same in both.

**The framework of [BDS]** (quoted as in [EXT, §1]). Assume `py(3,2d) > d+1` for some `d >= 3`. Then
`M := boundary(closure(int(im Phi_d))) ∩ int(Sigma_{2d})` is nonempty and contains a semialgebraic set of dimension
`N_{2d} - 1` ([BDS, Lemma 2.1, proof of Prop. 2.2]). "Generic `p` in `M`" means: `p` in a suitable open dense
semialgebraic subset of the `(N_{2d}-1)`-dimensional part of `M`. For generic `p in M`:

* **(B1)** there are `h = (h_0..h_d)` with `p = sum_k h_k^2` such that `<h>_{2d} := sum_k h_k S_d` is a hyperplane of
  `S_{2d}`, equal to `T_p M`. Let `L in S_{2d}^*` be a functional with kernel `<h>_{2d}` and `J = I(L)`. Then
  `h_k in J_d`, `J_{2d} = ker L = <h>_{2d}`, and `U := span(h_k)` has no common zero in `P^2(C)`.
  ([BDS, Prop. 2.2, Prop. 3.3(1)].)
  For completeness, the base-point argument is as follows. A common zero `z` of the `h_k` is a singular point of
  `p = sum_k h_k^2`. For fixed non-real `z`, singularity imposes six independent real conditions when `2d >= 3`,
  while non-real `z` ranges over a four-dimensional real set. Thus forms singular at some non-real point have
  codimension at least two, and a generic `p` in the `(N_{2d}-1)`-dimensional part of `M` avoids them. Real zeros
  are excluded by `p in int(Sigma_{2d})`. This proves the asserted base-point freeness (and the BDS display should
  include `h_0` among the common-zero equations).
* **(B2)** the sign of `L` can be chosen such that `L(sum_k a_k^2) <= 0` for all `a in S_d^{d+1}` with
  `sum_k a_k h_k = 0`, with equality only if all `a_k in J_d`. ([BDS, Prop. 3.1, Prop. 3.3(2)].)
  Write `Q(a) = ||sum_k a_k h_k||^2` for the squared Euclidean norm on `S_{2d}` and
  `R(a) = -2 L(sum_k a_k^2)`, where here `L = <f, .>` is BDS Proposition 3.1's fixed functional, with `f`
  independent of `epsilon` and represented in the same inner product as `||.||`. With the functional in BDS
  Proposition 3.3, `L = <q-p, .> = epsilon <f, .>`, the second-order term is `4Q(a) + R(a)` in that scaled
  notation; equivalently, for the fixed `L` above it is `4Q(a) + epsilon R(a)`. Thus
  `4Q + epsilon R >= 0` gives `Q + epsilon R >= 0` after rescaling `epsilon`. The local-minimality point is that
  BDS Proposition 3.1 first minimizes over a neighborhood `mathcal U subset M`, whereas Proposition 3.3 perturbs
  inside `im Phi_d`. Choose a tubular neighbourhood of `p` in `M` with radius independent of `epsilon`, in which
  `M` is a smooth graph and `im Phi_d` is the closed side. In this neighbourhood,
  `B := im Phi_d \ cl(int im Phi_d)` has dimension at most `N_{2d}-1` and does not meet `M`; hence
  `cl(B) cap M` has dimension at most `N_{2d}-2`. Since `im Phi_d` is closed (`Phi_d` is proper) and `p` lies outside `cl(B)`, near `p` the set `im Phi_d` equals `cl(int im Phi_d)`, the closed side of the hypersurface `M`; the point `q = p + epsilon f` of BDS Prop. 3.1 lies on the open side. For `g in im Phi_d` near `p` the segment `[q,g]` meets `M` at some `g' in mathcal U` with `||q-g'|| <= ||q-g||`, so `p` minimizes `||q-g||` over `im Phi_d` near `p`. The second-order term of `||q - Phi_d(h+ta)||^2` is `4Q(a) + epsilon R(a)`, hence `Q + epsilon R >= 0` for all sufficiently small `epsilon > 0`. This is the strict local form of (B2) used
  by Theorem C. In the BDS Lemma 3.2 step, if v in Syz with L(sum a_k^2) = 0, i.e. v^T Q v = v^T R v = 0, then
  Qv = 0 because Q >= 0, and v^T(Q + eps R)v = 0 with Q + eps R >= 0 gives (Q + eps R)v = 0; hence Rv = 0,
  i.e. all a_k in J_d.
* **(B3)** neither `L` nor `-L` is nonnegative on `Sigma_{2d}`; hence `n_+ >= 1` and `n_- >= 1`.
  ([BDS, Prop. 3.3(3)].)
* **(B4)** the `h_k` are linearly independent. ([BDS, Prop. 3.3(4), Lemma 3.4].)

**From [EXT].** Let `W = A_d^{d+1}`, `F_W(phi) = sum_k L(phi_k^2)` (a nondegenerate form of inertia
`((d+1)n_+, (d+1)n_-)`), `Syz = {a in S_d^{d+1} : sum_k a_k h_k = 0}`, `N` = image of `Syz` in `W`,
`N^perp = {phi in W : sum_k L(phi_k a_k) = 0 for all a in Syz}`.

* **[EXT, Lemma 3.1].** For `phi in N^perp` there is a unique linear `lambda_phi : J_{2d} -> R` with
  `lambda_phi(sum_k a_k h_k) = sum_k L(phi_k a_k)` for all `a in S_d^{d+1}`; `phi -> lambda_phi` is linear.
* **[EXT, Theorem C].** By (B2), `F_W` is negative definite on `N`; hence `W = N (+) N^perp` and
  `pos(F_W | N^perp) = (d+1) n_+`.
* **[EXT, Proposition B].** There is an open dense semialgebraic subset `M'` of (the `(N_{2d}-1)`-dimensional part
  of) `M` such that for `p in M'` (and `h` the representation of `p` selected there) and every `phi in N^perp` there
  are `C^1` curves `t -> L_t in S_{2d}^*`, `t -> h(t) in S_d^{d+1}` (`|t| < eps`) with `L_0 = L`, `h(0) = h`, such
  that `J(t) := I(L_t)` has Hilbert function `T` for all `t`, `h_k(t) in J(t)_d`, `h_k'(0) = phi_k mod J_d`, and
  `lambda_phi = -L_0'` on `J_{2d}`.

Via `beta -> (L circ beta)|_{J_{2d}}`, there is a natural identification
`Hom_S(J,A)_0 ~= (J_{2d}/(J^2)_{2d})^*`. Consequently, the lift in §6(i) exists for every `phi in N^perp`
exactly when `U J_d = (J^2)_{2d}`. This is the same condition as [EXT, Corollary B']; Corollary B' is not otherwise
used here.

## 2. Proof of Theorem 1

*Step 0 (reduction to the definite case).* Put `Pi^eps = Pi + eps * diag( (x1^2 + x2^2)^{k_i} )`, `eps > 0`. It is
positive definite for real `(x1,x2) != 0`, its entries have the same degrees, and `q^eps -> q` coefficientwise as
`eps -> 0`. A subspace on which `q` is positive definite is positive definite for `q^eps` if `eps` is small; so
`pos(q) <= pos(q^eps)` for small `eps`, and the same for `neg`. Hence we may assume that `Pi(x1,x2)` is positive
definite for all real `(x1,x2) != 0`.

*Step 1 (factorization).* By Lemma A (Appendix A) there is an `s x s` matrix `C` whose `i`-th column consists of
forms of degree `k_i` in `(x1,x2)` with complex coefficients, such that `C^* C = Pi`, where `C^*` is the transpose of
`C` with complex conjugate coefficients. Write `C = C_1 + sqrt(-1) C_2` with real matrices `C_1, C_2` (their `i`-th
columns consist of real binary forms of degree `k_i`). Then
`C^* C = C_1^T C_1 + C_2^T C_2 + sqrt(-1) (C_1^T C_2 - C_2^T C_1)`, and since `Pi` is real,

  `(2.1)  C_1^T C_1 + C_2^T C_2 = Pi,   C_1^T C_2 = C_2^T C_1.`

*Step 2 (doubling).* Define the linear map `G : E (+) E -> S_d^s (+) S_d^s`,
`G(e, e') = (C_1 e - C_2 e', C_2 e + C_1 e')` (the `j`-th entry of `C_1 e` is `sum_i (C_1)_{ji} e_i in S_d`).
By (2.1), as polynomials,

  `|C_1 e - C_2 e'|^2 + |C_2 e + C_1 e'|^2 = e^T Pi e + e'^T Pi e' + 2 e^T (C_2^T C_1 - C_1^T C_2) e' = e^T Pi e + e'^T Pi e'`,

where `|v|^2 = sum_j v_j^2`. Applying `L`: `q(e) + q(e') = Q_L^{(+) 2s}(G(e,e'))`. So `q (+) q` is the pull-back of
`Q_L^{(+) 2s}`, whose positive index is `2s pos(Q_L)`. A pull-back does not increase the positive index, hence
`2 pos(q) <= 2s pos(Q_L)`; the same for `neg`. ∎

Remarks. (1) If `e_i` is changed by an element of `J_{d-k_i}`, then `e^T Pi e` changes by an element of `J_{2d}` and
the entries of `C_1 e`, `C_2 e` change by elements of `J_d`; so `q` and `G` are defined on `(+)_i A_{d-k_i}`, and
Theorem 1 holds there with `pos(q) <= s n_+`, `neg(q) <= s n_-`. (2) For `s = 1` this is the case "sum of two
squares" of the index lemma [EXT, Theorem A]. (3) Lemma A has no analogue for matrices of forms in three variables;
correspondingly the statement of Theorem 1 fails there ([EXT, §8]; checker item [NC3]).

## 3. Generators over a pencil

Let `J = I(L)` be a Gorenstein ideal with socle degree `2d`, `A = S/J`, and let `c` be a point of `P^2(R)`.
Choose coordinates with `c = (0:0:1)`; put `R_c = R[x1,x2]`, `m = (x1,x2) R_c`, `m_1 = <x1,x2>` (the linear forms
vanishing at `c`), `y = x3`.

**Lemma 3.1.** Let `0 <= i <= 2d+2`, and suppose that some element of `J_{2d-i+2}` does not vanish at `c`
(for `i <= 1` this is automatic, because `J_e = S_e` for `e > 2d`). Then `dim J_i / m_1 J_{i-1} = 1 - D2T(i)`.

*Proof.* `S = R_c[y]` is a free `R_c`-module. Tensoring `0 -> J -> S -> A -> 0` with `R = R_c/m` over `R_c` gives the
exact sequence of graded vector spaces

  `0 -> Tor_1^{R_c}(A,R) -> J/mJ -> R[y] -> A/mA -> 0`,

and `(J/mJ)_i = J_i/m_1 J_{i-1}`. The Koszul complex `0 -> A(-2) -> A(-1)^2 -> A -> 0` of `(x1,x2)` computes
`Tor^{R_c}(A,R)`; its Euler characteristic in degree `i` is `T(i) - 2T(i-1) + T(i-2) = D2T(i)`, and its homology
groups in degree `i` are `(A/mA)_i`, `Tor_1(A,R)_i`, `(0 :_A m)_{i-2} = {g in A_{i-2} : x1 g = x2 g = 0}`. Hence

  `dim (J/mJ)_i = dim Tor_1(A,R)_i + 1 - dim (A/mA)_i = 1 - D2T(i) + dim (0 :_A m)_{i-2}`.

By the perfect pairings, `g in A_j` satisfies `x1 g = x2 g = 0` if and only if `g` is orthogonal to
`m_1 A_{2d-j-1}`; so `dim (0:_A m)_j = dim (A/mA)_{2d-j}`. Finally `(A/mA)_e = S_e/(J_e + m_1 S_{e-1})` is `0` if and
only if some element of `J_e` has a nonzero coefficient of `y^e`, i.e. does not vanish at `c`. Apply this with
`j = i-2`, `e = 2d-i+2`. ∎

**Corollary 3.2.** Suppose some `u in J_d` has `u(c) != 0`. Then `dim J_i/m_1 J_{i-1} = 1 - D2T(i)` for
`0 <= i <= d+2`. Consequently, with `M_c` the `R_c`-submodule of `J` generated by `J_0 + ... + J_{d-1}`:
(a) `M_c` is minimally generated by `sigma := sum_{i=0}^{d-1} (1 - D2T(i)) = d - DT(d-1)` homogeneous elements
`a_1..a_sigma`, `a_i in J_{d-k_i}`, `k_i >= 1`;
(b) `(M_c)_d = m_1 J_{d-1}` has dimension `dim J_d - 1 + D2T(d)`, and every element of it has the form
`sum_i m_i a_i` with `m_i` a binary form of degree `k_i` in `x1, x2`.

*Proof.* `y^{e-d} u in J_e` does not vanish at `c` for `e >= d`, so Lemma 3.1 applies whenever `2d-i+2 >= d`.
(a): `(M_c)_i = J_i` for `i <= d-1`, so `(M_c/mM_c)_i = J_i/m_1 J_{i-1}` for `i <= d-1`, and `(M_c/mM_c)_i = 0` for
`i >= d` because `M_c` is generated in degrees `<= d-1`; apply the graded Nakayama lemma, and
`sum_{i=0}^{d-1} D2T(i) = DT(d-1)`. (b): `(M_c)_d = sum_{k>=1} (R_c)_k J_{d-k} = m_1 J_{d-1}`, and
`dim J_d/m_1 J_{d-1} = 1 - D2T(d)`; the last statement holds because the `a_i` generate `M_c` over `R_c`. ∎

## 4. Proof of Theorem 2

Let `c` be the real point of the hypothesis, coordinates as in §3, `a_i`, `k_i`, `sigma` as in Corollary 3.2.
Put `U_c = U ∩ m_1 J_{d-1}` and `r = dim U_c`. Since `U` and `m_1 J_{d-1}` are subspaces of `J_d`,

  `r >= (d+1) + (dim J_d - 1 + D2T(d)) - dim J_d = d + D2T(d)`,  so  `r - sigma >= D2T(d) + DT(d-1) = DT(d)`.

The form `F` depends only on the Euclidean structure of `U` for which `(h_k)` is orthonormal: if `h' = hO` with
`O` a constant orthogonal matrix, then `sum_k L(beta(h'_k)^2) = sum_k L(beta(h_k)^2)`. So we may assume that
`h_0..h_{r-1}` is a basis of `U_c`. By Corollary 3.2(b), `h_k = sum_i m_{ki} a_i` for `k < r`, with `m_{ki}` real
binary forms of degree `k_i` in `(x1,x2)`. Let `Mc = (m_{ki})`, an `r x sigma` matrix, and `Pi = Mc^T Mc`;
`Pi_{ij} = sum_{k<r} m_{ki} m_{kj}` is a binary form of degree `k_i + k_j`, and `Pi` is positive semidefinite at
real points. For an `S`-linear `beta` of degree 0 put `e_i = beta(a_i) in A_{d-k_i}`. Then
`beta(h_k) = sum_i m_{ki} e_i` for `k < r`, and

  `F(beta) = q(e) + sum_{k=r}^d L( beta(h_k)^2 )`,  `q(e) = L(e^T Pi e)`.

Thus `F` is the pull-back, under the linear map `beta -> ((beta(a_i))_i, (beta(h_k))_{k>=r})`, of
`q (+) Q_L^{(+)(d+1-r)}` on `(+)_i A_{d-k_i} (+) A_d^{d+1-r}`. By Theorem 1 (Remark (1)), `pos(q) <= sigma n_+`.
Therefore `pos(F) <= (sigma + d + 1 - r) n_+ <= (d + 1 - DT(d)) n_+`, and the same for `neg`. ∎

## 5. Proof of Proposition 3

By [BE] the minimal free resolution of `A` is
`0 -> S(-2d-3) -> (+)_i S(-p_i) -> (+)_i S(-q_i) -> S -> A -> 0`, `p_i = 2d+3-q_i`, `s` odd; the middle map is an
alternating `s x s` matrix `X` with `X_{ij}` a form of degree `2d+3-q_i-q_j` (zero if this number is `<= 0`), and
the generator of degree `q_i` is, up to a nonzero constant, the Pfaffian of `X` with row and column `i` deleted.

*The formula.* The Hilbert series gives `(1-t)^3 sum_k T(k) t^k = 1 - sum_i t^{q_i} + sum_i t^{p_i} - t^{2d+3}`,
hence `D2T(k) = 1 - #{q_i <= k} + #{p_i <= k}` for `0 <= k <= 2d+2`. For `k = d+1`: `#{p_i <= d+1} = #{q_i >= d+2}`,
and `D2T(d+1) = T(d+1) - 2T(d) + T(d-1) = -2 DT(d)` by the symmetry of `T`. With `Lo = {i : q_i <= d+1}`,
`Hi = {i : q_i >= d+2}` this reads `2 DT(d) = |Lo| - |Hi| - 1`.

*`DT(d) >= 0`.* `Lo` is not empty: otherwise `J_i = 0` for `i <= d+1`, so `T(d+1) = N_{d+1} > N_{d-1} >= T(d-1)`,
contradicting `T(d+1) = T(d-1)`. For `i, j in Hi` the number `2d+3-q_i-q_j` is `<= -1`, so the block `X_{Hi,Hi}` is
zero. Suppose `|Hi| >= |Lo| + 1` and let `i in Lo`. The alternating matrix obtained from `X` by deleting row and
column `i` has even size `2n = |Lo| - 1 + |Hi|` and a zero principal block of size `|Hi| > n`; its rank is at most
`2(2n - |Hi|) < 2n`, so its determinant and its Pfaffian vanish. Then the minimal generator of degree `q_i` would be
zero, which is absurd. As `|Lo| + |Hi| = s` is odd, `|Hi| <= |Lo| - 1`, i.e. `DT(d) >= 0`.
This is also the relevant instance of Stanley's unimodality theorem for Gorenstein Hilbert functions.

*The case `DT(d) = 0`.* Then `|Hi| = |Lo| - 1`, and `|Lo| >= 2` because `s >= 3`. For `i in Lo` the matrix obtained
by deleting `i` has the block form `[[*, Y_i], [-Y_i^T, 0]]` with `Y_i` the square matrix `X_{Lo \ i, Hi}`, and its
Pfaffian is `± det Y_i`. So the generators of degree `<= d+1` are, up to nonzero constants, the maximal minors of
the `|Lo| x (|Lo|-1)` matrix `Y = X_{Lo,Hi}`, whose entries are forms of positive degree or zero. Let `D` be the
variety of complex `|Lo| x (|Lo|-1)` matrices of rank `<= |Lo| - 2`; it is irreducible of codimension 2. The set
`Z = {x in C^3 : Y(x) in D}` contains `0`, so it is nonempty, and every component of `Z` has dimension `>= 3 - 2 = 1`.
`Z` is stable under scalar multiplication (`Y(t x)` is obtained from `Y(x)` by multiplying rows and columns by
nonzero scalars, since the entries of `Y` are homogeneous of degrees `2d+3-q_i-q_j`). Hence `Z` contains a point
`x != 0`, and all maximal minors of `Y`, i.e. all generators of degree `<= d+1`, vanish at the corresponding point
of `P^2(C)`. The existence of a positive-dimensional component through the origin uses the affine dimension theorem
for the preimage of the codimension-two determinantal locus. ∎

## 6. Proof of Theorem 4

`py(3,2d) >= d+1` by [Sch]; `py(3,4) = 3` (Hilbert). Let `d >= 3` and assume `py(3,2d) > d+1`. Take `p in M'`
(§1), with `h`, `L`, `J`, `U`, `N`, `N^perp` as in §1 and the sign of `L` as in (B2); (B1)–(B4) hold.

*(i) For every `phi in N^perp` there is an `S`-linear map `beta = beta_phi : J -> A` of degree 0, depending linearly
on `phi`, with `beta(h_k) = phi_k` for all `k`.* Take the curves `L_t`, `h(t)` of Proposition B. For `u in J_e`,
`e <= 2d`, choose a `C^1` curve `u(t) in J(t)_e` with `u(0) = u` (possible: `J(t)_e` is the kernel of the map
`S_e -> S_{2d-e}^*`, `v -> L_t(v .)`, which depends `C^1` on `t` and has constant rank), and put
`beta(u) = u'(0) mod J_e`. Differentiating `L_t(u(t) g) = 0` (`g in S_{2d-e}`) at `t = 0` gives
`L(u'(0) g) = -L_0'(u g) = lambda_phi(u g)`, because `u g in J_{2d}`. By the perfect pairing `A_e x A_{2d-e} -> R`,
the class `beta(u) in A_e` is determined by `lambda_phi`; so it does not depend on the lift, it is linear in `u` and
in `phi`, and `beta(s u) = s beta(u)` for `s in S` (both sides pair with `g` to `lambda_phi(s u g)`). Put
`beta = 0` on `J_e`, `e > 2d`. Since `h_k(t)` is a lift of `h_k`, `beta(h_k) = h_k'(0) = phi_k`.

*(ii)* By (i), `F_W(phi) = sum_k L(phi_k^2) = F(beta_phi)` for `phi in N^perp`, where `F` is the form of Theorem 2
for `(L, h)`; so `F_W | N^perp` is the pull-back of `F` under the linear map `phi -> beta_phi`, and
`pos(F_W | N^perp) <= pos(F)`. Theorem 2 applies: the `h_k` are in `J_d` and independent ((B1), (B4)), and
`U ⊂ J_d` has no common zero (B1), so at any real point `c` some element of `J_d` does not vanish. Hence
`pos(F_W | N^perp) <= (d + 1 - DT(d)) n_+`.

*(iii)* By [EXT, Theorem C], `pos(F_W | N^perp) = (d+1) n_+`, and `n_+ >= 1` by (B3). Hence `DT(d) <= 0`.
By Proposition 3, `DT(d) >= 0`, so `DT(d) = 0`, and then the generators of `J` of degree `<= d+1`, hence all elements
of `J_d ⊃ U`, have a common zero in `P^2(C)`. This contradicts (B1). ∎

## 7. Remarks

1. *What the argument says.* A wall forces the Hessian form to have positive index `(d+1) n_+` on the tangent space
   of `Gor(T)`. For any real point `c`, the `d+1` squares `h_k^2` can be regrouped: at least `d + D2T(d)` of the
   `h_k` (after a rotation) are combinations, with coefficients in the two linear forms vanishing at `c`, of only
   `d - DT(d-1)` elements of `J` of lower degree, and for such binary coefficient matrices the index lemma counts
   columns, not rows. The gain is `DT(d) = T(d) - T(d-1)`, which is positive as soon as `J_d` is base point free.
2. Corollary D1 of the extension proof is the special case of one generator `f in J_q` and weights in all three variables
   (where only the scalar index lemma is available). The rules of the extension proof §7 (D1, E, Segre, common factor, F) and the
   enumeration of types are not needed for Theorem 4.
3. Theorem 2 is a statement of linear algebra about `(L, U)`; the final checker tests it exactly on explicit rational
   data, including an example with `n_+ = 1` (item [IDX]). Those tests compute the form on `N^perp` inside
   `A_d^{d+1}` (equivalently, after quotienting by `J_d^{d+1}`), not directly on `Hom_S(J,A)_0`; the identification
   above explains why the two spaces agree when `U J_d = (J^2)_{2d}`. None of the current generic [IDX] instances
   attains either final Theorem 2 index bound; the exact sharp check is for the Theorem 1 column bound only.
4. For any `(d+1)`-dimensional `U ⊂ J_d` and any line `l`: `dim(U ∩ l J_{d-1}) >= DT(d)` (same dimension count);
   so if `DT(d) >= 1`, the forms `h_k` restricted to any line are linearly dependent. Not needed.
5. *The count is sharp in the expected way (sanity check, not needed).* For a subspace `U ⊂ J_d` of dimension `r'`
   the same computation gives `r - sigma >= r' - d - 1 + DT(d)`, so the argument of §6 would exclude a wall for sums
   of `r'` squares only if `DT(d) >= d + 2 - r'`. For `r' = d+1` this is `DT(d) >= 1`, which Proposition 3 provides;
   for `r' = d` it would require `DT(d) >= 2`, which is not automatic — in accordance with `py(3,2d) >= d+1`.

## 8. Dependencies to be refereed

* §2–§5 and Appendix A are self-contained apart from [BE] (§5) and standard facts (graded Nakayama lemma, `Tor`
  via the Koszul complex, dimension of fibres/preimages, irreducibility and codimension of determinantal varieties).
* §6 uses (B1)–(B4) from [BDS] exactly as the companion extension proof did (both referee reports of the extension proof confirm the quoted
  statements); [EXT] Lemma 3.1, Proposition B, Theorem C. It does not use the list of degree types, Diesel's
  theorem beyond what Proposition B uses, Corollary B', Theorems A, D, F of the extension proof, or any result on Pythagoras
  numbers of other varieties.
* Points a referee should test first:
  (a) §6(i): the `S`-linear map `beta` with `beta(h_k) = phi_k` (it rests on [EXT, Proposition B]), and the equality
      `beta(h_k) = sum_i m_{ki} beta(a_i)` used in §4;
  (b) §2, Steps 1–2, and Lemma A (degrees of the columns of `C`; the identity (2.1));
  (c) Lemma 3.1 (the `Tor` computation and the vanishing of `(0 :_A m)_{i-2}`);
  (d) the count `r >= d + D2T(d)` and `sigma = d - DT(d-1)` in §4;
  (e) Proposition 3;
  (f) the inputs (B2) [BDS, Prop. 3.3(2)] and [EXT, Theorem C], which give `pos(F_W | N^perp) = (d+1) n_+`.

## 9. What the checker verifies (exact, Python standard library)

`verification/core/checkers/final/FINAL_CHECKER.py`: the original 88 checks plus exact v3 coverage (output identical with and without `-I -O`).
Checker sha256: `0a3f8c6ed815f73c163694c3410e132c60681ac423a7b6627bb06d7e0b1da751`.
Byte-identical output sha256: `772630117a7211438a0a9365527b317529936af280f740376a53810401603f8e`.

* [LA] self-test of the exact linear algebra (rank, kernel, intersection, inertia).
* [P3] for all 4079 Gorenstein h-vectors of codimension `<= 3` with `2 <= d <= 10` (enumerated as SI-sequences): the
  degree set read off from the Hilbert series is self-dual, and `2 DT(d) = #{q_i <= d+1} - #{q_i >= d+2} - 1`;
  the number of admissible degree types (conditions (i)–(v) of the extension proof §1) is 1, 3, 7, 18, 48, 116, 272 for
  `2d = 8, ..., 20`, and every admissible type has `DT(d) >= 1`. (Theorem 4 does not use this enumeration.)
* [GEN] Lemma 3.1 / Corollary 3.2 on two explicit complete intersections (types (3,4,4), (4,4,5)) and two pencils
  each: `dim J_i/m_1 J_{i-1} = 1 - D2T(i)` for `1 <= i <= d+2`, `sigma = d - DT(d-1)`,
  `dim m_1 J_{d-1} = dim J_d - 1 + D2T(d)`.
* [ID] (2.1) and the doubling identity of §2, Step 2, for an explicit pair `(C_1, C_2)`.
* [T1] Theorem 1 on explicit data: the functional of [EXT, §8] with `pos(Q_L) = 1`, composed with several explicit
  matrices `g in GL_3`, and arbitrary exact binary pencils in the transformed coordinates. Four matched pairs
  transport the [EXT, §8] ternary rows by `adj(g)` (exact inertia `(3,9,0)`, violating the binary bound) and use
  their binary-stripped twins (exact inertia `(1,11,0)`, within the bound); thus a ternary-weight mutant fails.
  The original binary and ternary negative controls remain, and the point-sum regression is retained separately as
  a legacy sanity check, not as evidence for [T1].
* [IDX] Theorem 2 with exact inertia on complete intersections and non-complete-intersection Gorenstein ideals: A = type
  (3,4,4) with `n_+ = 1`, `U = J_4` (two Euclidean structures); B = type (4,4,5), `U` a general hyperplane of `J_5`;
  C = type (5,5,5), `U` of codimension 2 in `J_6`; and an exact non-complete-intersection type `{6,6,6,6,10}`.
  In each case: `r`, `sigma`, the matrix `Mc`, the inertia of `q`, of `F` on the syzygies and on `N^perp`,
  `dim N^perp = N_{2d} - 1 - dim(U J_d)`, and the inclusion "projection of `N^perp` in the image of `Mc`".
  The exact `(3,4,4)` [IDX] instance is sharp only for the Theorem 1 column bound; none of the current generic [IDX]
  instances reaches the final Theorem 2 bound. The complete-intersection final [IDX] inequalities are consistency
  checks, while the non-complete-intersection instance supplies the requested exact non-CI coverage.
* [A] one exact Gaussian-rational example checks the factor identity `C^T C = Pi` and the prescribed column degrees;
  it does not claim to execute the full Lemma A induction.
* [NC] negative controls, among them: [NC3] weights in three variables violate the bound of Theorem 1 (the example
  of [EXT, §8]); B' = type (4,4,5) with a special hyperplane `U` for which `U J_d != J_d J_d`: there the inclusion
  "projection of `N^perp` ⊂ image of `Mc`" fails (so step (i) of §6 really uses Proposition B).

Not machine-checked: the proofs themselves and the quoted theorems. The probe filenames cited in earlier review notes
are the author's screening scripts, are not part of this package, and are screening only rather than proof inputs.

## 10. Screening (floating point; not part of any proof)

The author's screening scripts (not distributed in this package)
report that, for random Pfaffian ideals of all admissible types with `2d <= 14` and several types with
`2d = 16`: Lemma 3.1, the counts of §4, the inclusion of the projection of `N^perp` in the image of `Mc` (whenever
`U J_d = (J^2)_{2d}`), and the inequalities of Theorems 1 and 2 hold; the bound of Theorem 1 is nearly attained
(e.g. type {6,6,6,6,10}: `pos(q) = 51 <= 52 = sigma n_+`, while the number of rows would give 65).
The second author screening script reports complete intersections with prescribed signs of the residue weights, signatures from
`(1,9)` to `(10,0)`: `pos(F|N) >= DT(d) n_+` in all cases (e.g. `n_+ = 1`: inertia of `F|N` is `(2,19)`).

## Appendix A. Factorization of positive definite matrices of binary forms

For a matrix `C` of forms with complex coefficients, `C^*` denotes the transpose of the matrix obtained by
conjugating all coefficients. For real `a`, `C^*(a)` is the conjugate transpose of `C(a)`.

**Lemma A.** Let `k_1..k_s >= 0` be integers and let `Pi = (Pi_{ij})` be an `s x s` matrix, `Pi_{ij}` a form of degree
`k_i + k_j` in `(x1,x2)` with complex coefficients, with `Pi^* = Pi`, such that the hermitian matrix `Pi(a)` is
positive definite for every `a in R^2 \ {0}`. Then there is an `s x s` matrix `C`, whose `i`-th column consists of
forms of degree `k_i` in `(x1,x2)` with complex coefficients, such that `Pi = C^* C`.

After dehomogenizing at `x2 = 1`, any polynomial factor automatically has column `j` of degree at most `k_j`, since
the diagonal entry `Pi_{jj}(t) t^{-2k_j}` remains bounded as `t -> +/- infinity`. Thus the columns homogenize with
the required degrees; no additional degree restriction is being imposed on the factorization.

(This is a graded form of the matrix Fejér–Riesz, or polynomial spectral factorization, theorem, which is classical;
see e.g. Youla, IRE Trans. Inform. Theory 7 (1961); Jakubovič, Soviet Math. Dokl. 11 (1970); Djoković, J. Algebra
43 (1976). These references are given for orientation only: they were not re-checked for this file, and nothing
below depends on them.)

*Proof.* Induction on `K = sum_i k_i`. If `K = 0`, `Pi` is a constant positive definite hermitian matrix, and `C` can
be taken constant (Cholesky factor). Let `K >= 1`.

`det Pi` is a binary form of degree `2K > 0`, so it has a zero `tau = (tau_1, tau_2) in C^2 \ {0}`; since
`det Pi(a) > 0` for real `a != 0`, `tau` is not proportional to a real vector. Hence the linear forms
`l = tau_2 x1 - tau_1 x2` and its conjugate `lbar` are not proportional, and `l(a) != 0` for real `a != 0`.
Let `v in C^s`, `v != 0`, with `Pi(tau) v = 0`, and let `m = max{k_i : v_i != 0}`.
`m >= 1`: otherwise `v` is supported on `Z = {i : k_i = 0}`; the block `Pi_{ZZ}` is constant and positive definite
(evaluate at a real point), and `Pi_{ZZ} v_Z = (Pi(tau) v)_Z = 0` gives `v = 0`.
Fix `i_0` with `v_{i_0} != 0`, `k_{i_0} = m`, and scale `v` so that `v_{i_0} = 1`. Choose a linear form `lam` with
`lam(tau) = 1` and let `w` be the column of forms `w_i = v_i lam^{m-k_i}` if `v_i != 0`, `w_i = 0` otherwise. Then
`w_i` has degree `m - k_i`, `w_{i_0} = 1`, and `w(tau) = v`.

The entries `(Pi w)_i` are forms of degree `k_i + m` vanishing at `tau`, hence divisible by `l`. As `Pi^* = Pi`,
`(w^* Pi)_i` is the conjugate of `(Pi w)_i`, hence divisible by `lbar`. And `w^* Pi w = sum_j conj(w_j) (Pi w)_j =
sum_j (w^* Pi)_j w_j` is divisible by `l` and by `lbar`, hence by `l lbar`.

Let `E` be the matrix that agrees with the identity except in column `i_0`, where `E_{i_0 i_0} = l` and
`E_{i i_0} = -w_i` for `i != i_0`. Its inverse (over the field of rational functions) agrees with the identity except
in column `i_0`, which is `w / l`. Put `Pi' = (E^{-1})^* Pi E^{-1}`. Explicitly: `Pi'_{ij} = Pi_{ij}` for
`i, j != i_0`; `Pi'_{i i_0} = (Pi w)_i / l` and `Pi'_{i_0 i} = (w^* Pi)_i / lbar` for `i != i_0`;
`Pi'_{i_0 i_0} = w^* Pi w / (l lbar)`. By the divisibilities, `Pi'` is a matrix of forms; `Pi'^* = Pi'`;
`Pi'_{ij}` has degree `k'_i + k'_j` with `k'_{i_0} = m - 1`, `k'_i = k_i` for `i != i_0`; and for real `a != 0`,
`Pi'(a) = (E(a)^{-1})^* Pi(a) E(a)^{-1}` is positive definite, because `det E(a) = l(a) != 0`.
Since `sum_i k'_i = K - 1`, the induction hypothesis gives `C'` with `Pi' = C'^* C'`, the `i`-th column of `C'`
consisting of forms of degree `k'_i`. Then `Pi = E^* Pi' E = (C' E)^* (C' E)`. The columns of `C = C' E` are those of
`C'` for `i != i_0`, and `l C'_{. i_0} - sum_{i != i_0} w_i C'_{. i}` for `i = i_0`, which consists of forms of degree
`1 + (m-1) = (m - k_i) + k_i = m = k_{i_0}`. ∎

## Revision note (v3)

The accepted proof and its mathematical steps are unchanged. This version applies every correction in the delta audit.

1. **rev1-1 — corrected (B1) base-point argument.** Added the singularity-at-a-common-zero argument, the six-real-conditions versus four-real-parameters count for non-real points, exclusion of real zeros by `p in int(Sigma_{2d})`, and the missing `h_0` reminder.
2. **rev1-2 — local minimality for (B2).** Explained the passage from minimization over `U subset M` to perturbations inside `im Phi_d`, including the closed-side argument near generic `p`.
3. **rev1-3 — refereed extension-proof provenance.** Cited the complete sha256 of the refereed extension-proof version beginning `416e6413` and recorded exactly which differences in the extension proof are irrelevant here.
4. **rev1-4 / rev2-2 — `Hom` identification.** Added `Hom_S(J,A)_0 ~= (J_{2d}/(J^2)_{2d})^*` and stated that §6(i) is equivalent to `U J_d = (J^2)_{2d}`, identifying this with the extension proof Corollary B'.
5. **rev1-5 — Proposition 3 references.** Added the Stanley unimodality observation and identified the affine dimension theorem in the determinantal preimage step.
6. **rev1-6 — Lemma A degree observation.** Added the dehomogenized boundedness argument showing that any factor automatically has the required column degrees.
7. **rev1-7 — checker coverage disclosures.** Marked the original complete-intersection `[IDX]` final inequalities as non-sharp, recorded the exact non-complete-intersection `{6,6,6,6,10}` coverage, and recorded the exact Lemma A example.
8. **rev2-1 — strict (B2).** Added the one-line BDS Lemma 3.2 kernel argument needed for negative definiteness in Theorem C.
9. **rev2-3 — `[T1]` instances.** Replaced the vacuous random point-sum family by exact functionals `L_CX circ g` with `g in GL_3` and arbitrary binary pencils, while retaining the real ternary negative control.
10. **rev2-4 — `[IDX]` instances.** Added the non-complete-intersection Pfaffian type `{6,6,6,6,10}` and an exact sharp column-bound instance; the final complete-intersection `[IDX]` inequalities are explicitly labelled consistency checks rather than sharp certificates.
11. **rev2-5 — arbitrary real point.** Replaced the special point `(0:0:1)` in §6(ii) by the statement that any real point `c` works.
12. **rev2-6 — dimension hypothesis.** Made explicit in Theorem 2 that the independent list `h_0,..,h_d` implicitly requires `dim J_d >= d+1`.
13. **rev2-7 — checker space and screening status.** Stated that the exact checker computes on `N^perp` (after quotienting by `J_d^{d+1}`), recorded the `Hom` identification, and marked the cited probe files as the author's screening scripts, not included in the package.
14. **rev1-7 / rev2-3 / rev2-4 — checker name and exactness.** Updated the proof's checker description to `verification/core/checkers/final/FINAL_CHECKER.py`, retaining standard-library exact arithmetic, fail-closed behavior, no `assert`, real negative controls, and identical `-I`/`-I -O` output requirements.
15. **Delta §5(1), `(B2)`.** Defined `Q(a) = ||sum_k a_k h_k||^2` and `R(a) = -2 L(sum_k a_k^2)`, renamed the local neighborhood and boundary-side symbols, and added the closed-image inward-segment argument and the strictness line `Qv = 0`.
16. **Delta §5(2), `[T1]`.** Added four matched transported ternary/binary pairs using `adj(g)`, with exact inertias `(3,9,0)` and `(1,11,0)`; the ternary controls violate the bound, so a ternary-weight mutant fails.
17. **Delta §5(3), `[A]`.** Reworded the coverage honestly as one exact Gaussian-rational factor identity with prescribed degrees and removed the tautological positive-definiteness check.
18. **Delta §5(4), Theorem 2 sharpness.** Stated explicitly that none of the current generic `[IDX]` instances reaches the final Theorem 2 bound; the sharp instance is for the Theorem 1 column bound only.
19. **Delta §5(5), provenance.** Replaced “referee-only records” by “the author's screening scripts” and kept them outside the proof package.
20. **Delta §5(6), leftovers.** Fixed the status line, all v3 header/checker names, the previous placeholder, the in-file hash disclosure (filled after the deterministic runs), and the checker docstring.
