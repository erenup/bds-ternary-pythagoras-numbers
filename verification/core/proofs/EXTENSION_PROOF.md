# Pythagoras numbers of ternary forms

This is the complete extension proof used by the paper.
The exact checker is `verification/core/checkers/extension/EXTENSION_CHECKER.py`; floating-point work is screening only (§9).

Notation. `S = R[x1,x2,x3]`, `S_k` = forms of degree `k`, `N_k = dim S_k = (k+1)(k+2)/2`. `Sigma_{2d}` = cone of sums of
squares in `S_{2d}`. `Phi_d : S_d^{d+1} -> S_{2d}`, `Phi_d(h_0..h_d) = sum h_k^2`. `py(3,2d)` = least `r` such that every
element of `Sigma_{2d}` is a sum of `r` squares. For a real projective variety `X` with coordinate ring `R`, `py(X)` =
least `r` such that every sum of squares of elements of `R_1` is a sum of `r` such squares.
For a real quadratic form `q`, `pos(q)`, `neg(q)` are its positive and negative index.

## 0. Results

**Theorem G.** `py(3,14) = 8`.
(Known before: `d+1 <= py(3,2d) <= d+2` for all `d` [Sch]; `py(3,2d) = d+1` for `2d <= 12` [BDS]. The proof below
also gives new proofs for `2d = 8, 10, 12`. It uses the published results listed in §1 and §7.)

**Theorem F.** Let `X = {(x,y) in P^2 x P^3 : x1 y1 + x2 y2 + x3 y3 = 0}` (a smooth 4-fold of degree 10 in `P^10`,
Segre embedding). Every sum of squares of bilinear forms on `X` is a sum of at most 7 squares: `py(X) <= 7`.

**Theorem A (index lemma).** Let `L in S_{2d}^*`, `sigma = s_1^2 + ... + s_m^2` with `s_j in S_k`, `0 <= k <= d`.
The quadratic form `b -> L(sigma b^2)` on `S_{d-k}` has positive index at most `pos(Q_L)` and negative index at most
`neg(Q_L)`, where `Q_L(c) = L(c^2)` on `S_d`.

**Theorem C / Theorem D (weighted length).** At a generic point `p = sum h_k^2` of a boundary component (if one
exists) with functional `L` and Gorenstein ideal `J`: a canonical quadratic form `F` on a space `N^perp` ("second
fundamental form") has positive index exactly `(d+1) pos(Q_L)`; and if `p = sum_{g=1}^G sigma_g u_g^2` with `u_g in J`
homogeneous of degree `<= d` and `sigma_g` sums of squares, then `G >= d+1`.
**Corollary D1.** `dim(U ∩ f S_{d-q}) <= 1` for every `f in J_q`, `q < d` (`U = span(h_k)`); hence
`dim J_d >= d + N_{d-q}`.

**Negative result.** The "matrix index inequality" (the natural uniform strengthening of Theorem A to matrices of
forms) is false; explicit exact counterexamples in §8.

Open when this file was written; the uniform proof settles this equality: `py(3,2d) = d+1` for `2d >= 16` (§11).

## 1. The framework of Blekherman–Dunbar–Sinn (quoted)

[BDS] = G. Blekherman, A. Dunbar, R. Sinn, *Pythagoras numbers for ternary forms*, arXiv:2410.17123.
[Sch] = C. Scheiderer, *Sum of squares length of real forms*, Math. Z. 286 (2017).
[BSSV] = Blekherman, Sinn, Smith, Velasco, *Sums of squares and quadratic persistence on real projective varieties*,
JEMS 24 (2022). [BE] = Buchsbaum–Eisenbud, Amer. J. Math. 99 (1977). [Die] = S. Diesel, Pacific J. Math. 172 (1996).

Assume `py(3,2d) > d+1` for some `d >= 3`. Then `M := boundary(int(im Phi_d)) ∩ int(Sigma_{2d})` is nonempty and is a
semialgebraic set of pure dimension `N_{2d} - 1` ([BDS, Lemma 2.1, proof of Prop. 2.2, Prop. 4.8]). "Generic `p` in
`M`" means: `p` in a suitable open dense semialgebraic subset of `M`. For generic `p in M`:

* **(B1)** there are `h = (h_0..h_d)` with `p = sum h_k^2` such that `<h>_{2d} := sum_k h_k S_d` is a hyperplane of
  `S_{2d}`, equal to `T_p M`. Let `L in S_{2d}^*` be a functional with kernel `<h>_{2d}` and
  `J := I(L) = {f homogeneous : L(f S_{2d - deg f}) = 0}` (and everything of degree `> 2d`). `J` is a Gorenstein ideal with
  socle degree `2d`, `h_k in J_d`, `J_{2d} = ker L = <h>_{2d}`, and `U := span(h_k)` has no common zero in `P^2(C)`.
  ([BDS, Prop. 2.2, Prop. 3.3(1)].)
* **(B2)** the sign of `L` can be chosen such that `L(sum a_k^2) <= 0` for all `a in S_d^{d+1}` with `sum a_k h_k = 0`,
  with equality only if all `a_k in J_d`. ([BDS, Prop. 3.1, Prop. 3.3(2)].)
* **(B3)** neither `L` nor `-L` is nonnegative on `Sigma_{2d}`. ([BDS, Prop. 3.3(3)].)
* **(B4)** `p` is not a sum of `d` squares; in particular the `h_k` are linearly independent, `dim U = d+1`.
  ([BDS, Prop. 3.3(4), Lemma 3.4].)
* **(B5)** `J` has the minimal set `D_min` of generator and relation degrees for its Hilbert function `T`
  ([BDS, Prop. 4.8], using [Die]; see also Corollary B' below), and:
  (i) `J` has at least three generators of degree `<= d`; (ii) if it has exactly three, their degrees add up to `2d+3`;
  (iii) `dim J_d >= d+1`; (iv) the bound [BDS, (5)] for `dim <J_d>_{2d}` is at least `N_{2d} - 1`;
  (v) `dim S_d/J_d >= 3d - 2`. ([BDS, Prop. 4.3, Lemma 3.4, (5), Thm. 4.10; list in §5 of BDS].)

Write `A = S/J`, `T(i) = dim A_i` (symmetric, `T(2d) = 1`). `Q_L(c) = L(c^2)` on `S_d` has radical `J_d` and induces a
nondegenerate form `Qbar_L` on `A_d`; `(n_+, n_-)` denotes its inertia, `n_+ + n_- = T(d)`. By (B3), `n_+ >= 1` and
`n_- >= 1`. By Gorenstein duality the pairings `A_e x A_{2d-e} -> A_{2d} = R` (via `L`) are perfect.

A *type* is a set `Q` of minimal generator degrees (with its Hilbert function) satisfying (B5)(i)–(v). The types for
`2d = 8, 10, 12, 14` are enumerated by the checker (item [EN]): 1, 3, 7, 18 types.

## 2. Theorem A

*Proof.* Let `n = 2^m`. There are real `n x n` matrices `A_1..A_{m+1}` with `A_i^T A_j + A_j^T A_i = 2 delta_ij I`
(Hurwitz–Radon; explicit family in the checker, item [HR]). Put `C = sum_j s_j A_j`, an `n x n` matrix with entries in
`S_k`; then `C^T C = sigma I_n` (item [ID]). Define the linear map
`Gamma : S_{d-k} (x) R^n -> S_d (x) R^n`, `b (x) v -> (C v) b`. For `xi = sum_a b_a (x) v_a`:

`sum_{i=1}^n L( (Gamma xi)_i^2 ) = sum_{a,a'} L( b_a b_a' v_a^T C^T C v_a' ) = sum_{a,a'} (v_a . v_a') L(sigma b_a b_a')`.

So `q_sigma (x) I_n = Gamma^*(Q_L (x) I_n)`, where `q_sigma(b) = L(sigma b^2)`. A pull-back does not increase the
positive (or negative) index, hence `n pos(q_sigma) <= n pos(Q_L)`, and the same for `neg`. ∎

The same statement holds on the quotients: if `sigma` has degree `2(d-e)`, the form `b -> L(sigma b^2)` on `S_e`
vanishes on `J_e` and has positive index `<= n_+` on `A_e`.

## 3. The space `N^perp`, curves of Gorenstein ideals, Theorem C

Fix generic `p in M`, `h`, `L`, `J`, `U` as in (B1)–(B4). Let `W = A_d^{d+1}` with the nondegenerate form
`F(phi) = sum_k Qbar_L(phi_k)`, of inertia `((d+1) n_+, (d+1) n_-)`. Let `Syz = {a in S_d^{d+1} : sum a_k h_k = 0}`,
`N` = image of `Syz` in `W`, and `N^perp = {phi in W : sum_k L(phi_k a_k) = 0 for all a in Syz}`.

**Theorem C.** `F` restricted to `N^perp` has positive index exactly `(d+1) n_+`.

*Proof.* By (B2), `F` is negative definite on `N`. Hence `W = N (+) N^perp` and the inertia of `F` on `N^perp` is
`((d+1) n_+, (d+1) n_- - dim N)`. ∎

**Lemma 3.1.** For `phi in N^perp` there is a unique linear `lambda_phi : J_{2d} -> R` with
`lambda_phi(sum_k a_k h_k) = sum_k L(phi_k a_k)` for all `a in S_d^{d+1}`. It vanishes on `U J_d`, and
`phi -> lambda_phi` is an isomorphism `N^perp -> (J_{2d} / U J_d)^*`. In particular
`dim N^perp = N_{2d} - 1 - dim(U J_d)`.

*Proof.* Well defined because `J_{2d} = <h>_{2d}` and `phi in N^perp`. If `a_k in J_d` then `L(phi_k a_k) = 0`.
Injective: `lambda_phi = 0` gives `L(phi_k a) = 0` for all `a in S_d`, so `phi_k = 0`. Surjective: if `lambda`
vanishes on `U J_d`, the functional `a -> lambda(a h_k)` on `S_d` vanishes on `J_d`, so it is `a -> L(phi_k a)` for a
unique `phi_k in A_d`; then `phi in N^perp` and `lambda_phi = lambda`. ∎

**Proposition B.** There is an open dense semialgebraic subset `M' ⊂ M` such that for `p in M'` and every
`phi in N^perp` there are `C^1` curves `t -> L_t in S_{2d}^*`, `t -> h(t) in S_d^{d+1}` (`|t| < eps`) with `L_0 = L`,
`h(0) = h`, such that `J(t) := I(L_t)` has Hilbert function `T` for all `t`, `h_k(t) in J(t)_d`, and
`h_k'(0) = phi_k mod J_d`. Moreover `lambda_phi = -L_0'` restricted to `J_{2d}`.

*Proof.* By semialgebraic choice there is a semialgebraic section `sigma` of `Phi_d` over a dense subset of `M` with
`<sigma(p)>_{2d} = T_p M`; it is Nash on an open dense subset `M_1` which we take to be a Nash hypersurface on which
(B1)–(B4) hold, `p -> L_p` (normalised by `|L_p| = 1` and the sign of (B2)) is Nash, and the integers `T` (Hilbert
function of `I(L_p)`), `dim(U_p J(p)_d)` and the rank of the differential of `gamma : p -> [L_p] in P(S_{2d}^*)` are
locally constant. Let `p in M_1`, `v in T_p M`, `p(t)` a `C^1` curve in `M_1` with velocity `v`, `h(t) = sigma(p(t))`,
`L_t = L_{p(t)}`, and `D(v) := (h_k'(0) mod J_d)_k in W`; `D` is linear in `v`.

*Claim 1: `D(v) in N^perp` and `lambda_{D(v)} = -L_0'|_{J_{2d}}`.* Differentiating `L_t(c h_k(t)) = 0` (`c in S_d`)
gives `L_0'(c h_k) + L(c h_k'(0)) = 0`. Hence `sum_k L(a_k h_k'(0)) = -L_0'(sum_k a_k h_k)` for all `a`, which is `0`
for `a in Syz`.

*Claim 2: `D(v) = 0` iff `d gamma_p(v) = 0`.* By Lemma 3.1, `D(v) = 0` iff `L_0'` vanishes on `J_{2d} = ker L`, iff
`L_0' in R L`.

*Claim 3: `ker d gamma_p ⊂ U J_d`.* If `D(v) = 0` then `h_k'(0) in J_d` and `v = p'(0) = 2 sum_k h_k h_k'(0) in U J_d`.

Therefore `rank d gamma_p >= N_{2d} - 1 - dim(U J_d) = dim N^perp`, while `rank d gamma_p = dim D(T_p M) <= dim N^perp`.
So `D(T_p M) = N^perp`. ∎

**Corollary B'.** For `p in M'`: `U J_d = (J^2)_{2d}`, and the functionals `L_{p'}`, `p'` near `p`, fill a subset of
`PGor(T)` of the same dimension as `PGor(T)` near `[L]`. Consequently, for generic `p in M` the ideal `J` avoids any
prescribed proper Zariski closed subset of the irreducible variety `PGor(T)` [Die].

*Proof.* If `L_t` is a `C^1` curve in the cone over `PGor(T)` and `u, u' in J`, lift them to `u(t), u'(t) in J(t)`
(possible because `J(t)_e` has constant dimension); differentiating `L_t(u(t) u'(t) c) = 0` gives `L_0'(u u' c) = 0`.
So at manifold points `L'` of `PGor(T)` the tangent space annihilates `(I(L')^2)_{2d}`, and
`dim PGor(T) <= N_{2d} - 1 - dim (I(L')^2)_{2d} <= N_{2d} - 1 - dim (J^2)_{2d}` near `L` (the dimension of
`(I(L')^2)_{2d}` is lower semicontinuous). On the other hand the image of `gamma` has dimension
`N_{2d} - 1 - dim(U J_d) >= N_{2d} - 1 - dim (J^2)_{2d}` by Proposition B. ∎

For a curve as in Proposition B and `u in J_e` (`e <= 2d`), choose a `C^1` lift `u(t) in J(t)_e` and put
`beta(u) := u'(0) mod J_e in A_e`. Differentiating `L_t(u(t) c) = 0` (`c in S_{2d-e}`) gives

`(3.1)  L(beta(u) c) = -L_0'(u c) = lambda_phi(u c)`,

so `beta(u)` depends only on `phi` (perfect pairing), linearly, `beta(s u) = s beta(u)` for `s in S`, and
`beta(h_k) = phi_k`.

## 4. Theorem D and Corollary D1

**Theorem D.** Let `p in M'`. If `p = sum_{g=1}^G sigma_g u_g^2` with `u_g in J_{e_g}`, `e_g <= d`, and
`sigma_g in Sigma_{2(d - e_g)}`, then `G >= d+1`.

*Proof.* Let `phi in N^perp` and take curves as in Proposition B. Write `sigma_g = sum_j s_{gj}^2`. Since
`h_k(t) in J(t)`, `L_t(h_k(t) c) = 0` for all `c`, hence

`L_t(p) = sum_k L_t( (h_k(t) - (h_k(t) - h_k))^2 ) = sum_k L_t( (h_k(t) - h_k)^2 ) = t^2 sum_k L(h_k'(0)^2) + o(t^2)`.

In the same way, with lifts `u_g(t) in J(t)`: `L_t(p) = t^2 sum_{g,j} L( (s_{gj} u_g'(0))^2 ) + o(t^2)`. Therefore

`F(phi) = sum_k L(phi_k^2) = sum_g L( sigma_g beta(u_g)^2 )`.

By (3.1) the map `phi -> (beta(u_g))_g in (+)_g A_{e_g}` is linear, so `F|_{N^perp}` is the pull-back of
`(+)_g q_g`, `q_g(b) = L(sigma_g b^2)` on `A_{e_g}`. By Theorem A, `pos(q_g) <= n_+`. Hence
`pos(F|_{N^perp}) <= G n_+`, and Theorem C gives `(d+1) n_+ <= G n_+`. ∎

**Corollary D1.** Let `p in M'`, `f in J_q`, `q < d`. Then `dim(U ∩ f S_{d-q}) <= 1`, and `dim J_d >= d + N_{d-q}`.

*Proof.* The representation `p = sum h_k^2` defines a Euclidean structure on `U` for which `(h_k)` is orthonormal,
and every orthonormal basis `(h'_k)` of `U` gives `p = sum h'_k^2`. If `U ∩ f S_{d-q}` contained two independent
elements, choose an orthonormal basis with `h'_0 = f s_0`, `h'_1 = f s_1`. Then
`p = (s_0^2 + s_1^2) f^2 + sum_{k>=2} h'_k^2` has `G = d`, contradicting Theorem D. The second statement follows from
`U + f S_{d-q} ⊂ J_d`. ∎

## 5. Proposition E (complete intersections with a generator of degree `d`)

**Proposition E.** Let `d >= 5`. A type `{a, b, d}` with `a + b = d + 3`, `a <= b < d`, does not occur.

*Proof.* Here `J = (f_1, f_2, f_3)` is a complete intersection. By Corollary B' we may assume that
`Gamma = V(f_1, f_2) ⊂ P^2(C)` consists of `ab` distinct points. `L` vanishes on `(f_1,f_2)_{2d}`, and `Gamma` imposes
independent conditions in degree `2d >= a+b-2`, so `L = sum_{z in Gamma} w_z ev_z` (fixed representatives, conjugate
points with conjugate weights). On `E = {(c_z) in C^Gamma : c_{zbar} = conj(c_z)}` the real form
`q(c) = sum_z w_z c_z^2` has positive index `mu_+ = #{z real, w_z > 0} + #{pairs {z, zbar}, w_z != 0}`. `Q_L` is the
restriction of `q` to the image of `S_d`, which has codimension `ab - H_Gamma(d) = H_Gamma(a+b-3-d) = 1`
(Cayley–Bacharach). Hence `n_+ >= mu_+ - 1`.

After an orthogonal change of `h` we may assume `h_k = s_k f_1 + t_k f_2` for `k >= 1` (`J_d = (f_1,f_2)_d (+) R f_3`).
For `phi in N^perp` and `beta` as in §3 choose lifts `b_1, b_2` of `beta(f_1), beta(f_2)`, linear in `phi`. Then

`F(phi) = Qbar_L(phi_0) + sum_z w_z G_z( b_1(z), b_2(z) )`, `G_z(v) = sum_{k>=1} (s_k(z) v_1 + t_k(z) v_2)^2`.

`G_z` is a quadratic form of rank `<= 2` on `C^2`. A real point with `w_z > 0` contributes positive index `<= 2`, one
with `w_z < 0` contributes `0`, and a pair `{z, zbar}` contributes `Re(2 w_z G_z)`, of positive index `<= 2`. So
`pos(F|_{N^perp}) <= n_+ + 2 mu_+ <= 3 n_+ + 2`, and Theorem C gives `(d-2) n_+ <= 2`, impossible for `d >= 5`. ∎

## 6. Theorem F: the model 4-fold

Let `A = R^3`, `B = R^4`, `y = (y', y_4)`. `R_1` = bilinear forms `b(x,y)` modulo `x.y' := x1 y1 + x2 y2 + x3 y3`
(dimension 11); `R_2` = forms of bidegree (2,2) modulo `(x.y') R_1` (dimension 48, item [XD]). `R_1^* = H :=
{Z in R^{3x4} : Z_11 + Z_22 + Z_33 = 0}`, pairing `<Z, b> = sum Z_ij b_ij`; the cone over `X` is the set of matrices
of rank `<= 1` in `H`. Real forms on `X` are determined by their values on `X(R)`, which is Zariski dense; in
particular `sum g_k^2 = 0` in `R_2` forces all `g_k = 0`. `Phi_r : R_1^r -> R_2`, `Phi_r(h) = sum h_k^2`,
`S_r := im Phi_r` (closed, since `Phi_r` is proper), `Sigma_X = union_r S_r`.

For `Lam in R_2^*` let `Q_Lam(b,b') = Lam(b b')` on `R_1`, `K = ker Q_Lam`, `V = K^perp ⊂ H` (the image of `Q_Lam`),
`r = dim V` the rank. In a basis `(Z_a)` of `V`: `Q_Lam = sum s_ab Z_a (x) Z_b` with `s` nondegenerate.

**F1 (boundary points).** Suppose `S_7 != Sigma_X`, and let `r0 >= 7` be the largest `r` with `S_r != Sigma_X`. `S_7`
has interior points (item [XS]: the differential of `Phi_7` is surjective at an explicit point), so `S_{r0}` does. As
`int Sigma_X` is connected and `S_{r0}` is closed, `M_X := boundary(S_{r0}) ∩ int Sigma_X` separates `int Sigma_X` and
has dimension 47. Every `P in M_X` is `Phi_{r0}(h)` with `h` critical. By Sard's theorem for semialgebraic maps the
image of `{rank d Phi <= 46}` has dimension `<= 46`; so the set `M_X'` of `P in M_X` having a preimage `h` with
`rank d Phi_{r0}(h) = 47` has dimension 47. For such `(P, h)`: the image of the differential is
`U R_1`, `U = span(h_k)`, a hyperplane; let `Lam` be a functional with kernel `U R_1`.

* (a) *Second order.* The form `a -> Lam(sum a_k^2)` is semidefinite on `Syz = {a : sum a_k h_k = 0}`; we fix the
  sign of `Lam` so that it is `<= 0`. Proof: otherwise take `a^+, a^- in Syz` with values of both signs. Write a
  target near `P` as `P + delta_T + lam E` (`delta_T in ker Lam`, `Lam(E) = 1`). On a complement `C` of `Syz` the map
  `c -> 2 sum h_k c_k` is an isomorphism onto `ker Lam`; for small `s >= 0` and `delta_T` the implicit function theorem
  gives `c = c(s, delta_T) in C`, `|c| = O(|delta_T| + s^2)`, with `Phi(h + s a^± + c) - P in delta_T + R E`, and the
  `E`-component is `g_±(s) = s^2 Lam(sum (a^±_k)^2) + O(s |delta_T| + |delta_T|^2 + s^3)`, with `g_+(0) = g_-(0)`. For
  fixed small `s_1` and all sufficiently small `(delta_T, lam)`, `g_-(s_1) < lam < g_+(s_1)`, so by the intermediate
  value theorem `lam` is attained on one of the two branches. Hence `Phi` is open at `h`, and `P` is interior.
* (b) `Lam(P) = 0` and `P in int Sigma_X`, so neither `Lam` nor `-Lam` is nonnegative on `Sigma_X`: `Q_Lam` is
  indefinite.
* (c) The `h_k` are independent: otherwise rotate to `h_{r0} = 0`; then `(0,..,0,v) in Syz` for all `v in R_1` and
  (a) gives `Q_Lam <= 0`. So `dim U = r0`, `U ⊂ K`, `r = 11 - dim K <= 11 - r0 <= 4`, and `K R_1 = ker Lam`.
* (d) `V (x) C` contains no matrix of rank one. Indeed such a matrix is a point `z in X(C)` at which all elements of
  `K` vanish; then `ker Lam = K R_1` lies in, hence equals, the hyperplane of forms vanishing at `z`, so `Lam` is
  proportional to `ev_z`; `Lam` real forces `z` real and `Q_Lam` semidefinite, contradicting (b).
* (e) *Bisymmetry.* `Lam(x_i y_j x_k y_l)` is symmetric in `(i,k)` and in `(j,l)`. For `a in A^*`, `beta in B^*` let
  `W(a) : V -> B`, `Z -> Z^T a`, and `Y(beta) : V -> A`, `Z -> Z beta`. With `G` the form on `V^*` given by `s`:
  `W(a) G W(a')^T` and `Y(beta) G Y(beta')^T` are symmetric for all `a, a', beta, beta'`.

**F2 (commuting operators).** *Let `I ⊂ B` be a subspace with `dim I = dim V` that contains `Z^T a` for all
`Z in V`, `a in A^*` (for instance `I = B` if `r = 4`). If some slice `W(a_0) : V -> I` is bijective, then `V (x) C`
contains a matrix of rank one. The same holds for the slices `Y(beta) : V -> A` if `r = 3`.* Proof for `W`: put
`N_a = W(a_0)^{-1} W(a)`, an endomorphism of `V`. Symmetry of `W(a_0) G W(a)^T` gives `N_a G = G N_a^T`; symmetry of
`W(a) G W(a')^T` then gives `N_a N_a' G = N_a' N_a G`, so the `N_a` commute. Commuting matrices have a common
eigenvector `u in V (x) C`, `N_a u = mu(a) u` with `mu` linear and `mu(a_0) = 1`; then
`Z(u)^T a = W(a) u = mu(a) W(a_0) u` for all `a`, i.e. `Z(u) = mu (x) W(a_0)u` has rank one. Same for `Y`.

**F3 (rank 2 is impossible).** Let `r = 2`. If some `W(a_0)` is injective, symmetry of `W(a_0) G W(a)^T` gives
`im W(a) ⊂ I := im W(a_0)` for all `a` (the transpose has image `W(a)(V)`); so `V ⊂ A (x) I` with `dim I = 2 = dim V`,
and F2 gives a rank-one matrix, contradicting F1(d). If no `W(a)` is injective, every `a` annihilates some nonzero
`Z in V` from the left; but each nonzero `Z in V (x) C` has rank `>= 2`, so its left kernel has dimension `<= 1`, and
the left kernels of the elements of a 2-dimensional space cannot cover `A^* (x) C`.

**F4 (rank 3 is impossible).** Let `r = 3`; `Y(beta) : V -> A` are `3 x 3`. If some `Y(beta)` is invertible, F2
applies. Suppose `det Y(beta) = 0` for all `beta`.
(i) *Generic rank 2.* For `beta'` with `rank Y(beta') = 2` let `u(beta')` span the kernel, `a(beta')` the left
kernel, `nu(beta') = s^{-1}`-dual of `u(beta')`, i.e. the element of `V^*` with `G(nu, psi) = psi(u(beta'))`. The
symmetric form `(a,a') -> G(Y(beta)^T a, Y(beta')^T a')` has left radical `(Y(beta)^T)^{-1}(R nu(beta'))` and its
right radical contains `a(beta')`. Hence `Y(beta)^T a(beta') in R nu(beta')` for all `beta`: the slice
`W(a(beta'))` has rank `<= 1`, `W(a(beta')) = theta (x) nu(beta')`, and `theta . beta' = 0` because
`a(beta')^T Z beta' = 0`. Let `L_A` be the span of the points `a(beta')`.
 - `dim L_A = 1`: then `W(a_0) = theta_0 (x) nu_0` is one fixed map and `theta_0 . beta' = 0` for generic `beta'`, so
   `W(a_0) = 0`: all `Z in V` have left kernel `a_0`, `V ⊂ A' (x) B` with `dim A' = 2`. Take a basis `c_1, c_2` of
   `A'^*`. If some `W(c)` is injective, then as in F3 all rows of all `Z` lie in `I = im W(c)` (`dim I = 3`), so
   `P(V_C) = P^2` lies in the `P^5` of `2 x 3` matrices and meets the 3-dimensional rank-one locus. If no `W(c)` is
   injective, some nonzero `Z` has a zero row combination, hence rank one.
 - `dim L_A = 3`: take independent `a_1, a_2, a_3` with `W(a_i) = theta_i (x) nu_i`; a nonzero `u` with
   `nu_1(u) = nu_2(u) = 0` gives `Z(u)` with a single nonzero row.
 - `dim L_A = 2`: `rank W(a) <= 1` on all of `L_A`. If `W(a) = 0` for some `a != 0`, argue as in the first case.
   Otherwise the `W(a)`, `a in L_A`, have a common `nu` (then `u in ker nu` gives `Z(u)` of rank one) or a common
   `theta_0` (then `theta_0 . beta' = 0` for generic `beta'`, impossible).
(ii) *Generic rank `<= 1`.* Then every `beta` is killed by a 2-dimensional subspace of `V`; the incidence
`{(beta, Z) : Z beta = 0} ⊂ P(B^*) x P(V)` has dimension `>= 4`, while nonzero `Z` of rank `>= 2` have kernels of
dimension `<= 2`, giving dimension `<= 3`.

**F5 (rank 4: `Lam` is supported on a hyperplane).** Let `r = 4`. *There is `beta_0 != 0` in `B^*` with
`Z beta_0 = 0` for all `Z in V`.* The slices `W(a) : V -> B` are `4 x 4`. If some `W(a)` is invertible, F2 applies.
Suppose all are singular.
(i) *Generic rank 3.* For `a'` with `rank W(a') = 3` let `u(a')` span the kernel, `beta(a')` span the kernel of
`W(a')^T`, `nu(a')` the dual of `u(a')`. As in F4(i), symmetry of `(beta, beta') -> G(W(a)^T beta, W(a')^T beta')`
gives `W(a)^T beta(a') in R nu(a')` for all `a`: `Y(beta(a')) = theta (x) nu(a')` has rank `<= 1`, and
`a' . theta = 0`. Let `L_B` be the span of the points `beta(a')`.
 - `dim L_B = 1`: `beta(a') = beta_0` for generic `a'`, so `a'^T Z beta_0 = 0` for all `a'`, `Z`: the claim.
 - `dim L_B >= 3`: for independent `beta_1, beta_2, beta_3` with `Y(beta_i) = theta_i (x) nu_i`, a nonzero `u` with
   `nu_i(u) = 0` gives `Z(u)` vanishing on three independent `beta_i`, so of rank one.
 - `dim L_B = 2`: `rank Y(beta) <= 1` on `L_B`. If `Y(beta) = 0` for some `beta != 0`: the claim. Otherwise there is
   a common `nu` (then the 3-dimensional space `ker nu` consists of matrices vanishing on `L_B`, i.e. of `3 x 2`
   matrices, and its `P^2` meets the 3-dimensional rank-one locus of `P^5`), or a common `theta_0` (then
   `a' . theta_0 = 0` for generic `a'`, impossible).
(ii) *Generic rank `<= 2`.* Then every `a` is a left kernel vector of a 2-dimensional subspace of `V`, so (dimension
of the incidence) every `Z in V (x) C` has rank exactly 2, and `Z -> (left kernel of Z)` is a morphism
`P^3 -> P^2`, hence constant: `V ⊂ A' (x) B` with `dim A' = 2`, and `P(V_C) = P^3 ⊂ P^7` meets the 4-dimensional
rank-one locus.

**F6 (the special position).** Let `V_b` be the set of 4-dimensional `V ⊂ H` killed by some `beta_0 = (beta_0', 0)`.
The possible `beta_0` form a `P^2`, and for each the matrices in `H` killed by `beta_0` form an 8-dimensional space;
so `dim V_b <= 2 + dim G(4,8) = 18`.

**F7 (the general position).** Let `beta_0 = (beta_0', c)`, `c != 0`. Passing to the coordinates
`(x, y', c^{-1} beta_0(y))` is a linear automorphism of `P^2 x P^3` preserving `x.y'`, hence of `X`; in these
coordinates `beta_0` is a multiple of `y_4`, so `Lam` is supported on `y_4 = 0`: `x_i y_4 in K`, and `V` is a space
of matrices `(Z' | 0)`, `Z'` traceless `3 x 3`. Since `dim U = 7 = dim K` we have `U = K`. Let `e = (x_1 y_4, x_2 y_4, x_3 y_4, b_1,..,b_4)` be a basis of `U = K`,
`h_k = sum_l C_kl e_l`, and `Pm = (C^T C)^{-1}`. For `w in (B^*)^3` the tuple `(x times w, 0,0,0,0)` is a syzygy of
`e` (item [XI]: `x . (x times w) = 0`), so F1(a) gives `Lam( (x times w)^T Pm_3 (x times w) ) <= 0`, `Pm_3` the upper
left `3 x 3` block. Replacing `x` by `g x`, `y'` by `g^{-T} y'` with `g = Pm_3^{1/2}` (an automorphism of `X`; note
`(g u) times (g v) = det(g) g^{-T} (u times v)`), we may assume

`(6.1)  Lam( |x times w(y')|^2 ) <= 0  for all triples w of linear forms.`

Let `Qb` be the nondegenerate form induced by `Q_Lam` on `R_1/K`, of inertia `(n_+, n_-)`, `n_+ >= 1`, `n_- >= 1`,
`n_+ + n_- = 4`, and `F = Qb (+) Qb (+) Qb` on `(R_1/K)^3`, of inertia `(3 n_+, 3 n_-)`. Put
`n(w) = (x times w) mod K`, `n'(l) = (x_1 l, x_2 l, x_3 l) mod K` for a linear form `l` in `y'`, `N, N'` their images.
 - `F <= 0` on `N` by (6.1); `F(n'(l)) = Lam(|x|^2 l^2) = (1/2) sum_i Lam(|x times e_i l|^2) <= 0` (item [XI]);
   `F(n(w), n'(l)) = Lam( l x . (x times w) ) = 0`. So `F <= 0` on `N + N'`, hence `dim(N + N') <= 3 n_- <= 9`.
 - `n'` is injective: `n'(l) = 0` means `Z l = 0` for all `Z in V`, so `V` consists of `3 x 2` matrices and
   `P(V_C) = P^3` meets the rank-one locus in `P^5`.
 - If `n` were injective, `dim N = 9`, so `N' ⊂ N`, and `N` is orthogonal to `N'`, so `Lam(|x|^2 l^2) = 0` for all
   `l`, hence `Lam(|x|^2 |w|^2) = 0` and (6.1) reads `Lam( (x . w(y'))^2 ) >= 0` for all `w`: `Q_Lam >= 0` on all
   bilinear forms in `(x, y')`, hence on `R_1`. This contradicts F1(b).
So there is `omega != 0` (`w = omega y'`) with all three components of `x times omega y'` in `K`, i.e. (pairing with
`Z in V`) `Z' omega^T` is symmetric for all `Z in V`. Undoing the change of coordinates by `g`, this becomes:

`(6.2)  there is a 3 x 3 matrix Theta != 0 with Z' Theta symmetric for all (Z'|0) in V.`

Let `V_a` be the set of 4-dimensional `V ⊂ H` which, after an automorphism `y_4 -> y_4 + v . y'`, satisfy (6.2). For
`Theta` of rank 3, `{Z' traceless : Z' Theta symmetric}` has dimension 5; for rank 2, at most 6; for rank 1, 6. The
`Theta` of rank 3, 2, 1 form families of dimension 8, 7, 4 in `P^8`. So
`dim V_a <= 3 + max(8 + 4, 7 + 8, 4 + 8) = 18`.

**F8 (conclusion).** If `r0 >= 8`, F1(c) gives rank `<= 3`, impossible by F3, F4 and indefiniteness (rank `>= 2`). So
`r0 = 7`, the rank is 4, and by F5–F7 every `P in M_X'` lies in the image of `Sym^2(V^perp)` for some
`V in V_a ∪ V_b`. That image has dimension `<= 28`. So `M_X'` lies in a semialgebraic set of dimension
`<= 18 + 28 = 46 < 47`: contradiction. Hence `S_7 = Sigma_X`. ∎

Remarks. (1) Functionals as in F7 exist: for a general 4-dimensional space `V` of traceless `3 x 3` matrices the nine
`2 x 2` minors span a hyperplane of quadrics on `V`, and the apolar quadric gives `Lam` with `K R_1 = ker Lam`
(item [XE]); they form the 19-dimensional family that makes the dimension count of F8 necessary.
(2) Forms vanishing at four general real points of `X` are expected to need 7 squares ([BSSV], quadratic persistence);
this is not used.

## 7. Theorem G: `py(3,14) = 8` (and `2d = 8, 10, 12`)

Assume `py(3,2d) > d+1`, `2d in {8,10,12,14}`, and let `p in M` be generic, of one of the types listed by item [EN].
Each type is removed by one of the following rules (the rule and its numerical side condition are verified per type
by the checker).

* **Rule D1** (`N_{d-q} - e >= 2`, where `q` = least generator degree, `e = dim J_d - (d+1)`): then
  `dim(U ∩ f S_{d-q}) >= (d+1) + N_{d-q} - dim J_d >= 2` for a generator `f` of degree `q < d`, contradicting
  Corollary D1.
* **Rule E**: Proposition E (type `{5,5,7}`).
* **Rule Segre** (types `{5,5,5}`, `2d = 12`, and `{6,6,6,7,9}`, `2d = 14`): `J_d = S_1 <f_1,f_2,f_3> (+) (generators
  of degree d)`, with at most one generator `f_*` of degree `d`. Rotate `h` so that only `h_0` involves `f_*`. The
  other squares are squares of bilinear forms in `(x; f_1,f_2,f_3)`; `py(P^2 x P^2) = 6` ([BSSV]; [BDS, Thm. 5.1])
  rewrites them with 6 squares. So `p` is a sum of `6` resp. `7 = d` squares, contradicting (B4).
* **Rule common factor** (types `{4,5,5,7,8,11,11}` and `{5,5,5,5,7,8,11,11,11}`, `2d = 14`): by [BE], `J` is
  generated by the Pfaffians of an alternating matrix `M` with `deg M_ij = 17 - q_i - q_j` (zero if negative). In both
  types the columns of the two (resp. three) generators of degree 11 have nonzero entries only in the rows of the
  generators of degree `< 7`, and expanding the Pfaffians gives `f_i = g Delta_i` for the generators of degree `< 7`,
  with `g = M_{ij}` the entry joining the generators of degree 7 and 8, a quadric. So `J_7 = g W (+) R f_*` with
  `W ⊂ S_5`. Rotate `h` so that `h_k = g w_k` for `k >= 1`; `sum_{k=1}^7 w_k^2` is a sum of 6 squares because
  `py(3,10) = 6` [BDS]. So `p` is a sum of 7 squares, contradicting (B4).
* **Rule F** (type `{6,6,6,6,10}`, `2d = 14`): `dim J_6 = 4`, there is no generator of degree 7, and `dim J_7 = 11`,
  so `J_7 = S_1 J_6` and there is exactly one linear relation `sum_i l_i f_i = 0` among a basis `f_1..f_4` of `J_6`.
  The `l_i` span `S_1`: if they spanned a space of dimension `<= 2`, then (after linear changes) `x_1 f_1 + x_2 f_2 = 0`,
  `f_1 = x_2 g`, `f_2 = -x_1 g` with `g in S_5`, `g not in J` (`J_5 = 0`); for the dual form `Fd` of `J`, `g o Fd` is a
  nonzero form of degree 9 killed by `x_1, x_2`, i.e. a multiple of the ninth power of the point `z = (0:0:1)`; for
  `f in J` of degree `<= 9`, `0 = g o (f o Fd) = f o (g o Fd)` gives `f(z) = 0`, so all `h_k` vanish at the real
  point `z` and `p(z) = 0`, contradicting `p in int Sigma`. (A relation with one term is impossible.) So after linear
  changes of `x` and of the `f_i` the relation is `x_1 f_1 + x_2 f_2 + x_3 f_3 = 0`, and `G(x,y) -> G(x, f(x))` is a
  well defined ring homomorphism `psi` from the coordinate ring of `X` to `S` with `psi(R_1) = J_7`. Write
  `h_k = psi(H_k)`; by Theorem F, `sum_{k=0}^7 H_k^2 = sum_{k=1}^7 G_k^2` in `R_2`, so `p = sum_{k=1}^7 psi(G_k)^2`,
  contradicting (B4).

Since all types are removed, `M` is empty and `py(3,2d) = d+1` for `2d = 8, 10, 12, 14`. ∎

Dependencies of Theorem G: [Sch] (lower bound), [BDS] (B1)–(B5) and `py(3,10) = 6`, [BSSV] (`py(P^2 x P^2) = 6`),
[BE], [Die], and Theorems A, C, D, F, Proposition B/E of this file.

## 8. Negative results (exact, items [CX3], [CXA])

The matrix version of Theorem A — "for a matrix `v` of forms with `c` columns, the form
`b -> sum_k Q_L( sum_i v_ki b_i )` has positive index `<= c pos(Q_L)`" — is false: there is `L in S_6^*` with
`pos(Q_L on S_3) = 1` and a `3 x 2` matrix with rows `l_j v_j^T` (`l_j` linear, `v_j in Z^2`) for which the form on
`S_2^2` has inertia `(3,9,0)`. The abstract analogue fails too: `X0 = |1><1| - I + FLIP` on `R^3 (x) R^3` has
inertia `(1,3,5)`, is invariant under partial transposition, and `sum_j (1 (x) M_j)^T X0 (1 (x) M_j)` has inertia
`(3,3,0)` for suitable rank-one `M_1, M_2, M_3`. So no bound "(number of columns) times `n_+`" holds in general;
random testing (about `10^5` trials) had not detected this.

## 9. Screening (floating point; not part of any proof)

* the screening scripts: LMI test of (B2) over all inner products for all types at `d = 4, 5`:
  never satisfied.
* the screening scripts: type `{6,6,6,6,10}` built from a sextic with 31 real critical points; LMI infeasible, dual
  certificate `c* = 0.029`.
* the screening scripts: random sums of 12 squares on `X` are sums of 6 squares and not of 5 (residuals `1e-16` vs
  `1e-2`). The screening scripts test random functionals as in F7; their second-order
  condition fails for both signs; adversarial maximisation of the margin stays negative (best `-1.8e-3`, in a
  degenerating direction); perturbations of first-order critical points in both normal directions remain sums of 7
  squares (residual `2e-16`).
* Independent numerical test of F1(d)–F5 (search for tuples `h in R_1^7` at which the differential of `Phi_7` drops
  rank, then Newton polishing to `1e-16`):
  the screening scripts (no constraint): 5 of 5 configurations have a real rank-one matrix in `U^perp` (evaluation
  at a real point of `X`, semidefinite functional).
  the screening scripts (functional forced to be indefinite): the configurations found have
  corank 2 and `U^perp (x) C` contains a conjugate pair of rank-one matrices, as F1(d) predicts.
  the screening scripts (indefinite and corank exactly one): 4 of 6 runs end at a rank-4 functional whose image
  has a common kernel vector (`s4 ~ 1e-15`), i.e. exactly the hyperplane-supported type of F5; the other 2 end at
  tuples `h` that are linearly dependent (`dim U = 6`, rank 5), which F1(c) excludes.
* Outlook count: at `2d = 16` the enumeration gives 48 types, 28 removed by Rule D1.

## 10. What the checker verifies (exact, standard library)

[HR], [ID]: Hurwitz–Radon families and `C^T C = sigma I` (Theorem A). [IX]: an instance of Theorem A. [CX3], [CXA]:
§8. [EN]: enumeration of types for `2d = 8..14` with the conditions (B5)(i)–(v), and for each type the rule of §7 with
its numerical side condition (dimensions of `J_d`, `J_6`, absence of a generator of degree 7 for Rule F, ...).
[XD], [XS], [XI]: `dim R_1 = 11`, `dim R_2 = 48`, a regular point of `Phi_7`, and the three polynomial identities of
F7. [XE]: an explicit functional as in F7 (rank 4, indefinite, `K R_1` a hyperplane, no `Theta`, second-order test
fails). [NC]: negative controls for each group.
Not machine-checked: the proofs of §2–§7 themselves (in particular Proposition B, F1–F8 and the dimension counts),
and the quoted theorems.

## 11. Attacks tried, and what remains open

1. Gram matrix polynomials with square determinant (Leep-type reformulation): no mechanism found; stopped.
2. Second fundamental form + Hurwitz–Radon + weighted length (§2–§5): removes 13 of 18 types at `2d = 14`; the
   uniform matrix inequality that would settle all `d` is false (§8).
3. Point decompositions / Cayley–Bacharach counts (Proposition E): limited by the Cayley–Bacharach excess.
4. Counterexample search (adversarial SDP, type `{6,6,6,6,10}`): no wall found.
5. Model varieties: classification of low-rank functionals on `X` by slices and commuting operators (§6): removes
   the last type at `2d = 14`.

Historical open direction: `2d >= 16`; the uniform proof settles the main equality. At `2d = 16` there are 48 types; those not removed by Rule D1 need either new model varieties with
known Pythagoras number or a sharper bound for `pos(F|_{N^perp})` (in all computed examples it is about `3 n_+`).
