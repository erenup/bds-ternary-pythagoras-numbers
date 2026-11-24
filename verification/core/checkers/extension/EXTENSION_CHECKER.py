#!/usr/bin/env python3
"""Exact checker for the extension results on ternary forms and the model four-fold.

Python standard library only (integers and fractions), no assert statements, fails closed (exit code 1 if any
item fails), same output under `python3 -I -O`.  Companion text: verification/core/proofs/EXTENSION_PROOF.md.

Items
 [HR]   Hurwitz-Radon systems A_1..A_{m+1} of size 2^m (m = 1..5): A_i^T A_j + A_j^T A_i = 2 delta_ij I.
 [ID]   the polynomial identity C^T C = sigma * I for C = sum_j s_j A_j (Theorem A), on explicit forms.
 [IX]   the index inequality of Theorem A on explicit integer data (exact inertia).
 [CX3]  counterexample to the matrix index inequality for ternary forms:
        L on S_6 with pos(Q_L on S_3) = 1, three rows l_j * v_j^T (l_j linear, v_j in Z^2) with
        pos( b -> sum_j Q_L(l_j (v_j . b)) on S_2^2 ) = 3 > 2 * 1.
 [CXA]  counterexample to the abstract (bilinear) version on R^3 (x) R^3.
 [EN]   Diesel enumeration of the admissible Gorenstein degree types for 2d = 8, 10, 12, 14 and the rule
        (D1 / common factor / Proposition E / Segre / F) that removes each of them.
 [XD]   the model 4-fold X = {x1 y1 + x2 y2 + x3 y3 = 0} in P^2 x P^3: dim R_1 = 11, dim R_2 = 48.
 [XS]   seven explicit bilinear forms h_k with sum_k h_k R_1 = R_2 (the map (h_k) -> sum h_k^2 is a submersion there).
 [XI]   the polynomial identities used in the proof of Theorem F.
 [XE]   an explicit rank-4 functional on X that is first-order critical (K.R_1 = ker Lambda is a hyperplane) and
        fails the second-order test of Theorem F (illustration; the proof does not depend on it).
 [NC]   negative controls.
"""
import sys
from fractions import Fraction
from itertools import combinations_with_replacement

RESULTS = []


def check(tag, text, cond):
    ok = bool(cond)
    RESULTS.append(ok)
    print("[%s] %s  %s" % ("PASS" if ok else "FAIL", tag, text))
    return ok


# ---------------------------------------------------------------- linear algebra over Q

def inertia(M):
    """(pos, neg, zero) of a rational symmetric matrix; exact symmetric elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    for i in range(n):
        if len(A[i]) != n:
            return None
        for j in range(i):
            if A[i][j] != A[j][i]:
                return None
    pos = neg = 0
    active = list(range(n))
    while active:
        piv = None
        for i in active:
            if A[i][i] != 0:
                piv = i
                break
        if piv is None:
            pair = None
            for a, i in enumerate(active):
                for j in active[a + 1:]:
                    if A[i][j] != 0:
                        pair = (i, j)
                        break
                if pair:
                    break
            if pair is None:
                break
            i, j = pair
            for k in active:
                A[i][k] += A[j][k]
            for k in active:
                A[k][i] += A[k][j]
            piv = i
        p = A[piv][piv]
        if p > 0:
            pos += 1
        else:
            neg += 1
        rest = [k for k in active if k != piv]
        for k in rest:
            ck = A[k][piv] / p
            if ck == 0:
                continue
            rowp, rowk = A[piv], A[k]
            for l in rest:
                if rowp[l] != 0:
                    rowk[l] -= ck * rowp[l]
        active = rest
    return pos, neg, n - pos - neg


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    out = [[0] * p for _ in range(n)]
    for i in range(n):
        Ai, row = A[i], out[i]
        for k in range(m):
            a = Ai[k]
            if a == 0:
                continue
            Bk = B[k]
            for j in range(p):
                if Bk[j] != 0:
                    row[j] += a * Bk[j]
    return out


def transpose(A):
    return [list(r) for r in zip(*A)]


def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------- ternary forms

_mon, _idx = {}, {}


def N(t):
    return (t + 1) * (t + 2) // 2 if t >= 0 else 0


def monomials(k):
    if k not in _mon:
        _mon[k] = [(i, j, k - i - j) for i in range(k, -1, -1) for j in range(k - i, -1, -1)]
        _idx[k] = {m: n for n, m in enumerate(_mon[k])}
    return _mon[k]


def mon_index(k):
    monomials(k)
    return _idx[k]


def mul(f, a, g, b):
    ma, mb, ix = monomials(a), monomials(b), mon_index(a + b)
    out = [0] * N(a + b)
    for i, u in enumerate(ma):
        if f[i] == 0:
            continue
        for j, v in enumerate(mb):
            if g[j] != 0:
                out[ix[(u[0] + v[0], u[1] + v[1], u[2] + v[2])]] += f[i] * g[j]
    return out


def catalecticant(L, i, j):
    mi, mj, ix = monomials(i), monomials(j), mon_index(i + j)
    return [[L[ix[(u[0] + v[0], u[1] + v[1], u[2] + v[2])]] for v in mj] for u in mi]


def mult_matrix(f, a, b):
    ma, mb, ix = monomials(a), monomials(b), mon_index(a + b)
    M = [[0] * N(b) for _ in range(N(a + b))]
    for i, u in enumerate(ma):
        if f[i] == 0:
            continue
        for j, v in enumerate(mb):
            M[ix[(u[0] + v[0], u[1] + v[1], u[2] + v[2])]][j] += f[i]
    return M


def form_matrix(L, d, V, degs):
    """matrix of b -> sum_k L((sum_i v_ki b_i)^2) on (+)_i S_{q_i}; q_i = degs[i], deg v_ki = d - q_i."""
    QL = catalecticant(L, d, d)
    tot = sum(N(q) for q in degs)
    M = [[0] * tot for _ in range(tot)]
    for row in V:
        blocks = [mult_matrix(row[i], d - degs[i], degs[i]) for i in range(len(degs))]
        A = [sum((blocks[i][t] for i in range(len(degs))), []) for t in range(N(d))]
        T = matmul(transpose(A), matmul(QL, A))
        for i in range(tot):
            for j in range(tot):
                M[i][j] += T[i][j]
    return M


# ---------------------------------------------------------------- [HR]

def hurwitz_radon(m):
    """m+1 integer matrices of size 2^m: A_1 = I, A_{j+1} = X^{(j-1)} (x) J (x) I^{(m-j)}."""
    J = [[0, -1], [1, 0]]
    X = [[0, 1], [1, 0]]
    I2 = [[1, 0], [0, 1]]
    fam = [eye(2 ** m)]
    for j in range(1, m + 1):
        M = [[1]]
        for pos in range(1, m + 1):
            M = kron(M, X if pos < j else (J if pos == j else I2))
        fam.append(M)
    return fam


def hr_ok(fam):
    n = len(fam[0])
    for i in range(len(fam)):
        for j in range(i, len(fam)):
            P = matmul(transpose(fam[i]), fam[j])
            Q = matmul(transpose(fam[j]), fam[i])
            for a in range(n):
                for b in range(n):
                    want = (2 if a == b else 0) if i == j else 0
                    if P[a][b] + Q[a][b] != want:
                        return False
    return True


def item_HR():
    for m in range(1, 6):
        fam = hurwitz_radon(m)
        check("HR", "m = %d: %d matrices of size %d satisfy A_i^T A_j + A_j^T A_i = 2 delta_ij I" % (m, len(fam), 2 ** m), hr_ok(fam))
    bad = hurwitz_radon(3)
    bad[2][0][0] = 1  # tamper
    check("NC", "tampered Hurwitz-Radon family is rejected", not hr_ok(bad))


# ---------------------------------------------------------------- [ID], [IX]

X1 = [1, 0, 0]
Y1 = [0, 1, 0]
Z1 = [0, 0, 1]


def poly_matrix_gram(fam, forms, k):
    """entries of C^T C for C = sum_j forms[j] * fam[j]; forms of degree k; returns dict (a,b) -> coefficient list."""
    n = len(fam[0])
    out = {}
    for a in range(n):
        for b in range(n):
            acc = [0] * N(2 * k)
            for i in range(len(fam)):
                for j in range(len(fam)):
                    c = sum(fam[i][mu][a] * fam[j][mu][b] for mu in range(n))
                    if c != 0:
                        pr = mul(forms[i], k, forms[j], k)
                        acc = [u + c * v for u, v in zip(acc, pr)]
            out[(a, b)] = acc
    return out


def item_ID():
    fam = hurwitz_radon(2)  # 3 matrices of size 4
    forms = [X1, Y1, Z1]
    sigma = [0] * N(2)
    for f in forms:
        sigma = [u + v for u, v in zip(sigma, mul(f, 1, f, 1))]
    G = poly_matrix_gram(fam, forms, 1)
    ok = all(G[(a, b)] == (sigma if a == b else [0] * N(2)) for a in range(4) for b in range(4))
    check("ID", "C = x A_1 + y A_2 + z A_3 (size 4): C^T C = (x^2+y^2+z^2) I as polynomial matrices", ok)
    fam = hurwitz_radon(4)  # 5 matrices of size 16
    forms = [[1, 2, 0, -1, 3, 1], [0, 1, 1, 2, -1, 0], [2, 0, -3, 1, 1, 1], [1, -1, 1, 0, 2, -2], [0, 3, 1, 1, 0, 1]]
    sigma = [0] * N(4)
    for f in forms:
        sigma = [u + v for u, v in zip(sigma, mul(f, 2, f, 2))]
    G = poly_matrix_gram(fam, forms, 2)
    ok = all(G[(a, b)] == (sigma if a == b else [0] * N(4)) for a in range(16) for b in range(16))
    check("ID", "five quadrics s_j, C = sum s_j A_j (size 16): C^T C = (sum s_j^2) I", ok)
    forms_bad = [X1, Y1, [0, 1, 1]]  # still fine as forms, but compare with a wrong sigma
    Gb = poly_matrix_gram(hurwitz_radon(2), forms_bad, 1)
    wrong = [0] * N(2)
    for f in [X1, Y1, Z1]:
        wrong = [u + v for u, v in zip(wrong, mul(f, 1, f, 1))]
    check("NC", "a wrong value of sigma is rejected by the identity test", not all(Gb[(a, a)] == wrong for a in range(4)))


# the functional of item [CX3]: integers, index = monomials(6) (x^i y^j z^k, i descending, then j descending)
L_CX = [-1000000, 482139, -51541, -268513, 42173, -11414, 133210, -13479, -1585, 3795, -94678, 22940, -19022, 7325,
        -17460, 22080, 20024, -13023, 14559, -20329, -14076, -77952, 9950, -76750, -62597, -228368, -419763, -993537]
ELL_CX = [[-97, 149, -55], [-63, -112, 65], [53, -86, -167]]
V_CX = [[35, 94], [-99, -17], [64, -77]]


def item_IX():
    d = 3
    QL = catalecticant(L_CX, d, d)
    iq = inertia(QL)
    check("IX", "inertia of Q_L on S_3 for the functional L of [CX3] is (1, 9, 0): got %s" % (iq,), iq == (1, 9, 0))
    # sigma = sum of squares of forms of degree k; form b -> L(sigma b^2) on S_{d-k}
    tests = [
        ("x^2+y^2+z^2", 1, [X1, Y1, Z1]),
        ("(x-2y)^2+(3z+y)^2", 1, [[1, -2, 0], [0, 1, 3]]),
        ("sum of 4 squares of quadrics", 2, [[1, 0, 2, -1, 1, 0], [0, 1, -1, 2, 0, 3], [2, -1, 0, 1, 1, -2], [1, 1, 1, 0, -3, 1]]),
    ]
    for name, k, forms in tests:
        M = [[0] * N(d - k) for _ in range(N(d - k))]
        for s in forms:
            A = mult_matrix(s, k, d - k)
            T = matmul(transpose(A), matmul(QL, A))
            for i in range(N(d - k)):
                for j in range(N(d - k)):
                    M[i][j] += T[i][j]
        im = inertia(M)
        check("IX", "sigma = %s: inertia of b -> L(sigma b^2) on S_%d is %s; pos <= 1 and neg <= 9" % (name, d - k, im),
              im is not None and im[0] <= iq[0] and im[1] <= iq[1])


# ---------------------------------------------------------------- [CX3]

def item_CX3():
    d = 3
    V = [[[c * V_CX[j][0] for c in ELL_CX[j]], [c * V_CX[j][1] for c in ELL_CX[j]]] for j in range(3)]
    iq = inertia(catalecticant(L_CX, d, d))
    iF = inertia(form_matrix(L_CX, d, V, [2, 2]))
    check("CX3", "pos(Q_L on S_3) = 1: inertia %s" % (iq,), iq == (1, 9, 0))
    check("CX3", "F(b) = sum_j L((l_j (v_j.b))^2) on S_2^2 has inertia (3, 9, 0): got %s" % (iF,), iF == (3, 9, 0))
    check("CX3", "so pos(F) = 3 > (number of columns) * pos(Q_L) = 2", iF is not None and iq is not None and iF[0] > 2 * iq[0])
    # negative control: L' = 5 ev_(1,1,1) - (sum of squares of the 28 monomial evaluations at a grid) has pos 1 and F obeys the bound
    pts = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (0, 1) if (a, b, c) != (0, 0, 0)]
    Lp = [0] * N(6)
    for p in pts + [(2, 1, 1), (1, 2, -1), (1, -2, 2), (2, -1, -2), (-2, 2, 1), (3, 1, 2)]:
        ev = [p[0] ** m[0] * p[1] ** m[1] * p[2] ** m[2] for m in monomials(6)]
        Lp = [u - v for u, v in zip(Lp, ev)]
    z0 = (1, 1, 1)
    ev0 = [z0[0] ** m[0] * z0[1] ** m[1] * z0[2] ** m[2] for m in monomials(6)]
    Lp = [u + 100000 * v for u, v in zip(Lp, ev0)]
    iq2 = inertia(catalecticant(Lp, d, d))
    iF2 = inertia(form_matrix(Lp, d, V, [2, 2]))
    check("NC", "control functional (one heavy positive point): pos(Q) = %s, pos(F) = %s <= 2 pos(Q)" % (iq2[0], iF2[0]),
          iq2[0] == 1 and iF2[0] <= 2 * iq2[0])
    Lt = list(L_CX)
    Lt[0] = -Lt[0]
    it = inertia(catalecticant(Lt, d, d))
    check("NC", "tampered L (sign of one moment flipped) no longer has inertia (1, 9, 0): %s" % (it,), it != (1, 9, 0))


# ---------------------------------------------------------------- [CXA]

def item_CXA():
    u, s = 3, 2
    idx = lambda a, b, n: a * n + b
    X0 = [[0] * (u * u) for _ in range(u * u)]
    for j in range(u):
        for l in range(u):
            for j2 in range(u):
                for l2 in range(u):
                    X0[idx(j, l, u)][idx(j2, l2, u)] = (1 if (j == l and j2 == l2) else 0) - (1 if (j == j2 and l == l2) else 0) + (1 if (j == l2 and l == j2) else 0)
    i0 = inertia(X0)
    pt = all(X0[idx(j, l, u)][idx(j2, l2, u)] == X0[idx(j, l2, u)][idx(j2, l, u)] for j in range(u) for l in range(u) for j2 in range(u) for l2 in range(u))
    vs = [(2, 0), (-1, 2), (-1, -2)]
    F = [[0] * (u * s) for _ in range(u * s)]
    for j in range(u):
        for a in range(u):
            for b in range(s):
                for a2 in range(u):
                    for b2 in range(s):
                        F[idx(a, b, s)][idx(a2, b2, s)] += vs[j][b] * vs[j][b2] * X0[idx(a, j, u)][idx(a2, j, u)]
    iF = inertia(F)
    check("CXA", "X0 = |1><1| - I + FLIP on R^3 (x) R^3 has inertia (1, 3, 5): got %s" % (i0,), i0 == (1, 3, 5))
    check("CXA", "X0 is invariant under partial transposition", pt)
    check("CXA", "sum_j (1 (x) M_j)^T X0 (1 (x) M_j), M_j = e_j v_j^T, has inertia (3, 3, 0): got %s (bound 2 violated)" % (iF,), iF == (3, 3, 0))
    # control: for the product-type form X1 = N (e_1 (x) e_1)(e_1 (x) e_1)^T - I the bound holds
    X1 = [[(-1 if a == b else 0) for b in range(u * u)] for a in range(u * u)]
    X1[0][0] += 10
    F1 = [[0] * (u * s) for _ in range(u * s)]
    for j in range(u):
        for a in range(u):
            for b in range(s):
                for a2 in range(u):
                    for b2 in range(s):
                        F1[idx(a, b, s)][idx(a2, b2, s)] += vs[j][b] * vs[j][b2] * X1[idx(a, j, u)][idx(a2, j, u)]
    check("NC", "control (product form): pos = %s, image pos = %s <= 2" % (inertia(X1)[0], inertia(F1)[0]), inertia(X1)[0] == 1 and inertia(F1)[0] <= 2)


# ---------------------------------------------------------------- [EN]

def hilbert(Q, d):
    j = 2 * d
    P = [j + 3 - q for q in Q]
    return [N(t) - sum(N(t - q) for q in Q) + sum(N(t - p) for p in P) - N(t - j - 3) for t in range(j + 1)]


def minimal(Q, d):
    Q = sorted(Q)
    j = 2 * d
    changed = True
    while changed:
        changed = False
        for a in range(len(Q)):
            for b in range(a + 1, len(Q)):
                if Q[a] + Q[b] == j + 3:
                    Q = [q for i, q in enumerate(Q) if i not in (a, b)]
                    changed = True
                    break
            if changed:
                break
    return Q


def candidates(d):
    j = 2 * d
    out, seen = [], set()
    for k in range(2, d + 2):
        w = j - 2 * k + 2
        if w < 0:
            continue
        for half in combinations_with_replacement(range(0, w // 2 + 1), k):
            a = list(half) + [w - x for x in reversed(half)]
            Q = [k] + [k + x for x in a]
            T = hilbert(Q, d)
            if any(t <= 0 for t in T) or T[1] != 3:
                continue
            Qm = minimal(Q, d)
            low = [q for q in Qm if q <= d]
            if len(low) < 3:
                continue
            if len(low) == 3 and sum(low) != 2 * d + 3:
                continue
            if N(d) - T[d] < d + 1:
                continue
            high = [q for q in Qm if q >= d + 1]
            mm = min(high) if high else 10 ** 9
            P = [j + 3 - q for q in Qm]
            bound = sum(N(j - q) for q in low) - sum(N(j - p) for p in P if p < mm)
            if bound < N(j) - 1:
                continue
            if T[d] < 3 * d - 2:
                continue
            key = (tuple(T), tuple(Qm))
            if key not in seen:
                seen.add(key)
                out.append((T, Qm))
    return out


def rule(d, T, Q):
    """which stated rule removes the type; returns (name, numerical side condition holds)."""
    dimJ = N(d) - T[d]
    e = dimJ - (d + 1)
    q1 = min(Q)
    low = [q for q in Q if q <= d]
    nd = sum(1 for q in low if q == d)
    P = [2 * d + 3 - q for q in Q]
    if N(d - q1) - e >= 2:
        return "D1", True  # dim(U cap f S_{d-q1}) >= d+1 + N(d-q1) - dim J_d >= 2
    if len(low) == 3 and max(low) == d and sum(low) == 2 * d + 3:
        return "E", d >= 5  # complete intersection with a generator of degree d: needs (d-2) n_+ > 2
    lowest = [q for q in low if q < d]
    if len(lowest) == 3 and all(q == d - 1 for q in lowest) and all(p > d for p in P if True) and len(low) == 3 + nd:
        # three generators of degree d-1 without relation of degree <= d, plus nd generators of degree d
        rows = d + 1 - nd
        return "Segre", rows >= 7 and 6 + nd <= d and dimJ == 9 + nd
    # common factor rule: all generators of degree < d have a common factor of degree t >= 2 forced by
    # (len-1) relations of degree min+... ; here: generators of degree < d number m, relations of degree q1+2 (if q1 is
    # the unique smallest) or q1+1 (if all equal) number m-1
    if len(lowest) >= 3:
        m = len(lowest)
        rel = sorted(P)[: m - 1]
        target = max(lowest) + 1
        if len(set(rel)) == 1 and rel[0] == target and len(low) == m + nd and nd == 1:
            # f_i = g m_i with deg g >= 2 ; J_d = g W (+) <f>, so >= d rows are multiples of g and
            # py(3, 2(d-2)) = d-1 (known for d-2 <= 6) gives length(p) <= (d-1) + 1 = d
            return "common factor", (d - 2) <= 6 and dimJ - 1 >= 1
    if d == 7 and sorted(Q) == [6, 6, 6, 6, 10]:
        # Theorem G: dim J_6 = 4, no generator of degree 7, dim J_7 = 11 = 3*4 - 1 (exactly one linear syzygy);
        # the model 4-fold X has py(X) <= 7 (Theorem F)
        return "F", (N(6) - T[6] == 4 and dimJ == 11 and 7 not in Q and min(Q) == 6)
    return "OPEN", True


EXPECT = {
    4: {(3, 4, 4): "D1"},
    5: {(3, 5, 5): "D1", (4, 4, 5): "D1", (4, 5, 5, 5, 7): "D1"},
    6: {(3, 6, 6): "D1", (4, 4, 6, 6, 10): "D1", (4, 5, 6): "D1", (4, 6, 6, 6, 8): "D1", (5, 5, 5): "Segre",
        (5, 5, 6, 6, 8): "D1", (5, 6, 6, 6, 6, 8, 8): "D1"},
    7: {(3, 7, 7): "D1", (4, 4, 7, 7, 12): "D1", (4, 5, 5, 7, 8, 11, 11): "common factor", (4, 6, 7): "D1",
        (4, 7, 7, 7, 9): "D1", (5, 5, 5, 5, 7, 8, 11, 11, 11): "common factor", (5, 5, 7): "E",
        (5, 5, 7, 7, 7, 9, 11): "D1", (5, 5, 7, 7, 8, 8, 11): "D1", (5, 6, 6): "D1", (5, 6, 7, 7, 9): "D1",
        (5, 7, 7, 7, 7, 9, 9): "D1", (5, 7, 7, 7, 8): "D1", (6, 6, 6, 6, 10): "F", (6, 6, 6, 7, 9): "Segre",
        (6, 6, 7, 7, 7, 9, 9): "D1", (6, 6, 7, 7, 8): "D1", (6, 7, 7, 7, 7, 7, 9, 9, 9): "D1"},
}


def item_EN():
    for d in (4, 5, 6, 7):
        c = candidates(d)
        got = {}
        allok = True
        for T, Q in c:
            name, side = rule(d, T, Q)
            got[tuple(Q)] = name
            allok = allok and side
            print("      2d = %2d  Q = %-34s dim J_d = %2d  e = %d  rule: %s" % (2 * d, list(Q), N(d) - T[d], N(d) - T[d] - d - 1, name))
        check("EN", "2d = %d: %d admissible types, classification as stated, side conditions hold" % (2 * d, len(c)),
              got == EXPECT[d] and allok)
    opens = [(d, Q) for d in (4, 5, 6, 7) for Q, nm in EXPECT[d].items() if nm == "OPEN"]
    check("EN", "every admissible type for 2d = 8, 10, 12, 14 is removed by one of the rules (no type is left open)", opens == [])
    Fs = [(d, Q) for d in (4, 5, 6, 7) for Q, nm in EXPECT[d].items() if nm == "F"]
    check("EN", "rule F (model 4-fold) is used exactly once, for {6,6,6,6,10} at 2d = 14", Fs == [(7, (6, 6, 6, 6, 10))])
    # negative controls
    T = hilbert([6, 6, 6, 6, 10], 7)
    check("NC", "rule D1 does not apply to {6,6,6,6,10}: N(1) - e = %d < 2" % (N(1) - (N(7) - T[7] - 8)), N(1) - (N(7) - T[7] - 8) < 2)
    T5 = hilbert([5, 5, 5], 6)
    check("NC", "rule D1 does not apply to {5,5,5} at 2d = 12", N(1) - (N(6) - T5[6] - 7) < 2)
    check("NC", "the Hilbert function of {3,4,4} is (1,3,6,9,10,9,6,3,1)", hilbert([3, 4, 4], 4) == [1, 3, 6, 9, 10, 9, 6, 3, 1])


# ---------------------------------------------------------------- model 4-fold X (Theorem F)

def rank_q(rows):
    """rank of a rational matrix, exact elimination"""
    A = [[Fraction(x) for x in r] for r in rows]
    if not A:
        return 0
    ncols = len(A[0])
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(A)):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        rowp = A[rk]
        p = rowp[c]
        for r in range(rk + 1, len(A)):
            rowr = A[r]
            if rowr[c] != 0:
                f = rowr[c] / p
                for cc in range(c, ncols):
                    if rowp[cc] != 0:
                        rowr[cc] -= f * rowp[cc]
        rk += 1
        if rk == len(A):
            break
    return rk


def nullspace_q(rows, ncols):
    """basis (list of vectors) of {v in Q^ncols : rows . v = 0}, exact"""
    A = [[Fraction(x) for x in r] for r in rows]
    pivots = []
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(A)):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        p = A[rk][c]
        A[rk] = [v / p for v in A[rk]]
        for r in range(len(A)):
            if r != rk and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[rk])]
        pivots.append(c)
        rk += 1
        if rk == len(A):
            break
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fcol in free:
        v = [Fraction(0)] * ncols
        v[fcol] = Fraction(1)
        for r, c in enumerate(pivots):
            v[c] = -A[r][fcol]
        basis.append(v)
    return basis


# bilinear forms in (x1,x2,x3; y1..y4): vectors of length 12, coefficient of x_i y_j at index 4 i + j
# forms of bidegree (2,2): vectors of length 60, monomial x_i x_k y_j y_l (i <= k, j <= l)
XX = [(i, k) for i in range(3) for k in range(i, 3)]
YY = [(j, l) for j in range(4) for l in range(j, 4)]
M22 = {(xx, yy): n for n, (xx, yy) in enumerate((a, b) for a in XX for b in YY)}
REL = [1 if (m // 4) == (m % 4) else 0 for m in range(12)]  # x1 y1 + x2 y2 + x3 y3


def bil_mul(b, c):
    out = [0] * 60
    for m in range(12):
        if b[m] == 0:
            continue
        i, j = divmod(m, 4)
        for n in range(12):
            if c[n] == 0:
                continue
            k, l = divmod(n, 4)
            out[M22[((min(i, k), max(i, k)), (min(j, l), max(j, l)))]] += b[m] * c[n]
    return out


def unit12(m):
    return [1 if n == m else 0 for n in range(12)]


def relation_rows():
    return [bil_mul(REL, unit12(m)) for m in range(12)]


def span_products(forms):
    """rows spanning (span of forms) . (all bilinear forms) inside the 60-dimensional space"""
    return [bil_mul(f, unit12(m)) for f in forms for m in range(12)]


def item_XD():
    rr = rank_q(relation_rows())
    check("XD", "the multiples (x.y') * (bilinear) span a space of dimension 12: got %d; so dim R_2 = 60 - 12 = 48 and dim R_1 = 11" % rr, rr == 12)


def lcg_forms(count, seed):
    """deterministic small integers in [-3, 3]"""
    out, st = [], seed
    for _ in range(count):
        f = []
        for _m in range(12):
            st = (st * 1103515245 + 12345) % (2 ** 31)
            f.append((st >> 16) % 7 - 3)
        out.append(f)
    return out


def item_XS():
    H = lcg_forms(7, 2026)
    rows = relation_rows() + span_products(H)
    rk = rank_q(rows)
    check("XS", "seven explicit bilinear forms h_k: relations + sum_k h_k R_1 have rank %d = 60, i.e. sum_k h_k R_1 = R_2" % rk, rk == 60)
    rk4 = rank_q(relation_rows() + span_products(H[:4]))
    check("NC", "with only four of the forms the rank is %d < 60 (no submersion)" % rk4, rk4 < 60)


# tiny exact polynomial arithmetic: dict {exponent tuple: coefficient}
def p_add(a, b, sign=1):
    out = dict(a)
    for m, c in b.items():
        v = out.get(m, 0) + sign * c
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out


def p_mul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(u + v for u, v in zip(m1, m2))
            v = out.get(m, 0) + c1 * c2
            if v == 0:
                out.pop(m, None)
            else:
                out[m] = v
    return out


def p_var(i, n=7):
    return {tuple(1 if j == i else 0 for j in range(n)): 1}


def p_cross(u, v):
    return [p_add(p_mul(u[1], v[2]), p_mul(u[2], v[1]), -1),
            p_add(p_mul(u[2], v[0]), p_mul(u[0], v[2]), -1),
            p_add(p_mul(u[0], v[1]), p_mul(u[1], v[0]), -1)]


def p_dot(u, v):
    out = {}
    for a, b in zip(u, v):
        out = p_add(out, p_mul(a, b))
    return out


def item_XI():
    x = [p_var(0), p_var(1), p_var(2)]
    w = [p_var(3), p_var(4), p_var(5)]
    ell = p_var(6)
    xw = p_cross(x, w)
    check("XI", "x . (x times w) = 0 as a polynomial identity", p_dot(x, xw) == {})
    lhs_vec = [p_add(xw[i], p_mul(ell, x[i])) for i in range(3)]
    lhs = p_dot(lhs_vec, lhs_vec)
    rhs = p_add(p_mul(p_dot(x, x), p_add(p_dot(w, w), p_mul(ell, ell))), p_mul(p_dot(x, w), p_dot(x, w)), -1)
    check("XI", "|x times w + l x|^2 = |x|^2 (|w|^2 + l^2) - (x.w)^2", lhs == rhs and lhs != {})
    one = {(0,) * 7: 1}
    tot = {}
    for i in range(3):
        e = [one if j == i else {} for j in range(3)]
        c = p_cross(x, e)
        tot = p_add(tot, p_dot(c, c))
    two_xx = p_add(p_dot(x, x), p_dot(x, x))
    check("XI", "sum_i |x times e_i|^2 = 2 |x|^2", tot == two_xx)
    check("NC", "the false identity sum_i |x times e_i|^2 = 3 |x|^2 is rejected", tot != p_add(two_xx, p_dot(x, x)))


Z_EX = [[[0, 2, 1], [-2, 1, 2], [0, -2, -1]],
        [[2, 0, 1], [2, 0, 0], [0, 0, -2]],
        [[2, 2, 1], [-1, -2, -1], [0, 1, 0]],
        [[0, -2, 0], [-1, 0, 1], [-2, 0, 0]]]


def minor_system(Zs):
    """rows: for each 2x2 minor position, the coefficients of the symmetric unknown s_ab (a <= b)"""
    idx = [(a, b) for a in range(4) for b in range(a, 4)]
    rows = []
    for i in range(3):
        for k in range(i + 1, 3):
            for j in range(3):
                for l in range(j + 1, 3):
                    row = []
                    for (a, b) in idx:
                        v = Zs[a][i][j] * Zs[b][k][l] - Zs[a][i][l] * Zs[b][k][j]
                        if a != b:
                            v += Zs[b][i][j] * Zs[a][k][l] - Zs[b][i][l] * Zs[a][k][j]
                        row.append(v)
                    rows.append(row)
    return rows, idx


def functional_from(Zs):
    """returns (rank of the minor system, s (4x4, rational) or None, Q (12x12))"""
    rows, idx = minor_system(Zs)
    rk = rank_q(rows)
    ker = nullspace_q(rows, 10)
    if len(ker) != 1:
        return rk, None, None
    s = [[Fraction(0)] * 4 for _ in range(4)]
    for c, (a, b) in zip(ker[0], idx):
        s[a][b] = s[b][a] = c
    vec = [[Zs[a][m // 4][m % 4] if m % 4 < 3 else 0 for m in range(12)] for a in range(4)]
    Q = [[sum(s[a][b] * vec[a][m] * vec[b][n] for a in range(4) for b in range(4)) for n in range(12)] for m in range(12)]
    return rk, s, Q


def theta_system(Zs):
    """linear conditions on Theta (3x3, index 3 m + q) expressing that Z Theta is symmetric for the given Z"""
    rows = []
    for Z in Zs:
        for (p, q) in ((0, 1), (0, 2), (1, 2)):
            row = [0] * 9
            for m in range(3):
                row[3 * m + q] += Z[p][m]
                row[3 * m + p] -= Z[q][m]
            rows.append(row)
    return rows


def item_XE():
    Zs = Z_EX
    check("XE", "the four matrices Z_a are traceless and linearly independent",
          all(Z[0][0] + Z[1][1] + Z[2][2] == 0 for Z in Zs) and rank_q([[Z[i][j] for i in range(3) for j in range(3)] for Z in Zs]) == 4)
    rk, s, Q = functional_from(Zs)
    check("XE", "the nine 2x2 minors restricted to V_4 have rank %d = 9: exactly one symmetric tensor s on V_4 kills them" % rk, rk == 9 and s is not None)
    if s is None:
        return
    isg = inertia(s)
    check("XE", "s is nondegenerate and indefinite: inertia %s" % (isg,), isg is not None and isg[2] == 0 and isg[0] >= 1 and isg[1] >= 1)
    pt = all(Q[4 * i + j][4 * k + l] == Q[4 * k + j][4 * i + l] for i in range(3) for k in range(3) for j in range(4) for l in range(4))
    killrel = all(sum(Q[m][n] * REL[n] for n in range(12)) == 0 for m in range(12))
    check("XE", "Q = sum s_ab Z_a (x) Z_b is invariant under exchange of the two x-indices and kills x.y' (so it is a functional Lambda on R_2)", pt and killrel)
    iq = inertia(Q)
    check("XE", "the Hankel form Q_Lambda on bilinear forms has inertia %s (rank 4, indefinite)" % (iq,), iq is not None and iq[0] + iq[1] == 4 and iq[0] >= 1 and iq[1] >= 1)
    K = nullspace_q(Q, 12)
    rows = relation_rows() + span_products(K)
    rk2 = rank_q(rows)
    lam = [Q[4 * xx[0] + yy[0]][4 * xx[1] + yy[1]] for (xx, yy) in sorted(M22, key=M22.get)]
    vanish = all(sum(a * b for a, b in zip(lam, r)) == 0 for r in rows)
    check("XE", "K = ker Q_Lambda has dimension %d (7 modulo x.y'); relations + K.R_1 have rank %d = 59: K.R_1 is a hyperplane of R_2, and Lambda vanishes on it" % (len(K), rk2),
          len(K) == 8 and rk2 == 59 and vanish and any(v != 0 for v in lam))
    rkT = rank_q(theta_system(Zs))
    check("XE", "no Theta != 0 with Z Theta symmetric for all Z in V_4 (rank of the 12 x 9 system: %d = 9)" % rkT, rkT == 9)
    # second-order test with the identity metric: D = I (x) tau - Q on 3x3 matrices omega
    Q9 = [[Q[4 * i + j][4 * k + l] for k in range(3) for l in range(3)] for i in range(3) for j in range(3)]
    tau = [[sum(Q9[3 * i + j][3 * i + l] for i in range(3)) for l in range(3)] for j in range(3)]
    D = [[(tau[j][l] if i == k else 0) - Q9[3 * i + j][3 * k + l] for k in range(3) for l in range(3)] for i in range(3) for j in range(3)]
    iD = inertia(D)
    check("XE", "D = I (x) tau - Q has inertia %s: it is indefinite, so neither sign of Lambda passes the second-order test" % (iD,),
          iD is not None and iD[0] >= 1 and iD[1] >= 1)
    # negative controls
    pts = [([1, 0, 0], [0, 1, 0]), ([0, 1, 0], [0, 0, 1]), ([1, 1, 0], [1, -1, 1]), ([1, 2, 1], [1, 0, -1])]
    Zp = [[[x[i] * y[j] for j in range(3)] for i in range(3)] for x, y in pts]
    okp = all(sum(x[i] * y[i] for i in range(3)) == 0 for x, y in pts)
    vecs = [[Z[m // 4][m % 4] if m % 4 < 3 else 0 for m in range(12)] for Z in Zp]
    Kp = nullspace_q(vecs + [REL], 12)
    rk3 = rank_q(relation_rows() + span_products(Kp + [REL]))
    check("NC", "control: four real points of X (rank-one matrices): the forms vanishing on them generate rank %d = 56 < 59 (not a hyperplane)" % rk3, okp and rk3 == 56)
    Zsym = [[[1, 0, 0], [0, -1, 0], [0, 0, 0]], [[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, 0, 0], [0, 1, 1], [0, 1, -1]]]
    rkS = rank_q(theta_system(Zsym))
    check("NC", "control: for four symmetric traceless matrices the Theta-system has rank %d < 9 (Theta = identity is a solution)" % rkS, rkS < 9)


def main():
    item_HR()
    item_ID()
    item_IX()
    item_CX3()
    item_CXA()
    item_EN()
    item_XD()
    item_XS()
    item_XI()
    item_XE()
    n_fail = sum(1 for r in RESULTS if not r)
    print("SUMMARY: %d checks, %d failed" % (len(RESULTS), n_fail))
    if n_fail != 0 or len(RESULTS) == 0:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
