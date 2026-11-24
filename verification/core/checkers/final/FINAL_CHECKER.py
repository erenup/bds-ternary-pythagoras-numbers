#!/usr/bin/env python3
"""Final exact checker for the uniform proof.

Python standard library only (integers and fractions).  No assert statements; every check is recorded, and the
exit status is 1 if any check fails or if no check ran.  Output is deterministic and identical under
`python3 -I -O`.

Items
 [LA]  self-test of the exact linear algebra (rank, kernel, inertia).
 [P3]  Proposition 3 (numerical part): for every Gorenstein h-vector of codimension <= 3 and socle degree 2d,
       2 <= d <= 10, the identity 2 DT(d) = #{q_i <= d+1} - #{q_i >= d+2} - 1 for the degree set read off from the
       Hilbert series; number of admissible degree types (conditions (i)-(v) of BDS / the extension proof) for 2d = 8..20;
       every admissible type has DT(d) >= 1.
 [GEN] Lemma 3.1 / Corollary 3.2 on explicit Gorenstein ideals: dim J_i / m_1 J_{i-1} = 1 - D2T(i), i <= d+2,
       for two pencils; number of generators sigma = d - DT(d-1); dim m_1 J_{d-1} = dim J_d - 1 + D2T(d).
 [ID]  the polynomial identity of Step 2 of the proof of Theorem 1 for an explicit pair (C_1, C_2).
 [T1]  Theorem 1 (binary index lemma) on exact data: L_CX composed with GL_3 and arbitrary binary pencils,
       together with matched transported ternary/binary controls and a sharp column-bound instance.
 [IDX] Theorem 2 on exact complete intersections and the non-complete-intersection type (6,6,6,6,10): counts r,
       sigma, the matrix Pi, exact inertia of q, of F on the syzygies and on N^perp.
 [A]   one exact factor identity C^T C = Pi with prescribed column degrees (not a full induction run).
 [NC]  negative controls.
"""
import sys
from fractions import Fraction
from math import gcd

RESULTS = []
THEOREM2_SHARP = []


def check(tag, text, cond):
    ok = bool(cond)
    RESULTS.append(ok)
    print("[%s] %s  %s" % ("PASS" if ok else "FAIL", tag, text))
    return ok


# ------------------------------------------------------------------ exact linear algebra

def _normalize(row):
    g = 0
    for x in row:
        g = gcd(g, x)
    if g > 1:
        return [x // g for x in row]
    return row


def _to_int_rows(rows):
    out = []
    for r in rows:
        den = 1
        for x in r:
            if isinstance(x, Fraction):
                den = den * x.denominator // gcd(den, x.denominator)
        out.append(_normalize([int(Fraction(x) * den) for x in r]))
    return out


def gauss_jordan(rows, ncols):
    """integer Gauss-Jordan elimination.  Returns (list of reduced rows, list of pivot columns); row i has its
    pivot in column piv[i] and zeros in the other pivot columns."""
    A = [list(r) for r in _to_int_rows(rows)]
    piv = []
    red = []
    for col in range(ncols):
        p = None
        for i, r in enumerate(A):
            if r[col] != 0:
                p = i
                break
        if p is None:
            continue
        prow = A.pop(p)
        a = prow[col]
        newA = []
        for r in A:
            b = r[col]
            if b != 0:
                r = _normalize([a * x - b * y for x, y in zip(r, prow)])
            if any(r):
                newA.append(r)
        A = newA
        newred = []
        for r in red:
            b = r[col]
            if b != 0:
                r = _normalize([a * x - b * y for x, y in zip(r, prow)])
            newred.append(r)
        red = newred
        red.append(prow)
        piv.append(col)
        if not A:
            pass
    return red, piv


def rank(rows, ncols):
    if not rows:
        return 0
    return len(gauss_jordan(rows, ncols)[1])


def kernel(rows, ncols):
    """integer basis of {v : rows . v = 0}."""
    if not rows:
        return [[1 if i == j else 0 for i in range(ncols)] for j in range(ncols)]
    red, piv = gauss_jordan(rows, ncols)
    pset = set(piv)
    out = []
    for j in range(ncols):
        if j in pset:
            continue
        v = [Fraction(0)] * ncols
        v[j] = Fraction(1)
        for r, c in zip(red, piv):
            if r[j] != 0:
                v[c] = Fraction(-r[j], r[c])
        out.append(v)
    return _to_int_rows(out)


def in_span(red, piv, v):
    """is the vector v in the row space with Gauss-Jordan form (red, piv)?"""
    w = [Fraction(x) for x in v]
    for r, c in zip(red, piv):
        if w[c] != 0:
            f = w[c] / r[c]
            w = [x - f * y for x, y in zip(w, r)]
    return not any(w)


def solve_in_span(basis, v, ncols):
    """coefficients c with sum c_i basis_i = v (basis independent), or None."""
    n = len(basis)
    rows = [[basis[i][j] for i in range(n)] + [v[j]] for j in range(ncols)]
    red, piv = gauss_jordan(rows, n + 1)
    if n in piv:
        return None
    c = [Fraction(0)] * n
    for r, p in zip(red, piv):
        c[p] = Fraction(r[n], r[p])
    return c


def intersect(A, B, ncols):
    """basis of rowspace(A) ∩ rowspace(B) (A, B lists of independent integer rows)."""
    if not A or not B:
        return []
    cols = len(A) + len(B)
    rows = [[A[i][j] for i in range(len(A))] + [-B[i][j] for i in range(len(B))] for j in range(ncols)]
    K = kernel(rows, cols)
    out = []
    for k in K:
        out.append([sum(k[i] * A[i][j] for i in range(len(A))) for j in range(ncols)])
    red, piv = gauss_jordan(out, ncols) if out else ([], [])
    return red


def independent_rows(rows, ncols):
    red, piv = gauss_jordan(rows, ncols) if rows else ([], [])
    return red


def extend_basis(sub, full, ncols):
    """rows of `full` that extend the independent rows `sub` to a basis of span(sub + full)."""
    cur = [list(r) for r in sub]
    add = []
    rk = rank(cur, ncols) if cur else 0
    for r in full:
        if rank(cur + [r], ncols) > rk:
            cur.append(list(r))
            add.append(list(r))
            rk += 1
    return add


def inertia(M):
    """(pos, neg, zero) of a rational symmetric matrix; exact symmetric elimination; None if not symmetric."""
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
        rowp = A[piv]
        for k in rest:
            ck = A[k][piv] / p
            if ck == 0:
                continue
            rowk = A[k]
            for l in rest:
                if rowp[l] != 0:
                    rowk[l] -= ck * rowp[l]
        active = rest
    return pos, neg, n - pos - neg


def matmul(A, B):
    if not A or not B:
        return []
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


# ------------------------------------------------------------------ ternary forms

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
        fi = f[i]
        for j, v in enumerate(mb):
            if g[j] != 0:
                out[ix[(u[0] + v[0], u[1] + v[1], u[2] + v[2])]] += fi * g[j]
    return out


def mult_matrix(f, a, b):
    """matrix (N(a+b) x N(b)) of g -> f g."""
    ma, mb, ix = monomials(a), monomials(b), mon_index(a + b)
    M = [[0] * N(b) for _ in range(N(a + b))]
    for i, u in enumerate(ma):
        if f[i] == 0:
            continue
        for j, v in enumerate(mb):
            M[ix[(u[0] + v[0], u[1] + v[1], u[2] + v[2])]][j] += f[i]
    return M


def catalecticant(L, i, j):
    mi, mj, ix = monomials(i), monomials(j), mon_index(i + j)
    return [[L[ix[(u[0] + v[0], u[1] + v[1], u[2] + v[2])]] for v in mj] for u in mi]


def linform(c):
    """linear form c0 x1 + c1 x2 + c2 x3 in the monomial basis of degree 1: (1,0,0),(0,1,0),(0,0,1)."""
    return [c[0], c[1], c[2]]


def product(forms):
    f, deg = [1], 0
    for g, dg in forms:
        f = mul(f, deg, g, dg)
        deg += dg
    return f, deg


def evaluate(f, k, pt):
    return sum(c * pt[0] ** m[0] * pt[1] ** m[1] * pt[2] ** m[2] for c, m in zip(f, monomials(k)))


def ideal_part(gens, k):
    """independent integer rows spanning the degree-k part of the ideal generated by gens = [(form, degree)]."""
    rows = []
    for f, q in gens:
        if q > k:
            continue
        for j in range(N(k - q)):
            mono = [0] * N(k - q)
            mono[j] = 1
            rows.append(mul(f, q, mono, k - q))
    return independent_rows(rows, N(k))


def times_pencil(rows, k, l1, l2):
    """span of l1 * rows + l2 * rows (rows of degree k) in degree k+1, as independent rows."""
    out = []
    for r in rows:
        out.append(mul(l1, 1, r, k))
        out.append(mul(l2, 1, r, k))
    return independent_rows(out, N(k + 1))


# ------------------------------------------------------------------ [LA]

def item_LA():
    M = [[2, 1, 0], [1, 0, 3], [0, 3, -5]]
    check("LA", "inertia of [[2,1,0],[1,0,3],[0,3,-5]] is (2,1,0) (leading minors 2, -1, -13): %s" % (inertia(M),), inertia(M) == (2, 1, 0))
    check("LA", "inertia of the hyperbolic plane is (1,1,0)", inertia([[0, 1], [1, 0]]) == (1, 1, 0))
    check("LA", "inertia of [[1,2],[2,4]] is (1,0,1)", inertia([[1, 2], [2, 4]]) == (1, 0, 1))
    rows = [[1, 2, 3, 4], [2, 4, 6, 8], [1, 0, 1, 0]]
    K = kernel(rows, 4)
    ok = rank(rows, 4) == 2 and len(K) == 2 and all(sum(a * b for a, b in zip(r, k)) == 0 for r in rows for k in K)
    check("LA", "rank / kernel of a 3 x 4 matrix of rank 2", ok)
    A = [[1, 0, 0, 1], [0, 1, 0, 1]]
    B = [[1, 1, 0, 2], [0, 0, 1, 0]]
    I = intersect(A, B, 4)
    check("LA", "intersection of two planes in Q^4 is the line through (1,1,0,2)", len(I) == 1 and rank(I + [[1, 1, 0, 2]], 4) == 1)
    check("NC", "inertia() rejects a non-symmetric matrix", inertia([[1, 2], [3, 4]]) is None)


# ------------------------------------------------------------------ [P3] enumeration

def si_sequences(d):
    """all Gorenstein h-vectors T(0..2d) of codimension <= 3: first differences g_0..g_d form an O-sequence in two
    variables (g_0 = 1, g_{i+1} <= g_i unless g_i = i+1, then g_{i+1} <= i+2)."""
    out = []

    def rec(g):
        i = len(g) - 1
        if i == d:
            out.append(list(g))
            return
        gi = g[-1]
        mx = i + 2 if gi == i + 1 else gi
        for nxt in range(0, mx + 1):
            rec(g + [nxt])

    rec([1])
    res = []
    for g in out:
        T, s = [], 0
        for i in range(d + 1):
            s += g[i]
            T.append(s)
        res.append(T + T[-2::-1])
    return res


def degree_set(T, d):
    """generator and relation degrees (after cancellation) from (1-t)^3 H(t) = 1 - sum t^q + sum t^p - t^(2d+3)."""
    j = 2 * d
    c = T + [0, 0, 0, 0]
    for _ in range(3):
        c = [c[i] - (c[i - 1] if i > 0 else 0) for i in range(len(c))]
    gens, rels = [], []
    for t in range(1, j + 3):
        if c[t] < 0:
            gens += [t] * (-c[t])
        elif c[t] > 0:
            rels += [t] * c[t]
    return gens, rels, c


def admissible(T, d):
    j = 2 * d
    Q, P, c = degree_set(T, d)
    if T[1] != 3:
        return False
    low = [q for q in Q if q <= d]
    if len(low) < 3:
        return False
    if len(low) == 3 and sum(low) != 2 * d + 3:
        return False
    if N(d) - T[d] < d + 1:
        return False
    high = [q for q in Q if q >= d + 1]
    mm = min(high) if high else 10 ** 9
    bound = sum(N(j - q) for q in low) - sum(N(j - p) for p in P if p < mm)
    if bound < N(j) - 1:
        return False
    if T[d] < 3 * d - 2:
        return False
    return True


def item_P3():
    total = 0
    bad_identity = 0
    bad_sym = 0
    flat = 0
    counts = {}
    min_dt = {}
    for d in range(2, 11):
        counts[d] = 0
        for T in si_sequences(d):
            total += 1
            Q, P, c = degree_set(T, d)
            if sorted(2 * d + 3 - q for q in Q) != sorted(P) or c[0] != 1 or c[2 * d + 3] != -1:
                bad_sym += 1
            lo = sum(1 for q in Q if q <= d + 1)
            hi = sum(1 for q in Q if q >= d + 2)
            dt = T[d] - T[d - 1]
            if 2 * dt != lo - hi - 1:
                bad_identity += 1
            if dt == 0:
                flat += 1
            if admissible(T, d):
                counts[d] += 1
                min_dt[d] = min(min_dt.get(d, 10 ** 9), dt)
    check("P3", "%d Gorenstein h-vectors (2 <= d <= 10): degree sets from the Hilbert series are self-dual" % total, bad_sym == 0 and total > 0)
    check("P3", "identity 2 DT(d) = #{q_i <= d+1} - #{q_i >= d+2} - 1 holds for all of them", bad_identity == 0)
    got = [counts[d] for d in range(4, 11)]
    check("P3", "number of admissible degree types for 2d = 8..20: %s" % got, got == [1, 3, 7, 18, 48, 116, 272])
    check("P3", "every admissible type has DT(d) = T(d) - T(d-1) >= 1: minima %s" % [min_dt.get(d) for d in range(4, 11)],
          all(min_dt.get(d, 0) >= 1 for d in range(4, 11)))
    check("NC", "h-vectors with DT(d) = 0 exist (%d of %d), none of them is admissible" % (flat, total), flat > 0)
    T = [1, 3, 6, 9, 10, 9, 6, 3, 1]
    Q, P, c = degree_set(T, 4)
    check("NC", "h-vector (1,3,6,9,10,9,6,3,1): generators %s, relations %s" % (Q, P), Q == [3, 4, 4] and P == [7, 7, 8])


# ------------------------------------------------------------------ explicit ideals

def instance_A():
    """complete intersection (f, g1, g2) of type (3,4,4): f, g1 products of lines, g2 a quartic."""
    L1 = [[-1, 2, -1], [1, -1, 0], [0, 1, 2]]
    L2 = [[3, 3, 1], [3, 3, -2], [-3, 3, 1], [-2, 3, 2]]
    f, _ = product([(linform(l), 1) for l in L1])
    g1, _ = product([(linform(l), 1) for l in L2])
    g2 = [-1, -1, 3, 4, 3, -2, 2, -4, -3, 0, -3, -3, -3, 3, 0]
    return [(f, 3), (g1, 4), (g2, 4)], 4


def instance_B():
    """complete intersection of type (4,4,5)."""
    f1 = [0] * N(4)
    f2 = [0] * N(4)
    g = [0] * N(5)
    ix4, ix5 = mon_index(4), mon_index(5)
    for m, cf in (((4, 0, 0), 1), ((0, 4, 0), 2), ((2, 1, 1), -1), ((0, 2, 2), 1), ((1, 0, 3), 3)):
        f1[ix4[m]] = cf
    for m, cf in (((0, 0, 4), 1), ((3, 1, 0), 1), ((1, 3, 0), -2), ((2, 0, 2), 1), ((0, 1, 3), 1)):
        f2[ix4[m]] = cf
    for m, cf in (((0, 5, 0), 1), ((5, 0, 0), -1), ((0, 0, 5), 2), ((1, 2, 2), 1), ((2, 2, 1), 3), ((3, 0, 2), -1)):
        g[ix5[m]] = cf
    return [(f1, 4), (f2, 4), (g, 5)], 5


def hilbert_function(gens, d):
    J = {}
    T = []
    for i in range(0, 2 * d + 2):
        J[i] = ideal_part(gens, i)
        T.append(N(i) - len(J[i]))
    return J, T


def D1(T, i):
    return (T[i] if 0 <= i < len(T) else 0) - (T[i - 1] if 0 <= i - 1 < len(T) else 0)


def D2(T, i):
    return D1(T, i) - D1(T, i - 1)


def pencil_generators(J, T, d, l1, l2):
    """minimal generators (form, degree) of the R_c-module generated by J_{<= d-1}; P = m_1 J_{d-1};
    list of dim J_i / m_1 J_{i-1} for i = 1..d+2."""
    gens_c = []
    quo = {}
    P = None
    for i in range(1, d + 3):
        mJ = times_pencil(J[i - 1], i - 1, l1, l2) if J[i - 1] else []
        quo[i] = len(J[i]) - len(mJ)
        if i <= d - 1 and quo[i] > 0:
            for row in extend_basis(mJ, J[i], N(i)):
                gens_c.append((row, i))
        if i == d:
            P = mJ
    return gens_c, P, quo


def item_GEN():
    for name, (gens, d) in (("A (3,4,4)", instance_A()), ("B (4,4,5)", instance_B())):
        J, T = hilbert_function(gens, d)
        sym = all(T[i] == T[2 * d - i] for i in range(2 * d + 1)) and T[2 * d] == 1 and T[2 * d + 1] == 0
        check("GEN", "instance %s: Hilbert function %s is symmetric with T(2d) = 1, T(2d+1) = 0" % (name, T[:2 * d + 1]), sym)
        for l1, l2, cpt in (([1, 0, 0], [0, 1, 0], (0, 0, 1)), ([1, 0, 2], [0, 1, -1], (-2, 1, 1))):
            nz = any(evaluate(u, d, cpt) != 0 for u in J[d])
            gens_c, P, quo = pencil_generators(J, T, d, l1, l2)
            ok = all(quo[i] == 1 - D2(T, i) for i in range(1, d + 3))
            check("GEN", "instance %s, pencil at c = %s: J_d does not vanish at c; dim J_i/m_1 J_{i-1} = 1 - D2T(i) for i = 1..d+2: %s"
                  % (name, cpt, [quo[i] for i in range(1, d + 3)]), nz and ok)
            check("GEN", "instance %s, c = %s: sigma = %d = d - DT(d-1); dim m_1 J_{d-1} = %d = dim J_d - 1 + D2T(d)"
                  % (name, cpt, len(gens_c), len(P)),
                  len(gens_c) == d - D1(T, d - 1) and len(P) == len(J[d]) - 1 + D2(T, d))
        gens_c, P, quo = pencil_generators(J, T, d, [1, 0, 0], [0, 1, 0])
        check("NC", "instance %s: the formula with DT in place of D2T is false (control)" % name,
              not all(quo[i] == 1 - D1(T, i) for i in range(1, d + 3)))


# ------------------------------------------------------------------ [ID]

def bmul(a, b):
    """product of binary forms given as coefficient lists (index = power of x1; homogeneous in x1, x2)."""
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def badd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def item_ID():
    # C = D V with D = diag(x1 + i x2, x1 - 2 i x2) and V = [[1,2],[3,-1]]; then also a non-diagonal real factor W
    # C1 = Re C, C2 = Im C, entries binary linear forms [coefficient of x2, coefficient of x1]
    V = [[1, 2], [3, -1]]
    Dre = [[0, 1], [0, 1]]      # real parts of the diagonal entries: x1, x1
    Dim = [[1, 0], [-2, 0]]     # imaginary parts: x2, -2 x2
    C1 = [[[V[i][j] * c for c in Dre[i]] for j in range(2)] for i in range(2)]
    C2 = [[[V[i][j] * c for c in Dim[i]] for j in range(2)] for i in range(2)]

    def mt(A, B):  # A^T B for 2x2 matrices of binary forms
        return [[badd(bmul(A[0][i], B[0][j]), bmul(A[1][i], B[1][j])) for j in range(2)] for i in range(2)]

    S12 = mt(C1, C2)
    S21 = mt(C2, C1)
    Pi = [[badd(mt(C1, C1)[i][j], mt(C2, C2)[i][j]) for j in range(2)] for i in range(2)]
    sym = all(S12[i][j] == S21[i][j] for i in range(2) for j in range(2))
    check("ID", "explicit C = C1 + i C2 (2 x 2, linear forms): C1^T C2 = C2^T C1, Pi = C1^T C1 + C2^T C2 = %s" % Pi, sym)
    # identity |C1 e - C2 e'|^2 + |C2 e + C1 e'|^2 = e^T Pi e + e'^T Pi e' for binary-form test vectors e, e'
    tests = [([[1], [0]], [[0], [1]]), ([[2, 1], [0, -1]], [[1, 1], [3, 0]]), ([[0, 0, 1], [1, 2, 0]], [[1, -1, 2], [0, 1, 1]])]
    ok = True
    for e, e2 in tests:
        def app(C, v):
            return [badd(bmul(C[i][0], v[0]), bmul(C[i][1], v[1])) for i in range(2)]
        a = [badd(x, y, -1) for x, y in zip(app(C1, e), app(C2, e2))]
        b = [badd(x, y) for x, y in zip(app(C2, e), app(C1, e2))]
        lhs = [0]
        for v in a + b:
            lhs = badd(lhs, bmul(v, v))
        rhs = [0]
        for w in (e, e2):
            for i in range(2):
                for j in range(2):
                    rhs = badd(rhs, bmul(bmul(Pi[i][j], w[i]), w[j]))
        n = max(len(lhs), len(rhs))
        if [(lhs[i] if i < len(lhs) else 0) for i in range(n)] != [(rhs[i] if i < len(rhs) else 0) for i in range(n)]:
            ok = False
    check("ID", "doubling identity |C1 e - C2 e'|^2 + |C2 e + C1 e'|^2 = e^T Pi e + e'^T Pi e' on test vectors", ok)
    # negative control: without the symmetry C1^T C2 = C2^T C1 the identity fails
    C2b = [[[1, 0], [0, 0]], [[0, 0], [0, 1]]]
    S12 = mt(C1, C2b)
    S21 = mt(C2b, C1)
    check("NC", "control pair without C1^T C2 = C2^T C1 (the hypothesis (2.1) is not automatic)",
          any(S12[i][j] != S21[i][j] for i in range(2) for j in range(2)))


# ------------------------------------------------------------------ [A]

def item_A():
    x1, x2 = [0, 1], [1, 0]
    s = badd(bmul(x1, x1), bmul(x2, x2))
    C = [[x1, form_scale(x2, -1)], [x2, x1]]

    def binary_matmul_transpose(A, B):
        return [[badd(bmul(A[0][i], B[0][j]), bmul(A[1][i], B[1][j])) for j in range(2)] for i in range(2)]

    Pi = binary_matmul_transpose(C, C)
    zero = [0, 0, 0]
    expected = [[s, zero], [zero, s]]
    identity = all(Pi[i][j] == expected[i][j] for i in range(2) for j in range(2))
    degrees = all(len(C[row][col]) - 1 <= 1 for row in range(2) for col in range(2))
    check("A", "exact Lemma A example checks Pi = C^T C = (x1^2 + x2^2) I_2 and prescribed column degrees (1,1)",
          identity and degrees)


# ------------------------------------------------------------------ [T1]

def weighted_form_matrix(L, d, rows, degs):
    """matrix of e -> sum_k L((sum_i m_ki e_i)^2) on (+)_i S_{d-degs[i]}; rows[k][i] = form m_ki of degree degs[i]."""
    QL = catalecticant(L, d, d)
    tot = sum(N(d - k) for k in degs)
    M = [[0] * tot for _ in range(tot)]
    for row in rows:
        blocks = [mult_matrix(row[i], degs[i], d - degs[i]) for i in range(len(degs))]
        A = [sum((blocks[i][t] for i in range(len(degs))), []) for t in range(N(d))]
        Tm = matmul(transpose(A), matmul(QL, A))
        for i in range(tot):
            Mi, Ti = M[i], Tm[i]
            for j in range(tot):
                Mi[j] += Ti[j]
    return M


L_CX = [-1000000, 482139, -51541, -268513, 42173, -11414, 133210, -13479, -1585, 3795, -94678, 22940, -19022, 7325,
        -17460, 22080, 20024, -13023, 14559, -20329, -14076, -77952, 9950, -76750, -62597, -228368, -419763, -993537]
ELL_CX = [[-97, 149, -55], [-63, -112, 65], [53, -86, -167]]
V_CX = [[35, 94], [-99, -17], [64, -77]]


class LCG:
    def __init__(self, seed):
        self.s = seed

    def next(self, lo, hi):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return lo + (self.s >> 33) % (hi - lo + 1)


def binary_form(coeffs, k):
    """binary form sum_e coeffs[e] x1^e x2^(k-e) as a ternary form of degree k."""
    f = [0] * N(k)
    ix = mon_index(k)
    for e, cf in enumerate(coeffs):
        f[ix[(e, k - e, 0)]] = cf
    return f


def form_add(a, b, scale=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + scale * (b[i] if i < len(b) else 0) for i in range(n)]


def form_scale(a, scale):
    return [scale * x for x in a]


def form_power(a, k):
    out, deg = [1], 0
    for _ in range(k):
        out = mul(out, deg, a, 1)
        deg += 1
    return out


def compose_form(f, k, linear_forms):
    out = [0] * N(k)
    ix = mon_index(k)
    for cf, exponents in zip(f, monomials(k)):
        if cf == 0:
            continue
        term, deg = [1], 0
        for j, exponent in enumerate(exponents):
            for _ in range(exponent):
                term = mul(term, deg, linear_forms[j], 1)
                deg += 1
        out = form_add(out, term, cf)
    return out


def det3(g):
    return (g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1])
            - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
            + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0]))


def adj3(g):
    """adjugate of an exact 3 x 3 integer matrix."""
    out = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != i]
            cols = [c for c in range(3) if c != j]
            minor = g[rows[0]][cols[0]] * g[rows[1]][cols[1]] - g[rows[0]][cols[1]] * g[rows[1]][cols[0]]
            out[j][i] = (-1) ** (i + j) * minor
    return out


def compose_linear_form(ell, matrix):
    """coefficients of the linear form ell(matrix x)."""
    return [sum(ell[a] * matrix[a][b] for a in range(3)) for b in range(3)]


def pullback_functional(L, d, g):
    """coefficients of L composed with the exact linear change x -> g x."""
    linear_forms = [linform(row) for row in g]
    out = []
    for exponents in monomials(2 * d):
        basis = [0] * N(2 * d)
        basis[mon_index(2 * d)[exponents]] = 1
        transformed = compose_form(basis, 2 * d, linear_forms)
        out.append(sum(a * b for a, b in zip(L, transformed)))
    return out


def pencil_form(coeffs, k, l1, l2):
    out = [0] * N(k)
    for e, cf in enumerate(coeffs):
        if cf == 0:
            continue
        term = mul(form_power(l1, e), e, form_power(l2, k - e), k - e)
        out = form_add(out, term, cf)
    return out


def item_T1():
    d = 3
    iq = inertia(catalecticant(L_CX, d, d))
    check("T1", "the reference functional has inertia (1,9,0) on S_3: %s" % (iq,), iq == (1, 9, 0))
    # ternary weights: rows l_j v_j^T, l_j linear in x1,x2,x3
    Vt = [[[c * V_CX[j][0] for c in ELL_CX[j]], [c * V_CX[j][1] for c in ELL_CX[j]]] for j in range(3)]
    it = inertia(weighted_form_matrix(L_CX, d, Vt, [1, 1]))
    check("NC", "[NC3] ternary weights: pos = %d > 2 = s * pos(Q_L)  (Theorem 1 fails for three variables)" % it[0], it[0] == 3)
    # binary weights: the same rows with the x3-coefficient of l_j removed
    Vb = [[[ELL_CX[j][0] * V_CX[j][0], ELL_CX[j][1] * V_CX[j][0], 0], [ELL_CX[j][0] * V_CX[j][1], ELL_CX[j][1] * V_CX[j][1], 0]] for j in range(3)]
    ib = inertia(weighted_form_matrix(L_CX, d, Vb, [1, 1]))
    check("T1", "binary weights (x3 removed from the l_j): inertia %s, pos <= 2 and neg <= 18" % (ib,), ib[0] <= 2 * iq[0] and ib[1] <= 2 * iq[1])
    # deterministic instances for L_CX composed with GL_3 and arbitrary binary pencils
    rng = LCG(20261118)
    gs = [
        [[1, 2, 0], [0, 1, 1], [1, 0, 1]],
        [[2, -1, 1], [1, 1, 0], [0, 2, 1]],
        [[1, 0, 2], [-1, 2, 1], [2, 1, 1]],
        [[2, 1, 0], [1, -1, 2], [1, 0, 1]],
    ]
    matched = 0
    for g in gs:
        L = pullback_functional(L_CX, d, g)
        iqq = inertia(catalecticant(L, d, d))
        A = adj3(g)
        ternary_forms = [compose_linear_form(ELL_CX[j], A) for j in range(3)]
        binary_forms = [compose_linear_form([ELL_CX[j][0], ELL_CX[j][1], 0], A) for j in range(3)]
        ternary_rows = [[[c * V_CX[j][0] for c in ternary_forms[j]],
                         [c * V_CX[j][1] for c in ternary_forms[j]]] for j in range(3)]
        binary_rows = [[[c * V_CX[j][0] for c in binary_forms[j]],
                        [c * V_CX[j][1] for c in binary_forms[j]]] for j in range(3)]
        ternary_inertia = inertia(weighted_form_matrix(L, d, ternary_rows, [1, 1]))
        binary_inertia = inertia(weighted_form_matrix(L, d, binary_rows, [1, 1]))
        check("NC", "[T1] transported ternary rows for g = %s have inertia (3,9,0) and violate the binary bound: %s"
              % (g, ternary_inertia), ternary_inertia == (3, 9, 0) and ternary_inertia[0] > 2 * iqq[0])
        check("T1", "[T1] matched binary twin for g = %s has inertia (1,11,0) and satisfies the bound: %s"
              % (g, binary_inertia), binary_inertia == (1, 11, 0)
              and binary_inertia[0] <= 2 * iqq[0] and binary_inertia[1] <= 2 * iqq[1])
        matched += 1
    check("T1", "matched transported ternary/binary pairs checked for all %d GL_3 matrices" % matched,
          matched == len(gs))
    worst_p = worst_n = None
    nbad = 0
    tight = 0
    ninst = 0
    for inst in range(24):
        g = gs[inst % len(gs)]
        check("T1", "GL_3 pencil matrix %s is invertible" % g, det3(g) != 0)
        L = pullback_functional(L_CX, d, g)
        iqq = inertia(catalecticant(L, d, d))
        l1, l2 = linform(g[0]), linform(g[1])
        s = rng.next(1, 3)
        degs = [rng.next(1, 2) for _ in range(s)]
        r = s + rng.next(1, 3)
        rows = [[pencil_form([rng.next(-3, 3) for _ in range(k + 1)], k, l1, l2) for k in degs] for _ in range(r)]
        iw = inertia(weighted_form_matrix(L, d, rows, degs))
        ninst += 1
        ep, en = iw[0] - s * iqq[0], iw[1] - s * iqq[1]
        worst_p = ep if worst_p is None else max(worst_p, ep)
        worst_n = en if worst_n is None else max(worst_n, en)
        if ep > 0 or en > 0:
            nbad += 1
        if iw[0] == s * iqq[0] or iw[1] == s * iqq[1]:
            tight += 1
    check("T1", "%d exact arbitrary-pencil instances for L_CX composed with GL_3 (s <= 3 columns, degrees 1, 2; up to s+3 rows): "
          "pos(q) <= s pos(Q_L) and neg(q) <= s neg(Q_L); largest excess %s, %s; bound attained in %d instances"
          % (ninst, worst_p, worst_n, tight), nbad == 0 and ninst == 24 and tight > 0)
    legacy_rng = LCG(20261118)
    legacy_bad = 0
    legacy_ninst = 0
    for inst in range(24):
        dd = 3 if inst % 2 == 0 else 4
        npts = N(dd) + legacy_rng.next(0, 4)
        npos = legacy_rng.next(1, 3)
        legacy_L = [0] * N(2 * dd)
        for j in range(npts):
            pt = (legacy_rng.next(-3, 3), legacy_rng.next(-3, 3), legacy_rng.next(-3, 3))
            if pt == (0, 0, 0):
                pt = (1, 2, -1)
            weight = legacy_rng.next(1, 5) * (1 if j < npos else -1)
            for t, monomial in enumerate(monomials(2 * dd)):
                legacy_L[t] += weight * pt[0] ** monomial[0] * pt[1] ** monomial[1] * pt[2] ** monomial[2]
        legacy_iqq = inertia(catalecticant(legacy_L, dd, dd))
        columns = legacy_rng.next(1, 3)
        legacy_degs = [legacy_rng.next(1, 2) for _ in range(columns)]
        rows_count = columns + legacy_rng.next(1, 3)
        legacy_rows = [[binary_form([legacy_rng.next(-3, 3) for _ in range(k + 1)], k) for k in legacy_degs]
                       for _ in range(rows_count)]
        legacy_iw = inertia(weighted_form_matrix(legacy_L, dd, legacy_rows, legacy_degs))
        legacy_ninst += 1
        if legacy_iw[0] > columns * legacy_iqq[0] or legacy_iw[1] > columns * legacy_iqq[1]:
            legacy_bad += 1
    check("LEGACY", "original 24 point-sum regression instances retained outside the active [T1] family: %d violations" % legacy_bad,
          legacy_bad == 0 and legacy_ninst == 24)


# ------------------------------------------------------------------ [IDX]

def index_instance(name, gens, d, Uforms, want_sig=None, extra_metric=None, generic=True):
    """Theorem 2 on an explicit ideal.  Uforms: None (U = J_d) or a list of d+1 forms of degree d spanning U.
    generic = True: U J_d = (J^2)_{2d} is expected (and checked), and then N^perp = {(beta(h_k))}.
    generic = False: negative control with U J_d != (J^2)_{2d}; the inclusion test is expected to fail."""
    J, T = hilbert_function(gens, d)
    nd, n2d = N(d), N(2 * d)
    Lker = kernel(J[2 * d], n2d)
    okL = len(Lker) == 1
    check("IDX", "%s: J_{2d} is a hyperplane (T(2d) = 1)" % name, okL)
    if not okL:
        return
    L = Lker[0]
    QL = catalecticant(L, d, d)
    iq = inertia(QL)
    npos, nneg = iq[0], iq[1]
    if want_sig is not None and (npos, nneg) == (want_sig[1], want_sig[0]):
        L = [-x for x in L]
        QL = catalecticant(L, d, d)
        iq = inertia(QL)
        npos, nneg = iq[0], iq[1]
    dt = D1(T, d)
    check("IDX", "%s: inertia of Q_L on S_d is %s; radical = J_d (dim %d); T(d) = %d, DT(d) = %d%s"
          % (name, iq, len(J[d]), T[d], dt, "" if want_sig is None else "; required signature %s" % (want_sig,)),
          iq[2] == len(J[d]) and npos + nneg == T[d] and (want_sig is None or (npos, nneg) == want_sig))
    # U
    if Uforms is None:
        Ub = [list(r) for r in J[d]]
    else:
        Ub = [list(u) for u in Uforms]
    check("IDX", "%s: dim U = d + 1 = %d, U inside J_d" % (name, d + 1), rank(Ub, nd) == d + 1 and len(Ub) == d + 1
          and rank(J[d] + Ub, nd) == len(J[d]))
    # pencil at c = (0:0:1)
    l1, l2 = [1, 0, 0], [0, 1, 0]
    gens_c, P, quo = pencil_generators(J, T, d, l1, l2)
    sigma = len(gens_c)
    Uc = intersect(Ub, P, nd)
    r = len(Uc)
    check("IDX", "%s: sigma = %d, dim m_1 J_{d-1} = %d, r = dim(U ∩ m_1 J_{d-1}) = %d >= d + D2T(d) = %d, r - sigma = %d >= DT(d) = %d"
          % (name, sigma, len(P), r, d + D2(T, d), r - sigma, dt),
          r >= d + D2(T, d) and r - sigma >= dt and sigma == d - D1(T, d - 1))
    # adapted basis: h_0..h_{r-1} basis of U_c, then a complement in U
    frame = [list(v) for v in Uc] + extend_basis(Uc, Ub, nd)
    check("IDX", "%s: adapted basis of U has d + 1 elements" % name, len(frame) == d + 1 and rank(frame, nd) == d + 1)
    # generators of P: binary monomial times a_i ; express h_k (k < r)
    pg, pinfo = [], []
    for gi, (a, da) in enumerate(gens_c):
        k = d - da
        for e in range(k + 1):
            mono = binary_form([1 if t == e else 0 for t in range(k + 1)], k)
            pg.append(mul(mono, k, a, da))
            pinfo.append((gi, e))
    # choose an independent subset of the products to get unique coefficients
    sel = []
    cur = []
    for t, v in enumerate(pg):
        if rank(cur + [v], nd) > len(cur):
            cur.append(v)
            sel.append(t)
    okrep = True
    Mc = []     # Mc[k][gi] = binary form of degree d - deg a_gi (ternary coefficient vector)
    for kk in range(r):
        cf = solve_in_span(cur, frame[kk], nd)
        if cf is None:
            okrep = False
            break
        row = []
        for gi, (a, da) in enumerate(gens_c):
            k = d - da
            coeffs = [Fraction(0)] * (k + 1)
            for t, c in zip(sel, cf):
                if pinfo[t][0] == gi:
                    coeffs[pinfo[t][1]] = c
            row.append(binary_form(coeffs, k))
        Mc.append(row)
        # verify h_k = sum_i m_ki a_i exactly
        tot = [Fraction(0)] * nd
        for gi, (a, da) in enumerate(gens_c):
            pr = mul(row[gi], d - da, a, da)
            tot = [x + y for x, y in zip(tot, pr)]
        if tot != [Fraction(x) for x in frame[kk]]:
            okrep = False
    check("IDX", "%s: h_k = sum_i m_ki a_i (k < r) with binary forms m_ki in x1, x2; Mc is %d x %d" % (name, r, sigma), okrep)
    if not okrep:
        return
    degs = [d - da for (a, da) in gens_c]
    # q on (+) S_{d-k_i}: weighted_form_matrix expects rows of forms m_ki of degree degs[i] acting on S_{d-degs[i]}
    qm = weighted_form_matrix(L, d, Mc, degs)
    iqm = inertia(qm)
    check("IDX", "%s: Theorem 1 for Pi = Mc^T Mc: inertia of q is %s; pos <= sigma n_+ = %d, neg <= sigma n_- = %d"
          % (name, iqm, sigma * npos, sigma * nneg), iqm[0] <= sigma * npos and iqm[1] <= sigma * nneg)
    if name.startswith("A (3,4,4)"):
        check("IDX", "%s: exact sharp column instance: pos(q) = sigma n_+ = %d" % (name, sigma * npos),
              iqm[0] == sigma * npos)
    check("IDX", "%s: the count of rows would only give pos <= %d, neg <= %d (r = %d rows)" % (name, r * npos, r * nneg, r), r > sigma)
    # syzygies and F
    blocks = [mult_matrix(frame[k], d, d) for k in range(d + 1)]
    Mrows = [sum((blocks[k][t] for k in range(d + 1)), []) for t in range(n2d)]
    rkM = rank(Mrows, (d + 1) * nd)
    Z = kernel(Mrows, (d + 1) * nd)          # syzygies, integer vectors
    check("IDX", "%s: U S_d = J_{2d} (rank %d = N(2d) - 1), dim Syz = %d" % (name, rkM, len(Z)), rkM == n2d - 1)

    def Fform(vecs):
        # Gram matrix of F = sum_k Q_L on the given vectors of S_d^{d+1}
        n = len(vecs)
        G = [[0] * n for _ in range(n)]
        for k in range(d + 1):
            B = [v[k * nd:(k + 1) * nd] for v in vecs]          # n x nd
            QB = matmul(B, QL)                                   # n x nd
            for i in range(n):
                QBi = QB[i]
                for j in range(i, n):
                    Bj = B[j]
                    s = 0
                    for t in range(nd):
                        if QBi[t] != 0 and Bj[t] != 0:
                            s += QBi[t] * Bj[t]
                    G[i][j] += s
        for i in range(n):
            for j in range(i):
                G[i][j] = G[j][i]
        return G

    FZ = Fform(Z)
    iF = inertia(FZ)
    check("IDX", "%s: inertia of F on Syz (adapted frame orthonormal) is %s: pos >= DT n_+ = %d and neg >= DT n_- = %d; "
          "so the second-order condition (B2) fails for L and for -L" % (name, iF, dt * npos, dt * nneg),
          iF[0] >= dt * npos and iF[1] >= dt * nneg and iF[0] >= 1 and iF[1] >= 1)
    nu = iF[0] + iF[1]
    # N^perp inside A_d^{d+1}: work in S_d^{d+1} modulo J_d^{d+1}; N^perp = {phi : F(phi, z) = 0 for all z in Syz}
    QZ = []
    for z in Z:
        row = []
        for k in range(d + 1):
            zk = z[k * nd:(k + 1) * nd]
            row += [sum(QL[t][u] * zk[u] for u in range(nd) if zk[u] != 0) for t in range(nd)]
        QZ.append(row)
    Nperp_full = kernel(QZ, (d + 1) * nd)     # contains J_d^{d+1}
    dimNp = len(Nperp_full) - (d + 1) * len(J[d])
    iNp = inertia(Fform(Nperp_full))
    bound_p = (sigma + d + 1 - r) * npos
    bound_n = (sigma + d + 1 - r) * nneg
    check("IDX", "%s: dim N = %d, dim N^perp = %d (sum (d+1) T(d) = %d); inertia of F on N^perp is %s"
          % (name, nu, dimNp, (d + 1) * T[d], iNp), nu + dimNp == (d + 1) * T[d] and iNp[0] + iNp[1] == dimNp)
    check("IDX", "%s: Theorem 2: pos(F|N^perp) = %d <= (sigma + d + 1 - r) n_+ = %d <= (d + 1 - DT) n_+ = %d < (d+1) n_+ = %d; "
          "neg(F|N^perp) = %d <= %d" % (name, iNp[0], bound_p, (d + 1 - dt) * npos, (d + 1) * npos, iNp[1], bound_n),
          iNp[0] <= bound_p <= (d + 1 - dt) * npos < (d + 1) * npos and iNp[1] <= bound_n)
    if generic:
        sharp = iNp[0] == (d + 1 - dt) * npos or iNp[1] == (d + 1 - dt) * nneg
        THEOREM2_SHARP.append((name, sharp))
    # projection of N^perp to the first r coordinates lies in im(Mc) + J_d^r  (S-linearity of beta)
    imrows = []
    for gi, (a, da) in enumerate(gens_c):
        k = d - da
        for t in range(N(da)):
            mono = [0] * N(da)
            mono[t] = 1
            vec = []
            for kk in range(r):
                vec += mul(Mc[kk][gi], k, mono, da)
            imrows.append(vec)
    for kk in range(r):
        for u in J[d]:
            vec = [0] * (r * nd)
            vec[kk * nd:(kk + 1) * nd] = u
            imrows.append(vec)
    red, piv = gauss_jordan(imrows, r * nd)
    okproj = all(in_span(red, piv, v[:r * nd]) for v in Nperp_full)
    # dim U J_d and dim J_d J_d  (for complete intersections with all generators of degree <= d: (J^2)_{2d} = J_d J_d)
    prodU = [mul(u, d, v, d) for u in frame for v in J[d]]
    prodJ = [mul(J[d][i], d, J[d][j], d) for i in range(len(J[d])) for j in range(i, len(J[d]))]
    dUJ, dJJ = rank(prodU, n2d), rank(prodJ, n2d)
    check("IDX", "%s: dim N^perp = N(2d) - 1 - dim(U J_d) = %d  (dim U J_d = %d, dim J_d J_d = %d)" % (name, n2d - 1 - dUJ, dUJ, dJJ),
          dimNp == n2d - 1 - dUJ)
    if generic:
        check("IDX", "%s: U J_d = J_d J_d, and for every phi in N^perp, (phi_k)_{k<r} = Mc e for some e (mod J_d): "
              "beta is S-linear on m_1 J_{d-1}" % name, okproj and dUJ == dJJ)
    else:
        check("NC", "%s: special U with U J_d != J_d J_d (%d < %d): the inclusion of N^perp in the image of Mc fails, as it must "
              "(such U are excluded at generic wall points by the extension proof, Corollary B')" % (name, dUJ, dJJ), (not okproj) and dUJ < dJJ)
    if extra_metric is not None:
        # another Euclidean structure: frame' = G * frame declared orthonormal (G integer, invertible)
        fr2 = [[sum(extra_metric[i][k] * frame[k][t] for k in range(d + 1)) for t in range(nd)] for i in range(d + 1)]
        blocks = [mult_matrix(fr2[k], d, d) for k in range(d + 1)]
        Mrows = [sum((blocks[k][t] for k in range(d + 1)), []) for t in range(n2d)]
        Z2 = kernel(Mrows, (d + 1) * nd)
        iF2 = inertia(Fform(Z2))
        check("IDX", "%s: second Euclidean structure on U: inertia of F on Syz is %s, pos >= %d, neg >= %d"
              % (name, iF2, dt * npos, dt * nneg), iF2[0] >= dt * npos and iF2[1] >= dt * nneg and rank(fr2, nd) == d + 1)
    return iF, iNp


def instance_C():
    """complete intersection of three quintics, type (5,5,5), socle degree 12."""
    fs = []
    data = [(((5, 0, 0), 1), ((0, 4, 1), 2), ((1, 1, 3), -1), ((0, 0, 5), 1), ((2, 3, 0), 1)),
            (((0, 5, 0), 1), ((4, 0, 1), -1), ((1, 3, 1), 1), ((2, 0, 3), 2), ((0, 1, 4), 1)),
            (((0, 0, 5), 2), ((3, 2, 0), 1), ((1, 4, 0), -1), ((5, 0, 0), 1), ((2, 1, 2), 1), ((0, 2, 3), -2))]
    ix = mon_index(5)
    for terms in data:
        f = [0] * N(5)
        for m, cf in terms:
            f[ix[m]] += cf
        fs.append((f, 5))
    return fs, 6


def deterministic_form(k, seed):
    out = []
    for i, _ in enumerate(monomials(k)):
        value = ((seed * (i + 3) + 7 * i * i + 11 * i + 5) % 7) - 3
        out.append(value)
    if not any(out):
        out[0] = 1
    return out


def pfaffian_four(X, indices, degrees, shift, target_degree):
    a, b, c, d = indices
    def entry_degree(i, j):
        return shift - degrees[i] - degrees[j]

    def product(i, j, k, l):
        if X[i][j] is None or X[k][l] is None:
            return [0] * N(target_degree)
        return mul(X[i][j], entry_degree(i, j), X[k][l], entry_degree(k, l))

    first = product(a, b, c, d)
    second = product(a, c, b, d)
    third = product(a, d, b, c)
    return form_add(form_add(first, second, -1), third)


def instance_NCI_666610():
    """A deterministic codimension-three Pfaffian ideal of type (6,6,6,6,10), with socle degree 14."""
    degrees = [6, 6, 6, 6, 10]
    shift = 17
    X = [[None] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(i + 1, 5):
            entry_degree = shift - degrees[i] - degrees[j]
            if entry_degree > 0:
                entry = deterministic_form(entry_degree, 1 + 13 * i + j)
                X[i][j] = entry
                X[j][i] = form_scale(entry, -1)
    gens = []
    for deleted in range(5):
        indices = [i for i in range(5) if i != deleted]
        gens.append((pfaffian_four(X, indices, degrees, shift, degrees[deleted]), degrees[deleted]))
    return gens, 7


def hyperplane_forms(natural, xi):
    """forms w_i - xi_i w_last (i < last) for the natural generators w of J_d: the hyperplane {xi = 0} if xi_last = 1."""
    last = natural[-1]
    return [[a - xi[i] * b for a, b in zip(natural[i], last)] for i in range(len(natural) - 1)]


def item_IDX():
    gensA, dA = instance_A()
    GA = [[1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [0, 2, 1, 0, 0], [1, 0, -1, 1, 0], [0, 1, 0, 2, 1]]
    index_instance("A (3,4,4), U = J_4", gensA, dA, None, want_sig=(1, 9), extra_metric=GA)
    gensB, dB = instance_B()
    x = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    natB = [mul(x[i], 1, gensB[a][0], 4) for a in range(2) for i in range(3)] + [gensB[2][0]]
    UB = hyperplane_forms(natB, [1, 2, -1, 3, 1, 2])
    index_instance("B (4,4,5), U a general hyperplane of J_5", gensB, dB, UB)
    UBs = hyperplane_forms(natB, [1, 2, -1, 2, 4, -2])     # xi restricted to S_1 f_1 and S_1 f_2 proportional
    index_instance("B' (4,4,5), special hyperplane", gensB, dB, UBs, generic=False)
    gensC, dC = instance_C()
    natC = [mul(x[i], 1, gensC[a][0], 5) for a in range(3) for i in range(3)]
    # U = kernel of two functionals on J_6 = S_1 <f_1,f_2,f_3> (dimension 9): explicit basis of 7 forms
    c1 = [1, 2, -1, 0, 1, 3, 2]
    c2 = [2, -1, 1, 3, 0, 1, -2]
    UC = [[natC[i][t] - c1[i] * natC[7][t] - c2[i] * natC[8][t] for t in range(N(6))] for i in range(7)]
    index_instance("C (5,5,5), U of codimension 2 in J_6", gensC, dC, UC)
    gensN, dN = instance_NCI_666610()
    JN, TN = hilbert_function(gensN, dN)
    check("IDX", "NCI type (6,6,6,6,10): five nonzero minimal Pfaffian generators and symmetric Hilbert function %s" % TN,
          len(gensN) == 5 and all(any(f) for f, _ in gensN)
          and all(TN[i] == TN[2 * dN - i] for i in range(2 * dN + 1)) and TN[2 * dN] == 1)
    index_instance("NCI (6,6,6,6,10), U a 8-plane in J_7", gensN, dN, JN[dN][:dN + 1])
    check("IDX", "no listed generic [IDX] instance reaches either final Theorem 2 index bound: %s" % THEOREM2_SHARP,
          bool(THEOREM2_SHARP) and not any(sharp for _, sharp in THEOREM2_SHARP))


# ------------------------------------------------------------------ main

def main():
    item_LA()
    item_P3()
    item_GEN()
    item_ID()
    item_A()
    item_T1()
    item_IDX()
    n, bad = len(RESULTS), sum(1 for r in RESULTS if not r)
    print("%d checks, %d failed" % (n, bad))
    if n == 0 or bad:
        sys.exit(1)
    sys.exit(0)


if __name__ == "__main__":
    main()
