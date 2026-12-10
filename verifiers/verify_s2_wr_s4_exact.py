#!/usr/bin/env python3
"""Exact rational proof-constant checker and instance diagnostic for the box-free proof of
Vector-State Property P(S_2 wr S_4):
  per(A) / prod_{i=0}^3 P_i >= per(w) + (2/99) X + (1/12) T + (1/2178) V >= per(w).

What this script verifies:
  1. Every exact rational constant and combinatorial identity in the proof (t_4=6/5, t_6=10/11,
     Eq. (6) quadratic identity, alpha=6/11, 32>25, c_X=2/99, c_T=1/12, c_V=1/2178, S_4 moved-point
     counts, and the exact 12-wedge partition of the three 4-cycles of K_4).
  2. Exact directed-integer-arithmetic instance diagnostics on 7 structured edge cases (including
     I_8, 4xJ_2, 45-degree rotated planes, rank-2 same-plane, Chamber-7 exact rational PSD, and
     a rational Complex Absolute Chollet direct sum A = G oplus H via integerize/check_matrix) plus
     1,024 Gaussian-integer Gram instances across ambient dimensions 1..8.

Note: The operator inequalities themselves are proved analytically for all complex Hermitian PSD
matrices in the manuscript; the matrix loop here is an exact finite-instance diagnostic.
Pure Python 3 standard library; zero AST Assert nodes.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, isqrt, prod
from random import Random


def check(cond, msg):
    if not cond:
        raise RuntimeError(str(msg))


def verify_proof_constants():
    """Exact rational verification of every numerical inequality and count in Eqs. (1)-(8)."""
    t4 = F(6, 5)
    check((1 + t4) ** 2 < 5, "Eq. (4) t_4 bound failed")

    t6 = F(10, 11)
    check((1 + t6) ** 3 < 7, "Eq. (4) t_6 bound failed")

    for x in (F(0), F(1, 3), F(1, 2), F(1)):
        lhs = F(2, 3) * (1 + x) ** 2 - (1 + F(5, 3) * x ** 2)
        rhs = (1 - x) * (3 * x - 1) / 3
        check(lhs == rhs, f"Eq. (6) identity mismatch at x={x}")
    check((1 + F(1, 2)) / 3 == F(1, 2), "Eq. (6) threshold check")

    alpha = t4 / (1 + t4)
    check(alpha == F(6, 11), "alpha must be 6/11")
    lhs_sq = (2 * alpha) ** 2 * 2
    rhs_sq = (3 - 3 * alpha) ** 2
    check(3 - 3 * alpha > 0 and lhs_sq > rhs_sq, "Eq. (8) AM-GM constant check failed")

    a = F(2, 9)
    t = t6
    d = 1 - t
    c_X = (2 * a - 4 * d) / 4
    c_T = (3 * (a * t - d)) / 4
    c_V = (a * t * t - 2 * d) / 4
    check(c_X == F(2, 99), f"c_X mismatch: {c_X}")
    check(c_T == F(1, 12), f"c_T mismatch: {c_T}")
    check(c_V == F(1, 2178), f"c_V mismatch: {c_V}")
    check(c_X > 0 and c_T > 0 and c_V > 0, "All excess coefficients must be strictly positive")

    N_idx = range(4)
    by_moved = {}
    for pi in permutations(N_idx):
        moved = sum(1 for i in N_idx if pi[i] != i)
        by_moved[moved] = by_moved.get(moved, 0) + 1
    check(by_moved == {0: 1, 2: 6, 3: 8, 4: 9}, f"S_4 moved-point counts: {by_moved}")

    four_cycles = [
        ((0, 1), (1, 2), (2, 3), (3, 0)),
        ((0, 1), (1, 3), (3, 2), (2, 0)),
        ((0, 2), (2, 1), (1, 3), (3, 0)),
    ]
    wedge_counts = {}
    for cyc in four_cycles:
        for idx in range(4):
            e1 = cyc[idx]
            e2 = cyc[(idx + 1) % 4]
            center = e1[1]
            check(center == e2[0], "4-cycle adjacency")
            ends = tuple(sorted((e1[0], e2[1])))
            key = (center, ends)
            wedge_counts[key] = wedge_counts.get(key, 0) + 1
    check(len(wedge_counts) == 12 and all(v == 1 for v in wedge_counts.values()), "Wedge partition failed")
    return {"t4": str(t4), "t6": str(t6), "alpha": str(alpha), "c_X": str(c_X), "c_T": str(c_T), "c_V": str(c_V)}


N = range(4)
EDGES = list(combinations(N, 2))
TRIS = list(combinations(N, 3))
OTHER = [tuple(j for j in N if j != i) for i in N]
STEPS = [[(j, m ^ (1 << j)) for j in range(8) if (m >> j) & 1] for m in range(256)]


def abs2(z):
    return z[0] * z[0] + z[1] * z[1]


def per8_g(G):
    """Exact Gaussian-integer 8x8 permanent DP (1024 complex multiply-adds)."""
    R = [0] * 256
    I = [0] * 256
    R[0] = 1
    for m in range(1, 256):
        row = G[m.bit_count() - 1]
        x = y = 0
        for j, k in STEPS[m]:
            a, b = row[j]
            u, v = R[k], I[k]
            x += a * u - b * v
            y += a * v + b * u
        R[m], I[m] = x, y
    check(I[-1] == 0, "Nonreal permanent on Hermitian input")
    return R[-1]


def integerize(A):
    """Clear denominators of an 8x8 rational complex matrix by a single positive integer."""
    check(len(A) == 8 and all(len(row) == 8 for row in A), "Expected an 8x8 matrix")
    H = []
    den = 1
    for row in A:
        rr = []
        for z in row:
            if isinstance(z, (tuple, list)):
                a, b = z
            elif isinstance(z, complex):
                a, b = z.real, z.imag
            else:
                a, b = z, 0
            a, b = F(a), F(b)
            for d in (a.denominator, b.denominator):
                den = den // gcd(den, d) * d
            rr.append((a, b))
        H.append(rr)
    return [
        [(a.numerator * (den // a.denominator), b.numerator * (den // b.denominator)) for a, b in row]
        for row in H
    ]


def check_g(G, bits=48, ordered=True):
    """Exact directed-integer check of Eq. (1) and all 12 inequalities Eq. (8) on a Hermitian Gram G
    with positive diagonal entries (assumes G is PSD; checks Hermitian symmetry and positive diagonal)."""
    check(bits >= 0, "bits must be nonnegative")
    for i in range(8):
        for j in range(i + 1):
            a, b = G[i][j]
            check(G[j][i] == (a, -b), "Input not Hermitian")
        check(G[i][i][0] > 0, "Expected nonzero one-particle vectors")

    perm = per8_g(G)
    P = [G[2 * i][2 * i][0] * G[2 * i + 1][2 * i + 1][0] + abs2(G[2 * i][2 * i + 1]) for i in N]
    H = prod(P)
    p = [x << bits for x in P]
    target = perm << (4 * bits)
    lo = [[0] * 4 for _ in N]
    hi = [[0] * 4 for _ in N]
    for i in N:
        lo[i][i] = hi[i][i] = p[i]
    for i, j in EDGES:
        r, s = 2 * i, 2 * j
        x = abs2(G[r][s]) * abs2(G[r + 1][s + 1]) << (2 * bits)
        y = abs2(G[r][s + 1]) * abs2(G[r + 1][s]) << (2 * bits)
        a, b = isqrt(x), isqrt(y)
        lo[i][j] = lo[j][i] = a + b
        hi[i][j] = hi[j][i] = a + b + (a * a < x) + (b * b < y)

    def gaps(W):
        X = T = VH = 0
        for i, j in EDGES:
            k, l = (v for v in N if v != i and v != j)
            X += W[i][j] ** 2 * p[k] * p[l]
        for i, j, k in TRIS:
            l = 6 - i - j - k
            T += 2 * W[i][j] * W[j][k] * W[k][i] * p[l]
        for i in N:
            for j, k in combinations(OTHER[i], 2):
                l = 6 - i - j - k
                VH += (W[i][j] * W[i][k]) ** 2 * P[l] * (H // P[i])
        match = W[0][1] * W[2][3] + W[0][2] * W[1][3] + W[0][3] * W[1][2]
        pw = (H << (4 * bits)) + X + T + match ** 2
        yield ("(1)", (4356 * (target - pw) - 88 * X - 363 * T) * H - 2 * VH)
        if ordered:
            for i in N:
                j, k, l = OTHER[i]
                den = 11 * p[i]

                def entry(v, z):
                    return den * W[v][z] + 10 * W[v][i] * W[i][z]

                A_, B_, C_ = entry(j, j), entry(k, k), entry(l, l)
                D_, E_, F_ = entry(j, k), entry(j, l), entry(k, l)
                pn = A_ * B_ * C_ + A_ * F_ * F_ + B_ * E_ * E_ + C_ * D_ * D_ + 2 * D_ * E_ * F_
                base = 3 * den ** 3 * target - 3 * p[i] * pn
                for v, add in ((j, A_ * F_ * F_), (k, B_ * E_ * E_), (l, C_ * D_ * D_)):
                    yield (("(8)", i, v), base - 2 * p[i] * add)

    unresolved = [tag for tag, gap in gaps(hi) if gap < 0]
    if not unresolved:
        return "ok", ()
    failed = [tag for tag, gap in gaps(lo) if gap < 0]
    if failed:
        return "FAIL", tuple(failed)
    return "interval", tuple(unresolved)


def check_matrix(A, bits=48, ordered=True):
    """Exact rational wrapper accepting Fraction/int/(re,im) 8x8 Hermitian PSD inputs."""
    return check_g(integerize(A), bits=bits, ordered=ordered)


def gram(vecs):
    check(len(vecs) == 8, "Need 8 vectors")
    G = [[(0, 0)] * 8 for _ in range(8)]
    for i, v in enumerate(vecs):
        for j in range(i + 1):
            x = y = 0
            for (a, b), (c, d) in zip(v, vecs[j]):
                x += a * c + b * d
                y += a * d - b * c
            G[i][j], G[j][i] = (x, y), (x, -y)
    return G


def realvec(*v):
    return [(a, 0) for a in v]


def edgesuite():
    U = [realvec(*(int(i == j) for j in range(8))) for i in range(8)]
    yield "I8", gram(U)
    yield "4xJ2", gram([U[i // 2] for i in range(8)])
    plane1 = [realvec(*v) for v in ((1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (1, -1, 0, 0))]
    plane2 = [realvec(*v) for v in ((0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 0, 1, -1))]
    yield "two_45deg_planes", gram(plane1 + plane2)
    yield "one_45deg_plus_2xJ2", gram(plane1 + [plane2[0]] * 2 + [plane2[1]] * 2)
    same2 = [realvec(*v) for v in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (-1, 2), (3, 1), (-1, 3))]
    yield "all4_same_plane", gram(same2)

    def lane(i, j):
        if i == j:
            return (750 if i == 3 else 650, 0)
        if max(i, j) == 3:
            return (390, 0)
        return (577, 1 if i > j else -1)

    yield "chamber7_exact", [
        [lane(i // 2, j // 2) if i % 2 == j % 2 else (0, 0) for j in range(8)]
        for i in range(8)
    ]


def chollet_rational_example():
    """Exact Fraction 8x8 direct-sum Gram A = G oplus H (interleaved by pair) testing check_matrix."""
    u = [[(F(1), F(0)), (F(1, 2), F(1, 3))], [(F(1), F(0)), (F(-1, 2), F(1, 2))],
         [(F(0), F(1)), (F(1, 3), F(-1, 4))], [(F(1, 2), F(-1, 2)), (F(1, 4), F(1, 3))]]
    v = [[(F(1), F(0)), (F(0), F(1, 2))], [(F(1, 3), F(1, 2)), (F(1), F(0))],
         [(F(-1, 2), F(1, 3)), (F(1, 2), F(-1, 2))], [(F(1, 4), F(-1, 3)), (F(-1, 3), F(1))]]

    def dot(x, y):
        re = sum(a * c + b * d for (a, b), (c, d) in zip(x, y))
        im = sum(a * d - b * c for (a, b), (c, d) in zip(x, y))
        return (re, im)

    A = [[(F(0), F(0)) for _ in range(8)] for _ in range(8)]
    for i in range(4):
        for j in range(4):
            A[2 * i][2 * j] = dot(u[i], u[j])
            A[2 * i + 1][2 * j + 1] = dot(v[i], v[j])
    return A


def run_all():
    consts = verify_proof_constants()
    for name, G in edgesuite():
        ans = check_g(G)
        check(ans[0] == "ok", f"Edge case failed: {name} -> {ans}")
    ans_chol = check_matrix(chollet_rational_example())
    check(ans_chol[0] == "ok", f"Rational Chollet direct-sum example failed: {ans_chol}")

    rng = Random(20261211)
    nrandom = 1024
    for t in range(nrandom):
        dim = 1 + (t % 8)  # Ambient Gram dimension 1..8 (actual rank <= dim).
        v = []
        for j in range(8):
            z = [(rng.randrange(-4, 5), rng.randrange(-4, 5)) for _ in range(dim)]
            if not any(a or b for a, b in z):
                z[0] = (1, 0)
            if j % 2 == 1 and t % 4 == 0:
                z = [(1024 * a + c, 1024 * b + d) for (a, b), (c, d) in zip(v[-1], z)]
            v.append(z)
        ans = check_g(gram(v))
        check(ans[0] == "ok", f"Random instance failed: t={t}, dim={dim}, ans={ans}")
    print(
        f"PASS S_2 wr S_4 exact proof constants ({consts}) + 7 structured edge cases + "
        f"{nrandom} Gaussian-integer Gram diagnostics (ambient dim 1..8)"
    )


def main():
    run_all()
    print("100% PASS [verify_s2_wr_s4_exact]")


if __name__ == "__main__":
    main()
