#!/usr/bin/env python3
"""Standalone pure-Python-3-stdlib exact-rational (Q) verifier for Piece 2 (Interior A)
of the self-contained order-four theorem P(S_4) on the singular spectral window W_4.

Theorem (Interior A of W_4, Full Complex Hermitian PSD):
  For every 4x4 complex Hermitian PSD correlation matrix E (E >= 0, E_{ii} = 1)
  satisfying det(E) = 0, 2 < lambda_max(E) < 3,
    (i)  r_i := sum_{j != i} |E_{ij}|^2 >= 1/5 for all i in {0,1,2,3}, AND
    (ii) c_{ij|kl} := |E_{ik}|^2 + |E_{il}|^2 + |E_{jk}|^2 + |E_{jl}|^2 >= 1/5
         for all three 2+2 partitions {i,j} | {k,l},
  the 3x3 Hermitian matrix D_{(3,1)}(E) = per(E) I_3 - F_{(3,1)}(E) is PSD.

Checks:
  1. Strict JSON schema validation (bounds, shapes, unique upper-triangle pairs, nonzero denominators).
  2. Exact Q strict LDL^T (D_i > 0) on all 80 real symmetric Gram matrices (1,065 positive pivots).
  3. Full expanded G_48-averaged polynomial identity (G_48 = S_4 x Z_2^conj) in 12 formal
     variables (z_0..z_5, zbar_0..zbar_5) and 3x3 entries (a, b), verified by exact equality
     in fractions.Fraction against D_{(3,1)}(E) on every monomial (0 mismatches).
  4. Direct end-to-end complex semantic smoke test on 10 complex rank-3 matrices in Interior A.

Zero external dependencies (pure stdlib only). Zero AST Assert nodes (RuntimeError guards).
"""
import ast
import json
import math
import os
import random
from fractions import Fraction
from itertools import permutations

EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
EDGE_IDX = {e: k for k, e in enumerate(EDGES)}
ZERO_MON = (0,) * 12
ONE = {ZERO_MON: Fraction(1)}

W_FRAC = [
    [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
    [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)],
    [Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)],
]


def _check(cond, msg):
    if not cond:
        raise RuntimeError(str(msg))


def _is_nonneg_int(x):
    return isinstance(x, int) and not isinstance(x, bool) and x >= 0


def var_z(k):
    t = [0] * 12
    t[k] = 1
    return {tuple(t): Fraction(1)}


def var_zb(k):
    t = [0] * 12
    t[6 + k] = 1
    return {tuple(t): Fraction(1)}


def mon_conj(m):
    return m[6:] + m[:6]


def mon_mul(m1, m2):
    return (
        m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2], m1[3] + m2[3], m1[4] + m2[4], m1[5] + m2[5],
        m1[6] + m2[6], m1[7] + m2[7], m1[8] + m2[8], m1[9] + m2[9], m1[10] + m2[10], m1[11] + m2[11],
    )


def p_add(a, b, scale=Fraction(1)):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + scale * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_mul(a, b):
    out = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = mon_mul(k1, k2)
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def p_scale(a, s):
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items()}


def mat_mul_p(A, B):
    n, m, p = len(A), len(B), len(B[0])
    out = [[{} for _ in range(p)] for _ in range(n)]
    for i in range(n):
        for j in range(p):
            acc = {}
            for k in range(m):
                if A[i][k] and B[k][j]:
                    acc = p_add(acc, p_mul(A[i][k], B[k][j]))
            out[i][j] = acc
    return out


def mat_L2_p(M):
    L = [[{} for _ in range(6)] for _ in range(6)]
    for a, (i, j) in enumerate(EDGES):
        for b, (k, l) in enumerate(EDGES):
            L[a][b] = p_add(p_mul(M[i][k], M[j][l]), p_mul(M[i][l], M[j][k]), Fraction(-1))
    return L


def mat_det_p(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return p_add(p_mul(M[0][0], M[1][1]), p_mul(M[0][1], M[1][0]), Fraction(-1))
    acc = {}
    for p in permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        sgn = Fraction(-1) if (inv % 2 == 1) else Fraction(1)
        term = ONE
        for i in range(n):
            term = p_mul(term, M[i][p[i]])
        acc = p_add(acc, term, sgn)
    return acc


def mat_perm_p(M):
    n = len(M)
    acc = {}
    for p in permutations(range(n)):
        term = ONE
        for i in range(n):
            term = p_mul(term, M[i][p[i]])
        acc = p_add(acc, term, Fraction(1))
    return acc


def validate_cert_schema(cert, cones):
    _check(isinstance(cert, dict), "Certificate root must be a JSON object")
    for key in ("blocks", "alpha_Q", "free_meta"):
        _check(key in cert and isinstance(cert[key], list), f"Missing or non-list key '{key}'")
    _check(len(cert["blocks"]) > 0, "Certificate must contain at least one block")
    _check(
        len(cert["alpha_Q"]) == len(cert["free_meta"]),
        f"alpha_Q length {len(cert['alpha_Q'])} != free_meta length {len(cert['free_meta'])}",
    )
    for idx, blk in enumerate(cert["blocks"]):
        _check(isinstance(blk, dict), f"Block {idx} must be an object")
        for key in ("d", "cone", "basis", "X_upper"):
            _check(key in blk, f"Block {idx} missing key '{key}'")
        d = blk["d"]
        _check(_is_nonneg_int(d) and d > 0, f"Block {idx} invalid dimension d={d}")
        cone = blk["cone"]
        _check(isinstance(cone, str) and cone in cones, f"Block {idx} unknown cone '{cone}'")
        cone_dim = len(cones[cone])
        basis = blk["basis"]
        _check(isinstance(basis, list) and len(basis) == d, f"Block {idx} basis length != {d}")
        for b_idx, entry in enumerate(basis):
            _check(isinstance(entry, list) and len(entry) == 3, f"Block {idx} basis[{b_idx}] shape error")
            u, m, a = entry
            _check(_is_nonneg_int(u) and u < cone_dim, f"Block {idx} basis[{b_idx}] invalid cone index u={u}")
            _check(
                isinstance(m, list) and len(m) == 12 and all(_is_nonneg_int(e) for e in m),
                f"Block {idx} basis[{b_idx}] invalid exponent vector",
            )
            _check(_is_nonneg_int(a) and a < 3, f"Block {idx} basis[{b_idx}] invalid output index a={a}")
        x_upper = blk["X_upper"]
        _check(isinstance(x_upper, list), f"Block {idx} X_upper must be a list")
        seen_pairs = set()
        for r_idx, rec in enumerate(x_upper):
            _check(isinstance(rec, list) and len(rec) == 4, f"Block {idx} X_upper[{r_idx}] shape error")
            i, j, num_s, den_s = rec
            _check(
                _is_nonneg_int(i) and _is_nonneg_int(j) and 0 <= i <= j < d,
                f"Block {idx} X_upper[{r_idx}] out-of-range indices ({i},{j}) for d={d}",
            )
            _check((i, j) not in seen_pairs, f"Block {idx} duplicate X_upper pair ({i},{j})")
            seen_pairs.add((i, j))
            den = int(den_s)
            _check(den != 0, f"Block {idx} X_upper[{r_idx}] zero denominator")
            _ = int(num_s)
    for f_idx, (pair, meta) in enumerate(zip(cert["alpha_Q"], cert["free_meta"])):
        _check(isinstance(pair, list) and len(pair) == 2, f"alpha_Q[{f_idx}] shape error")
        den = int(pair[1])
        _check(den != 0, f"alpha_Q[{f_idx}] zero denominator")
        _ = int(pair[0])
        _check(isinstance(meta, list) and len(meta) == 3, f"free_meta[{f_idx}] shape error")
        qm_list, a, b = meta
        _check(
            isinstance(qm_list, list) and len(qm_list) == 12 and all(_is_nonneg_int(e) for e in qm_list),
            f"free_meta[{f_idx}] invalid exponent vector",
        )
        _check(
            _is_nonneg_int(a) and a < 3 and _is_nonneg_int(b) and b < 3,
            f"free_meta[{f_idx}] invalid output indices ({a},{b})",
        )


def build_cones_and_target():
    E = [[None] * 4 for _ in range(4)]
    E3 = [[None] * 4 for _ in range(4)]
    E2 = [[None] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i == j:
                E[i][j] = ONE
                E3[i][j] = p_scale(ONE, Fraction(2))
                E2[i][j] = ONE
            elif i < j:
                k = EDGE_IDX[(i, j)]
                E[i][j] = var_z(k)
                E3[i][j] = p_scale(var_z(k), Fraction(-1))
                E2[i][j] = p_scale(var_z(k), Fraction(-1))
            else:
                k = EDGE_IDX[(j, i)]
                E[i][j] = var_zb(k)
                E3[i][j] = p_scale(var_zb(k), Fraction(-1))
                E2[i][j] = p_scale(var_zb(k), Fraction(-1))
    pE = mat_perm_p(E)
    F = [[{} for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            sub = [[E[r][c] for c in range(4) if c != i] for r in range(4) if r != j]
            F[i][j] = p_mul(E[j][i], mat_perm_p(sub))
    N = [[p_add(pE if i == j else {}, F[i][j], Fraction(-1)) for j in range(4)] for i in range(4)]
    D31 = [[{} for _ in range(3)] for _ in range(3)]
    for a in range(3):
        for b in range(3):
            acc = {}
            for i in range(4):
                for j in range(4):
                    w = W_FRAC[a][i] * W_FRAC[b][j]
                    if w != 0:
                        acc = p_add(acc, N[i][j], w)
            D31[a][b] = acc

    E3E = mat_mul_p(E, E3)
    L2E = mat_L2_p(E)
    L2_3E = mat_L2_p(E3)
    detE = mat_det_p(E)
    d2 = p_scale(mat_det_p(E2), Fraction(-1))
    d3 = mat_det_p(E3)
    t2 = p_scale(ONE, Fraction(-2))
    for k in range(6):
        t2 = p_add(t2, p_mul(var_z(k), var_zb(k)), Fraction(2))
    v0 = p_scale(ONE, Fraction(-1, 5))
    for k in (0, 1, 2):
        v0 = p_add(v0, p_mul(var_z(k), var_zb(k)), Fraction(1))
    c22 = p_scale(ONE, Fraction(-1, 5))
    for k in (1, 2, 3, 4):
        c22 = p_add(c22, p_mul(var_z(k), var_zb(k)), Fraction(1))
    cones = {
        "1": [[ONE]],
        "E": E,
        "3I-E": E3,
        "E3E": E3E,
        "L2E": L2E,
        "L2_3E": L2_3E,
        "t2": [[t2]],
        "d2": [[d2]],
        "d3": [[d3]],
        "v0": [[v0]],
        "c22": [[c22]],
    }
    return D31, detE, cones


def build_G48():
    G48 = []
    for p in permutations(range(4)):
        Rxi = [[sum(W_FRAC[a][p[i]] * W_FRAC[b][i] for i in range(4)) for b in range(3)] for a in range(3)]
        xcols = []
        xsgns = []
        for a in range(3):
            for b in range(3):
                if Rxi[a][b] != 0:
                    xcols.append(b)
                    xsgns.append(1 if Rxi[a][b] > 0 else -1)
                    break
        p_inv = [0] * 4
        for i in range(4):
            p_inv[p[i]] = i
        vmap_base = [0] * 12
        for k, (i, j) in enumerate(EDGES):
            u, v = p_inv[i], p_inv[j]
            if u < v:
                k2 = EDGE_IDX[(u, v)]
                vmap_base[k] = k2
                vmap_base[6 + k] = 6 + k2
            else:
                k2 = EDGE_IDX[(v, u)]
                vmap_base[k] = 6 + k2
                vmap_base[6 + k] = k2
        for cf in (0, 1):
            vmap = tuple(vmap_base) if cf == 0 else tuple((v + 6) % 12 for v in vmap_base)
            G48.append((cf, vmap, xcols, xsgns))
    _check(len(G48) == 48, "G48 size error")
    return G48


def exact_ldlt_strict_pd(M):
    n = len(M)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        for j in range(i):
            s = M[i][j]
            for k in range(j):
                s -= L[i][k] * L[j][k] * D[k]
            L[i][j] = s / D[j]
        s = M[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        if s <= 0:
            raise RuntimeError(f"LDL^T failed at pivot {i}: D={float(s)}")
        D[i] = s
        L[i][i] = Fraction(1)
    return min(D)


def run_all():
    with open(__file__, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read())
    _check(
        sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert)) == 0,
        "AST Assert detected!",
    )

    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_complex_interiorA_cuts020_Q.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    D31, detE, cones = build_cones_and_target()
    validate_cert_schema(cert, cones)
    G48 = build_G48()

    P_raw = {}
    min_D_all = None
    total_pivots = 0
    for blk in cert["blocks"]:
        d = blk["d"]
        total_pivots += d
        M = [[Fraction(0)] * d for _ in range(d)]
        for i, j, num_s, den_s in blk["X_upper"]:
            v = Fraction(int(num_s), int(den_s))
            M[i][j] = M[j][i] = v
        md = exact_ldlt_strict_pd(M)
        if min_D_all is None or md < min_D_all:
            min_D_all = md
        M_cone = cones[blk["cone"]]
        basis = [(u, tuple(m), a) for (u, m, a) in blk["basis"]]
        for ia in range(d):
            ua, ma, aa = basis[ia]
            ma_bar = mon_conj(ma)
            for ib in range(d):
                xval = M[ia][ib]
                if xval == 0:
                    continue
                ub, mb, ab = basis[ib]
                M_poly = M_cone[ua][ub]
                if not M_poly:
                    continue
                m_base = mon_mul(ma_bar, mb)
                for em, cm in M_poly.items():
                    key = (mon_mul(m_base, em), aa, ab)
                    nv = P_raw.get(key, Fraction(0)) + xval * cm
                    if nv == 0:
                        P_raw.pop(key, None)
                    else:
                        P_raw[key] = nv

    for (num_s, den_s), (qm_list, a, b) in zip(cert["alpha_Q"], cert["free_meta"]):
        aval = Fraction(int(num_s), int(den_s))
        if aval == 0:
            continue
        qm = tuple(qm_list)
        for em, cm in detE.items():
            key = (mon_mul(qm, em), a, b)
            nv = P_raw.get(key, Fraction(0)) + aval * cm
            if nv == 0:
                P_raw.pop(key, None)
            else:
                P_raw[key] = nv

    # Explicit expanded G_48-averaged polynomial identity check
    P_avg = {}
    inv48 = Fraction(1, 48)
    for (m, a, b), c in P_raw.items():
        if c == 0:
            continue
        for cf, vmap, xcols, xsgns in G48:
            nm = [0] * 12
            for idx in range(12):
                if m[idx]:
                    nm[vmap[idx]] += m[idx]
            na, nb = xcols[a], xcols[b]
            sgn = xsgns[a] * xsgns[b]
            if cf:
                na, nb = nb, na
            key2 = (tuple(nm), na, nb)
            nv = P_avg.get(key2, Fraction(0)) + (c * sgn) * inv48
            if nv == 0:
                P_avg.pop(key2, None)
            else:
                P_avg[key2] = nv

    T_dict = {(m, a, b): c for a in range(3) for b in range(3) for m, c in D31[a][b].items()}
    all_keys = set(P_avg.keys()) | set(T_dict.keys())
    mismatches = sum(1 for k in all_keys if P_avg.get(k, Fraction(0)) != T_dict.get(k, Fraction(0)))
    _check(mismatches == 0, f"Interior A G48 polynomial identity MISMATCH on {mismatches} monomials!")

    # Direct end-to-end complex semantic smoke test on 10 rank-3 W_4 matrices in Interior A
    def perm_cpx(mat):
        n = len(mat)
        s = 0j
        for p in permutations(range(n)):
            v = 1 + 0j
            for i in range(n):
                v *= mat[i][p[i]]
            s += v
        return s

    def det_cpx(mat):
        n = len(mat)
        s = 0j
        for p in permutations(range(n)):
            inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
            v = (-1 + 0j) if (inv % 2 == 1) else (1 + 0j)
            for i in range(n):
                v *= mat[i][p[i]]
            s += v
        return s

    def L2_cpx(M):
        return [[M[i][k] * M[j][l] - M[i][l] * M[j][k] for (k, l) in EDGES] for (i, j) in EDGES]

    def eval_D31_direct(E_m):
        pE = perm_cpx(E_m)
        F_m = [
            [
                E_m[j][i] * perm_cpx([[E_m[r][c] for c in range(4) if c != i] for r in range(4) if r != j])
                for j in range(4)
            ]
            for i in range(4)
        ]
        N_m = [[(pE if i == j else 0j) - F_m[i][j] for j in range(4)] for i in range(4)]
        return [
            [
                sum(float(W_FRAC[a][i]) * float(W_FRAC[b][j]) * N_m[i][j] for i in range(4) for j in range(4))
                for b in range(3)
            ]
            for a in range(3)
        ]

    def eval_mon(m, z_v):
        v = 1 + 0j
        for k in range(6):
            if m[k]:
                v *= z_v[k] ** m[k]
            if m[6 + k]:
                v *= z_v[k].conjugate() ** m[6 + k]
        return v

    X_floats = []
    for blk in cert["blocks"]:
        d = blk["d"]
        Mf = [[0.0] * d for _ in range(d)]
        for i, j, num_s, den_s in blk["X_upper"]:
            v = float(Fraction(int(num_s), int(den_s)))
            Mf[i][j] = Mf[j][i] = v
        X_floats.append((blk["cone"], [(u, tuple(m), a) for (u, m, a) in blk["basis"]], Mf))

    G48_mats = []
    for p in permutations(range(4)):
        Rxi = [[float(sum(W_FRAC[a][p[i]] * W_FRAC[b][i] for i in range(4))) for b in range(3)] for a in range(3)]
        p_inv = [0] * 4
        for i in range(4):
            p_inv[p[i]] = i
        for cf in (0, 1):
            G48_mats.append((p_inv, Rxi, cf))

    rng = random.Random(20261212)
    max_err = 0.0
    min_blk_val = 1e9
    tested = 0
    while tested < 10:
        v0 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
        n0 = math.sqrt(sum(abs(x) ** 2 for x in v0))
        v0 = [x / n0 for x in v0]
        U = []
        for _ in range(4):
            v = [v0[k] + 0.8 * complex(rng.gauss(0, 1), rng.gauss(0, 1)) for k in range(3)]
            nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
            U.append([x / nrm for x in v])
        E_num = [[sum(U[i][k] * U[j][k].conjugate() for k in range(3)) for j in range(4)] for i in range(4)]
        vdegs = [sum(abs(E_num[i][j]) ** 2 for j in range(4) if j != i) for i in range(4)]
        cuts = [
            abs(E_num[0][2]) ** 2 + abs(E_num[0][3]) ** 2 + abs(E_num[1][2]) ** 2 + abs(E_num[1][3]) ** 2,
            abs(E_num[0][1]) ** 2 + abs(E_num[0][3]) ** 2 + abs(E_num[2][1]) ** 2 + abs(E_num[2][3]) ** 2,
            abs(E_num[0][1]) ** 2 + abs(E_num[0][2]) ** 2 + abs(E_num[3][1]) ** 2 + abs(E_num[3][2]) ** 2,
        ]
        if min(vdegs) < 0.20 or min(cuts) < 0.20:
            continue
        E2_m = [[(2.0 if i == j else 0.0) - E_num[i][j] for j in range(4)] for i in range(4)]
        E3_m = [[(3.0 if i == j else 0.0) - E_num[i][j] for j in range(4)] for i in range(4)]
        if (-det_cpx(E2_m).real) <= 0.01 or det_cpx(E3_m).real <= 0.01:
            continue
        xi = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
        D_m = eval_D31_direct(E_num)
        lhs = sum(xi[a].conjugate() * D_m[a][b] * xi[b] for a in range(3) for b in range(3)).real
        rhs_sum = 0.0
        for p_inv, Rxi, cf in G48_mats:
            Ep = [[E_num[p_inv[i]][p_inv[j]] for j in range(4)] for i in range(4)]
            xip = [sum(Rxi[a][b] * xi[b] for b in range(3)) for a in range(3)]
            if cf:
                Ep = [[Ep[i][j].conjugate() for j in range(4)] for i in range(4)]
                xip = [x.conjugate() for x in xip]
            zp = [Ep[i][j] for i, j in EDGES]
            E3p = [[(3.0 if i == j else 0.0) - Ep[i][j] for j in range(4)] for i in range(4)]
            E2p = [[(2.0 if i == j else 0.0) - Ep[i][j] for j in range(4)] for i in range(4)]
            E3Ep = [[sum(Ep[i][k] * E3p[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
            cone_vals = {
                "1": [[1.0 + 0j]],
                "E": Ep,
                "3I-E": E3p,
                "E3E": E3Ep,
                "L2E": L2_cpx(Ep),
                "L2_3E": L2_cpx(E3p),
                "t2": [[2.0 * sum(abs(z) ** 2 for z in zp) - 2.0 + 0j]],
                "d2": [[-det_cpx(E2p)]],
                "d3": [[det_cpx(E3p)]],
                "v0": [[abs(zp[0]) ** 2 + abs(zp[1]) ** 2 + abs(zp[2]) ** 2 - 0.20 + 0j]],
                "c22": [[abs(zp[1]) ** 2 + abs(zp[2]) ** 2 + abs(zp[3]) ** 2 + abs(zp[4]) ** 2 - 0.20 + 0j]],
            }
            for cname, basis, Mf in X_floats:
                Mc = cone_vals[cname]
                d = len(basis)
                v_vec = [eval_mon(m, zp) * xip[a] for (u, m, a) in basis]
                qval = 0.0
                for ia in range(d):
                    ua = basis[ia][0]
                    va_bar = v_vec[ia].conjugate()
                    rowM = Mf[ia]
                    rowC = Mc[ua]
                    for ib in range(d):
                        xij = rowM[ib]
                        if xij != 0.0:
                            qval += (xij * va_bar * rowC[basis[ib][0]] * v_vec[ib]).real
                if qval < min_blk_val:
                    min_blk_val = qval
                rhs_sum += qval
        err = abs(lhs - rhs_sum / 48.0)
        if err > max_err:
            max_err = err
        _check(err <= 1e-10, f"Semantic eval mismatch: {err}")
        tested += 1

    _check(min_blk_val >= -1e-11, f"Numerical block negativity exceeded roundoff tolerance: {min_blk_val}")
    print("PASS Interior A (Piece 2, vdeg>=1/5 & cut22>=1/5): exact Q-LDL^T + expanded G_48-averaged identity verified")
    print(
        f"  Schema valid | Blocks strict Q-LDL^T > 0: {len(cert['blocks'])}/{len(cert['blocks'])} "
        f"({total_pivots} pivots, min D = {float(min_D_all):.4e})"
    )
    print(
        f"  Expanded G_48-averaged polynomial identity: {len(T_dict)} nonzero target entry-monomial pairs "
        f"(raw support {len(P_raw)}), 0 mismatches over Q"
    )
    print(
        f"  Complex semantic smoke test (10 rank-3 matrices): max |LHS - RHS| = {max_err:.2e}, "
        f"min block term = {min_blk_val:.3e} (tol -1e-11)"
    )
    return {
        "blocks": len(cert["blocks"]),
        "pivots": total_pivots,
        "min_pivot": min_D_all,
        "raw_support": len(P_raw),
        "target_pairs": len(T_dict),
    }


def main():
    run_all()


if __name__ == "__main__":
    main()
