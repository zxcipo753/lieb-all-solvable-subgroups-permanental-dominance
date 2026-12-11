#!/usr/bin/env python3
"""Standalone pure-Python-3-stdlib exact-rational (Q) verifier for Piece 3b (Remaining
Singleton Collar K_rem) of the self-contained order-four theorem P(S_4) on W_4.

Theorem (Remaining Singleton Collar K_rem of W_4, Full Complex Hermitian PSD):
  For every 4x4 complex Hermitian PSD correlation matrix E (E >= 0, E_{ii} = 1)
  satisfying det(E) = 0, 2 < lambda_max(E) < 3,
    (i)   r_0 := |E_{01}|^2 + |E_{02}|^2 + |E_{03}|^2 <= 1/5,
    (ii)  r_i >= r_0 for i in {1, 2, 3},
    (iii) c_{ij|kl} >= 1/5 for all three 2+2 partitions, AND
    (iv)  g_rem(E) := 6 r_0 tr(N(G)|1^perp) - det(N(G)|1^perp) >= 0 (G = E[{1,2,3}]),
  the 3x3 Hermitian matrix D_{(3,1)}(E) = per(E) I_3 - F_{(3,1)}(E) is PSD.

Checks:
  1. Strict JSON schema validation (bounds, shapes, unique upper-triangle pairs, nonzero denominators).
  2. Exact Q strict LDL^T (D_i > 0) on all 149 real symmetric Gram matrices (1,527 positive pivots).
  3. Full expanded G_12-averaged polynomial identity (G_12 = S_3({1,2,3}) x Z_2^conj) in 12 formal
     variables (z_0..z_5, zbar_0..zbar_5) and 3x3 entries (a, b), verified by exact equality
     in fractions.Fraction against D_{(3,1)}(E) on every monomial (0 mismatches).
  4. Direct end-to-end complex semantic smoke test on 10 complex rank-3 matrices in K_rem.

Zero external dependencies (pure stdlib only). Zero AST Assert nodes (RuntimeError guards).
"""
import ast
import json
import math
import os
import random
import sys
from fractions import Fraction
from itertools import permutations
from pathlib import Path

_REPO_ROOT = str(Path(__file__).resolve().parent.parent)
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from verifiers.verify_ps4_interiorA_exactQ import (
    EDGES,
    EDGE_IDX,
    ONE,
    W_FRAC,
    _check,
    exact_ldlt_strict_pd,
    mat_det_p,
    mat_mul_p,
    mat_perm_p,
    mon_conj,
    mon_mul,
    p_add,
    p_mul,
    p_scale,
    validate_cert_schema,
    var_z,
    var_zb,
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
    detE = mat_det_p(E)
    d2 = p_scale(mat_det_p(E2), Fraction(-1))
    d3 = mat_det_p(E3)
    t2 = p_scale(ONE, Fraction(-2))
    for k in range(6):
        t2 = p_add(t2, p_mul(var_z(k), var_zb(k)), Fraction(2))

    # G = E[{1,2,3}], tr(N(G)|1^perp), det(N(G)|1^perp)
    G = [[E[i][j] for j in (1, 2, 3)] for i in (1, 2, 3)]
    pG = mat_perm_p(G)
    F3 = [
        [
            p_mul(
                G[j][i],
                mat_perm_p([[G[r][c] for c in range(3) if c != i] for r in range(3) if r != j]),
            )
            for j in range(3)
        ]
        for i in range(3)
    ]
    N3 = [[p_add(pG if i == j else {}, F3[i][j], Fraction(-1)) for j in range(3)] for i in range(3)]
    trNG = p_add(p_add(N3[0][0], N3[1][1]), N3[2][2])
    detNG = p_scale(p_add(p_mul(N3[0][0], N3[1][1]), p_mul(N3[0][1], N3[1][0]), Fraction(-1)), Fraction(3))

    r0 = {}
    for k in (0, 1, 2):
        r0 = p_add(r0, p_mul(var_z(k), var_zb(k)))
    r1 = {}
    for k in (0, 3, 4):
        r1 = p_add(r1, p_mul(var_z(k), var_zb(k)))
    r0_ub = p_add(p_scale(ONE, Fraction(1, 5)), r0, Fraction(-1))
    r1_r0 = p_add(r1, r0, Fraction(-1))
    c22_lb = p_scale(ONE, Fraction(-1, 5))
    for k in (1, 2, 3, 4):
        c22_lb = p_add(c22_lb, p_mul(var_z(k), var_zb(k)))
    g_rem = p_add(p_scale(p_mul(r0, trNG), Fraction(6)), detNG, Fraction(-1))

    cones = {
        "1": [[ONE]],
        "E": E,
        "3I-E": E3,
        "E3E": E3E,
        "t2": [[t2]],
        "d2": [[d2]],
        "d3": [[d3]],
        "r0_ub": [[r0_ub]],
        "r1_r0": [[r1_r0]],
        "c22_lb": [[c22_lb]],
        "g_rem": [[g_rem]],
    }
    return D31, detE, cones


def build_G12():
    G12 = []
    for p in permutations(range(4)):
        if p[0] != 0:
            continue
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
            G12.append((cf, vmap, xcols, xsgns))
    _check(len(G12) == 12, "G12 size error")
    return G12


def run_all():
    with open(__file__, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read())
    _check(
        sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert)) == 0,
        "AST Assert detected!",
    )

    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_complex_Krem_Q.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    D31, detE, cones = build_cones_and_target()
    validate_cert_schema(cert, cones)
    G12 = build_G12()

    # Step 1: Exact Q LDL^T > 0 on all 149 blocks and accumulate P_raw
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

    # Step 2: Explicit expanded G_12-averaged polynomial identity check
    P_avg = {}
    inv12 = Fraction(1, 12)
    for (m, a, b), c in P_raw.items():
        if c == 0:
            continue
        for cf, vmap, xcols, xsgns in G12:
            nm = [0] * 12
            for idx in range(12):
                if m[idx]:
                    nm[vmap[idx]] += m[idx]
            na, nb = xcols[a], xcols[b]
            sgn = xsgns[a] * xsgns[b]
            if cf:
                na, nb = nb, na
            key2 = (tuple(nm), na, nb)
            nv = P_avg.get(key2, Fraction(0)) + (c * sgn) * inv12
            if nv == 0:
                P_avg.pop(key2, None)
            else:
                P_avg[key2] = nv

    T_dict = {(m, a, b): c for a in range(3) for b in range(3) for m, c in D31[a][b].items()}
    all_keys = set(P_avg.keys()) | set(T_dict.keys())
    mismatches = sum(1 for k in all_keys if P_avg.get(k, Fraction(0)) != T_dict.get(k, Fraction(0)))
    _check(mismatches == 0, f"K_rem G12 polynomial identity MISMATCH on {mismatches} monomials!")

    # Step 3: Direct end-to-end complex semantic smoke test on 10 complex rank-3 matrices in K_rem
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

    def eval_NG_invs(G_m):
        pG = perm_cpx(G_m)
        F3_m = [
            [
                G_m[j][i] * perm_cpx([[G_m[r][c] for c in range(3) if c != i] for r in range(3) if r != j])
                for j in range(3)
            ]
            for i in range(3)
        ]
        N3_m = [[(pG if i == j else 0j) - F3_m[i][j] for j in range(3)] for i in range(3)]
        trNG = (N3_m[0][0] + N3_m[1][1] + N3_m[2][2]).real
        detNG = 3.0 * (N3_m[0][0] * N3_m[1][1] - N3_m[0][1] * N3_m[1][0]).real
        return trNG, detNG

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

    G12_mats = []
    for p in permutations(range(4)):
        if p[0] != 0:
            continue
        Rxi = [[float(sum(W_FRAC[a][p[i]] * W_FRAC[b][i] for i in range(4))) for b in range(3)] for a in range(3)]
        p_inv = [0] * 4
        for i in range(4):
            p_inv[p[i]] = i
        for cf in (0, 1):
            G12_mats.append((p_inv, Rxi, cf))

    rng = random.Random(20261213)
    max_err = 0.0
    min_blk_val = 1e9
    tested = 0
    while tested < 10:
        v1 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(2)]
        n1 = math.sqrt(sum(abs(x) ** 2 for x in v1))
        v1 = [x / n1 for x in v1]
        u1 = [v1[0], v1[1], 0.12 * complex(rng.gauss(0, 1), rng.gauss(0, 1))]
        u2 = [
            v1[0] + 0.15 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
            v1[1] + 0.15 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
            0.12 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
        ]
        u3 = [
            0.6 * v1[0] + 0.8 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
            0.6 * v1[1] + 0.8 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
            0.25 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
        ]
        u0 = [
            0.22 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
            0.22 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
            1.0 + 0j,
        ]
        U = []
        for vec in (u0, u1, u2, u3):
            nrm = math.sqrt(sum(abs(x) ** 2 for x in vec))
            U.append([x / nrm for x in vec])
        E_num = [[sum(U[i][k] * U[j][k].conjugate() for k in range(3)) for j in range(4)] for i in range(4)]
        vdegs = [sum(abs(E_num[i][j]) ** 2 for j in range(4) if j != i) for i in range(4)]
        if vdegs[0] > 0.20 or min(vdegs[1:]) < vdegs[0]:
            continue
        cuts = [
            abs(E_num[0][2]) ** 2 + abs(E_num[0][3]) ** 2 + abs(E_num[1][2]) ** 2 + abs(E_num[1][3]) ** 2,
            abs(E_num[0][1]) ** 2 + abs(E_num[0][3]) ** 2 + abs(E_num[2][1]) ** 2 + abs(E_num[2][3]) ** 2,
            abs(E_num[0][1]) ** 2 + abs(E_num[0][2]) ** 2 + abs(E_num[3][1]) ** 2 + abs(E_num[3][2]) ** 2,
        ]
        if min(cuts) < 0.20:
            continue
        G_num = [[E_num[i][j] for j in (1, 2, 3)] for i in (1, 2, 3)]
        trNG, detNG = eval_NG_invs(G_num)
        if 6.0 * vdegs[0] * trNG - detNG <= 1e-4:
            continue
        E2_m = [[(2.0 if i == j else 0.0) - E_num[i][j] for j in range(4)] for i in range(4)]
        E3_m = [[(3.0 if i == j else 0.0) - E_num[i][j] for j in range(4)] for i in range(4)]
        if (-det_cpx(E2_m).real) <= 0.01 or det_cpx(E3_m).real <= 0.01:
            continue
        xi = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
        D_m = eval_D31_direct(E_num)
        lhs = sum(xi[a].conjugate() * D_m[a][b] * xi[b] for a in range(3) for b in range(3)).real
        rhs_sum = 0.0
        for p_inv, Rxi, cf in G12_mats:
            Ep = [[E_num[p_inv[i]][p_inv[j]] for j in range(4)] for i in range(4)]
            xip = [sum(Rxi[a][b] * xi[b] for b in range(3)) for a in range(3)]
            if cf:
                Ep = [[Ep[i][j].conjugate() for j in range(4)] for i in range(4)]
                xip = [x.conjugate() for x in xip]
            zp = [Ep[i][j] for i, j in EDGES]
            E3p = [[(3.0 if i == j else 0.0) - Ep[i][j] for j in range(4)] for i in range(4)]
            E2p = [[(2.0 if i == j else 0.0) - Ep[i][j] for j in range(4)] for i in range(4)]
            E3Ep = [[sum(Ep[i][k] * E3p[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
            r0p = abs(zp[0]) ** 2 + abs(zp[1]) ** 2 + abs(zp[2]) ** 2
            r1p = abs(zp[0]) ** 2 + abs(zp[3]) ** 2 + abs(zp[4]) ** 2
            c22p = abs(zp[1]) ** 2 + abs(zp[2]) ** 2 + abs(zp[3]) ** 2 + abs(zp[4]) ** 2
            Gp = [[Ep[i][j] for j in (1, 2, 3)] for i in (1, 2, 3)]
            trNGp, detNGp = eval_NG_invs(Gp)
            cone_vals = {
                "1": [[1.0 + 0j]],
                "E": Ep,
                "3I-E": E3p,
                "E3E": E3Ep,
                "t2": [[2.0 * sum(abs(z) ** 2 for z in zp) - 2.0 + 0j]],
                "d2": [[-det_cpx(E2p)]],
                "d3": [[det_cpx(E3p)]],
                "r0_ub": [[0.20 - r0p + 0j]],
                "r1_r0": [[r1p - r0p + 0j]],
                "c22_lb": [[c22p - 0.20 + 0j]],
                "g_rem": [[6.0 * r0p * trNGp - detNGp + 0j]],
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
        err = abs(lhs - rhs_sum / 12.0)
        if err > max_err:
            max_err = err
        _check(err <= 1e-10, f"K_rem semantic eval mismatch: {err}")
        tested += 1

    _check(min_blk_val >= -1e-11, f"Numerical block negativity exceeded roundoff tolerance: {min_blk_val}")
    print("PASS K_rem (Piece 3b, r_0<=1/5, r_i>=r_0, c_22>=1/5, g_rem>=0): exact Q-LDL^T + expanded G_12-averaged identity verified")
    print(
        f"  Schema valid | Blocks strict Q-LDL^T > 0: {len(cert['blocks'])}/{len(cert['blocks'])} "
        f"({total_pivots} pivots, min D = {float(min_D_all):.4e})"
    )
    print(
        f"  Expanded G_12-averaged polynomial identity: {len(T_dict)} nonzero target entry-monomial pairs "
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
