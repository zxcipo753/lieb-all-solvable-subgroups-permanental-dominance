#!/usr/bin/env python3
"""Master Pure-Python-3-Stdlib Verifier for the Self-Contained Proof of P(S_4).

Verifies all formal polynomial identities, exact rational inequalities, and exact-Q
Hermitian Matrix SOS certificates closing the singular spectral window
  W_4 = {E in C^{4x4} : E >= 0, E_{ii} = 1, det(E) = 0, 2 < lambda_max(E) < 3}
(all ranks 2 and 3; arbitrary complex phases) as well as the S_3 / S_4 trace identities:

  1. Reduction trace identities (exact formal polynomials over Q):
       S_3 (2,1) and S_4 (2,2), (2,1,1), (3,1) character-trace identities +
       algebraic factorizations for a > 2 and a >= 3.
  2. Piece 1 (min c_{ij|kl} <= 1/5):
       Exact formal polynomial checks over Q of the crossing block Z, internal entries
       F_{01}, F_{23}, the h <= 1/2 top block M, and all six h >= 1/2 quotient-basis
       entries (u, v, w) plus the determinant identity 4 det(Z), together with exact
       Fraction checks of every rational bound (91/50 < 119/60; 14/45 * 128/225 > (51/125)^2).
  3. Piece 2 (all c_{ij|kl} >= 1/5 & all r_i >= 1/5):
       Full schema validation, exact Q strict LDL^T on 80/80 blocks (1,065 positive pivots),
       and full expanded G_48-averaged polynomial identity (0 mismatches over Q).
  4. Piece 3a (all c_{ij|kl} >= 1/5, r_0 = min r_i <= 1/5, lambda_min(N(G)|1^perp) >= 6 r_0):
       Exact formal polynomial check over Q of all 16 Fock/tensor block identities for
       H = conj(N(E)) (H_{00} = ||v_0||^2, H_{i0} = -<t_i, v_0>, H_{SS} = conj(N(G)) +
       ||v_0||^2 I - Gram(b_i) with b_i in H otimes H), plus concrete complex Gram-vector
       checks including the rank-2 quartic-cancellation family (H_{00} = 4 d^4).
  5. Piece 3b (all c_{ij|kl} >= 1/5, r_0 = min r_i <= 1/5, lambda_min(N(G)|1^perp) < 6 r_0):
       Full schema validation, exact Q strict LDL^T on 149/149 blocks (1,527 positive pivots),
       and full expanded G_12-averaged polynomial identity (0 mismatches over Q).
  6. Finite diagnostic:
       Exhaustive 4-piece routing check on 600 sampled complex rank-2 and rank-3 W_4 matrices.

Zero external dependencies (pure stdlib only). Zero AST Assert nodes (RuntimeError guards).
"""
import ast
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

from verifiers import verify_ps4_Krem_exactQ as VK
from verifiers import verify_ps4_interiorA_exactQ as VA
from verifiers.verify_ps4_interiorA_exactQ import (
    EDGE_IDX,
    ONE,
    _check,
    mat_det_p,
    mat_mul_p,
    mat_perm_p,
    mon_conj,
    p_add,
    p_mul,
    p_scale,
    var_z,
    var_zb,
)


def p_conj(poly):
    return {mon_conj(m): c for m, c in poly.items()}


def p_conj_real_ht(poly):
    """Complex conjugation with h = z_0 and t = z_5 real (fixed) and C entries complex."""
    out = {}
    for m, c in poly.items():
        nm = (
            m[0] + m[6], m[7], m[8], m[9], m[10], m[5] + m[11],
            0, m[1], m[2], m[3], m[4], 0,
        )
        out[nm] = out.get(nm, Fraction(0)) + c
        if out[nm] == 0:
            del out[nm]
    return out


def p_real2_ht(poly):
    return p_add(poly, p_conj_real_ht(poly))


def build_formal_E():
    E = [[None] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i == j:
                E[i][j] = ONE
            elif i < j:
                E[i][j] = var_z(EDGE_IDX[(i, j)])
            else:
                E[i][j] = var_zb(EDGE_IDX[(j, i)])
    return E


def build_formal_E_real_ht():
    """Formal 4x4 Hermitian correlation matrix with gauged real edges h = E_{01}, t = E_{23}."""
    E = build_formal_E()
    # Identify zbar_0 == z_0 (h real) and zbar_5 == z_5 (t real)
    E[1][0] = var_z(0)
    E[3][2] = var_z(5)
    return E


def build_formal_F_N(E):
    n = len(E)
    pE = mat_perm_p(E)
    F = [[{} for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            sub = [[E[r][c] for c in range(n) if c != i] for r in range(n) if r != j]
            F[i][j] = p_mul(E[j][i], mat_perm_p(sub))
    N = [[p_add(pE if i == j else {}, F[i][j], Fraction(-1)) for j in range(n)] for i in range(n)]
    return pE, F, N


def verify_reduction_trace_identities():
    """Exact formal Q-polynomial verification of the S_3 and S_4 character-trace identities."""
    E = build_formal_E()

    # 1. S_3 standard (2,1) trace identity on top-left 3x3 correlation block G0
    G0 = [[E[i][j] for j in range(3)] for i in range(3)]
    G0_2 = [[p_add(p_scale(ONE, Fraction(2)) if i == j else {}, G0[i][j], Fraction(-1)) for j in range(3)] for i in range(3)]
    pG0 = mat_perm_p(G0)
    tr_21 = {}
    for p in permutations(range(3)):
        fix = sum(1 for i in range(3) if p[i] == i)
        chi = Fraction(fix - 1)
        if chi == 0:
            continue
        w = ONE
        for i in range(3):
            w = p_mul(w, G0[i][p[i]])
        tr_21 = p_add(tr_21, w, chi)
    lhs_21 = p_add(pG0, tr_21, Fraction(-1))
    rhs_21 = p_scale(p_add(mat_det_p(G0), mat_det_p(G0_2), Fraction(-3)), Fraction(1, 2))
    _check(lhs_21 == rhs_21, "Formal S_3 (2,1) trace identity mismatch")

    # 2. S_4 (2,2), (2,1,1), (3,1) trace identities
    E2 = [[p_add(p_scale(ONE, Fraction(2)) if i == j else {}, E[i][j], Fraction(-1)) for j in range(4)] for i in range(4)]
    pE = mat_perm_p(E)
    detE = mat_det_p(E)
    det2E = mat_det_p(E2)
    Esq = mat_mul_p(E, E)
    trE2 = {}
    for i in range(4):
        trE2 = p_add(trE2, Esq[i][i])
    P2 = p_add(
        p_add(
            p_mul(p_mul(E[0][1], E[1][0]), p_mul(E[2][3], E[3][2])),
            p_mul(p_mul(E[0][2], E[2][0]), p_mul(E[1][3], E[3][1])),
        ),
        p_mul(p_mul(E[0][3], E[3][0]), p_mul(E[1][2], E[2][1])),
    )

    matchings = [{(0, 1), (2, 3)}, {(0, 2), (1, 3)}, {(0, 3), (1, 2)}]
    tr_22 = {}
    tr_31 = {}
    tr_211 = {}
    for p in permutations(range(4)):
        w = ONE
        for i in range(4):
            w = p_mul(w, E[i][p[i]])
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        sgn = -1 if (inv % 2 == 1) else 1
        fix = sum(1 for i in range(4) if p[i] == i)
        chi_31 = Fraction(fix - 1)
        chi_211 = Fraction(sgn * (fix - 1))
        mfix = sum(
            1
            for m in matchings
            if {tuple(sorted((p[a], p[b]))) for (a, b) in m} == m
        )
        chi_22 = Fraction(mfix - 1)
        if chi_22 != 0:
            tr_22 = p_add(tr_22, w, chi_22)
        if chi_31 != 0:
            tr_31 = p_add(tr_31, w, chi_31)
        if chi_211 != 0:
            tr_211 = p_add(tr_211, w, chi_211)

    _check(
        p_add(pE, tr_22, Fraction(-1)) == p_scale(p_add(detE, det2E, Fraction(-3)), Fraction(1, 2)),
        "Formal S_4 (2,2) trace identity mismatch",
    )
    rhs_211 = p_add(
        p_add(p_add(trE2, ONE, Fraction(-6)), P2, Fraction(2)),
        p_scale(p_add(detE, det2E, Fraction(-1)), Fraction(1, 2)),
    )
    _check(p_add(pE, tr_211, Fraction(-1)) == rhs_211, "Formal S_4 (2,1,1) trace identity mismatch")
    rhs_31 = p_add(
        p_add(p_add(p_scale(P2, Fraction(4)), ONE, Fraction(4)), trE2, Fraction(-1)),
        p_scale(p_add(detE, det2E, Fraction(3)), Fraction(-1, 2)),
    )
    _check(p_add(pE, tr_31, Fraction(-1)) == rhs_31, "Formal S_4 (3,1) trace identity mismatch")

    # 3. Exact algebraic factorizations on a + b + c = 4 (checked on a 4x4 grid, degree <= 3)
    for a_i in range(4):
        for b_i in range(4):
            a, b = Fraction(a_i, 2) + Fraction(2), Fraction(b_i, 3)
            c = Fraction(4) - a - b
            _check(
                2 * (a * a + b * b + c * c - 6) == (a - 2) * (3 * a - 2) + (b - c) * (b - c),
                "(2,1,1) algebraic factorization mismatch",
            )
            _check(
                4 - (a * a + b * b + c * c) - 3 * (2 - a) * (2 - b) * (2 - c)
                == 4 * (a - 3) * (a - 1) + (3 * a - 4) * b * c,
                "(3,1) a>=3 algebraic factorization mismatch",
            )


def verify_piece1_exact_symbolic_and_rationals():
    """Exact formal Q-polynomial verification of Piece 1 matrix identities + rational bounds."""
    E = build_formal_E_real_ht()
    _, F, N = build_formal_F_N(E)

    h = var_z(0)
    t = var_z(5)
    Bh = [[ONE, h], [h, ONE]]
    Bt = [[ONE, t], [t, ONE]]
    C = [[E[0][2], E[0][3]], [E[1][2], E[1][3]]]
    Cstar = [[p_conj_real_ht(C[j][i]) for j in range(2)] for i in range(2)]
    K = mat_mul_p(mat_mul_p(C, Bt), Cstar)
    Ct = mat_mul_p(mat_mul_p(Cstar, Bh), C)
    P = mat_perm_p(C)
    detC = mat_det_p(C)
    P_sq = p_mul(P, p_conj_real_ht(P))

    # 1. Crossing block identity Z = conj(C) o (Bh C Bt + P conj(C^#))
    BhCBt = mat_mul_p(mat_mul_p(Bh, C), Bt)
    Z = [[F[i][j + 2] for j in range(2)] for i in range(2)]
    for i in range(2):
        for j in range(2):
            rhs = p_mul(p_conj_real_ht(C[i][j]), p_add(BhCBt[i][j], p_mul(P, p_conj_real_ht(C[1 - i][1 - j]))))
            _check(Z[i][j] == rhs, f"Piece 1 crossing block Z[{i},{j}] identity mismatch")

    # 2. Internal entries F_{01} and F_{23}
    f01_rhs = p_add(p_mul(p_mul(h, h), p_add(ONE, p_mul(t, t))), p_mul(h, K[0][1]))
    f23_rhs = p_add(p_mul(p_mul(t, t), p_add(ONE, p_mul(h, h))), p_mul(t, Ct[0][1]))
    _check(F[0][1] == f01_rhs, "Piece 1 internal entry F_{01} identity mismatch")
    _check(F[2][3] == f23_rhs, "Piece 1 internal entry F_{23} identity mismatch")

    # 3. Top block M = N_{{0,1},{0,1}} exact entries for h <= 1/2
    A_poly = p_mul(p_mul(h, h), p_add(ONE, p_mul(t, t)))
    h2ReK = p_mul(h, p_real2_ht(K[0][1]))
    _check(N[0][0] == p_add(p_add(K[0][0], p_add(A_poly, h2ReK)), P_sq), "Piece 1 M_{00} mismatch")
    _check(N[1][1] == p_add(p_add(K[1][1], p_add(A_poly, h2ReK)), P_sq), "Piece 1 M_{11} mismatch")
    _check(
        N[0][1] == p_add(p_mul(h, p_conj_real_ht(K[0][1])), p_add(A_poly, h2ReK), Fraction(-1)),
        "Piece 1 M_{01} complex conjugate identity mismatch",
    )

    # 4. Quotient basis (u, v, w) entries for h >= 1/2
    def ip_B(X, Y):
        Xstar = [[p_conj_real_ht(X[j][i]) for j in range(2)] for i in range(2)]
        M = mat_mul_p(mat_mul_p(mat_mul_p(Xstar, Bh), Y), Bt)
        return p_add(M[0][0], M[1][1])

    def quad_form(vec1, vec2):
        acc = {}
        for i in range(4):
            if vec1[i] == 0:
                continue
            for j in range(4):
                if vec2[j] == 0:
                    continue
                acc = p_add(acc, N[i][j], Fraction(vec1[i] * vec2[j]))
        return acc

    u = (1, 1, 0, 0)
    v = (1, -1, 0, 0)
    w = (0, 0, 1, -1)
    JC = [[C[0][0], C[0][1]], [p_scale(C[1][0], Fraction(-1)), p_scale(C[1][1], Fraction(-1))]]
    CJ = [[C[0][0], p_scale(C[0][1], Fraction(-1))], [C[1][0], p_scale(C[1][1], Fraction(-1))]]
    JCJ = [
        [C[0][0], p_scale(C[0][1], Fraction(-1))],
        [p_scale(C[1][0], Fraction(-1)), C[1][1]],
    ]
    q = quad_form(u, u)
    _check(q == p_add(ip_B(C, C), P_sq, Fraction(2)), "Piece 1 u^* N u mismatch")
    _check(quad_form(v, u) == ip_B(JC, C), "Piece 1 v^* N u mismatch")
    _check(quad_form(w, u) == p_scale(p_conj_real_ht(ip_B(CJ, C)), Fraction(-1)), "Piece 1 w^* N u mismatch")
    _check(quad_form(v, v) == p_add(q, p_scale(p_real2_ht(F[0][1]), Fraction(2))), "Piece 1 v^* N v mismatch")
    _check(quad_form(w, w) == p_add(q, p_scale(p_real2_ht(F[2][3]), Fraction(2))), "Piece 1 w^* N w mismatch")
    _check(
        quad_form(v, w) == p_add(p_scale(ip_B(JCJ, C), Fraction(-1)), p_mul(P, p_conj_real_ht(detC)), Fraction(-2)),
        "Piece 1 v^* N w mismatch",
    )
    eZe = p_add(p_add(Z[0][0], Z[0][1]), p_add(Z[1][0], Z[1][1]))
    jZj = p_add(p_add(Z[0][0], Z[0][1], Fraction(-1)), p_add(Z[1][0], Z[1][1], Fraction(-1)), Fraction(-1))
    jZe = p_add(p_add(Z[0][0], Z[0][1]), p_add(Z[1][0], Z[1][1]), Fraction(-1))
    eZj = p_add(p_add(Z[0][0], Z[1][0]), p_add(Z[0][1], Z[1][1]), Fraction(-1))
    _check(
        p_add(p_mul(eZe, jZj), p_mul(jZe, eZj), Fraction(-1)) == p_scale(mat_det_p(Z), Fraction(4)),
        "Piece 1 exact 4 det(Z) Schur cancellation identity mismatch",
    )

    # 5. Exact rational inequality checks (h <= 1/2 and h >= 1/2)
    _check(Fraction(1, 5) * Fraction(3, 2) / Fraction(3, 4) == Fraction(2, 5), "Piece 1 t^2 bound mismatch")
    for m in (Fraction(0), Fraction(1, 5), Fraction(2, 5)):
        lhs = Fraction(9, 5) * (Fraction(1, 2) - Fraction(5, 8) * m) - (Fraction(2, 5) - m) * (
            Fraction(9, 4) + Fraction(35, 16) * m
        )
        rhs = m / 4 + Fraction(35, 16) * m * m
        _check(lhs == rhs and rhs >= 0, "Piece 1 h<=1/2 quadratic slack mismatch")
    ub = Fraction(9, 5) + Fraction(1, 25) / 2
    lb = Fraction(2) + (12 * Fraction(1, 12) ** 2 - 2 * Fraction(1, 12)) / 5
    _check(ub == Fraction(91, 50) and lb == Fraction(119, 60) and lb - ub == Fraction(49, 300) > 0, "Piece 1 h<=1/2 margin")

    t0 = Fraction(2, 3)
    _check((1 - t0 * t0) ** 2 == Fraction(25, 81) and Fraction(1, 5) * (1 + t0 * t0) == Fraction(13, 45), "Piece 1 t>2/3")
    _check(Fraction(25, 81) > Fraction(13, 45), "Piece 1 t>2/3 inequality")
    svv = Fraction(4) * Fraction(1, 2) / Fraction(3, 2) * (Fraction(1, 2) * (1 + t0 * t0) / (1 + t0) - Fraction(1, 5))
    sww = Fraction(4) * t0 / (1 + t0) * (t0 * (1 + Fraction(1, 4)) / Fraction(3, 2) - Fraction(1, 5))
    svw = Fraction(2, 5) + Fraction(1, 25) / (2 * Fraction(3, 2) * (1 + t0))
    _check(svv == Fraction(14, 45) and sww == Fraction(128, 225) and svw == Fraction(51, 125), "Piece 1 h>=1/2 bounds")
    _check(svv * sww - svw * svw == Fraction(13319, 1265625) > 0, "Piece 1 h>=1/2 det margin")


def verify_piece3a_exact_fock_identities():
    """Exact formal Q-polynomial verification of all 16 Piece 3a Fock/tensor identities
    plus explicit complex Hilbert-tensor checks (including rank-2 quartic cancellation)."""
    E = build_formal_E()
    _, _, N = build_formal_F_N(E)
    H = [[p_conj(N[i][j]) for j in range(4)] for i in range(4)]

    G = [[E[i][j] for j in (1, 2, 3)] for i in (1, 2, 3)]
    _, _, NG = build_formal_F_N(G)
    NG_bar = [[p_conj(NG[a][b]) for b in range(3)] for a in range(3)]

    # Inner product <u_i, u_j> = E[i][j] (conjugate-linear in first argument).
    # gamma_i = <u_0, u_i> = E[0][i] for i in {1, 2, 3}.
    gamma = {1: E[0][1], 2: E[0][2], 3: E[0][3]}
    comp = {1: (2, 3), 2: (1, 3), 3: (1, 2)}

    # Symmetric Fock permanent inner product <t_i, t_l> = conj(gamma_i) * gamma_l * <u_j u_k, u_{j'} u_{k'}>
    ip_t = {}
    for i in (1, 2, 3):
        j, k = comp[i]
        for l in (1, 2, 3):
            jp, kp = comp[l]
            sub2 = [[E[j][jp], E[j][kp]], [E[k][jp], E[k][kp]]]
            ip_t[(i, l)] = p_mul(p_mul(p_conj(gamma[i]), gamma[l]), mat_perm_p(sub2))

    # ||v_0||^2 = sum_{i,l} <t_i, t_l> and <t_i, v_0> = sum_l <t_i, t_l>
    v0_sq = {}
    t_v0 = {}
    for i in (1, 2, 3):
        acc = {}
        for l in (1, 2, 3):
            acc = p_add(acc, ip_t[(i, l)])
            v0_sq = p_add(v0_sq, ip_t[(i, l)])
        t_v0[i] = acc

    # Ordinary Hilbert tensor product b_i = u_i otimes (gamma_j u_k + gamma_k u_j) in H otimes H:
    # <b_i, b_l> = E[i][l] * <gamma_j u_k + gamma_k u_j, gamma_{j'} u_{k'} + gamma_{k'} u_{j'}>
    gram_b = {}
    for i in (1, 2, 3):
        j, k = comp[i]
        for l in (1, 2, 3):
            jp, kp = comp[l]
            inner = p_add(
                p_add(
                    p_mul(p_mul(p_conj(gamma[j]), gamma[jp]), E[k][kp]),
                    p_mul(p_mul(p_conj(gamma[j]), gamma[kp]), E[k][jp]),
                ),
                p_add(
                    p_mul(p_mul(p_conj(gamma[k]), gamma[jp]), E[j][kp]),
                    p_mul(p_mul(p_conj(gamma[k]), gamma[kp]), E[j][jp]),
                ),
            )
            gram_b[(i, l)] = p_mul(E[i][l], inner)

    # Check all 16 entries of H = conj(N(E)) identically over Q!
    _check(H[0][0] == v0_sq, "Piece 3a Fock identity H_{00} = ||v_0||^2 mismatch")
    for i in (1, 2, 3):
        _check(H[i][0] == p_scale(t_v0[i], Fraction(-1)), f"Piece 3a Fock identity H_{{{i}0}} mismatch")
        _check(H[0][i] == p_scale(p_conj(t_v0[i]), Fraction(-1)), f"Piece 3a Fock identity H_{{0{i}}} mismatch")
        for l in (1, 2, 3):
            rhs = p_add(
                p_add(NG_bar[i - 1][l - 1], v0_sq if i == l else {}),
                gram_b[(i, l)],
                Fraction(-1),
            )
            _check(H[i][l] == rhs, f"Piece 3a Fock identity H_{{{i},{l}}} mismatch")

    # Concrete explicit vector check in H otimes H and Sym^2(H), including rank-2 quartic cancellation
    def perm_cpx(mat):
        n = len(mat)
        s = 0j
        for p in permutations(range(n)):
            v = 1 + 0j
            for r in range(n):
                v *= mat[r][p[r]]
            s += v
        return s

    def check_concrete_vectors(U, expect_quartic_d=None):
        # Gram E_{ij} = <u_i, u_j> = sum_m conj(U[i][m]) * U[j][m]
        dim = len(U[0])
        E_m = [[sum(U[i][m].conjugate() * U[j][m] for m in range(dim)) for j in range(4)] for i in range(4)]
        pE_m = perm_cpx(E_m)
        F_m = [
            [
                E_m[j][i] * perm_cpx([[E_m[r][c] for c in range(4) if c != i] for r in range(4) if r != j])
                for j in range(4)
            ]
            for i in range(4)
        ]
        H_m = [[((pE_m if i == j else 0j) - F_m[i][j]).conjugate() for j in range(4)] for i in range(4)]
        G_m = [[E_m[i][j] for j in (1, 2, 3)] for i in (1, 2, 3)]
        pG_m = perm_cpx(G_m)
        F3_m = [
            [
                G_m[j][i] * perm_cpx([[G_m[r][c] for c in range(3) if c != i] for r in range(3) if r != j])
                for j in range(3)
            ]
            for i in range(3)
        ]
        NGb = [[((pG_m if i == j else 0j) - F3_m[i][j]).conjugate() for j in range(3)] for i in range(3)]

        # Construct explicit ordinary tensor vectors b_i in C^dim otimes C^dim (length dim^2)
        gam = {i: E_m[0][i] for i in (1, 2, 3)}
        b_vecs = {}
        for i in (1, 2, 3):
            j, k = comp[i]
            w_vec = [gam[j] * U[k][m] + gam[k] * U[j][m] for m in range(dim)]
            b_vecs[i] = [U[i][m1] * w_vec[m2] for m1 in range(dim) for m2 in range(dim)]

        # Construct explicit symmetric Fock vectors t_i in Sym^2(C^dim) with permanent metric:
        # for basis e_a e_b (a <= b), norm^2 = 2 if a == b else 1.
        pairs = [(a, b) for a in range(dim) for b in range(a, dim)]

        def sym_prod(x, y):
            out = []
            for a, b in pairs:
                if a == b:
                    out.append(x[a] * y[a])
                else:
                    out.append(x[a] * y[b] + x[b] * y[a])
            return out

        def sym_ip(s1, s2):
            tot = 0j
            for idx, (a, b) in enumerate(pairs):
                wt = 2.0 if a == b else 1.0
                tot += wt * s1[idx].conjugate() * s2[idx]
            return tot

        t_vecs = {i: [gam[i] * x for x in sym_prod(U[comp[i][0]], U[comp[i][1]])] for i in (1, 2, 3)}
        v0_vec = [sum(t_vecs[i][idx] for i in (1, 2, 3)) for idx in range(len(pairs))]
        v0_n2 = sym_ip(v0_vec, v0_vec)

        _check(abs(H_m[0][0] - v0_n2) <= 1e-13, "Concrete Fock H_{00} mismatch")
        for i in (1, 2, 3):
            _check(abs(H_m[i][0] + sym_ip(t_vecs[i], v0_vec)) <= 1e-13, "Concrete Fock H_{i0} mismatch")
            for l in (1, 2, 3):
                b_ip = sum(b_vecs[i][m].conjugate() * b_vecs[l][m] for m in range(dim * dim))
                rhs = NGb[i - 1][l - 1] + (v0_n2 if i == l else 0j) - b_ip
                _check(abs(H_m[i][l] - rhs) <= 1e-13, "Concrete Fock H_{il} mismatch")
        r0 = sum(abs(gam[i]) ** 2 for i in (1, 2, 3))
        sum_t = sum(sym_ip(t_vecs[i], t_vecs[i]).real for i in (1, 2, 3))
        sum_b = sum(sum(abs(x) ** 2 for x in b_vecs[i]) for i in (1, 2, 3))
        _check(sum_t <= 2.0 * r0 + 1e-13, "Concrete sum ||t_i||^2 <= 2 r_0 violated")
        _check(sum_b <= 4.0 * r0 + 1e-13, "Concrete sum ||b_i||^2 <= 4 r_0 violated")
        if expect_quartic_d is not None:
            _check(abs(H_m[0][0].real - 4.0 * (expect_quartic_d ** 4)) <= 1e-14, "Quartic cancellation H_{00} != 4 d^4")

    # Test 1: Rank-2 quartic-cancellation witness (u_0=e_2, u_3=e_1, u_{1,2}=sqrt(1-d^2)e_1 +/- d e_2)
    d = 0.2
    c = math.sqrt(1.0 - d * d)
    check_concrete_vectors(
        [[0j, 1 + 0j, 0j], [c + 0j, d + 0j, 0j], [c + 0j, -d + 0j, 0j], [1 + 0j, 0j, 0j]],
        expect_quartic_d=d,
    )
    # Test 2: Generic complex rank-3 vector configuration
    rng = random.Random(20261214)
    U_rand = []
    for _ in range(4):
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        U_rand.append([x / nrm for x in v])
    check_concrete_vectors(U_rand)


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


def eval_NG_lam_min(G_m):
    pG = perm_cpx(G_m)
    F3_m = [
        [
            G_m[j][i] * perm_cpx([[G_m[r][c] for c in range(3) if c != i] for r in range(3) if r != j])
            for j in range(3)
        ]
        for i in range(3)
    ]
    N3_m = [[(pG if i == j else 0j) - F3_m[i][j] for j in range(3)] for i in range(3)]
    trM = (N3_m[0][0] + N3_m[1][1] + N3_m[2][2]).real
    detM = 3.0 * (N3_m[0][0] * N3_m[1][1] - N3_m[0][1] * N3_m[1][0]).real
    disc = max(0.0, trM * trM - 4.0 * detM)
    lam_min = 0.5 * (trM - math.sqrt(disc))
    return lam_min, trM, detM


def verify_600_matrix_routing():
    rng = random.Random(20261211)
    counts = {"Piece1_cut22": 0, "Piece2_InteriorA": 0, "Piece3a_Fock": 0, "Piece3b_Krem": 0}
    total = 0
    attempts = 0
    while total < 600 and attempts < 50000:
        attempts += 1
        mode = total % 4
        if mode == 0:
            v0 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            n0 = math.sqrt(sum(abs(x) ** 2 for x in v0))
            v0 = [x / n0 for x in v0]
            sig = rng.uniform(0.3, 1.4)
            U = []
            for _ in range(4):
                v = [v0[k] + sig * complex(rng.gauss(0, 1), rng.gauss(0, 1)) for k in range(3)]
                nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
                U.append([x / nrm for x in v])
        elif mode == 1:
            v1 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(2)]
            n1 = math.sqrt(sum(abs(x) ** 2 for x in v1))
            v1 = [x / n1 for x in v1]
            eps_c = rng.uniform(0.01, 0.4)
            U = []
            u0 = [
                eps_c * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
                eps_c * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
                1.0 + 0j,
            ]
            U.append(u0)
            for _ in range(3):
                v = [
                    v1[0] + 0.7 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
                    v1[1] + 0.7 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
                    0.15 * complex(rng.gauss(0, 1), rng.gauss(0, 1)),
                ]
                U.append(v)
            U = [[x / math.sqrt(sum(abs(y) ** 2 for y in v)) for x in v] for v in U]
        elif mode == 2:
            r1 = rng.uniform(0.2, 0.99)
            u0 = [1.0 + 0j, 0j, 0j]
            u1 = [r1 + 0j, math.sqrt(1 - r1 * r1) + 0j, 0j]
            sc = rng.uniform(0.02, 0.35)
            u2 = [sc * complex(rng.gauss(0, 1), rng.gauss(0, 1)), sc * complex(rng.gauss(0, 1), rng.gauss(0, 1)), 1.0 + 0j]
            u3 = [sc * complex(rng.gauss(0, 1), rng.gauss(0, 1)), sc * complex(rng.gauss(0, 1), rng.gauss(0, 1)), 1.0 + 0j]
            U = [[x / math.sqrt(sum(abs(y) ** 2 for y in v)) for x in v] for v in (u0, u1, u2, u3)]
        else:
            U = []
            for _ in range(4):
                v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)), complex(rng.gauss(0, 1), rng.gauss(0, 1)), 0j]
                nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
                U.append([x / nrm for x in v])

        E = [[sum(U[i][k] * U[j][k].conjugate() for k in range(3)) for j in range(4)] for i in range(4)]
        E2 = [[(2.0 if i == j else 0.0) - E[i][j] for j in range(4)] for i in range(4)]
        E3 = [[(3.0 if i == j else 0.0) - E[i][j] for j in range(4)] for i in range(4)]
        if (-det_cpx(E2).real) <= 1e-8 or det_cpx(E3).real <= 1e-8:
            continue

        total += 1
        cuts = [
            abs(E[0][2]) ** 2 + abs(E[0][3]) ** 2 + abs(E[1][2]) ** 2 + abs(E[1][3]) ** 2,
            abs(E[0][1]) ** 2 + abs(E[0][3]) ** 2 + abs(E[2][1]) ** 2 + abs(E[2][3]) ** 2,
            abs(E[0][1]) ** 2 + abs(E[0][2]) ** 2 + abs(E[3][1]) ** 2 + abs(E[3][2]) ** 2,
        ]
        vdegs = [sum(abs(E[i][j]) ** 2 for j in range(4) if j != i) for i in range(4)]
        if min(cuts) <= 0.20:
            counts["Piece1_cut22"] += 1
        elif min(vdegs) >= 0.20:
            counts["Piece2_InteriorA"] += 1
        else:
            i0 = min(range(4), key=lambda i: vdegs[i])
            rest = [j for j in range(4) if j != i0]
            G = [[E[a][b] for b in rest] for a in rest]
            lamG, trM, detM = eval_NG_lam_min(G)
            if lamG >= 6.0 * vdegs[i0]:
                counts["Piece3a_Fock"] += 1
            else:
                g_rem = 6.0 * vdegs[i0] * trM - detM
                _check(g_rem >= -1e-12, f"Logical bridge violation: lamG={lamG}, r0={vdegs[i0]}, g_rem={g_rem}")
                counts["Piece3b_Krem"] += 1

    _check(total == 600, f"Only generated {total} W_4 matrices")
    return counts


def run_all():
    here = os.path.dirname(os.path.abspath(__file__))
    for fname in (
        "verify_ps4_hwin_master.py",
        "verify_ps4_interiorA_exactQ.py",
        "verify_ps4_Krem_exactQ.py",
    ):
        p = os.path.join(here, fname)
        with open(p, "r", encoding="utf-8") as f:
            tree = ast.parse(f.read())
        n_a = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        _check(n_a == 0, f"{fname} has {n_a} ast.Assert nodes!")

    verify_reduction_trace_identities()
    print("PASS S_3 & S_4 reduction trace identities + algebraic factorizations (exact Q polynomials)")
    verify_piece1_exact_symbolic_and_rationals()
    print("PASS Piece 1 (min c_{ij|kl} <= 1/5): exact Q crossing/quotient identities + rational bounds")
    verify_piece3a_exact_fock_identities()
    print("PASS Piece 3a (lambda_min(N(G)|1^perp) >= 6 r_0): exact Q 16-entry Fock/tensor identities + quartic check")
    res_a = VA.run_all()
    res_k = VK.run_all()
    counts = verify_600_matrix_routing()
    print(f"PASS Finite 4-piece routing diagnostic (600 sampled complex rank-2/3 W_4 matrices): {counts}")
    print(
        f"PASS Self-contained P(S_4) W_4 suite: {res_a['blocks'] + res_k['blocks']} strict Q-LDL^T blocks "
        f"({res_a['pivots'] + res_k['pivots']} positive pivots), 0 Q-identity mismatches"
    )


def main():
    run_all()


if __name__ == "__main__":
    main()
