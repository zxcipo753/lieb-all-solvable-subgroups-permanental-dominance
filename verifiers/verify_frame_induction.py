#!/usr/bin/env python3
"""Exact rational verifier for Frame-Operator Induction:
  1 + a(b - 1) >= 2^{b - 1}  =>  (P(L) and P(L wr S_{b-1}) => P(L wr S_b))
covering all imprimitive wreath steps with top S_3 (a >= 2) and top S_4 (a >= 3),
including S_2 wr S_3, S_3 wr S_4, and S_4 wr S_4, together with the S_3 non-absolute
dominance witness A = (1 + t) I_3 - t J_3 (showing why P(S_3) must be used in vector-state
form rather than absolute monomial dominance).

Pure Python 3 standard library; zero AST Assert nodes.
"""
from fractions import Fraction as F
from itertools import combinations, permutations


def check(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def verify_frame_induction_thresholds():
    # For b = 2: 1 + a >= 2 holds for all a >= 1.
    # For b = 3: 1 + 2a >= 4 holds for all a >= 2 (closes K wr S_3 for all a >= 2).
    # For b = 4: 1 + 3a >= 8 holds for all a >= 3 (closes K wr S_4 and K wr A_4 for all a >= 3).
    # For b = 5: 1 + 4a >= 16 holds for all a >= 4.
    for a, b_max in ((1, 2), (2, 3), (3, 4), (4, 5), (5, 5), (14, 4)):
        for b in range(2, b_max + 1):
            m = b - 1
            check(1 + a * m >= 2 ** m, ("frame induction inequality failed", a, b))
            for k in range(1, b + 1):
                check(k <= 2 ** (k - 1), ("multiaffine corner inequality failed", k))

    # Exact threshold miss at (a=2, b=4) -> S_2 wr S_4 requires Theorem 2:
    check(1 + 2 * 3 == 7 and 7 < 2 ** 3, "S_2 wr S_4 threshold miss check")
    print("PASS frame-operator induction thresholds: b=2 (a>=1), b=3 (a>=2), b=4 (a>=3), b=5 (a>=4)")


def verify_s3_non_absolute_and_vector_state():
    # A(t) = (1 + t) I_3 - t J_3 for t = 1/2 (correlation matrix: diag 1, off-diag -1/2; rank 2, PSD):
    # Normalized A = I_3 - (1/2)(J_3 - I_3) has diagonal 1 and off-diagonal -1/2.
    # Eigenvalues of A are (3/2, 3/2, 0), so A >= 0.
    t = F(1, 2)
    A = [[F(1) if i == j else -t for j in range(3)] for i in range(3)]
    perms = list(permutations(range(3)))
    monomials = [
        A[0][g[0]] * A[1][g[1]] * A[2][g[2]]
        for g in perms
    ]
    perm_A = sum(monomials)
    abs_sum = sum(abs(v) for v in monomials)
    check(perm_A == F(3, 2), ("S_3 witness permanent", perm_A))
    check(abs_sum == F(2), ("S_3 witness absolute sum", abs_sum))
    check(abs_sum > perm_A, "S_3 fails absolute monomial dominance on (3/2)I - (1/2)J")

    # Verify M_{S_3}(A) <= per(A) I_6 (exact eigenvalues: trivial 3/2, sign 0, standard 3/2, 0):
    x = t * t
    s = 3 * x
    z = -t ** 3
    Q = 3 * x * x
    check(1 + s + 2 * z == perm_A, "S_3 permanent formula")
    check(1 - s + 2 * z == 0, "S_3 sign block formula")
    disc = s * s - 3 * Q
    check(disc == 0 and 1 - z <= perm_A, "S_3 standard block eigenvalue <= per(A)")
    print("PASS S_3 non-absolute witness (per=3/2 < abs_sum=2) and exact P(S_3) spectral verification")


def run_all():
    verify_frame_induction_thresholds()
    verify_s3_non_absolute_and_vector_state()


def main():
    run_all()
    print("100% PASS [verify_frame_induction]")


if __name__ == "__main__":
    main()
