#!/usr/bin/env python3
"""Exact rational interval certificates for the three large residual actions:
  1. G(16,10) = (S_4 x S_4) rtimes C_2 in product action on 16 grid points (17 leaves),
  2. S_2 wr AGammaL(1,8) on 16 points (9 leaves),
  3. S_2 wr AGL(2,3) on 18 points (43 leaves),
together with the rank-two plane projection constants (2 <= k <= 9), small-endpoint
concavity checks on [1, 9/8], and exact Gaussian-integer corank-one examples (n I - J).

Pure Python 3 standard library; zero AST Assert nodes; zero dependence on Lavi Theorem 3.1.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial


def check(condition, label):
    if not condition:
        raise RuntimeError(str(label))


def gf8_mul(x, y):
    value = 0
    while y:
        if y & 1:
            value ^= x
        x <<= 1
        if x & 8:
            x ^= 11
        y >>= 1
    return value


@lru_cache(None)
def primitive(n):
    if n == 4:
        return tuple(permutations(range(4)))
    if n == 8:
        group = set()
        for a, b in product(range(1, 8), range(8)):
            v = tuple(range(8))
            for _ in range(3):
                group.add(tuple(gf8_mul(a, x) ^ b for x in v))
                v = tuple(gf8_mul(x, x) for x in v)
        return tuple(sorted(group))
    if n == 9:
        points = tuple(product(range(3), repeat=2))
        return tuple(
            sorted(
                tuple(
                    3 * ((a * x + b * y + h) % 3) + (c * x + d * y + k) % 3
                    for x, y in points
                )
                for a, b, c, d, h, k in product(range(3), repeat=6)
                if (a * d - b * c) % 3
            )
        )
    if n == 16:
        sy = tuple(permutations(range(4)))
        return tuple(
            sorted(
                tuple(
                    4 * p[y] + q[x] if flip else 4 * p[x] + q[y]
                    for x, y in product(range(4), repeat=2)
                )
                for p, q, flip in product(sy, sy, range(2))
            )
        )
    raise ValueError(n)


def cycle_type(g):
    parts = []
    seen = set()
    for i in range(len(g)):
        if i in seen:
            continue
        length = 0
        while i not in seen:
            seen.add(i)
            length += 1
            i = g[i]
        if length > 1:
            parts.append(length)
    return tuple(sorted(parts))


@lru_cache(None)
def route_classes(n):
    grouped = {}
    for g in primitive(n):
        parts = cycle_type(g)
        if parts:
            count, routes = grouped.setdefault(parts, [0, Counter()])
            grouped[parts][0] = count + 1
            if g[0]:
                routes[g.index(0), g[0]] += 1
    result = []
    for parts, (count, routes) in sorted(grouped.items()):
        diag = max((v for (i, j), v in routes.items() if i == j), default=0)
        off = max((v for (i, j), v in routes.items() if i != j), default=0)
        opposite = off
        if n == 9:
            diag, opposite, off = routes[1, 1], routes[1, 2], routes[1, 3]
            for i, j in product(range(1, n), repeat=2):
                neg_i = 3 * ((-int(i // 3)) % 3) + ((-i) % 3)
                expected = diag if i == j else opposite if j == neg_i else off
                check(routes[i, j] == expected, "affine-plane opposite-line route symmetry")
        result.append((parts, count, diag, opposite, off))
    return tuple(result)


GRID = 1 << 24
EXP_UP = F(27183, 10000)


@lru_cache(maxsize=60000)
def pow_bound(x, exponent, upper):
    """Exact directed rational power enclosure; only integer powers decide rounding."""
    x, exponent = F(x), F(exponent)
    num, den = exponent.numerator, exponent.denominator
    if den == 1:
        return x ** num
    if x == 0 or x == 1:
        return x
    N = (x.numerator ** num) * (GRID ** den)
    D = x.denominator ** num
    a = int(GRID * float(x) ** float(exponent))
    while a ** den * D > N:
        a -= 1
    while (a + 1) ** den * D <= N:
        a += 1
    return F(a + int(upper and a ** den * D != N), GRID)


@lru_cache(None)
def star_const(a, k):
    if a == 1:
        return F(factorial(k))
    check(a == 2, "pair cell projection constant")
    if k == 1:
        return F(1)
    return F(factorial(2 * k + 1)) / EXP_UP ** (2 * k)


def local_factors(a, z):
    """Monotone lower bounds for a pair, 3-cycle, and 3-vertex path."""
    if a == 1:
        return 1 + z, max(1 + 2 * z, 6 * z), 1 + 2 * z - z * z + max(0, 3 * z - 1) ** 2
    pair = 1 + 2 * z
    triangle = path = max(pair, 12 * z * z)
    for k in (F(5, 4), F(3, 2), F(2), F(3), F(4), F(6)):
        theta = 4 / (k * (k + 2))
        W, U, V = 2 * (1 - theta), theta * k, theta * k * k
        triangle = max(triangle, 1 + (W + 2 * U) * z + V * z * z)
        path = max(path, 1 + (W + U) * z, 1 + 2 * U * z + V * z * z)
    return pair, triangle, path


@lru_cache(None)
def factor_grid(a):
    return tuple(local_factors(a, F(i, 256)) for i in range(256))


@lru_cache(None)
def cycle_constants(a, length):
    values = factor_grid(a)
    patterns = []
    if length <= 3:
        which = length - 2
        patterns.append([v[which] for v in values])
    else:
        for q in range(length // 3 + 1):
            p = (length - 3 * q) // 2
            patterns.append([v[2] ** q * v[0] ** p for v in values])
    result = []
    for slope in range(1, 25):
        powers = F(length * slope, 16)
        best = F(1)
        for low in patterns:
            approx = min(float(y) / ((j + 1) / 256) ** float(powers) for j, y in enumerate(low))
            C = F(int(approx * 4096) - 1, 4096)
            if C <= best:
                continue
            r, s = powers.numerator, powers.denominator
            for j, y in enumerate(low):
                lhs = (y.numerator * C.denominator) ** s * 256 ** r
                rhs = (y.denominator * C.numerator) ** s * (j + 1) ** r
                check(lhs >= rhs, "cycle factor lower enclosure")
            best = C
        result.append(best)
    return tuple(result)


def product_numbers(values):
    v = 1
    for x in values:
        v *= x
    return v


@lru_cache(None)
def class_constants(a, parts):
    profiles = [cycle_constants(a, l) for l in parts]
    return tuple(product_numbers(values) for values in zip(*profiles))


def natural_bound(a, parts, U):
    support = sum(parts)
    choices = [F(1)]
    if a == 1:
        z = pow_bound(U, F(2, support), True) - 1
        choices.append(pow_bound(z, F(support, 2), True))
    for p, C in enumerate(class_constants(a, parts), 1):
        if U < C:
            choices.append(pow_bound(U / C, F(8, p), True))
    return min(choices)


def row_bound(n, a, entry, U, condition=False):
    parts, count, d, v, o = entry
    support = sum(parts)
    N = natural_bound(a, parts, U)
    cap = count * N
    if not N:
        return F(0)

    def routed(t):
        prev = F(1)
        h = []
        for j in range(1, n):
            L = support - 2 * (j + 1)
            comp = F(1)
            if L > 0 and t:
                z = pow_bound(t, F(2, L), False)
                comp = pow_bound(1 + a * z, F(L, 2 if a == 1 else 3), False)
            nxt = min(prev, U / (star_const(a, j + 1) * comp))
            h.append(nxt / prev)
            prev = nxt
        h.sort(reverse=True)
        answers = []
        for beta in (F(1, 4), F(1, 2), F(3, 4), F(1)):
            b = [pow_bound(x, beta * support / 4, True) for x in h]
            diag = sum(x * x for x in b)
            pairs = 0
            for i, j in combinations(range(len(b)), 2):
                m = o
                if n == 9:
                    opposite = (i // 2 == j // 2) if v >= o else (i + j == len(b) - 1)
                    if opposite:
                        m = v
                pairs += 2 * m * b[i] * b[j]
            answers.append(F(n, support) * (d * diag + pairs) * pow_bound(N, 1 - beta, True))
        return min(answers)

    unconditioned = min(cap, routed(F(0)))
    if not condition or not unconditioned:
        return unconditioned
    proposals = (0.70, 0.82, 0.91, 0.96) if a == 1 else (0.91,)
    candidates = [unconditioned]
    for portion in proposals:
        t = F(int(float(unconditioned / count) * GRID * portion), GRID)
        candidates.append(max(count * t, routed(t)))
    return min(candidates)


def small_endpoint(n, a):
    delta = F(1, 8)
    gain = sum(
        count * pow_bound(F(3) * delta / (a * sum(parts)), F(sum(parts), 2), True)
        for parts, count, d, v, o in route_classes(n)
    )
    check(gain <= delta, ("small permanent endpoint [1, 9/8] failed", n, a, gain))


def interval_cover(n, a, lo, hi, condition=False):
    rows = route_classes(n)

    @lru_cache(None)
    def total(U):
        return sum(row_bound(n, a, row, U, condition) for row in rows)

    def visit(l, u, depth):
        val = total(u)
        if val <= l - 1:
            return 1
        check(depth < 22, ("uncovered interval", n, a, float(l), float(u), float(val / (u - 1))))
        mid = (l + u) / 2
        return visit(l, mid, depth + 1) + visit(mid, u, depth + 1)

    return visit(F(lo), F(hi), 0)


def check_stars_and_groups():
    partial = sum(F(1, factorial(j)) for j in range(10))
    check(partial + F(11, 10 * factorial(10)) < EXP_UP, "e < 27183/10000")
    for k in range(2, 10):
        c = F(k, k + 1)
        check((1 - c * c) * (1 + c * c) ** k >= 1, ("unclipped Jacobian bound", k))
        m = 2 * k
        check(2 ** (k + 2) * (m + 1) ** (m + 1) >= (m + 2) ** (m + 2), ("clipped Jacobian bound", k))
    check(star_const(2, 3) > 12, "three-pair plane constant > 12")
    for n in (8, 9, 16):
        G = primitive(n)
        check(len(G) == {8: 168, 9: 432, 16: 1152}[n] and len(set(G)) == len(G), ("group order", n))
        check(all(sorted(g) == list(range(n)) for g in G), ("permutations", n))
        check({g[0] for g in G} == set(range(n)), ("transitivity", n))
        check(sum(1 for g in G if g == tuple(range(n))) == 1, ("identity", n))
    print("PASS group actions (orders 168, 432, 1152) and rank-2 plane projection constants (2 <= k <= 9)")


def exact_corank_one_examples():
    for a, b in ((1, 8), (1, 9), (1, 16), (2, 3), (2, 4), (3, 4), (4, 4), (2, 8), (2, 9)):
        n = a * b
        G = tuple(permutations(range(b))) if b <= 4 else primitive(b)
        permanent = sum(comb(n, j) * n ** (n - j) * (-1) ** j * factorial(j) for j in range(n + 1))
        cell_abs = sum(comb(a, j) * (n - 2) ** (a - j) * factorial(j) for j in range(a + 1))
        abs_sum = 0
        for g in G:
            s = sum(i != j for i, j in enumerate(g))
            abs_sum += factorial(a) ** s * cell_abs ** (b - s)
        check(abs_sum <= permanent, ("exact corank-one nI-J check", a, b))
    print("PASS 9 exact corank-one (nI - J) permanent dominance checks")


def run_all():
    check_stars_and_groups()
    expected = [
        (16, 1, F(9, 8), 1152, False, 17, "G(16,10) product grid"),
        (8, 2, F(9, 8), 168, False, 9, "S_2 wr AGammaL(1,8)"),
        (9, 2, F(9, 8), 432, True, 43, "S_2 wr AGL(2,3)"),
    ]
    for n, a, lower, upper, conditional, exp_leaves, label in expected:
        small_endpoint(n, a)
        leaves = interval_cover(n, a, lower, upper, conditional)
        check(leaves == exp_leaves, ("leaf count mismatch", label, leaves, exp_leaves))
        print(f"PASS {label}: [1, 9/8] endpoint + [{lower}, {upper}] certified in {leaves} rational leaves")
    exact_corank_one_examples()


def main():
    run_all()
    print("100% PASS [verify_grid_and_wreath_intervals]")


if __name__ == "__main__":
    main()
