#!/usr/bin/env python3
"""Exact real-orbit P_3-forest certificates for global absolute monomial dominance of
AGammaL(1,8) (degree 8, order 168, slope 19/25) and AGL(2,3) (degree 9, order 432, slope 23/25).

Pure Python 3 standard library; zero AST Assert nodes; deterministic under -I -B and -O.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial


def check(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def gf8_mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return value


def affine_group(n):
    if n == 8:
        group = set()
        for a in range(1, 8):
            for b in range(8):
                powers = tuple(range(8))
                for _ in range(3):
                    group.add(bytes(gf8_mul(a, t) ^ b for t in powers))
                    powers = tuple(gf8_mul(t, t) for t in powers)
        return sorted(group)
    check(n == 9, "unsupported degree")
    return sorted(
        bytes(
            3 * ((a * x + b * y + u) % 3) + (c * x + d * y + v) % 3
            for x, y in product(range(3), repeat=2)
        )
        for a, b, c, d, u, v in product(range(3), repeat=6)
        if (a * d - b * c) % 3
    )


def inverse(p):
    out = bytearray(len(p))
    for i, j in enumerate(p):
        out[j] = i
    return bytes(out)


def cycle_type(p):
    seen = set()
    parts = []
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = p[j]
                length += 1
            parts.append(length)
    return tuple(sorted(parts, reverse=True))


def partitions(n, limit=None):
    if not n:
        yield ()
        return
    for k in range(min(n, n if limit is None else limit), 0, -1):
        for tail in partitions(n - k, k):
            yield (k,) + tail


def class_size(shape):
    count = factorial(sum(shape))
    for k, m in Counter(shape).items():
        count //= k ** m * factorial(m)
    return count


def conjugate(g, h):
    out = bytearray(len(g))
    for i, j in enumerate(g):
        out[h[i]] = h[j]
    return bytes(out)


EXPECTED = {
    8: {(): 1, (2, 2, 2, 2): 7, (6, 2): 56, (3, 3): 56, (7,): 48},
    9: {
        (): 1, (2, 2, 2): 36, (2, 2, 2, 2): 9, (6, 2): 72,
        (3, 3): 24, (3, 3, 3): 56, (6, 3): 72, (4, 4): 54, (8,): 108,
    },
}

EXPECTED_SUMMARY = {
    8: (158, 26, 44, 578),
    9: (599, 75, 103, 4263),
}


class Action:
    """Real orbit means under affine conjugation and inversion."""

    def __init__(self, n):
        self.n = n
        self.points = tuple(range(n))
        self.identity = bytes(self.points)
        self.group = affine_group(n)
        hist = Counter(tuple(t for t in cycle_type(g) if t > 1) for g in self.group)
        check(hist == EXPECTED[n], ("cycle histogram", n, hist))
        check(
            len(set(self.group)) == len(self.group)
            and all(sorted(h) == list(self.points) for h in self.group),
            "affine maps and group order",
        )
        self.edges = list(combinations(self.points, 2))
        self.edge_id = {e: i for i, e in enumerate(self.edges)}
        self.orbit = {}
        self.shapes = []
        self.by_type = defaultdict(list)
        for pp in permutations(self.points):
            p = bytes(pp)
            if p in self.orbit:
                continue
            rep = len(self.shapes)
            shape = cycle_type(p)
            images = {conjugate(p, h) for h in self.group}
            images.update(inverse(t) for t in tuple(images))
            for t in images:
                self.orbit[t] = rep
            self.shapes.append(shape)
            self.by_type[shape].append((rep, len(images)))
        check(len(self.orbit) == factorial(n), "whole symmetric group")
        for shape in partitions(n):
            check(
                sum(count for _, count in self.by_type[shape]) == class_size(shape),
                ("symmetric class", shape),
            )
        seen = {self.identity}
        self.classes = []
        for g in self.group:
            if g not in seen:
                conjugates = {conjugate(g, h) for h in self.group}
                check(not seen.intersection(conjugates), "disjoint affine classes")
                seen.update(conjugates)
                edges = Counter(
                    self.edge_id[tuple(sorted((i, j)))]
                    for i, j in enumerate(g)
                    if i != j
                )
                self.classes.append((g, len(conjugates), edges))
        check(seen == set(self.group), "all affine elements covered")

    def central(self, poly):
        out = Counter()
        for shape, val in poly.items():
            if val:
                total = class_size(shape)
                for r, count in self.by_type[shape]:
                    out[r] += F(count, total) * val
        return out

    @lru_cache(None)
    def cut_tables(self, cut):
        check(sorted(i for block in cut for i in block) == list(self.points), "partition of all sites")
        tables = {}
        for shapes in product(*(tuple(partitions(len(block))) for block in cut)):
            counts = Counter()
            for maps in product(*(local_maps(block, typ) for block, typ in zip(cut, shapes))):
                p = bytearray(self.points)
                for block, images in zip(cut, maps):
                    for i, j in zip(block, images):
                        p[i] = j
                counts[self.orbit[bytes(p)]] += 1
            den = sum(counts.values())
            tables[shapes] = {r: F(v, den) for r, v in counts.items()}
        return tables

    def block_product(self, cut, polys):
        check(len(cut) == len(polys), "number of cut factors")
        out = Counter()
        tables = self.cut_tables(cut)
        for shapes in product(*(p.keys() for p in polys)):
            value = multiply(p[s] for p, s in zip(polys, shapes))
            if value:
                add_scaled(out, tables[shapes], value)
        return out


@lru_cache(None)
def local_maps(block, shape):
    return tuple(
        tuple(block[j] for j in p)
        for p in permutations(range(len(block)))
        if cycle_type(p) == shape
    )


def multiply(values):
    value = 1
    for number in values:
        value *= number
    return value


def add_scaled(out, poly, scale):
    for k, val in poly.items():
        if val:
            out[k] += scale * val


def difference(p, q):
    out = Counter(p)
    out.subtract(q)
    return {k: v for k, v in out.items() if v}


def disjoint(p, q):
    out = Counter()
    for s, v in p.items():
        for t, w in q.items():
            out[tuple(sorted(s + t, reverse=True))] += v * w
    return {k: v for k, v in out.items() if v}


def one(n):
    return {(1,) * n: 1}


def permanent(n):
    return {s: class_size(s) for s in partitions(n)}


def determinant(n):
    return {s: (-1) ** (n - len(s)) * class_size(s) for s in partitions(n)}


def matching(n, k):
    check(0 <= 2 * k <= n, "matching size")
    return {(2,) * k + (1,) * (n - 2 * k): 1}


@lru_cache(None)
def spectral_atoms(d):
    degrees = (0,) + tuple(range(2, d + 1))
    matrix = [
        [F(comb(k, j), comb(d, j)) * F(d, k) ** j if j <= k else F(0) for j in degrees]
        for k in range(1, d + 1)
    ]
    inverse_rows = [row[:] + [F(i == j) for j in range(d)] for i, row in enumerate(matrix)]
    for i in range(d):
        pivot = inverse_rows[i][i]
        check(pivot != 0, "spectral interpolation pivot")
        inverse_rows[i] = [v / pivot for v in inverse_rows[i]]
        for k in range(d):
            if k != i and inverse_rows[k][i]:
                a = inverse_rows[k][i]
                inverse_rows[k] = [v - a * w for v, w in zip(inverse_rows[k], inverse_rows[i])]
    out = []
    for r in range(d):
        coeff = [row[d + r] for row in inverse_rows]
        check(
            all(sum(v * w for v, w in zip(row, coeff)) == (i == r) for i, row in enumerate(matrix)),
            "trace-simplex endpoint values",
        )
        poly = Counter()
        for j, v in zip(degrees, coeff):
            add_scaled(poly, disjoint(determinant(j), one(d - j)), v)
        out.append({k: v for k, v in poly.items() if v})
    return tuple(out)


@lru_cache(None)
def factor(tag):
    code, args = tag[0], tag[1:]
    if code == "*":
        return disjoint(factor(args[0]), factor(args[1]))
    d = args[0]
    if code == "I":
        return one(d)
    if code == "P":
        return permanent(d)
    if code == "D":
        return determinant(d)
    if code == "M":
        return matching(d, args[1])
    if code == "S":
        check(1 <= args[1] <= d, "spectral index")
        return spectral_atoms(d)[args[1] - 1]
    if code in ("L", "F"):
        k = args[1]
        check(1 <= k < d, "two-block size")
        if code == "L":
            return difference(permanent(d), disjoint(permanent(k), permanent(d - k)))
        return difference(disjoint(determinant(k), determinant(d - k)), determinant(d))
    raise RuntimeError(("unknown factor", tag))


def forest_upper(action, edge_ids):
    check(edge_ids and len(set(edge_ids)) == len(edge_ids), "nonempty simple forest")
    neighbors = defaultdict(list)
    for e in edge_ids:
        i, j = action.edges[e]
        neighbors[i].append(j)
        neighbors[j].append(i)
    check(max(map(len, neighbors.values())) <= 2, "maximum degree of a routed forest")
    check(
        all(min(len(neighbors[i]), len(neighbors[j])) == 1 for i, j in (action.edges[e] for e in edge_ids)),
        "routed components must be K_2 or P_3",
    )
    choices = []
    for e in edge_ids:
        i, j = action.edges[e]
        if len(neighbors[i]) == len(neighbors[j]) == 1:
            choices.append(((i, j),))
    for v, ends in neighbors.items():
        if len(ends) == 2:
            a, b = ends
            choices.append(((a, v), (v, b), (a, v, b), (b, v, a)))
    counts = Counter()
    for cycs in product(*choices):
        p = bytearray(action.points)
        for cyc in cycs:
            for i, j in zip(cyc, cyc[1:] + cyc[:1]):
                p[i] = j
        counts[action.orbit[bytes(p)]] += 1
    den = sum(counts.values())
    return {r: F(v, den) for r, v in counts.items()}


DEN = 10 ** 10
CERTIFICATES = {
    8: (
        7562072006,
        """
        @ *
        657542827 F8.4
        455475927 I1*L7.1
        3343591050 L8.2
        2497929747 L8.3
        1565754929 M2.1*D3*S3.2
        4839814701 M2.1*F6.2
        2764205978 M2.1*S6.4
        7954017869 S3.1*S5.4
        471364869509 S8.1
        18745664083 S8.2
        2319677279 S8.4
        1680847312 S8.5
        785551397 S8.6
        @ 0123/4567
        2364052444 F4.2/F4.2
        319558833384 M4.2/S4.1
        25947970660 S4.1/I1*D3
        13372713621 S4.1/S4.3
        1706144687 S4.2/F4.2
        1442768732 S4.2/S4.3
        396458701 S4.3/D2*M2.1
        1791335785 cut
        @ 0124/3567
        8079555344 D4/F4.2
        21230998612 D4/S4.2
        7764761644 M4.2/S4.3
        167274339675 S4.1/S4.1
        277057697544 S4.1/S4.2
        """,
        """
        01456723 28 6=11904625 7=7192697 10=2420292 24=26290019 26=2192367 37=23709981 43=19097322 54=7192697
        01672345 28 13=1 50=1
        02463175 24 11=1 38=1 76=1 97=1
        03657412 24 1=1 2=1 4=1 8=1 11=32025379 16=1 21=17974621 32=1 64=1 70=17974621 84=14050759 88=17974621
        10325476 7 7=3926 15=2757
        10547632 28 11=1731 13=1346 30=1346 50=2692 69=1346 73=1346 106=1346 116=3077
        10763254 28 13=8166581 19=8166581 30=21995785 51=11671053 77=11671053 97=21995785 106=8166581 116=8166581
        """,
    ),
    9: (
        9149031453,
        """
        @ *
        1223562525 D2*S7.4
        251968575 D2*S7.5
        643268006 F4.2*S5.4
        175512712 I1*L8.3
        2710185626 L9.3
        455246880 M2.1*L7.1
        14294056556 M2.1*S3.1*D4
        579025563247 M2.1*S7.1
        137374714920 M2.1*S7.2
        220563646 M2.1*S7.6
        219300663 P2*L7.1
        67998878 S3.2*S6.4
        1116384815 S4.2*S5.4
        358530284466 S9.1
        48462730583 S9.2
        42380238 S9.4
        1851143 S9.7
        @ 012/345/678
        21997137328 D3/D3/L3.1
        978207948 D3/D3/S3.2
        16070224171 D3/S3.2/L3.1
        4073487502 P3/D3/S3.2
        227656853471 S3.1/S3.1/S3.1
        2802175281 cut
        @ 012/346/578
        78247668206 D3/S3.1/S3.1
        8175342836 S3.1/S3.1/S3.2
        @ 01234/5678
        56797526419 D2*D3/M4.2
        1005847475 D5/S4.1
        36195716 F5.2/D4
        6806166531 I1*D4/M4.2
        13477776016 M2.1*D3/S4.3
        43908344268 M2.1*S3.1/D4
        390984164814 M2.1*S3.1/S4.1
        46456709 S5.4/D2*D2
        185150280 S5.4/F4.2
        8171647148 S5.4/M4.2
        287688042 S5.4/S4.2
        1757642283 cut
        @ 012345/678
        3280629412 I1*D5/S3.1
        16074178818 I1*I1*D4/M3.1
        3654772700 I1*I1*D4/S3.2
        618799022 I1*S5.4/S3.2
        207860747 L6.1/L3.1
        156968736 L6.1/S3.2
        10814552989 M2.1*D4/S3.1
        20469515790 M2.1*S4.1/D3
        947391097 M2.1*S4.3/D3
        20637548377 M6.3/S3.1
        2264883535 P2*D4/S3.2
        333432412922 S3.1*S3.1/S3.1
        67013725063 S6.1/M3.1
        140704043345 S6.1/S3.1
        19350576547 S6.2/S3.1
        161374689 S6.4/S3.2
        60895165 S6.5/L3.1
        75004463 cut
        @ 012346/578
        392700870 D6/S3.1
        931588873 F6.3/D3
        61956524453 S3.1*S3.1/S3.2
        699442923 S6.4/I1*D2
        @ 01236/4578
        177107349 L5.1/S4.3
        258329299898 M2.1*D3/S4.1
        50512768588 M2.1*S3.1/M4.2
        247134140369 S5.1/M4.2
        499685574012 S5.1/S4.1
        23354836016 S5.1/S4.2
        6261438506 S5.2/M4.2
        118447701 S5.3/D4
        4463521780 S5.3/S4.1
        5034060792 S5.4/M4.2
        1813529498 cut
        @ 013/247/568
        50765860739 M3.1/S3.1/S3.1
        664512263410 S3.1/S3.1/S3.1
        @ 013/268/457
        36973227519 D3/L3.1/S3.1
        8308402530 D3/S3.2/L3.1
        1606155986 D3/S3.2/S3.2
        """,
        """
        012453867 24 21=1 42=1
        012678345 36 3=11873 7=3030
        021687354 9 3=13255 7=6018
        021768543 72 1=2 2=1 4=1 8=1 16=1 21=8011972 32=1 35=3603164 43=30372891 47=8011972 64=1 67=8011972 85=22360919 93=11615137 113=8011972
        036258147 54 51=3532 54=2086 89=2086 165=1043 170=1043 195=1043 204=4575
        036471825 54 1=1 2=1 4=1 8=1 16=1 32=1 52=4192707 64=1 69=18894 77=43102064 82=4906873 92=543836 116=1428332 128=1 150=714166 153=714166 163=6164876 170=5639933 178=32574151
        036714582 54 1=1 2=1 4=1 8=1 16=1 32=1 60=25000000 64=1 82=25000000 105=22444975 128=1 133=19889949 137=2555025 165=2555025 197=2555025
        120453786 8 164=1 274=1
        120678534 72 1=1 2=1 4=1 8=1 16=1 32=1 44=2399181 51=2364309 64=1 67=3076326 102=6162787 128=1 146=10926276 225=177116 234=24894006 256=1 284=20307633 325=13290584 348=2399181 433=10745782 434=2576297 436=680524
        138057246 48 1=1 2=1 4=1 8=1 16=1 32=1 44=9956186 45=5087627 49=9956186 64=1 128=1 148=6677040 178=25000000 256=1 323=25000000 385=9956186 404=8366774
        """,
    ),
}


def lines(table):
    return tuple(s.strip() for s in table.splitlines() if s.strip())


@lru_cache(None)
def local_factor(word):
    factors = []
    for token in word.split("*"):
        tag = (token[0],) + tuple(map(int, token[1:].split(".")))
        factors.append(factor(tag))
    result = {(): 1}
    for p in factors:
        result = disjoint(result, p)
    return result


def lower_table(action, table):
    out = Counter()
    cut = None
    terms = 0
    for s in lines(table):
        if s.startswith("@ "):
            code = s[2:]
            cut = () if code == "*" else tuple(tuple(map(int, b)) for b in code.split("/"))
            continue
        check(cut is not None, "missing scope for lower term")
        weight, word = s.split()
        weight = F(int(weight), DEN)
        check(weight > 0, "positive lower multiplier")
        if not cut:
            p = local_factor(word)
            check(all(sum(shape) == action.n for shape in p), "central degree")
            term = action.central(p)
        elif word == "cut":
            term = difference(
                action.central(permanent(action.n)),
                action.block_product(cut, [permanent(len(b)) for b in cut]),
            )
        else:
            polys = [local_factor(x) for x in word.split("/")]
            check(
                len(cut) == len(polys)
                and all(all(sum(shape) == len(block) for shape in p) for block, p in zip(cut, polys)),
                "local degrees",
            )
            term = action.block_product(cut, polys)
        add_scaled(out, term, weight)
        terms += 1
    return out, terms


def upper_table(action, table):
    out = Counter()
    rows = lines(table)
    check(len(rows) == len(action.classes), "affine conjugacy class count")
    forests = 0
    for row, (g, count, directed) in zip(rows, action.classes):
        word, class_count, *entries = row.split()
        check(bytes(map(int, word)) == g and int(class_count) == count, "class representative and size")
        edge_ids = sorted(directed)
        total = 0
        incidence = Counter()
        poly = Counter()
        masks = set()
        for piece in entries:
            mask, multiplicity = map(int, piece.split("="))
            check(0 < mask < 1 << len(edge_ids) and mask not in masks and multiplicity > 0, "forest mask/mass")
            masks.add(mask)
            selected = [e for j, e in enumerate(edge_ids) if mask & (1 << j)]
            add_scaled(poly, forest_upper(action, selected), multiplicity)
            for e in selected:
                incidence[e] += multiplicity
            total += multiplicity
        check(
            total > 0 and all(2 * incidence[e] <= d * total for e, d in directed.items()),
            ("weighted AM-GM marginals", word),
        )
        add_scaled(out, poly, F(count, total))
        forests += len(masks)
    return out, forests


def certify(n):
    action = Action(n)
    numerator, lower, upper = CERTIFICATES[n]
    w = F(numerator, DEN)
    minorants, number_lower = lower_table(action, lower)
    majorant, number_upper = upper_table(action, upper)
    residual = action.central(difference(permanent(n), one(n)))
    residual = Counter({k: w * v for k, v in residual.items()})
    residual.subtract(majorant)
    residual.subtract(minorants)
    identity = action.orbit[action.identity]
    check(residual[identity] == 0, "zero constant residual")
    debit = sum(
        (max(F(0), -v) if max(action.shapes[k]) <= 2 else abs(v))
        for k, v in residual.items()
        if k != identity
    )
    slope = {8: F(19, 25), 9: F(23, 25)}[n]
    check(w + debit <= slope < 1, ("absolute dominance slope", n, w, debit))
    scale = 10 ** 8
    ceiling = -((-debit.numerator * scale) // debit.denominator)
    summary = (len(action.shapes), number_lower, number_upper, ceiling)
    check(summary == EXPECTED_SUMMARY[n], ("certificate summary mismatch", n, summary, EXPECTED_SUMMARY[n]))
    print(
        f"PASS degree {n} (order {len(action.group)}): real_orbits={len(action.shapes)}, "
        f"lower_terms={number_lower}, forests={number_upper}, debit<={ceiling}/{scale}, slope={slope}"
    )
    return summary


def run_all():
    for n in (8, 9):
        certify(n)


def main():
    run_all()
    print("100% PASS [verify_affine8_affine9]")


if __name__ == "__main__":
    main()
