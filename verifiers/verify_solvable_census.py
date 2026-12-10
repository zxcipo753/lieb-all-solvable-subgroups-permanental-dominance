#!/usr/bin/env python3
"""Exact solvable primitive census (< 512), improved triangle transfer, rational block
covers (including the 1024-vertex Boolean cube), 12 primitive row-routing interval
certificates, and order-four tetrahedral/Gaussian-integer Fourier checks.

Pure Python 3 standard library; zero AST Assert nodes; deterministic under -I -B and -O.
Optional flags:
  --catalog PATH       Verify embedded generators against pinned GAP PrimGrp gps1.g/gps2.g.
  --lavi-archive ZIP   Verify Lavi's Zenodo supplement (DOI 10.5281/zenodo.22976216).
"""
import argparse
import base64
import hashlib
import json
import math
import random
import re
import zipfile
import zlib
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path


def check(condition, message):
    if not condition:
        raise RuntimeError(str(message))


# Row-major matrices over the prime field, acting on row vectors; GAP PrimGrp
# commit af1283e6d9d733061db10e2045b79b59f3183c50, data/gps1.g and data/gps2.g.
# Only classes whose order exceeds the affine motion bound 2^{m_min} need cycle enumeration.
MATRIX_ROWS = {
    8: [
        (1, 56, "010001110"),
        (2, 168, "010001110,100001011"),
    ],
    9: [
        (1, 36, "0120"),
        (2, 72, "0120,1002"),
        (3, 72, "0120,2221"),
        (4, 72, "0111"),
        (5, 144, "1012,0111"),
        (6, 216, "0120,1011"),
        (7, 432, "0111,1011"),
    ],
    16: [
        (1, 80, "0100001000011111"),
        (2, 160, "0100001011111000,1000000111110100"),
        (3, 240, "0100001000011001"),
        (4, 288, "0100110000010011,0010000110100101,1000010010100101"),
        (5, 320, "0100001000011111,1000001011110100"),
        (6, 480, "1000001001001111,0100000101101010"),
        (7, 576, "0100110000010011,0010000110100101,1000010010100101,1000110000100011"),
        (8, 576, "0100110000010011,0010000110100101,1000001011000011"),
        (9, 960, "0100001000011001,1000001010011111"),
        (10, 1152, "0100110000010011,0010000110100101,1000010010100101,1000001001000001"),
    ],
    25: [
        (2, 150, "0144,1044"),
        (3, 150, "0144,4004"),
        (4, 200, "0140,0220"),
        (5, 200, "0140,1004"),
        (6, 200, "0130"),
        (7, 300, "0144,4004,1044"),
        (8, 300, "0144,0330"),
        (9, 300, "0144,3003"),
        (10, 400, "1004,0130"),
        (11, 400, "0110,1004,3003"),
        (12, 600, "0144,4231"),
        (13, 600, "0144,1044,3003"),
        (14, 600, "0144,2413"),
        (15, 600, "0144,0224"),
        (16, 800, "0130,1002"),
        (17, 1200, "0144,1044,2413"),
        (18, 1200, "0144,0224,2002"),
        (19, 2400, "0144,0224,1324"),
    ],
    27: [
        (1, 324, "100001222,010100222"),
        (2, 351, "010001122"),
        (3, 648, "100001222,010100222,020200002"),
        (4, 648, "010001100,100020002,100020001"),
        (5, 648, "100001222,010001222"),
        (6, 702, "010001122,200020002"),
        (7, 1053, "010001122,100101022"),
        (8, 1296, "100221020,010221200,001112100"),
        (9, 2106, "010001122,200211120"),
    ],
    32: [
        (1, 992, "0100000100000100000110100"),
        (2, 4960, "0100000100000010001111011,1000000010010001010100011"),
    ],
    64: [
        (39, 82944, "010000001000000100000010000001100000,100000001000000010000100000001010010"),
        (40, 82944, "010000110000000100001100000001000011,100000001000000010001100111101010110"),
    ],
    81: [
        (108, 373248, "1000001000012222,0100001021012100"),
    ],
}

FIELD = {
    4: (2, 2), 8: (2, 3), 9: (3, 2), 16: (2, 4), 25: (5, 2), 27: (3, 3),
    32: (2, 5), 49: (7, 2), 64: (2, 6), 81: (3, 4), 128: (2, 7), 256: (2, 8),
}
CATALOG_ORDERS = {
    4: (2, 24), 8: (2, 168), 9: (7, 432), 16: (10, 1152), 25: (19, 2400),
    27: (9, 2106), 32: (2, 4960), 49: (29, 7056), 64: (40, 82944),
    81: (108, 373248), 128: (2, 113792), 256: (129, 7962624),
}
GPS1_SHA256 = "4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
GPS2_SHA256 = "08cbce3b7486287446b027732c2729acd96b332e68304c4a6c915dbcd7edd240"


def stream_digest(stream):
    digest = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        digest.update(chunk)
    return digest.hexdigest()


def check_lavi_archive(path):
    with path.open("rb") as archive_file:
        check(
            stream_digest(archive_file)
            == "8e85c86caeac2b99d001789763d9ee63d5bcaf47ff469f730a4d97e65cae2947",
            "Lavi archive SHA-256 mismatch",
        )
    with zipfile.ZipFile(path) as archive:
        manifest = "supplement/SHA256SUMS"
        files = {entry.filename for entry in archive.infolist() if not entry.is_dir()}
        seen = set()
        for line in archive.read(manifest).decode().splitlines():
            digest, relative = line.split("  ", 1)
            name = "supplement/" + relative
            check(name not in seen, ("duplicate manifest entry", name))
            with archive.open(name) as data:
                check(stream_digest(data) == digest, ("manifest digest mismatch", relative))
            seen.add(name)
        check(len(seen) == 277 and files == seen | {manifest}, "manifest file set mismatch")
        reports = "supplement/reports/soules/"
        receipt = json.loads(archive.read(reports + "summary.json"))
        check(receipt["passed"] and len(receipt["components"]) == 6, "receipt summary mismatch")
        for relative, digest in receipt["components"].items():
            data = archive.read(reports + relative)
            check(
                hashlib.sha256(data).hexdigest() == digest and json.loads(data)["passed"],
                ("receipt component mismatch", relative),
            )
    print("PASS published Lavi archive, 277 manifest files and 6 receipt components")


def motion(p, b):
    return (b + 3) // 4 if p == 2 else (b - b // p + 2) // 3


def check_catalog(directory):
    sources = []
    for name, digest in (("gps1.g", GPS1_SHA256), ("gps2.g", GPS2_SHA256)):
        data = (directory / name).read_bytes()
        check(hashlib.sha256(data).hexdigest() == digest, ("PrimGrp SHA-256 mismatch", name))
        sources.append(data.decode())
    source = "".join(sources)
    for b, (p, d) in FIELD.items():
        block = re.search(r"PRIMGRP\[" + str(b) + r"\]:=\[\n(.*?)\n\];", source, re.S)[1]
        orders, needed = [], []
        for row in block.splitlines():
            m = re.match(r"\[(\d+),(\d+),[23],", row)
            if not m:
                continue
            i, order = map(int, m.groups())
            orders.append(order)
            if b != 4 and order > 2 ** motion(p, b):
                matrices = literal_eval(row.split("^0*")[1][:-2])
                codes = ["".join(str(x) for v in mat for x in v) for mat in matrices]
                needed.append((i, order, ",".join(codes)))
        check((len(orders), max(orders)) == CATALOG_ORDERS[b], ("catalog order mismatch", b))
        check(needed == MATRIX_ROWS.get(b, []), ("generator table mismatch", b))
    print("PASS pinned PrimGrp source, solvability flags, orders and generating matrices")


def prime_group(p, h):
    return sorted(
        bytes((m * x + t) % p for x in range(p))
        for m in range(1, p)
        if pow(m, h, p) == 1
        for t in range(p)
    )


def affine_group(b, idx):
    if isinstance(idx, str):
        return prime_group(b, int(idx[1:]))
    if b == 4:
        return sorted(
            bytes(g)
            for g in permutations(range(4))
            if idx == 2 or sum(g[i] > g[j] for i, j in combinations(range(4), 2)) % 2 == 0
        )
    p, d = FIELD[b]
    order, codes = next((o, c) for i, o, c in MATRIX_ROWS[b] if i == idx)
    points = list(product(range(p), repeat=d))
    ids = {v: i for i, v in enumerate(points)}
    generators = []
    for code in codes.split(","):
        mat = list(map(int, code))
        perm = bytes(
            ids[tuple(sum(x[j] * mat[j * d + k] for j in range(d)) % p for k in range(d))]
            for x in points
        )
        generators.append(perm.ljust(256, b"\0"))
    group = [bytes(range(b))]
    known = set(group)
    for g in group:
        for h in generators:
            q = g.translate(h)
            if q not in known:
                known.add(q)
                group.append(q)
    shifts = [
        bytes(ids[tuple((x + y) % p for x, y in zip(v, w))] for v in points).ljust(256, b"\0")
        for w in points
    ]
    check(len(group) * b == order, ("generated affine order mismatch", b, idx, len(group) * b, order))
    return sorted(g.translate(t) for g in group for t in shifts)


def cycles(g):
    seen = bytearray(len(g))
    lengths = []
    for i in range(len(g)):
        if seen[i]:
            continue
        k = 0
        while not seen[i]:
            seen[i] = 1
            k += 1
            i = g[i]
        if k > 1:
            lengths.append(k)
    return tuple(sorted(lengths))


def prime_hist(p, h):
    hist = Counter({(p,): p - 1})
    for k in range(2, h + 1):
        if h % k == 0:
            phi = sum(math.gcd(j, k) == 1 for j in range(1, k + 1))
            hist[(k,) * ((p - 1) // k)] += p * phi
    check(sum(hist.values()) == p * h - 1, ("prime histogram size", p, h))
    return hist


def matching_hist(hist):
    counts = Counter()
    for c, n in hist.items():
        counts[sum(k // 2 for k in c)] += n
    return counts


def transfer(h, a):
    return sum(F(n, (a + 1) ** k - 1) for k, n in h.items())


def last_bad(h):
    a = 1
    while transfer(h, a) > 1:
        a += 1
    return a - 1


def triangle_gain(a):
    if a == 1:
        return F(4)
    if a <= 4:
        return a * (3 - F(a, 12))
    return max(F(a), F(32, 3))


def improved_sum(hist, a):
    return sum(
        F(n, 1)
        / (math.prod(1 + triangle_gain(a) if l == 3 else (1 + a) ** (l // 2) for l in c) - 1)
        for c, n in hist.items()
    )


def census(verbose=False):
    is_prime = lambda p: p >= 2 and all(p % j for j in range(2, math.isqrt(p) + 1))
    screened = set()
    for p in range(2, 512):
        if not is_prime(p):
            continue
        d, b = 2, p * p
        while b < 512:
            if b * math.prod(b - p ** i for i in range(d)) > 2 ** motion(p, b):
                screened.add(b)
            b *= p
            d += 1
    check(screened == set(FIELD), ("screened composite prime powers mismatch", screened))
    results = {}
    for b in sorted(FIELD):
        for i in ([1, 2] if b == 4 else [row[0] for row in MATRIX_ROWS.get(b, [])]):
            h = Counter(cycles(g) for g in affine_group(b, i))
            id_count = h.pop((), 0)
            check(id_count == 1, ("identity element count", b, i))
            results[b, i] = h
    bad = {
        k: last_bad(matching_hist(h))
        for k, h in results.items()
        if transfer(matching_hist(h), 1) > 1
    }
    expected = {4: [8, 14], 8: [2, 6], 9: [1, 2, 2, 2, 2, 5, 5], 16: [1] * 9 + [2]}
    expected = {(b, i): a for b, aa in expected.items() for i, a in enumerate(aa, 1)}
    expected.update({(25, 18): 1, (25, 19): 1, (27, 7): 1, (27, 9): 1})
    check(bad == expected and len(bad) == 25, ("composite raw failures mismatch", bad))
    if verbose:
        for key in sorted(bad):
            h = matching_hist(results[key])
            b, i = key
            print(
                f"  ({b},{i}) order={sum(h.values())+1} {dict(sorted(h.items()))} "
                f"T2={transfer(h,1)} last_a={bad[key]}"
            )
    primes = {}
    for p in range(2, 512):
        if not is_prime(p):
            continue
        for h in range(1, p):
            if (p - 1) % h:
                continue
            ch = prime_hist(p, h)
            mh = matching_hist(ch)
            if transfer(mh, 1) > 1:
                primes[p, h] = last_bad(mh)
            if p <= 19:
                small = Counter(cycles(g) for g in prime_group(p, h))
                small_id = small.pop((), 0)
                check(small_id == 1 and ch == small, ("prime group histogram mismatch", p, h))
                results[p, "h" + str(h)] = ch
    expected_primes = {
        (3, 1): 1, (3, 2): 4, (5, 1): 1, (5, 2): 2, (5, 4): 3,
        (7, 2): 1, (7, 3): 3, (7, 6): 3, (11, 5): 1, (11, 10): 1,
        (13, 3): 1, (13, 6): 1, (13, 12): 1, (17, 16): 1, (19, 9): 1, (19, 18): 1,
    }
    check(primes == expected_primes, ("prime raw failures mismatch", primes))
    check(sum(a - 1 for a in bad.values()) == 39, "39 composite imprimitive pairs")
    check(sum(a - 1 for a in primes.values()) == 10, "10 prime imprimitive pairs")
    for k in [(25, 18), (25, 19), (27, 7), (27, 9)]:
        check(improved_sum(results[k], 1) <= 1, ("triangle singleton bound failed", k))
    for k, a in [
        ((16, 10), 2), ((9, 2), 2), ((9, 3), 2), ((9, 4), 2),
        ((7, "h3"), 2), ((7, "h3"), 3), ((7, "h6"), 3),
    ]:
        check(improved_sum(results[k], a) <= 1, ("triangle imprimitive bound failed", k, a))
    print(
        "PASS census: 25 composite + 16 prime raw primitive failures (41 prim + 49 imprim = 90 rows) "
        "and triangle transfers"
    )
    return results


# Directed rational power arithmetic (grid step 2^{-24}; integer comparisons decide every bound).
SCALE = 1 << 24


def root_power(value, num, den, up):
    value = F(value)
    if not value or value == 1:
        return value
    factor = math.gcd(num, den)
    num //= factor
    den //= factor
    if den == 1:
        return value ** num
    N, D = value.numerator ** num * SCALE ** den, value.denominator ** num
    q = max(0, int(SCALE * float(value) ** (num / den)))
    while q ** den * D > N:
        q -= 1
    while (q + 1) ** den * D <= N:
        q += 1
    if up and q ** den * D != N:
        q += 1
    return F(q, SCALE)


def row_parameters(b, i):
    cc = {}
    for g in affine_group(b, i):
        c = cycles(g)
        if not c:
            continue
        if c not in cc:
            cc[c] = [0, Counter()]
        cc[c][0] += 1
        if g[0] != 0:
            cc[c][1][g.index(0), g[0]] += 1
    rows = []
    for c, (n, pairs) in sorted(cc.items()):
        diag = max((v for (x, y), v in pairs.items() if x == y), default=0)
        off = max((v for (x, y), v in pairs.items() if x != y), default=0)
        rows.append((sum(c), n, diag, off))
    return rows


def trial_threshold(b, U, s, count, diag, off):
    # Proposal heuristic only; acceptance in endpoint_upper uses exact rational arithmetic.
    Uf = float(U)
    lo = 0.0
    hi = min(1.0, (Uf ** (2 / s) - 1) ** (s / 2))
    for _ in range(15):
        t = (hi + lo) / 2
        prefix = 1.0
        powers = []
        for j in range(1, b):
            z = max(0, s - 2 * (j + 1))
            comp = (1 + t ** (2 / z)) ** (z / 2) if z else 1.0
            v = min(prefix, Uf / (math.factorial(j + 1) * comp))
            powers.append((v / prefix) ** (s / 4))
            prefix = v
        d = sum(x * x for x in powers)
        B = b / s * (diag * d + off * (sum(powers) ** 2 - d))
        if count * t < B:
            lo = t
        else:
            hi = t
    return F(int(SCALE * (lo + hi) / 2), SCALE)


def endpoint_upper(b, row, U):
    s, count, diag, off = row
    natural = count * min(F(1), root_power(root_power(U, 2, s, True) - 1, s, 2, True))
    t = trial_threshold(b, U, *row)
    v = F(1)
    power = []
    for j in range(1, b):
        L = max(0, s - 2 * (j + 1))
        comp = root_power(1 + root_power(t, 2, L, False), L, 2, False) if L else F(1)
        w = min(v, U / (math.factorial(j + 1) * comp))
        power.append(root_power(w / v, s, 4, True))
        v = w
    diagonal = sum(y * y for y in power)
    off_diagonal = sum(2 * x * y for x, y in combinations(power, 2))
    routing = F(b, s) * (diag * diagonal + off * off_diagonal)
    return min(natural, max(count * t, routing))


def row_cover(b, rows, lower, upper):
    @lru_cache(None)
    def total(u):
        return sum(endpoint_upper(b, row, u) for row in rows)

    def cover(lo, hi, depth):
        if total(hi) <= lo - 1:
            return 1
        check(depth < 32, ("row cover exceeded max depth", b, lo, hi, total(hi)))
        mid = (lo + hi) / 2
        return cover(lo, mid, depth + 1) + cover(mid, hi, depth + 1)

    return cover(F(lower), F(upper), 0)


def verify_rows():
    expected_leaves = {
        (8, 1): 12, (9, 1): 12, (9, 3): 17,
        (16, 1): 3, (16, 2): 5, (16, 3): 5, (16, 4): 6, (16, 5): 6,
        (16, 6): 7, (16, 7): 14, (16, 8): 21, (16, 9): 14,
    }
    got = {}
    for b, i in [(8, 1), (9, 1), (9, 3)] + [(16, j) for j in range(1, 10)]:
        rows = row_parameters(b, i)
        order = 1 + sum(n for s, n, e, o in rows)
        check(
            sum(n * root_power(F(2, s), s, 2, True) for s, n, e, o in rows) <= 1,
            ("small permanent endpoint [1,2]", b, i),
        )
        leaves = row_cover(b, rows, 2, order)
        got[b, i] = leaves
    check(got == expected_leaves, ("row-routing leaf counts mismatch", got))
    print(f"PASS 12 primitive row-routing absolute dominance certificates ({sum(got.values())} total intervals)")


# Exact rational witnesses for the 7 orbit-sum block covers and the 1024-vertex Boolean cover (base85 + zlib JSON).
COVERS = (
    'c-ozrTaskA4Mg|S-`5c&NP?udqL_c}VM2TNNs#x|t{KVh52=d7CxA>OP=EZ<j;}xM>#!rI{dfGKzx3nySN_50eAM%!9VI^g'
    'IMUI3YOVDjF*_akF=sFM!Kadj@pnzLd)JTCVqQ8bW2QZSetG@+cc~?}<m33tHeO$+@iiBp!^>Z5-?+e$w03^|J6o~Qy=y67'
    '*UXgpTAY6^DGi_V_-fjiuX%sfzgqRyTd99t?>f@HRBW8r#zi*_!+p6{wNiR@=N~j}{eunNyL)vj<@lN-Hb{E|tMRq!>t8=)'
    '1bL-?apZTed^U7Fe6(Jzjnjh0SeCnfep$Qk(J}_Bj<rkU<f>coNNYWB8<gD5YuQ)MrJ7ZnVS=Rlu&-&?{B6_ov-YTSj&{GB'
    'uTx+5Cf}U97lvnR?g^{c?b$Z)9j^Fq&yIUtxUuyTPmsrl<<ztGs8x@xeBnJ_bG&X;8#pI7i-o=xhQrUL%Lmx!PyanK?8Zhp'
    '+Tq(B^T52riH}e4I6v0M3O|Zl&9m1JD?Xlq6(^=j&7LlIIsIrdQ7!FuO9mw2U7~*wX^iAtb2v^$=!)0OW<3I*N!8rs2KWA+'
    '#JXD6P`!qRY1T~LQoCZsxl%iVKYkJzwaQlnL+L~e%SP<uy$+yE(1p))t7T4wP9H0nMk$_z8pWk0!eXuHW7Khey<#hKq{*IP'
    'gX~FB#p`ETuSslaqK_G2mRLIjwYAOOG=$wsprqNHeOs!#K#uK(Ekn&k7&UXxyltSp%XI5;|CG8%oEEQDq{5Uk;(VZ<dW$(z'
    'H)OSmZT2f#0L@RR1-^=VZYB1ucl3K@bt!;HuenTCk|j?r8~HLakyU0DK5N_@Kh4^5(})l4D4ctmdEddg#RI9u;xS{e<CK}E'
    '1@f{%n)QuPf^?zOn-1cUgV)=vGuVfL+~@Xqku`|OQDo^fuxKp8Lu1N90b-!xAhWJ1RW{7-#%p7wl-MWb^CZ|NUc@eQY&ef2'
    'f57suka>ReqhBd+c4*Vm?-A<f$M#sMNEg1}P-Vu+(Tc;?ANeB9iQNcpQ(O^X-g8dNfVGn+R?>pY#%q?%+(x}8J;2z)0R4jF'
    'BKR|Lt*B~Fib{eC#NUWfyXl+rCOGs+z+hqa3v}ALN3i&Z&9nF3BV4M&hydPWwFmy;$?5Az0wZpJ&x?ChL3B^NFw!I3gp!C*'
    '3>>kt4;|2BPZ2wyxM_&HkJjE}OzXqGO=}{(bdOz-$Z=>rDfWb7CCMZU9}$4TV%M07I+qf-rs1Tjq|E=pkKWEo7*ww;plh^w'
    '5?T*L`J%O;v^1AAVZW>gY}SNE!*SfcEfzqC3`k8cn$?0Ro_@<m3Xciqefg~d)-ZM6f6M;Xrlt4bfcMhM0?$F#TLj<wy9b5o'
    '{dc0#{!ZQe4H`>N=&byIps|s8h$a8DbWi)1Y_UJt04}-oRgS3dN;F#!od|{wt&we|KYF;im7GlcjBh&prAehG=0zSRrgs>P'
    'S<5R<XPT)N3EeK`B20BOs%Igz%LDT29OhTR<hYcK+ZNIvhk~~rxz!sXsm#d2QiiA(6tq4cia|mt(%y9<l-$}ZuOSla%Bj4f'
    '-IVZ=-~x_BYOZmIi>hG9(iF=#3LaxNOM5RISR*hSSN#>k`TIE{mk}tqSZP4AqrRrxlsDd#caHoXI$df6Ob?0c6FT{E!op2?'
    'jcm|-8)@<m`=DK~Gh0|ScrR>v(>K}O+k^d3C>a)*PxjuE+K0#ZX79Rq?bF7$Nq)cg_K9#ZLyG;rf&p%}K>mR0xO8+jsEp$9'
    'f~sbx1<$~0Un^W|+FF9Fg#zcjr0gZOrj1j4v$h7f8)6U@lwV8oV~IbOv|avE=8bmKfgK~vs99y>u5G2fbGrColmNRUOsPO6'
    'aEx%~a}QQ83LavI;<6d92&Gd~?<mF#T9Sq%JhmbJtniSSBLGRg+d`UZWT?_Ia}-~NneY^m*%qr8fUgn=E->7fJrrcAm3^+!'
    '8aa|{+Nt(#g+GD~d)#D;JSL(_M?ku+ybKq%V#<h)gdBNG8PL6$5n~Nm%ho%{RS5FFwK&um^SrBg*mU4tlw+9bEUD|&1EMY}'
    'FQ8sXwwJB1RoBP1a2}c|G&P^_qN*WHMkBk-1f3T0|KpK;)BQN9o?8IUVC^B{K7x-)t#O)BQNV`v#j03w)mW3WVRh!A0{RF*'
    'p@ilVcaWq?k#jIFyQhL&S00cr`+9#yO%&;9<a?gMq*PW*21+S50y=6Gl3i-`(rP2L#7Yt2v%H!el+f5Fy{|~_pm^yPhO4Sk'
    't6mLH?~F#CN`NgX0`Jk~ku8rpDx9c#-%4thxeqZ{<4)sF7@Mp~HQg1SMpYxhh}g}D#~|2VYYLxrY@ecxB!85cmG&&8r#eP~'
    'r3wDXV!9&fJUr7>YK+DIgTxlX6)MMt(ZgYvC4VTKsHtYOj%usBFi|S){i=VK8pg7sgH^nd7M--Rs&Vi)wC})ZlLM<d7R*r9'
    '8F#IO;Yb=rt0Cb_TlS=O1g6SFJ$vNAb8<;H@2~I{&!|}A*x8ovh)MjXAaRjNFa;SBb<wlZ5mn&K+jW?dq^l=WH5!%f<8>Y{'
    'YpeGJ$;kx53lI|a!Oi6Ak{P{?<Ae(OgM+El@WahMN;6p86&qk*)iF+4LSHO}7!ohc6jFIawTiTo-Vn;r3Nx0*G>=lh%fc2#'
    'JR#XaF`=k!2F5#DD=$JI_{I#D7^+66NRNO+qPP2k<#FkKFn4YhZo6g?V+={B^~Y86J=Q2>ig*i$Ap5nFf1fF>QkUqV*pZYX'
    'oe&#E6L|&VggZl2B~j@{!x2=r9;Xo7@K&UZBn#;jf=K0)Dk^*cp*^;gORP~``(t%iTYxL3Df1HxAYRf0lR!K67z~j%h@gHR'
    'w4mM9zsUV@Iu9CDG%4Z}sv^9ghv;qs(VS0V(Eqvke@b}e;vV@I-N}Jv{=UIB?zMjBZc<N6q=}Ec>)#3z)IPOT9iQb0+Nta+'
    'Wr>C;HV7{~^;(h76~3j#e%cZ+Bu>XG{yzv997ZDj=aL6y2JE2Er+!()HI}7*u3|QH1J&pNePSHd=Mcq1HA5e1X@(Bgn>hGl'
    '0*?$r@JEV&lF&68+5<2|Q;HN^)D?=!MFs9kO-W+FX6#I~`|2bD(B?@%RC8$N6g4~70k~~m<&bU8DyO;?K_Vui04Iw|FFm;C'
    'e%TTbwh998vzrpflSPVPFs|<S2W56?FG?6MQShC#;n9dkSqZ88PUF#4f6B4<(9#4@3Y73Ty2s(swObWQcp>smoTC=%&h1fS'
    'b@GR)V~{e^DAL(9wGN}5ndHBvl7Lzp^K8)c@QIQzD3U!8JFQ1Z@GLQ%mYbwkw<UGSXY7e|VD8yq!0oH>M9}e)AYip?F#=Pi'
    '#VkcL8s|#=N<TnhSL*~eOel#rAx$f~|F89FA?XQQtFYz$t$h=a>iJmofh2dxG$F2G%Q&o5H<FaM_~FUd;8SUmk_}3??@E&l'
    '&tDIvJCdHKDtev&6rXCsQl>te=r#1G8Ya8xw5RH)Et2cFTet*s@^a#o|3pQo&TUgKmEoZlc+3T9q`i6GUbqu@OqAXi($LYN'
    'Beak09VF68NHL6-GW9tO<dYi~PEZfpRmF~a3!%j%g1zmt91ra7ERt%hYpE+8KQy2=sL9hlinGE}+@k}*`fE)twwmMFbbLr}'
    'G`dIUfRN0q>H!car+GPFa#Qcmc}9^U@AV-m8JxoAF}x*gwB57fvZ`_dxxm=Ao-FW0cv^}X^hd0m2mV?pp3==qxr(6EW0aaw'
    '=t%08w(^@uO1Mb=Rml}l#AgI}U&_jak8^mD=4<xNn)x}5Iwi0WMdP)H8a^s6hCL^Xy*;U8IiB5^k5X|_p*jTUi{{_Np)`Yj'
    '0=P)GESn*a-{O$$2opy&G4$KR3PqCH$hS1g;WY@ZMSdtwS;dvvlQJ{5e8@THGCjZaoTOR&M)eeQ*WgpBK|NEyOK@!}T^!Oy'
    '%~Rp@R&OLxSgPLAbc!tq_7u)|$TxTbGU`jk4vbqRsVm_fzivE5ol4cwzKJ?gO>*mRQI{?2rzXF|r>7{A)bRhV)k5}Ps$Y`e'
    'Y`51Hs<#f9+5_iArvS`Tr6#qm^xsuf?INYgf+ScEWiOB+7D_1KYjja#jTot7-Wld1nJ5o%X*7$@A&_M_0am}>j$H4xGZX+t'
    '=BAKY)O6r%P(f(dbv6u>>#BRGhT^w5-N;p)&44h8x5ks2D=TFw;G|HG^QjGm%c#OBiG#(^Ujpw4&Q(UrV!Yf5H01<&R(W??'
    'bjN=D2ilANIs'
)

BOOLEAN_COVER = (
    'c-noCOKt=q3`FnZbw$F34Y;q;Vn25n<?i9r>YhkZEU_qXy|OtS@-hLT=_;JF613xMobx0ytb@HHP^)V$Y8`)f<<XVUwB};'
    '<zor<8xwhOUcXbg49dCGx7CE?v5o>ao7o!;=&M9-IdxNkoWm~zK9J*b#Y@1Kp_Y6oQT1NsWpZ+`Ga&3A<^CdSvqHg){FQ5'
    '%1=W=f;Pqgv@YEX_Cz}ux*e}J^sWZYxWKBJxKh7?O56UN8AE=%zR@BIgKp<`n'
)


def check_cover(record, boolean=False):
    b, idx, a, den, lower, upper = record
    group = affine_group(b, idx)
    identity = bytes(range(b))
    pairs = list(combinations(range(b), 2))
    edge = {frozenset(e): 1 << i for i, e in enumerate(pairs)}
    maps = [tuple(edge[frozenset((g[x], g[y]))] for x, y in pairs) for g in group]

    @lru_cache(None)
    def orbit(mask):
        ix = [j for j in range(len(pairs)) if (mask >> j) & 1]
        return min(sum(m[j] for j in ix) for m in maps)

    cap, used = Counter(), Counter()
    check(sum(q for partition, k, q in lower) <= den, ("cover total weight > 1", b, idx, a))
    for partition, k, q in lower:
        check(
            q > 0 and sorted(i for B, root in partition for i in B) == list(range(b)),
            ("invalid partition", b, idx, a),
        )
        theta = F(2 * a, k * (k + 2)) if k else F(0)
        check(0 <= theta <= 1, ("theta out of [0,1]", theta))
        U = theta * k if k else F(0)
        V = theta * k * k if k else 2 * a
        W = (1 - theta) * a
        poly = {0: F(1)}
        for B, root in partition:
            es = [edge[frozenset(e)] for e in combinations(B, 2)]
            local = {0: F(1)}
            if len(B) == 2:
                local[es[0]] = a
            elif len(B) == 3:
                if root == -1:
                    local.update(dict.fromkeys(es, (W + 2 * U) / 3))
                    local.update(dict.fromkeys((x | y for x, y in combinations(es, 2)), F(V, 3)))
                else:
                    check(root in B, ("root not in triple", root, B))
                    tips = [j for j in B if j != root]
                    x, y = [edge[frozenset((j, root))] for j in tips]
                    local.update({edge[frozenset(tips)]: W, x: U, y: U, x | y: V})
            else:
                check(len(B) == 1, ("block size must be 1, 2, or 3", len(B)))
            poly = {s | t: p * r for s, p in poly.items() for t, r in local.items() if r}
        for m, value in poly.items():
            if m:
                cap[orbit(m)] += F(q, den) * value
    seen = {identity}
    for gg, ww in upper:
        g = bytes(gg)
        conj = set()
        check(g in group, ("upper rep not in group", b, idx))
        for h in group:
            u = bytearray(b)
            for j in range(b):
                u[h[j]] = h[g[j]]
            conj.add(bytes(u))
        check(not (seen & conj), ("overlapping conjugacy classes", b, idx))
        seen.update(conj)
        counts = Counter(edge[frozenset((j, g[j]))] for j in range(b) if j != g[j])
        allowed = sum(counts)
        total = sum(ww.values())
        used_edge = Counter()
        check(total > 0, "positive upper distribution total")
        for mm, w in ww.items():
            m = int(mm)
            check(m > 0 and not (m & ~allowed) and w > 0, ("invalid upper subset mask", m))
            used[orbit(m)] += F(len(conj) * w, total)
            for e in counts:
                if m & e:
                    used_edge[e] += w
        check(
            all(2 * used_edge[e] <= n * total for e, n in counts.items()),
            ("AM-GM marginal condition failed", b, idx, a),
        )
    check(seen == set(group), ("incomplete conjugacy partition", b, idx))
    if boolean:
        n = 1 << len(pairs)
        coeff = [F(0)] * n
        for s in set(cap) | set(used):
            diff = cap[s] - used[s]
            ix = [j for j in range(len(pairs)) if (s >> j) & 1]
            for m in maps:
                coeff[sum(m[j] for j in ix)] += diff
        for j in range(len(pairs)):
            bit = 1 << j
            for m in range(n):
                if m & bit:
                    coeff[m] += coeff[m ^ bit]
        check(min(coeff) >= 0, ("Boolean cube minimum negative", min(coeff)))
    else:
        check(all(q <= cap[s] for s, q in used.items()), ("orbit coefficient deficit", b, idx, a))
    return F(sum(q for part, k, q in lower), den)


def verify_covers():
    rows = json.loads(zlib.decompress(base64.b85decode(COVERS)).decode())
    expected_weights = [
        ((5, "h2", 2), F(69350011, 100000000)),
        ((5, "h4", 3), F(34287129, 50000000)),
        ((7, "h6", 2), F(99074213, 100000000)),
        ((8, 1, 2), F(94048561, 100000000)),
        ((8, 2, 3), F(14414383, 20000000)),
        ((9, 5, 2), F(91359737, 100000000)),
        ((9, 7, 3), F(77273607, 100000000)),
    ]
    check(len(rows) == len(expected_weights), "expected 7 orbit-sum block covers")
    for row, (key, exp_w) in zip(rows, expected_weights):
        weight = check_cover(row)
        check((row[0], row[1], row[2]) == key and weight == exp_w, ("cover weight mismatch", key, weight))
    thresholds = {(b, i): a for b, i, a, _, _, _ in rows}
    boolean = json.loads(zlib.decompress(base64.b85decode(BOOLEAN_COVER)).decode())
    b_weight = check_cover(boolean, True)
    b, i, a = boolean[:3]
    check((b, i, a) == (5, "h4", 2) and b_weight == F(96065643, 100000000), "Boolean cover mismatch")
    thresholds[b, i] = a
    print("PASS 7 orbit-sum block covers + 1024-vertex Boolean cube cover for (F_{5,4}, a=2)")
    return thresholds


def fourier_tests():
    """Exact S_4 and A_4 Fourier spectra on the unit tetrahedron over Z[sqrt(-3)] plus
    640 Gaussian-integer Gram diagnostics (confirming sharpness of Lavi Theorem 3.1)."""
    perms = list(permutations(range(4)))
    matches = [{tuple(sorted((0, i))), tuple(sorted(set(range(4)) - {0, i}))} for i in (1, 2, 3)]
    signs = [(-1) ** sum(g[i] > g[j] for i, j in combinations(range(4), 2)) for g in perms]
    pairact = [
        [matches.index({tuple(sorted(g[j] for j in edge)) for edge in m}) for m in matches]
        for g in perms
    ]

    def std(g):
        m = len(g) - 1
        return [[int(g[j] == i) - int(g[m] == i) for j in range(m)] for i in range(m)]

    blocks = [
        ("S4/4", [[[1]] for _ in perms]),
        ("S4/31", [std(g) for g in perms]),
        ("S4/22", [std(g) for g in pairact]),
        ("S4/211", [[[s * v for v in row] for row in std(g)] for g, s in zip(perms, signs)]),
        ("S4/sign", [[[s]] for s in signs]),
        ("A4/1", [[[int(s == 1)]] for s in signs]),
        ("A4/w,wbar", [[[v * int(s == 1) for v in r] for r in std(g)] for s, g in zip(signs, pairact)]),
        ("A4/3", [[[v * int(s == 1) for v in r] for r in std(g)] for s, g in zip(signs, perms)]),
    ]

    def test(vectors, d, weights=None):
        def add(x, y):
            return x[0] + y[0], x[1] + y[1]

        def mul(x, y):
            return x[0] * y[0] - d * x[1] * y[1], x[0] * y[1] + x[1] * y[0]

        def scale(k, x):
            return k * x[0], k * x[1]

        def sm(terms):
            a = b = 0
            for x, y in terms:
                a += x
                b += y
            return a, b

        def pr(terms):
            w = (1, 0)
            for z in terms:
                w = mul(w, z)
            return w

        if weights is None:
            weights = [1] * len(vectors[0])
        A = [
            [sm(scale(w, mul(x, (y[0], -y[1]))) for x, y, w in zip(u, v, weights)) for v in vectors]
            for u in vectors
        ]
        f = [pr(A[i][g[i]] for i in range(4)) for g in perms]
        P, im = sm(f)
        check(im == 0 and P >= 0, "nonreal or negative order-4 permanent")

        def coeffs(M):
            n = len(M)
            out = []
            for k in range(1, n + 1):
                det = (0, 0)
                for I in combinations(range(n), k):
                    for p in permutations(range(k)):
                        sign = (-1) ** sum(p[i] > p[j] for i, j in combinations(range(k), 2))
                        det = add(det, scale(sign, pr(M[I[i]][I[p[i]]] for i in range(k))))
                check(det[1] == 0, "nonreal characteristic coefficient")
                out.append(det[0])
            return out

        signs_by_block = {}
        for name, rep in blocks:
            n = len(rep[0])
            M = [[sm(scale(mat[i][j], z) for mat, z in zip(rep, f)) for j in range(n)] for i in range(n)]
            gap = [[add((P * int(i == j), 0), scale(-1, M[i][j])) for j in range(n)] for i in range(n)]
            cs = coeffs(M)
            check(min(cs) >= 0 and min(coeffs(gap)) >= 0, ("Fourier gap violation", name))
            signs_by_block[name] = cs
        return P, signs_by_block

    tetra = [[(2, 0), (0, 0)], [(2, 0), (2, 0)], [(2, 0), (-1, 1)], [(2, 0), (-1, -1)]]
    P, co = test(tetra, 3, [1, 2])
    common = 4 ** 4 * 27
    spectra = {
        "S4/4": [F(8, 3)], "S4/31": [F(16, 9)] * 3, "S4/22": [0, F(8, 3)],
        "S4/211": [0] * 3, "S4/sign": [0], "A4/1": [F(4, 3)],
        "A4/w,wbar": [0, F(8, 3)], "A4/3": [F(8, 9)] * 3,
    }
    check(P == common * F(8, 3), "tetrahedral permanent mismatch")
    for name, values in spectra.items():
        eigen = [common * v for v in values]
        expected_c = [sum(math.prod(B) for B in combinations(eigen, k)) for k in range(1, len(eigen) + 1)]
        check(co[name] == expected_c, ("tetrahedral spectrum mismatch", name))
    for K in (2, 8, 32):
        for sign in (-1, 1):
            perturbed = [[(K * x, K * y) for x, y in row] for row in tetra]
            x, y = perturbed[2][1]
            perturbed[2][1] = (x + sign, y)
            test(perturbed, 3, [1, 2])
    rng = random.Random(1966)
    n_draws = 0
    for dim in (1, 2, 3, 4):
        for trial in range(160):
            Z = [[(rng.randrange(-4, 5), rng.randrange(-4, 5)) for _ in range(dim)] for _ in range(4)]
            if trial % 8 == 0:
                Z[0] = [(0, 0)] * dim
            if trial % 8 == 1:
                Z[1] = list(Z[0])
            if trial % 8 == 2:
                Z = [[(1000 * x, 1000 * y) if j == 0 else (x, y) for j, (x, y) in enumerate(row)] for row in Z]
            test(Z, 1)
            n_draws += 1
    identity = [[(int(i == j), 0) for j in range(4)] for i in range(4)]
    test(identity, 1)
    print(f"PASS order-4 tetrahedral spectra (exact Z[sqrt(-3)]) + {n_draws} Gaussian-integer Gram checks")


def remaining(hist, covers):
    singleton = set()
    pairs = set()
    for key, ch in hist.items():
        b, i = key
        mh = matching_hist(ch)
        last = last_bad(mh)
        for a in range(1, last + 1):
            if improved_sum(ch, a) <= 1:
                continue
            if a == 1:
                if isinstance(i, str) or b == 4 or key in [(8, 1), (9, 1), (9, 3)] or (b == 16 and i <= 9):
                    continue
                singleton.add(key)
                continue
            if (b == 3 and a >= 3) or (b == 4 and (a >= 5 or (i == 1 and a >= 3))):
                continue
            qualified = [covers.get(key, 1000)]
            if b in (8, 9):
                qualified.append(covers.get((b, 2 if b == 8 else 7), 1000))
            if isinstance(i, str) and b in (5, 7):
                qualified.append(covers.get((b, "h" + str(b - 1)), 1000))
            if a >= min(qualified):
                continue
            pairs.add((b, i, a))
    # Exact 7-class singleton residual (G(9,3) is already closed by verify_rows) and 8 imprimitive pairs.
    check(singleton == {(8, 2), (9, 2), (9, 4), (9, 5), (9, 6), (9, 7), (16, 10)}, ("singleton residual", singleton))
    check(
        pairs == {
            (3, "h2", 2), (4, 1, 2), (4, 2, 2), (4, 2, 3),
            (4, 2, 4), (8, 2, 2), (9, 6, 2), (9, 7, 2),
        },
        ("imprimitive residual", pairs),
    )
    check(max(b * a for b, i, a in pairs) == 18, "max residual imprimitive degree is 18")
    check(all((1 + sum(hist[key].values())) % 24 == 0 for key in singleton), "24 | |H| on singleton residual")
    for b, i, a in pairs:
        top_order = 1 + sum(hist[b, i].values())
        lcm = top_order * b * a // math.gcd(top_order, b * a)
        check(lcm % 24 == 0 or (b, i, a) == (3, "h2", 2), ("order divisibility by 24", b, i, a))
    print("PASS exact 7-class singleton residual + 8-pair imprimitive residual + 24-divisibility audit")


def run_all(catalog=None, lavi_archive=None, verbose=False):
    fourier_tests()
    if catalog:
        check_catalog(catalog)
    if lavi_archive:
        check_lavi_archive(lavi_archive)
    hist = census(verbose=verbose)
    verify_rows()
    covers = verify_covers()
    remaining(hist, covers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, help="directory containing pinned gps1.g and gps2.g")
    parser.add_argument("--lavi-archive", type=Path, help="ZIP supplement from Zenodo DOI 10.5281/zenodo.22976216")
    parser.add_argument("--verbose", action="store_true", help="print full 25-row composite census")
    args = parser.parse_args()
    run_all(catalog=args.catalog, lavi_archive=args.lavi_archive, verbose=args.verbose)
    print("100% PASS [verify_solvable_census]")


if __name__ == "__main__":
    main()
