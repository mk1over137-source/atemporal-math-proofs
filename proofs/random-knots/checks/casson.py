# Mohan Kolli | mk1over137-source | ORCID iD https://orcid.org/0009-0008-0270-2045
# Written with Anthropic Claude.
"""Compare the formula `casson` of Challenge.lean with the second Conway coefficient of the knot.

The first part copies the Lean definitions. The second part does not use them. It places the star
polygon in the plane, finds the crossings and their order along the knot from coordinates, and takes
the coefficient from the Alexander polynomial. Run: python3 casson.py (about twenty seconds)
"""
import itertools
import math
import random
from fractions import Fraction


def pairs(n):
    return [(p, q) for p in range(n) for q in range(p + 1, n)]


def choice(h):
    """`ofHeights`: true if the earlier strand is the upper one."""
    return {(p, q): h[q] < h[p] for p, q in pairs(len(h))}


# The definitions of Challenge.lean

def crosses(n, p, q):
    return p + 1 < q and not (p == 0 and q + 1 == n)


def group(p, q):
    if q < p:
        return 2 if (p - q) % 2 == 0 else 0
    return 1 if (q - p) % 2 == 0 else 3


def meets_before(p, q, r):
    return group(p, q) < group(p, r) or group(p, q) == group(p, r) and r < q


def precedes(p, q, r, s):
    return p < r or p == r and meets_before(p, q, s)


def linked(p, q, r, s):
    return precedes(p, q, r, s) and precedes(r, s, q, p) and precedes(q, p, s, r)


SIZES = (3, 5, 7, 9, 11, 13)
LINKED = {n: [(e, f) for e in pairs(n) for f in pairs(n)
              if crosses(n, *e) and crosses(n, *f) and linked(*e, *f)] for n in SIZES}


def casson(n, c):
    return sum(-(-1) ** (sum(e) + sum(f)) for e, f in LINKED[n] if not c[e] and c[f])


# The star polygon in the plane

def geometry(n):
    """For every crossing its two places along the knot, and the sign if the first strand is upper."""
    points = [(math.cos(2 * math.pi * (n // 2) * k / n), math.sin(2 * math.pi * (n // 2) * k / n))
              for k in range(n + 1)]
    out = {}
    for p, q in pairs(n):
        a, b, c, d = points[p], points[p + 1], points[q], points[q + 1]
        r, s = (b[0] - a[0], b[1] - a[1]), (d[0] - c[0], d[1] - c[1])
        w = (c[0] - a[0], c[1] - a[1])
        det = r[0] * s[1] - r[1] * s[0]
        t, u = (w[0] * s[1] - w[1] * s[0]) / det, (w[0] * r[1] - w[1] * r[0]) / det
        if 1e-9 < t < 1 - 1e-9 and 1e-9 < u < 1 - 1e-9:
            out[p, q] = (p + t, q + u, 1 if det > 0 else -1)
    return out


GEOMETRY = {n: geometry(n) for n in SIZES}


# Power series in e = t - 1 modulo e^3

def mul(x, y):
    return x[0] * y[0], x[0] * y[1] + x[1] * y[0], x[0] * y[2] + x[1] * y[1] + x[2] * y[0]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1], x[2] - y[2]


def inverse(x):
    a = 1 / Fraction(x[0])
    b = -x[1] * a * a
    return a, b, -(x[1] * b + x[2] * a) * a


def conway(n, c):
    """The second Conway coefficient, from the Alexander matrix with one row for each crossing."""
    crossings = GEOMETRY[n]
    m = len(crossings)
    if m == 0:
        return 0
    passes = sorted([(v[0], k, c[k]) for k, v in crossings.items()]
                    + [(v[1], k, not c[k]) for k, v in crossings.items()])
    arc, over, before, after = 0, {}, {}, {}
    for _, k, upper in passes:
        if upper:
            over[k] = arc % m
        else:
            before[k], arc = arc % m, arc + 1
            after[k] = arc % m
    rows = []
    for k, v in crossings.items():
        row = [(0, 0, 0)] * m
        t, one = (1, 1, 0), (1, 0, 0)
        x, y = (t, one) if v[2] * (1 if c[k] else -1) > 0 else (one, t)
        sign = 1 if x == t else -1
        for place, value in ((over[k], sub(one, t)), (before[k], tuple(sign * z for z in x)),
                             (after[k], tuple(-sign * z for z in y))):
            row[place] = tuple(a + b for a, b in zip(row[place], value))
        rows.append(row[:-1])
    a, d = rows[:-1], (1, 0, 0)
    for i in range(m - 1):
        j = next(j for j in range(i, m - 1) if a[j][i][0] != 0)
        if j != i:
            a[i], a[j], d = a[j], a[i], tuple(-z for z in d)
        d, inv = mul(d, a[i][i]), inverse(a[i][i])
        for r in range(i + 1, m - 1):
            if any(a[r][i]):
                f = mul(a[r][i], inv)
                a[r] = [sub(y, mul(f, x)) for x, y in zip(a[i], a[r])]
    # The determinant is ±t^k (1 + c2 (t - 2 + 1/t) + ...).
    assert d[0] in (1, -1)
    k, second = Fraction(d[1]) / d[0], Fraction(d[2]) / d[0]
    return second - k * (k - 1) / 2


def main():
    random.seed(1)
    for n in SIZES:
        assert set(GEOMETRY[n]) == {(p, q) for p, q in pairs(n) if crosses(n, p, q)}
    count = 0
    for h in itertools.permutations(range(5)):
        assert casson(5, choice(h)) == conway(5, choice(h))
        count += 1
    for n, repeat in ((7, 600), (9, 200), (11, 40), (13, 10)):
        for _ in range(repeat):
            for c in (choice(random.sample(range(n), n)),
                      {k: random.random() < 0.5 for k in pairs(n)}):
                assert casson(n, c) == conway(n, c)
                count += 1
    print(count, "star diagrams: casson is the second Conway coefficient")
    assert casson(5, choice((0, 2, 4, 1, 3))) == 1
    for n in (3, 5, 7):
        k = n // 2
        total = sum(casson(n, choice(h)) for h in itertools.permutations(range(n)))
        assert Fraction(total, math.factorial(n)) == Fraction(k * (k - 1), 24)
    print("means for 3, 5 and 7 petals: n (n - 1) / 24")


if __name__ == "__main__":
    main()
