"""Builds a tiling of the integers with the gaps p, q, r, following the proof in PROOF.md.

    python tilings.py 5 19 31      prints the tiles of one period

tiling(p, q, r) returns (period, tiles). Move the tiles by all multiples of the period to get
the whole tiling. The period is always 8 times the largest gap. Nothing is searched for: the
only stored tilings are those of the 60 small lists in small-lists.json.
"""
import json
import os
import sys
from math import gcd

# A pattern: (height H, tiles). A tile is a list of (column number, height).
# Repeat it at all heights moved by multiples of H.
PATTERNS = {
    # Lemma 1. Columns 0, x, x+y
    "chain3": (4, [[(0, 0), (1, 0), (2, 0), (2, 1)], [(0, 1), (1, 1), (1, 2), (2, 2)],
                   [(0, 2), (0, 3), (1, 3), (2, 3)]]),
    # Lemma 1. Columns 0, x, x+y, 2x+y
    "chain4": (2, [[(0, 0), (0, 1), (1, 1), (2, 1)], [(1, 0), (2, 0), (3, 0), (3, 1)]]),
    # Lemma 1. Columns 0, x, 2x, x+y, 2x+y, 2x+2y
    "triangle": (2, [[(0, 0), (0, 1), (1, 1), (3, 1)], [(1, 0), (2, 0), (2, 1), (4, 1)],
                     [(3, 0), (4, 0), (5, 0), (5, 1)]]),
    # r = p+q. Columns 0, p and 0, p, 2p
    "sum2": (4, [[(0, 0), (0, 1), (1, 1), (0, 2)], [(1, 2), (0, 3), (1, 3), (1, 4)]]),
    "sum3": (8, [[(0, 0), (0, 1), (1, 1), (0, 2)], [(0, 3), (0, 4), (1, 4), (0, 5)],
                 [(1, 0), (2, 0), (2, 1), (1, 2)], [(1, 5), (0, 6), (0, 7), (1, 7)],
                 [(2, 2), (1, 3), (2, 3), (2, 4)], [(2, 5), (1, 6), (2, 6), (2, 7)]]),
    # q = r. Columns 0, p and 0, p, 2p
    "double2": (2, [[(0, 0), (0, 1), (1, 1), (1, 2)]]),
    "double3": (8, [[(0, 0), (0, 1), (0, 2), (1, 2)], [(0, 3), (0, 4), (0, 5), (1, 5)],
                    [(0, 6), (0, 7), (1, 7), (1, 8)], [(1, 1), (2, 1), (2, 2), (2, 3)],
                    [(1, 3), (1, 4), (2, 4), (2, 5)], [(1, 6), (2, 6), (2, 7), (2, 8)]]),
}


def columns(kind, x, y):
    return {"chain3": [0, x, x + y], "chain4": [0, x, x + y, 2 * x + y],
            "triangle": [0, x, 2 * x, x + y, 2 * x + y, 2 * x + 2 * y]}.get(kind) or \
        [i * x for i in range(int(kind[-1]))]


def chain(a, n, x, y):
    """The alternating chain a, a+x, a+x+y, a+2x+y, ... with n points, cut into threes and fours."""
    fours = next(b for b in range(3) if n >= 4 * b and (n - 4 * b) % 3 == 0)
    out = []
    for k in [4] * fours + [3] * ((n - 4 * fours) // 3):
        out.append(("chain%d" % k, a, x, y))
        if k == 4:
            a += 2 * (x + y)
        else:
            a += 2 * x + y
            x, y = y, x
    return out


def block(a, m, h, x, y):
    """Lemma 2: the numbers a + i(x+y) + jx, 0 <= i < m, 0 <= j < h, cut into pieces."""
    if m == 0:
        return []
    assert m >= 2 and h >= 2
    s = x + y
    out = []
    while h > 0:
        if h == 3:
            i = 0
            if m % 2:
                out += [("triangle", a, x, y), ("chain3", a + s + 2 * x, y, x)]
                i = 3
            for i in range(i, m, 2):
                out += [("chain3", a + i * s, x, y), ("chain3", a + i * s + 2 * x, y, x)]
            h = 0
        else:
            out += chain(a, 2 * m, x, y)
            a += 2 * x
            h -= 2
    return out


def pieces(p, q, r):
    """Section 4: p < q < r without common factor, r not p+q and not 5, 7, 11.
    Returns pieces (kind, first number, x, y) that use every remainder mod r once."""
    s = p + q
    d = gcd(s, r)
    if d > 1:
        return block(0, r // d, d, p, q)
    inverse = pow(s, -1, r)
    x, y, u = p, q, p * inverse % r
    if 2 * u > r:
        x, y, u = q, p, q * inverse % r
    v = u - 1
    c, t = divmod(r, u)

    def U(z, m, h):     # place z on the circle is the number z*s
        return block(z * s, m, h, x, y)

    def V(z, m, h):     # rows moved by v, read from the last row
        return block((z + (h - 1) * v) * s, m, h, y, x)

    if u == 3:
        out, z = [], 0
        if r % 2:
            out, z = U(0, 3, 3), 9
        while (r - z) % 6:
            out += V(z, 2, 2)
            z += 4
        while z < r:
            out += U(z, 3, 2)
            z += 6
        return out
    if t == 0 or 2 <= t <= u - 2:                                           # case 1
        return U(0, t, c + 1) + U(t, u - t, c)
    if t == 1 and c >= 3:                                                   # case 2
        return [("chain3", (u - 2) * s, y, x)] + U(0, u - 2, c) + U(2 * u - 2, 2, c - 1)
    if t == 1:                                                              # case 3
        return V(0, 3, 3) + V(3, v - 3, 2)
    C = c + 1                                                               # case 4: 4a if C >= 4, else 4b
    if C >= 4:
        return [("chain3", ((C - 1) * u - 2) * s, x, y)] + U(0, u - 2, C) + U(u - 2, 2, C - 2)
    return V(0, 2, 4) + V(2, v - 2, 3)


def load_small():
    name = os.path.join(os.path.dirname(os.path.abspath(__file__)), "small-lists.json")
    with open(name, encoding="utf-8") as f:
        return {tuple(e["gaps"]): (e["period"], e["tiles"]) for e in json.load(f)}


_small = None


def tiling(p, q, r, small=None):
    """Returns (period, tiles). small: the tilings of the 60 small lists; read from the file if left out."""
    global _small
    if min(p, q, r) < 1:
        raise ValueError("the gaps must be positive integers")
    if small is None:
        if _small is None:
            _small = load_small()
        small = _small
    p, q, r = sorted((p, q, r))
    g = gcd(gcd(p, q), r)
    if g > 1:
        period, tiles = tiling(p // g, q // g, r // g, small)
        return period * g, [[g * x + i for x in t] for t in tiles for i in range(g)]

    def twos_and_three(kind):
        out, i = [], 0
        while i < r:
            k = 3 if (r - i) % 2 else 2
            out.append((kind + str(k), i * p, p, 0))
            i += k
        return out

    if r == 1:
        return 8, [[0, 1, 2, 3], [4, 5, 6, 7]]
    if q == r:
        todo = twos_and_three("double")
    elif p + q == r:
        todo = twos_and_three("sum")
    elif (p, q, r) in small:
        period, tiles = small[p, q, r]
        return 8 * r, [[x + k for x in t] for k in range(0, 8 * r, period) for t in tiles]
    elif p == q:
        todo = chain(0, r, p, p)
    else:
        todo = pieces(p, q, r)
    out = []
    for kind, a, x, y in todo:
        H, tiles = PATTERNS[kind]
        cols = columns(kind, x, y)
        for up in range(0, 8, H):
            for t in tiles:
                out.append([a + cols[c] + r * (h + up) for c, h in t])
    return 8 * r, out


if __name__ == "__main__":
    gaps = [int(a) for a in sys.argv[1:] if a.isdecimal()]
    if len(sys.argv) != 4 or len(gaps) != 3 or min(gaps) < 1:
        sys.exit("Usage: python tilings.py 5 19 31   (three positive integers)")
    period, tiles = tiling(*gaps)
    print("Move these %d tiles by all multiples of %d:" % (len(tiles), period))
    for t in sorted([x - t[0] // period * period for x in t] for t in tiles):
        print(t)
