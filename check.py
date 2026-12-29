"""Checks the results from the definition. Needs only Python 3.8 or newer.

    python check.py          all lists with gaps up to 60, about 15 seconds
    python check.py 130      all lists with gaps up to 130, about 5 minutes

It ends with ALL CHECKS PASSED, or stops with an error and exit code 1.
"""
import copy
import json
import os
import sys
from math import gcd

import tilings


class Wrong(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Wrong(text)


def no_double_keys(pairs):
    need(len({k for k, _ in pairs}) == len(pairs), "a record has the same field twice")
    return dict(pairs)


def read(text):
    return json.loads(text, object_pairs_hook=no_double_keys)


def positive(x):
    return type(x) is int and x > 0         # so True and 1.0 are not accepted


def check_fields(data, size, name):
    """The form of a data file: a list of records {gaps, size, tiles} with positive sizes and no empty parts."""
    need(type(data) is list and data, name + ": not a list, or empty")
    for e in data:
        need(type(e) is dict and set(e) == {"gaps", size, "tiles"}, name + ": wrong fields in a record")
        need(type(e["gaps"]) is list and e["gaps"] and all(map(positive, e["gaps"])), name + ": wrong gaps")
        need(positive(e[size]), "%s: %s: wrong %s" % (name, e["gaps"], size))
        need(type(e["tiles"]) is list and e["tiles"] and all(type(t) is list for t in e["tiles"]),
             "%s: %s: wrong tiles" % (name, e["gaps"]))


def check_tiles(gaps, size, tiles):
    """At least one tile, all tiles have the right gaps, and together they have as many points as they should."""
    need(positive(size) and len(tiles) > 0, "%s: empty" % (gaps,))
    need(len(tiles) * (len(gaps) + 1) == size, "%s: wrong number of tiles" % (gaps,))
    for t in tiles:
        need(all(type(x) is int for x in t), "%s: not an integer in %s" % (gaps, t))
        need(sorted(b - a for a, b in zip(t, t[1:])) == sorted(gaps), "%s: wrong gaps in %s" % (gaps, t))


def check_periodic(gaps, period, tiles):
    """The tiles, moved by all multiples of period, cover every integer exactly once."""
    check_tiles(gaps, period, tiles)
    need(len({x % period for t in tiles for x in t}) == period, "%s: overlap or hole" % (gaps,))


def check_interval(gaps, length, tiles):
    """The tiles cover 0, 1, ..., length-1 exactly once."""
    check_tiles(gaps, length, tiles)
    need(sorted(x for t in tiles for x in t) == list(range(length)), "%s: not an interval" % (gaps,))


# The small lists whose stored tiling has period 8r. All others have period 4r.
PERIOD_8R = [(1, 2, 5), (1, 3, 5), (3, 4, 5), (2, 4, 7), (3, 6, 7)]


def check_small(data):
    """small-lists.json: exactly the 60 lists that the proof leaves to this file, each with a correct tiling."""
    check_fields(data, "period", "small-lists.json")
    want = [(p, q, r) for r in (5, 7, 11) for q in range(1, r) for p in range(1, q + 1)
            if p + q != r and (p < q or r == 5)]
    need(len(want) == 60 and sorted(tuple(e["gaps"]) for e in data) == sorted(want), "small-lists.json: wrong lists")
    for e in data:
        g = tuple(e["gaps"])
        need(e["period"] == (8 if g in PERIOD_8R else 4) * g[2], "%s: wrong period" % (g,))
        check_periodic(g, e["period"], e["tiles"])


def splits(q, k, l):
    """Is q a sum of numbers from k+1 to k+l+1?"""
    good = [True] + [False] * q
    for n in range(1, q + 1):
        good[n] = any(m <= n and good[n - m] for m in range(k + 1, k + l + 2))
    return good[q]


def check_two(data):
    """two-lengths.json: exactly the lists with k, l <= 4 that the ranges in Theorem 2 leave open."""
    check_fields(data, "length", "two-lengths.json")
    want = set()
    for k in range(1, 5):
        for l in range(1, 5):
            for q in range(1, k * (k + 1)):
                for p in range(1, l * (l + 1)):
                    if gcd(p, q) == 1 and not splits(q, k, l) and not splits(p, l, k):
                        want.add(tuple(sorted([p] * k + [q] * l)))
    need(sorted(tuple(e["gaps"]) for e in data) == sorted(want), "two-lengths.json: wrong lists")
    for e in data:
        check_interval(e["gaps"], e["length"], e["tiles"])
    return len(want)


def check_patterns(patterns):
    """Every pattern uses each cell (column, height mod H) once, and H divides 8."""
    size = dict(chain3=3, chain4=4, triangle=6, sum2=2, sum3=3, double2=2, double3=3)
    need(set(patterns) == set(size), "patterns missing")
    for kind, (H, tiles) in patterns.items():
        need(8 % H == 0, kind + ": height does not divide 8")
        cells = sorted((c, h % H) for t in tiles for c, h in t)
        need(cells == [(c, h) for c in range(size[kind]) for h in range(H)], kind + ": overlap or hole")
        # the gaps, with p, q, r as independent directions
        P, Q, R = (1, 0, 0), (0, 1, 0), (0, 0, 1)
        if kind.startswith("sum"):          # q = r - p
            Q = (-1, 0, 1)
        if kind.startswith("double"):       # q = r
            Q = R
        if kind in ("chain3", "chain4", "triangle"):
            cols = {"chain3": [(0, 0), (1, 0), (1, 1)], "chain4": [(0, 0), (1, 0), (1, 1), (2, 1)],
                    "triangle": [(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (2, 2)]}[kind]
            need([a * 1000 + b for a, b in cols] == tilings.columns(kind, 1000, 1), kind + ": wrong columns")
        else:
            cols = [(i, 0) for i in range(size[kind])]
        for t in tiles:
            v = [cols[c] + (h,) for c, h in t]
            steps = sorted(tuple(b - a for a, b in zip(x, y)) for x, y in zip(v, v[1:]))
            need(steps == sorted([P, Q, R]), kind + ": wrong step")


def check_all(limit, small):
    n = 0
    for r in range(1, limit + 1):
        for q in range(1, r + 1):
            for p in range(1, q + 1):
                period, tiles = tilings.tiling(p, q, r, small)
                need(period == 8 * r, "%s: wrong period" % ((p, q, r),))
                check_periodic((p, q, r), period, tiles)
                n += 1
    return n


def damage_tests(small, two):
    """Damages the input in many ways and makes sure that each damage is found."""
    count = 0
    for test, data, size in ((check_small, small, "period"), (check_two, two, "length")):
        i = next(i for i, e in enumerate(data) if len(e["tiles"]) >= 3)     # a record with several tiles
        g, n, tiles = data[i]["gaps"], data[i][size], data[i]["tiles"]
        t = tiles[0]

        def tiles_with(new):
            return dict(data[i], tiles=[new] + tiles[1:])

        records = {
            "no tiles": dict(data[i], tiles=[]),
            "no tiles, size 0": {"gaps": g, size: 0, "tiles": []},
            "no tiles, negative size": {"gaps": g, size: -n, "tiles": []},
            "size 0": dict(data[i], **{size: 0}),
            "negative size": dict(data[i], **{size: -n}),
            "double size": dict(data[i], **{size: 2 * n}),
            "size + 1": dict(data[i], **{size: n + 1}),
            "size not an integer": dict(data[i], **{size: float(n)}),
            "size is text": dict(data[i], **{size: str(n)}),
            "size is null": dict(data[i], **{size: None}),
            "tiles are null": dict(data[i], tiles=None),
            "tiles are text": dict(data[i], tiles="none"),
            "empty tile": tiles_with([]),
            "tile is null": tiles_with(None),
            "tile with one point": tiles_with(t[:1]),
            "point lost": tiles_with(t[:-1]),
            "point double": tiles_with(t + t[-1:]),
            "point moved": tiles_with(t[:1] + [t[1] + 1] + t[2:]),
            "points reversed": tiles_with(t[::-1]),
            "points not integers": tiles_with([float(x) for x in t]),
            "point is true": tiles_with([True] + t[1:]),
            "tile moved": tiles_with([x + 1 for x in t]),
            "tile lost": dict(data[i], tiles=tiles[1:]),
            "tile double": dict(data[i], tiles=[t] + tiles),
            "tile replaced by another": tiles_with(tiles[1]),
            "no gaps": dict(data[i], gaps=[]),
            "gaps are null": dict(data[i], gaps=None),
            "gap 0": dict(data[i], gaps=[0] + g[1:]),
            "gap negative": dict(data[i], gaps=[-g[0]] + g[1:]),
            "gap changed": dict(data[i], gaps=[g[0] + 1] + g[1:]),
            "gap not an integer": dict(data[i], gaps=[float(g[0])] + g[1:]),
            "gap is true": dict(data[i], gaps=[True] + g[1:]),
            "gaps in another order": dict(data[i], gaps=g[::-1]),
            "gap lost": dict(data[i], gaps=g[1:]),
            "extra field": dict(data[i], note="x"),
            "record is empty": {},
            "record is null": None,
        }
        for key in data[i]:
            records["field lost: " + key] = {k: x for k, x in data[i].items() if k != key}
        other = (i + 1) % len(data)
        files = {"empty file": [], "null": None, "text": "x", "not a list": {"records": data},
                 "record lost": data[:i] + data[i + 1:], "record double": data + [data[i]],
                 "record replaced by another": data[:i] + [data[other]] + data[i + 1:]}
        for name, bad in records.items():
            files[name] = data[:i] + [bad] + data[i + 1:]
        for j, e in enumerate(data):        # every single record made empty
            files["empty record %d" % j] = data[:j] + [{"gaps": e["gaps"], size: 0, "tiles": []}] + data[j + 1:]
        for name, bad in files.items():
            try:
                test(copy.deepcopy(bad))
            except Wrong:
                count += 1
            else:
                raise Wrong("this damage was not found: " + name)
        test(copy.deepcopy(data[::-1]))     # another order of the records is no damage
    try:
        read('{"gaps": [1], "gaps": [2]}')
    except Wrong:
        count += 1
    else:
        raise Wrong("a double field was not found")
    for kind in tilings.PATTERNS:           # move every single point of every pattern, one at a time
        for i, t in enumerate(tilings.PATTERNS[kind][1]):
            for j in range(4):
                for dc, dh in ((0, 1), (0, -1), (1, 0), (-1, 0)):
                    bad = copy.deepcopy(tilings.PATTERNS)
                    c, h = t[j]
                    bad[kind][1][i][j] = (c + dc, h + dh)
                    try:
                        check_patterns(bad)
                    except (Wrong, IndexError):
                        count += 1
                    else:
                        raise Wrong("a damaged pattern was not found: " + kind)
    return count


def main():
    args = sys.argv[1:] or ["60"]
    if len(args) != 1 or not args[0].isdecimal() or int(args[0]) < 11:
        sys.exit("Usage: python check.py 60   (a number from 11 on)")
    limit = int(args[0])
    here = os.path.dirname(os.path.abspath(__file__))
    try:
        data = []
        for name in ("small-lists.json", "two-lengths.json"):
            with open(os.path.join(here, name), encoding="utf-8") as f:
                data.append(read(f.read()))
        small, two = data
        check_patterns(tilings.PATTERNS)
        print("The 7 patterns are correct.")
        check_small(small)
        print("small-lists.json: 60 lists, all tilings correct.")
        print("two-lengths.json: %d lists, all tilings correct." % check_two(two))
        print("%d damaged copies of the input were tried. All were rejected." % damage_tests(small, two))
        print("Building the tilings for all lists with gaps up to %d ..." % limit, flush=True)
        n = check_all(limit, {tuple(e["gaps"]): (e["period"], e["tiles"]) for e in small})
        print("%d lists, all tilings correct, each with period 8 times the largest gap." % n)
    except Wrong as e:
        sys.exit("WRONG: %s" % e)
    except (OSError, ValueError, KeyError, TypeError, IndexError, AttributeError) as e:
        sys.exit("WRONG: cannot use the input files (%s: %s)" % (type(e).__name__, e))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
