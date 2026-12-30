"""A stand-alone proof checker for the four-row theorem (Python 3.10+).

The default mode checks three text tables. With --article the only input
is the two inline tables in the TeX source. Neither mode imports verify.py.
A board is two masks (white, black), four bits per column. A move is a mask.
"""
import argparse
from collections import Counter
from functools import cache
from pathlib import Path
from itertools import product
import csv
import re

ROOT = Path(__file__).resolve().parents[1]
FULL = "WWWW"


def need(test, what):
    if not test:
        raise ValueError(what)


def points(m):
    while m:
        bit = m & -m
        yield bit
        m -= bit


def subsets(m):
    part = m
    while part:
        yield part
        part = (part - 1) & m


def around(m):
    # No board-size assumption. The caller intersects with live vertices.
    low = ((1 << (4 * ((m.bit_length() + 3) // 4))) - 1) // 15
    return (m << 4) | (m >> 4) | ((m & (7*low)) << 1) | ((m & (14*low)) >> 1)


def play(pos, m):
    w, b = pos
    need(m != 0 and (m & b) == m, ("illegal move", pos, m))
    d = w & around(m)
    return w ^ d, (b ^ m) | d


@cache
def p(pos):
    """Finite minimax, with only the isolated black vertex shortcut."""
    w, b = pos
    if b & ~around(w):
        return False
    return all(not p(play(pos, m)) for m in subsets(b))


def word(pos):
    w, b = pos
    need(w & b == 0, "overlap")
    n = ((w | b).bit_length() + 3) // 4
    return "".join("W" if w >> i & 1 else "B" if b >> i & 1 else "-"
                   for i in range(4*n))


def masks(s):
    need(len(s) % 4 == 0 and set(s) <= set("WB-"), s)
    return tuple(sum(1 << i for i, col in enumerate(s) if col == t) for t in "WB")


def flip(s):
    return "".join(s[i:i+4][::-1] for i in range(0, len(s), 4))


# A fragment includes its distinguished vertex x. None denotes bottom.
ZERO, ONE = (0, frozenset()), (1, frozenset())


@cache
def signature(pos, x):
    w, b = pos
    need((w | b) & x, "missing root")
    if (b & ~x) & ~around(w):
        return None
    if b & x:
        bit = int(any(p(play(pos, m | x)) for m in (0, *subsets(b ^ x))))
        c = frozenset(signature(play(pos, m), x) for m in subsets(b ^ x)) - {None}
        if ZERO in c or (bit and ONE in c):
            return None
        return bit, c
    g, h, c = set(), set(), set()
    for m in (0, *subsets(b)):
        v, d = play(pos, m) if m else pos
        changed = signature((v & ~x, d | x), x)
        g.add(changed)
        if d & x:
            h.add(changed)
        elif m:
            c.add(signature((v, d), x))
    result = tuple(frozenset(t - {None}) for t in (g, h, c))
    if any(all(a <= b for a, b in zip(y, result)) for y in result[2]):
        return None
    return result


def rules(pairs, count):
    result = {}
    for line in pairs:
        left, right = [t.replace("/", "") for t in line.split()]
        need(left not in result and len(left) > 4, "rule")
        port = 1 << (len(left)-4)
        code = signature(masks(left), port)
        need(code is not None, "discarded interface")
        if left[-4] == "B":
            need(left[-4:] == "B---", "extra contact")
            need((right, code) in (("-", ZERO), ("B---", ONE)), line)
        else:
            need(left[-4] == right[-4] == "W", "white port")
            need(left[-4:].count("W") == right[-4:].count("W") == 1, "contact")
            need(signature(masks(right), 1 << (len(right)-4)) == code, line)
        result[left] = "" if right == "-" else right
    need(len(result) == count, "rewrite count")
    return result


def trim(s):
    while s.startswith("----"):
        s = s[4:]
    return s


def keep_tail(pos):
    w, b = pos
    if not b or b & ~around(w):
        return None
    fixed = w & ~around(w)
    w ^= fixed
    b &= ~around(fixed)
    # Keep the earliest occurrence of each singleton and all larger
    # supports that are not unions of the retained singletons.
    one = {}
    for point in points(b):
        target = w & around(point)
        if target.bit_count() == 1:
            one.setdefault(target, point)
    singles = sum(one)
    b = sum(one.values()) | sum(t for t in points(b) if around(t) & w & ~singles)
    # Flood in the graph with black-black edges removed, starting at the tip.
    if not b:
        return None
    width = (w | b).bit_length()
    need(width >= 4 and width % 4 == 0 and (w >> (width-4)) == 15,
         "lost last full column")
    q = 1 << (w.bit_length()-1)
    while True:
        extended = q | (around(q) & w) | (around(q & w) & b)
        if extended == q:
            break
        q = extended
    # Even the union of the detached components is checked by minimax.
    if not p((w & ~q, b & ~q)):
        return None
    return trim(word((w & q, b & q)))


def cuts(s, substitutions):
    for left, right in substitutions.items():
        if not s.startswith(left):
            continue
        suffix = s[len(left):]
        if len(suffix) < 4:
            continue
        # In a white rewrite other boundary B cells may face B or holes.
        # All edges between private vertices must be absent or B--B.
        if left[-4] == "W" and any(
                side[-4+i] == "B" and suffix[i] == "W"
                for side in (left, right) for i in (1, 2, 3)):
            continue
        yield left, trim(right + suffix)


def rank(s):
    return len(s) - s.count("-"), len(s)


def reduce_to(pos, goals, substitutions):
    """Return the matched word and a checked rewrite path, if one exists."""
    s = keep_tail(pos)
    if s is None:
        return None
    if s in goals:
        return s, ()
    for pattern, new in cuts(s, substitutions):
        need(rank(new) < rank(s), "rewrite rank")
        found = reduce_to(masks(new), goals, substitutions)
        if found is not None:
            return found[0], (pattern,) + found[1]
    return None


def certify(pos, goal, substitutions):
    found = reduce_to(pos, (goal, flip(goal)), substitutions)
    need(found is not None, ("failed reduction", word(pos), goal))
    return found[1]


def coords(text):
    parts = text.split()
    need(parts and len(parts) == len(set(parts)), "empty or repeated")
    mask = 0
    for t in parts:
        match = re.fullmatch(r"\(([1-4]),([1-9][0-9]*)\)", t)
        need(match, t)
        r, c = map(int, match.groups())
        mask |= 1 << (4*(c-1) + r-1)
    return mask


def opening(n, row, col):
    cell = 1 << (4*(col-1) + row-1)
    board = (1 << (4*n)) - 1
    need(cell & board, "off board")
    b = around(cell) & board
    return board ^ cell ^ b, b


def article_tables():
    """Transcribe only Appendix A. Any missing or duplicate ID is an error."""
    source = (ROOT / "paper/linkstones.tex").read_text("utf-8")
    families = re.findall(r"\\textsf\{(\d+)\}&\\code\{([WB/\-]+\+[1-5])\}", source)
    need(sorted(int(i) for i, s in families) == list(range(1, 57)), "family IDs")
    entries = []
    for line in source.splitlines():
        if r"\(\longrightarrow\)" in line:
            found = re.fullmatch(r"\\textsf\{(\d+)\} &\\code\{([WB/\-]+)\} "
                                 r"&\\\(\\longrightarrow\\\)&"
                                 r"(?:\\code\{([WB/\-]+)\}|\\\(\\varnothing\\\))"
                                 r"\\\\", line)
            need(found, ("rule transcription", line))
            i, left, right = found.groups()
            entries.append((int(i), left + " " + (right or "-")))
    ids = [i for i, _ in entries]
    need(ids == [1, 2, 4, 6, 8, 9, 11, 13, 14, 15, 16, 18], "rule IDs")
    indexed = dict(families)
    return [indexed[str(i)] for i in range(1, 57)], [line for _, line in entries]


def find_all(families, unseen, substitutions):
    """Search for witnesses from scratch using only the two printed tables."""
    usage, costs = Counter(), Counter()
    for i, (s, r) in families.items():
        goals = {}
        for t, q in families.values():
            for d in range(3):
                if (r-d-q) % 5 == 0:
                    goal = t + FULL*(3-d)
                    goals[goal] = goals[flip(goal)] = d
        start = masks(s + FULL*3)
        for a in subsets(start[1]):
            middle = play(start, a)
            for b in subsets(middle[1]):
                end = play(middle, b)
                result = reduce_to(end, goals, substitutions)
                if result is not None:
                    match, path = result
                    need(rank(match)[0] <= rank(word(end))[0] < rank(word(start))[0], "size")
                    unseen.remove((i, a))
                    costs[goals[match]] += 1
                    usage.update(path)
                    break
            else:
                raise ValueError(("no reply", i, a))
    need(not unseen and sum(costs.values()) == 1944, "incomplete reply search")
    print("PASS from TeX alone: 56 families, 32 bases,", sum(costs.values()), "replies")
    print("Tail consumption:", sorted(costs.items()), "rules used:", len(usage))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--article", action="store_true", help="search from the TeX tables alone")
    args = parser.parse_args()
    if args.article:
        lines, pairs = article_tables()
    else:
        lines = (ROOT / "families.txt").read_text("ascii").splitlines()
        pairs = (ROOT / "supplement/interfaces.txt").read_text("ascii").splitlines()
    families = {}
    for i, line in enumerate(lines, 1):
        s, r = line.split("+")
        s = s.replace("/", "")
        need(word(masks(s)) == s and not s.endswith(FULL), i)
        need(1 <= int(r) <= 5 and "B" in s, i)
        families[i] = s, int(r)
    need(len(set(families.values())) == len(families) == 56, "families")
    counts = Counter(s.count("B") for s, _ in families.values())
    need(counts == {2: 4, 3: 12, 4: 20, 5: 5, 6: 10, 7: 4, 8: 1}, "black counts")
    for n, i, r, c in [(4,14,1,1), (5,24,1,2), (6,34,1,3), (7,45,2,4), (8,25,1,2)]:
        s, t = families[i]
        need(c < n and word(opening(n,r,c)) == flip(s + FULL*t), ("opening", n))
    # Independent small-board tests also prove the two optimality statements.
    for n in range(1, 8):
        wins = [(r,c) for r,c in product(range(1,5),range(1,n+1)) if p(opening(n,r,c))]
        columns = sorted({c for r,c in wins})
        need(len(wins) == (0,0,2,16,6,8,4)[n-1], n)
        need(columns == ([],[],[2],[1,2,3,4],[2,3,4],[3,4],[4])[n-1], n)
        if n == 3:
            need(wins == [(1,2),(4,2)], n)
        print("n =", n, "winning cells =", len(wins), "columns =", columns)
    bases = 0
    unseen = set()
    for i, (s,r) in families.items():
        if r < 3:
            need(p(masks(s + FULL*r)), ("base",i))
            bases += 1
        unseen.update((i,m) for m in subsets(masks(s)[1]))
    need(bases == 32 and len(unseen) == 1944, "obligation counts")
    if args.article:
        return find_all(families, unseen, rules(pairs, 12))
    substitutions = rules(pairs, 18)
    # The original checker prioritizes longer contacts of type B. Test
    # these, then replay the same certificate without six compound rules.
    longest = dict(sorted(substitutions.items(), key=lambda pair: -len(pair[0])))
    small = {key: value for k, (key, value) in enumerate(substitutions.items(), 1)
             if k not in (3, 5, 7, 10, 12, 17)}
    usage, alternate, costs = Counter(), Counter(), Counter()
    with (ROOT / "replies.tsv").open(encoding="utf-8-sig", newline="") as f:
        records = csv.reader(f, delimiter="\t")
        next(records)
        for line, (i, first, second, j, d) in enumerate(records, 2):
            i, j, d = int(i), int(j), int(d)
            s,r = families[i]
            t,q = families[j]
            a,b = coords(first), coords(second)
            need((i,a) in unseen and d in (0,1,2), line)
            unseen.remove((i,a))
            need((r-d-q) % 5 == 0, ("residue",line))
            start = s + FULL*3
            end = play(play(masks(start), a), b)
            goal = t + FULL*(3-d)
            need(rank(goal)[0] <= rank(word(end))[0] < rank(start)[0], ("size",line))
            usage.update(certify(end, goal, longest))
            alternate.update(certify(end, goal, small))
            costs[d] += 1
    need(not unseen, "missing first move")
    need(set(usage) == set(substitutions), "full rule coverage")
    need(set(alternate) == set(small), "reduced rule coverage")
    need(costs == {0:407, 1:955, 2:582}, "costs")
    need(sum(usage.values()) == 240 and sum(alternate.values()) == 246, "rule totals")
    print("PASS", len(families), "families,", bases, "bases,", sum(costs.values()),
          "pairs,", len(usage), "different rules,", sum(usage.values()), "rewrites")
    print("Tail consumption:", sorted(costs.items()))
    print("Second pass:", len(alternate), "different rules,", sum(alternate.values()), "rewrites")


if __name__ == "__main__":
    main()
