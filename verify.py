"""Check the 4-by-n LinkStones proof. Python 3.10+, standard library only.

The only certificate input is families.txt. No learned or searched outcomes
are imported. A vertex has number 4*column + row, both indices zero-based.
See paper/linkstones.tex for the proofs of the reduction and extension rules.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import argparse
import csv
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


EMPTY = frozenset()


@cache
def near(p):
    return frozenset(q for q in (p - 4, p + 4, p - 1, p + 1)
                     if q >= 0 and (abs(q - p) == 4 or q // 4 == p // 4))


def neighbors(cells):
    return EMPTY.union(*(near(p) for p in cells))


def moves(b):
    ordered = sorted(b)
    for k in range(1, len(b) + 1):
        for move in combinations(ordered, k):
            yield frozenset(move)


def play(w, b, move):
    exposed = w & neighbors(move)
    return w - exposed, (b - move) | exposed


def components(w, b):
    """Connected components after erasing all black-to-black edges."""
    unseen = set(w | b)
    while unseen:
        p = unseen.pop()
        component, todo = {p}, [p]
        while todo:
            p = todo.pop()
            more = near(p) & unseen
            if p in b:
                more = more & w
            component.update(more)
            unseen.difference_update(more)
            todo.extend(more)
        yield w & component, b & component


def finite(w, b):
    """True = P. No signature rules, periodicity or table used here."""
    if not b:
        return True
    if any(not near(p) & w for p in b):
        return False
    return all(finite_part(v, d) for v, d in components(w, b) if d)


@cache
def finite_part(w, b):
    return not any(finite(*play(w, b, move)) for move in moves(b))


# Single shared vertex. None denotes a side winning for the mover
# in EVERY outside context. All other codes are immutable tuples.
ZERO = (False, EMPTY)
ONE = (True, EMPTY)


@cache
def black(w, b, x):
    """x is shared, black and not listed in either private set."""
    if any(not near(p) & w for p in b):
        return None
    can_take = finite(*play(w, b, {x}))
    waiting = set()
    for move in moves(b):
        if not can_take:
            can_take = finite(*play(w, b, move | {x}))
        sub = black(*play(w, b, move), x)
        if sub is not None:
            waiting.add(sub)
    if ZERO in waiting or (can_take and ONE in waiting):
        return None
    return can_take, frozenset(waiting)


@cache
def white(w, b, x):
    """x is shared, white and omitted from w. Order is (G, H, C)."""
    if any(not near(p) & (w | {x}) for p in b):
        return None
    forced, hit, waiting = {black(w, b, x)}, set(), set()
    for move in moves(b):
        v, d = play(w, b, move)
        code = black(v, d, x)
        forced.add(code)
        if near(x) & move:
            hit.add(code)
        else:
            waiting.add(white(v, d, x))
    label = tuple(frozenset(s - {None}) for s in (forced, hit, waiting))
    if any(all(part <= ours for part, ours in zip(sub, label)) for sub in label[2]):
        return None
    return label


def decode(prefix):
    cols = prefix.split("/")
    require(all(len(c) == 4 and set(c) <= set("WB-") for c in cols), prefix)
    s = "".join(cols)
    return tuple(frozenset(i for i, a in enumerate(s) if a == color) for color in "WB")


def width(w, b):
    return max(w | b, default=-1) // 4 + 1


def word(w, b):
    def cell(i):
        return "W" if i in w else "B" if i in b else "-"
    return "/".join("".join(cell(i) for i in range(j, j + 4))
                    for j in range(0, 4 * width(w, b), 4))


def shift(s, delta):
    return frozenset(p + delta for p in s)


def mirror(s):
    return frozenset(4 * (p // 4) + 3 - p % 4 for p in s)


def canonical(w, b):
    def key(pair):
        return tuple(sorted(pair[0], reverse=True)), tuple(sorted(pair[1], reverse=True))
    return min((w, b), (mirror(w), mirror(b)), key=key)


def realize(prefix, length):
    w, b = decode(prefix)
    first = width(w, b) * 4
    return w | frozenset(range(first, first + 4 * length)), b


@cache
def replacements():
    # These are *candidates*. Each interface is checked when used.
    choices = {}
    for text in ("W---", "WB--", "WWB-/WWB-/WB--"):
        w, b = decode(text)
        x = 4 * (width(w, b) - 1)
        require(x in w, "missing port")
        code = white(w - {x}, b, x)
        if code is not None:
            choices.setdefault(code, (shift(w, -x), shift(b, -x)))
    return choices


@cache
def shorten(w, b):
    """None = certainly N. Otherwise keep the suffix at its original indices."""
    for j in range(width(w, b) - 2, 0, -1):
        col = frozenset(range(4 * j, 4 * j + 4))
        if w & col or len(b & col) != 1:
            continue
        x, = b & col
        left = frozenset(range(4 * j))
        code = black(w & left, b & left, x)
        if code is None:
            return None
        if code in (ZERO, ONE):
            return w - left, b - left - ({x} if code == ZERO else EMPTY)
    for j in range(1, width(w, b) - 1):
        x = 4 * j
        col = frozenset(range(x, x + 4))
        left = frozenset(range(x + 4))
        if w & col != {x} or neighbors(b & col) & (w - left):
            continue
        code = white((w & left) - {x}, b & left, x)
        if code is None:
            return None
        if code not in replacements():
            continue
        u, v = (shift(s, x) for s in replacements()[code])
        if min(u | v) < 0 or neighbors(v) & (w - left):
            continue
        old = (w | b) & left
        if len(u | v) > len(old) or (len(u | v) == len(old) and min(u | v) < 4):
            continue
        require(u & col == {x} and u | v <= left and not u & v, "invalid substitution")
        return (w - left) | u, (b - left) | v
    return w, b


def simplify_black(w, b):
    """A support generated by singletons adds no new union."""
    singletons = {}
    for p in sorted(b):
        adjacent = near(p) & w
        if len(adjacent) == 1:
            singletons.setdefault(next(iter(adjacent)), p)
    covered = frozenset(singletons)
    return frozenset(singletons.values()) | frozenset(
        p for p in b if (near(p) & w) - covered)


def normalize(w, b):
    """Return a constant outcome, or (prefix, number of full columns)."""
    while True:
        require(not w & b, "overlap")
        if not b:
            return True
        if b - neighbors(w):
            return False
        fixed = w - neighbors(w)
        w, b = w - fixed, b - neighbors(fixed)
        if not b:
            return True
        b = simplify_black(w, b)
        tip = max(w | b)
        require(tip % 4 == 3 and set(range(tip - 3, tip + 1)) <= w, "lost full end")
        tail = None
        for u, v in components(w, b):
            if tip in u:
                tail = u, v
            elif not finite(u, v):
                return False
        require(tail is not None, "lost component")
        w, b = tail
        if not b:
            return True
        offset = (min(w | b) // 4) * 4
        w, b = shift(w, -offset), shift(b, -offset)
        short = shorten(w, b)
        if short is None:
            return False
        if short == (w, b):
            break
        rank = (len(short[0] | short[1]), -(min(short[0] | short[1]) // 4))
        require(rank < (len(w | b), 0), "nondecreasing reduction")
        w, b = short
    n = width(w, b)
    last_partial = max(i for i in range(4 * n) if i not in w) // 4
    stop = 4 * (last_partial + 1)
    prefix = word(*canonical(w & frozenset(range(stop)), b))
    h = n - last_partial - 1
    require(h >= 1 and width(*decode(prefix)) == last_partial + 1, "invalid end")
    return prefix, h


def state(prefix, h):
    return prefix, (h - 1) % 5 + 1


def read_table():
    rows = []
    for line in Path(__file__).with_name("families.txt").read_text("ascii").splitlines():
        prefix, h = line.split("+")
        row = prefix, int(h)
        require(1 <= row[1] <= 5 and word(*decode(prefix)) == prefix, line)
        require(prefix.split("/")[-1] != "WWWW", "redundant suffix")
        require(row not in rows, "duplicate family")
        rows.append(row)
    return rows


def opening(n, row, col):
    p = 4 * (col - 1) + row - 1
    board = frozenset(range(4 * n))
    require(p in board, "off board")
    b = board & near(p)
    return board - b - {p}, b


FIRST = {0: (1, 2), 1: (1, 3), 2: (2, 4), 3: (1, 2), 4: (1, 1)}


def check_openings(rows):
    for n in (1, 2):
        for r in range(1, 5):
            for c in range(1, n + 1):
                require(not finite(*opening(n, r, c)), (n, r, c))
    require(finite(*opening(3, *FIRST[3])), "n=3")
    for n in range(4, 9):
        r, c = FIRST[n % 5]
        # All later columns are white and cannot affect the opening.
        w, b = opening(n, r, c)
        edge = 4 * (c + 1)
        require(set(range(edge, 4 * n)) <= w, "opening suffix")
        prefix = word(*canonical(w & frozenset(range(edge)), b))
        row = state(prefix, n - c - 1)
        require(row in rows and n - c - 1 >= 1, ("missing opening", row))
        print(f"n={n}+5t  first=({r},{c})  family={rows.index(row)+1}")


def certify_pair(row, move, reply, padding):
    """Replay both moves BEFORE reducing. The tail may have any length >= 3."""
    prefix, h = row
    w, b = realize(prefix, padding)
    require(move and move <= b, "illegal first move")
    s, t = play(w, b, move)
    require(reply and reply <= t, "illegal reply")
    u, v = play(s, t, reply)
    result = normalize(u, v)
    if isinstance(result, bool):
        return None   # Only accept explicit links back to the table.
    target, length = result
    cost = padding - length
    require(cost in (0, 1, 2), "unexpected change in tail")
    a, d = realize(target, length)
    require(len(a | d) <= len(u | v) < len(w | b), "rank did not decrease")
    return state(target, h - cost), cost


def find_reply(row, move, targets):
    s, t = play(*realize(row[0], 3), move)
    # A search shortcut only. Every accepted witness is replayed from scratch.
    mandatory = t - neighbors(s)
    for reply in moves(t):
        if not mandatory <= reply:
            continue
        u, v = play(s, t, reply)
        if any(not near(p) & u for p in v):
            continue
        pair = certify_pair(row, move, reply, 3)
        if pair is not None and pair[0] in targets:
            return reply, pair
    raise ValueError(("unanswered", row, sorted(move)))


def coords(move):
    return " ".join(f"({p % 4 + 1},{p // 4 + 1})" for p in sorted(move))


def opening_lines(n, rows):
    """Give actual board coordinates, in the orientation of the theorem."""
    if n <= 2:
        for r in range(1, 5):
            for c in range(1, n + 1):
                w, b = opening(n, r, c)
                reply = next(m for m in moves(b) if finite(*play(w, b, m)))
                yield f"({r},{c}) -> {coords(reply)}"
        return
    r, c = FIRST[n % 5]
    yield f"4x{n}  first=({r},{c})"
    if n <= 7:
        w, b = opening(n, r, c)
        for move in moves(b):
            s, t = play(w, b, move)
            reply = next(m for m in moves(t) if finite(*play(s, t, m)))
            yield f"{coords(move)} -> {coords(reply)}"
        return
    # Do not allocate n columns. Only the first c+1 and the residue matter.
    w, b = opening(c+1, r, c)
    a, d = canonical(w, b)
    orient = mirror if (a, d) != (w, b) else frozenset
    row = state(word(a, d), n-c-1)
    require(row in rows and n-c-1 >= 3, "missing initial row")
    for move in moves(b):
        reply, (target, _) = find_reply(row, orient(move), set(rows))
        yield f"{coords(move)} -> {coords(orient(reply))}   [family {rows.index(target)+1}]"


HEADER = ["family (tail >= 3)", "move (row,column)", "reply (row,column)", "target family", "full columns consumed"]


def read_replies(path):
    with path.open(encoding="utf-8-sig", newline="") as file:
        reader = csv.reader(file, delimiter="\t")
        require(next(reader) == HEADER, "column names")
        return list(reader)


def verify(rows, check_padding=False, show=0, replay=None, save=None):
    targets = set(rows)
    stats = Counter()
    witnesses = []

    for i, (prefix, h) in enumerate(rows, 1):
        if h <= 2:
            require(finite(*realize(prefix, h)), ("finite base", i))
            stats["bases"] += 1
        # The remaining cases have >=3 full columns and residue h.
        if i == show:
            print(f"family {i}  {prefix}  h = {h if h >= 3 else h + 5} + 5t")
        for move in moves(decode(prefix)[1]):
            if replay is None:
                reply, (target, cost) = find_reply((prefix, h), move, targets)
            else:
                j = len(witnesses)
                require(j < len(replay) and len(replay[j]) == 5, ("missing pair", j+1))
                reply = frozenset(4*(int(c)-1)+int(r)-1 for r, c in
                                  re.findall(r"\(([1-4]),([1-9][0-9]*)\)", replay[j][2]))
                pair = certify_pair((prefix, h), move, reply, 3)
                require(pair is not None and pair[0] in targets, ("bad pair", j+1))
                target, cost = pair
            entry = [str(i), coords(move), coords(reply), str(rows.index(target)+1), str(cost)]
            if replay is not None:
                require(entry == replay[len(witnesses)], ("wrong entry", i, coords(move)))
            witnesses.append(entry)
            if check_padding:
                longer = (h if h >= 3 else h + 5) + 5
                again = certify_pair((prefix, h), move, reply, longer)
                require(again == (target, cost), ("padding disagreement", i))
            stats["pairs"] += 1
            stats[f"cost_{cost}"] += 1
            if i == show:
                print(coords(move), "->", coords(reply), "-> family",
                      rows.index(target)+1, f"(h-{cost})")
    if replay is not None:
        require(len(witnesses) == len(replay), "extra rows")
    if save is not None:
        with save.open("x", encoding="utf-8-sig", newline="") as file:
            writer = csv.writer(file, delimiter="\t", lineterminator="\n")
            writer.writerows([HEADER, *witnesses])
    print("verified", len(rows), "families", dict(stats))
    return stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--padding", action="store_true", help="also replay on longer tails")
    parser.add_argument("--show", type=int, default=0, help="print replies in family coordinates")
    parser.add_argument("--opening", type=int, help="print opening responses in board coordinates")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", type=Path, help="check supplied pairs directly without searching")
    mode.add_argument("--save", type=Path, help="save certified pairs to a new TSV file")
    args = parser.parse_args()
    table = read_table()
    require(0 <= args.show <= len(table), "bad row number")
    check_openings(table)
    supplied = read_replies(args.replay) if args.replay else None
    verify(table, args.padding, args.show, supplied, args.save)
    if args.opening is not None:
        require(args.opening >= 1, "n must be positive")
        print("Board coordinates (row,column), opponent move -> response")
        for line in opening_lines(args.opening, table):
            print(line)
