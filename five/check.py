"""Common terminal certificate for 5-row LinkStones, n = 6k or 6k + 4.

From the repository root run python -I -B five/check.py (Python 3.10+).
Only the last seven columns need the one-vertex records. No external data.
"""
from functools import cache
from collections import Counter


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def cell(r, c):
    return 1 << (5*(c-1)+r-1)


def cells(*rc):
    return sum(cell(i//10, i%10) for i in rc)


def subsets(b):
    s = b
    while s:
        yield s
        s = (s-1) & b


def allsets(b):
    yield 0
    yield from subsets(b)


BOARD = (1 << 35) - 1
TOP = BOARD // 31


def adj(s):
    return ((s << 5) | (s >> 5) | ((s & ~TOP) >> 1) |
            ((s & ~(TOP << 4)) << 1)) & BOARD


def play(w, b, s):
    d = adj(s) & w
    return w ^ d, (b ^ s) | d


@cache
def losing(w, b):
    if b & ~adj(w):
        return False
    return all(not losing(*play(w, b, s)) for s in subsets(b))


Z = (False, frozenset())


@cache
def black(w, b, x):
    # x is a shared B and is not stored in b.
    if b & ~adj(w):
        return None
    a = any(losing(*play(w, b | x, s | x)) for s in allsets(b))
    children = {black(*play(w, b, s), x) for s in subsets(b)} - {None}
    if any(v <= a and c <= children for v, c in children):
        return None
    return a, frozenset(children)


@cache
def white(w, b, x):
    # x is a shared W and is not stored in w.
    if b & ~adj(w | x):
        return None
    g, h, c = {black(w, b, x)}, set(), set()
    for s in subsets(b):
        u, v = play(w, b, s)
        tag = black(u, v, x)
        g.add(tag)
        if adj(s) & x:
            h.add(tag)
        else:
            c.add(white(u, v, x))
    if Z in h:
        return None
    rec = tuple(frozenset(s - {None}) for s in (g, h, c))
    if any(all(a <= b for a, b in zip(child, rec)) for child in rec[2]):
        return None
    return rec


def front(o):
    return adj(o) & ~o


def step_at(o, move):
    require(move and not move & ~front(o), ("illegal", o, move))
    return o | move


def fresh(o, move):
    return front(step_at(o, move)) & ~front(o)


stats = Counter()
tags = set()


def check_piece(o, shift, early=False):
    x = cells(22 if early else 13)
    right = (BOARD ^ ((1 << 10)-1)) & ~o
    if early:
        right |= cells(22, 32, 52) & ~o
    if shift:
        require(o & cells(34) and not o & cells(23), "wrong shifted cut")
        right &= ~cells(23)
    b = front(o)
    w = BOARD & ~(o | b)
    inside = right & ~x
    outside = BOARD & ~(o | right)
    require(not (adj(w & inside) & outside or adj(b & inside) & w & outside),
            ("edge across cut", o, shift))
    typ = "gone" if o & x else "B" if b & x else "W"
    tags.add((typ, w & inside, b & inside))
    f = black if b & x else white
    if o & x:
        require(not losing(w & inside, b & inside), ("unresolved detached", o, shift))
    else:
        require(f(w & inside, b & inside, x) is None, ("unresolved cut", o, shift))
    stats["early" if early else "shift" if shift else "direct"] += 1


def terminal():
    # The only initial stone in columns 1..7 is 51. Instead of assuming
    # a particular exterior, allow any first attack in column 1.
    start = cells(51)
    for rest in allsets(cells(11, 21, 31)):
        a = start | cells(41) | rest
        step_at(a, cells(42))
        b = a | cells(42)
        # A stone just outside the left edge may expose any empty
        # site of column 1. No other extra frontier site is possible.
        extra = cells(11, 21, 31)
        for s in subsets((front(b) | extra) & ~b):
            if not s & fresh(a, cells(42)):
                continue
            o = b | s
            if o & cells(12):
                check_piece(o, False, True)
                continue
            if not o & cells(32):
                require(o & cells(43), "wrong trigger")
                if not o & cells(52):
                    require(cells(52) & front(o) & ~adj(BOARD & ~(o | front(o))),
                            "52 is not isolated")
                    stats["isolated"] += 1
                    continue
            move = cells(33, 43, 52) & ~o
            d = fresh(o, move)
            u = o | move
            require(not d & ~cells(23, 34, 44, 53), ("unexpected fresh", o, d))
            if not o & cells(32):
                require(not d & ~cells(23, 34), "wrong short branch")
            for t in subsets((front(u) | extra) & ~u):
                if not t & d:
                    continue
                v = u | t
                shift = not (o & cells(32) or t & cells(23))
                check_piece(v, shift)


def main():
    for n in range(1, 5):
        board = (1 << (5*n))-1
        def wins(j):
            occupied = 1 << j
            available = front(occupied) & board
            return losing(board & ~(occupied | available), available)
        opening = next((j for j in range(5*n) if wins(j)), None)
        require(opening is not None, ("short case", n))
        print("PASS", (5,n), "opening", (1+opening%5, 1+opening//5))
    first = cells(12)
    six = (1 << 30)-1
    b = front(first) & six
    require(losing(six & ~(first | b), b), "5 by 6 opening")
    print("PASS 5 by 6 opening (1,2)")
    terminal()
    require(set(stats) == {"early", "shift", "direct", "isolated"}, "missing branch")
    print("PASS terminal", dict(stats), "distinct local records checked", len(tags))


if __name__ == "__main__":
    main()
