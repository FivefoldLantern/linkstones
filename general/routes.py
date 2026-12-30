"""Geometric proof certificates for LinkStones. Python 3.10+, standard library.

python -I -B general/routes.py 6 11
python -I -B general/routes.py --test
Coordinates are (row, column), from 1, after orienting the shorter side vertically.
No search result on a finite range is used to infer a congruence family.
"""
import argparse
from itertools import combinations
from collections import Counter


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dist(x, y):
    return abs(x[0] - y[0]) + abs(x[1] - y[1])


class Board:
    def __init__(self, m, n):
        require(3 <= m <= n, "expected 3 <= m <= n")
        self.m, self.n = m, n

    def contains(self, vertex):
        r, c = vertex
        return 1 <= r <= self.m and 1 <= c <= self.n

    def near(self, vertex):
        r, c = vertex
        return {v for v in ((r+1,c), (r-1,c), (r,c+1), (r,c-1)) if self.contains(v)}

    def frontier(self, occupied):
        return set().union(*(self.near(v) for v in occupied)) - occupied

    def ray(self, start, dr, dc):
        # One step diagonally, or two horizontally when the row would
        # leave the board. Stop on reaching the target side.
        r, c = start
        target = self.n if dc > 0 else 1
        route = [start]
        while c != target:
            if not 1 <= r + dr <= self.m:
                c += 2*dc
                dr = -dr
            else:
                r += dr
                c += dc
            require(self.contains((r,c)), ("bad landing", start, dr, dc, r, c))
            route.append((r,c))
        require(r in (1,self.m), ("missed corner", start, dr, dc))
        return route

    def check_path(self, occupied, path):
        """Return the initial playable cells certified by this path.

        The first list entry is the most recent marker in the given
        occupied set. In particular, a reset uses the entire new set.
        """
        require(len(path) >= 2 and path[0] in occupied, "invalid root")
        started = set(occupied)
        require(all(self.contains(v) for v in started), "outside board")
        exposed = self.frontier(started)
        first = exposed & self.near(path[1])
        require(first, ("empty guard", path))
        for j, v in enumerate(path[1:], 1):
            require(self.contains(v), "outside path")
            require(all(dist(v, old) > j for old in occupied), ("initial distance", path, j))
            require(all(dist(v, path[i]) > j-i for i in range(1,j)),
                    ("trajectory distance", path, j))
            extra = self.near(v) - started - exposed
            target = self.near(path[j+1]) if j+1 < len(path) else set()
            require(extra <= target, ("unprotected new neighbor", j, extra-target, path))
            started.add(v)
            exposed = (exposed | self.near(v)) - started
        return first

    def check(self, opening, paths, jump=None, follow=()):
        occupied = {opening}
        covered = set()
        for path in paths:
            require(path[0] == opening, "wrong opening")
            covered.update(self.check_path(occupied, path))
        b = self.frontier(occupied)
        pending = b - covered
        if jump is None:
            require(not pending, ("missing directions", opening, pending))
        else:
            require(len(pending) == 1, "not a unique remaining attack")
            after = occupied | pending
            old = self.frontier(after)
            require(jump in old, ("illegal response", jump))
            reset = after | {jump}
            new = self.frontier(reset) - old
            protected = set()
            for path in follow:
                require(path[0] == jump, "wrong reset")
                protected.update(self.check_path(reset, path))
            require(new <= protected, ("uncovered after reset", new-protected))
        for size in range(1, len(b)+1):
            for selection in combinations(b, size):
                s = set(selection)
                require(bool(s & covered) or (jump is not None and s == pending),
                        ("missing attack", s))
        return pending

    def certificates(self, full=False):
        m, n = self.m, self.n
        p = m+1
        if n % p == m:
            # Reflected diagonals are obtained by horizontal reflection.
            for c0 in (range(0, n, p) if full else (0,)):
                for r in (range(1,m+1) if full else (1,)):
                    x = (r, c0+r)
                    paths = [self.ray(x,s,s) for s in (-1,1)
                             if (s < 0 and x[1] > 1) or (s > 0 and x[1] < n)]
                    yield "A", x, paths, None, []
        if n % p == m-2:
            for c in (range(m,n-m+2,p) if full else (m,)):
                x = (1,c)
                yield "B", x, [self.ray(x,1,s) for s in (-1,1)], None, []
        if m % 2 == 0:
            return
        h = p//2
        if n % p == h:
            x = (h,1)
            yield "C", x, [self.ray(x,s,1) for s in (-1,1)], None, []
        if n % p == h-1:
            x, z = (h-1,1), (h+1,1)
            yield "D", x, [self.ray(x,-1,1)], z, [self.ray(z,1,1)]
        if n % p == 1:
            for c in (range(h,n-h,p) if full else (h,)):
                x, z = (h,c), (h,c+2)
                yield "E", x, [self.ray(x,s,-1) for s in (-1,1)], z, [
                    self.ray(z,s,1) for s in (-1,1)]

    def pairs(self, full=False):
        # Both stones together leave P. From either single stone the
        # other one is the only winning reply by the same ray argument.
        m, n = self.m, self.n
        p = m+1
        if n % p == m-1:
            for c in (range(m,n-m+1,p) if full else (m,)):
                yield "F", [(1,c),(1,c+1)], [[(1,-1)], [(1,1)]]
            if m % 2 == 0:
                h = m//2
                for c in (range(h,n-h+2,p) if full else (h,)):
                    yield "G", [(h,c),(h+1,c)], [[(-1,-1),(-1,1)], [(1,-1),(1,1)]]
        if m % 2 == 1 and n % p == 0:
            h = p//2
            for c in (range(h,n-h+1,p) if full else (h,)):
                yield "H", [(h,c),(h,c+1)], [[(-1,-1),(1,-1)], [(-1,1),(1,1)]]
        if m % 2 == 0 and n % p == m//2:
            h = m//2
            yield "I", [(h,1),(h+1,1)], [[(-1,1)], [(1,1)]]

    def check_pair(self, pair, directions):
        whole = set(pair)
        require(dist(*pair)==1, "the stones must be adjacent")
        protected = set()
        for x, directions_at_x in zip(pair,directions):
            single = set()
            for s,t in directions_at_x:
                path = self.ray(x,s,t)
                protected.update(self.check_path(whole, path))
                single.update(self.check_path({x},path))
            require(self.near(x)-single == whole-{x}, ("not forced", x))
        require(self.frontier(whole)<=protected, ("unproved pair", pair))


def selftest():
    counts = Counter()
    boards = 0
    for m in range(3,22):
        for n in range(m, 4*(m+1)):
            board = Board(m,n)
            for label, *proof in board.certificates(full=True):
                board.check(*proof)
                counts[label] += 1
            for label, pair, directions in board.pairs(full=True):
                board.check_pair(pair,directions)
                counts[label] += 1
            boards += 1
    require(set(counts) == set("ABCDEFGHI"), counts)
    # Negative control. Cutting a valid route short must fail.
    b = Board(6,6)
    try:
        b.check_path({(1,1)}, b.ray((1,1),1,1)[:-1])
    except ValueError as ex:
        require("unprotected" in str(ex), ex)
    else:
        raise AssertionError("accepted an incomplete route")
    print("PASS", boards, "boards visited,", sum(counts.values()), "certificates", dict(counts))
    print("PASS rejected a truncated route")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("dimensions", nargs="*", type=int)
    ap.add_argument("--test", action="store_true")
    ap.add_argument("--all", action="store_true", help="include all translated cases before reflection")
    args = ap.parse_args()
    if args.test:
        selftest()
        return
    if len(args.dimensions) != 2:
        ap.error("supply two dimensions or --test")
    board = Board(*args.dimensions)
    count = 0
    for label, x, paths, jump, follow in board.certificates(args.all):
        pending = board.check(x, paths, jump, follow)
        print("PROVED", label, "winning opening", x)
        for path in paths:
            print("  route", path)
        if jump:
            print("  only remaining attack", sorted(pending), "virtual response", jump)
            for path in follow:
                print("  reset route", path)
        count += 1
    for label, pair, directions in board.pairs(args.all):
        board.check_pair(pair,directions)
        print("PROVED", label, "losing openings", pair, "with the other cell as unique winning reply")
    if not count:
        print("No conclusion from families A-E for these dimensions.")


if __name__ == "__main__":
    main()
