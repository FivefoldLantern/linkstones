"""Closed-set recurrence on finite graphs, with a direct move-tree cross-check.

All bit sets have one bit per vertex. No component, substitution, reflection,
response table, or route certificate enters either outcome computation.
"""
from functools import lru_cache
from itertools import combinations
import argparse


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def parts(x):
    y = x
    while y:
        yield y
        y = (y-1) & x


class Graph:
    def __init__(self, n, edges):
        self.v = (1 << n)-1
        ng = [0]*n
        for u,v in edges:
            if not 0 <= u < n or not 0 <= v < n or u == v:
                raise ValueError((u,v))
            ng[u] |= 1 << v
            ng[v] |= 1 << u

        @lru_cache(500000)
        def far(a):
            """V minus the closed neighborhood N[a]."""
            banned = a
            for z in bits(a):
                banned |= ng[z.bit_length()-1]
            return self.v ^ banned

        @lru_cache(500000)
        def loss(w):
            # Only proper closed subsets y of w with w contained in N[y]
            # matter. A newly removed white cell must face the old frontier.
            c = far(w)
            b = self.v ^ (c | w)
            if not b:
                return True
            for d in parts(w & ~far(b)):
                y = w ^ d
                cy = far(y)
                if cy & w or far(cy) != y:
                    continue
                if loss(y):
                    return False
            return True

        @lru_cache(500000)
        def literal(c):
            # Literal game. The next occupied set is all that is stored.
            playable = self.v ^ (c | far(c))
            return not any(literal(c | move) for move in parts(playable))

        self.far, self.loss, self.literal = far, loss, literal

    def p(self,c):
        w = self.far(c)
        return c == self.far(w) and self.loss(w)

    def clear(self):
        self.loss.cache_clear()
        self.literal.cache_clear()
        self.far.cache_clear()


def grid(m,n):
    def edges():
        for i in range(m*n):
            if i % n + 1 < n:
                yield i,i+1
            if i+n < m*n:
                yield i,i+n
    return Graph(m*n,edges())


def selftest():
    ng = states = arcs = 0
    for n in range(1,6):
        pairs = list(combinations(range(n),2))
        for code in range(1 << len(pairs)):
            g = Graph(n,(pairs[j] for j in range(len(pairs)) if (code>>j)&1))
            ng += 1
            for c in range(g.v+1):
                if g.p(c) != g.literal(c):
                    raise ValueError(("outcome",n,code,c))
                states += 1
                w = g.far(c)
                if g.far(w) != c:
                    continue
                # Closed-state reversal. Check each actual admissible edge.
                b = g.v ^ (w | c)
                for move in parts(b):
                    z = c | move
                    y = g.far(z)
                    if g.far(y) != z:
                        continue
                    if not y < w or (y & ~w) or w & g.far(y):
                        raise ValueError(("reverse",n,code,c,z))
                    arcs += 1
            g.clear()
    print("PASS", ng, "labelled simple graphs,", states, "occupied sets,", arcs, "closed edges")
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from routes import Board
    nproof = 0
    for m in range(3,6):
        for n in range(m, 31//m+1):
            g = grid(m,n)
            wins = {(i//n+1,i%n+1) for i in range(m*n) if g.p(1<<i)}
            if not wins:
                raise ValueError(("counterexample",m,n))
            board = Board(m,n)
            for tag,x,paths,jump,follow in board.certificates(full=True):
                board.check(x,paths,jump,follow)
                if x not in wins:
                    raise ValueError((tag,m,n,x))
                nproof += 1
            for tag,pair,dirs in board.pairs(full=True):
                board.check_pair(pair,dirs)
                a,b = [1 << ((r-1)*n+c-1) for r,c in pair]
                if set(pair)&wins or not g.p(a|b):
                    raise ValueError((tag,m,n,pair))
                for x,other in [(a,b),(b,a)]:
                    moves = g.v ^ (x | g.far(x))
                    if [z for z in parts(moves) if g.p(x|z)] != [other]:
                        raise ValueError(("reply",tag,m,n,pair))
                nproof += 1
            print(f"{m}x{n}: {len(wins)} winning cells")
            g.clear()
    print("PASS", nproof, "geometric certificates cross-checked against the recurrence")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--test",action="store_true")
    ap.add_argument("dimensions", type=int, nargs="*")
    args=ap.parse_args()
    if args.test:
        selftest()
        return
    if len(args.dimensions)!=2 or min(args.dimensions)<1:
        ap.error("supply two positive dimensions or --test")
    m,n=args.dimensions
    game=grid(m,n)
    total=0
    for r in range(m):
        row=''.join('W' if game.p(1 << (r*n+c)) else '.' for c in range(n))
        print(row,flush=True)
        total+=row.count('W')
    print("winning squares",total)


if __name__ == "__main__":
    main()
