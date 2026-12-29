"""Generate the angle obstruction as DIMACS, using only the Python standard library."""

from itertools import combinations, product
import sys


class CNF:
    def __init__(self):
        self.variables = 0
        self.clauses = 0
        self.body = bytearray()

    def new(self):
        self.variables += 1
        return self.variables

    def add(self, *lits):
        self.body.extend((" ".join(map(str, lits)) + " 0\n").encode())
        self.clauses += 1

    def at_least(self, xs, target):
        # Bound the number of missing words. Row[j-1] must hold once j
        # absences have occurred. The next absence would exceed the bound.
        limit = len(xs) - target
        assert 0 < limit < len(xs)
        prev = []
        for x in xs:
            row = [self.new() for _ in range(min(limit, len(prev) + 1))]
            self.add(x, row[0])
            for j, y in enumerate(prev):
                self.add(-y, row[j])
                if j + 1 < limit:
                    self.add(x, -y, row[j + 1])
                else:
                    self.add(x, -y)
            prev = row

    def write(self, out):
        out.write(f"p cnf {self.variables} {self.clauses}\n".encode())
        out.write(self.body)


def generate(n, target):
    """All angles strictly below (1 - 1/n) pi, for target points."""
    def plus(a, t):
        # Extend the n-bit sign word by complementation after a half-turn.
        turn, index = divmod(t, n)
        return ((a >> index) ^ turn) & 1

    def flips(a):
        return [i for i in range(n) if plus(a, i - 1) != plus(a, i)]

    words = [a for a in range(1 << n) if len(flips(a)) < n]
    cuts = {a: flips(a) for a in words}
    f = CNF()
    active = {a: f.new() for a in words}
    f.at_least(list(active.values()), target)

    # A switch just before sample j has an offset in (0,1).
    # Choose a linear extension of the order of all those offsets.
    events = [(a, j) for a in words for j in cuts[a]]
    starts = [[e for e in events if e[1] == j] for j in range(n)]
    earlier = {}
    for i, j in combinations(events, 2):
        x = f.new()
        earlier[i, j] = x
        earlier[j, i] = -x
    for i, j, k in combinations(events, 3):
        f.add(-earlier[i, j], -earlier[j, k], earlier[i, k])
        f.add(earlier[i, j], earlier[j, k], -earlier[i, k])
    for a, j in events:
        k = (j + 1) % n
        if k in cuts[a]:
            f.add(-active[a], earlier[(a, j), (a, k)])

    # Each pair of present words has exactly one directed sector.
    # after[x,h] propagates that switch h precedes the offset of ray x.
    sectors = {}
    after = {}
    for a, b in combinations(words, 2):
        choices = []
        for t in range(2 * n):
            if not plus(a, t) or plus(b, t):
                continue
            x = f.new()
            choices.append((t, x))
            f.add(-x, active[a])
            f.add(-x, active[b])
            j, k = t % n, (t + 1) % n
            for h in starts[j]:
                flag = f.new()
                after[x, h] = flag
                if h[0] in (a, b):
                    f.add(-x, flag)
                for q in (a, b):
                    if k in cuts[q]:
                        f.add(-x, -flag, earlier[h, (q, k)])
        f.add(-active[a], -active[b], *(x for t, x in choices))
        for (_, x), (_, y) in combinations(choices, 2):
            f.add(-x, -y)
        sectors[a, b] = choices

    # Traverse a triangle as a -> b -> c -> a and sort its ray directions.
    # A gap of n sector indices forces a strict decrease of offsets.
    orders = {}
    for a, b, c in combinations(words, 3):
        options = sectors[a, b], sectors[b, c], sectors[a, c]
        for (u, x), (v, y), (w, z) in product(*options):
            rays = sorted([(u, x), (v, y), ((w + n) % (2 * n), z)])
            for i in range(3):
                left, p = rays[i]
                right, q = rays[(i + 1) % 3]
                gap = (right - left) % (2 * n)
                if not 1 <= gap <= n:
                    f.add(-x, -y, -z)
                    break
                if gap == n:
                    if (q, p) not in orders:
                        r = f.new()
                        orders[q, p] = r
                        for h in starts[left % n]:
                            f.add(-r, -after[q, h], after[p, h])
                    f.add(-x, -y, -z, orders[q, p])
    return f


if __name__ == "__main__":
    generate(int(sys.argv[1]), int(sys.argv[2])).write(sys.stdout.buffer)
