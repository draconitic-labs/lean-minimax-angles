"""Ordering rays by projection at sector boundaries."""
from itertools import combinations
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


def construct(n, target):
    """Return the formula, presence variables and sector variables."""
    def bit(a, i):
        # An n-bit integer describes a half-turn. Complement on the next.
        turns, j = divmod(i, n)
        return ((a >> j) ^ turns) & 1

    changes = {
        a: [i for i in range(n) if bit(a, i) != bit(a, i - 1)]
        for a in range(1 << n)
    }
    words = [a for a in changes if len(changes[a]) == 3]
    layer = [[a for a in words if i in changes[a]] for i in range(n)]
    f = CNF()
    present = {a: f.new() for a in words}
    f.at_least(list(present.values()), target)

    # Compare orthogonal projections onto the normal at boundary i.
    # Extend each order to absent words arbitrarily. A tournament is
    # a linear order if and only if there is no directed triangle.
    order = {}
    for i in range(n):
        for a, b in combinations(words, 2):
            x = order[i, a, b] = f.new()
            order[i, b, a] = -x
        for a, b, c in combinations(words, 3):
            x, y, z = order[i, a, b], order[i, b, c], order[i, c, a]
            f.add(-x, -y, -z)
            f.add(x, y, z)

    # A pair reverses once. In sector i the positive endpoint p
    # precedes the negative endpoint q up to and including boundary i.
    slots = {}
    crosses = []
    for a, b in combinations(words, 2):
        choices = []
        for i in range(n):
            if bit(a, i) == bit(b, i):
                continue
            x = f.new()
            p, q = (a, b) if bit(a, i) else (b, a)
            slots[a, b, i] = slots[b, a, i] = x
            crosses.append((p, q, i, x))
            choices.append(x)
            f.add(-x, present[a])
            f.add(-x, present[b])
            for j in range(n):
                f.add(-x, order[j, p, q] if j <= i else order[j, q, p])
        f.add(-present[a], -present[b], *choices)

    # Unary rank measures the largest number of transitions into
    # layer zero on a directed path ending at this change.
    bound = len(layer[0])
    rank = {}
    for i in range(n):
        for a in layer[i]:
            r = rank[a, i] = [f.new() for _ in range(bound)]
            for x, y in zip(r, r[1:]):
                f.add(x, -y)

    # A true edge forces nondecreasing rank, strictly increasing
    # on a transition through the half-turn boundary.
    edge = {}
    for i in range(n):
        j = (i + 1) % n
        for a in layer[i]:
            for b in layer[j]:
                z = edge[a, b, i] = f.new()
                if a == b:
                    f.add(-present[a], z)
                source = rank[a, i]
                dest = rank[b, j]
                if j == 0:
                    f.add(-z, dest[0])
                    f.add(-z, -source[-1])
                    dest = dest[1:]
                for x, y in zip(source, dest):
                    f.add(-z, -x, y)

    # If p passes q in sector i, each u between them at boundary i
    # meets one endpoint by that crossing. Any change at u in layer i
    # must have smaller offset than a change at p or q in layer i+1.
    for p, q, i, x in crosses:
        j = (i + 1) % n
        for v in (p, q):
            if j not in changes[v]:
                continue
            for u in layer[i]:
                z = edge[u, v, i]
                if u in (p, q):
                    f.add(-x, z)
                else:
                    f.add(-x, -present[u], -order[i, p, u], -order[i, u, q], z)

    # Lexicographically largest presence vector among rotations and
    # reflections. Compare words by their orbit minimum, then by value.
    def image(a, shift, orientation):
        return sum(bit(a, shift + orientation * i) << i for i in range(n))

    def key(a):
        return min(image(a, j, r) for r in (1, -1) for j in range(2 * n)), a

    ordered = sorted(words, key=key)
    for shift in range(2 * n):
        for orientation in (1, -1):
            guard = []
            for a in ordered:
                b = image(a, shift, orientation)
                if a == b:
                    continue
                f.add(*guard, present[a], -present[b])
                same = f.new()
                # Continue when the prefix agrees and a,b are both
                # absent or both present. Stop on the first strict win.
                f.add(*guard, present[a], same)
                f.add(*guard, -present[b], same)
                guard = [-same]
    return f, present, slots


if __name__ == "__main__":
    formula, _, _ = construct(6, int(sys.argv[1]))
    formula.write(sys.stdout.buffer)
