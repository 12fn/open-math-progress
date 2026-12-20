"""Small self-written CNF toolkit: binary adders, equality, inequality, less-than."""
from pysat.card import CardEnc, EncType


class Enc:
    def __init__(self, pool):
        self.pool = pool
        self.cl = []
        self.T = pool.id(("TRUE",))
        self.cl.append([self.T])

    def new(self):
        return self.pool.id(("aux", self.pool.top + 1))

    def exactly_one(self, lits):
        self.cl.extend(CardEnc.equals(lits=lits, bound=1, vpool=self.pool, encoding=EncType.seqcounter).clauses)

    def xor(self, a, b):
        z = self.new()
        self.cl += [[-z, a, b], [-z, -a, -b], [z, -a, b], [z, a, -b]]
        return z

    def and2(self, a, b):
        z = self.new()
        self.cl += [[-z, a], [-z, b], [z, -a, -b]]
        return z

    def or2(self, a, b):
        z = self.new()
        self.cl += [[z, -a], [z, -b], [-z, a, b]]
        return z

    def maj(self, a, b, c):
        z = self.new()
        self.cl += [[-z, a, b], [-z, a, c], [-z, b, c], [z, -a, -b], [z, -a, -c], [z, -b, -c]]
        return z

    def xor3(self, a, b, c):
        return self.xor(self.xor(a, b), c)

    def F(self):
        return -self.T

    def add(self, A, B):
        """binary vectors LSB first -> sum vector"""
        n = max(len(A), len(B))
        A = A + [self.F()] * (n - len(A))
        B = B + [self.F()] * (n - len(B))
        out = []
        carry = self.F()
        for a, b in zip(A, B):
            out.append(self.xor3(a, b, carry))
            carry = self.maj(a, b, carry)
        out.append(carry)
        return out

    def sum(self, vecs):
        vecs = list(vecs)
        while len(vecs) > 1:
            nxt = []
            for i in range(0, len(vecs) - 1, 2):
                nxt.append(self.add(vecs[i], vecs[i + 1]))
            if len(vecs) % 2:
                nxt.append(vecs[-1])
            vecs = nxt
        return vecs[0]

    def pad(self, A, B):
        n = max(len(A), len(B))
        return A + [self.F()] * (n - len(A)), B + [self.F()] * (n - len(B))

    def equal(self, A, B):
        A, B = self.pad(A, B)
        for a, b in zip(A, B):
            self.cl += [[-a, b], [a, -b]]

    def distinct(self, A, B):
        A, B = self.pad(A, B)
        self.cl.append([self.xor(a, b) for a, b in zip(A, B)])

    def less(self, A, B):
        """assert A < B (unsigned)"""
        A, B = self.pad(A, B)
        lt = self.F()  # lt of lower bits
        for a, b in zip(A, B):  # LSB to MSB
            here = self.and2(-a, b)
            eq = -self.xor(a, b)
            lt = self.or2(here, self.and2(eq, lt))
        self.cl.append([lt])
