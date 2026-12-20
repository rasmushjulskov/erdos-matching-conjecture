"""Sparse moment polynomials with an exact scalar expression graph.

A monomial may represent a product of unknown moments. We only need
necessary inequalities, so the conic search treats each monomial as one
variable. A certificate uses only the polynomial identity and individual
bounds on the resulting monomials.
"""
from fractions import Fraction as Q
from functools import cached_property
from math import prod


class Graph:
    def __init__(self):
        self.ops = []
        self.table = {}
        self.zero, self.one = self(0), self(1)

    def put(self, op, a, b=None):
        key = (op, a, b)
        if key not in self.table:
            self.table[key] = Scalar(self, len(self.ops))
            self.ops.append(key)
        return self.table[key]

    def __call__(self, value):
        if isinstance(value, Scalar):
            assert value.graph is self
            return value
        assert isinstance(value, (Q, int))
        return self.put('const', Q(value))

    def parameter(self, name):
        return self.put('input', name)

    def evaluate(self, parameters, rational=Q):
        pool = []
        for op, i, j in self.ops:
            if op == 'const':
                w = rational(i)
            elif op == 'input':
                w = parameters[i]
            elif op == '+':
                w = pool[i] + pool[j]
            elif op == '-':
                w = pool[i] - pool[j]
            elif op == '*':
                w = pool[i] * pool[j]
            elif op == 'inv':
                w = 1 / pool[i]
            else:
                raise ValueError(op)
            pool.append(w)
        return pool


class Scalar:
    __slots__ = ('graph', 'i')

    def __init__(self, graph, i):
        self.graph = graph
        self.i = i

    def __bool__(self):
        return self.i != 0

    def __add__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        t = self.graph(other)
        if not t:
            return self
        if not self:
            return t
        return self.graph.put('+', min(self.i, t.i), max(self.i, t.i))

    __radd__ = __add__

    def __neg__(self):
        return self.graph.zero - self

    def __sub__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        t = self.graph(other)
        if not t:
            return self
        if self == t:
            return self.graph.zero
        return self.graph.put('-', self.i, t.i)

    def __rsub__(self, t):
        return self.graph(t) - self

    def __mul__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        t = self.graph(other)
        if not self or not t:
            return self.graph.zero
        if self.i == 1:
            return t
        if t.i == 1:
            return self
        return self.graph.put('*', min(self.i, t.i), max(self.i, t.i))

    __rmul__ = __mul__

    def __truediv__(self, t):
        return self * self.graph.put('inv', self.graph(t).i)

    def __rtruediv__(self, t):
        return self.graph(t) / self

    def __pow__(self, d):
        assert isinstance(d, int) and d >= 0
        return prod([self] * d, start=self.graph.one)


def join(a, b):
    return tuple(sorted(a + b))


class Poly(dict):
    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__(value)
        elif value:
            super().__init__({(): value})
        else:
            super().__init__()

    def __add__(self, t):
        h = Poly(self)
        for k, v in poly(t).items():
            c = h.get(k, 0) + v
            if c:
                h[k] = c
            else:
                h.pop(k, None)
        return h

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return (-self) + t

    def __mul__(self, t):
        if isinstance(t, Poly):
            p = Poly()
            for i, a in self.items():
                for j, b in t.items():
                    k = join(i, j)
                    p[k] = p.get(k, 0) + a*b
            return p
        return Poly({k: a*t for k, a in self.items()}) if t else Poly()

    __rmul__ = __mul__

    def __pow__(self, d):
        assert isinstance(d, int) and d >= 0
        return prod([self] * d, start=Poly(1))

    def __truediv__(self, t):
        return self * (Q(1)/t)


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def gram(indices, f):
    items = list(indices)
    a = [[] for _ in items]
    for i, u in enumerate(items):
        for j, v in enumerate(items[:i+1]):
            e = poly(f(u, v))
            a[i].append(e)
            if j < i:
                a[j].append(e)
    return a


def outer(indices, weight=1):
    return gram(indices, lambda i, j: weight*i*j)


def combine(*terms):
    """Terms are (coefficient, symmetric matrix)."""
    return [[sum(w*a[i][j] for w, a in terms) for j in range(len(row))]
            for i, row in enumerate(terms[0][1])]


def sub(a, indices):
    return [[a[i][j] for j in indices] for i in indices]


class Model:
    def __init__(self):
        self.graph = Graph()
        self.symbols = []
        self.ids = {}
        self.constraints = {name: [] for name in ('equal', 'positive', 'psd')}

    def var(self, *name):
        if name not in self.ids:
            self.ids[name] = len(self.symbols)
            self.symbols.append(name)
        return Poly({(self.ids[name],): 1})

    def equal(self, name, p):
        if p:
            self.constraints['equal'].append((name, poly(p)))

    def ge(self, name, p):
        if p:
            self.constraints['positive'].append((name, poly(p)))

    def psd(self, name, matrix):
        if len(matrix) == 1:
            return self.ge(name, matrix[0][0])
        assert all(len(row) == len(matrix) for row in matrix)
        self.constraints['psd'].append((name, matrix))

    @cached_property
    def system(self):
        return System(self)


class System:
    """Lower triangles, no sqrt(2). Column zero carries constants."""
    def __init__(self, model):
        self.model = model
        self.graph = model.graph
        self.blocks = []
        self.monoms = [()]
        self.lookup = {(): 0}
        self.indices = []
        self.nrows = 0

        def row(p):
            for m, c in poly(p).items():
                if not c:
                    continue
                if m not in self.lookup:
                    self.lookup[m] = len(self.monoms)
                    self.monoms.append(m)
                self.indices.append((self.nrows, self.lookup[m], self.graph(c).i))
            self.nrows += 1

        for kind, constraints in model.constraints.items():
            for name, a in constraints:
                d = len(a) if kind == 'psd' else int(kind == 'positive')
                self.blocks.append((name, self.nrows, d))
                if d <= 1:
                    row(a)
                else:
                    for i, r in enumerate(a):
                        for p in r[:i+1]:
                            row(p)
        self.ncols = len(self.monoms)

    def describe(self, j):
        return tuple(self.model.symbols[i] for i in self.monoms[j])
