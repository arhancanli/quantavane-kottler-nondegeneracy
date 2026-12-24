# Truncated power series in s = r - r1 with coefficients modulo the prime p = 2^61 - 1. The dimension n, the eigenvalue k^2, the
# frequency w^2, the mass and the point r1 are random residues, so an identity that holds here is an identity of rational functions
# in all of them, up to a probability of about (degree)/p.
import random
p = 2**61 - 1
L = 8
inv0 = lambda a: pow(a % p, p - 2, p)
class S:
    def __init__(s, c): s.c = [x % p for x in c][:L] + [0] * (L - len(c))
    def __add__(a, b): b = b if isinstance(b, S) else S([b]); return S([x + y for x, y in zip(a.c, b.c)])
    __radd__ = __add__
    def __neg__(a): return S([-x for x in a.c])
    def __sub__(a, b): return a + (-b)
    def __rsub__(a, b): return (-a) + b
    def __mul__(a, b):
        if not isinstance(b, S): return S([x * b for x in a.c])
        return S([sum(a.c[i] * b.c[k - i] for i in range(k + 1)) for k in range(L)])
    __rmul__ = __mul__
    def inv(a):
        o = [inv0(a.c[0])]
        for k in range(1, L): o.append(-sum(a.c[i] * o[k - i] for i in range(1, k + 1)) * o[0] % p)
        return S(o)
    def __truediv__(a, b): return a * b.inv() if isinstance(b, S) else a * inv0(b)
    def __rtruediv__(a, b): return a.inv() * b
    def d(a): return S([(k + 1) * a.c[k + 1] for k in range(L - 1)])
def power(r, e):                       # r^e for a residue e, normalised to 1 at r1
    y = [1] + [0] * (L - 1); ri = 1 / r
    for k in range(L - 1): y[k + 1] = e * (S(y) * ri).c[k] * inv0(k + 1) % p
    return S(y)
def zero(a, order): return all(x == 0 for x in a.c[:order])
def solve(rhs, start):                 # system y_i' = rhs_i(y), power series by recursion
    y = [[a % p] + [0] * (L - 1) for a in start]
    for k in range(L - 1):
        f = rhs([S(t) for t in y])
        for i, t in enumerate(y): t[k + 1] = f[i].c[k] * inv0(k + 1) % p
    return [S(t) for t in y]
class Background:
    def __init__(b, rnd, K, m_zero=False, static=False):
        R = lambda: rnd.randrange(2, p)
        b.K, b.n = K, R(); n = b.n; b.r = S([R(), 1]); b.x = power(b.r, 1 - n) * R(); b.f = K + b.r * b.r - b.x
        b.k2 = n if m_zero else R(); b.w2 = 0 if static else R(); b.m = (b.k2 - n * K) % p
        b.H = b.m + b.x * (n * (n + 1) * inv0(2)); b.B = b.r * b.f.d() - 2 * b.f; b.A = power(b.r, n - 2)
