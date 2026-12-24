"""Exact test (fractions) of the identities behind the Lean files: derivative of the energy, formula for C, H C = xh^2 t D, printed potential."""
import random, sys
from fractions import Fraction as Fr
random.seed(5); bad = 0
R = lambda a=1, b=30: Fr(random.randint(a, b), random.randint(3, 11))
class J:                                   # value and derivative with respect to r
    def __init__(s, v, d=0): s.v, s.d = Fr(v), Fr(d)
    def __add__(s, o): o = o if isinstance(o, J) else J(o); return J(s.v + o.v, s.d + o.d)
    __radd__ = __add__
    def __neg__(s): return J(-s.v, -s.d)
    def __sub__(s, o): return s + (-(o if isinstance(o, J) else J(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o): o = o if isinstance(o, J) else J(o); return J(s.v * o.v, s.d * o.v + s.v * o.d)
    __rmul__ = __mul__
    def inv(s): return J(1 / s.v, -s.d / s.v ** 2)
    def __truediv__(s, o): o = o if isinstance(o, J) else J(o); return s * o.inv()
    def __rtruediv__(s, o): return J(o) * s.inv()
    def __pow__(s, k):
        out = J(1)
        for _ in range(k): out = out * s
        return out
for _ in range(400):
    n = random.randint(2, 9); K = random.choice([1, 0, -1]); r0, M, k2, A = R(), R() - 2, R() + 1, R()
    r = J(r0, 1); x = 2 * M / r ** (n - 1); f = K + r * r - x; m = k2 - n * K; H = m + Fr(n * (n + 1), 2) * x
    if H.v == 0 or K + r0 ** 2 == 0: continue
    al = A / (K + r * r); p = f / (r ** (n - 2) * H * H); W = p * al / r
    q = k2 * (2 * m - (n + 1) * (n - 2) * x.v) / (2 * r0 ** n * H.v ** 3); z = m / H.v
    C = k2 / n * (2 * (n - 1) * z - (n - 2)) + al.v * ((n + 1) * x.v - 2 * K) + f.v * (al.v * (n + 1 - 2 * (n - 1) * z) + r0 * al.d - al.v ** 2)
    if C / (r0 ** n * H.v ** 2) != q + W.d - p.v * al.v ** 2 / r0 ** 2: bad += 1; print("BAD C")
    # printed potential: V_S + f S1' - S1^2 = V1, S1 = f h'/h, h = r^(n/2-1) H
    S1 = f * (Fr(n - 2, 2) / r + J(0) ) + 0
    dH = -Fr(n * (n + 1), 2) * (n - 1) * x / r; S1 = f * (Fr(n - 2, 2) / r + dH / H)
    X, y = x.v, -r0 ** 2
    VS = f.v / (16 * r0 ** 2 * H.v ** 2) * (n ** 4 * (n + 1) ** 2 * X ** 3 + n * (n + 1) * (4 * (2 * n * n - 3 * n + 4) * m + n * (n - 2) * (n - 4) * (n + 1) * K) * X ** 2
        - 12 * n * ((n - 4) * m + n * (n + 1) * (n - 2) * K) * m * X + 16 * m ** 3 + 4 * K * n * (n + 2) * m ** 2
        - (n ** 3 * (n + 2) * (n + 1) ** 2 * X ** 2 - 12 * n * n * (n + 1) * (n - 2) * m * X + 4 * (n - 2) * (n - 4) * m ** 2) * y)
    if VS + f.v * S1.d - S1.v ** 2 != f.v * k2 * (2 * m - (n + 1) * (n - 2) * X) / (2 * r0 ** 2 * H.v): bad += 1; print("BAD VS")
    # H C = xh^2 t D
    xh, t = R(), R(); Y = R(1, 9) / 10; Ex = xh / (K + r0 ** 2); w = 1 - Ex; k2 = xh * (t * t + (n - 1) * t); m = k2 - n * K; X = xh * Y
    f_ = K + r0 ** 2 - X; H_ = m + Fr(n * (n + 1), 2) * X; a = t * Ex; ra = -2 * a * r0 ** 2 / (K + r0 ** 2)
    if H_ == 0: continue
    z = m / H_; C = k2 / n * (2 * (n - 1) * z - (n - 2)) + a * ((n + 1) * X - 2 * K) + f_ * (a * (n + 1 - 2 * (n - 1) * z) + ra - a * a)
    mu, tau = m / xh, t - 2 * K / xh
    D = mu * t * w + Y * (mu * Ex * (2 * n + tau * Ex) + Fr(n * (n + 1), 2) * t * w - (n * n - 1) * (t - 1)) + Fr(n * (n + 1), 2) * Ex * Y * Y * (2 + tau * Ex)
    if H_ * C != xh ** 2 * t * D: bad += 1; print("BAD D")
print("RESULT", "all identities hold" if not bad else "FAILED %d" % bad); sys.exit(bool(bad))
