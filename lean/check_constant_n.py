"""The equations of a mode that is constant on the horizon (ConstantMode in KTConstant.lean), for any dimension n.
Independent of check_modes.py: no computer algebra. The metric is g_2 + rho^2 gamma with a two-dimensional metric g_2 and Ric gamma = (n-1) K gamma, so
  Ric_ab = Ric(g_2)_ab - n (D_a D_b rho)/rho,   Ric_ij = [(n-1)(K - |d rho|^2) - rho Lap(rho)] gamma_ij.
g_2 = f(1 + e P) dt^2 + 2 e (T/f) dt dr + (1 + e R)/f dr^2,  rho = r (1 + e G),  e = epsilon exp(iwt),  epsilon^2 = 0,  f = r^2 + K - x,  x = 2M/r^(n-1).
All numbers are exact complex fractions; functions of r are power series at a random point; n is a random rational number.
A wrong variant must be rejected. Optional argument: random seed."""
import random, sys
from fractions import Fraction as Q
from functools import reduce
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
Fr = lambda a=1, b=40: Q(rnd.randint(a, b), rnd.randint(1, 40))
N = 5

class C:                                       # complex fractions
    def __init__(s, a, b=0): s.a, s.b = Q(a), Q(b)
    def __add__(s, o): return C(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return C(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return C(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    def zero(s): return s.a == 0 and s.b == 0
    def inv(s): d = s.a ** 2 + s.b ** 2; return C(s.a / d, -s.b / d)

def smul(u, v): L = min(len(u), len(v)); return [sum((u[j] * v[k - j] for j in range(k + 1)), C(0)) for k in range(L)]
def sadd(u, v): return [p + q for p, q in zip(u, v)]
def sinv(u):
    i0 = u[0].inv(); out = [i0]
    for k in range(1, len(u)): out.append(C(-1) * i0 * sum((u[j] * out[k - j] for j in range(1, k + 1)), C(0)))
    return out
def sder(u): return [C(k) * u[k] for k in range(1, len(u))]

class D:                                       # a(r) + epsilon exp(iwt) b(r)
    w = Q(0)
    def __init__(s, a, b): s.a, s.b = a, b
    def __add__(s, o): return D(sadd(s.a, o.a), sadd(s.b, o.b))
    def __mul__(s, o):
        if not isinstance(o, D): c = o if isinstance(o, C) else C(o); return D([c * q for q in s.a], [c * q for q in s.b])
        return D(smul(s.a, o.a), sadd(smul(s.a, o.b), smul(s.b, o.a)))
    __rmul__ = __mul__
    def __sub__(s, o): return s + o * -1
    def inv(s): i = sinv(s.a); return D(i, [C(-1) * q for q in smul(s.b, smul(i, i))])
    def d(s, k): return D(sder(s.a), sder(s.b)) if k == 1 else D([C(0)] * (len(s.a) - 1), [C(0, D.w) * q for q in s.b[:-1]])

fails = 0
def report(name, val, want=True):
    global fails
    ok = val.zero() == want; fails += not ok
    print(("ok   " if ok else "FAILED ") + name)

def test(n, K):
    D.w = w = Fr(); r0 = Fr() + 1; x0 = Fr()
    ser = lambda: [C(Fr(), Fr()) for _ in range(N)]
    Z = [C(0)] * N; one = D([C(1)] + Z[1:], Z); bg = lambda u: D(u, Z); ep = lambda u: D(Z, u)
    r = bg([C(r0), C(1)] + Z[2:]); xs, c = [], x0
    for j in range(N): xs.append(C(c)); c = c * (-(n - 1) - j) / (j + 1) / r0       # x = x0 (r/r0)^(1-n)
    f = r * r + one * K - bg(xs); fi = f.inv()
    P, R, T, G = (ep(ser()) for _ in range(4))
    h = [[f * P, T * fi], [T * fi, R * fi]]; g = [[f + h[0][0], h[0][1]], [h[1][0], fi + h[1][1]]]; rho = r + r * G
    det = (g[0][0] * g[1][1] - g[0][1] * g[1][0]).inv(); gi = [[g[1][1] * det, g[0][1] * det * -1], [g[1][0] * det * -1, g[0][0] * det]]
    I2 = range(2); tot = lambda L: reduce(lambda p, q: p + q, L)
    Ga = [[[tot([gi[c][e] * (g[b][e].d(a) + g[a][e].d(b) - g[a][b].d(e)) * Q(1, 2) for e in I2]) for b in I2] for a in I2] for c in I2]
    ric = lambda a, b: tot([Ga[c][a][b].d(c) - Ga[c][a][c].d(b) for c in I2] + [Ga[c][c][e] * Ga[e][a][b] - Ga[c][b][e] * Ga[e][a][c] for c in I2 for e in I2])
    hess = lambda a, b: rho.d(a).d(b) - tot([Ga[c][a][b] * rho.d(c) for c in I2])
    Eab = lambda a, b: ric(a, b) - hess(a, b) * rho.inv() * n + g[a][b] * (n + 1)
    lap = tot([gi[a][b] * hess(a, b) for a in I2 for b in I2]); dr2 = tot([gi[a][b] * rho.d(a) * rho.d(b) for a in I2 for b in I2])
    Eij = (one * K - dr2) * (n - 1) - rho * lap + rho * rho * (n + 1)
    Ett, Etr, Err = Eab(0, 0), Eab(0, 1), Eab(1, 1)
    # div h = D^a h_ab + (n/r) h^r_b - (2nG/r) d_b r, with the background metric
    g0 = [fi, f]; G0 = [[[D(Ga[c][a][b].a, [C(0)] * len(Ga[c][a][b].a)) for b in I2] for a in I2] for c in I2]
    nab = lambda a, c, b: h[c][b].d(a) - tot([G0[e][a][c] * h[e][b] + G0[e][a][b] * h[c][e] for e in I2])
    div = [tot([g0[a] * nab(a, a, b) for a in I2]) + (f * h[1][b] - (G * 2 if b == 1 else G * 0)) * r.inv() * n for b in I2]
    z = r * G; d = lambda u: u.d(1); fd = d(f); i = C(0, 1); W = C(w)
    ein_tr = (f * d(z) * 2 - fd * z - f * R) * W
    ein_tf = f * f * (d(d(z)) * 2 - d(P) - d(R)) + z * (2 * w * w) + T * (C(2) * i * W)
    ein_ij = (f * f * (R - d(z) * 2) * (2 * (n - 1)) - f * fd * z * 2 - r * (f * f * (d(P) + d(R)) - f * fd * R * 2 - f * f * d(R) * 2 + f * fd * d(z) * 2
              + f * f * d(d(z)) * 2 - z * (2 * w * w) - T * (C(2) * i * W)) + r * r * f * G * (4 * (n + 1)))
    div_t = r * d(T) + T * n + r * P * (i * W); div_r = f * f * (r * d(R) + R * n - G * (2 * n)) * 2 - r * f * fd * (P - R) + r * T * (C(2) * i * W)
    c0 = r * f * (-2 / Q(n)); lab = f"n = {n}, K = {K}: "; v = lambda u: u.b[0]
    back = [e.a[0] for e in (Ett, Etr, Err, Eij)]
    report(lab + "Ric g = -(n+1) g for the background", C(sum(abs(q.a) + abs(q.b) for q in back)))
    report(lab + "div_t", v(r * div[0] - div_t)); report(lab + "div_r", v(r * f * f * div[1] * 2 - div_r))
    report(lab + "ein_tr", v(c0 * Etr - ein_tr * i))
    report(lab + "ein_tf", v(c0 * (f * Err - Ett * fi) - ein_tf))
    report(lab + "ein_ij", v(f * Eij * 2 - ein_ij))
    report(lab + "wrong variant (sign of w^2) rejected", v(c0 * (f * Err - Ett * fi) - ein_tf + z * (4 * w * w)), False)

for K in (1, 0, -1):
    for n in (Q(2), Q(3), Q(7), Q(rnd.randint(8, 90), 4), Q(rnd.randint(20, 300), 9)): test(n, K)
print("RESULT", "ALL CHECKS PASSED" if fails == 0 else f"{fails} FAILED")
sys.exit(1 if fails else 0)
