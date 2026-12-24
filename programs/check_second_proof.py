# Section 5: Kodama's static equation for Y = r^(n-2)(R - 2G), exact modulo a prime with random n; the value of Y at r_h; and, in floating point,
# the signs v_k > 0, Y < 0 decreasing, b_k > 0 for the static solution that is regular at the horizon (Runge-Kutta in r).
import random, sys, math
from series import *
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); half = inv0(2); Q = L - 3; fail = 0
def report(name, ok):
    global fail; fail += not ok; print(('ok      ' if ok else 'FAILED  ') + name)
for K in (1, 0, -1):
    ok = [True, True]
    for _ in range(8):
        b = Background(rnd, K, static=True); n, r, f, fp, H = b.n, b.r, b.f, b.f.d(), b.H; ni = inv0(n)
        def R6(G, Z): return (-(b.k2 * half * ni) * fp * Z / f + (-half * r * fp * b.B / f - 2 * (n - 2) * ni * H + 2 * (n - 1) * b.m * ni) * G) * n / H
        def rhs(y): G, Z = y; R = R6(G, Z); return [(b.B * G + f * R + b.k2 * ni * Z / r) / (2 * r * f), R + 2 * (n - 1) * G - (n - 2) * Z / r]
        G, Z = solve(rhs, [rnd.randrange(p), rnd.randrange(p)]); Y = b.A * (R6(G, Z) - 2 * G); PP = f * f / (b.A * fp * fp)
        def res(c): return (PP * Y.d()).d() - f * (b.k2 - c * (n - 1) * K + (n - 2) * f) / (b.A * r * r * fp * fp) * Y
        ok[0] &= zero(res(2), Q); ok[1] &= not zero(res(2) + Y, Q)
    report('K=%2d (P Y\')\' = R Y' % K, ok[0]); report('K=%2d control: changed equation rejected' % K, ok[1])
def shoot(n, K, rh, k2, spoil=0.0):
    xh = K + rh * rh; m = k2 - n * K; x = lambda r: xh * (rh / r) ** (n - 1); f = lambda r: K + r * r - x(r); H = lambda r: m + n * (n + 1) * x(r) / 2
    q = lambda r: k2 * (2 * m - (n + 1) * (n - 2) * x(r)) / (2 * r * r * H(r)) - spoil * k2 * rh * rh / r ** 4          # eta^2 q (V_1/f)
    fp = lambda r: 2 * r + (n - 1) * x(r) / r; lh = lambda r: (-n / 2 + (n - 1) * m / H(r)) / r                           # eta'/eta
    tol = 2e-5                                            # the start value at r_h (1 + 1e-6) is a first order Taylor value: relative error of this size
    e = 1e-6; r = rh * (1 + e); u1 = q(rh) / fp(rh); u = 1 + u1 * rh * e; g = f(r) * u1                                    # g = f u'
    F = lambda r, u, g: (g / f(r), 2 * lh(r) * g + q(r) * u)
    y = lambda r, u, g: ((-k2 / r + r * q(r)) * u + g * (2 - n - r * fp(r) / f(r) + 2 * r * lh(r))) / (2 * H(r))         # Y in terms of u, u'
    y0 = yo = y(r, u, g); good = yo < 0; mn = u
    while r < 4000 * max(rh, 1):
        d = (r - rh) * 0.06 if r < 2 * rh else r * 0.03
        a = F(r, u, g); b = F(r + d / 2, u + d / 2 * a[0], g + d / 2 * a[1]); c = F(r + d / 2, u + d / 2 * b[0], g + d / 2 * b[1]); w = F(r + d, u + d * c[0], g + d * c[1])
        u += d * (a[0] + 2 * b[0] + 2 * c[0] + w[0]) / 6; g += d * (a[1] + 2 * b[1] + 2 * c[1] + w[1]) / 6; r += d
        yn = y(r, u, g); good = good and u > 0 and yn <= yo + tol * abs(yo); yo = yn; mn = min(mn, u)
    return good and g > 0, mn, abs(y0 * 2 * rh * H(rh) / -k2 - 1)
N = bad = 0; mn = 9e9; dev = 0; ctrl = 0
while N < 150:
    n = rnd.randint(2, 9); K = rnd.choice([1, 0, -1]); rh = 10 ** rnd.uniform(-1.2, 1.2)
    if K == -1: rh = math.sqrt((n - 1) / (n + 1)) * (1 + 10 ** rnd.uniform(-2, 1))
    k2 = 2 * (n - 1) * max(K, 0) + 10 ** rnd.uniform(-2, 2)
    if k2 <= n * K: continue
    good, a, e = shoot(n, K, rh, k2); N += 1; bad += not good; mn = min(mn, a); dev = max(dev, e)
    if N <= 20: ctrl += not shoot(n, K, rh, k2, 30.0)[0]
report('signs in %d random cases (n = 2 to 9), smallest v_k seen %.2f' % (N, mn), bad == 0)
report('Y(r_h) = -k^2/(2 r_h H(r_h)), largest relative deviation %.0e' % dev, dev < 1e-3)
report('control: with a potential made negative the signs fail in %d of 20 cases' % ctrl, ctrl >= 10)
print('RESULT ALL CHECKS PASSED' if not fail else 'RESULT %d FAILED' % fail); sys.exit(1 if fail else 0)
