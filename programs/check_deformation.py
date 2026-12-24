# Section 4: the identity (en) with (Cdef), the identity (D), exact modulo a prime with random n, K, k^2, mu; the sign of C at random points.
# A point with C <= 0 in double precision (terms of size r^2 cancel) is computed again with 80 digits.
import random, sys, math, time
from decimal import Decimal as Dec, getcontext
from series import *
getcontext().prec = 80
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); half = inv0(2); fail = 0
def report(name, ok):
    global fail; fail += not ok; print(('ok      ' if ok else 'FAILED  ') + name)
for K in (1, 0, -1):
    ok = [True] * 4
    for _ in range(6):
        b = Background(rnd, K); n, r, f, H, x = b.n, b.r, b.f, b.H, b.x; R = lambda: rnd.randrange(1, p)
        e2 = b.A * H * H; P = f / e2; mH = b.m / H; q = b.k2 * inv0(n) / (r * r * e2) * (2 * (n - 1) * mH - (n - 2))
        def C(al): return b.k2 * inv0(n) * (2 * (n - 1) * mH - (n - 2)) + al * ((n + 1) * x - 2 * K) + f * (al * (n + 1 - 2 * (n - 1) * mH) + r * al.d() - al * al)
        al = S([R() for _ in range(L)]); u = S([R() for _ in range(L)]); W = P * al / r; du = u.d(); t = du + al * u / r
        res = P * du * du + q * u * u + (W * u * u).d() - P * t * t - C(al) * u * u / (r * r * e2)
        ok[0] &= zero(res, L - 1); ok[1] &= not zero(res + u * u, L - 1)
        # (D): choose x_h and t, then k^2 = x_h (t^2+(n-1)t)
        xh, t0 = R(), R(); g = inv0(xh); b.k2 = xh * (t0 * t0 + (n - 1) * t0) % p; b.m = (b.k2 - n * K) % p; H = b.m + x * (n * (n + 1) * half); mH = b.m / H
        E = xh / (K + r * r); al = E * t0; w = 1 - E; Y = x * g; nu = g * b.m % p; tau = (t0 - 2 * K * g) % p; c = n * (n + 1) * half
        D = nu * t0 * w + Y * (nu * E * (2 * n + tau * E) + c * t0 * w - (n * n - 1) * (t0 - 1)) + c * E * Y * Y * (2 + tau * E)
        ok[2] &= zero(g * g * H * C(al) - t0 * D, L - 1); ok[3] &= not zero(g * g * H * C(al) - t0 * (D + Y), L - 1)
    report('K=%2d identity (en), (Cdef)' % K, ok[0]); report('K=%2d control: changed identity rejected' % K, ok[1])
    report('K=%2d identity (D)' % K, ok[2]); report('K=%2d control: changed (D) rejected' % K, ok[3])
def Cnum(n, K, rh, k2, r, T, plain=False):
    rh, k2, r = T(rh), T(k2), T(r); sq = (lambda z: z.sqrt()) if T is Dec else math.sqrt
    xh = K + rh * rh; m = k2 - n * K; x = xh * (rh / r) ** (n - 1); f = K + r * r - x
    if xh > 0 and not plain: t = (-(n - 1) + sq((n - 1) ** 2 + 4 * k2 / xh)) / 2; a = xh * t / (K + r * r); ra = -2 * r * r * a / (K + r * r)
    else: a = ra = T(0)
    H = m + n * (n + 1) * x / 2; z = m / H
    return k2 / n * (2 * (n - 1) * z - (n - 2)) + a * ((n + 1) * x - 2 * K) + f * (a * (n + 1 - 2 * (n - 1) * z) + ra - a * a)
cnt = redo = bad = ctrl = 0
while cnt < 60000:
    n = rnd.randint(2, 14); K = rnd.choice([1, 0, -1]); rm = math.sqrt((n - 1) / (n + 1)) if K < 0 else 0
    rh = rm + 10 ** rnd.uniform(-3, 2); k2 = max(n * K, 0) + 10 ** rnd.uniform(-3, 3); r = rh * (1 + 10 ** rnd.uniform(-5, 3)); cnt += 1
    ctrl += Cnum(n, K, rh, k2, r, float, True) < 0
    if not Cnum(n, K, rh, k2, r, float) > 0: redo += 1; bad += not Cnum(n, K, rh, k2, r, Dec) > 0
print('        %d random points, %d computed again with 80 digits' % (cnt, redo))
report('C > 0 at all of them (n = 2 to 14, all K, real k^2 > max(nK, 0))', bad == 0); report('control: with alpha = 0 it is negative at %d points' % ctrl, ctrl > 100)
print('RESULT ALL CHECKS PASSED' if not fail else 'RESULT %d FAILED' % fail); sys.exit(1 if fail else 0)
