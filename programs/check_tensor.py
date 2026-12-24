# Section 6.2: the identity for r^(-a), a = (n-1)/2, exact modulo a prime with random n; the bound (T1) for constant curvature; and zeros of the static
# solution of (te) that is regular at the horizon, by Runge-Kutta: none at the bound, more and more for small r_h below it, none for large r_h.
import random, sys, math
from series import *
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); half = inv0(2); fail = 0
def report(name, ok):
    global fail; fail += not ok; print(('ok      ' if ok else 'FAILED  ') + name)
for K in (1, 0, -1):
    ok = [True, True]
    for _ in range(6):
        b = Background(rnd, K); n, r, f, x = b.n, b.r, b.f, b.x; a = (n - 1) * half % p; psi = power(r, -a); rn = power(r, n)
        lhs = -(rn * f * psi.d()).d() / rn; rhs = (a * a * K + a * (a + 2) * r * r + a * a * x) * psi / (r * r)
        ok[0] &= zero(lhs - rhs, L - 2); ok[1] &= not zero(lhs - rhs + psi, L - 2)
    report('K=%2d identity for r^(-a)' % K, ok[0]); report('K=%2d control rejected' % K, ok[1])
report('constant curvature satisfies (T1), n = 2 to 1000', all(8 * n > (n - 1) * (9 - n) and -n >= -2 * (n - 1) for n in range(2, 1001)))
def nodes(n, K, rh, kap, N=2000):             # sign changes of psi on (r_h, infinity); K = 0, 1
    X = (K + rh * rh) * rh ** (n - 1); f = lambda r: K + r * r - X / r ** (n - 1)
    s = math.log(rh * 1e-6); s1 = math.log(1e4 * (1 + rh)); d = (s1 - s) / N; y = 1.0; v = kap * rh ** (n - 2) * rh * 1e-6; z = 0
    def F(s, y, v): e = math.exp(s); r = rh + e; return v * e / (r ** n * f(r)), kap * r ** (n - 2) * y * e
    for _ in range(N):
        a = F(s, y, v); b = F(s + d / 2, y + d / 2 * a[0], v + d / 2 * a[1]); c = F(s + d / 2, y + d / 2 * b[0], v + d / 2 * b[1]); w = F(s + d, y + d * c[0], v + d * c[1])
        y1 = y + d * (a[0] + 2 * b[0] + 2 * c[0] + w[0]) / 6; v += d * (a[1] + 2 * b[1] + 2 * c[1] + w[1]) / 6; z += y * y1 < 0; y = y1; s += d
    return z
for K in (1, 0):
    for n in (3, 5, 7, 10):
        kc = -K * (n - 1) ** 2 / 4; at = [nodes(n, K, rh, kc) for rh in (1e-3, 0.03, 1.0, 30.0)]; kb = 1.5 * kc if K else -1.0
        below = [nodes(n, K, rh, kb) for rh in (1e-4, 1e-2, 1.0, 30.0)]
        report('K=%d n=%2d at the bound: zeros %s; below it, r_h = 1e-4, 1e-2, 1, 30: %s' % (K, n, at, below), at == [0] * 4 and below[0] > below[1] >= 1 and below[3] == 0)
print('RESULT ALL CHECKS PASSED' if not fail else 'RESULT %d FAILED' % fail); sys.exit(1 if fail else 0)
