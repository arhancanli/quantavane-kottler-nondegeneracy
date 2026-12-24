# Lemma 4 and Lemma 5: from the equations (E1)-(E5) to (E6), to the function u and to the master equation; also the static case and
# the gauge vectors for l = 1. Exact arithmetic modulo a prime with random n, k^2, w^2, mu (see series.py).
import random, sys
from series import *
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); half = inv0(2); Q = L - 3; fail = 0
def report(name, ok):
    global fail; fail += not ok; print(('ok      ' if ok else 'FAILED  ') + name)
def G1(b, G, R, Z): return (b.B * G + b.f * R + b.k2 * inv0(b.n) * Z / b.r) / (2 * b.r * b.f)                             # (E4)
def R1(b, G, Gp, R, Z):                                                                                                 # (E2)
    P = -R - 2 * (b.n - 2) * G
    return 2 * Gp + 2 * (b.n - 2) * G / b.r + b.w2 * Z / (b.f * b.f) - half * b.f.d() / b.f * (R - P) - (b.n - 2) * R / b.r
def E5(b, G, Gp, R, Rp, Z):                                                                                             # left minus right of (E5)
    n, r, f, fp = b.n, b.r, b.f, b.f.d(); P = -R - 2 * (n - 2) * G; Pp = -Rp - 2 * (n - 2) * Gp
    return (half * f * Pp / r + b.w2 * Z / (r * f) - half * fp * R / r + (half * fp + (n - 1) * f / r) * Gp - (n - 1) * half * f * R / (r * r)
            - b.w2 * G / f - b.k2 * half * inv0(n) * P / (r * r) - (n - 1) * b.m * inv0(n) * G / (r * r))
def R6(b, G, Z, sign=1):                                                                                                # (E6) solved for R
    n, r, f, fp = b.n, b.r, b.f, b.f.d()
    return (-(sign * b.w2 * r + b.k2 * half * inv0(n) * fp) * Z / f + (2 * b.w2 * r * r / f - half * r * fp * b.B / f - 2 * (n - 2) * inv0(n) * b.H + 2 * (n - 1) * b.m * inv0(n)) * G) * n / b.H
def master(b, u, w2):                                                                                                   # residual of the third equation (me)
    n = b.n; e2 = b.A * b.H * b.H; q = b.k2 * inv0(n) / (b.r * b.r * e2) * (2 * (n - 1) * b.m / b.H - (n - 2))
    return (b.f / e2 * u.d()).d() - (q + w2 / (b.f * e2)) * u
def final(b, G, Z):
    n, r = b.n, b.r; u = n * b.A * (2 * r * G - Z); fu = b.f * u.d()
    a = zero(fu - n * b.A * (b.B * G + b.k2 * inv0(n) * Z / r), Q); c = zero(b.k2 * inv0(n) * u / r + fu - 2 * b.H * b.A * G, Q)
    return a and c, zero(master(b, u, b.w2), Q - 1), zero(master(b, u, -b.w2), Q - 1)
for K in (1, 0, -1):
    for m0 in ((False, True) if K == 1 else (False,)):
        ok = [True] * 5
        for _ in range(4):
            b = Background(rnd, K, m0); n = b.n
            def rhs(y):
                G, Z = y; R = R6(b, G, Z); return [G1(b, G, R, Z), R + 2 * (n - 1) * G - (n - 2) * Z / b.r]              # (E4), (E3)
            G, Z = solve(rhs, [rnd.randrange(p), rnd.randrange(p)]); R = R6(b, G, Z)
            ok[0] &= zero(R.d() - R1(b, G, G.d(), R, Z), Q) and zero(E5(b, G, G.d(), R, R.d(), Z), Q)
            f = final(b, G, Z); ok[1] &= f[0]; ok[2] &= f[1]; ok[3] &= not f[2]
            Rw = R6(b, G, Z, -1); ok[4] &= not zero(E5(b, G, G1(b, G, Rw, Z), Rw, R1(b, G, G1(b, G, Rw, Z), Rw, Z), Z), Q)
        t = 'K=%2d %s ' % (K, 'm=0 ' if m0 else 'm!=0')
        report(t + '(E2)-(E5) are equivalent to (E3), (E4), (E6): compatible, two-dimensional', ok[0]); report(t + 'first two equations (me)', ok[1])
        report(t + 'master equation', ok[2]); report(t + 'control: the master equation with -w^2 is rejected', ok[3]); report(t + 'control: (E6) with a wrong sign is rejected', ok[4])
        ok = [True] * 4                                                                                                # static: unknowns G, R; Z defined by (E4)
        for _ in range(4):
            b = Background(rnd, K, m0, static=True); n = b.n; f, fp, r = b.f, b.f.d(), b.r
            def Gs(G, R):                                                                                              # (E5) with (E2): coefficient of G' is f'/2
                z = S([0]); return -E5(b, G, z, R, R1(b, G, z, R, z), z) / (half * fp)
            def rhs(y): G, R = y; g = Gs(G, R); return [g, R1(b, G, g, R, S([0]))]
            G, R = solve(rhs, [rnd.randrange(p), rnd.randrange(p)]); Z = (2 * r * f * G.d() - b.B * G - f * R) * r * n * inv0(b.k2)
            ok[0] &= zero((b.A * Z).d() - b.A * (R + 2 * (n - 1) * G), Q - 1); ok[1] &= zero(R - R6(b, G, Z), Q - 1)
            n0 = final(b, G, Z); ok[2] &= n0[0] and n0[1]; ok[3] &= not zero((b.A * Z).d() - b.A * (R + 2 * n * G), Q - 1)
        t = 'K=%2d %s static: ' % (K, 'm=0 ' if m0 else 'm!=0')
        report(t + '(E3) follows', ok[0]); report(t + '(E6)', ok[1]); report(t + '(me)', ok[2]); report(t + 'control: a changed (E3) is rejected', ok[3])
for static in (False, True):                                                                                          # l = 1: fields of the gauge vectors, times k
    ok = [True] * 3
    for _ in range(6):
        b = Background(rnd, 1, True, static); n, r, f, fp = b.n, b.r, b.f, b.f.d()
        y, y1 = solve(lambda t: [t[1], (b.w2 * t[0] / f - fp * t[1] - n * f * t[1] / r - (n - 2) * t[0] / (r * r)) / f], [rnd.randrange(p), rnd.randrange(1, p)])
        T = r * r * y1; G = y + r * f * y1; R = 2 * f * (T.d() + half * fp / f * T); P = (2 * (-b.w2) * r * r * y / f + fp * T); Z = f * (T + (r * r * y).d() - fp / f * r * r * y)
        ok[0] &= zero(P + R + 2 * (n - 2) * G, Q) and zero(R - R6(b, G, Z), Q - 1) and zero(2 * r * f * G.d() - b.B * G - f * R - b.k2 * inv0(n) * Z / r, Q)
        ok[1] &= any((n * b.A * (2 * r * G - Z)).c[:2]); Q0 = -y / (r * f); T0 = r * r * Q0; dQ = (2 * r * Q0 + r * r * (y / (r * r * f * f) * (f + r * fp) + y / (r * r * f * f)))
        ok[2] &= zero((2 * dQ + fp / f * T0) - (n + 1) * b.x * y / (f * f), 1)
    t = 'l = 1, %s: ' % ('w = 0 ' if static else 'w != 0')
    report(t + 'gauge fields satisfy (E1), (E4), (E6)', ok[0]); report(t + 'u is not zero for them', ok[1]); report(t + 'F_rr = (n+1)xQ/(k f^2) where G = 0', ok[2])
print('RESULT ALL CHECKS PASSED' if not fail else 'RESULT %d FAILED' % fail); sys.exit(1 if fail else 0)
