"""The component equations of KTDipole (scalar type, l = 1, round sphere, K = 1) from the full metric. Uses the functions of ../lean/check_modes.py."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, "..", "lean", "check_modes.py")).read().split("\nfor K in (1, 0, -1):\n    for n in (2, 3):")[0]
exec(src)
def dipole(n):
    K = 1; f, fd = setup(n, K); Y, ga, sfun = horizon(n, K); X = [t, r] + Y; s = sfun[0][0]; S0 = S.diff(s, th); S1 = -s     # S0 = cos(th), S1 = its derivative
    P, R, T, a, b, G = [F(c) for c in ('P', 'R', 'T', 'a', 'b', 'G')]; d = lambda u: S.diff(u, r)
    g = [f, 1 / f] + [r ** 2 * c for c in ga]
    ent = {(0, 0): f * P * S0, (0, 1): T / f * S0, (1, 1): R / f * S0, (0, 2): r ** 2 * a * S1, (1, 2): r ** 2 * b * S1}
    for i, c in enumerate(ga): ent[(2 + i, 2 + i)] = 2 * r ** 2 * G * c * S0
    Ein, div, tr = geometry(X, g, matrix(len(X), ent))
    num = numbers(K, [(u, 3) for u in (P, R, T, a, b, G)], sfun); val = lambda e: reduce(e, K, num, sfun, [])
    ein_tr = T - I * w * r ** 2 * f * b - f * (2 * r * a + r ** 2 * d(a)) + r ** 2 * fd * a - I * w * r * (2 * f * (G + r * d(G)) - r * fd * G - f * R)
    ein_ri = (2 * r * f ** 2 * d(P) - 2 * I * w * r * T - r * f * fd * (R - P) - 2 * (n - 1) * f ** 2 * R - 2 * f ** 2 * P + 4 * (n - 1) * r * f ** 2 * d(G)
              - 2 * I * w * r ** 3 * f * d(a) + (4 * (n - 1) * r * f ** 2 - 2 * w ** 2 * r ** 3 * f) * b)
    ein_rr = (2 * (n - 1) * f ** 2 * (R - 2 * r * d(G)) + 2 * r * f * fd * (R - r * d(G)) + 2 * f * P - 2 * r * f ** 2 * d(P) + 4 * w ** 2 * r ** 2 * G + 4 * I * w * r * T
              - 4 * I * w * r ** 2 * a - (2 * r ** 2 * f * fd + 4 * (n - 1) * r * f ** 2) * b)
    lab = f"l = 1, n={n}: "
    report(lab + "trace", val(tr - (P + R + 2 * n * G) * S0 * E0))
    report(lab + "div_t", val(r * div[0] - (r * d(T) + n * T + I * w * r * P - n * r * a) * S0 * E0))
    report(lab + "div_r", val(2 * r * f ** 2 * div[1] - (2 * f ** 2 * (r * d(R) + n * R - 2 * n * G) - r * f * fd * (P - R) + 2 * I * w * r * T - 2 * n * r * f ** 2 * b) * S0 * E0))
    report(lab + "div_i", val(f * div[2] - (r ** 2 * f ** 2 * d(b) + ((n + 2) * r * f ** 2 + r ** 2 * f * fd) * b + I * w * r ** 2 * a + 2 * f * G) * S1 * E0))
    report(lab + "ein_tr", val(2 * r ** 2 * f / n * Ein[(0, 1)] - ein_tr * S0 * E0))
    report(lab + "ein_ri", val(-4 * r * f ** 2 * Ein[(1, 2)] - ein_ri * S1 * E0))
    C = 2 * f * Ein[(2, 2)] - 2 * r ** 2 * f / n * (f * Ein[(1, 1)] - Ein[(0, 0)] / f)
    report(lab + "ein_rr", val(C - ein_rr * S0 * E0))
    report(lab + "control (b dropped in ein_rr) rejected", val(C - (ein_rr + 4 * (n - 1) * r * f ** 2 * b) * S0 * E0), False)
    report(lab + "control (sign of a in div_t) rejected", val(r * div[0] - (r * d(T) + n * T + I * w * r * P + n * r * a) * S0 * E0), False)
dipole(2); dipole(3)
print("RESULT", "ALL CHECKS PASSED" if fails == 0 else f"{fails} FAILED"); sys.exit(1 if fails else 0)
