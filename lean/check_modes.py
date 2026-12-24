"""Derives the equations of KTConstant (ConstantMode), KTVector (VectorMode) and KTTensor (TensorMode) from the full metric
g = f dt^2 + dr^2/f + r^2 gamma,  f = r^2 + K - 2M/r^(n-1),  Ric g = -(n+1) g.
h is one of the three perturbations with arbitrary functions of r times exp(i w t). The linearised tensor E = d(Ric + (n+1) g)[h], div h and tr h are computed
with sympy and compared with the equations of the Lean files at random rational points: all functions and their derivatives are independent random numbers.
Horizons: gamma = dth^2 + s^2 dph^2 (n = 2), dth^2 + s^2 (dph^2 + sin^2 ph dps^2) (n = 3), s'' = -K s, K = 1, 0, -1; for the tensor type also products of two
surfaces (n = 4, K = 1, 0, -1). Wrong variants must be rejected."""
import random, sys
import sympy as S
I, w, M, r, t = S.I, S.Symbol('w'), S.Symbol('M'), S.Symbol('r'), S.Symbol('t')
th, ph, ps, th2, ph2 = S.symbols('th ph ps th2 ph2')
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
Fr = lambda: S.Rational(rnd.randint(2, 40), rnd.randint(2, 40))
E0 = S.exp(I * w * t)

def geometry(X, g, h):
    N = range(len(X)); gi = [1 / g[a] for a in N]
    Ga = [[[S.S(0)] * len(X) for _ in N] for _ in N]
    for c in N:
        for a in N:
            for b in N:
                v = S.S(0)
                if b == c: v += S.diff(g[c], X[a])
                if a == c: v += S.diff(g[c], X[b])
                if a == b: v -= S.diff(g[a], X[c])
                if v != 0: Ga[c][a][b] = v * gi[c] / 2
    def nab(T, rank):          # covariant derivative of a tensor with lower indices, new index first
        import itertools
        out = {}
        for d in N:
            for ix in itertools.product(N, repeat=rank):
                v = S.diff(T[ix], X[d]) if T[ix] != 0 else S.S(0)
                for k in range(rank):
                    for e in N:
                        G = Ga[e][d][ix[k]]
                        if G != 0:
                            q = T[ix[:k] + (e,) + ix[k + 1:]]
                            if q != 0: v -= G * q
                out[(d,) + ix] = v
        return out
    Dh = nab(h, 2)
    dG = {(c, a, b): (Dh[(a, b, c)] + Dh[(b, a, c)] - Dh[(c, a, b)]) / 2 for c in N for a in N for b in N}   # lower index c
    DD = nab(dG, 3)
    n = len(X) - 2
    Ein = {(a, b): sum(gi[c] * (DD[(c, c, a, b)] - DD[(a, c, c, b)]) for c in N) + (n + 1) * h[(a, b)] for a in N for b in N}
    div = [sum(gi[c] * Dh[(c, c, a)] for c in N) for a in N]
    tr = sum(gi[c] * h[(c, c)] for c in N)
    return Ein, div, tr

def point(K, rel):
    """random values: r, M, w, the angles, all functions of r and their derivatives, and s with s'' = -K s (the function rel fixes other relations)"""
    q = Fr() / 60
    if K == 1: sv, cv = 2 * q / (1 + q * q), (1 - q * q) / (1 + q * q)
    elif K == 0: sv, cv = q, S.S(1)
    else: sv, cv = 2 * q / (1 - q * q), (1 + q * q) / (1 - q * q)
    return sv, cv

def reduce(e, K, num, sfun, extra):
    """value of e/exp(iwt) at the random point num"""
    e = S.expand((e / E0).subs(t, 0)) if e != 0 else S.S(0)
    for _ in range(4):
        reps = {}
        for D in e.atoms(S.Derivative):
            fn, cnt = D.expr, D.derivative_count
            if (fn, cnt) in num: reps[D] = num[(fn, cnt)]
            else:
                for s0, var in sfun:
                    if fn == s0 and cnt >= 2: reps[D] = S.diff(-K * s0, var, cnt - 2) if cnt > 2 else -K * s0
                for v0, var, rhs in extra:
                    if fn == v0 and cnt >= 2: reps[D] = S.diff(rhs, var, cnt - 2) if cnt > 2 else rhs
        if not reps: break
        e = e.subs(reps).doit()
    for k, v in num.items():
        if isinstance(k, tuple) and k[1] == 1: e = e.subs(S.Derivative(k[0], k[2] if len(k) > 2 else r), v)
    e = e.subs({k: v for k, v in num.items() if not isinstance(k, tuple)})
    return S.nsimplify(S.expand(S.simplify(e)))

fails = 0
def report(name, val, want=True):
    global fails
    ok = (val == 0) == want
    fails += not ok
    print(("ok   " if ok else "FAILED ") + name, flush=True)

def horizon(n, K):
    s = S.Function('s')(th)
    if n == 2: return [th, ph], [S.S(1), s ** 2], [(s, th)]
    return [th, ph, ps], [S.S(1), s ** 2, s ** 2 * S.sin(ph) ** 2], [(s, th)]

def numbers(K, funs, sfun):
    num = {r: Fr() + 1, M: Fr(), w: Fr()}
    for fn, k in funs:
        num[fn] = Fr()
        for j in range(1, k + 1): num[(fn, j)] = Fr()
    for s0, var in sfun:
        sv, cv = point(K, None)
        num[s0] = sv; num[(s0, 1, var)] = cv
    q = Fr() / 60
    num[ph] = 2 * S.atan(q)
    return num

def matrix(m, ent):
    h = {(a, b): S.S(0) for a in range(m) for b in range(m)}
    for (a, b), v in ent.items(): h[(a, b)] = h[(b, a)] = v * E0
    return h

def F(name): return S.Function(name)(r)
def setup(n, K):
    f = r ** 2 + K - 2 * M / r ** (n - 1)
    return f, S.diff(f, r)

def constant(n, K):
    f, fd = setup(n, K); Y, ga, sfun = horizon(n, K); X = [t, r] + Y
    P, R, T, G = F('P'), F('R'), F('T'), F('G'); z = r * G; d = lambda u, k=1: S.diff(u, r, k)
    g = [f, 1 / f] + [r ** 2 * c for c in ga]
    ent = {(0, 0): f * P, (0, 1): T / f, (1, 1): R / f}
    for i, c in enumerate(ga): ent[(2 + i, 2 + i)] = 2 * r ** 2 * G * c
    Ein, div, tr = geometry(X, g, matrix(len(X), ent))
    num = numbers(K, [(P, 3), (R, 3), (T, 3), (G, 3)], sfun)
    val = lambda e: reduce(e, K, num, sfun, [])
    ein_tr = w * (2 * f * d(z) - fd * z - f * R)
    ein_tf = f ** 2 * (2 * d(z, 2) - d(P) - d(R)) + 2 * w ** 2 * z + 2 * I * w * T
    ein_ij = (2 * (n - 1) * f ** 2 * (R - 2 * d(z)) - 2 * f * fd * z - r * (f ** 2 * (d(P) + d(R)) - 2 * f * fd * R - 2 * f ** 2 * d(R) + 2 * f * fd * d(z)
              + 2 * f ** 2 * d(z, 2) - 2 * w ** 2 * z - 2 * I * w * T) + 4 * (n + 1) * r ** 2 * f * G)
    lab = f"constant mode n={n} K={K}: "
    report(lab + "trace", val(tr - (P + R + 2 * n * G) * E0))
    report(lab + "div_t", val(r * div[0] - (r * d(T) + n * T + I * w * r * P) * E0))
    report(lab + "div_r", val(2 * r * f ** 2 * div[1] - (2 * f ** 2 * (r * d(R) + n * R - 2 * n * G) - r * f * fd * (P - R) + 2 * I * w * r * T) * E0))
    report(lab + "ein_tr", val(-2 * r * f / n * Ein[(0, 1)] - I * ein_tr * E0))
    report(lab + "ein_tf", val(-2 * r * f / n * (f * Ein[(1, 1)] - Ein[(0, 0)] / f) - ein_tf * E0))
    report(lab + "ein_ij", val(2 * f * Ein[(2, 2)] - ein_ij * E0))
    report(lab + "ein_ij, other component", val(2 * f * Ein[(3, 3)] / ga[1] - ein_ij * E0))
    report(lab + "control (sign of w^2 changed) rejected", val(-2 * r * f / n * (f * Ein[(1, 1)] - Ein[(0, 0)] / f) - (ein_tf - 4 * w ** 2 * z) * E0), False)

def vector(n, K):
    f, fd = setup(n, K); Y, ga, sfun = horizon(n, K); X = [t, r] + Y; m = len(X); s = sfun[0][0]
    a, b, H = F('a'), F('b'), F('H'); kV = Fr(); mv = kV ** 2 - (n - 1) * K; v = S.Function('v')(th); d = lambda u: S.diff(u, r)
    if n == 2:      # V = s v' dph with v'' = -(s'/s) v' - (mv + 2K) v
        rhs = -S.diff(s, th) / s * S.diff(v, th) - (mv + 2 * K) * v; V = [S.S(0), s * S.diff(v, th)]
    else:           # V = v sin^2(ph) dps with v'' = (2/s^2 - (mv + 4K)) v
        rhs = (2 / s ** 2 - (mv + 4 * K)) * v; V = [S.S(0), S.S(0), v * S.sin(ph) ** 2]
    # nabla_i V_j + nabla_j V_i = Lie derivative of gamma
    W = [V[i] / ga[i] for i in range(n)]
    lie = lambda i, j: (sum(W[k] * S.diff(ga[i], Y[k]) for k in range(n)) if i == j else 0) + ga[j] * S.diff(W[j], Y[i]) + ga[i] * S.diff(W[i], Y[j])
    g = [f, 1 / f] + [r ** 2 * c for c in ga]
    ent = {}
    for i in range(n):
        ent[(0, 2 + i)] = r ** 2 * a * V[i]; ent[(1, 2 + i)] = r ** 2 * b * V[i]
        for j in range(i, n): ent[(2 + i, 2 + j)] = -r ** 2 * H * lie(i, j) / kV
    Ein, div, tr = geometry(X, g, matrix(m, ent))
    num = numbers(K, [(a, 3), (b, 3), (H, 3)], sfun); num[v] = Fr(); num[(v, 1, th)] = Fr()
    val = lambda e: reduce(e, K, num, sfun, [(v, th, rhs)])
    At, Ar = a + I * w * H / kV, b + d(H) / kV; Fl = d(a) - I * w * b; j = n + 1; q = V[n - 1]
    lab = f"vector mode n={n} K={K}: "
    report(lab + "trace", val(tr))
    report(lab + "ein_t", val(-2 * r ** n / f * Ein[(0, j)] - (d(r ** (n + 2) * Fl) - mv * r ** n * At / f) * q * E0))
    report(lab + "ein_r", val(-2 * f * Ein[(1, j)] - (-I * w * r ** 2 * Fl - mv * f * Ar) * q * E0))
    report(lab + "div", val(r ** n * div[j] - (d(r ** (n + 2) * f * b) + mv * r ** n * H / kV + I * w * r ** (n + 2) / f * a) * q * E0))
    report(lab + "control (m_V changed) rejected", val(-2 * f * Ein[(1, j)] - (-I * w * r ** 2 * Fl - (mv + 1) * f * Ar) * q * E0), False)

def tensor(case, K):
    p, d = F('p'), lambda u: S.diff(u, r)
    if case == "flat":      # gamma flat, T = cos(k x)(dy^2 - dz^2), lambda_L = k^2
        n = 3; x, y, z = S.symbols('x y z'); k = 1; lam = 1; Y = [x, y, z]; ga = [S.S(1)] * 3; T = [S.S(0), S.cos(x), -S.cos(x)]; sfun = []
    else:                   # product of two surfaces of curvature 3K, Ric = 3K gamma, T = gamma_1 - gamma_2, lambda_L = 0
        n = 4; lam = 0; s, s2 = S.Function('s')(th), S.Function('s2')(th2); Y = [th, ph, th2, ph2]; c = S.Rational(1, 3) if K else S.S(1)
        ga = [c, c * s ** 2, c, c * s2 ** 2]; T = [ga[0], ga[1], -ga[2], -ga[3]]; sfun = [(s, th), (s2, th2)]
    f, fd = setup(n, K); X = [t, r] + Y
    Ein, div, tr = geometry(X, [f, 1 / f] + [r ** 2 * c for c in ga], matrix(len(X), {(2 + i, 2 + i): 2 * r ** 2 * p * T[i] for i in range(n)}))
    num = numbers(K, [(p, 3)], sfun)
    if case == "flat": num[Y[0]] = 2 * S.atan(Fr() / 60)
    val = lambda e: reduce(e, K, num, sfun, [])
    eq = d(r ** n * f * d(p)) - (w ** 2 * r ** n / f + (lam - 2 * (n - 1) * K) * r ** (n - 2)) * p
    lab = f"tensor mode {case} K={K}: "
    report(lab + "trace and div", sum(abs(val(e)) for e in [tr] + div))
    report(lab + "equation", val(-r ** (n - 2) * Ein[(3, 3)] - eq * T[1] * E0))
    report(lab + "control (lambda_L changed) rejected", val(-r ** (n - 2) * Ein[(3, 3)] - (eq + r ** (n - 2) * p) * T[1] * E0), False)

for K in (1, 0, -1):
    for n in (2, 3):
        constant(n, K); vector(n, K)
tensor("flat", 0)
for K in (1, 0, -1): tensor("product", K)
print("RESULT", "ALL CHECKS PASSED" if fails == 0 else f"{fails} FAILED")
sys.exit(1 if fails else 0)
