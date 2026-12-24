# Lean proofs for the paper: the radial equations of all types of modes

Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (`lake-manifest.json` is included). No `sorry`, no `native_decide`, no added axiom, no option raised.
`KTAxioms.lean` prints the main statements and the axioms they use: `propext`, `Classical.choice`, `Quot.sound`.

"The paper" is A. Canli, "Non-degeneracy of Riemannian Kottler metrics with negative cosmological constant" (version 1.2, 24 December 2026), in the folder `paper`.
The files KTBasic to KTExample are those of version 1.0, unchanged (scalar modes with k^2 > max(nK, 0)). KTSturm, KTConstant, KTCritical, KTVector, KTTensor and KTDisc were added in version 1.1,
KTDipole (scalar modes with l = 1) in version 1.2. No other Lean file with proofs was changed in version 1.2.

**What is formalised is the analysis of the ordinary differential equations for the components of a mode.** The decomposition of a tensor into modes, and the regularity and decay of
the elements of the L2 kernel, are not formalised. The linearised Einstein equations are written down in components; they are not derived from a metric in Lean. For k^2 > max(nK, 0) the starting
point is the master equation. **So these files do not prove that a Kottler metric is non-degenerate, and they do not prove Conjecture 3.12 or Conjecture B** of Chrusciel, Delay and
Klinger (arXiv:1710.07597).

Common hypotheses (structure `Hole`): n >= 2, K in {1, 0, -1}, M real (negative mass is allowed), f = r^2 + K - 2M/r^(n-1), r_h > 0, f(r_h) = 0, f'(r_h) > 0. This says exactly that r_h is the largest zero of
f and that it is simple (`hole_iff`). The units are Ric g = -(n+1) g, that is Lambda = -n(n+1)/2. M is the mu of the paper with its length l = 1. The frequency w is any real number. All equations are meant for r > r_h.

k = 0 is not K = 0. k = 0 means scalar modes that are constant on the horizon N, for every K. The toroidal horizon is K = 0; it is covered by all theorems. `no_constant_mode_torus` states the
case k = 0, K = 0 by itself.

## Scalar type, k^2 > max(nK, 0): the master equation

Let m = k^2 - nK, H = m + n(n+1)M/r^(n-1), p = f/(r^(n-2) H^2), q = k^2 [2m - (n+1)(n-2) 2M/r^(n-1)]/(2 r^n H^3). If u (complex values) solves

    (p u')' = (q + w^2/(f r^(n-2) H^2)) u,

if u is bounded near r_h, and if p u' -> 0 for r -> infinity (this is b = 0), then u = 0. (`no_mode`)

| statement | Lean name (file) | what is assumed |
| --- | --- | --- |
| the hypothesis on the horizon says: r_h is the largest zero of f, and it is simple | `hole_iff` (KTExample) | n >= 2, K in {1, 0, -1}, r_h > 0 |
| f > 0 for r > r_h | `Hole.f_pos` (KTBasic) | f(r_h) = 0, f'(r_h) > 0, nothing about other zeros |
| H > 0 for r >= r_h, also for negative mass | `Hole.H_pos` (KTBasic) | k^2 > max(nK, 0) |
| the deformed potential C is positive for a suitable alpha = A/(K + r^2) | `D_pos`, `exists_deformation` (KTPositivity) | the same; every n >= 2, every K, every mass |
| formula for C, and the derivative of the energy as a sum of squares | `hasDerivAt_Wd`, `hasDerivAt_En` (KTEnergy) | u solves the radial equation |
| b = 0 implies that u is bounded at infinity | `bounded_at_infinity` (KTInfinity) | u solves the radial equation, p u' -> 0 |
| no differentiable function u with (u^2)' <= -c/(r - r_h) is bounded at r_h | `log_blowup` (KTMain) | c > 0 |
| **the theorem above** | `no_mode_real`, `no_mode` (KTMain) | u is differentiable, p u' is differentiable and the equation holds for r > r_h; u bounded near r_h; p u' -> 0 at infinity |
| the same with the condition at infinity written as b = lim r^(4-n) u' = 0 | `no_mode_b` (KTBoundary) | the same |
| the same for the frequencies w = 2 pi T j, T = f'(r_h)/(4 pi), j any integer | `no_mode_circle` (KTMain) | the same |
| u = h_0 Phi, h_0 = r^(n/2-1) H, turns the master equation f (f Phi')' = (V_S + w^2) Phi into the radial equation | `hasDerivAt_fsg`, `MasterSolution.radial` (KTMaster) | V_S is the printed potential, eq. (3.6), (3.7) of Kodama and Ishibashi (hep-th/0305147), for lambda = -1 in their notation |
| no solution Phi of the master equation | `no_master_mode` (KTMaster) | Phi bounded near r_h; (f/h_0^2)(h_0 Phi)' -> 0 at infinity |
| examples of the hypotheses for K = 1, K = 0, and K = -1 with M < 0; all hypotheses hold together for every j | `sphere_hole`, `planar_hole`, `negative_mass_hole`, `sphere_zero_mode` (KTExample, KTMaster) | |
| one value of V_S, computed by hand from the printed formula | `VS_value` (KTExample) | |

*Proof.* With W = p alpha/r the function E = p u' u + W u^2 has the derivative p (u' + alpha u/r)^2 + [C/(r^n H^2) + w^2/(f r^(n-2) H^2)] u^2 >= 0. At infinity E -> 0, so E <= 0. If E were
negative somewhere, then E <= -c < 0 near r_h, hence p (u^2)' <= -c there. As p vanishes to first order at r_h, u^2 would grow like log(1/(r - r_h)), but u is bounded. So E = 0, then E' = 0 and
u = 0. The deformation is that of Proposition 8 of the paper; the paper integrates the same identity. The second proof (Section 5 of the paper) is not used here.

## The other modes: the equations

A mode is e^{iwt} times functions of r. Primes are derivatives in r.

**k = 0** (`ConstantMode`): h = e^{iwt} (f P dt^2 + 2 (T/f) dt dr + (R/f) dr^2 + 2 r^2 G gamma). With z = r G:

    trace    P + R + 2n G = 0
    div_t    r T' + n T + i w r P = 0
    div_r    2 f^2 (r R' + n R - 2n G) - r f f' (P - R) + 2 i w r T = 0
    ein_tr   w (2 f z' - f' z - f R) = 0
    ein_tf   f^2 (2 z'' - P' - R') + 2 w^2 z + 2 i w T = 0                                  (difference of the components tt and rr)
    ein_ij   2(n-1) f^2 (R - 2 z') - 2 f f' z - r [f^2 (P' + R') - 2 f f' R - 2 f^2 R' + 2 f f' z' + 2 f^2 z'' - 2 w^2 z - 2 i w T] + 4(n+1) r f z = 0

These are not printed in the paper. They are tr h = 0, div h = 0 and the linear part of Ric + (n+1) g = 0, with Ric_ab = Ric(g_2)_ab - n D_a D_b rho/rho and
Ric_ij = [(n-1)(K - |d rho|^2) - rho Lap(rho)] gamma_ij for a metric g_2 + rho^2 gamma. `check_constant_n.py` compares them with these formulas, in exact fractions at random points, for n = 2, 3, 7 and random rational
values of n. `check_modes.py` compares them with the full metric for n = 2, 3.

**l = 1 on the round sphere** (`DipoleMode`): K = 1, S is a function on the sphere with nabla_i nabla_j S = -gamma_ij S (so k^2 = n, m = 0), and h is e^{iwt} times

    h_tt = f P S,   h_tr = (T/f) S,   h_rr = (R/f) S,   h_ti = r^2 a nabla_i S,   h_ri = r^2 b nabla_i S,   h_ij = 2 r^2 G gamma_ij S.

In the notation of the paper a = -f_t/(k r), b = -f_r/(k r), G = H_L; there is no H_T, since S_ij = 0. The equations are

    trace    P + R + 2n G = 0
    div_t    r T' + n T + i w r P - n r a = 0
    div_r    2 f^2 (r R' + n R - 2n G) - r f f' (P - R) + 2 i w r T - 2n r f^2 b = 0
    div_i    r^2 f^2 b' + ((n+2) r f^2 + r^2 f f') b + i w r^2 a + 2 f G = 0
    ein_tr   T - i w r^2 f b - f (2 r a + r^2 a') + r^2 f' a - i w r [2 f (G + r G') - r f' G - f R] = 0
    ein_ri   2 r f^2 P' - 2 i w r T - r f f' (R - P) - 2(n-1) f^2 R - 2 f^2 P + 4(n-1) r f^2 G' - 2 i w r^3 f a' + [4(n-1) r f^2 - 2 w^2 r^3 f] b = 0
    ein_rr   2(n-1) f^2 (R - 2 r G') + 2 r f f' (R - r G') + 2 f P - 2 r f^2 P' + 4 w^2 r^2 G + 4 i w r T - 4 i w r^2 a - [2 r^2 f f' + 4(n-1) r f^2] b = 0

These are tr h = 0, div h = 0 and three of the linearised Einstein equations: the components tr and ri, and the combination of tt, rr and the part along the sphere that has no second derivatives.
The other components are not used. The equations are not printed in this form in the paper. `check_dipole.py` compares all seven with the full metric for n = 2, 3. For every n they follow by hand:

- trace and div are the formulas for a metric g_2 + r^2 gamma, with Lap S = -n S.
- If a = b = 0, the last three are the constraint equations for the slices r = const in the proof of Lemma 4 of the paper (components t and i, and the scalar equation), with k^2 = n and m = 0. Equation (8) of
  the paper needs S_ij != 0 and is not used here (the paper uses it to bring the component i into the form (9)).
- For any a, b let xi_t = r^2 a S, xi_r = r^2 b S, xi_i = 0. The tensor h - Lie_xi g has a = b = 0 and, by formula (21) of the paper,
  P - 2 i w r^2 a/f - r^2 f' b, T - f [i w r^2 b + (r^2 a)'] + r^2 f' a, R - 2 f (r^2 b)' - r^2 f' b, G - r f b in place of P, T, R, G. Inserting these, and using r^2 f'' + (n-2) r f' = 2(n-1)(f - 1), one gets
  the terms with a and b above.

**Vector type** (`VectorMode`): h_ti = r^2 a V_i, h_ri = r^2 b V_i, h_ij = 2 r^2 H V_ij, so a = f_t/r, b = f_r/r, H = H_T in the notation of the paper. With A_t = a + i w H/k_V, A_r = b + H'/k_V,
F_rt = a' - i w b, m_V = k_V^2 - (n-1)K:

    ein_t    (r^(n+2) F_rt)' = m_V r^n A_t/f
    ein_r    -i w r^2 F_rt = m_V f A_r
    div      (r^(n+2) f b)' = -m_V r^n H/k_V - i w r^(n+2) a/f

The first two are the equation D_b(r^(n+2) F^{ba}) = m_V r^n A^a of Section 6.1 of the paper, for every n. For a Killing field V one has m_V = 0 and V_ij = 0, and H does not occur in the equations; put H = 0.
`check_modes.py` compares all three with the full metric for n = 2, 3.

**Tensor type** (`TensorMode`): h_ij = 2 r^2 psi T_ij with (r^n f psi')' = [w^2 r^n/f + (lambda_L - 2(n-1)K) r^(n-2)] psi. This is equation (20) of the paper, for every n. `check_modes.py` compares it with the
full metric in examples (n = 3, flat horizon; n = 4, products of two surfaces, K = 1, 0, -1).

## The other modes: the theorems

| the paper | Lean name (file) | differences |
| --- | --- | --- |
| Section 6.3, scalar type, k = 0: no such mode in the kernel unless K = 1 and (n+1) r_h^2 = n-1 | `no_constant_mode` (KTConstant); `no_constant_mode_torus` for K = 0; `no_constant_mode_circle` for w = 2 pi T j | Other proof. The paper subtracts the variation of the mass and a gauge term, and uses the period beta and the maximum principle of Lemma 2. Here the components are solved: for w != 0 by the energy lemma for r G/f', for w = 0 by two first integrals and the behaviour at r_h |
| Section 6.3: the variation of 2 mu is constant | `ConstantMode.static_solution` (KTConstant), the constant c | only for w = 0 and G -> 0 at infinity; for w != 0 it is the equation `ein_tr` |
| Section 6.3 (iii), (iv): at the critical mass the space of these modes has dimension one | `critical_unique`, `static_mode`, `static_mode_bolt`, `static_mode_decay` (KTCritical) | the paper gets the mode by solving an elliptic equation; here it is written down: G = r^(-n-1), P = r^(-n-1) ((n-1)x - 2n r^2)/f, R = -P - 2nG, with x = 2M/r^(n-1). That it is smooth over r = r_h and in L2 is not formalised, only P - R -> 0 and the size r^(-n-1) |
| Section 6.4, scalar type, l = 1 on the round sphere: no such mode in the kernel, for every mass and every real w | `no_dipole_mode` (KTDipole) | the same idea, h = Lie_xi g and then xi = 0. The paper takes xi from a differential equation of second order and counts solutions; here xi_i = r^2 q nabla_i S with (2 w^2 r^2 + r f') q = f P - 2 i w r^2 a - r f' G, and h = Lie_xi g is a consequence of the equations. Instead of the maximum principle for abs(xi) (Lemma 2), the mean of abs(xi)^2 over the sphere is used, and no smoothness of xi at r_h (Lemma 3) is needed |
| a maximum principle for functions of r, used for l = 1 | `subharmonic_zero` (KTDipole) | F >= 0, W F' increasing, 0 < W <= L (r - r_h), F bounded near r_h, F -> 0 at infinity; then F = 0 |
| the critical mass, equation (2) of the paper | `critical_hole` (KTCritical) | existence of the hole for every n >= 2, with M = n/(n+1) r_h^(n-1) |
| Section 6.1, vector type, m_V > 0 | `VectorMode.zero_of_pos` (KTVector) | the energy identity of the paper for A, as a monotone energy instead of an integral. The last step of the paper (h is pure gauge, Lemma 2) is replaced by a second energy identity, for H_T, which uses div h = 0 |
| Section 6.1, vector type, m_V = 0 (V a Killing field) | `VectorMode.zero_of_killing` (KTVector) | the same; instead of the function lambda with A = d lambda the equation div h = 0 is used |
| Section 6.1, both cases | `no_vector_mode` (KTVector) | m_V >= 0, and k_V != 0 if m_V != 0, are hypotheses. They are true for every V on a closed manifold |
| Section 6.2, tensor type, Theorem 2 (b): no mode under the bound (3) | `no_tensor_mode` (KTTensor) | the same substitution psi = r^(-(n-1)/2) chi for K = 1, 0; no substitution for K = -1 |
| the energy argument for k = 0, the vector type and the tensor type | `sturm` (KTSturm) | (P u')' = Q u, P > 0, Q >= 0, u -> 0 at infinity; at r_h either u -> 0, or u bounded and P <= L (r - r_h) |
| (5) in Section 2, for functions: if e^{ij theta} H(r) is continuous on the disc, then H is bounded near r_h, and H -> 0 if j != 0 | `disc_limit` (KTDisc) | only this weaker form; for the components of one-forms and tensors the conditions are stated in words below |

## Hypotheses at the ends, in words

Smooth at r = r_h means smooth on the disc with coordinates (t, r), whose centre is r = r_h.

- k = 0: G is bounded near r_h. If w = 0, also P - R -> 0 (at the centre a rotation-invariant symmetric tensor on the disc is a multiple of the metric) and
  T -> 0 (this is h(d_t, f d_r), and d_t vanishes at the centre). At infinity G -> 0.
- l = 1: near r_h the functions P and G are bounded, a = O(sqrt f), and G = O(sqrt f) if w != 0. (P is a component of h in an orthonormal frame; f_t = h(d_t, .) up to a factor, and d_t has length sqrt f;
  G is a smooth function on the disc, and sqrt f is comparable to the distance from the centre.) At infinity r P, r a, r G -> 0. Nothing is assumed about R, T, b.
- Vector type: a -> 0 at r_h (d_t vanishes there), H bounded, H -> 0 if w != 0 (a smooth function with nonzero frequency vanishes at
  the centre), f b -> 0 if w = 0 (f d_r vanishes there). At infinity a -> 0 and H -> 0.
- Tensor type: psi bounded near r_h, r^((n-1)/2) psi -> 0 at infinity.

For an element of the L2 kernel the conditions at r_h follow from smoothness and those at infinity from Lemma 1 of the paper (a theorem of Lee); this is not formalised.
The conditions at r_h cannot be dropped: `rotation_mode` (the first order of a slow rotation) satisfies all equations of vector type with w = 0, m_V = 0 and tends to zero at
infinity, and `static_mode` does the same for k = 0 at every mass. These two also show that the equations have solutions other than zero.
For l = 1 there are such examples too, by hand and not in Lean: w = 0, P = R = b = G = 0, a = s/r^2, T = f s' - f' s satisfy all seven equations if f (r s'' + n s') = (2(n+1) r + n/r) s. The solutions of this
equation that vanish at r_h grow like r^2, so r a -> 0 fails; those that decay at infinity (like r^(-n-1)) do not vanish at r_h, so a = O(sqrt f) fails.

## What is NOT formalised

- The decomposition into modes, and that P_L h = 0 for h in L2 implies the component equations.
- Regularity and decay of the elements of the L2 kernel (elliptic theory, a theorem of Lee), and so the conditions at r_h and at infinity.
- For k^2 > max(nK, 0): the reduction of the linearised Einstein equations to the master equation, that a kernel element gives a function u that is bounded at r_h and has b = 0 at infinity, and that u = 0
  implies that the tensor vanishes. The potential V_S is copied from the literature; the files show that it fits the radial equation.
- Theorem 2 (c), the modes that exist when the bound (3) fails; that constant curvature implies (3); m_V >= 0; that scalar modes with k > 0 have k^2 >= nK, with equality for K = 1 only on
  the round sphere, where nabla_i nabla_j S = -gamma_ij S (Lichnerowicz, Obata).

## Check

    python3 check_identities.py       # identities of the master equation, exact fractions at random points
    python3 check_constant_n.py       # the equations for k = 0, any n, exact fractions
    python3 check_modes.py            # the component equations from the full metric; needs sympy, takes less than a minute
    python3 check_dipole.py           # the same for l = 1; needs sympy and check_modes.py
    lake exe cache get
    lake build
    lake env lean KTAxioms.lean > axioms.txt
    python3 check_axioms.py axioms.txt

The workflow `lean.yml` does this and replays every file through the kernel with `leanchecker`, which is part of Lean. Its last step prints one line that begins with RESULT.
