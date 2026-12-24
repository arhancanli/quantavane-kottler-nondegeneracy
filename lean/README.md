# Lean proof for one part of the paper: the radial equation of the scalar modes

Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. No `sorry`, no `native_decide`, no added axiom, no option raised.
`KTAxioms.lean` prints the main statements and the axioms they use: `propext`, `Classical.choice`, `Quot.sound`.

**Only the analysis of the radial equation is formalised.** The reduction from the tensor equation to the radial equation is not. So these files do
not prove by themselves that a Kottler metric is non-degenerate. **This alone does not prove Conjecture 3.12** of Chrusciel, Delay and Klinger
(arXiv:1710.07597).

The reduction is proved on paper in A. Canli, "Riemannian Kottler metrics with negative cosmological constant are non-degenerate" (version 1.0,
24 December 2026), called "the paper" here, Sections 2 to 4. Lemma 6 there shows that for a scalar master mode of the L2 kernel the function u is bounded near r_h
and p u' -> 0 at infinity; Lemma 5 shows that the mode is pure gauge if u = 0, and Lemma 2 that it then vanishes. These lemmas are not formalised.

## The statement

Let n >= 2, K in {1, 0, -1}, M real (negative mass is allowed), f(r) = r^2 + K - 2M/r^(n-1), and let r_h > 0 be a zero of f with f'(r_h) > 0. This says
exactly that r_h is the largest zero of f and that it is simple (`hole_iff`). The units are Ric g = -(n+1) g, that is Lambda = -n(n+1)/2.
Let k^2 > max(nK, 0), m = k^2 - nK, H = m + n(n+1)M/r^(n-1), p = f/(r^(n-2) H^2), q = k^2 [2m - (n+1)(n-2) 2M/r^(n-1)]/(2 r^n H^3), and let w be real.
If u (complex values) solves

    (p u')' = (q + w^2/(f r^(n-2) H^2)) u      for r > r_h,

if u is bounded near r_h, and if p u' -> 0 for r -> infinity (this is b = 0), then u = 0. (`no_mode`)

## Table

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
| u = h_0 Phi, h_0 = r^(n/2-1) H, turns the master equation f (f Phi')' = (V_S + w^2) Phi into the radial equation | `hasDerivAt_fsg`, `MasterSolution.radial` (KTMaster) | V_S is the printed potential, eq. (3.6), (3.7) of Kodama and Ishibashi (hep-th/0305147), for lambda = -1 in their notation, that is Lambda = -n(n+1)/2 and Ric = -(n+1)g |
| no solution Phi of the master equation | `no_master_mode` (KTMaster) | Phi bounded near r_h; (f/h_0^2)(h_0 Phi)' -> 0 at infinity |
| examples of the hypotheses for K = 1, K = 0, and K = -1 with M < 0; all hypotheses hold together for every j | `sphere_hole`, `planar_hole`, `negative_mass_hole`, `sphere_zero_mode` (KTExample, KTMaster) | |
| one value of V_S, computed by hand from the printed formula | `VS_value` (KTExample) | |

Boundedness near r_h is weaker than what smoothness on the disc gives (u = O(rho^|j|), with rho the distance from r = r_h and w = 2 pi T j), so nothing about
regularity is lost.

## The proof

With W = p alpha/r the function E = p u' u + W u^2 has the derivative

    E' = p (u' + alpha u/r)^2 + [C/(r^n H^2) + w^2/(f r^(n-2) H^2)] u^2 >= 0.

At infinity E -> 0, so E <= 0. If E were negative somewhere, then E <= -c < 0 near r_h, hence p (u^2)' <= -c there. As p vanishes to first order at r_h, u^2
would grow like log(1/(r - r_h)), but u is bounded. So E = 0, then E' = 0 and u = 0. No integral is used, and the terms with w^2 only help.
The deformation is that of Proposition 8 of the paper; the paper integrates the same identity.
A second proof by the static solution and a comparison argument exists for k^2 >= 2(n-1)K (Section 5 of the paper), so for space forms. It is not used here,
because it needs the existence of the regular static solution and its continuity in k^2.

## What is NOT formalised

- The tensor equation, the decomposition into modes, gauge invariance, and the reduction of the scalar type to the master equation.
- That an L2 kernel element gives a function u that is bounded at r_h and has b = 0 at infinity. In particular the meaning of b = 0 for Phi in the cases
  n = 2 (a Robin condition), n = 3, 4 and n >= 5.
- That u = 0 implies that the tensor vanishes.
- Regularity and decay of L2 kernel elements (elliptic theory, a theorem of Lee), and that scalar master modes have k^2 > max(nK, 0) (Lichnerowicz and Obata).
- The vector type and the tensor type, the scalar type with k = 0 and with m = 0 (l = 1 on the round sphere). The kernel element at the critical mass (K = 1) is a
  mode with k = 0, so it is not covered here. The theorem above does hold at the critical mass: there is no exception for k^2 > max(nK, 0).
- That V_S is the right potential for the linearised Einstein equation. It is copied from the literature; the files show that it fits the radial equation.

## Check

    python3 check_identities.py       # the algebraic identities in exact fractions at 400 random points
    lake update
    lake exe cache get
    lake build
    lake env lean KTAxioms.lean       # statements and axioms

The workflow `lean.yml` does this and replays every file through the kernel with `leanchecker`.
