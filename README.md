# Non-degeneracy of Riemannian Kottler metrics with negative cosmological constant

**Arhan Canli** (Quantavane). Preprint, version 1.2, 24 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

A Riemannian Kottler metric is the static black hole with cosmological constant Λ < 0 with time replaced by a periodic imaginary time: g = f dt² + dr²/f + r²γ on R² × N, with f = K + r²/ℓ² − 2μ/r^(n−1) and a closed horizon N of dimension n ≥ 2 with Ric γ = (n−1)Kγ, K = 1, 0, −1. It is called non-degenerate if the linearised Einstein operator P_L = Δ_L + 2(n+1)/ℓ² has no L² kernel. P. T. Chruściel, E. Delay and P. Klinger conjectured in 2017 ([arXiv:1710.07597](https://arxiv.org/abs/1710.07597), Conjecture B):

> P_L has no L²-kernel except if K = 1 and μ is given by (1.1).

The mass (1.1) is the one at which the temperature is minimal, r_h² = ℓ²(n−1)/(n+1).

## Results
**Theorem 1.** The conjecture is true for compact horizons of constant curvature. (The 2017 paper introduces the metrics for Einstein horizons and assumes constant curvature in its analysis of the master equations; the 2018 paper of Klinger, which repeats the conjecture, assumes it throughout.) At the critical mass the kernel has dimension one: the variation of the mass.

**Theorem 2.** For every closed Einstein horizon the kernel contains only modes of tensor type, apart from the critical mass. There are none for any mass if the Lichnerowicz Laplacian of N on transverse traceless tensors is at least (n−1)(9−n)/4 for K = 1, at least 0 for K = 0, at least −2(n−1) for K = −1. For K = 1 and K = 0 this is also necessary: if it fails, infinitely many masses are degenerate. So for general Einstein horizons, for example S² × S³, the statement of the conjecture is false.

**Consequences**, with theorems of Lee, Anderson, Chruściel, Delay and Klinger: near each of these metrics that is non-degenerate there are Einstein metrics with prescribed conformal infinity, static black holes and stationary black holes, and near the Horowitz–Myers solitons stationary and time-periodic vacuum metrics without horizon.

## What was known, and what is added
- Kodama and Ishibashi (2003): the master equations and the method of deformed potentials.
- H. Kodama ([hep-th/0403239](https://arxiv.org/abs/hep-th/0403239), 2004): there are no static modes, for all masses and dimensions, for horizons of constant curvature.
- Gibbons and Hartnoll (2002): the bound for tensor modes for K = 1. Delay ([arXiv:2611.30754](https://arxiv.org/abs/2611.30754), November 2026): a horizon with K = 1 that violates it gives a degenerate metric; the reductions for Einstein horizons; static scalar modes for n = 7 and large holes or flat horizons.
- Anderson, Chruściel and Delay (2005): K = −1 in an interval of masses that contains all negative ones, and n = 2.
- Chruściel, Delay and Klinger (2017): the problem, the critical mass, tensor and vector modes for all masses, scalar modes for n = 2 and for ranges of small masses. Klinger ([arXiv:1806.05023](https://arxiv.org/abs/1806.05023), 2018): the modes without a master equation. After this, Conjecture B was reduced to one statement on scalar modes (Conjecture 3.12).

Added here: this statement for all masses and dimensions, that is, the modes that depend on t, and the static ones on Einstein horizons that Kodama left open (Delay has them for n = 7 and large holes); the general statement for Einstein horizons; a proof that starts from the Einstein equations and also contains the parts that were known.

## Limits
Nothing is proved about the limit of a degenerate horizon, about charge or rotation, or about a spectral gap that is uniform in the mass. For K = −1 we do not know whether the condition on tensor modes is necessary. Non-degeneracy does not imply stability of the Lorentzian black hole.

## Programs
Details are in `programs/README.txt`. The proofs do not depend on them.

| Program | What it does |
|---|---|
| `check_reduction.py` | from the constraint equations to the master equation, exact modulo a prime, with random values of n, k², ω² and μ |
| `check_einstein.py` | the same from the full metric, independent code; dimension of the solution spaces (needs numpy) |
| `check_deformation.py` | the identities behind the positive potential, and its sign at random points |
| `check_second_proof.py` | Kodama's static equation and the signs in the second proof |
| `check_tensor.py` | the bound for tensor modes |

## Formal proofs
The folder `lean/` contains Lean 4 proofs (with Mathlib) of the analysis of the radial equations, for all types of modes. For n ≥ 2, K = 1, 0, −1, every real mass with a simple horizon r_h and every real frequency:

- scalar modes with k² > max(nK, 0): a solution of the master equation that is bounded near r_h and has b = 0 at infinity is zero (with the positivity of f, H and of the deformed potential, and the agreement with the potential printed by Kodama and Ishibashi);
- scalar modes with k = 0 (constant on the horizon): there are none, except for K = 1 and the critical mass, where the space of these modes has dimension one and is written down;
- scalar modes with l = 1 on the round sphere (added in version 1.2): there are none;
- vector type: there are none;
- tensor type: there are none under the bound of Theorem 2.

The files use only the three standard axioms of Lean and no `sorry`; a workflow builds them and replays them through the kernel.

**This does not prove Theorem 1, Theorem 2, Conjecture 3.12 or Conjecture B.** In Lean the equations for the components of a mode are hypotheses, and so are the conditions at r_h and at infinity. Programs in the same folder compare the equations with the linearised Ricci tensor. Not formalised: the decomposition into modes, regularity and decay of the elements of the L² kernel, the reduction of the scalar type with k² > max(nK, 0) to the master equation, that l = 1 on the round sphere is the only scalar case with k² = nK > 0, part (c) of Theorem 2, and that constant curvature implies the bound for tensor modes. For these the paper is the only proof. Details: `lean/README.md`.

## Status
Not peer reviewed, and nobody outside the project has checked it. Only the analysis of the radial equations is formalised (see Formal proofs), not the proofs as a whole. AI tools were used for assistance in all parts of this work: finding and writing the proofs, the programs, the Lean files, the literature search, the internal checks and the text. The author takes responsibility for the content.

## Versions
- 1.2 (24 December 2026): Lean file for the scalar modes with l = 1 (`lean/KTDipole.lean`). In the paper only the paragraph on the formal part in the last section is changed.
- 1.1 (24 December 2026): Lean files for the scalar modes with k = 0, for the vector type and for the tensor type. In the paper only the paragraph on the formal part in the last section is changed.
- 1.0 (24 December 2026): the paper, the programs, and the Lean files for scalar modes with k² > max(nK, 0).

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
