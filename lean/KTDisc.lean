import KTSturm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The condition at the centre of the disc, for functions

The points `(t, r)` with `r ≥ r_h` form a disc with polar coordinates `(ρ(r), θ)`, `θ = 2πt/β`, and `e^{iwt} = e^{ijθ}` for `w = 2πj/β`. If a function
`e^{ijθ} H(r)` extends continuously to the centre `r = r_h`, then `H` is bounded near `r_h`, and `H → 0` if `j ≠ 0`. This is the hypothesis on `G` in
`no_constant_mode`, on `H` in `no_vector_mode` and on `ψ` in `no_tensor_mode`.
-/

open Set Filter Complex
open scoped Topology

namespace Kottler

/-- The disc is the complex plane near `0`, the point with polar coordinates `(ρ, θ)` is `ρ e^{iθ}`, and `U` is the function on the disc. -/
theorem disc_limit {U : ℂ → ℂ} {H : ℝ → ℂ} {ρ : ℝ → ℝ} {rh : ℝ} {j : ℤ} (hU : ContinuousAt U 0) (hρ : Tendsto ρ (𝓝[>] rh) (𝓝 0))
    (hH : ∀ r, rh < r → ∀ θ : ℝ, U ((ρ r : ℂ) * Complex.exp ((θ : ℂ) * I)) = Complex.exp ((j : ℂ) * (θ : ℂ) * I) * H r) :
    (∃ B, ∀ᶠ r in 𝓝[>] rh, ‖H r‖ ≤ B) ∧ (j ≠ 0 → Tendsto H (𝓝[>] rh) (𝓝 0)) := by
  have h1 : ∀ θ : ℝ, Tendsto (fun r => U ((ρ r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[>] rh) (𝓝 (U 0)) := by
    intro θ
    have h2 : Tendsto (fun r => (ρ r : ℂ) * Complex.exp ((θ : ℂ) * I)) (𝓝[>] rh) (𝓝 (((0 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))) :=
      ((continuous_ofReal.tendsto 0).comp hρ).mul_const _
    rw [ofReal_zero, zero_mul] at h2
    exact hU.tendsto.comp h2
  have h3 : Tendsto H (𝓝[>] rh) (𝓝 (U 0)) := by
    refine (h1 0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hH r hr 0]; simp
  refine ⟨⟨‖U 0‖ + 1, h3.norm.eventually (ge_mem_nhds (lt_add_one ‖U 0‖))⟩, fun hj => ?_⟩
  have h4 : Tendsto (fun r => -H r) (𝓝[>] rh) (𝓝 (U 0)) := by
    refine (h1 (Real.pi / j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have e : (j : ℂ) * ((Real.pi / j : ℝ) : ℂ) * I = (Real.pi : ℂ) * I := by
      have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
      push_cast
      field_simp
    rw [hH r hr, e, Complex.exp_pi_mul_I]; ring
  have h5 : U 0 = -U 0 := tendsto_nhds_unique h4 h3.neg
  have h6 : U 0 = 0 := by linear_combination (1 / 2 : ℂ) * h5
  rw [h6] at h3
  exact h3

end Kottler
