import KTMaster

/-!
# The condition at infinity in the form `b = lim r^(4-n) u' = 0`

As `f/r² → 1` and `H → m`, the two conditions `r^(4-n) u' → 0` and `p u' → 0` are the same up to the factor `1/m²`.
-/

open Set Filter
open scoped Topology

namespace Kottler

variable {n : ℕ} {K M rh k2 w : ℝ}

theorem p_eq_rpow (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    p n K M k2 r = f n K M r / r ^ 2 / H n K M k2 r ^ 2 * r ^ ((4 : ℝ) - n) := by
  have h1 : r ^ ((4 : ℝ) - n) = r ^ 4 / r ^ n := by
    rw [Real.rpow_sub hr, Real.rpow_natCast]
    congr 1
    exact_mod_cast Real.rpow_natCast r 4
  have hP : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [h1, (pow_split hn r).2, p]
  by_cases hH : H n K M k2 r = 0
  · simp [hH]
  · field_simp

theorem pu_tendsto (hn : 2 ≤ n) (hm : k2 - n * K ≠ 0) {u' : ℝ → ℂ}
    (hb : Tendsto (fun r => ((r ^ ((4 : ℝ) - n) : ℝ) : ℂ) * u' r) atTop (𝓝 0)) :
    Tendsto (fun r => (p n K M k2 r : ℂ) * u' r) atTop (𝓝 0) := by
  have h1 := (f_div_tendsto hn K M).div ((H_tendsto hn K M k2).pow 2) (pow_ne_zero 2 hm)
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul hb
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  show ((f n K M r / r ^ 2 / H n K M k2 r ^ 2 : ℝ) : ℂ) * (((r ^ ((4 : ℝ) - n) : ℝ) : ℂ) * u' r) = _
  rw [p_eq_rpow hn hr, ← mul_assoc, ← Complex.ofReal_mul]

/-- **No mode, with `b = lim r^(4-n) u' = 0` at infinity.** -/
theorem no_mode_b (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) {u u' : ℝ → ℂ}
    (hu : RadialSolutionC n K M rh k2 w u u') (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖u r‖ ≤ B)
    (hb : Tendsto (fun r => ((r ^ ((4 : ℝ) - n) : ℝ) : ℂ) * u' r) atTop (𝓝 0)) : ∀ r, rh < r → u r = 0 :=
  no_mode h hk hk' hu hreg (pu_tendsto h.two_le (by linarith) hb)

end Kottler
