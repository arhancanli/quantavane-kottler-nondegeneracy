import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The functions of the radial equation, and their signs outside the horizon

`n ≥ 2` is the dimension of the horizon space, `K ∈ {1, 0, -1}` its curvature, `M` the mass, `k2 = k²` the eigenvalue
and `w` the frequency. Units: `Ric g = -(n+1) g`, that is `Λ = -n(n+1)/2`.
-/

open Set Filter
open scoped Topology

namespace Kottler

/-- `x(r) = 2M / r^(n-1)`. -/
noncomputable def x (n : ℕ) (M r : ℝ) : ℝ := 2 * M / r ^ (n - 1)

/-- `f(r) = r² + K - 2M / r^(n-1)`. -/
noncomputable def f (n : ℕ) (K M r : ℝ) : ℝ := r ^ 2 + K - 2 * M / r ^ (n - 1)

/-- `H(r) = m + n(n+1)M / r^(n-1)` with `m = k² - nK`. -/
noncomputable def H (n : ℕ) (K M k2 r : ℝ) : ℝ := k2 - n * K + n * (n + 1) / 2 * (2 * M / r ^ (n - 1))

/-- `p = f / (r^(n-2) H²)`. -/
noncomputable def p (n : ℕ) (K M k2 r : ℝ) : ℝ := f n K M r / (r ^ (n - 2) * H n K M k2 r ^ 2)

/-- `q = k² [2m - (n+1)(n-2) x] / (2 rⁿ H³)`. -/
noncomputable def q (n : ℕ) (K M k2 r : ℝ) : ℝ :=
  k2 * (2 * (k2 - n * K) - (n + 1) * (n - 2) * (2 * M / r ^ (n - 1))) / (2 * r ^ n * H n K M k2 r ^ 3)

/-- The coefficient of `u` in the radial equation. -/
noncomputable def Q (n : ℕ) (K M k2 w r : ℝ) : ℝ :=
  q n K M k2 r + w ^ 2 / (f n K M r * (r ^ (n - 2) * H n K M k2 r ^ 2))

/-- The horizon: `r_h > 0` is a simple zero of `f` with `f'(r_h) > 0`. That `f > 0` for `r > r_h` is a consequence
(`Hole.f_pos`). -/
structure Hole (n : ℕ) (K M rh : ℝ) : Prop where
  two_le : 2 ≤ n
  curv : K = 1 ∨ K = 0 ∨ K = -1
  rh_pos : 0 < rh
  zero : f n K M rh = 0
  simple : 0 < deriv (f n K M) rh

variable {n : ℕ} {K M rh k2 : ℝ}

theorem f_eq (n : ℕ) (K M r : ℝ) : f n K M r = r ^ 2 + K - x n M r := rfl
theorem H_eq (n : ℕ) (K M k2 r : ℝ) : H n K M k2 r = k2 - n * K + n * (n + 1) / 2 * x n M r := rfl

theorem hasDerivAt_pow' (j : ℕ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (fun r : ℝ => r ^ j) (j * r ^ j / r) r := by
  refine (hasDerivAt_pow j r).congr_deriv ?_
  rcases j with _ | j
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem cast_pred (hn : 2 ≤ n) : ((n - 1 : ℕ) : ℝ) = n - 1 := by
  rw [Nat.cast_sub (by omega)]; simp

theorem hasDerivAt_x (hn : 2 ≤ n) (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (x n M) (-((n : ℝ) - 1) * x n M r / r) r := by
  have h := ((hasDerivAt_pow' (n - 1) hr).inv (pow_ne_zero _ hr)).const_mul (2 * M)
  refine HasDerivAt.congr_deriv (f := x n M) h ?_
  have hp : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr
  rw [cast_pred hn, x]
  field_simp

theorem hasDerivAt_f (hn : 2 ≤ n) (K M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (f n K M) (2 * r + ((n : ℝ) - 1) * x n M r / r) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + K) (2 * r) r := by simpa using (hasDerivAt_pow 2 r).add_const K
  have h := h1.sub (hasDerivAt_x hn M hr)
  refine HasDerivAt.congr_deriv (f := f n K M) h ?_
  ring

theorem hasDerivAt_H (hn : 2 ≤ n) (K M k2 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (H n K M k2) (-(n * (n + 1) / 2 * (((n : ℝ) - 1) * x n M r / r))) r := by
  have h := ((hasDerivAt_x hn M hr).const_mul ((n : ℝ) * (n + 1) / 2)).const_add (k2 - n * K)
  refine HasDerivAt.congr_deriv (f := H n K M k2) h ?_
  ring

namespace Hole

variable (h : Hole n K M rh)
include h

theorem n_ge : (2 : ℝ) ≤ n := by exact_mod_cast h.two_le

/-- `x(r_h) = r_h² + K`. -/
theorem x_rh : x n M rh = rh ^ 2 + K := by have := h.zero; rw [f_eq] at this; linarith

/-- The zero is simple: `(n+1) r_h² + (n-1) K > 0`. -/
theorem simple' : 0 < ((n : ℝ) + 1) * rh ^ 2 + (n - 1) * K := by
  have h1 := h.simple
  have hr := h.rh_pos
  rw [(hasDerivAt_f h.two_le K M hr.ne').deriv, h.x_rh] at h1
  have h2 := mul_pos hr h1
  have e : rh * (2 * rh + ((n : ℝ) - 1) * (rh ^ 2 + K) / rh) = ((n : ℝ) + 1) * rh ^ 2 + (n - 1) * K := by
    field_simp; ring
  rwa [e] at h2

/-- `x(r) = x(r_h) (r_h/r)^(n-1)`. -/
theorem x_eq {r : ℝ} (hr : rh < r) : x n M r = (rh ^ 2 + K) * (rh / r) ^ (n - 1) := by
  have h0 := h.rh_pos
  have h1 : 0 < r := h0.trans hr
  rw [← h.x_rh, x, x, div_pow]
  field_simp

omit h in
theorem ratio_mem (h0 : 0 < rh) {r : ℝ} (hr : rh < r) : 0 < rh / r ∧ rh / r < 1 :=
  ⟨div_pos h0 (h0.trans hr), (div_lt_one (h0.trans hr)).2 hr⟩

theorem Y_mem {r : ℝ} (hr : rh < r) : 0 < (rh / r) ^ (n - 1) ∧ (rh / r) ^ (n - 1) ≤ 1 := by
  obtain ⟨h1, h2⟩ := ratio_mem h.rh_pos hr
  exact ⟨pow_pos h1 _, pow_le_one₀ h1.le h2.le⟩

/-- **`f > 0` outside the horizon.** -/
theorem f_pos {r : ℝ} (hr : rh < r) : 0 < f n K M r := by
  have h0 := h.rh_pos
  have hr0 : 0 < r := h0.trans hr
  obtain ⟨hY0, hY1⟩ := h.Y_mem hr
  obtain ⟨hs0, hs1⟩ := ratio_mem h0 hr
  rw [f_eq, h.x_eq hr]
  have hsq : rh ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr h0.le two_ne_zero
  rcases le_or_gt 0 (rh ^ 2 + K) with hx | hx
  · nlinarith [mul_le_mul_of_nonneg_left hY1 hx]
  · have hK : K = -1 := by
      rcases h.curv with h1 | h1 | h1
      · rw [h1] at hx; nlinarith [sq_nonneg rh]
      · rw [h1] at hx; nlinarith [sq_nonneg rh]
      · exact h1
    have hB : 1 + ((n - 1 : ℕ) : ℝ) * (rh / r - 1) ≤ (rh / r) ^ (n - 1) := by
      have := one_add_mul_le_pow (a := rh / r - 1) (by linarith) (n - 1)
      simpa using this
    rw [cast_pred h.two_le] at hB
    have hs := h.simple'
    have hn := h.n_ge
    rw [hK] at hs hx ⊢
    have key : 0 < (r - rh) * (r * (r + rh) - (1 - rh ^ 2) * (n - 1)) / r := by
      refine div_pos (mul_pos (sub_pos.2 hr) ?_) hr0
      nlinarith [mul_pos h0 hr0]
    have e : (r - rh) * (r * (r + rh) - (1 - rh ^ 2) * (n - 1)) / r
        = r ^ 2 + -1 - (rh ^ 2 + -1) * (1 + ((n : ℝ) - 1) * (rh / r - 1)) := by field_simp; ring
    rw [e] at key
    nlinarith [mul_le_mul_of_nonpos_left hB hx.le]

/-- **`H > 0` outside the horizon**, for `k² > max(nK, 0)`. -/
theorem H_pos (hk : 0 < k2) (hk' : n * K < k2) {r : ℝ} (hr : rh ≤ r) : 0 < H n K M k2 r := by
  have hn := h.n_ge
  have hc : 0 < (n : ℝ) * (n + 1) / 2 := by positivity
  have hxr : 0 ≤ x n M r ∨ (K = -1 ∧ rh ^ 2 + K ≤ x n M r) := by
    have hx : x n M r = (rh ^ 2 + K) * (rh / r) ^ (n - 1) := by
      rcases hr.eq_or_lt with h1 | h1
      · rw [← h1, h.x_rh, div_self h.rh_pos.ne', one_pow, mul_one]
      · exact h.x_eq h1
    have hY : 0 < (rh / r) ^ (n - 1) ∧ (rh / r) ^ (n - 1) ≤ 1 := by
      rcases hr.eq_or_lt with h1 | h1
      · rw [← h1, div_self h.rh_pos.ne', one_pow]; norm_num
      · exact h.Y_mem h1
    rcases le_or_gt 0 (rh ^ 2 + K) with h1 | h1
    · left; rw [hx]; exact mul_nonneg h1 hY.1.le
    · right
      refine ⟨?_, by rw [hx]; nlinarith [hY.2]⟩
      rcases h.curv with h2 | h2 | h2
      · rw [h2] at h1; nlinarith [sq_nonneg rh]
      · rw [h2] at h1; nlinarith [sq_nonneg rh]
      · exact h2
  rw [H_eq]
  rcases hxr with h1 | ⟨h1, h2⟩
  · have := mul_nonneg hc.le h1
    linarith
  · have hs := h.simple'
    rw [h1] at hs h2 ⊢
    have h3 : -1 < (n + 1) / 2 * x n M r := by nlinarith
    nlinarith

end Hole

end Kottler
