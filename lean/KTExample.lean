import KTBoundary

/-!
# Tests of the hypotheses

`hole_iff`: the structure `Hole` says exactly that `r_h` is the largest zero of `f` and that it is simple. `sphere_hole` is an
example with `K = 1`; examples with `K = 0` and with `K = -1`, `M < 0` are in `KTMaster`. The zero function satisfies all
hypotheses of `no_mode_circle` for every `j`, so the hypotheses do not contradict each other. `VS_value` compares the
potential with a value computed by hand from the printed formula.
-/

open Set Filter
open scoped Topology

namespace Kottler

/-- **`Hole` means: `r_h` is the largest zero of `f`, and it is simple.** -/
theorem hole_iff {n : ℕ} {K M rh : ℝ} (hn : 2 ≤ n) (hK : K = 1 ∨ K = 0 ∨ K = -1) (hr : 0 < rh) :
    Hole n K M rh ↔ f n K M rh = 0 ∧ deriv (f n K M) rh ≠ 0 ∧ ∀ r, rh < r → f n K M r ≠ 0 := by
  constructor
  · exact fun h => ⟨h.zero, h.simple.ne', fun r h1 => (h.f_pos h1).ne'⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hn, hK, hr, h1, ?_⟩
    have hd := (hasDerivAt_f hn K M hr.ne').differentiableAt.hasDerivAt
    -- `f > 0` for large `r` and there is no zero on `(r_h, ∞)`, so `f > 0` there
    have hlim := (f_div_tendsto hn K M).eventually (lt_mem_nhds one_pos)
    obtain ⟨R, hR⟩ := (hlim.and (eventually_gt_atTop rh)).exists
    have hfR : 0 < f n K M R := by
      have := mul_pos hR.1 (by have := hr.trans hR.2; positivity : 0 < R ^ 2)
      rwa [div_mul_cancel₀] at this
      exact (pow_pos (hr.trans hR.2) 2).ne'
    have hpos : ∀ r, rh < r → 0 < f n K M r := by
      intro r hr1
      by_contra hneg
      have hc : ContinuousOn (f n K M) (uIcc r R) := fun s hs =>
        (hasDerivAt_f hn K M (hr.trans (lt_of_lt_of_le (lt_min hr1 hR.2) hs.1)).ne').continuousAt.continuousWithinAt
      obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hc
        (show (0 : ℝ) ∈ uIcc _ _ from ⟨(min_le_left _ _).trans (not_lt.1 hneg), hfR.le.trans (le_max_right _ _)⟩)
      exact h3 s (lt_of_lt_of_le (lt_min hr1 hR.2) hs.1) hs0
    refine lt_of_le_of_ne ?_ h2.symm
    have hs : Tendsto (slope (f n K M) rh) (𝓝[Ioi rh] rh) (𝓝 (deriv (f n K M) rh)) :=
      hd.tendsto_slope.mono_left (nhdsWithin_mono rh (show Ioi rh ⊆ {rh}ᶜ from fun s hs => ne_of_gt hs))
    refine ge_of_tendsto hs ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, h1, sub_zero]
    exact (div_pos (hpos s hs) (sub_pos.2 hs)).le

/-- A test with `K = 1`: `n = 3`, `M = 1`, `r_h = 1`. -/
theorem sphere_hole : Hole 3 1 1 1 where
  two_le := by norm_num
  curv := Or.inl rfl
  rh_pos := one_pos
  zero := by norm_num [f]
  simple := by
    rw [(hasDerivAt_f (by norm_num) 1 1 one_ne_zero).deriv]
    norm_num [x]

/-- The zero function satisfies the radial equation, for all parameters. -/
theorem zero_radial (n : ℕ) (K M rh k2 w : ℝ) : RadialSolutionC n K M rh k2 w (fun _ => 0) (fun _ => 0) where
  du := fun r _ => by simpa using hasDerivAt_const r (0 : ℂ)
  eq := fun r _ => by simpa using hasDerivAt_const r (0 : ℂ)

/-- All hypotheses of `no_mode_circle` hold together for every `j`, here for `n = 3`, `K = 1`, `M = 1`, `r_h = 1` and `k² = 8`
(the value for `l = 2` on the round three-sphere), with `u = 0`. -/
theorem sphere_zero_mode (j : ℤ) :
    Hole 3 1 1 1 ∧ (0 : ℝ) < 8 ∧ ((3 : ℕ) : ℝ) * 1 < 8 ∧
      RadialSolutionC 3 1 1 1 8 (2 * Real.pi * (deriv (f 3 1 1) 1 / (4 * Real.pi)) * j) (fun _ => 0) (fun _ => 0) ∧
      (∃ B : ℝ, ∀ᶠ r in 𝓝[>] (1 : ℝ), ‖(fun _ : ℝ => (0 : ℂ)) r‖ ≤ B) ∧
      Tendsto (fun r => (p 3 1 1 8 r : ℂ) * (fun _ : ℝ => (0 : ℂ)) r) atTop (𝓝 0) :=
  ⟨sphere_hole, by norm_num, by norm_num, zero_radial _ _ _ _ _ _, ⟨0, by simp⟩, by simp⟩

/-- A value of the potential: `n = 3`, `K = 1`, `M = 1`, `k² = 8`, `r = 2`. -/
theorem VS_value : VS 3 1 1 8 2 = 171 / 128 := by norm_num [VS, f, H, x]

end Kottler
