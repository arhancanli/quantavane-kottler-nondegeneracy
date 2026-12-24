import KTInfinity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# No nonzero solution that is regular at the horizon and has `b = 0` at infinity

`no_mode`: for every `n ≥ 2`, `K ∈ {1, 0, -1}`, every mass with a simple horizon, every `k² > max(nK, 0)` and every real `w`
the only solution of the radial equation that is bounded near `r_h` and satisfies `p u' → 0` at infinity is zero.
-/

open Set Filter
open scoped Topology

namespace Kottler

/-- If `(u²)' ≤ -c/(r - r_h)` near `r_h`, then `u` is not bounded there. -/
theorem log_blowup {u u' : ℝ → ℝ} {rh r1 c B : ℝ} (h1 : rh < r1) (hc : 0 < c) (hu : ∀ r ∈ Ioo rh r1, HasDerivAt u (u' r) r)
    (hd : ∀ r ∈ Ioo rh r1, 2 * (u r * u' r) ≤ -(c / (r - rh))) (hB : ∀ r ∈ Ioo rh r1, |u r| ≤ B) : False := by
  have hg : ∀ r ∈ Ioo rh r1, HasDerivAt (fun r => u r ^ 2 + c * Real.log (r - rh)) (2 * (u r * u' r) + c / (r - rh)) r := by
    intro r hr
    have h2 : r - rh ≠ 0 := (sub_pos.2 hr.1).ne'
    have h3 := ((hu r hr).fun_pow 2).fun_add ((((hasDerivAt_id r).sub_const rh).log h2).const_mul c)
    refine h3.congr_deriv ?_
    simp only [id]; push_cast; ring
  have hanti : AntitoneOn (fun r => u r ^ 2 + c * Real.log (r - rh)) (Ioo rh r1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo rh r1) (fun r hr => (hg r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]; exact fun r hr => (hg r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro r hr; rw [(hg r hr).deriv]; have := hd r hr; linarith
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (rh + r1) / 2 := ⟨_, rfl⟩
  have hr2m : r2 ∈ Ioo rh r1 := by rw [hr2]; constructor <;> linarith
  have hl : Tendsto (fun r => c * Real.log (r - rh)) (𝓝[>] rh) atBot := by
    refine Tendsto.const_mul_atBot hc (Real.tendsto_log_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Tendsto (fun r : ℝ => r - rh) (𝓝 rh) (𝓝 (rh - rh)) := (continuous_id.sub continuous_const).tendsto rh
      rw [sub_self] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.2 (show rh < r from hr)
  have h5 := hl.eventually (eventually_lt_atBot (u r2 ^ 2 + c * Real.log (r2 - rh) - B ^ 2))
  have h6 : ∀ᶠ r in 𝓝[>] rh, r ∈ Ioo rh r2 := Ioo_mem_nhdsGT hr2m.1
  obtain ⟨r, h7, h8⟩ := (h5.and h6).exists
  have hrm : r ∈ Ioo rh r1 := ⟨h8.1, h8.2.trans hr2m.2⟩
  have h9 := hanti hrm hr2m h8.2.le
  simp only at h9
  have h10 : u r ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (u r)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB r hrm) 2
  linarith

variable {n : ℕ} {K M rh k2 w : ℝ}

theorem Wd_tendsto (hn : 2 ≤ n) (hm : k2 - n * K ≠ 0) (A : ℝ) : Tendsto (Wd n K M k2 A) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun r : ℝ => (r ^ (n - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
  have h3 := (((f_div_tendsto hn K M).mul_const A).div ((h1.const_mul K).const_add 1) (by simp)).mul
    (h2.div ((H_tendsto hn K M k2).pow 2) (pow_ne_zero 2 hm))
  simp only [zero_div, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (|K| + 1),
    (H_tendsto hn K M k2).eventually_ne hm] with r hr hr1 hH
  have hK : K + r ^ 2 ≠ 0 := by have := neg_abs_le K; have := abs_nonneg K; nlinarith
  have hK' : 1 + K * (r ^ 2)⁻¹ ≠ 0 := by
    have e : 1 + K * (r ^ 2)⁻¹ = (K + r ^ 2) / r ^ 2 := by field_simp; ring
    rw [e]; exact div_ne_zero hK (by positivity)
  have e : 1 + K * (r ^ 2)⁻¹ = (K + r ^ 2) / r ^ 2 := by field_simp; ring
  show f n K M r / r ^ 2 * A / (1 + K * (r ^ 2)⁻¹) * ((r ^ (n - 1))⁻¹ / H n K M k2 r ^ 2) = Wd n K M k2 A r
  rw [e, Wd, al]
  have hP : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp

/-- **No mode, real form.** -/
theorem no_mode_real (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) {u u' : ℝ → ℝ}
    (hu : RadialSolution n K M rh k2 w u u') (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, |u r| ≤ B)
    (hb : Tendsto (fun r => p n K M k2 r * u' r) atTop (𝓝 0)) : ∀ r, rh < r → u r = 0 := by
  have hm : k2 - n * K ≠ 0 := by linarith
  obtain ⟨A, hA0, hA, hC⟩ := exists_deformation h hk hk'
  have hd := fun r (hr : rh < r) => hasDerivAt_En h hk hk' hA hu hr
  have hcoef : ∀ r, rh < r → 0 < C n K M k2 A r / (r ^ n * H n K M k2 r ^ 2)
      + w ^ 2 / (f n K M r * (r ^ (n - 2) * H n K M k2 r ^ 2)) := by
    intro r hr
    have := hC r hr
    have := h.f_pos hr
    have := h.H_pos hk hk' hr.le
    have : 0 < r := h.rh_pos.trans hr
    positivity
  have hmono : MonotoneOn (En n K M k2 A u u') (Ioi rh) := by
    refine monotoneOn_Ioi hd fun r hr => ?_
    have h1 := p_pos h hk hk' hr
    have h2 := hcoef r hr
    exact add_nonneg (mul_nonneg h1.le (sq_nonneg _)) (mul_nonneg h2.le (sq_nonneg _))
  -- the energy tends to zero at infinity
  obtain ⟨S, B, hB⟩ := bounded_at_infinity h hk hk' hu hb
  have hub : IsBoundedUnder (· ≤ ·) atTop (norm ∘ u) :=
    ⟨B, eventually_map.2 ((eventually_gt_atTop S).mono fun r hr => hB r hr)⟩
  have hinf : Tendsto (En n K M k2 A u u') atTop (𝓝 0) := by
    have h1 := hb.zero_mul_isBoundedUnder_le hub
    have h2 := ((Wd_tendsto (M := M) h.two_le hm A).zero_mul_isBoundedUnder_le hub).zero_mul_isBoundedUnder_le hub
    have h3 := h1.add h2
    simp only [add_zero] at h3
    refine h3.congr fun r => ?_
    simp only [En]; ring
  have hle : ∀ r, rh < r → En n K M k2 A u u' r ≤ 0 := by
    intro r hr
    refine ge_of_tendsto hinf ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    exact hmono hr (hr.trans_le hs) hs
  -- the energy is not negative
  have hge : ∀ r, rh < r → 0 ≤ En n K M k2 A u u' r := by
    intro r0 hr0
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨c, hc⟩ : ∃ c, c = -En n K M k2 A u u' r0 := ⟨_, rfl⟩
    have hc0 : 0 < c := by linarith
    obtain ⟨B0, hB0⟩ := hreg
    have hH0 := (h.H_pos hk hk' le_rfl).ne'
    have hA' : A = 0 ∨ K + rh ^ 2 ≠ 0 := hA.imp id fun h1 => (h1 rh le_rfl).ne'
    have hWc := (hasDerivAt_Wd (A := A) h.two_le h.rh_pos hH0 hA').continuousAt.tendsto
    have hW0 : Wd n K M k2 A rh = 0 := by simp [Wd, h.zero]
    rw [hW0] at hWc
    have hWs : ∀ᶠ r in 𝓝[>] rh, Wd n K M k2 A r * (|B0| + 1) ^ 2 > -(c / 2) := by
      have h1 := (hWc.mul_const ((|B0| + 1) ^ 2)).mono_left (nhdsWithin_le_nhds (s := Ioi rh))
      rw [zero_mul] at h1
      exact h1.eventually (lt_mem_nhds (by linarith))
    -- `p` vanishes to first order at the horizon
    have hpd : ∃ p' : ℝ, HasDerivAt (p n K M k2) p' rh := by
      have h1 := hasDerivAt_f h.two_le K M h.rh_pos.ne'
      have h2 := (hasDerivAt_pow' (n - 2) h.rh_pos.ne').mul ((hasDerivAt_H h.two_le K M k2 h.rh_pos.ne').fun_pow 2)
      exact ⟨_, h1.div h2 (mul_ne_zero (pow_ne_zero _ h.rh_pos.ne') (pow_ne_zero 2 hH0))⟩
    obtain ⟨p', hp'⟩ := hpd
    have hp0 : p n K M k2 rh = 0 := by simp [p, h.zero]
    obtain ⟨L, hL⟩ := hp'.isBigO_sub.bound
    have hLs := hL.filter_mono (nhdsWithin_le_nhds (s := Ioi rh))
    have hall := ((hB0.and hWs).and hLs).and (Ioo_mem_nhdsGT hr0 : ∀ᶠ r in 𝓝[>] rh, r ∈ Ioo rh r0)
    obtain ⟨r1, hr1, hr1'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
    refine log_blowup (c := c / (|L| + 1)) (B := B0) hr1 (by positivity) (fun r hr => hu.du r hr.1) ?_
      (fun r hr => (hr1' hr).1.1.1)
    intro r hr
    obtain ⟨⟨⟨k1, k2'⟩, k3⟩, k4⟩ := hr1' hr
    have hrr : 0 < r - rh := sub_pos.2 hr.1
    have hpp := p_pos h hk hk' hr.1
    have k5 : p n K M k2 r ≤ (|L| + 1) * (r - rh) := by
      rw [hp0, sub_zero, Real.norm_of_nonneg hpp.le, Real.norm_of_nonneg hrr.le] at k3
      refine k3.trans (mul_le_mul_of_nonneg_right ?_ hrr.le)
      have := le_abs_self L; linarith
    have k6 : En n K M k2 A u u' r ≤ -c := by
      have := hmono hr.1 hr0 k4.2.le; linarith
    have k7 : -(c / 2) ≤ Wd n K M k2 A r * u r ^ 2 := by
      have h1 : u r ^ 2 ≤ (|B0| + 1) ^ 2 := by
        rw [← sq_abs (u r)]
        refine pow_le_pow_left₀ (abs_nonneg _) (k1.trans ?_) 2
        have := le_abs_self B0; linarith
      rcases le_or_gt 0 (Wd n K M k2 A r) with h2 | h2
      · have := mul_nonneg h2 (sq_nonneg (u r)); linarith
      · have := mul_le_mul_of_nonpos_left h1 h2.le; linarith
    have k8 : p n K M k2 r * (2 * (u r * u' r)) ≤ -c := by
      simp only [En] at k6; nlinarith
    -- divide by `p`
    have k9 : c / (|L| + 1) / (r - rh) * p n K M k2 r ≤ c := by
      rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left k5 hc0.le
    by_contra hcon
    rw [not_le] at hcon
    have := mul_lt_mul_of_pos_left hcon hpp
    nlinarith
  -- so the energy vanishes identically
  intro r hr
  have hzero : En n K M k2 A u u' =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using le_antisymm (hle s hs) (hge s hs)
  have h1 := (hd r hr).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hzero)
  have h2 := p_pos h hk hk' hr
  have h3 := hcoef r hr
  have h4 : 0 ≤ p n K M k2 r * (u' r + al K A r * u r / r) ^ 2 := mul_nonneg h2.le (sq_nonneg _)
  have h5 : (C n K M k2 A r / (r ^ n * H n K M k2 r ^ 2)
      + w ^ 2 / (f n K M r * (r ^ (n - 2) * H n K M k2 r ^ 2))) * u r ^ 2 = 0 :=
    le_antisymm (by linarith) (mul_nonneg h3.le (sq_nonneg _))
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h5).resolve_left h3.ne')

/-- `(u, u')` with complex values solves the radial equation. -/
structure RadialSolutionC (n : ℕ) (K M rh k2 w : ℝ) (u u' : ℝ → ℂ) : Prop where
  du : ∀ r, rh < r → HasDerivAt u (u' r) r
  eq : ∀ r, rh < r → HasDerivAt (fun r => (p n K M k2 r : ℂ) * u' r) ((Q n K M k2 w r : ℂ) * u r) r

/-- **No mode.** Let `n ≥ 2`, `K ∈ {1, 0, -1}`, let `r_h` be a simple zero of `f` with `f'(r_h) > 0`, let `k² > max(nK, 0)`,
and let `w` be real. A solution `u` of the radial equation on `r > r_h` that is bounded near `r_h` and satisfies
`p u' → 0` at infinity vanishes. -/
theorem no_mode (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) {u u' : ℝ → ℂ}
    (hu : RadialSolutionC n K M rh k2 w u u') (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖u r‖ ≤ B)
    (hb : Tendsto (fun r => (p n K M k2 r : ℂ) * u' r) atTop (𝓝 0)) : ∀ r, rh < r → u r = 0 := by
  obtain ⟨B, hB⟩ := hreg
  have hre : ∀ r, rh < r → (u r).re = 0 := by
    refine no_mode_real (w := w) (u' := fun r => (u' r).re) h hk hk' ⟨fun r hr => ?_, fun r hr => ?_⟩
      ⟨B, hB.mono fun r hr => (Complex.abs_re_le_norm _).trans hr⟩ ?_
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hu.du r hr)
    · have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hu.eq r hr)
      have e : (Complex.reCLM ∘ fun r => (p n K M k2 r : ℂ) * u' r) = fun r => p n K M k2 r * (u' r).re := by
        funext s; simp
      rw [e] at h1
      simpa using h1
    · have h1 := (Complex.continuous_re.tendsto 0).comp hb
      simpa [Function.comp_def] using h1
  have him : ∀ r, rh < r → (u r).im = 0 := by
    refine no_mode_real (w := w) (u' := fun r => (u' r).im) h hk hk' ⟨fun r hr => ?_, fun r hr => ?_⟩
      ⟨B, hB.mono fun r hr => (Complex.abs_im_le_norm _).trans hr⟩ ?_
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hu.du r hr)
    · have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hu.eq r hr)
      have e : (Complex.imCLM ∘ fun r => (p n K M k2 r : ℂ) * u' r) = fun r => p n K M k2 r * (u' r).im := by
        funext s; simp
      rw [e] at h1
      simpa using h1
    · have h1 := (Complex.continuous_im.tendsto 0).comp hb
      simpa [Function.comp_def] using h1
  exact fun r hr => Complex.ext (hre r hr) (him r hr)

/-- The frequencies of the time circle: `w = 2πT j` with `T = f'(r_h)/(4π)`, for every integer `j`. -/
theorem no_mode_circle (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) (j : ℤ) {u u' : ℝ → ℂ}
    (hu : RadialSolutionC n K M rh k2 (2 * Real.pi * (deriv (f n K M) rh / (4 * Real.pi)) * j) u u')
    (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖u r‖ ≤ B)
    (hb : Tendsto (fun r => (p n K M k2 r : ℂ) * u' r) atTop (𝓝 0)) : ∀ r, rh < r → u r = 0 :=
  no_mode h hk hk' hu hreg hb

end Kottler
