import KTConstant
import KTExample

/-!
# The static mode that is constant on the horizon, and the critical mass

`static_mode`: for every hole there is an explicit trace-free, divergence-free static solution of the linearised Einstein equations that is constant on the
horizon and of size `r^(-n-1)` at infinity. It is regular at `r_h` if `K = 1` and `(n+1) r_h² = n-1` (`static_mode_bolt`), and by `no_constant_mode` only then.
In that case every regular static mode with `G → 0` is a multiple of it (`critical_unique`). So the exception in `no_constant_mode` is necessary, and the space of
these modes has dimension one. `critical_hole` shows that this case occurs for every `n ≥ 2`, with `M = n/(n+1) r_h^(n-1)`.
-/

open Set Filter Complex
open scoped Topology

namespace Kottler

/-- `G = r^(-n-1)`. -/
noncomputable def Gs (n : ℕ) (r : ℝ) : ℝ := (r ^ (n + 1))⁻¹

/-- `(n-1) x - 2n r²`. -/
noncomputable def Ns (n : ℕ) (M r : ℝ) : ℝ := ((n : ℝ) - 1) * x n M r - 2 * n * r ^ 2

/-- `P = r^(-n-1) ((n-1) x - 2n r²)/f`. -/
noncomputable def Ps (n : ℕ) (K M r : ℝ) : ℝ := Ns n M r * Gs n r / f n K M r

/-- `R = -P - 2n G`. -/
noncomputable def Rs (n : ℕ) (K M r : ℝ) : ℝ := -Ps n K M r - 2 * n * Gs n r

/-- The derivatives of `G`, of `G'`, of the numerator, and of `P`. -/
noncomputable def Gs1 (n : ℕ) (r : ℝ) : ℝ := -((n : ℝ) + 1) * Gs n r / r
noncomputable def Gs2 (n : ℕ) (r : ℝ) : ℝ := ((n : ℝ) + 1) * (n + 2) * Gs n r / r ^ 2
noncomputable def Ns1 (n : ℕ) (M r : ℝ) : ℝ := ((n : ℝ) - 1) * (-((n : ℝ) - 1) * x n M r / r) - 2 * n * (2 * r)
noncomputable def Ps1 (n : ℕ) (K M r : ℝ) : ℝ :=
  ((Ns1 n M r * Gs n r + Ns n M r * Gs1 n r) * f n K M r - Ns n M r * Gs n r * fd n M r) / f n K M r ^ 2

variable {n : ℕ} {K M rh : ℝ}

theorem hasDerivAt_Gs (n : ℕ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (Gs n) (Gs1 n r) r := by
  refine HasDerivAt.congr_deriv (f := Gs n) ((hasDerivAt_pow' (n + 1) hr).fun_inv (pow_ne_zero _ hr)) ?_
  rw [Gs1, Gs]
  push_cast
  field_simp

theorem hasDerivAt_Gs1 (n : ℕ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (Gs1 n) (Gs2 n r) r := by
  refine HasDerivAt.congr_deriv (f := Gs1 n) (((hasDerivAt_Gs n hr).const_mul (-((n : ℝ) + 1))).fun_div (hasDerivAt_id' r) hr) ?_
  rw [Gs2, Gs1]
  field_simp; ring

theorem hasDerivAt_Ns (hn : 2 ≤ n) (M : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (Ns n M) (Ns1 n M r) r :=
  ((hasDerivAt_x hn M hr).const_mul ((n : ℝ) - 1)).fun_sub ((dsq r).const_mul (2 * (n : ℝ)))

theorem hasDerivAt_Ps (h : Hole n K M rh) {r : ℝ} (hr : rh < r) : HasDerivAt (Ps n K M) (Ps1 n K M r) r := by
  have hr0 := (h.rh_pos.trans hr).ne'
  exact ((hasDerivAt_Ns h.two_le M hr0).fun_mul (hasDerivAt_Gs n hr0)).fun_div (hasDerivAt_f' h.two_le K M hr0) (h.f_pos hr).ne'

/-- The relations between these functions that are used below. -/
theorem static_relations (h : Hole n K M rh) {r : ℝ} (hr : rh < r) :
    Ps n K M r * f n K M r = Ns n M r * Gs n r ∧
    Ps1 n K M r * f n K M r ^ 2 = (Ns1 n M r * Gs n r + Ns n M r * Gs1 n r) * f n K M r - Ns n M r * Gs n r * fd n M r ∧
    r * Gs1 n r = -((n : ℝ) + 1) * Gs n r ∧ r * Gs2 n r = -((n : ℝ) + 2) * Gs1 n r ∧
    r * Ns1 n M r = Ns n M r - n * r * fd n M r ∧ Ns n M r - r * fd n M r + 2 * ((n : ℝ) + 1) * r ^ 2 = 0 := by
  have hr0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ps, div_mul_cancel₀ _ hf]
  · rw [Ps1, div_mul_cancel₀ _ (pow_ne_zero 2 hf)]
  · rw [Gs1]; field_simp
  · rw [Gs2, Gs1]; field_simp
  · rw [Ns1, Ns, fd]; field_simp; ring
  · rw [Ns, fd]; field_simp; ring

/-- **The explicit static mode.** -/
theorem static_mode (h : Hole n K M rh) : ConstantMode n K M rh 0 (fun r => (Ps n K M r : ℂ)) (fun r => (Ps1 n K M r : ℂ))
    (fun r => (Rs n K M r : ℂ)) (fun r => ((-Ps1 n K M r - 2 * n * Gs1 n r : ℝ) : ℂ)) (fun _ => 0) (fun _ => 0)
    (fun r => (Gs n r : ℂ)) (fun r => (Gs1 n r : ℂ)) (fun r => (Gs2 n r : ℂ)) where
  dP := fun r hr => (hasDerivAt_Ps h hr).ofReal_comp
  dR := fun r hr => HasDerivAt.ofReal_comp (f := Rs n K M) ((hasDerivAt_Ps h hr).fun_neg.fun_sub
    ((hasDerivAt_Gs n (h.rh_pos.trans hr).ne').const_mul (2 * (n : ℝ))))
  dT := fun r _ => hasDerivAt_const r 0
  dG := fun r hr => (hasDerivAt_Gs n (h.rh_pos.trans hr).ne').ofReal_comp
  dG' := fun r hr => (hasDerivAt_Gs1 n (h.rh_pos.trans hr).ne').ofReal_comp
  trace := by
    intro r _
    simp only [Rs]
    push_cast; ring
  div_t := by intro r _; simp
  div_r := by
    intro r hr
    obtain ⟨e1, e2, e3, _, e5, _⟩ := static_relations h hr
    have e : 2 * f n K M r ^ 2 * (r * (-Ps1 n K M r - 2 * n * Gs1 n r) + n * Rs n K M r - 2 * n * Gs n r)
        - r * f n K M r * fd n M r * (Ps n K M r - Rs n K M r) = 0 := by
      rw [Rs]
      linear_combination (-2 * r) * e2 + (-2 * n * f n K M r - 2 * r * fd n M r) * e1
        + (-2 * f n K M r * Ns n M r - 4 * n * f n K M r ^ 2) * e3 - 2 * f n K M r * Gs n r * e5
    have e' := congrArg (fun s : ℝ => (s : ℂ)) e
    push_cast at e' ⊢
    linear_combination e'
  ein_tr := by intro r _; simp
  ein_tf := by
    intro r hr
    obtain ⟨_, _, _, e4, _, _⟩ := static_relations h hr
    have e4' := congrArg (fun s : ℝ => (s : ℂ)) e4
    push_cast at e4' ⊢
    linear_combination 2 * (f n K M r : ℂ) ^ 2 * e4'
  ein_ij := by
    intro r hr
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := static_relations h hr
    have e : 2 * ((n : ℝ) - 1) * f n K M r ^ 2 * (Rs n K M r - 2 * (Gs n r + r * Gs1 n r)) - 2 * f n K M r * fd n M r * (r * Gs n r)
        - r * (f n K M r ^ 2 * (Ps1 n K M r + (-Ps1 n K M r - 2 * n * Gs1 n r)) - 2 * f n K M r * fd n M r * Rs n K M r
          - 2 * f n K M r ^ 2 * (-Ps1 n K M r - 2 * n * Gs1 n r) + 2 * f n K M r * fd n M r * (Gs n r + r * Gs1 n r)
          + 2 * f n K M r ^ 2 * (2 * Gs1 n r + r * Gs2 n r)) + 4 * ((n : ℝ) + 1) * r ^ 2 * f n K M r * Gs n r = 0 := by
      rw [Rs]
      linear_combination (-2 * r) * e2 + (-2 * ((n : ℝ) - 1) * f n K M r - 2 * r * fd n M r) * e1
        + (-4 * ((n : ℝ) - 1) * f n K M r ^ 2 - 2 * r * f n K M r * fd n M r - 2 * f n K M r * Ns n M r) * e3
        - 2 * r * f n K M r ^ 2 * e4 - 2 * f n K M r * Gs n r * e5 + 2 * f n K M r * Gs n r * e6
    have e' := congrArg (fun s : ℝ => (s : ℂ)) e
    push_cast at e' ⊢
    linear_combination e'

/-- **At the critical mass the static mode is regular at `r_h`**: `P - R → 0`. -/
theorem static_mode_bolt (h : Hole n 1 M rh) (hcrit : ((n : ℝ) + 1) * rh ^ 2 = n - 1) :
    Tendsto (fun r => (Ps n 1 M r : ℂ) - (Rs n 1 M r : ℂ)) (𝓝[>] rh) (𝓝 0) := by
  have h0 := h.rh_pos.ne'
  have hfd := (h.fd_pos le_rfl).ne'
  -- the numerator of `P - R` vanishes to second order at `r_h`
  have d1 : HasDerivAt (fun r => (n : ℝ) - n * r ^ 2 - x n M r) (-((n : ℝ) * (2 * rh)) - -((n : ℝ) - 1) * x n M rh / rh) rh :=
    (((dsq rh).const_mul (n : ℝ)).const_sub (n : ℝ)).fun_sub (hasDerivAt_x h.two_le M h0)
  have d2 : -((n : ℝ) * (2 * rh)) - -((n : ℝ) - 1) * x n M rh / rh = 0 := by
    have k0 : rh * rh⁻¹ = 1 := mul_inv_cancel₀ h0
    rw [h.x_rh]
    linear_combination (-rh⁻¹) * hcrit + 2 * n * rh * k0
  rw [d2] at d1
  have n0 : (n : ℝ) - n * rh ^ 2 - x n M rh = 0 := by rw [h.x_rh]; linear_combination -hcrit
  have s1 := (hasDerivAt_iff_tendsto_slope_left_right.1 d1).2
  have s2 := (hasDerivAt_iff_tendsto_slope_left_right.1 (hasDerivAt_f' h.two_le 1 M h0)).2
  have s3 := (hasDerivAt_Gs n h0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi rh))
  have s4 := ((s3.const_mul 2).mul (s1.div s2 hfd))
  rw [zero_div, mul_zero] at s4
  have s5 : Tendsto (fun r => Ps n 1 M r - Rs n 1 M r) (𝓝[>] rh) (𝓝 0) := by
    refine s4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : rh < r := hr
    have k1 : r - rh ≠ 0 := (sub_pos.2 hr').ne'
    have k2 := (h.f_pos hr').ne'
    show 2 * Gs n r * (slope (fun r => (n : ℝ) - n * r ^ 2 - x n M r) rh r / slope (f n 1 M) rh r) = _
    rw [slope_def_field, slope_def_field, n0, h.zero, sub_zero, sub_zero, div_div_div_cancel_right₀ k1, Rs, Ps, Ns]
    have k3 : (n : ℝ) - n * r ^ 2 - x n M r = ((n : ℝ) - 1) * x n M r - 2 * n * r ^ 2 + n * f n 1 M r := by rw [f_eq]; ring
    rw [k3]
    field_simp; ring
  have s6 := (continuous_ofReal.tendsto 0).comp s5
  rw [ofReal_zero] at s6
  exact s6.congr fun r => by simp only [Function.comp_apply, ofReal_sub]

/-- `G → 0` at infinity, and `r^(n+1) P → -2n`: the static mode is of size `r^(-n-1)`. -/
theorem static_mode_decay (h : Hole n K M rh) :
    Tendsto (Gs n) atTop (𝓝 0) ∧ Tendsto (fun r => r ^ (n + 1) * Ps n K M r) atTop (𝓝 (-(2 * n))) := by
  constructor
  · exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero n))
  · have h1 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h2 := ((((x_tendsto h.two_le M).const_mul ((n : ℝ) - 1)).mul h1).sub_const (2 * (n : ℝ))).div (f_div_tendsto h.two_le K M) one_ne_zero
    have e : (((n : ℝ) - 1) * 0 * 0 - 2 * (n : ℝ)) / 1 = -(2 * n) := by ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop rh] with r hr
    have hr0 := (h.rh_pos.trans hr).ne'
    have hf := (h.f_pos hr).ne'
    show (((n : ℝ) - 1) * x n M r * (r ^ 2)⁻¹ - 2 * n) / (f n K M r / r ^ 2) = _
    rw [Ps, Ns, Gs]
    field_simp

/-- **At the critical mass the space of these modes has dimension one**: every static mode that is regular at `r_h` and satisfies `G → 0` at infinity is a multiple
of the explicit one. -/
theorem critical_unique (h : Hole n 1 M rh) (hcrit : ((n : ℝ) + 1) * rh ^ 2 = n - 1) {P P' R R' T T' G G' G'' : ℝ → ℂ}
    (hm : ConstantMode n 1 M rh 0 P P' R R' T T' G G' G'') (hPR : Tendsto (fun r => P r - R r) (𝓝[>] rh) (𝓝 0))
    (hT : Tendsto T (𝓝[>] rh) (𝓝 0)) (hinf : Tendsto G atTop (𝓝 0)) :
    ∃ c : ℂ, ∀ r, rh < r → P r = c * Ps n 1 M r ∧ R r = c * Rs n 1 M r ∧ T r = 0 ∧ G r = c * Gs n r := by
  obtain ⟨C, c, hs, h1, _⟩ := hm.static_bolt h hinf hPR
  have hrh : (rh : ℂ) ≠ 0 := ofReal_ne_zero.2 h.rh_pos.ne'
  have hcr := congrArg (fun s : ℝ => (s : ℂ)) hcrit
  push_cast at hcr
  have hc : c = 2 * ((n : ℂ) + 1) * C := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hrh) ?_
    rw [ofReal_one] at h1
    linear_combination h1 - C * hcr
  refine ⟨C, fun r hr => ?_⟩
  have hr0 := (h.rh_pos.trans hr).ne'
  have hS : (r : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hr0)
  have hfr := (h.f_pos hr).ne'
  have hf : (f n 1 M r : ℂ) ≠ 0 := ofReal_ne_zero.2 hfr
  obtain ⟨h3, h4⟩ := hs r hr
  have t0 := hm.trace r hr
  have g1 : r ^ (n + 1) * Gs n r = 1 := mul_inv_cancel₀ (pow_ne_zero _ hr0)
  have g2 := congrArg (fun s : ℝ => (s : ℂ)) g1
  have p1 := congrArg (fun s : ℝ => (s : ℂ)) (static_relations h hr).1
  have x1 := congrArg (fun s : ℝ => (s : ℂ)) (f_eq n 1 M r)
  have n1 := congrArg (fun s : ℝ => (s : ℂ)) (show Ns n M r = ((n : ℝ) - 1) * x n M r - 2 * n * r ^ 2 from rfl)
  push_cast at g2 p1 x1 n1
  rw [hc, ofReal_one] at h4
  have hG : G r = C * Gs n r := by
    refine mul_left_cancel₀ hS ?_
    linear_combination h3 - C * g2
  have hP : P r = C * Ps n 1 M r := by
    refine mul_left_cancel₀ (mul_ne_zero hS hf) ?_
    linear_combination (1 / 2 : ℂ) * h4 + (1 / 2 : ℂ) * (r : ℂ) ^ (n + 1) * (f n 1 M r : ℂ) * t0 - (n : ℂ) * (f n 1 M r : ℂ) * h3
      - C * (r : ℂ) ^ (n + 1) * p1 - C * (Ns n M r : ℂ) * g2 - C * n1 - (n : ℂ) * C * x1
  refine ⟨hP, ?_, hm.static_T h hT r hr, hG⟩
  have e : (Rs n 1 M r : ℂ) = -(Ps n 1 M r : ℂ) - 2 * (n : ℂ) * (Gs n r : ℂ) := by rw [Rs]; push_cast; ring
  rw [e]
  linear_combination t0 - hP - 2 * (n : ℂ) * hG

/-- The critical case occurs for every `n ≥ 2`: `K = 1`, `r_h² = (n-1)/(n+1)`, and then `M = n/(n+1) r_h^(n-1)`. This is the mass (1.1) of arXiv:1710.07597. -/
theorem critical_hole {n : ℕ} (hn : 2 ≤ n) : ∃ rh : ℝ, ((n : ℝ) + 1) * rh ^ 2 = n - 1 ∧ Hole n 1 ((n : ℝ) / (n + 1) * rh ^ (n - 1)) rh := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < ((n : ℝ) - 1) / (n + 1) := div_pos (by linarith) (by linarith)
  have h2 : Real.sqrt (((n : ℝ) - 1) / (n + 1)) ^ 2 = ((n : ℝ) - 1) / (n + 1) := Real.sq_sqrt h1.le
  have h3 := Real.sqrt_pos.2 h1
  obtain ⟨rh, hrh⟩ : ∃ rh, rh = Real.sqrt (((n : ℝ) - 1) / (n + 1)) := ⟨_, rfl⟩
  rw [← hrh] at h2 h3
  have hp : rh ^ (n - 1) ≠ 0 := pow_ne_zero _ h3.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hx : x n ((n : ℝ) / (n + 1) * rh ^ (n - 1)) rh = 2 * n / (n + 1) := by rw [x]; field_simp
  refine ⟨rh, by rw [h2]; field_simp, hn, Or.inl rfl, h3, ?_, ?_⟩
  · rw [f_eq, hx, h2]; field_simp; ring
  · rw [(hasDerivAt_f hn 1 _ h3.ne').deriv, hx]
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity

end Kottler
