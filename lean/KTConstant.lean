import KTSturm

/-!
# The modes that are constant on the horizon (scalar type with `k = 0`)

The perturbation is `h = e^{iwt} (f P dt² + 2 (T/f) dt dr + (R/f) dr² + 2 r² G γ)`, with functions `P, R, T, G` of `r`. So `P = h^t_t`, `R = h^r_r` and
`T = f h_tr`, up to the factor `e^{iwt}`. `ConstantMode` says that `h` is trace-free and divergence-free and that it satisfies the linearised
equation `Ric g = -(n+1) g`. `no_constant_mode`: if `h` is regular at `r = r_h` and `G → 0` at infinity, then `h = 0`, except for `w = 0`, `K = 1`,
`(n+1) r_h² = n-1`. This is the critical mass; the mode that exists there is in `KTCritical`.

No gauge transformation is used. For `w ≠ 0` the equations give `(rⁿ f f'² χ')' = rⁿ f'² (w²/f) χ` for `χ = r G/f'`, and the energy lemma applies.
For `w = 0` they have two first integrals, and the behaviour at `r_h` decides.
-/

open Set Filter Complex
open scoped Topology

namespace Kottler

/-- The perturbation `h = e^{iwt} (f P dt² + 2 (T/f) dt dr + (R/f) dr² + 2 r² G γ)` of the Kottler metric satisfies `tr h = 0`, `div h = 0` and the
linearised Einstein equations. Primes are derivatives in `r`; here `fd = f'`. All equations are multiplied by powers of `r` and `f`, so that no
denominators occur. The program `check_modes.py` derives them from the full metric. -/
structure ConstantMode (n : ℕ) (K M rh w : ℝ) (P P' R R' T T' G G' G'' : ℝ → ℂ) : Prop where
  dP : ∀ r, rh < r → HasDerivAt P (P' r) r
  dR : ∀ r, rh < r → HasDerivAt R (R' r) r
  dT : ∀ r, rh < r → HasDerivAt T (T' r) r
  dG : ∀ r, rh < r → HasDerivAt G (G' r) r
  dG' : ∀ r, rh < r → HasDerivAt G' (G'' r) r
  /-- `tr h = 0`. -/
  trace : ∀ r, rh < r → P r + R r + 2 * (n : ℂ) * G r = 0
  /-- `(div h)_t = 0`. -/
  div_t : ∀ r, rh < r → (r : ℂ) * T' r + (n : ℂ) * T r + I * (w : ℂ) * (r : ℂ) * P r = 0
  /-- `(div h)_r = 0`. -/
  div_r : ∀ r, rh < r → 2 * (f n K M r : ℂ) ^ 2 * ((r : ℂ) * R' r + (n : ℂ) * R r - 2 * (n : ℂ) * G r)
    - (r : ℂ) * (f n K M r : ℂ) * (fd n M r : ℂ) * (P r - R r) + 2 * I * (w : ℂ) * (r : ℂ) * T r = 0
  /-- The component `tr` of the linearised Einstein equations. -/
  ein_tr : ∀ r, rh < r → (w : ℂ) * (2 * (f n K M r : ℂ) * (G r + (r : ℂ) * G' r) - (fd n M r : ℂ) * ((r : ℂ) * G r)
    - (f n K M r : ℂ) * R r) = 0
  /-- The difference of the components `tt` and `rr`. -/
  ein_tf : ∀ r, rh < r → (f n K M r : ℂ) ^ 2 * (4 * G' r + 2 * (r : ℂ) * G'' r - P' r - R' r) + 2 * (w : ℂ) ^ 2 * (r : ℂ) * G r
    + 2 * I * (w : ℂ) * T r = 0
  /-- The components along the horizon. -/
  ein_ij : ∀ r, rh < r → 2 * ((n : ℂ) - 1) * (f n K M r : ℂ) ^ 2 * (R r - 2 * (G r + (r : ℂ) * G' r))
    - 2 * (f n K M r : ℂ) * (fd n M r : ℂ) * ((r : ℂ) * G r)
    - (r : ℂ) * ((f n K M r : ℂ) ^ 2 * (P' r + R' r) - 2 * (f n K M r : ℂ) * (fd n M r : ℂ) * R r - 2 * (f n K M r : ℂ) ^ 2 * R' r
      + 2 * (f n K M r : ℂ) * (fd n M r : ℂ) * (G r + (r : ℂ) * G' r) + 2 * (f n K M r : ℂ) ^ 2 * (2 * G' r + (r : ℂ) * G'' r)
      - 2 * (w : ℂ) ^ 2 * (r : ℂ) * G r - 2 * I * (w : ℂ) * T r)
    + 4 * ((n : ℂ) + 1) * (r : ℂ) ^ 2 * (f n K M r : ℂ) * G r = 0

variable {n : ℕ} {K M rh w : ℝ} {P P' R R' T T' G G' G'' : ℝ → ℂ}

theorem ConstantMode.trace' (hm : ConstantMode n K M rh w P P' R R' T T' G G' G'') {r : ℝ} (hr : rh < r) :
    P' r + R' r + 2 * (n : ℂ) * G' r = 0 :=
  deriv_zero hm.trace hr (((hm.dP r hr).fun_add (hm.dR r hr)).fun_add ((hm.dG r hr).const_mul (2 * (n : ℂ))))

theorem ofReal_f' (h : Hole n K M rh) {r : ℝ} (hr : rh < r) :
    HasDerivAt (fun s => (f n K M s : ℂ)) (fd n M r : ℂ) r :=
  (hasDerivAt_f' h.two_le K M (h.rh_pos.trans hr).ne').ofReal_comp

theorem ofReal_fd (h : Hole n K M rh) {r : ℝ} (hr : rh < r) :
    HasDerivAt (fun s => (fd n M s : ℂ)) (fdd n M r : ℂ) r :=
  (hasDerivAt_fd h.two_le M (h.rh_pos.trans hr).ne').ofReal_comp

/-! ### Modes that depend on `t` -/

/-- The equation of second order for `G`, for `w ≠ 0`. -/
theorem ConstantMode.ode (h : Hole n K M rh) (hw : w ≠ 0) (hm : ConstantMode n K M rh w P P' R R' T T' G G' G'') {r : ℝ}
    (hr : rh < r) : (f n K M r : ℂ) * (r : ℂ) * G'' r + (((n : ℂ) + 2) * (f n K M r : ℂ) + (r : ℂ) * (fd n M r : ℂ)) * G' r
      + ((fd n M r : ℂ) - (r : ℂ) * (fdd n M r : ℂ) - (r : ℂ) * (w : ℂ) ^ 2 * (f n K M r : ℂ)⁻¹) * G r = 0 := by
  have hf : (f n K M r : ℂ) ≠ 0 := ofReal_ne_zero.2 (h.f_pos hr).ne'
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (h.rh_pos.trans hr).ne'
  have hwc : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  have t0 := hm.trace r hr
  have t1 := hm.trace' hr
  have e0 : ∀ s, rh < s → 2 * (f n K M s : ℂ) * (G s + (s : ℂ) * G' s) - (fd n M s : ℂ) * ((s : ℂ) * G s)
      - (f n K M s : ℂ) * R s = 0 := fun s hs => (mul_eq_zero.1 (hm.ein_tr s hs)).resolve_left hwc
  have hF := ofReal_f' h hr
  have hz := (dofReal r).fun_mul (hm.dG r hr)
  have hz' := (hm.dG r hr).fun_add ((dofReal r).fun_mul (hm.dG' r hr))
  have e1 := deriv_zero e0 hr
    ((((hF.const_mul 2).fun_mul hz').fun_sub ((ofReal_fd h hr).fun_mul hz)).fun_sub (hF.fun_mul (hm.dR r hr)))
  have e00 := e0 r hr
  have dr := hm.div_r r hr
  have tf := hm.ein_tf r hr
  have hfi : (f n K M r : ℂ) * (f n K M r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hf
  have ho : (r : ℂ) ^ 2 * (f n K M r : ℂ) ^ 2 * G'' r
      + (((n : ℂ) + 2) * (r : ℂ) * (f n K M r : ℂ) ^ 2 + (r : ℂ) ^ 2 * (f n K M r : ℂ) * (fd n M r : ℂ)) * G' r
      + ((r : ℂ) * (f n K M r : ℂ) * (fd n M r : ℂ) - (r : ℂ) ^ 2 * (f n K M r : ℂ) * (fdd n M r : ℂ)
        - (r : ℂ) ^ 2 * (w : ℂ) ^ 2) * G r = 0 := by
    linear_combination (1 / 2 : ℂ) * dr - (1 / 2 : ℂ) * (r : ℂ) * tf
      + (1 / 2 : ℂ) * (r : ℂ) * (f n K M r : ℂ) * (fd n M r : ℂ) * t0 - (1 / 2 : ℂ) * (r : ℂ) * (f n K M r : ℂ) ^ 2 * t1
      + (r : ℂ) * (f n K M r : ℂ) * e1 + (n : ℂ) * (f n K M r : ℂ) * e00
  refine mul_left_cancel₀ (mul_ne_zero hr0 hf) ?_
  linear_combination ho - (r : ℂ) ^ 2 * (w : ℂ) ^ 2 * G r * hfi

theorem dc1 (hn : 2 ≤ n) (K M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => r ^ n * f n K M r * (fd n M r - r * fdd n M r)) (r ^ n * fd n M r * (fd n M r - r * fdd n M r)) r := by
  refine (((hasDerivAt_pow' n hr).fun_mul (hasDerivAt_f' hn K M hr)).fun_mul
    ((hasDerivAt_fd hn M hr).fun_sub ((hasDerivAt_id' r).fun_mul (hasDerivAt_fdd hn M hr)))).congr_deriv ?_
  have h1 := fd_id (n := n) (M := M) hr
  have h2 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  linear_combination r ^ n * f n K M r * r⁻¹ * h1 + r ^ n * f n K M r * r * fddd n M r * h2

theorem dc2 (hn : 2 ≤ n) (K M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => r ^ n * f n K M r * (r * fd n M r))
      (r ^ n * (((n : ℝ) + 1) * f n K M r * fd n M r + r * fd n M r ^ 2 + r * f n K M r * fdd n M r)) r := by
  refine (((hasDerivAt_pow' n hr).fun_mul (hasDerivAt_f' hn K M hr)).fun_mul
    ((hasDerivAt_id' r).fun_mul (hasDerivAt_fd hn M hr))).congr_deriv ?_
  have h2 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  linear_combination n * r ^ n * f n K M r * fd n M r * h2

/-- `G = 0` for a mode with `w ≠ 0`. -/
theorem ConstantMode.G_zero (h : Hole n K M rh) (hw : w ≠ 0) (hm : ConstantMode n K M rh w P P' R R' T T' G G' G'')
    (hG : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖G r‖ ≤ B) (hinf : Tendsto G atTop (𝓝 0)) : ∀ r, rh < r → G r = 0 := by
  have hpos : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have key : ∀ r, rh < r → ((r / fd n M r : ℝ) : ℂ) * G r = 0 := by
    refine sturm (P := fun r => r ^ n * f n K M r * fd n M r ^ 2) (Q := fun r => r ^ n * fd n M r ^ 2 * w ^ 2 / f n K M r)
      (u := fun r => ((r / fd n M r : ℝ) : ℂ) * G r)
      (u' := fun r => (((1 * fd n M r - r * fdd n M r) / fd n M r ^ 2 : ℝ) : ℂ) * G r + ((r / fd n M r : ℝ) : ℂ) * G' r)
      (V := fun r => ((r ^ n * f n K M r * (fd n M r - r * fdd n M r) : ℝ) : ℂ) * G r
        + ((r ^ n * f n K M r * (r * fd n M r) : ℝ) : ℂ) * G' r) ?_ ?_ ?_ ?_ ?_ (Or.inr ⟨?_, ?_⟩) ?_
    · intro r hr
      have := hpos r hr
      have := h.f_pos hr
      have := h.fd_pos hr.le
      show 0 < r ^ n * f n K M r * fd n M r ^ 2
      positivity
    · intro r hr
      have := hpos r hr
      have := h.f_pos hr
      show 0 ≤ r ^ n * fd n M r ^ 2 * w ^ 2 / f n K M r
      positivity
    · intro r hr
      exact (((hasDerivAt_id' r).fun_div (hasDerivAt_fd h.two_le M (hpos r hr).ne') (h.fd_pos hr.le).ne').ofReal_comp).fun_mul
        (hm.dG r hr)
    · intro r hr
      have hd := (h.fd_pos hr.le).ne'
      have a1 : r ^ n * f n K M r * (fd n M r - r * fdd n M r)
          = r ^ n * f n K M r * fd n M r ^ 2 * ((1 * fd n M r - r * fdd n M r) / fd n M r ^ 2) := by field_simp
      have a2 : r ^ n * f n K M r * (r * fd n M r) = r ^ n * f n K M r * fd n M r ^ 2 * (r / fd n M r) := by field_simp
      show ((r ^ n * f n K M r * (fd n M r - r * fdd n M r) : ℝ) : ℂ) * G r + ((r ^ n * f n K M r * (r * fd n M r) : ℝ) : ℂ) * G' r
        = ((r ^ n * f n K M r * fd n M r ^ 2 : ℝ) : ℂ)
          * ((((1 * fd n M r - r * fdd n M r) / fd n M r ^ 2 : ℝ) : ℂ) * G r + ((r / fd n M r : ℝ) : ℂ) * G' r)
      rw [a1, a2, ofReal_mul (r ^ n * f n K M r * fd n M r ^ 2), ofReal_mul (r ^ n * f n K M r * fd n M r ^ 2)]
      ring
    · intro r hr
      have hr0 := (hpos r hr).ne'
      have hd := (h.fd_pos hr.le).ne'
      have hf := (h.f_pos hr).ne'
      refine (((dc1 h.two_le K M hr0).ofReal_comp.fun_mul (hm.dG r hr)).fun_add
        ((dc2 h.two_le K M hr0).ofReal_comp.fun_mul (hm.dG' r hr))).congr_deriv ?_
      have a3 : r ^ n * fd n M r ^ 2 * w ^ 2 / f n K M r * (r / fd n M r) = r ^ n * fd n M r * r * w ^ 2 * (f n K M r)⁻¹ := by
        field_simp
      have a4 := congrArg (fun s : ℝ => (s : ℂ)) a3
      push_cast at a4
      have ho := hm.ode h hw hr
      show _ = ((r ^ n * fd n M r ^ 2 * w ^ 2 / f n K M r : ℝ) : ℂ) * (((r / fd n M r : ℝ) : ℂ) * G r)
      push_cast
      linear_combination ((r : ℂ) ^ n * (fd n M r : ℂ)) * ho - G r * a4
    · refine linear_bound (((hasDerivAt_pow' n h.rh_pos.ne').fun_mul (hasDerivAt_f' h.two_le K M h.rh_pos.ne')).fun_mul
        ((hasDerivAt_fd h.two_le M h.rh_pos.ne').fun_pow 2)) ?_
      show rh ^ n * f n K M rh * fd n M rh ^ 2 = 0
      rw [h.zero]; ring
    · obtain ⟨B, hB⟩ := hG
      have hc := ((hasDerivAt_id' rh).fun_div (hasDerivAt_fd h.two_le M h.rh_pos.ne') (h.fd_pos le_rfl).ne').continuousAt.tendsto.abs.mono_left
        (nhdsWithin_le_nhds (s := Ioi rh))
      have hc' := hc.eventually (ge_mem_nhds (lt_add_one |rh / fd n M rh|))
      refine ⟨(|rh / fd n M rh| + 1) * B, ?_⟩
      filter_upwards [hB, hc'] with r h1 h2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    · have h1 := ((continuous_ofReal.tendsto _).comp (rho_tendsto h.two_le M)).mul hinf
      rw [mul_zero] at h1
      exact h1
  intro r hr
  have h2 : ((r / fd n M r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (div_ne_zero (hpos r hr).ne' (h.fd_pos hr.le).ne')
  exact (mul_eq_zero.1 (key r hr)).resolve_left h2

/-- **No mode that is constant on the horizon and depends on `t`** (`w ≠ 0`): `G` bounded near `r_h` and `G → 0` at infinity imply `h = 0`. -/
theorem ConstantMode.zero_of_frequency (h : Hole n K M rh) (hw : w ≠ 0) (hm : ConstantMode n K M rh w P P' R R' T T' G G' G'')
    (hG : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖G r‖ ≤ B) (hinf : Tendsto G atTop (𝓝 0)) :
    ∀ r, rh < r → P r = 0 ∧ R r = 0 ∧ T r = 0 ∧ G r = 0 := by
  have hG0 := hm.G_zero h hw hG hinf
  have hwc : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  have hR0 : ∀ r, rh < r → R r = 0 := by
    intro r hr
    have hf : (f n K M r : ℂ) ≠ 0 := ofReal_ne_zero.2 (h.f_pos hr).ne'
    have h1 := (mul_eq_zero.1 (hm.ein_tr r hr)).resolve_left hwc
    have h2 := hG0 r hr
    have h3 := deriv_zero hG0 hr (hm.dG r hr)
    refine (mul_eq_zero.1 (?_ : (f n K M r : ℂ) * R r = 0)).resolve_left hf
    linear_combination -h1 + (2 * (f n K M r : ℂ) - (fd n M r : ℂ) * (r : ℂ)) * h2 + 2 * (f n K M r : ℂ) * (r : ℂ) * h3
  intro r hr
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (h.rh_pos.trans hr).ne'
  have h2 := hG0 r hr
  have h4 := hR0 r hr
  have h5 := deriv_zero hR0 hr (hm.dR r hr)
  have h6 : P r = 0 := by linear_combination hm.trace r hr - h4 - 2 * (n : ℂ) * h2
  refine ⟨h6, h4, ?_, h2⟩
  refine (mul_eq_zero.1 (?_ : (2 * I * (w : ℂ) * (r : ℂ)) * T r = 0)).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hwc) hr0)
  linear_combination hm.div_r r hr - 2 * (f n K M r : ℂ) ^ 2 * (r : ℂ) * h5
    - (2 * (f n K M r : ℂ) ^ 2 * (n : ℂ) + (r : ℂ) * (f n K M r : ℂ) * (fd n M r : ℂ)) * h4 + 4 * (n : ℂ) * (f n K M r : ℂ) ^ 2 * h2
    + (r : ℂ) * (f n K M r : ℂ) * (fd n M r : ℂ) * h6

/-! ### Static modes -/

/-- The two first integrals: a static mode with `G → 0` at infinity is given by two constants `C`, `c`; `c` is the variation of `2M`. -/
theorem ConstantMode.static_solution (h : Hole n K M rh) (hm : ConstantMode n K M rh 0 P P' R R' T T' G G' G'')
    (hinf : Tendsto G atTop (𝓝 0)) : ∃ C c : ℂ, ∀ r, rh < r → (r : ℂ) ^ (n + 1) * G r = C ∧
      (r : ℂ) ^ (n + 1) * (f n K M r : ℂ) * (P r - R r)
        = 2 * (C * (((n : ℂ) + 2) * (r : ℂ) ^ 2 + (n : ℂ) * (K : ℂ) - (x n M r : ℂ)) - c * (r : ℂ) ^ 2) := by
  have hpos : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have hf : ∀ r, rh < r → (f n K M r : ℂ) ≠ 0 := fun r hr => ofReal_ne_zero.2 (h.f_pos hr).ne'
  have hri : ∀ r, rh < r → (r : ℂ) * (r : ℂ)⁻¹ = 1 := fun r hr => mul_inv_cancel₀ (ofReal_ne_zero.2 (hpos r hr).ne')
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1m : rh < rh + 1 := lt_add_one rh
  -- the first integral `(n+1) G + r G' = e`
  obtain ⟨e, he⟩ : ∃ e, e = ((n : ℂ) + 1) * G (rh + 1) + ((rh + 1 : ℝ) : ℂ) * G' (rh + 1) := ⟨_, rfl⟩
  have i1 : ∀ r, rh < r → ((n : ℂ) + 1) * G r + (r : ℂ) * G' r = e := by
    intro r hr
    rw [he]
    refine const_Ioi (g := fun r : ℝ => ((n : ℂ) + 1) * G r + (r : ℂ) * G' r) (fun s hs => ?_) hr h1m
    refine (((hm.dG s hs).const_mul ((n : ℂ) + 1)).fun_add ((dofReal s).fun_mul (hm.dG' s hs))).congr_deriv ?_
    have t1 := hm.trace' hs
    have tf := hm.ein_tf s hs
    rw [ofReal_zero] at tf
    refine mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (pow_ne_zero 2 (hf s hs))) ?_
    linear_combination tf + (f n K M s : ℂ) ^ 2 * t1
  -- so `r^(n+1) (G - e/(n+1))` is constant
  obtain ⟨C, hC⟩ : ∃ C, C = (((rh + 1) ^ (n + 1) : ℝ) : ℂ) * (G (rh + 1) - e / ((n : ℂ) + 1)) := ⟨_, rfl⟩
  have i2 : ∀ r, rh < r → ((r ^ (n + 1) : ℝ) : ℂ) * (G r - e / ((n : ℂ) + 1)) = C := by
    intro r hr
    rw [hC]
    refine const_Ioi (g := fun r : ℝ => ((r ^ (n + 1) : ℝ) : ℂ) * (G r - e / ((n : ℂ) + 1))) (fun s hs => ?_) hr h1m
    refine (((hasDerivAt_pow' (n + 1) (hpos s hs).ne').ofReal_comp).fun_mul
      ((hm.dG s hs).sub_const (e / ((n : ℂ) + 1)))).congr_deriv ?_
    have k1 := i1 s hs
    have k2 := hri s hs
    have k3 : ((n : ℂ) + 1) * ((n : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hn1
    push_cast
    linear_combination ((s : ℂ) ^ (n + 1) * (s : ℂ)⁻¹) * k1 - (s : ℂ) ^ (n + 1) * G' s * k2
      - (s : ℂ) ^ (n + 1) * (s : ℂ)⁻¹ * e * k3
  -- and `e = 0`, because `G → 0`
  have he0 : e = 0 := by
    have k1 : Tendsto (fun r : ℝ => (((r ^ (n + 1))⁻¹ : ℝ) : ℂ) * C + e / ((n : ℂ) + 1)) atTop
        (𝓝 (((0 : ℝ) : ℂ) * C + e / ((n : ℂ) + 1))) :=
      (((continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero n)))).mul_const C).add_const _
    have k2 : G =ᶠ[atTop] fun r : ℝ => (((r ^ (n + 1))⁻¹ : ℝ) : ℂ) * C + e / ((n : ℂ) + 1) := by
      filter_upwards [eventually_gt_atTop rh] with r hr
      have k3 : ((r ^ (n + 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (pow_ne_zero _ (hpos r hr).ne')
      rw [← i2 r hr, ofReal_inv, ← mul_assoc, inv_mul_cancel₀ k3]
      ring
    have k4 := tendsto_nhds_unique (hinf.congr' k2) k1
    rw [ofReal_zero, zero_mul, zero_add] at k4
    exact (div_eq_zero_iff.1 k4.symm).resolve_right hn1
  -- the variation of `2M` is constant
  obtain ⟨c, hc⟩ : ∃ c, c = (((rh + 1) ^ (n - 1) : ℝ) : ℂ) * ((fd n M (rh + 1) : ℂ) * (((rh + 1 : ℝ) : ℂ) * G (rh + 1))
      + (f n K M (rh + 1) : ℂ) * R (rh + 1)
      - 2 * (f n K M (rh + 1) : ℂ) * (G (rh + 1) + ((rh + 1 : ℝ) : ℂ) * G' (rh + 1))) := ⟨_, rfl⟩
  have i3 : ∀ r, rh < r → ((r ^ (n - 1) : ℝ) : ℂ) * ((fd n M r : ℂ) * ((r : ℂ) * G r) + (f n K M r : ℂ) * R r
      - 2 * (f n K M r : ℂ) * (G r + (r : ℂ) * G' r)) = c := by
    intro r hr
    rw [hc]
    refine const_Ioi (g := fun r : ℝ => ((r ^ (n - 1) : ℝ) : ℂ) * ((fd n M r : ℂ) * ((r : ℂ) * G r) + (f n K M r : ℂ) * R r
      - 2 * (f n K M r : ℂ) * (G r + (r : ℂ) * G' r))) (fun s hs => ?_) hr h1m
    have hF := ofReal_f' h hs
    have hz := (dofReal s).fun_mul (hm.dG s hs)
    have hz' := (hm.dG s hs).fun_add ((dofReal s).fun_mul (hm.dG' s hs))
    refine (((hasDerivAt_pow' (n - 1) (hpos s hs).ne').ofReal_comp).fun_mul ((((ofReal_fd h hs).fun_mul hz).fun_add
      (hF.fun_mul (hm.dR s hs))).fun_sub ((hF.const_mul 2).fun_mul hz'))).congr_deriv ?_
    have tf := hm.ein_tf s hs
    have ij := hm.ein_ij s hs
    rw [ofReal_zero] at tf ij
    have k2 := hri s hs
    have k4 : (n : ℂ) * (fd n M s : ℂ) + (s : ℂ) * (fdd n M s : ℂ) = 2 * ((n : ℂ) + 1) * (s : ℂ) := by
      exact_mod_cast fd_id2 (n := n) (M := M) (hpos s hs).ne'
    have k5 : ((n : ℂ) - 1) * ((fd n M s : ℂ) * ((s : ℂ) * G s) + (f n K M s : ℂ) * R s
          - 2 * (f n K M s : ℂ) * (G s + (s : ℂ) * G' s))
        + (s : ℂ) * ((fdd n M s : ℂ) * ((s : ℂ) * G s) + (fd n M s : ℂ) * (1 * G s + (s : ℂ) * G' s)
          + ((fd n M s : ℂ) * R s + (f n K M s : ℂ) * R' s)
          - (2 * (fd n M s : ℂ) * (G s + (s : ℂ) * G' s) + 2 * (f n K M s : ℂ) * (G' s + (1 * G' s + (s : ℂ) * G'' s)))) = 0 := by
      refine mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (hf s hs)) ?_
      linear_combination ij - (s : ℂ) * tf + 2 * (f n K M s : ℂ) * ((s : ℂ) * G s) * k4
    rw [cast_pred h.two_le]
    push_cast
    linear_combination ((s : ℂ) ^ (n - 1) * (s : ℂ)⁻¹) * k5
      - (s : ℂ) ^ (n - 1) * ((fdd n M s : ℂ) * ((s : ℂ) * G s) + (fd n M s : ℂ) * (1 * G s + (s : ℂ) * G' s)
          + ((fd n M s : ℂ) * R s + (f n K M s : ℂ) * R' s)
          - (2 * (fd n M s : ℂ) * (G s + (s : ℂ) * G' s) + 2 * (f n K M s : ℂ) * (G' s + (1 * G' s + (s : ℂ) * G'' s)))) * k2
  refine ⟨C, c, fun r hr => ?_⟩
  have g1 := i2 r hr
  rw [he0, zero_div, sub_zero] at g1
  push_cast at g1
  refine ⟨g1, ?_⟩
  have k1 := i1 r hr
  rw [he0] at k1
  have g3 := i3 r hr
  push_cast at g3
  have t0 := hm.trace r hr
  have k3 : (r : ℂ) * (fd n M r : ℂ) + (n : ℂ) * (f n K M r : ℂ) = ((n : ℂ) + 2) * (r : ℂ) ^ 2 + (n : ℂ) * (K : ℂ) - (x n M r : ℂ) := by
    exact_mod_cast fd_id3 (n := n) (K := K) (M := M) (hpos r hr).ne'
  have k6 : (r : ℂ) ^ (n + 1) = (r : ℂ) ^ (n - 1) * (r : ℂ) ^ 2 := by
    rw [← pow_add]; congr 1; have := h.two_le; omega
  linear_combination (r : ℂ) ^ (n + 1) * (f n K M r : ℂ) * t0 - 2 * (r : ℂ) ^ 2 * g3
    - 4 * (f n K M r : ℂ) * (r : ℂ) ^ 2 * (r : ℂ) ^ (n - 1) * k1
    + 2 * ((r : ℂ) * (fd n M r : ℂ) + (n : ℂ) * (f n K M r : ℂ)) * g1 + 2 * C * k3
    - (2 * (f n K M r : ℂ) * R r + 4 * (n : ℂ) * (f n K M r : ℂ) * G r + 2 * (r : ℂ) * (fd n M r : ℂ) * G r) * k6

/-- If `N = F g` to the right of `r_h` with `F(r_h) = 0` and `g → 0`, then `N` and `N'` vanish at `r_h`. -/
theorem bolt_two {N g : ℝ → ℂ} {N' : ℂ} {F : ℝ → ℝ} {F' rh : ℝ} (hN : HasDerivAt N N' rh) (hF : HasDerivAt F F' rh)
    (hF0 : F rh = 0) (hE : ∀ᶠ r in 𝓝[>] rh, N r = (F r : ℂ) * g r) (hg : Tendsto g (𝓝[>] rh) (𝓝 0)) : N rh = 0 ∧ N' = 0 := by
  have h1 : N rh = 0 := by
    have a := hN.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi rh))
    have b : Tendsto (fun r => (F r : ℂ) * g r) (𝓝[>] rh) (𝓝 ((F rh : ℂ) * 0)) :=
      ((continuous_ofReal.tendsto _).comp (hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi rh)))).mul hg
    rw [mul_zero] at b
    exact tendsto_nhds_unique (a.congr' hE) b
  refine ⟨h1, ?_⟩
  have a := (hasDerivAt_iff_tendsto_slope_left_right.1 hN).2
  have b : Tendsto (fun r => ((slope F rh r : ℝ) : ℂ) * g r) (𝓝[>] rh) (𝓝 ((F' : ℂ) * 0)) :=
    ((continuous_ofReal.tendsto _).comp (hasDerivAt_iff_tendsto_slope_left_right.1 hF).2).mul hg
  rw [mul_zero] at b
  refine tendsto_nhds_unique (a.congr' ?_) b
  filter_upwards [hE] with r hr
  rw [slope_def_module, slope_def_field, h1, hF0, hr, sub_zero, sub_zero, real_smul]
  push_cast; ring

/-- For a static mode with `P - R → 0` at `r_h` the two constants satisfy two linear equations. -/
theorem ConstantMode.static_bolt (h : Hole n K M rh) (hm : ConstantMode n K M rh 0 P P' R R' T T' G G' G'')
    (hinf : Tendsto G atTop (𝓝 0)) (hPR : Tendsto (fun r => P r - R r) (𝓝[>] rh) (𝓝 0)) : ∃ C c : ℂ, (∀ r, rh < r →
      (r : ℂ) ^ (n + 1) * G r = C ∧ (r : ℂ) ^ (n + 1) * (f n K M r : ℂ) * (P r - R r)
        = 2 * (C * (((n : ℂ) + 2) * (r : ℂ) ^ 2 + (n : ℂ) * (K : ℂ) - (x n M r : ℂ)) - c * (r : ℂ) ^ 2)) ∧
      c * (rh : ℂ) ^ 2 = C * (((n : ℂ) + 1) * (rh : ℂ) ^ 2 + ((n : ℂ) - 1) * (K : ℂ)) ∧
      C * (((n : ℂ) + 1) * (rh : ℂ) ^ 2 - ((n : ℂ) - 1) * (K : ℂ)) = 0 := by
  obtain ⟨C, c, hs⟩ := hm.static_solution h hinf
  refine ⟨C, c, hs, ?_⟩
  have h0 := h.rh_pos.ne'
  have d1 : HasDerivAt (fun r => ((n : ℝ) + 2) * r ^ 2 + n * K - x n M r)
      (((n : ℝ) + 2) * (2 * rh) - -((n : ℝ) - 1) * x n M rh / rh) rh :=
    (((dsq rh).const_mul ((n : ℝ) + 2)).add_const ((n : ℝ) * K)).fun_sub (hasDerivAt_x h.two_le M h0)
  have d2 := (d1.ofReal_comp.const_mul C).fun_sub ((dsq rh).ofReal_comp.const_mul c)
  have d3 : Tendsto (fun r : ℝ => ((r ^ (n + 1) / 2 : ℝ) : ℂ) * (P r - R r)) (𝓝[>] rh) (𝓝 (((rh ^ (n + 1) / 2 : ℝ) : ℂ) * 0)) := by
    have d4 : Continuous fun r : ℝ => ((r ^ (n + 1) / 2 : ℝ) : ℂ) := by fun_prop
    exact (d4.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi rh))).mul hPR
  rw [mul_zero] at d3
  obtain ⟨a1, a2⟩ := bolt_two d2 (hasDerivAt_f' h.two_le K M h0) h.zero (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have k := (hs r hr).2
    push_cast
    linear_combination (-1 / 2 : ℂ) * k) d3
  simp only [h.x_rh] at a1 a2
  have k2 : (rh : ℂ) * (rh : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 h0)
  push_cast at a1 a2
  constructor
  · linear_combination -a1
  · linear_combination (rh : ℂ) * a2 - 2 * a1 - C * ((n : ℂ) - 1) * ((rh : ℂ) ^ 2 + (K : ℂ)) * k2

/-- `T = 0` for a static mode with `T → 0` at `r_h`. -/
theorem ConstantMode.static_T (h : Hole n K M rh) (hm : ConstantMode n K M rh 0 P P' R R' T T' G G' G'')
    (hT : Tendsto T (𝓝[>] rh) (𝓝 0)) : ∀ r, rh < r → T r = 0 := by
  have hpos : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have i1 : ∀ s, rh < s → HasDerivAt (fun r : ℝ => ((r ^ n : ℝ) : ℂ) * T r) 0 s := by
    intro s hs
    refine (((hasDerivAt_pow' n (hpos s hs).ne').ofReal_comp).fun_mul (hm.dT s hs)).congr_deriv ?_
    have k1 := hm.div_t s hs
    rw [ofReal_zero] at k1
    have k2 : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 (hpos s hs).ne')
    push_cast
    linear_combination ((s : ℂ) ^ n * (s : ℂ)⁻¹) * k1 - (s : ℂ) ^ n * T' s * k2
  intro r hr
  have k3 : Tendsto (fun r : ℝ => ((r ^ n : ℝ) : ℂ) * T r) (𝓝[>] rh) (𝓝 (((rh ^ n : ℝ) : ℂ) * 0)) := by
    have d4 : Continuous fun r : ℝ => ((r ^ n : ℝ) : ℂ) := by fun_prop
    exact (d4.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi rh))).mul hT
  rw [mul_zero] at k3
  have k4 : Tendsto (fun r : ℝ => ((r ^ n : ℝ) : ℂ) * T r) (𝓝[>] rh) (𝓝 (((r ^ n : ℝ) : ℂ) * T r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact const_Ioi i1 hr hs
  have k5 := tendsto_nhds_unique k4 k3
  exact (mul_eq_zero.1 k5).resolve_left (ofReal_ne_zero.2 (pow_ne_zero _ (hpos r hr).ne'))

/-- **No static mode that is constant on the horizon**, unless `K = 1` and `(n+1) r_h² = n-1`. -/
theorem ConstantMode.zero_of_static (h : Hole n K M rh) (hcrit : ¬(K = 1 ∧ ((n : ℝ) + 1) * rh ^ 2 = n - 1))
    (hm : ConstantMode n K M rh 0 P P' R R' T T' G G' G'') (hPR : Tendsto (fun r => P r - R r) (𝓝[>] rh) (𝓝 0))
    (hT : Tendsto T (𝓝[>] rh) (𝓝 0)) (hinf : Tendsto G atTop (𝓝 0)) :
    ∀ r, rh < r → P r = 0 ∧ R r = 0 ∧ T r = 0 ∧ G r = 0 := by
  obtain ⟨C, c, hs, h1, h2⟩ := hm.static_bolt h hinf hPR
  have hrh : (rh : ℂ) ≠ 0 := ofReal_ne_zero.2 h.rh_pos.ne'
  have hC : C = 0 := by
    refine (mul_eq_zero.1 h2).resolve_right fun h3 => hcrit ?_
    have h4 : ((n : ℝ) + 1) * rh ^ 2 - ((n : ℝ) - 1) * K = 0 := by exact_mod_cast h3
    have h5 := h.rh_pos
    have h6 := h.n_ge
    have h7 : 0 < ((n : ℝ) + 1) * rh ^ 2 := by positivity
    rcases h.curv with h8 | h8 | h8
    · exact ⟨h8, by rw [h8] at h4; linarith⟩
    · rw [h8] at h4; linarith
    · rw [h8] at h4; linarith
  rw [hC, zero_mul] at h1
  have hc : c = 0 := (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hrh)
  intro r hr
  have hr0 : (r : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (h.rh_pos.trans hr).ne')
  have hf : (f n K M r : ℂ) ≠ 0 := ofReal_ne_zero.2 (h.f_pos hr).ne'
  obtain ⟨h3, h4⟩ := hs r hr
  rw [hC] at h3 h4
  rw [hc, zero_mul, zero_mul, sub_zero, mul_zero] at h4
  have hG : G r = 0 := (mul_eq_zero.1 h3).resolve_left hr0
  have h5 : P r - R r = 0 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hr0 hf)
  have h6 := hm.trace r hr
  refine ⟨?_, ?_, hm.static_T h hT r hr, hG⟩
  · linear_combination (1 / 2 : ℂ) * h5 + (1 / 2 : ℂ) * h6 - (n : ℂ) * hG
  · linear_combination (-1 / 2 : ℂ) * h5 + (1 / 2 : ℂ) * h6 - (n : ℂ) * hG

/-! ### The theorem -/

/-- **No mode that is constant on the horizon.** Let `h` be such a perturbation with real frequency `w` (`ConstantMode`). Assume

* at `r = r_h`: `G` is bounded; and if `w = 0`, then `P - R → 0` and `T → 0`. This holds for every `h` that is smooth at `r = r_h`: `G` is a smooth function
  on the disc, for `w = 0` the part of `h` tangent to the disc is a multiple of the metric at the centre, and `T = h(∂_t, f ∂_r)`, where `∂_t` vanishes at the centre;
* at infinity: `G → 0`. This holds for every `h` in `L²`, by the decay lemma of the paper (a theorem of Lee).

Then `h = 0`, unless `w = 0`, `K = 1` and `(n+1) r_h² = n-1` (the critical mass). -/
theorem no_constant_mode (h : Hole n K M rh) (hcrit : ¬(w = 0 ∧ K = 1 ∧ ((n : ℝ) + 1) * rh ^ 2 = n - 1))
    (hm : ConstantMode n K M rh w P P' R R' T T' G G' G'') (hG : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖G r‖ ≤ B)
    (h0 : w = 0 → Tendsto (fun r => P r - R r) (𝓝[>] rh) (𝓝 0) ∧ Tendsto T (𝓝[>] rh) (𝓝 0)) (hinf : Tendsto G atTop (𝓝 0)) :
    ∀ r, rh < r → P r = 0 ∧ R r = 0 ∧ T r = 0 ∧ G r = 0 := by
  by_cases hw : w = 0
  · obtain ⟨h1, h2⟩ := h0 hw
    subst hw
    exact hm.zero_of_static h (fun h3 => hcrit ⟨rfl, h3⟩) h1 h2 hinf
  · exact hm.zero_of_frequency h hw hG hinf

/-- **The toroidal horizon** (`K = 0`): no mode that is constant on the horizon, for every mass and every real frequency. -/
theorem no_constant_mode_torus (h : Hole n 0 M rh)
    (hm : ConstantMode n 0 M rh w P P' R R' T T' G G' G'') (hG : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖G r‖ ≤ B)
    (h0 : w = 0 → Tendsto (fun r => P r - R r) (𝓝[>] rh) (𝓝 0) ∧ Tendsto T (𝓝[>] rh) (𝓝 0)) (hinf : Tendsto G atTop (𝓝 0)) :
    ∀ r, rh < r → P r = 0 ∧ R r = 0 ∧ T r = 0 ∧ G r = 0 :=
  no_constant_mode h (fun h1 => zero_ne_one h1.2.1) hm hG h0 hinf

/-- The frequencies of the time circle: `w = 2πT j` with `T = f'(r_h)/(4π)`. The exception is `j = 0`, `K = 1`, `(n+1) r_h² = n-1`. -/
theorem no_constant_mode_circle (h : Hole n K M rh) (j : ℤ) (hcrit : ¬(j = 0 ∧ K = 1 ∧ ((n : ℝ) + 1) * rh ^ 2 = n - 1))
    (hm : ConstantMode n K M rh (2 * Real.pi * (deriv (f n K M) rh / (4 * Real.pi)) * j) P P' R R' T T' G G' G'')
    (hG : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖G r‖ ≤ B)
    (h0 : j = 0 → Tendsto (fun r => P r - R r) (𝓝[>] rh) (𝓝 0) ∧ Tendsto T (𝓝[>] rh) (𝓝 0)) (hinf : Tendsto G atTop (𝓝 0)) :
    ∀ r, rh < r → P r = 0 ∧ R r = 0 ∧ T r = 0 ∧ G r = 0 := by
  have hj : 2 * Real.pi * (deriv (f n K M) rh / (4 * Real.pi)) * (j : ℝ) = 0 → j = 0 := by
    intro h1
    have h2 : 2 * Real.pi * (deriv (f n K M) rh / (4 * Real.pi)) ≠ 0 := by
      have := h.simple
      have := Real.pi_pos
      positivity
    exact_mod_cast (mul_eq_zero.1 h1).resolve_left h2
  exact no_constant_mode h (fun h1 => hcrit ⟨hj h1.1, h1.2⟩) hm hG (fun h1 => h0 (hj h1)) hinf

end Kottler
