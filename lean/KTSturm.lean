import KTMain

/-!
# The energy lemma for an equation `(P u')' = Q u` with `P > 0`, `Q ≥ 0`

`sturm`: if `u → 0` at infinity, and at `r_h` either `u → 0`, or `u` is bounded and `P` vanishes to first order, then `u = 0`.
The energy is `P u' u`; its derivative is `P u'² + Q u² ≥ 0`. This is the argument of `no_mode_real` without a deformation.
It is used for the modes of vector type, for those that are constant on the horizon, and for those of tensor type.
-/

open Set Filter
open scoped Topology

namespace Kottler

/-- If `u u' ≥ 0` for `r > S` and `u → 0` at infinity, then `u = 0` for `r > S`. -/
theorem zero_of_mono {u u' : ℝ → ℝ} {S : ℝ} (hu : ∀ r, S < r → HasDerivAt u (u' r) r)
    (h : ∀ r, S < r → 0 ≤ u r * u' r) (hinf : Tendsto u atTop (𝓝 0)) : ∀ r, S < r → u r = 0 := by
  have hd : ∀ r, S < r → HasDerivAt (fun r => u r ^ 2) (2 * (u r * u' r)) r := by
    intro r hr
    refine ((hu r hr).fun_pow 2).congr_deriv ?_
    push_cast; ring
  have hm := monotoneOn_Ioi hd (fun r hr => mul_nonneg zero_le_two (h r hr))
  have hl : Tendsto (fun r => u r ^ 2) atTop (𝓝 0) := by simpa using hinf.pow 2
  intro r hr
  have h1 : u r ^ 2 ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    exact hm hr (lt_of_lt_of_le hr hs) hs
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))

/-- If `u u' ≤ 0` for `r > r_h` and `u → 0` at `r_h`, then `u = 0` for `r > r_h`. -/
theorem zero_of_anti {u u' : ℝ → ℝ} {rh : ℝ} (hu : ∀ r, rh < r → HasDerivAt u (u' r) r)
    (h : ∀ r, rh < r → u r * u' r ≤ 0) (h0 : Tendsto u (𝓝[>] rh) (𝓝 0)) : ∀ r, rh < r → u r = 0 := by
  have hd : ∀ r, rh < r → HasDerivAt (fun r => -1 * u r ^ 2) (-2 * (u r * u' r)) r := by
    intro r hr
    refine (((hu r hr).fun_pow 2).const_mul (-1)).congr_deriv ?_
    push_cast; ring
  have hm := monotoneOn_Ioi hd (fun r hr => by have := h r hr; linarith)
  have hl : Tendsto (fun r => u r ^ 2) (𝓝[>] rh) (𝓝 0) := by simpa using h0.pow 2
  intro r hr
  have h1 : u r ^ 2 ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    have h2 : -1 * u s ^ 2 ≤ -1 * u r ^ 2 := hm hs.1 hr hs.2.le
    linarith
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))

/-- The energy lemma, real form. `V` is the function `P u'`. -/
theorem sturm_real {P Q u u' V : ℝ → ℝ} {rh : ℝ} (hP : ∀ r, rh < r → 0 < P r) (hQ : ∀ r, rh < r → 0 ≤ Q r)
    (hu : ∀ r, rh < r → HasDerivAt u (u' r) r) (hV : ∀ r, rh < r → V r = P r * u' r)
    (he : ∀ r, rh < r → HasDerivAt V (Q r * u r) r)
    (hbolt : Tendsto u (𝓝[>] rh) (𝓝 0) ∨
      ((∃ L, ∀ᶠ r in 𝓝[>] rh, P r ≤ L * (r - rh)) ∧ ∃ B, ∀ᶠ r in 𝓝[>] rh, |u r| ≤ B))
    (hinf : Tendsto u atTop (𝓝 0)) : ∀ r, rh < r → u r = 0 := by
  have hd : ∀ r, rh < r → HasDerivAt (fun r => V r * u r) (P r * u' r ^ 2 + Q r * u r ^ 2) r := by
    intro r hr
    refine ((he r hr).fun_mul (hu r hr)).congr_deriv ?_
    rw [hV r hr]; ring
  have hm := monotoneOn_Ioi hd fun r hr =>
    add_nonneg (mul_nonneg (hP r hr).le (sq_nonneg _)) (mul_nonneg (hQ r hr) (sq_nonneg _))
  have hE : ∀ r, rh < r → V r * u r = P r * (u r * u' r) := fun r hr => by rw [hV r hr]; ring
  -- the energy is not positive, because `u → 0` at infinity
  have hle : ∀ r, rh < r → V r * u r ≤ 0 := by
    intro r0 hr0
    by_contra hneg
    rw [not_le] at hneg
    have h1 : ∀ r, r0 < r → 0 ≤ u r * u' r := by
      intro r hr
      have h2 : V r0 * u r0 ≤ V r * u r := hm hr0 (hr0.trans hr) hr.le
      rw [hE r (hr0.trans hr)] at h2
      refine not_lt.1 fun h3 => ?_
      have := mul_neg_of_pos_of_neg (hP r (hr0.trans hr)) h3
      linarith
    have h4 := zero_of_mono (fun r hr => hu r (hr0.trans hr)) h1 hinf (r0 + 1) (lt_add_one r0)
    have h5 : V r0 * u r0 ≤ V (r0 + 1) * u (r0 + 1) := hm hr0 (hr0.trans (lt_add_one r0)) (lt_add_one r0).le
    rw [h4, mul_zero] at h5
    linarith
  have huu : ∀ r, rh < r → u r * u' r ≤ 0 := by
    intro r hr
    have h1 := hle r hr
    rw [hE r hr] at h1
    refine not_lt.1 fun h3 => ?_
    have := mul_pos (hP r hr) h3
    linarith
  rcases hbolt with h0 | ⟨⟨L, hL⟩, B, hB⟩
  · exact zero_of_anti hu huu h0
  -- the energy is not negative, because `u` is bounded at `r_h`
  have hge : ∀ r, rh < r → 0 ≤ V r * u r := by
    intro r0 hr0
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨c, hc⟩ : ∃ c, c = -(V r0 * u r0) := ⟨_, rfl⟩
    have hc0 : 0 < c := by linarith
    have hall := (hL.and hB).and (Ioo_mem_nhdsGT hr0 : ∀ᶠ r in 𝓝[>] rh, r ∈ Ioo rh r0)
    obtain ⟨r1, hr1, hr1'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
    refine log_blowup (c := c / (|L| + 1)) (B := B) hr1 (by positivity) (fun r hr => hu r hr.1) ?_
      (fun r hr => (hr1' hr).1.2)
    intro r hr
    obtain ⟨⟨k1, _⟩, k4⟩ := hr1' hr
    have hrr : 0 < r - rh := sub_pos.2 hr.1
    have hpp := hP r hr.1
    have k5 : P r ≤ (|L| + 1) * (r - rh) :=
      k1.trans (mul_le_mul_of_nonneg_right (by have := le_abs_self L; linarith) hrr.le)
    have k6 : V r * u r ≤ V r0 * u r0 := hm hr.1 hr0 k4.2.le
    rw [hE r hr.1] at k6
    have k9 : c / (|L| + 1) / (r - rh) * P r ≤ c := by
      rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left k5 hc0.le
    by_contra hcon
    rw [not_le] at hcon
    have := mul_lt_mul_of_pos_left hcon hpp
    nlinarith
  refine zero_of_mono hu (fun r hr => ?_) hinf
  have h1 := hge r hr
  rw [hE r hr] at h1
  refine not_lt.1 fun h3 => ?_
  have := mul_neg_of_pos_of_neg (hP r hr) h3
  linarith

/-- **The energy lemma.** Let `(P u')' = Q u` for `r > r_h` with `P > 0`, `Q ≥ 0`, let `u → 0` at infinity, and let either
`u → 0` at `r_h`, or `u` be bounded near `r_h` and `P ≤ L (r - r_h)` there. Then `u = 0`. -/
theorem sturm {P Q : ℝ → ℝ} {u u' V : ℝ → ℂ} {rh : ℝ} (hP : ∀ r, rh < r → 0 < P r) (hQ : ∀ r, rh < r → 0 ≤ Q r)
    (hu : ∀ r, rh < r → HasDerivAt u (u' r) r) (hV : ∀ r, rh < r → V r = (P r : ℂ) * u' r)
    (he : ∀ r, rh < r → HasDerivAt V ((Q r : ℂ) * u r) r)
    (hbolt : Tendsto u (𝓝[>] rh) (𝓝 0) ∨
      ((∃ L, ∀ᶠ r in 𝓝[>] rh, P r ≤ L * (r - rh)) ∧ ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖u r‖ ≤ B))
    (hinf : Tendsto u atTop (𝓝 0)) : ∀ r, rh < r → u r = 0 := by
  have hre : ∀ r, rh < r → (u r).re = 0 := by
    refine sturm_real (u := fun r => (u r).re) (u' := fun r => (u' r).re) (V := fun r => (V r).re) hP hQ
      (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hu r hr)
    · show (V r).re = P r * (u' r).re
      rw [hV r hr, Complex.re_ofReal_mul]
    · have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (he r hr)
      refine HasDerivAt.congr_deriv (f := fun r => (V r).re) h1 ?_
      show ((Q r : ℂ) * u r).re = Q r * (u r).re
      rw [Complex.re_ofReal_mul]
    · refine hbolt.imp (fun h1 => ?_) (fun h1 => ⟨h1.1, ?_⟩)
      · simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h1
      · obtain ⟨B, hB⟩ := h1.2
        exact ⟨B, hB.mono fun r hr => (Complex.abs_re_le_norm _).trans hr⟩
    · simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hinf
  have him : ∀ r, rh < r → (u r).im = 0 := by
    refine sturm_real (u := fun r => (u r).im) (u' := fun r => (u' r).im) (V := fun r => (V r).im) hP hQ
      (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hu r hr)
    · show (V r).im = P r * (u' r).im
      rw [hV r hr, Complex.im_ofReal_mul]
    · have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (he r hr)
      refine HasDerivAt.congr_deriv (f := fun r => (V r).im) h1 ?_
      show ((Q r : ℂ) * u r).im = Q r * (u r).im
      rw [Complex.im_ofReal_mul]
    · refine hbolt.imp (fun h1 => ?_) (fun h1 => ⟨h1.1, ?_⟩)
      · simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp h1
      · obtain ⟨B, hB⟩ := h1.2
        exact ⟨B, hB.mono fun r hr => (Complex.abs_im_le_norm _).trans hr⟩
    · simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp hinf
  exact fun r hr => Complex.ext (hre r hr) (him r hr)

/-- A differentiable function that vanishes at `r_h` is at most `L (r - r_h)` to the right of `r_h`. -/
theorem linear_bound {P : ℝ → ℝ} {P' rh : ℝ} (h : HasDerivAt P P' rh) (h0 : P rh = 0) :
    ∃ L, ∀ᶠ r in 𝓝[>] rh, P r ≤ L * (r - rh) := by
  obtain ⟨L, hL⟩ := h.isBigO_sub.bound
  refine ⟨L, ?_⟩
  filter_upwards [hL.filter_mono (nhdsWithin_le_nhds (s := Ioi rh)), self_mem_nhdsWithin] with r h1 h2
  have h3 : 0 < r - rh := sub_pos.2 (show rh < r from h2)
  rw [h0, sub_zero, Real.norm_of_nonneg h3.le] at h1
  exact (Real.le_norm_self _).trans h1

/-- A function that vanishes for `r > r_h` has derivative zero there. -/
theorem deriv_zero {g : ℝ → ℂ} {g' : ℂ} {rh r : ℝ} (h : ∀ s, rh < s → g s = 0) (hr : rh < r) (hd : HasDerivAt g g' r) :
    g' = 0 := by
  have h1 : g =ᶠ[𝓝 r] fun _ => (0 : ℂ) := by filter_upwards [Ioi_mem_nhds hr] with s hs using h s hs
  exact hd.unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq h1)

theorem const_Ioi_real {g : ℝ → ℝ} {S r s : ℝ} (hd : ∀ r, S < r → HasDerivAt g 0 r) (hr : S < r) (hs : S < s) : g r = g s := by
  have m1 : MonotoneOn g (Ioi S) := monotoneOn_Ioi (g' := fun _ => 0) hd (fun _ _ => le_rfl)
  have m2 : MonotoneOn (fun r => -1 * g r) (Ioi S) :=
    monotoneOn_Ioi (g' := fun _ => -1 * 0) (fun r hr => (hd r hr).const_mul (-1)) (fun _ _ => by simp)
  rcases le_total r s with h | h
  · have a := m1 hr hs h
    have b : -1 * g r ≤ -1 * g s := m2 hr hs h
    linarith
  · have a := m1 hs hr h
    have b : -1 * g s ≤ -1 * g r := m2 hs hr h
    linarith

/-- A function with derivative zero for `r > S` is constant there. -/
theorem const_Ioi {g : ℝ → ℂ} {S r s : ℝ} (hd : ∀ r, S < r → HasDerivAt g 0 r) (hr : S < r) (hs : S < s) : g r = g s := by
  refine Complex.ext ?_ ?_
  · refine const_Ioi_real (g := fun r => (g r).re) (fun t ht => ?_) hr hs
    exact HasDerivAt.congr_deriv (f := fun r => (g r).re) (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)) (by simp)
  · refine const_Ioi_real (g := fun r => (g r).im) (fun t ht => ?_) hr hs
    exact HasDerivAt.congr_deriv (f := fun r => (g r).im) (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)) (by simp)

theorem dofReal (r : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
  have h := (hasDerivAt_id' r).ofReal_comp
  rwa [Complex.ofReal_one] at h

theorem dsq (r : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r

/-! ### The derivatives of `f` -/

/-- `f'(r) = 2r + (n-1) x/r`. -/
noncomputable def fd (n : ℕ) (M r : ℝ) : ℝ := 2 * r + ((n : ℝ) - 1) * x n M r / r

/-- `f''(r) = 2 - n(n-1) x/r²`. -/
noncomputable def fdd (n : ℕ) (M r : ℝ) : ℝ := 2 - (n : ℝ) * ((n : ℝ) - 1) * x n M r / r ^ 2

/-- `f'''(r) = n(n-1)(n+1) x/r³`. -/
noncomputable def fddd (n : ℕ) (M r : ℝ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * x n M r / r ^ 3

variable {n : ℕ} {K M rh : ℝ}

theorem hasDerivAt_f' (hn : 2 ≤ n) (K M : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (f n K M) (fd n M r) r :=
  hasDerivAt_f hn K M hr

theorem hasDerivAt_fd (hn : 2 ≤ n) (M : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (fd n M) (fdd n M r) r := by
  have h1 := ((hasDerivAt_id' r).const_mul (2 : ℝ)).fun_add
    (((hasDerivAt_x hn M hr).const_mul ((n : ℝ) - 1)).fun_div (hasDerivAt_id' r) hr)
  refine HasDerivAt.congr_deriv (f := fd n M) h1 ?_
  rw [fdd]
  field_simp; ring

theorem hasDerivAt_fdd (hn : 2 ≤ n) (M : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (fdd n M) (fddd n M r) r := by
  have h1 := (((hasDerivAt_x hn M hr).const_mul ((n : ℝ) * ((n : ℝ) - 1))).fun_div (dsq r) (pow_ne_zero 2 hr)).const_sub 2
  refine HasDerivAt.congr_deriv (f := fdd n M) h1 ?_
  rw [fddd]
  field_simp; ring

theorem fd_id {r : ℝ} (hr : r ≠ 0) : n * fd n M r - n * r * fdd n M r - r ^ 2 * fddd n M r = 0 := by
  rw [fd, fdd, fddd]; field_simp; ring

theorem fd_id2 {r : ℝ} (hr : r ≠ 0) : n * fd n M r + r * fdd n M r = 2 * (n + 1) * r := by
  rw [fd, fdd]; field_simp; ring

theorem fd_id3 {r : ℝ} (hr : r ≠ 0) : r * fd n M r + n * f n K M r = (n + 2) * r ^ 2 + n * K - x n M r := by
  rw [fd, f_eq]; field_simp; ring

/-- **`f' > 0` on `[r_h, ∞)`**, also for negative mass. -/
theorem Hole.fd_pos (h : Hole n K M rh) {r : ℝ} (hr : rh ≤ r) : 0 < fd n M r := by
  have h0 := h.rh_pos
  have hr0 : 0 < r := h0.trans_le hr
  have hn := h.n_ge
  have hs := h.simple'
  have hx : x n M r = (rh ^ 2 + K) * (rh / r) ^ (n - 1) := by
    rcases hr.eq_or_lt with h1 | h1
    · rw [← h1, h.x_rh, div_self h0.ne', one_pow, mul_one]
    · exact h.x_eq h1
  have hY : 0 < (rh / r) ^ (n - 1) ∧ (rh / r) ^ (n - 1) ≤ 1 := by
    rcases hr.eq_or_lt with h1 | h1
    · rw [← h1, div_self h0.ne', one_pow]; norm_num
    · exact h.Y_mem h1
  have key : 0 < 2 * r ^ 2 + ((n : ℝ) - 1) * x n M r := by
    have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
    rcases le_or_gt 0 (rh ^ 2 + K) with h1 | h1
    · have h2 : 0 ≤ x n M r := by rw [hx]; exact mul_nonneg h1 hY.1.le
      have h3 := mul_nonneg hn1 h2
      have h4 : 0 < r ^ 2 := by positivity
      linarith
    · have h2 : rh ^ 2 + K ≤ x n M r := by rw [hx]; nlinarith [hY.2]
      have h3 := mul_le_mul_of_nonneg_left h2 hn1
      have h4 : rh ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0.le hr 2
      nlinarith
  have e : fd n M r = (2 * r ^ 2 + ((n : ℝ) - 1) * x n M r) / r := by rw [fd]; field_simp
  rw [e]
  exact div_pos key hr0

/-- `r/f' → 1/2` at infinity. -/
theorem rho_tendsto (hn : 2 ≤ n) (M : ℝ) : Tendsto (fun r => r / fd n M r) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h2 := ((((x_tendsto hn M).const_mul ((n : ℝ) - 1)).mul h1).const_add 2).inv₀ (by norm_num)
  have e : ((2 : ℝ) + ((n : ℝ) - 1) * 0 * 0)⁻¹ = 1 / 2 := by norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have e2 : fd n M r = r * (2 + ((n : ℝ) - 1) * x n M r * (r ^ 2)⁻¹) := by rw [fd]; field_simp
  rw [e2, div_mul_cancel_left₀ hr.ne']

end Kottler
