import KTEnergy

/-!
# Infinity: a solution with `p u' → 0` is bounded

The coefficient of the second solution at infinity is `b = lim p u'` up to a nonzero factor. If it vanishes, the equation
forces `u` to be bounded (`bounded_at_infinity`). The proof lowers a polynomial bound for `u` one power at a time.
-/

open Set Filter
open scoped Topology

namespace Kottler

/-- A bound for the derivative by `c r^a / r²` gives a bound for the function by a multiple of `r^a`. -/
theorem grow (a : ℕ) {u u' : ℝ → ℝ} {S c : ℝ} (hS : 1 ≤ S) (hc : 0 ≤ c) (hu : ∀ r, S < r → HasDerivAt u (u' r) r)
    (hb : ∀ r, S < r → |u' r| ≤ c * (r ^ a / r ^ 2)) : ∃ B, 0 ≤ B ∧ ∀ r, S + 1 < r → |u r| ≤ B * r ^ a := by
  have hG : ∀ r : ℝ, S < r → HasDerivAt (fun r : ℝ => c * (r ^ a - r⁻¹)) (c * (a * r ^ a / r + (r ^ 2)⁻¹)) r := by
    intro r hr
    have hr0 : r ≠ 0 := by linarith
    refine (((hasDerivAt_pow' a hr0).fun_sub (hasDerivAt_inv hr0)).const_mul c).congr_deriv ?_
    ring
  have hG' : ∀ r : ℝ, S < r → |u' r| ≤ c * (a * r ^ a / r + (r ^ 2)⁻¹) := by
    intro r hr
    have hr1 : 1 ≤ r := by linarith
    have hr0 : 0 < r := by linarith
    refine (hb r hr).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ a := by exact_mod_cast h0
      have h2 : r ^ a / r ^ 2 ≤ a * r ^ a / r := by
        rw [div_le_div_iff₀ (by positivity) hr0]
        have h3 : r ^ a * r ≤ r ^ a * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have h4 : 0 ≤ r ^ a * r ^ 2 := by positivity
        nlinarith
      have h5 : 0 ≤ (r ^ 2)⁻¹ := by positivity
      linarith
  have m1 := monotoneOn_Ioi (fun r hr => (hG r hr).fun_sub (hu r hr))
    (fun r hr => by have := (abs_le.1 (hG' r hr)).2; linarith)
  have m2 := monotoneOn_Ioi (fun r hr => (hG r hr).fun_add (hu r hr))
    (fun r hr => by have := (abs_le.1 (hG' r hr)).1; linarith)
  refine ⟨|u (S + 1)| + c, by positivity, fun r hr => ?_⟩
  have hs : S + 1 ∈ Ioi S := by simp
  have hr' : r ∈ Ioi S := by simp only [mem_Ioi]; linarith
  have h1 := m1 hs hr' hr.le
  have h2 := m2 hs hr' hr.le
  simp only at h1 h2
  have hs1 : 1 ≤ S + 1 := by linarith
  have hra : 1 ≤ r ^ a := one_le_pow₀ (by linarith)
  have hsa : 1 ≤ (S + 1) ^ a := one_le_pow₀ hs1
  have hri : 0 ≤ r⁻¹ := by have : 0 < r := by linarith
                           positivity
  have hsi : (S + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have h3 : c * (r ^ a - r⁻¹) - c * ((S + 1) ^ a - (S + 1)⁻¹) ≤ c * r ^ a := by
    have : (r ^ a - r⁻¹) - ((S + 1) ^ a - (S + 1)⁻¹) ≤ r ^ a := by linarith
    nlinarith
  have h4 : |u r| ≤ |u (S + 1)| + c * r ^ a := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (u (S + 1)); linarith
    · have := le_abs_self (u (S + 1)); linarith
  have h5 : |u (S + 1)| ≤ |u (S + 1)| * r ^ a := le_mul_of_one_le_right (abs_nonneg _) hra
  linarith

/-- A function that tends to zero with derivative at most `c / r^(e+1)`, `e ≥ 1`, is at most `c / r^e`. -/
theorem decay {e : ℕ} (he : 1 ≤ e) {v v' : ℝ → ℝ} {S c : ℝ} (hS : 1 ≤ S) (hc : 0 ≤ c)
    (hv : ∀ r, S < r → HasDerivAt v (v' r) r) (hb : ∀ r, S < r → |v' r| ≤ c * (r ^ e)⁻¹ / r) (h0 : Tendsto v atTop (𝓝 0)) :
    ∀ r, S < r → |v r| ≤ c * (r ^ e)⁻¹ := by
  have hG : ∀ r : ℝ, S < r → HasDerivAt (fun r : ℝ => -(c * (r ^ e)⁻¹)) (c * (e * (r ^ e)⁻¹ / r)) r := by
    intro r hr
    have hr0 : r ≠ 0 := by linarith
    have hp : r ^ e ≠ 0 := pow_ne_zero _ hr0
    refine HasDerivAt.congr_deriv (f := fun r : ℝ => -(c * (r ^ e)⁻¹))
      (((hasDerivAt_pow' e hr0).inv hp).const_mul c).neg ?_
    field_simp
  have hG' : ∀ r : ℝ, S < r → |v' r| ≤ c * (e * (r ^ e)⁻¹ / r) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    refine (hb r hr).trans ?_
    have h1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h2 : 0 ≤ c * (r ^ e)⁻¹ / r := by positivity
    have h3 : c * (e * (r ^ e)⁻¹ / r) = e * (c * (r ^ e)⁻¹ / r) := by ring
    rw [h3]; nlinarith
  have hl : Tendsto (fun r : ℝ => -(c * (r ^ e)⁻¹)) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by omega : e ≠ 0))).const_mul c
    simpa using h1.neg
  have m1 := monotoneOn_Ioi (fun r hr => (hG r hr).fun_sub (hv r hr))
    (fun r hr => by have := (abs_le.1 (hG' r hr)).2; linarith)
  have m2 := monotoneOn_Ioi (fun r hr => (hG r hr).fun_add (hv r hr))
    (fun r hr => by have := (abs_le.1 (hG' r hr)).1; linarith)
  have l1 := hl.sub h0
  have l2 := hl.add h0
  simp only [sub_zero, add_zero] at l1 l2
  intro r hr
  have k1 : -(c * (r ^ e)⁻¹) - v r ≤ 0 := by
    refine ge_of_tendsto l1 ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    exact m1 hr (lt_of_lt_of_le hr hs) hs
  have k2 : -(c * (r ^ e)⁻¹) + v r ≤ 0 := by
    refine ge_of_tendsto l2 ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    exact m2 hr (lt_of_lt_of_le hr hs) hs
  rw [abs_le]; constructor <;> linarith

/-- The bootstrap for the system `u' = O(r^(n-2)/r²) v`, `v' = O(r^(-n)) u`, `v → 0`. -/
theorem bootstrap {n : ℕ} {u u' v v' : ℝ → ℝ} {R c : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ c)
    (hu : ∀ r, R < r → HasDerivAt u (u' r) r) (hv : ∀ r, R < r → HasDerivAt v (v' r) r)
    (h1 : ∀ r, R < r → |u' r| ≤ c * (r ^ (n - 2) / r ^ 2) * |v r|) (h2 : ∀ r, R < r → |v' r| ≤ c / r ^ n * |u r|)
    (h0 : Tendsto v atTop (𝓝 0)) (hn : 2 ≤ n) : ∃ S B : ℝ, ∀ r, S < r → |u r| ≤ B := by
  have step : ∀ a : ℕ, a + 2 ≤ n → (∃ S B : ℝ, R ≤ S ∧ 0 ≤ B ∧ ∀ r, S < r → |u r| ≤ B * r ^ a) →
      ∃ S B : ℝ, ∀ r, S < r → |u r| ≤ B := by
    intro a
    induction a with
    | zero =>
      rintro _ ⟨S, B, _, _, h⟩
      exact ⟨S, B, fun r hr => by simpa using h r hr⟩
    | succ a ih =>
      rintro ha ⟨S, B, hS, hB, h⟩
      obtain ⟨e, he⟩ : ∃ e, n = a + e + 2 := ⟨n - a - 2, by omega⟩
      have he1 : 1 ≤ e := by omega
      have hS1 : 1 ≤ S := hR.trans hS
      have k1 : ∀ r, S < r → |v' r| ≤ c * B * (r ^ e)⁻¹ / r := by
        intro r hr
        have hr0 : 0 < r := by linarith
        refine (h2 r (hS.trans_lt hr)).trans ((mul_le_mul_of_nonneg_left (h r hr) (by positivity)).trans (le_of_eq ?_))
        rw [he]; field_simp; ring
      have k2 := decay he1 hS1 (by positivity) (fun r hr => hv r (hS.trans_lt hr)) k1 h0
      have k3 : ∀ r, S < r → |u' r| ≤ c * (c * B) * (r ^ a / r ^ 2) := by
        intro r hr
        have hr0 : 0 < r := by linarith
        refine (h1 r (hS.trans_lt hr)).trans ((mul_le_mul_of_nonneg_left (k2 r hr) (by positivity)).trans (le_of_eq ?_))
        have h3 : r ^ (n - 2) = r ^ a * r ^ e := by rw [← pow_add]; congr 1; omega
        rw [h3]; field_simp
      obtain ⟨B', hB', k4⟩ := grow a hS1 (by positivity) (fun r hr => hu r (hS.trans_lt hr)) k3
      exact ih (by omega) ⟨S + 1, B', by linarith, hB', k4⟩
  obtain ⟨S, hS⟩ := (h0.abs.eventually (ge_mem_nhds (by simp : |(0 : ℝ)| < 1))).exists_forall_of_atTop
  have hm1 : R ≤ max R S := le_max_left _ _
  have k5 : ∀ r, max R S < r → |u' r| ≤ c * (r ^ (n - 2) / r ^ 2) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    refine (h1 r (hm1.trans_lt hr)).trans (mul_le_of_le_one_right (by positivity) (hS r ((le_max_right R S).trans hr.le)))
  obtain ⟨B, hB, k6⟩ := grow (n - 2) (hR.trans hm1) hc (fun r hr => hu r (hm1.trans_lt hr)) k5
  exact step (n - 2) (by omega) ⟨max R S + 1, B, by linarith, hB, k6⟩

variable {n : ℕ} {K M rh k2 w : ℝ}

theorem x_tendsto (hn : 2 ≤ n) (M : ℝ) : Tendsto (x n M) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by omega : n - 1 ≠ 0))).const_mul (2 * M)
  rw [mul_zero] at h
  exact h.congr fun r => by simp only [x, Function.comp_apply, div_eq_mul_inv]

theorem H_tendsto (hn : 2 ≤ n) (K M k2 : ℝ) : Tendsto (H n K M k2) atTop (𝓝 (k2 - n * K)) := by
  have h := ((x_tendsto hn M).const_mul ((n : ℝ) * (n + 1) / 2)).const_add (k2 - n * K)
  rw [mul_zero, add_zero] at h
  exact h.congr fun r => (H_eq n K M k2 r).symm

theorem f_div_tendsto (hn : 2 ≤ n) (K M : ℝ) : Tendsto (fun r => f n K M r / r ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h2 := (((x_tendsto hn M).const_sub K).mul h1).const_add 1
  simp only [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [f_eq]; field_simp; ring

/-- **`b = 0` at infinity implies that `u` is bounded there.** -/
theorem bounded_at_infinity (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) {u u' : ℝ → ℝ}
    (hu : RadialSolution n K M rh k2 w u u') (hb : Tendsto (fun r => p n K M k2 r * u' r) atTop (𝓝 0)) :
    ∃ S B : ℝ, ∀ r, S < r → |u r| ≤ B := by
  have hn := h.two_le
  have hm : k2 - n * K ≠ 0 := by linarith
  have hH := H_tendsto hn K M k2
  have hf := f_div_tendsto hn K M
  -- the two coefficients
  have t1 : Tendsto (fun r => H n K M k2 r ^ 2 / (f n K M r / r ^ 2)) atTop (𝓝 ((k2 - n * K) ^ 2 / 1)) :=
    (hH.pow 2).div hf one_ne_zero
  have t2 : Tendsto (fun r => k2 * (2 * (k2 - n * K) - (n + 1) * (n - 2) * x n M r) / (2 * H n K M k2 r ^ 3)
      + w ^ 2 / (f n K M r / r ^ 2 * H n K M k2 r ^ 2)) atTop
      (𝓝 (k2 * (2 * (k2 - n * K) - (n + 1) * (n - 2) * 0) / (2 * (k2 - n * K) ^ 3) + w ^ 2 / (1 * (k2 - n * K) ^ 2))) :=
    ((((x_tendsto hn M).const_mul (((n : ℝ) + 1) * (n - 2))).const_sub (2 * (k2 - n * K))).const_mul k2 |>.div
      ((hH.pow 3).const_mul 2) (by positivity)).add (tendsto_const_nhds.div (hf.mul (hH.pow 2)) (by positivity))
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = |(k2 - n * K) ^ 2 / 1| + 1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = |k2 * (2 * (k2 - n * K) - (n + 1) * (n - 2) * 0) / (2 * (k2 - n * K) ^ 3)
    + w ^ 2 / (1 * (k2 - n * K) ^ 2)| + 1 := ⟨_, rfl⟩
  have b1 := t1.abs.eventually (ge_mem_nhds (by rw [hc1]; exact lt_add_one _ : _ < c1))
  have b2 := t2.abs.eventually (ge_mem_nhds (by rw [hc2]; exact lt_add_one _ : _ < c2))
  obtain ⟨S, hS⟩ := (b1.and b2).exists_forall_of_atTop
  obtain ⟨R, hR⟩ : ∃ R, R = max (max 1 rh) S := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : rh ≤ R := by rw [hR]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hR3 : S ≤ R := by rw [hR]; exact le_max_right _ _
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  refine bootstrap (n := n) (c := c1 + c2) hR1 (by positivity) (fun r hr => hu.du r (hR2.trans_lt hr))
    (fun r hr => hu.eq r (hR2.trans_lt hr)) ?_ ?_ hb hn
  · intro r hr
    have hr' := hR2.trans_lt hr
    have hr0 : 0 < r := h.rh_pos.trans hr'
    have hp := p_pos h hk hk' hr'
    have hf0 := h.f_pos hr'
    have hH0 := h.H_pos hk hk' hr'.le
    have hs := (hS r (hR3.trans hr.le)).1
    have e : u' r = H n K M k2 r ^ 2 / (f n K M r / r ^ 2) * (r ^ (n - 2) / r ^ 2) * (p n K M k2 r * u' r) := by
      unfold p; field_simp
    calc |u' r| = |H n K M k2 r ^ 2 / (f n K M r / r ^ 2)| * (r ^ (n - 2) / r ^ 2) * |p n K M k2 r * u' r| := by
          conv_lhs => rw [e]
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r ^ (n - 2) / r ^ 2)]
      _ ≤ (c1 + c2) * (r ^ (n - 2) / r ^ 2) * |p n K M k2 r * u' r| := by
          gcongr; linarith
  · intro r hr
    have hr' := hR2.trans_lt hr
    have hr0 : 0 < r := h.rh_pos.trans hr'
    have hf0 := h.f_pos hr'
    have hH0 := h.H_pos hk hk' hr'.le
    have hs := (hS r (hR3.trans hr.le)).2
    have e : Q n K M k2 w r = (k2 * (2 * (k2 - n * K) - (n + 1) * (n - 2) * x n M r) / (2 * H n K M k2 r ^ 3)
        + w ^ 2 / (f n K M r / r ^ 2 * H n K M k2 r ^ 2)) / r ^ n := by
      have hP : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr0.ne'
      rw [Q, q, (pow_split hn r).2, x]; field_simp
    rw [abs_mul, e, abs_div, abs_of_pos (by positivity : 0 < r ^ n)]
    gcongr
    linarith

end Kottler
