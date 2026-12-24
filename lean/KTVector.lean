import KTSturm

/-!
# The modes of vector type

Let `V` be a divergence-free one-form on the horizon with `-∇² V = k_V² V`, and `V_ij = -(∇_i V_j + ∇_j V_i)/(2 k_V)`. The perturbation is
`h_ti = r² a V_i`, `h_ri = r² b V_i`, `h_ij = 2 r² H V_ij`, times `e^{iwt}`, with functions `a, b, H` of `r`. In the notation of the paper
`a = f_t/r`, `b = f_r/r`, `H = H_T`. With `A_a = f_a/r + D_a H_T/k_V` and `F = dA = d(f_a/r)` the equations are `D_b (r^(n+2) F^{ba}) = m_V rⁿ A^a`,
`m_V = k_V² - (n-1)K ≥ 0`, and `div h = 0`.

The energy of the paper, `r^(n+2) |F|²/2 + m_V rⁿ |A|²`, integrated up to `r`, is `Re (r^(n+2) F_rt conj(A_t))`. Here it is the energy `P u' u` of the
lemma `sturm` for `u = A_t`.
-/

open Set Filter Complex
open scoped Topology

namespace Kottler

/-- `m_V = k_V² - (n-1)K`. -/
noncomputable def mV (n : ℕ) (K kV : ℝ) : ℝ := kV ^ 2 - ((n : ℝ) - 1) * K

/-- The perturbation `h_ti = r² a V_i`, `h_ri = r² b V_i`, `h_ij = 2 r² H V_ij` (times `e^{iwt}`) satisfies the linearised Einstein equations and `div h = 0`.
`a' - iwb` is `F_rt`. If `V` is a Killing field, then `m_V = 0` and `V_ij = 0`, and `H` does not occur in the equations. -/
structure VectorMode (n : ℕ) (K M rh kV w : ℝ) (a a' b H H' : ℝ → ℂ) : Prop where
  da : ∀ r, rh < r → HasDerivAt a (a' r) r
  dH : ∀ r, rh < r → HasDerivAt H (H' r) r
  /-- The component `t` of `D_b (r^(n+2) F^{ba}) = m_V rⁿ A^a`. -/
  ein_t : ∀ r, rh < r → HasDerivAt (fun r : ℝ => ((r ^ (n + 2) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r))
    (((mV n K kV * r ^ n / f n K M r : ℝ) : ℂ) * (a r + I * (w : ℂ) * H r / (kV : ℂ))) r
  /-- The component `r` of the same equation, divided by `rⁿ`. -/
  ein_r : ∀ r, rh < r → -(I * (w : ℂ) * (r : ℂ) ^ 2 * (a' r - I * (w : ℂ) * b r))
    = (mV n K kV : ℂ) * (f n K M r : ℂ) * (b r + H' r / (kV : ℂ))
  /-- `div h = 0`. -/
  div : ∀ r, rh < r → HasDerivAt (fun r : ℝ => ((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r)
    (-(((mV n K kV * r ^ n : ℝ) : ℂ) * H r / (kV : ℂ)) - I * (w : ℂ) * ((r ^ (n + 2) / f n K M r : ℝ) : ℂ) * a r) r

variable {n : ℕ} {K M rh kV w : ℝ} {a a' b H H' : ℝ → ℂ}

theorem weight_bound (h : Hole n K M rh) (j : ℕ) : ∃ L, ∀ᶠ r in 𝓝[>] rh, (fun r => r ^ j * f n K M r) r ≤ L * (r - rh) := by
  refine linear_bound ((hasDerivAt_pow' j h.rh_pos.ne').fun_mul (hasDerivAt_f' h.two_le K M h.rh_pos.ne')) ?_
  show rh ^ j * f n K M rh = 0
  rw [h.zero, mul_zero]

theorem gauge_tendsto {l : Filter ℝ} (ha : Tendsto a l (𝓝 0)) (hH : w ≠ 0 → Tendsto H l (𝓝 0)) :
    Tendsto (fun r => a r + I * (w : ℂ) * H r / (kV : ℂ)) l (𝓝 0) := by
  by_cases hw : w = 0
  · have e : (fun r => a r + I * (w : ℂ) * H r / (kV : ℂ)) = a := by funext r; rw [hw]; simp
    rw [e]; exact ha
  · have h1 := ha.add (((hH hw).const_mul (I * (w : ℂ))).div_const (kV : ℂ))
    have e : (0 : ℂ) + I * (w : ℂ) * 0 / (kV : ℂ) = 0 := by simp
    rw [e] at h1
    exact h1

/-- **The one-form `A` vanishes** if `m_V > 0`. -/
theorem VectorMode.gauge_invariant_zero (h : Hole n K M rh) (hm : VectorMode n K M rh kV w a a' b H H') (hpos : 0 < mV n K kV)
    (ha0 : Tendsto a (𝓝[>] rh) (𝓝 0)) (hH0 : w ≠ 0 → Tendsto H (𝓝[>] rh) (𝓝 0))
    (hinfa : Tendsto a atTop (𝓝 0)) (hinfH : Tendsto H atTop (𝓝 0)) :
    ∀ r, rh < r → a r + I * (w : ℂ) * H r / (kV : ℂ) = 0 ∧ b r + H' r / (kV : ℂ) = 0 := by
  have hr0 : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have hka : ∀ r, rh < r → 0 < 1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r) := by
    intro r hr
    have := h.f_pos hr
    positivity
  have hmc : (mV n K kV : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
  have du : ∀ r, rh < r → HasDerivAt (fun r => a r + I * (w : ℂ) * H r / (kV : ℂ))
      (((1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r)) r := by
    intro r hr
    have hf := (h.f_pos hr).ne'
    refine ((hm.da r hr).fun_add (((hm.dH r hr).const_mul (I * (w : ℂ))).div_const (kV : ℂ))).congr_deriv ?_
    have e1 : (mV n K kV * f n K M r) * (1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r)) = mV n K kV * f n K M r + w ^ 2 * r ^ 2 := by
      have := hpos.ne'
      field_simp
    have e2 := congrArg (fun s : ℝ => (s : ℂ)) e1
    have e3 := hm.ein_r r hr
    push_cast at e2 ⊢
    refine mul_left_cancel₀ (mul_ne_zero hmc (ofReal_ne_zero.2 hf)) ?_
    linear_combination (-(I * (w : ℂ))) * e3 - (a' r - I * (w : ℂ) * b r) * e2
      - ((w : ℂ) ^ 2 * (r : ℂ) ^ 2 * (a' r - I * (w : ℂ) * b r)) * I_sq
  have key : ∀ r, rh < r → a r + I * (w : ℂ) * H r / (kV : ℂ) = 0 := by
    refine sturm (P := fun r => r ^ (n + 2) / (1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r)))
      (Q := fun r => mV n K kV * r ^ n / f n K M r) (u := fun r => a r + I * (w : ℂ) * H r / (kV : ℂ))
      (u' := fun r => ((1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r))
      (V := fun r => ((r ^ (n + 2) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r))
      (fun r hr => div_pos (pow_pos (hr0 r hr) _) (hka r hr)) (fun r hr => ?_) du (fun r hr => ?_) (fun r hr => hm.ein_t r hr)
      (Or.inl (gauge_tendsto ha0 hH0)) (gauge_tendsto hinfa fun _ => hinfH)
    · have := h.f_pos hr
      have := hr0 r hr
      show 0 ≤ mV n K kV * r ^ n / f n K M r
      positivity
    · have e1 : ((r ^ (n + 2) : ℝ) : ℂ) = ((r ^ (n + 2) / (1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r)) : ℝ) : ℂ)
          * ((1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r) : ℝ) : ℂ) := by
        rw [← ofReal_mul, div_mul_cancel₀ _ (hka r hr).ne']
      show ((r ^ (n + 2) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r) = ((r ^ (n + 2) / (1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r)) : ℝ) : ℂ)
        * (((1 + w ^ 2 * r ^ 2 / (mV n K kV * f n K M r) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r))
      linear_combination (a' r - I * (w : ℂ) * b r) * e1
  intro r hr
  refine ⟨key r hr, ?_⟩
  have hF : a' r - I * (w : ℂ) * b r = 0 :=
    (mul_eq_zero.1 (deriv_zero key hr (du r hr))).resolve_left (ofReal_ne_zero.2 (hka r hr).ne')
  have e3 := hm.ein_r r hr
  rw [hF, mul_zero, neg_zero] at e3
  exact (mul_eq_zero.1 e3.symm).resolve_left (mul_ne_zero hmc (ofReal_ne_zero.2 (h.f_pos hr).ne'))

/-- **No mode of vector type with `m_V > 0`.** Assume, for `r → r_h`, that `a → 0`, that `H` is bounded, and that `H → 0` if `w ≠ 0`; and that `a → 0` and
`H → 0` at infinity. Then `h = 0`. The conditions at `r_h` hold for every `h` that is smooth there, because `∂_t` vanishes at the centre of the disc, and a
smooth function `H(r) e^{iwt}` with `w ≠ 0` vanishes there too. The conditions at infinity hold for `h` in `L²` by the decay lemma of the paper. -/
theorem VectorMode.zero_of_pos (h : Hole n K M rh) (hm : VectorMode n K M rh kV w a a' b H H') (hkV : kV ≠ 0) (hpos : 0 < mV n K kV)
    (ha0 : Tendsto a (𝓝[>] rh) (𝓝 0)) (hHb : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖H r‖ ≤ B) (hH0 : w ≠ 0 → Tendsto H (𝓝[>] rh) (𝓝 0))
    (hinfa : Tendsto a atTop (𝓝 0)) (hinfH : Tendsto H atTop (𝓝 0)) : ∀ r, rh < r → a r = 0 ∧ b r = 0 ∧ H r = 0 := by
  have hr0 : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have hA := hm.gauge_invariant_zero h hpos ha0 hH0 hinfa hinfH
  have hk : (kV : ℂ) * (kV : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 hkV)
  have key : ∀ r, rh < r → H r = 0 := by
    refine sturm (P := fun r => r ^ (n + 2) * f n K M r) (Q := fun r => mV n K kV * r ^ n + w ^ 2 * r ^ (n + 2) / f n K M r)
      (u := H) (u' := H') (V := fun r => -(kV : ℂ) * (((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r))
      (fun r hr => mul_pos (pow_pos (hr0 r hr) _) (h.f_pos hr)) (fun r hr => ?_) hm.dH (fun r hr => ?_) (fun r hr => ?_)
      (Or.inr ⟨weight_bound h (n + 2), hHb⟩) hinfH
    · have := h.f_pos hr
      have := hr0 r hr
      show 0 ≤ mV n K kV * r ^ n + w ^ 2 * r ^ (n + 2) / f n K M r
      positivity
    · show -(kV : ℂ) * (((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r) = ((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * H' r
      linear_combination (-(kV : ℂ) * ((r ^ (n + 2) * f n K M r : ℝ) : ℂ)) * (hA r hr).2 + ((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * H' r * hk
    · refine ((hm.div r hr).const_mul (-(kV : ℂ))).congr_deriv ?_
      show _ = ((mV n K kV * r ^ n + w ^ 2 * r ^ (n + 2) / f n K M r : ℝ) : ℂ) * H r
      push_cast
      linear_combination ((kV : ℂ) * I * (w : ℂ) * ((r : ℂ) ^ (n + 2) * (f n K M r : ℂ)⁻¹)) * (hA r hr).1
        + ((mV n K kV : ℂ) * (r : ℂ) ^ n * H r + (w : ℂ) ^ 2 * (r : ℂ) ^ (n + 2) * (f n K M r : ℂ)⁻¹ * H r) * hk
        - ((w : ℂ) ^ 2 * (r : ℂ) ^ (n + 2) * (f n K M r : ℂ)⁻¹ * H r * (kV : ℂ) * (kV : ℂ)⁻¹) * I_sq
  intro r hr
  obtain ⟨h1, h2⟩ := hA r hr
  rw [key r hr, mul_zero, zero_div, add_zero] at h1
  rw [deriv_zero key hr (hm.dH r hr), zero_div, add_zero] at h2
  exact ⟨h1, h2, key r hr⟩

/-- **No mode of vector type with `m_V = 0`** (`V` a Killing field, `V_ij = 0`). Assume that `a → 0` at `r_h`, that `f b → 0` at `r_h` if `w = 0`
(`f b` is the value of a smooth one-form on `f ∂_r`, which vanishes at the centre of the disc), and that `a → 0` at infinity. Then `h = 0`. -/
theorem VectorMode.zero_of_killing (h : Hole n K M rh) (hm : VectorMode n K M rh kV w a a' b H H') (hm0 : mV n K kV = 0)
    (ha0 : Tendsto a (𝓝[>] rh) (𝓝 0)) (hb0 : w = 0 → Tendsto (fun r => (f n K M r : ℂ) * b r) (𝓝[>] rh) (𝓝 0))
    (hinfa : Tendsto a atTop (𝓝 0)) : ∀ r, rh < r → a r = 0 ∧ b r = 0 := by
  have hr0 : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have hmc : (mV n K kV : ℂ) = 0 := by rw [hm0, ofReal_zero]
  by_cases hw : w = 0
  · have key : ∀ r, rh < r → a r = 0 := by
      refine sturm (P := fun r => r ^ (n + 2)) (Q := fun _ => 0) (u := a) (u' := a')
        (V := fun r => ((r ^ (n + 2) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r))
        (fun r hr => pow_pos (hr0 r hr) _) (fun _ _ => le_rfl) hm.da (fun r hr => ?_) (fun r hr => ?_) (Or.inl ha0) hinfa
      · show ((r ^ (n + 2) : ℝ) : ℂ) * (a' r - I * (w : ℂ) * b r) = ((r ^ (n + 2) : ℝ) : ℂ) * a' r
        rw [hw, ofReal_zero]; ring
      · refine (hm.ein_t r hr).congr_deriv ?_
        show _ = ((0 : ℝ) : ℂ) * a r
        rw [hm0, zero_mul, zero_div]; simp
    intro r hr
    refine ⟨key r hr, ?_⟩
    have d1 : ∀ s, rh < s → HasDerivAt (fun r : ℝ => ((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r) 0 s := by
      intro s hs
      refine (hm.div s hs).congr_deriv ?_
      rw [hm0, hw]; simp
    have k3 : Tendsto (fun r : ℝ => ((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r) (𝓝[>] rh) (𝓝 (((rh ^ (n + 2) : ℝ) : ℂ) * 0)) := by
      have d4 : Continuous fun r : ℝ => ((r ^ (n + 2) : ℝ) : ℂ) := by fun_prop
      refine ((d4.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi rh))).mul (hb0 hw)).congr fun s => ?_
      rw [ofReal_mul (s ^ (n + 2)), mul_assoc]
    rw [mul_zero] at k3
    have k4 : Tendsto (fun r : ℝ => ((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r) (𝓝[>] rh)
        (𝓝 (((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact const_Ioi d1 hr hs
    exact (mul_eq_zero.1 (tendsto_nhds_unique k4 k3)).resolve_left
      (ofReal_ne_zero.2 (mul_pos (pow_pos (hr0 r hr) _) (h.f_pos hr)).ne')
  · have hwc : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
    have hF : ∀ r, rh < r → a' r - I * (w : ℂ) * b r = 0 := by
      intro r hr
      have e3 := hm.ein_r r hr
      rw [hmc, zero_mul, zero_mul, neg_eq_zero] at e3
      exact (mul_eq_zero.1 e3).resolve_left
        (mul_ne_zero (mul_ne_zero I_ne_zero hwc) (pow_ne_zero 2 (ofReal_ne_zero.2 (hr0 r hr).ne')))
    have key : ∀ r, rh < r → a r = 0 := by
      refine sturm (P := fun r => r ^ (n + 2) * f n K M r) (Q := fun r => w ^ 2 * r ^ (n + 2) / f n K M r)
        (u := a) (u' := a') (V := fun r => I * (w : ℂ) * (((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r))
        (fun r hr => mul_pos (pow_pos (hr0 r hr) _) (h.f_pos hr)) (fun r hr => ?_) hm.da (fun r hr => ?_) (fun r hr => ?_)
        (Or.inl ha0) hinfa
      · have := h.f_pos hr
        have := hr0 r hr
        show 0 ≤ w ^ 2 * r ^ (n + 2) / f n K M r
        positivity
      · show I * (w : ℂ) * (((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * b r) = ((r ^ (n + 2) * f n K M r : ℝ) : ℂ) * a' r
        linear_combination (-((r ^ (n + 2) * f n K M r : ℝ) : ℂ)) * hF r hr
      · refine ((hm.div r hr).const_mul (I * (w : ℂ))).congr_deriv ?_
        show _ = ((w ^ 2 * r ^ (n + 2) / f n K M r : ℝ) : ℂ) * a r
        push_cast
        linear_combination (-(I * (w : ℂ) * (r : ℂ) ^ n * H r * (kV : ℂ)⁻¹)) * hmc
          - ((w : ℂ) ^ 2 * (r : ℂ) ^ (n + 2) * (f n K M r : ℂ)⁻¹ * a r) * I_sq
    intro r hr
    refine ⟨key r hr, ?_⟩
    have h1 := hF r hr
    rw [deriv_zero key hr (hm.da r hr), zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero I_ne_zero hwc)

/-- **No mode of vector type.** For every `n ≥ 2`, every `K`, every mass with a simple horizon and every real `w`: a perturbation of vector type that satisfies
the linearised Einstein equations and `div h = 0`, is regular at `r = r_h` and tends to zero at infinity vanishes (`a = b = 0`, and `H = 0` unless `V` is a Killing
field, when `V_ij = 0`). Regular at `r_h` means: `a → 0`, `H` is bounded, `H → 0` if `w ≠ 0`, and `f b → 0` if `w = 0`.
That `m_V ≥ 0`, and that `k_V ≠ 0` for `m_V ≠ 0`, is true for every `V` on a closed manifold (Section 6 of the paper); it is a hypothesis here. -/
theorem no_vector_mode (h : Hole n K M rh) (hm : VectorMode n K M rh kV w a a' b H H') (hm0 : 0 ≤ mV n K kV) (hkV : mV n K kV ≠ 0 → kV ≠ 0)
    (ha0 : Tendsto a (𝓝[>] rh) (𝓝 0)) (hHb : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖H r‖ ≤ B) (hH0 : w ≠ 0 → Tendsto H (𝓝[>] rh) (𝓝 0))
    (hb0 : w = 0 → Tendsto (fun r => (f n K M r : ℂ) * b r) (𝓝[>] rh) (𝓝 0))
    (hinfa : Tendsto a atTop (𝓝 0)) (hinfH : Tendsto H atTop (𝓝 0)) :
    ∀ r, rh < r → a r = 0 ∧ b r = 0 ∧ (mV n K kV ≠ 0 → H r = 0) := by
  intro r hr
  rcases hm0.eq_or_lt with h1 | h1
  · obtain ⟨h2, h3⟩ := hm.zero_of_killing h h1.symm ha0 hb0 hinfa r hr
    exact ⟨h2, h3, fun h4 => absurd h1.symm h4⟩
  · obtain ⟨h2, h3, h4⟩ := hm.zero_of_pos h (hkV h1.ne') h1 ha0 hHb hH0 hinfa hinfH r hr
    exact ⟨h2, h3, fun _ => h4⟩

/-- A test of the condition at `r_h`: for a Killing field `V` the static perturbation `h_ti = r² r^(-n-1) V_i` (the first order of a slow rotation) satisfies all equations
and tends to zero at infinity. It is not zero, and `a` does not tend to zero at `r_h`. -/
theorem rotation_mode (h : Hole n K M rh) (hm0 : mV n K kV = 0) :
    VectorMode n K M rh kV 0 (fun r => (((r ^ (n + 1))⁻¹ : ℝ) : ℂ)) (fun r => ((-(((n : ℝ) + 1) * (r ^ (n + 2))⁻¹) : ℝ) : ℂ))
      (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  da := by
    intro r hr
    have hr0 := (h.rh_pos.trans hr).ne'
    refine HasDerivAt.congr_deriv (f := fun r : ℝ => (((r ^ (n + 1))⁻¹ : ℝ) : ℂ))
      ((hasDerivAt_pow' (n + 1) hr0).fun_inv (pow_ne_zero _ hr0)).ofReal_comp ?_
    have h1 : r ^ (n + 2) = r ^ (n + 1) * r := by ring
    show _ = ((-(((n : ℝ) + 1) * (r ^ (n + 2))⁻¹) : ℝ) : ℂ)
    congr 1
    rw [h1]
    push_cast
    field_simp
  dH := fun r _ => hasDerivAt_const r 0
  ein_t := by
    intro r hr
    have h1 : (fun s : ℝ => ((s ^ (n + 2) : ℝ) : ℂ) * (((-(((n : ℝ) + 1) * (s ^ (n + 2))⁻¹) : ℝ) : ℂ) - I * ((0 : ℝ) : ℂ) * 0)) =ᶠ[𝓝 r]
        fun _ => ((-((n : ℝ) + 1) : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hs1 : (s : ℂ) ^ (n + 2) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (h.rh_pos.trans hs).ne')
      push_cast
      linear_combination (-((n : ℂ) + 1)) * mul_inv_cancel₀ hs1
    refine ((hasDerivAt_const r _).congr_of_eventuallyEq h1).congr_deriv ?_
    rw [hm0]; simp
  ein_r := by intro r _; rw [hm0]; simp
  div := by
    intro r _
    have h1 := hasDerivAt_const r (0 : ℂ)
    simpa using h1

end Kottler
