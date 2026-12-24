import KTSturm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The modes of tensor type

`h_ij = 2 r² ψ T_ij`, times `e^{iwt}`, with a transverse traceless tensor `T` on the horizon, `Δ_L T = λ_L T`. The equation is
`(rⁿ f ψ')' = (w² rⁿ/f + (λ_L - 2(n-1)K) r^(n-2)) ψ`. `no_tensor_mode`: under the bound (T1) of the paper on `λ_L` there is no regular solution with
`r^((n-1)/2) ψ → 0` at infinity. For `K = 1` and `K = 0` the substitution `ψ = r^(-(n-1)/2) χ` of the paper is used.
-/

open Set Filter Complex
open scoped Topology

namespace Kottler

/-- `h_ij = 2 r² ψ T_ij` (times `e^{iwt}`) satisfies the linearised Einstein equations. -/
structure TensorMode (n : ℕ) (K M rh lam w : ℝ) (ψ ψ' : ℝ → ℂ) : Prop where
  du : ∀ r, rh < r → HasDerivAt ψ (ψ' r) r
  eq : ∀ r, rh < r → HasDerivAt (fun r : ℝ => ((r ^ n * f n K M r : ℝ) : ℂ) * ψ' r)
    (((w ^ 2 * r ^ n / f n K M r + (lam - 2 * ((n : ℝ) - 1) * K) * r ^ (n - 2) : ℝ) : ℂ) * ψ r) r

variable {n : ℕ} {K M rh lam w : ℝ} {ψ ψ' : ℝ → ℂ}

theorem Hole.x_nonneg (h : Hole n K M rh) (hK : 0 ≤ K) {r : ℝ} (hr : rh < r) : 0 ≤ x n M r := by
  rw [h.x_eq hr]
  exact mul_nonneg (by positivity) (h.Y_mem hr).1.le

/-- Powers: with `S = r^((n-1)/2)` one has `S² r = rⁿ` and `S² = r^(n-2) r`. -/
theorem half_pow (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ n = (r ^ (((n : ℝ) - 1) / 2)) ^ 2 * r ∧ r ^ (n - 2) * r = (r ^ (((n : ℝ) - 1) / 2)) ^ 2 := by
  have h1 : r ^ n = (r ^ (((n : ℝ) - 1) / 2)) ^ 2 * r := by
    rw [← Real.rpow_natCast (r ^ (((n : ℝ) - 1) / 2)) 2, ← Real.rpow_mul hr.le, ← Real.rpow_add_one hr.ne', ← Real.rpow_natCast r n]
    congr 1; push_cast; ring
  refine ⟨h1, ?_⟩
  have h2 := (pow_split hn r).2
  have h3 : r ^ (n - 2) * r * r = (r ^ (((n : ℝ) - 1) / 2)) ^ 2 * r := by rw [← h1, h2]; ring
  exact mul_right_cancel₀ hr.ne' h3

/-- The case `K ≥ 0`, by the substitution `χ = r^((n-1)/2) ψ`. -/
theorem TensorMode.zero_of_hardy (h : Hole n K M rh) (hK : 0 ≤ K) (hT : 0 ≤ lam - 2 * ((n : ℝ) - 1) * K + (((n : ℝ) - 1) / 2) ^ 2 * K)
    (hm : TensorMode n K M rh lam w ψ ψ') (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖ψ r‖ ≤ B)
    (hinf : Tendsto (fun r : ℝ => ((r ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ψ r) atTop (𝓝 0)) : ∀ r, rh < r → ψ r = 0 := by
  have hr0 : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have hn := h.n_ge
  obtain ⟨s, hs⟩ : ∃ s, s = ((n : ℝ) - 1) / 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  rw [← hs] at hinf hT
  have hS : ∀ r, rh < r → 0 < r ^ s := fun r hr => Real.rpow_pos_of_pos (hr0 r hr) s
  have dS : ∀ r, 0 < r → HasDerivAt (fun r : ℝ => r ^ s) (s * r ^ s / r) r := by
    intro r hr
    refine (Real.hasDerivAt_rpow_const (p := s) (Or.inl hr.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hr.ne', mul_div_assoc]
  have key : ∀ r, rh < r → ((r ^ s : ℝ) : ℂ) * ψ r = 0 := by
    refine sturm (P := fun r => r ^ 1 * f n K M r)
      (Q := fun r => (lam - 2 * ((n : ℝ) - 1) * K + s ^ 2 * K + s * (s + 2) * r ^ 2 + s ^ 2 * x n M r) / r + w ^ 2 * r / f n K M r)
      (u := fun r => ((r ^ s : ℝ) : ℂ) * ψ r) (u' := fun r => ((s * r ^ s / r : ℝ) : ℂ) * ψ r + ((r ^ s : ℝ) : ℂ) * ψ' r)
      (V := fun r => ((s * r ^ s * f n K M r : ℝ) : ℂ) * ψ r + (((r ^ s)⁻¹ : ℝ) : ℂ) * (((r ^ n * f n K M r : ℝ) : ℂ) * ψ' r))
      ?_ ?_ ?_ ?_ ?_ (Or.inr ⟨?_, ?_⟩) hinf
    · intro r hr
      exact mul_pos (pow_pos (hr0 r hr) _) (h.f_pos hr)
    · intro r hr
      have h1 := hr0 r hr
      have h2 := h.f_pos hr
      have h3 := h.x_nonneg hK hr
      have h4 : 0 ≤ s * (s + 2) * r ^ 2 := by positivity
      have h5 : 0 ≤ s ^ 2 * x n M r := by positivity
      exact add_nonneg (div_nonneg (by linarith) h1.le) (by positivity)
    · intro r hr
      exact ((dS r (hr0 r hr)).ofReal_comp).fun_mul (hm.du r hr)
    · intro r hr
      have h1 := (hr0 r hr).ne'
      have h2 := (hS r hr).ne'
      have e1 : s * r ^ s * f n K M r = r ^ 1 * f n K M r * (s * r ^ s / r) := by field_simp
      have e2 : (r ^ s)⁻¹ * (r ^ n * f n K M r) = r ^ 1 * f n K M r * r ^ s := by
        have := (half_pow h.two_le (hr0 r hr)).1
        rw [← hs] at this
        rw [this]; field_simp
      have e3 := congrArg (fun s : ℝ => (s : ℂ)) e1
      have e4 := congrArg (fun s : ℝ => (s : ℂ)) e2
      push_cast at e3 e4 ⊢
      linear_combination ψ r * e3 + ψ' r * e4
    · intro r hr
      have h1 := (hr0 r hr).ne'
      have h2 := (hS r hr).ne'
      have hf := (h.f_pos hr).ne'
      refine ((((dS r (hr0 r hr)).const_mul s).fun_mul (hasDerivAt_f' h.two_le K M h1)).ofReal_comp.fun_mul (hm.du r hr)).fun_add
        ((((dS r (hr0 r hr)).fun_inv h2).ofReal_comp).fun_mul (hm.eq r hr)) |>.congr_deriv ?_
      obtain ⟨p1, p2⟩ := half_pow h.two_le (hr0 r hr)
      rw [← hs] at p1 p2
      have e1 : -(s * r ^ s / r) / (r ^ s) ^ 2 * (r ^ n * f n K M r) = -(s * r ^ s * f n K M r) := by
        rw [p1]; field_simp
      have q1 : r * r⁻¹ = 1 := mul_inv_cancel₀ h1
      have q2 : (r ^ s)⁻¹ * r ^ s = 1 := inv_mul_cancel₀ h2
      have q3 : f n K M r = r ^ 2 + K - x n M r := f_eq n K M r
      have q4 : fd n M r = 2 * r + 2 * s * x n M r * r⁻¹ := by rw [fd, hs]; ring
      have q5 : r ^ (n - 2) = (r ^ s) ^ 2 * r⁻¹ := by rw [← p2, mul_assoc, q1, mul_one]
      have e2 : s * (s * r ^ s / r) * f n K M r + s * r ^ s * fd n M r
          + (r ^ s)⁻¹ * (w ^ 2 * r ^ n / f n K M r + (lam - 2 * ((n : ℝ) - 1) * K) * r ^ (n - 2))
          = ((lam - 2 * ((n : ℝ) - 1) * K + s ^ 2 * K + s * (s + 2) * r ^ 2 + s ^ 2 * x n M r) / r + w ^ 2 * r / f n K M r) * r ^ s := by
        linear_combination s ^ 2 * r ^ s * r⁻¹ * q3 + s * r ^ s * q4 + (r ^ s)⁻¹ * w ^ 2 * (f n K M r)⁻¹ * p1
          + (r ^ s)⁻¹ * (lam - 2 * ((n : ℝ) - 1) * K) * q5
          + (w ^ 2 * (f n K M r)⁻¹ * r ^ s * r + (lam - 2 * ((n : ℝ) - 1) * K) * r ^ s * r⁻¹) * q2
          + (s ^ 2 * r ^ s * r - s * (s + 2) * r ^ s * r) * q1
      have e3 := congrArg (fun s : ℝ => (s : ℂ)) e1
      have e4 := congrArg (fun s : ℝ => (s : ℂ)) e2
      push_cast at e3 e4 ⊢
      linear_combination ψ' r * e3 + ψ r * e4
    · refine linear_bound ((hasDerivAt_pow' 1 h.rh_pos.ne').fun_mul (hasDerivAt_f' h.two_le K M h.rh_pos.ne')) ?_
      show rh ^ 1 * f n K M rh = 0
      rw [h.zero, mul_zero]
    · obtain ⟨B, hB⟩ := hreg
      have hc := (dS rh h.rh_pos).continuousAt.tendsto.abs.mono_left (nhdsWithin_le_nhds (s := Ioi rh))
      have hc' := hc.eventually (ge_mem_nhds (lt_add_one |rh ^ s|))
      refine ⟨(|rh ^ s| + 1) * B, ?_⟩
      filter_upwards [hB, hc'] with r h1 h2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  exact fun r hr => (mul_eq_zero.1 (key r hr)).resolve_left (ofReal_ne_zero.2 (hS r hr).ne')

/-- The case `λ_L ≥ 2(n-1)K`, without substitution. -/
theorem TensorMode.zero_of_nonneg (h : Hole n K M rh) (hT : 0 ≤ lam - 2 * ((n : ℝ) - 1) * K)
    (hm : TensorMode n K M rh lam w ψ ψ') (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖ψ r‖ ≤ B) (hinf : Tendsto ψ atTop (𝓝 0)) :
    ∀ r, rh < r → ψ r = 0 := by
  refine sturm (P := fun r => r ^ n * f n K M r) (Q := fun r => w ^ 2 * r ^ n / f n K M r + (lam - 2 * ((n : ℝ) - 1) * K) * r ^ (n - 2))
    (V := fun r => ((r ^ n * f n K M r : ℝ) : ℂ) * ψ' r)
    (fun r hr => mul_pos (pow_pos (h.rh_pos.trans hr) _) (h.f_pos hr)) (fun r hr => ?_) hm.du (fun r hr => rfl) hm.eq (Or.inr ⟨?_, hreg⟩) hinf
  · have h1 : 0 < r := h.rh_pos.trans hr
    have h2 := h.f_pos hr
    exact add_nonneg (by positivity) (mul_nonneg hT (by positivity))
  · refine linear_bound ((hasDerivAt_pow' n h.rh_pos.ne').fun_mul (hasDerivAt_f' h.two_le K M h.rh_pos.ne')) ?_
    show rh ^ n * f n K M rh = 0
    rw [h.zero, mul_zero]

/-- **No mode of tensor type under the bound (T1)**: `λ_L ≥ (n-1)(9-n)/4` for `K = 1`, `λ_L ≥ 0` for `K = 0`, `λ_L ≥ -2(n-1)` for `K = -1`. Here `ψ` is
bounded near `r_h` (every `h` smooth at `r_h` has this property) and `r^((n-1)/2) ψ → 0` at infinity (true for `h` in `L²`, by the decay lemma of the paper). -/
theorem no_tensor_mode (h : Hole n K M rh) (h1 : K = 1 → ((n : ℝ) - 1) * (9 - n) / 4 ≤ lam) (h2 : K = 0 → 0 ≤ lam)
    (h3 : K = -1 → -2 * ((n : ℝ) - 1) ≤ lam) (hm : TensorMode n K M rh lam w ψ ψ') (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖ψ r‖ ≤ B)
    (hinf : Tendsto (fun r : ℝ => ((r ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ψ r) atTop (𝓝 0)) : ∀ r, rh < r → ψ r = 0 := by
  have hn := h.n_ge
  rcases h.curv with hK | hK | hK
  · refine hm.zero_of_hardy h (by rw [hK]; exact zero_le_one) ?_ hreg hinf
    have := h1 hK
    rw [hK]; nlinarith
  · refine hm.zero_of_hardy h hK.ge ?_ hreg hinf
    have := h2 hK
    rw [hK]; linarith
  · refine hm.zero_of_nonneg h ?_ hreg ?_
    · have := h3 hK
      rw [hK]; linarith
    · refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 hinf)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4 : 1 ≤ r ^ (((n : ℝ) - 1) / 2) := Real.one_le_rpow hr (by linarith)
      exact le_mul_of_one_le_left (norm_nonneg _) (h4.trans (le_abs_self _))

end Kottler
