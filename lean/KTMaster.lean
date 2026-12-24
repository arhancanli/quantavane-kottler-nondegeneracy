import KTMain
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The master equation with the printed potential

`VS` is the potential of the scalar type, eq. (3.6), (3.7) of Kodama and Ishibashi (hep-th/0305147), for `λ = -1` in
their notation, that is `Λ = -n(n+1)/2`. If `Φ` solves `f (f Φ')' = (VS + w²) Φ`, then `u = h₀ Φ`, `h₀ = r^(n/2-1) H`, solves the radial equation
(`MasterSolution.radial`), and the theorem for `u` gives the theorem for `Φ` (`no_master_mode`).
-/

open Set Filter
open scoped Topology

namespace Kottler

/-- The potential of the master equation for the scalar type, with `x = 2M/r^(n-1)`, `m = k² - nK` and `y = -r²`. -/
noncomputable def VS (n : ℕ) (K M k2 r : ℝ) : ℝ :=
  f n K M r / (16 * r ^ 2 * H n K M k2 r ^ 2) *
    (n ^ 4 * (n + 1) ^ 2 * x n M r ^ 3
      + n * (n + 1) * (4 * (2 * n ^ 2 - 3 * n + 4) * (k2 - n * K) + n * (n - 2) * (n - 4) * (n + 1) * K) * x n M r ^ 2
      - 12 * n * ((n - 4) * (k2 - n * K) + n * (n + 1) * (n - 2) * K) * (k2 - n * K) * x n M r
      + 16 * (k2 - n * K) ^ 3 + 4 * K * n * (n + 2) * (k2 - n * K) ^ 2
      - (n ^ 3 * (n + 2) * (n + 1) ^ 2 * x n M r ^ 2 - 12 * n ^ 2 * (n + 1) * (n - 2) * (k2 - n * K) * x n M r
          + 4 * (n - 2) * (n - 4) * (k2 - n * K) ^ 2) * (-r ^ 2))

/-- `(Φ, Φ')` solves the master equation `f (f Φ')' = (VS + w²) Φ`, that is `-d²Φ/dr_*² + VS Φ = -w² Φ`. -/
structure MasterSolution (n : ℕ) (K M rh k2 w : ℝ) (Φ Φ' : ℝ → ℂ) : Prop where
  du : ∀ r, rh < r → HasDerivAt Φ (Φ' r) r
  eq : ∀ r, rh < r → HasDerivAt (fun r => (f n K M r : ℂ) * Φ' r) ((((VS n K M k2 r + w ^ 2) / f n K M r : ℝ) : ℂ) * Φ r) r

/-- `h₀ = r^(n/2-1) H`. -/
noncomputable def h0 (n : ℕ) (K M k2 r : ℝ) : ℝ := r ^ ((n : ℝ) / 2 - 1) * H n K M k2 r

/-- `h₀'/h₀`. -/
noncomputable def sg (n : ℕ) (K M k2 r : ℝ) : ℝ :=
  ((n : ℝ) / 2 - 1) / r - n * (n + 1) / 2 * (n - 1) * x n M r / (r * H n K M k2 r)

variable {n : ℕ} {K M rh k2 w : ℝ}

theorem h0_sq (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) : h0 n K M k2 r ^ 2 = r ^ (n - 2) * H n K M k2 r ^ 2 := by
  rw [h0, mul_pow, ← Real.rpow_natCast (r ^ ((n : ℝ) / 2 - 1)) 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (n - 2)]
  congr 2
  rw [Nat.cast_sub hn]; push_cast; ring

theorem h0_ne (hr : 0 < rh) {r : ℝ} (h1 : rh ≤ r) (hH : H n K M k2 r ≠ 0) : h0 n K M k2 r ≠ 0 :=
  mul_ne_zero (Real.rpow_pos_of_pos (hr.trans_le h1) _).ne' hH

theorem hasDerivAt_h0 (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hH : H n K M k2 r ≠ 0) :
    HasDerivAt (h0 n K M k2) (h0 n K M k2 r * sg n K M k2 r) r := by
  have h1 := (Real.hasDerivAt_rpow_const (p := (n : ℝ) / 2 - 1) (Or.inl hr.ne')).mul (hasDerivAt_H hn K M k2 hr.ne')
  refine HasDerivAt.congr_deriv (f := h0 n K M k2) h1 ?_
  rw [Real.rpow_sub_one hr.ne', h0, sg]
  have := (Real.rpow_pos_of_pos hr ((n : ℝ) / 2 - 1)).ne'
  field_simp
  ring

/-- The identity between the two forms of the equation: `VS + f S' - S² = f h₀² q` with `S = f h₀'/h₀`. -/
theorem hasDerivAt_fsg (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hf : f n K M r ≠ 0) (hH : H n K M k2 r ≠ 0) :
    HasDerivAt (fun r => f n K M r * sg n K M k2 r)
      (q n K M k2 r * (r ^ (n - 2) * H n K M k2 r ^ 2) - VS n K M k2 r / f n K M r + f n K M r * sg n K M k2 r ^ 2) r := by
  have hr0 := hr.ne'
  have h1 : HasDerivAt (sg n K M k2) (-((n : ℝ) / 2 - 1) / r ^ 2 - n * (n + 1) / 2 * (n - 1)
      * ((-((n : ℝ) - 1) * x n M r / r) * (r * H n K M k2 r)
        - x n M r * (1 * H n K M k2 r + r * -(n * (n + 1) / 2 * (((n : ℝ) - 1) * x n M r / r)))) / (r * H n K M k2 r) ^ 2) r := by
    have h2 := ((hasDerivAt_inv hr0).const_mul ((n : ℝ) / 2 - 1)).sub
      (((hasDerivAt_x hn M hr0).const_mul ((n : ℝ) * (n + 1) / 2 * (n - 1))).div
        ((hasDerivAt_id r).mul (hasDerivAt_H hn K M k2 hr0)) (mul_ne_zero hr0 hH))
    refine HasDerivAt.congr_deriv (f := sg n K M k2) h2 ?_
    simp only [id, Pi.mul_apply]
    ring
  refine ((hasDerivAt_f hn K M hr0).fun_mul h1).congr_deriv ?_
  obtain ⟨_, e2⟩ := pow_split hn r
  have hP : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr0
  have hx : 2 * M / r ^ (n - 1) = x n M r := rfl
  simp only [VS, q, sg, hx]
  rw [e2]
  obtain ⟨X, hX⟩ : ∃ X, X = x n M r := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = H n K M k2 r := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = r ^ (n - 2) := ⟨_, rfl⟩
  have hk : k2 = h + n * K - n * (n + 1) / 2 * X := by rw [hh, hX, H_eq]; ring
  have hF : f n K M r = r ^ 2 + K - X := by rw [hX, f_eq]
  rw [hF] at hf ⊢
  rw [← hh] at hH ⊢
  rw [← hPd] at hP ⊢
  rw [← hX, hk]
  field_simp
  ring

/-- `u = h₀ Φ` solves the radial equation. -/
theorem MasterSolution.radial (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) {Φ Φ' : ℝ → ℂ}
    (hΦ : MasterSolution n K M rh k2 w Φ Φ') : RadialSolutionC n K M rh k2 w (fun r => (h0 n K M k2 r : ℂ) * Φ r)
      (fun r => (h0 n K M k2 r : ℂ) * ((sg n K M k2 r : ℂ) * Φ r + Φ' r)) := by
  have hpos : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  have hHn : ∀ r, rh < r → H n K M k2 r ≠ 0 := fun r hr => (h.H_pos hk hk' hr.le).ne'
  have hh0 : ∀ r, rh < r → h0 n K M k2 r ≠ 0 := fun r hr => h0_ne h.rh_pos hr.le (hHn r hr)
  constructor
  · intro r hr
    refine (((hasDerivAt_h0 h.two_le (hpos r hr) (hHn r hr)).ofReal_comp).fun_mul (hΦ.du r hr)).congr_deriv ?_
    push_cast; ring
  · intro r hr
    have hf := (h.f_pos hr).ne'
    have hr0 := hpos r hr
    have hhr := hh0 r hr
    have hhr' : (h0 n K M k2 r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hhr
    -- `p u' = (f sg Φ + f Φ') / h₀`
    have e : (fun r => (p n K M k2 r : ℂ) * ((h0 n K M k2 r : ℂ) * ((sg n K M k2 r : ℂ) * Φ r + Φ' r))) =ᶠ[𝓝 r]
        fun r => (((f n K M r * sg n K M k2 r : ℝ) : ℂ) * Φ r + (f n K M r : ℂ) * Φ' r) * (((h0 n K M k2 r)⁻¹ : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hs' : rh < s := hs
      have h1 : (h0 n K M k2 s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hh0 s hs')
      have h2 : p n K M k2 s = f n K M s / h0 n K M k2 s ^ 2 := by rw [h0_sq h.two_le (hpos s hs'), p]
      rw [h2]; push_cast; field_simp
    have h1 := (hasDerivAt_fsg h.two_le hr0 hf (hHn r hr)).ofReal_comp
    have h2 := ((hasDerivAt_h0 h.two_le hr0 (hHn r hr)).fun_inv hhr).ofReal_comp
    have h3 := ((h1.fun_mul (hΦ.du r hr)).fun_add (hΦ.eq r hr)).fun_mul h2
    refine (h3.congr_of_eventuallyEq e).congr_deriv ?_
    have h4 : Q n K M k2 w r = q n K M k2 r + w ^ 2 / (f n K M r * h0 n K M k2 r ^ 2) := by
      rw [Q, h0_sq h.two_le hr0]
    rw [h4, ← h0_sq h.two_le hr0]
    have hf' : (f n K M r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hf
    push_cast
    field_simp
    ring

/-- **No mode, for the master variable.** A solution `Φ` of the master equation with the printed potential that is bounded
near the horizon and satisfies `(f/h₀²) (h₀ Φ)' → 0` at infinity vanishes. For `n ≥ 5` the condition at infinity is square
integrability with respect to `dr/f`, for `n = 2` it is a Robin condition; this translation is not formalised. -/
theorem no_master_mode (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) {Φ Φ' : ℝ → ℂ}
    (hΦ : MasterSolution n K M rh k2 w Φ Φ') (hreg : ∃ B, ∀ᶠ r in 𝓝[>] rh, ‖Φ r‖ ≤ B)
    (hb : Tendsto (fun r => (p n K M k2 r : ℂ) * deriv (fun r => (h0 n K M k2 r : ℂ) * Φ r) r) atTop (𝓝 0)) :
    ∀ r, rh < r → Φ r = 0 := by
  have hu := hΦ.radial h hk hk'
  have hH := (h.H_pos hk hk' le_rfl).ne'
  obtain ⟨B, hB⟩ := hreg
  have hc := (hasDerivAt_h0 (n := n) h.two_le h.rh_pos hH).continuousAt.tendsto.abs.mono_left
    (nhdsWithin_le_nhds (s := Ioi rh))
  have hc' := hc.eventually (ge_mem_nhds (lt_add_one |h0 n K M k2 rh|))
  have key := no_mode h hk hk' hu ⟨(|h0 n K M k2 rh| + 1) * B, ?_⟩ ?_
  · intro r hr
    have h1 := key r hr
    have h2 : (h0 n K M k2 r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (h0_ne h.rh_pos hr.le (h.H_pos hk hk' hr.le).ne')
    exact (mul_eq_zero.1 h1).resolve_left h2
  · filter_upwards [hB, hc'] with r h1 h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  · refine hb.congr' ?_
    filter_upwards [eventually_gt_atTop rh] with r hr
    rw [(hu.du r hr).deriv]

/-- A test of the hypotheses: `n = 2`, `K = 0`, `M = 1/2` has the horizon `r_h = 1`. -/
theorem planar_hole : Hole 2 0 (1 / 2) 1 where
  two_le := le_rfl
  curv := Or.inr (Or.inl rfl)
  rh_pos := one_pos
  zero := by norm_num [f]
  simple := by
    rw [(hasDerivAt_f le_rfl 0 (1 / 2) one_ne_zero).deriv]
    norm_num [x]

/-- A test with negative mass: `n = 2`, `K = -1`, `r_h² = 9/16`, `2M = r_h (r_h² - 1) < 0`. -/
theorem negative_mass_hole : Hole 2 (-1) (-(21 / 128)) (3 / 4) where
  two_le := le_rfl
  curv := Or.inr (Or.inr rfl)
  rh_pos := by norm_num
  zero := by norm_num [f]
  simple := by
    rw [(hasDerivAt_f le_rfl (-1) (-(21 / 128)) (by norm_num)).deriv]
    norm_num [x]

end Kottler
