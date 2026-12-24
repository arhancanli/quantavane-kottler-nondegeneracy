import KTBasic

/-!
# The deformed potential is positive

`C` is the deformed potential for the deformation function `α = A / (K + r²)`. For every mass with a simple horizon and
every `k² > max(nK, 0)` there is a constant `A ≥ 0` with `C > 0` for all `r > r_h` (`exists_deformation`).
-/

open Set Filter

namespace Kottler

/-- The deformation function `α = A / (K + r²)`. -/
noncomputable def al (K A r : ℝ) : ℝ := A / (K + r ^ 2)

/-- The deformed potential; `r α' = -2 α r² / (K + r²)` and `z = m / H`. -/
noncomputable def C (n : ℕ) (K M k2 A r : ℝ) : ℝ :=
  k2 / n * (2 * (n - 1) * ((k2 - n * K) / H n K M k2 r) - (n - 2)) + al K A r * ((n + 1) * x n M r - 2 * K)
    + f n K M r * (al K A r * (n + 1 - 2 * (n - 1) * ((k2 - n * K) / H n K M k2 r))
      + -2 * al K A r * r ^ 2 / (K + r ^ 2) - al K A r ^ 2)

/-! ### The bracket for `K = -1`, `t > 1`, in three cases -/

theorem bracket_small {N t g w R μ : ℝ} (hN : 1 ≤ N) (ht : 1 < t) (hg : 0 < g) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) (hR : 1 ≤ R)
    (hμ : μ = t ^ 2 + N * t + (N + 1) * g) :
    0 < μ * (t * w * R + 2 * (N + 1) * (1 - w)) + (N + 1) * (N + 2) / 2 * t * w - N * (N + 2) * (t - 1) := by
  have ht0 : 0 < t := by linarith
  have hN0 : 0 < N := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : t ^ 2 + N * t ≤ μ := by
    have : 0 < (N + 1) * g := by positivity
    linarith
  have hμ0 : 0 < μ := by have : 0 < t ^ 2 + N * t := by positivity
                         linarith
  have h2 : N + 1 ≤ t * w * R + 2 * (N + 1) * (1 - w) := by
    have h3 : 0 ≤ t * w * R := by positivity
    have h4 : (N + 1) * 1 ≤ (N + 1) * (2 * (1 - w)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h5 : (t ^ 2 + N * t) * (N + 1) ≤ μ * (t * w * R + 2 * (N + 1) * (1 - w)) :=
    mul_le_mul h1 h2 (by linarith) hμ0.le
  have h6 : 0 ≤ (N + 1) * (N + 2) / 2 * t * w := by positivity
  have h7 : (t ^ 2 + N * t) * (N + 1) - N * (N + 2) * (t - 1) = N * (t * (t - 1)) + t ^ 2 + N * (N + 2) := by ring
  have h8 : 0 < N * (t * (t - 1)) + t ^ 2 + N * (N + 2) := by
    have : 0 < t - 1 := by linarith
    positivity
  linarith

theorem bracket_one {t g w R μ : ℝ} (ht : 1 < t) (hg : 0 < g) (hw0 : 0 ≤ w) (hw1 : w < 1) (hR : 1 ≤ R)
    (hμ : μ = t ^ 2 + t + 2 * g) : 0 < μ * (t * w * R + 4 * (1 - w)) + 3 * t * w - 3 * (t - 1) := by
  have ht0 : 0 < t := by linarith
  have h1w : 0 < 1 - w := by linarith
  have h1 : t ^ 2 + t ≤ μ := by linarith
  have hμ0 : 0 < μ := by have : 0 < t ^ 2 + t := by positivity
                         linarith
  have h2 : t * w + 4 * (1 - w) ≤ t * w * R + 4 * (1 - w) := by
    have := le_mul_of_one_le_right (by positivity : 0 ≤ t * w) hR
    linarith
  have h3 : (t ^ 2 + t) * (t * w + 4 * (1 - w)) ≤ μ * (t * w * R + 4 * (1 - w)) := mul_le_mul h1 h2 (by positivity) hμ0.le
  have h4 : (t ^ 2 + t) * (t * w + 4 * (1 - w)) + 3 * t * w - 3 * (t - 1)
      = (1 - w) * (4 * t ^ 2 + t + 3) + w * (t ^ 3 + t ^ 2 + 3) := by ring
  have h5 : 0 < (1 - w) * (4 * t ^ 2 + t + 3) + w * (t ^ 3 + t ^ 2 + 3) := by positivity
  linarith

theorem bracket_big {N t g w R μ : ℝ} (hN : 2 ≤ N) (ht : 1 < t) (hg : 0 < g) (hw : 1 / 2 ≤ w) (hw1 : w < 1)
    (hR : 1 + N / 2 * (w / ((1 - w) * (1 + g))) ≤ R) (hμ : μ = t ^ 2 + N * t + (N + 1) * g) :
    0 < μ * (t * w * R + 2 * (N + 1) * (1 - w)) + (N + 1) * (N + 2) / 2 * t * w - N * (N + 2) * (t - 1) := by
  have hw0 : 0 < w := by linarith
  have h1w : 0 < 1 - w := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hN0 : 0 < N := by linarith
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = t * w * (N / 2 * (w / ((1 - w) * (1 + g)))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (N + 1) * (1 - w) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hab : 4 * a * b * (1 + g) = 4 * t * N * (N + 1) * w ^ 2 := by rw [ha, hb]; field_simp
  obtain ⟨P, hP⟩ : ∃ P, P = t * w * R + b := ⟨_, rfl⟩
  have h1 : a + b ≤ P := by
    have h2 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ t * w)
    have h3 : 0 < t * w := by positivity
    rw [hP, ha]; linarith
  have hP0 : 0 < P := by linarith
  have h2 : 4 * a * b ≤ P ^ 2 := by
    have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ a + b) h1 2
    have h4 : 4 * a * b ≤ (a + b) ^ 2 := by linarith [sq_nonneg (a - b), (by ring : (a + b) ^ 2 = (a - b) ^ 2 + 4 * a * b)]
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + g := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; linarith
  have h3 : N * (t - 1 + v) ≤ μ := by
    have : μ - N * (t - 1 + v) = t ^ 2 + g := by rw [hμ, hv]; ring
    have : 0 < t ^ 2 + g := by positivity
    linarith
  have h4 : 4 * N ^ 2 * (t - 1) * v ≤ μ ^ 2 := by
    have h5 := pow_le_pow_left₀ (by positivity : 0 ≤ N * (t - 1 + v)) h3 2
    have h6 : (N * (t - 1 + v)) ^ 2 = 4 * N ^ 2 * (t - 1) * v + (N * (t - 1 - v)) ^ 2 := by ring
    have := sq_nonneg (N * (t - 1 - v))
    linarith
  have h5 : 4 * N ^ 2 * (t - 1) * v * (4 * a * b) ≤ μ ^ 2 * P ^ 2 := mul_le_mul h4 h2 (by positivity) (sq_nonneg _)
  have h6 : 4 * N ^ 2 * (t - 1) * v * (4 * a * b) = 16 * N ^ 3 * (t - 1) * w ^ 2 * ((N + 1) * t) := by
    rw [hv]; linear_combination 4 * N ^ 2 * (t - 1) * hab
  have h7 : 16 * N ^ 3 * (t - 1) * w ^ 2 * (N * (t - 1)) ≤ 16 * N ^ 3 * (t - 1) * w ^ 2 * ((N + 1) * t) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (by linarith) (by linarith) ht1.le (by linarith)
  have h8 : (4 * N ^ 2 * (t - 1) * w) ^ 2 ≤ (μ * P) ^ 2 := by
    calc (4 * N ^ 2 * (t - 1) * w) ^ 2 = 16 * N ^ 3 * (t - 1) * w ^ 2 * (N * (t - 1)) := by ring
      _ ≤ 16 * N ^ 3 * (t - 1) * w ^ 2 * ((N + 1) * t) := h7
      _ = _ := h6.symm
      _ ≤ _ := h5
      _ = _ := by ring
  have h9 : 4 * N ^ 2 * (t - 1) * w ≤ μ * P := (sq_le_sq₀ (by positivity) (by positivity)).1 h8
  have h10 : N * (N + 2) * (t - 1) ≤ 4 * N ^ 2 * (t - 1) * w := by
    have h11 : N * (N + 2) ≤ 4 * N ^ 2 * w := by
      have h12 : N * (N + 2) ≤ N * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) hN0.le
      have h13 : 4 * N ^ 2 * (1 / 2) ≤ 4 * N ^ 2 * w := mul_le_mul_of_nonneg_left hw (by positivity)
      linarith [(by ring : N * (2 * N) = 4 * N ^ 2 * (1 / 2))]
    have := mul_le_mul_of_nonneg_right h11 ht1.le
    linarith [(by ring : 4 * N ^ 2 * w * (t - 1) = 4 * N ^ 2 * (t - 1) * w)]
  have h14 : 0 < (N + 1) * (N + 2) / 2 * t * w := by positivity
  rw [← hb, ← hP]
  linarith

/-! ### The bracket for `K = 0` and `K = 1`, `t > 1` -/

theorem bracket_flat {N t c w R μ τ : ℝ} (hN : 1 ≤ N) (ht : 1 < t) (hc : 0 ≤ 1 - c) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hR : 1 + N * (w / 2) ≤ R) (hτ : -1 < τ) (hμ : μ = t ^ 2 + N * t - (N + 1) * c) :
    0 < μ * (t * w * R + (1 - w) * (2 * (N + 1) + τ * (1 - w))) + (N + 1) * (N + 2) / 2 * t * w - N * (N + 2) * (t - 1) := by
  have h1w : 0 < 1 - w := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : (t - 1) * (N + 2) ≤ μ := by
    have h2 : μ - (t - 1) * (t + (N + 1)) = (N + 1) * (1 - c) := by rw [hμ]; ring
    have h3 : 0 ≤ (N + 1) * (1 - c) := mul_nonneg (by linarith) hc
    have h4 : (t - 1) * (N + 2) ≤ (t - 1) * (t + (N + 1)) := mul_le_mul_of_nonneg_left (by linarith) ht1.le
    linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (mul_pos ht1 (by linarith)) h1
  obtain ⟨P, hP⟩ : ∃ P, P = w * (1 + N * (w / 2)) + (1 - w) * (2 * N + 1) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have h5 : P ≤ t * w * R + (1 - w) * (2 * (N + 1) + τ * (1 - w)) := by
    have h6 : w * (1 + N * (w / 2)) ≤ t * w * R :=
      mul_le_mul (le_mul_of_one_le_left hw0 ht.le) hR (by positivity) (by positivity)
    have h7 : (1 - w) * (2 * N + 1) ≤ (1 - w) * (2 * (N + 1) + τ * (1 - w)) := by
      refine mul_le_mul_of_nonneg_left ?_ h1w.le
      have h8 : -1 * (1 - w) ≤ τ * (1 - w) := mul_le_mul_of_nonneg_right hτ.le h1w.le
      linarith
    rw [hP]; linarith
  have h6 : (t - 1) * (N + 2) * P ≤ μ * (t * w * R + (1 - w) * (2 * (N + 1) + τ * (1 - w))) := mul_le_mul h1 h5 hP0 hμ0.le
  have h7 : (N + 1) * (N + 2) / 2 * (t - 1) * w ≤ (N + 1) * (N + 2) / 2 * t * w := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hw0
  have h8 : (t - 1) * (N + 2) * P + (N + 1) * (N + 2) / 2 * (t - 1) * w - N * (N + 2) * (t - 1)
      = (t - 1) * (N + 2) * ((N + 1) * ((1 - w) * (1 - w / 2)) + w * (2 - w / 2)) := by rw [hP]; ring
  have h9 : 0 < (t - 1) * (N + 2) * ((N + 1) * ((1 - w) * (1 - w / 2)) + w * (2 - w / 2)) := by
    have h10 : 0 < 1 - w / 2 := by linarith
    have h11 : 0 < 2 - w / 2 := by linarith
    positivity
  linarith

/-- The inequality behind the positivity for `M > 0`, in the variables `t`, `E = x_h/(K + r²)`, `Y = (r_h/r)^N`, `ρ = r/r_h`,
`g = 1/x_h`, with `n = N + 1`. -/
theorem D_pos {N : ℕ} (hN : 1 ≤ N) {t E Y g K ρ μ τ : ℝ} (ht : 0 < t) (hE0 : 0 < E) (hE1 : E ≤ 1) (hg : 0 < g)
    (hK : (K = 1 ∧ g < 1) ∨ K = 0 ∨ K = -1) (hρ1 : 1 ≤ ρ) (hρ : ρ ^ 2 * (1 - K * g) = 1 / E - K * g) (hY : Y * ρ ^ N = 1)
    (hμ : μ = t ^ 2 + N * t - (N + 1) * K * g) (hμ0 : 0 < μ) (hτ : τ = t - 2 * K * g) :
    0 < μ * t * (1 - E) + Y * (μ * E * (2 * (N + 1) + τ * E) + (N + 1) * (N + 2) / 2 * t * (1 - E) - N * (N + 2) * (t - 1))
      + (N + 1) * (N + 2) / 2 * E * Y ^ 2 * (2 + τ * E) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ0 : 0 < ρ := by linarith
  have hR1 : 1 ≤ ρ ^ N := one_le_pow₀ hρ1
  have hR0 : 0 < ρ ^ N := by linarith
  have hY0 : 0 < Y := by
    have : Y = (ρ ^ N)⁻¹ := eq_inv_of_mul_eq_one_left hY
    rw [this]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - E := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by linarith
  have hw1 : w < 1 := by linarith
  have hEw : E = 1 - w := by linarith
  have hτ1 : -1 < τ := by
    rcases hK with ⟨h1, h2⟩ | h1 | h1
    · rw [hτ, h1]
      rcases le_or_gt 1 t with h3 | h3
      · linarith
      · rw [h1] at hμ
        have h4 : t ^ 2 < t := by nlinarith
        have h5 : ((N : ℝ) + 1) * g < (N + 1) * t := by linarith
        have := lt_of_mul_lt_mul_left h5 (by positivity)
        linarith
    · rw [hτ, h1]; linarith
    · rw [hτ, h1]; linarith
  have hτE : -1 < τ * E := by
    rcases le_or_gt 0 τ with h1 | h1
    · have := mul_nonneg h1 hE0.le; linarith
    · have := mul_le_mul_of_nonpos_left hE1 h1.le; linarith
  have hlast : 0 < (N + 1) * (N + 2) / 2 * E * Y ^ 2 * (2 + τ * E) := by
    have : 0 < 2 + τ * E := by linarith
    positivity
  rw [← hw]
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : 0 ≤ μ * t * w := by positivity
    have h2 : 0 ≤ μ * E * (2 * (N + 1) + τ * E) := by
      have : 0 < 2 * ((N : ℝ) + 1) + τ * E := by linarith
      positivity
    have h3 : 0 ≤ (N + 1) * (N + 2) / 2 * t * w := by positivity
    have h4 : 0 ≤ (N : ℝ) * (N + 2) * (1 - t) := mul_nonneg (by positivity) (by linarith)
    have h5 : 0 ≤ Y * (μ * E * (2 * (N + 1) + τ * E) + (N + 1) * (N + 2) / 2 * t * w - N * (N + 2) * (t - 1)) :=
      mul_nonneg hY0.le (by linarith)
    linarith
  · suffices hB : 0 < μ * (t * w * ρ ^ N + (1 - w) * (2 * (N + 1) + τ * (1 - w))) + (N + 1) * (N + 2) / 2 * t * w
        - N * (N + 2) * (t - 1) by
      have h1 := mul_pos hY0 hB
      have h2 : Y * (μ * (t * w * ρ ^ N + (1 - w) * (2 * (N + 1) + τ * (1 - w))) + (N + 1) * (N + 2) / 2 * t * w
          - N * (N + 2) * (t - 1)) = μ * t * w
          + Y * (μ * E * (2 * (N + 1) + τ * E) + (N + 1) * (N + 2) / 2 * t * w - N * (N + 2) * (t - 1)) := by
        rw [hEw]; linear_combination μ * t * w * hY
      linarith
    have flat : 0 ≤ K → K * g < 1 → 0 < μ * (t * w * ρ ^ N + (1 - w) * (2 * (N + 1) + τ * (1 - w)))
        + (N + 1) * (N + 2) / 2 * t * w - N * (N + 2) * (t - 1) := by
      intro hK0 hKg
      have hKg0 : 0 ≤ K * g := mul_nonneg hK0 hg.le
      have h1 : (1 + w / 2) ^ 2 ≤ ρ ^ 2 := by
        have h2 : (1 + w / 2) ^ 2 * E ≤ 1 := by
          have e : (1 + w / 2) ^ 2 * E = 1 - (3 / 4 * w ^ 2 + w ^ 3 / 4) := by rw [hEw]; ring
          have : 0 ≤ 3 / 4 * w ^ 2 + w ^ 3 / 4 := by positivity
          linarith
        have h3 : (1 + w / 2) ^ 2 ≤ 1 / E := by rwa [le_div_iff₀ hE0]
        have h4 : 1 ≤ 1 / E := by rw [le_div_iff₀ hE0]; linarith
        have h5 : 1 / E * (1 - K * g) ≤ ρ ^ 2 * (1 - K * g) := by
          have := mul_le_mul_of_nonneg_right h4 hKg0
          rw [hρ]; linarith
        exact h3.trans (le_of_mul_le_mul_right h5 (by linarith))
      have h2 : 1 + w / 2 ≤ ρ := (sq_le_sq₀ (by linarith) hρ0.le).1 h1
      have h3 : 1 + N * (w / 2) ≤ ρ ^ N :=
        (one_add_mul_le_pow (by linarith) N).trans (pow_le_pow_left₀ (by linarith) h2 N)
      exact bracket_flat (c := K * g) hN' ht1 (by linarith) hw0 hw1 h3 hτ1 (by rw [hμ]; ring)
    rcases hK with ⟨h1, h2⟩ | h1 | h1
    · exact flat (by rw [h1]; norm_num) (by rw [h1]; linarith)
    · exact flat (by rw [h1]) (by rw [h1]; linarith)
    · -- `K = -1`
      rw [h1] at hρ hμ hτ
      have hμ' : μ = t ^ 2 + N * t + (N + 1) * g := by rw [hμ]; ring
      have hτ0 : 0 < τ := by rw [hτ]; linarith
      have h2 : 0 ≤ μ * ((1 - w) * (τ * (1 - w))) := by
        have : 0 < 1 - w := by linarith
        positivity
      suffices h3 : 0 < μ * (t * w * ρ ^ N + 2 * (N + 1) * (1 - w)) + (N + 1) * (N + 2) / 2 * t * w - N * (N + 2) * (t - 1) by
        have e : μ * (t * w * ρ ^ N + (1 - w) * (2 * (N + 1) + τ * (1 - w)))
          = μ * (t * w * ρ ^ N + 2 * (N + 1) * (1 - w)) + μ * ((1 - w) * (τ * (1 - w))) := by ring
        rw [e]; linarith
      rcases le_or_gt w (1 / 2) with hwh | hwh
      · exact bracket_small hN' ht1 hg hw0 hwh hR1 hμ'
      · rcases hN.eq_or_lt with hN1 | hN2
        · have hN1' : (N : ℝ) = 1 := by exact_mod_cast hN1.symm
          have h3 := bracket_one (g := g) ht1 hg hw0 hw1 hR1 (by rw [hμ', hN1']; ring : μ = t ^ 2 + t + 2 * g)
          rw [hN1']
          have e : μ * (t * w * ρ ^ N + 2 * (1 + 1) * (1 - w)) + (1 + 1) * (1 + 2) / 2 * t * w - 1 * (1 + 2) * (t - 1)
            = μ * (t * w * ρ ^ N + 4 * (1 - w)) + 3 * t * w - 3 * (t - 1) := by ring
          rw [e]; exact h3
        · have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
          refine bracket_big hN2' ht1 hg hwh.le hw1 ?_ hμ'
          have h1w : (0 : ℝ) < 1 - w := by linarith
          have h1g : 0 < 1 + g := by linarith
          have hs0 : 0 ≤ w / ((1 - w) * (1 + g)) := by positivity
          have h4 : ρ ^ 2 = 1 + w / ((1 - w) * (1 + g)) := by
            have h5 : ρ ^ 2 * (1 + g) = 1 / (1 - w) + g := by rw [← hEw]; linarith
            have h6 : ρ ^ 2 = (1 / (1 - w) + g) / (1 + g) := by rw [eq_div_iff h1g.ne']; exact h5
            rw [h6]; field_simp; ring
          have h6 := one_add_mul_self_le_rpow_one_add (s := w / ((1 - w) * (1 + g))) (by linarith)
            (p := (N : ℝ) / 2) (by linarith)
          have h7 : (1 + w / ((1 - w) * (1 + g))) ^ ((N : ℝ) / 2) = ρ ^ N := by
            rw [← h4, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast ρ N]
            congr 1; push_cast; ring
          rwa [h7] at h6

/-- The algebraic identity `H C = x_h² t D`, with `z = m/H`. -/
theorem HC_identity {N r K X t Y z h : ℝ} (hn : N + 1 ≠ 0) (hX : X ≠ 0) (hD : K + r ^ 2 ≠ 0)
    (hh : h = X * (t ^ 2 + N * t) - (N + 1) * K + (N + 1) * (N + 2) / 2 * (X * Y))
    (hz : h * z = X * (t ^ 2 + N * t) - (N + 1) * K) :
    h * (X * (t ^ 2 + N * t) / (N + 1) * (2 * N * z - (N - 1)) + X * t / (K + r ^ 2) * ((N + 2) * (X * Y) - 2 * K)
      + (r ^ 2 + K - X * Y) * (X * t / (K + r ^ 2) * (N + 2 - 2 * N * z)
        + -2 * (X * t / (K + r ^ 2)) * r ^ 2 / (K + r ^ 2) - (X * t / (K + r ^ 2)) ^ 2))
    = X ^ 2 * t * ((t ^ 2 + N * t - (N + 1) * K * (1 / X)) * t * (1 - X / (K + r ^ 2))
        + Y * ((t ^ 2 + N * t - (N + 1) * K * (1 / X)) * (X / (K + r ^ 2))
            * (2 * (N + 1) + (t - 2 * K * (1 / X)) * (X / (K + r ^ 2)))
          + (N + 1) * (N + 2) / 2 * t * (1 - X / (K + r ^ 2)) - N * (N + 2) * (t - 1))
        + (N + 1) * (N + 2) / 2 * (X / (K + r ^ 2)) * Y ^ 2 * (2 + (t - 2 * K * (1 / X)) * (X / (K + r ^ 2)))) := by
  have e1 : h * (X * (t ^ 2 + N * t) / (N + 1) * (2 * N * z - (N - 1)) + X * t / (K + r ^ 2) * ((N + 2) * (X * Y) - 2 * K)
      + (r ^ 2 + K - X * Y) * (X * t / (K + r ^ 2) * (N + 2 - 2 * N * z)
        + -2 * (X * t / (K + r ^ 2)) * r ^ 2 / (K + r ^ 2) - (X * t / (K + r ^ 2)) ^ 2))
    = X * (t ^ 2 + N * t) / (N + 1) * (2 * N * (X * (t ^ 2 + N * t) - (N + 1) * K) - (N - 1) * h)
      + X * t / (K + r ^ 2) * ((N + 2) * (X * Y) - 2 * K) * h
      + (r ^ 2 + K - X * Y) * (X * t / (K + r ^ 2) * ((N + 2) * h - 2 * N * (X * (t ^ 2 + N * t) - (N + 1) * K))
        + -2 * (X * t / (K + r ^ 2)) * r ^ 2 / (K + r ^ 2) * h - (X * t / (K + r ^ 2)) ^ 2 * h) := by
    linear_combination (X * (t ^ 2 + N * t) / (N + 1) * (2 * N)
      - (r ^ 2 + K - X * Y) * (X * t / (K + r ^ 2)) * (2 * N)) * hz
  rw [e1, hh]
  field_simp
  ring

/-- **Positivity of the deformed potential.** For every simple horizon and every `k² > max(nK, 0)` there is a constant
`A ≥ 0` such that `C > 0` for all `r > r_h`. If `A ≠ 0`, then `K + r² > 0` for all `r ≥ r_h`. -/
theorem exists_deformation {n : ℕ} {K M rh k2 : ℝ} (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) :
    ∃ A : ℝ, 0 ≤ A ∧ (A = 0 ∨ ∀ r, rh ≤ r → 0 < K + r ^ 2) ∧ ∀ r, rh < r → 0 < C n K M k2 A r := by
  have hn := h.n_ge
  have h0 := h.rh_pos
  rcases le_or_gt (rh ^ 2 + K) 0 with hxh | hxh
  · -- `M ≤ 0`: no deformation
    refine ⟨0, le_rfl, Or.inl rfl, fun r hr => ?_⟩
    have hH := h.H_pos hk hk' hr.le
    have hx : x n M r ≤ 0 := by
      rw [h.x_eq hr]; exact mul_nonpos_of_nonpos_of_nonneg hxh (h.Y_mem hr).1.le
    have e : C n K M k2 0 r = k2 * (2 * (k2 - n * K) - (n + 1) * (n - 2) * x n M r) / (2 * H n K M k2 r) := by
      obtain ⟨h', hh⟩ : ∃ h', h' = H n K M k2 r := ⟨_, rfl⟩
      have hk2 : k2 = h' + n * K - n * (n + 1) / 2 * x n M r := by rw [hh, H_eq]; ring
      have hH' : h' ≠ 0 := by rw [hh]; exact hH.ne'
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have ha : al K 0 r = 0 := by simp [al]
      rw [C, ha, ← hh]
      have e2 : k2 / n * (2 * (n - 1) * ((k2 - n * K) / h') - (n - 2)) + 0 * ((n + 1) * x n M r - 2 * K)
          + f n K M r * (0 * (n + 1 - 2 * (n - 1) * ((k2 - n * K) / h')) + -2 * 0 * r ^ 2 / (K + r ^ 2) - 0 ^ 2)
          = k2 / n * (2 * (n - 1) * ((k2 - n * K) / h') - (n - 2)) := by ring
      rw [e2, div_mul_eq_mul_div, div_eq_div_iff hn0 (mul_ne_zero two_ne_zero hH')]
      have e3 : (2 * ((n : ℝ) - 1) * ((k2 - n * K) / h') - (n - 2)) * (2 * h')
          = 4 * (n - 1) * (k2 - n * K) - 2 * (n - 2) * h' := by field_simp; ring
      have e4 : k2 - n * K = h' - n * (n + 1) / 2 * x n M r := by linarith
      calc k2 * (2 * ((n : ℝ) - 1) * ((k2 - n * K) / h') - (n - 2)) * (2 * h')
          = k2 * ((2 * ((n : ℝ) - 1) * ((k2 - n * K) / h') - (n - 2)) * (2 * h')) := by ring
        _ = k2 * (4 * (n - 1) * (k2 - n * K) - 2 * (n - 2) * h') := by rw [e3]
        _ = _ := by rw [e4]; ring
    rw [e]
    have : 0 ≤ -((n + 1) * (n - 2) * x n M r) := by
      have : 0 ≤ ((n : ℝ) + 1) * (n - 2) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hm : 0 < k2 - n * K := by linarith
    refine div_pos (mul_pos hk (by linarith)) (by linarith)
  · -- `M > 0`
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ (rh ^ 2 + K) * (t ^ 2 + (n - 1) * t) = k2 := by
      have hN : (0 : ℝ) < n - 1 := by linarith
      have h1 : 0 < 4 * (k2 / (rh ^ 2 + K)) := by positivity
      refine ⟨(√((n - 1) ^ 2 + 4 * (k2 / (rh ^ 2 + K))) - (n - 1)) / 2, ?_, ?_⟩
      · have : (n : ℝ) - 1 < √((n - 1) ^ 2 + 4 * (k2 / (rh ^ 2 + K))) := Real.lt_sqrt_of_sq_lt (by linarith)
        linarith
      · have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n - 1) ^ 2 + 4 * (k2 / (rh ^ 2 + K)))
        have h3 : (rh ^ 2 + K) * (4 * (k2 / (rh ^ 2 + K))) = 4 * k2 := by field_simp
        linear_combination (rh ^ 2 + K) / 4 * h2 + h3 / 4
    have hKr : ∀ r, rh ≤ r → 0 < K + r ^ 2 := by
      intro r hr
      have := pow_le_pow_left₀ h0.le hr 2
      linarith
    refine ⟨(rh ^ 2 + K) * t, by positivity, Or.inr hKr, fun r hr => ?_⟩
    have hr0 : 0 < r := h0.trans hr
    have hH := h.H_pos hk hk' hr.le
    have hD := hKr r hr.le
    obtain ⟨hY0, hY1⟩ := h.Y_mem hr
    obtain ⟨N, hN⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := h.two_le; omega⟩
    have hNn : (n : ℝ) = N + 1 := by rw [hN]; push_cast; rfl
    have hN1 : 1 ≤ N := by have := h.two_le; omega
    obtain ⟨Y, hYd⟩ : ∃ Y, Y = (rh / r) ^ (n - 1) := ⟨_, rfl⟩
    have hx : x n M r = (rh ^ 2 + K) * Y := by rw [hYd]; exact h.x_eq hr
    have key := D_pos (N := N) hN1 (t := t) (E := (rh ^ 2 + K) / (K + r ^ 2)) (Y := Y) (g := 1 / (rh ^ 2 + K)) (K := K)
      (ρ := r / rh) (μ := t ^ 2 + N * t - (N + 1) * K * (1 / (rh ^ 2 + K))) (τ := t - 2 * K * (1 / (rh ^ 2 + K))) ht0
      (by positivity) (by rw [div_le_one hD]; nlinarith [pow_le_pow_left₀ h0.le hr.le 2]) (by positivity)
      (by
        rcases h.curv with h1 | h1 | h1
        · left; refine ⟨h1, ?_⟩
          rw [h1, div_lt_one (by positivity)]; nlinarith
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1))
      (by rw [le_div_iff₀ h0]; linarith)
      (by field_simp; ring)
      (by
        have h1 : n - 1 = N := by omega
        rw [hYd, h1, ← mul_pow, div_mul_div_comm, mul_comm rh r, div_self (by positivity), one_pow])
      rfl
      (by
        have h1 : t ^ 2 + N * t - (N + 1) * K * (1 / (rh ^ 2 + K)) = (k2 - n * K) / (rh ^ 2 + K) := by
          rw [← ht, hNn]; field_simp; ring
        rw [h1]; exact div_pos (by linarith) hxh)
      rfl
    have hH' := hH.ne'
    obtain ⟨z, hz⟩ : ∃ z, z = (k2 - n * K) / H n K M k2 r := ⟨_, rfl⟩
    have hz' : H n K M k2 r * z = k2 - n * K := by rw [hz]; field_simp
    have hk2 : k2 = (rh ^ 2 + K) * (t ^ 2 + N * t) := by rw [← ht, hNn]; ring
    have id1 := HC_identity (N := N) (r := r) (K := K) (X := rh ^ 2 + K) (t := t) (Y := Y) (z := z) (h := H n K M k2 r)
      (by rw [← hNn]; linarith) hxh.ne' hD.ne' (by rw [H_eq, hx, hNn, ← hk2]; ring) (by rw [hz', hNn, ← hk2])
    have hpos : 0 < H n K M k2 r * C n K M k2 ((rh ^ 2 + K) * t) r := by
      refine lt_of_lt_of_eq (mul_pos (by positivity : 0 < (rh ^ 2 + K) ^ 2 * t) key) (Eq.trans id1.symm ?_)
      rw [C, ← hz, al, f_eq, hx, hNn, ← hk2]
      ring
    exact (pos_iff_pos_of_mul_pos hpos).1 hH

end Kottler
