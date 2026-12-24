import KTTensor
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The scalar modes with `l = 1` on the round sphere

The component equations are tested against the full metric by `check_dipole.py`.

`K = 1`, `S` is a first eigenfunction of the round sphere: `∇_i ∇_j S = -γ_ij S`. The perturbation is `e^{iwt}` times
`h_tt = f P S`, `h_tr = (T/f) S`, `h_rr = (R/f) S`, `h_ti = r² a ∂_i S`, `h_ri = r² b ∂_i S`, `h_ij = 2 r² G γ_ij S`.

The proof is that of the paper: `h = Lie_ξ g`, and `|ξ|²` is subharmonic. The paper finds `ξ` from an ordinary differential equation. Here `ξ_i = r² q ∂_i S` with the
algebraic formula `(2w² r² + r f') q = f P - 2iw r² a - r f' G`, and `|ξ|²` is replaced by its mean over the sphere, a function of `r`.
-/

open Set Filter Complex Asymptotics
open scoped Topology

namespace Kottler

/-! ### A maximum principle for functions of `r` -/

/-- Let `F ≥ 0`, `W F' = E` with `W > 0`, `E' ≥ 0`, `W ≤ L (r - r_h)` near `r_h`, `F` bounded near `r_h` and `F → 0` at infinity. Then `F = 0`. -/
theorem subharmonic_zero {F E D W : ℝ → ℝ} {rh L B : ℝ} (hW : ∀ r, rh < r → 0 < W r) (hF : ∀ r, rh < r → HasDerivAt F (E r / W r) r)
    (hE : ∀ r, rh < r → HasDerivAt E (D r) r) (hD : ∀ r, rh < r → 0 ≤ D r) (hF0 : ∀ r, rh < r → 0 ≤ F r)
    (hL : ∀ᶠ r in 𝓝[>] rh, W r ≤ L * (r - rh)) (hB : ∀ᶠ r in 𝓝[>] rh, F r ≤ B) (hinf : Tendsto F atTop (𝓝 0)) :
    ∀ r, rh < r → F r = 0 := by
  have hm := monotoneOn_Ioi hE hD
  have hle : ∀ r, rh < r → E r ≤ 0 := by
    intro r0 hr0
    by_contra hneg
    rw [not_le] at hneg
    have hpos : ∀ r, r0 < r → 0 < E r := fun r hr => hneg.trans_le (hm hr0 (hr0.trans hr) hr.le)
    have hmF := monotoneOn_Ioi (S := r0) (fun r hr => hF r (hr0.trans hr))
      (fun r hr => (div_pos (hpos r hr) (hW r (hr0.trans hr))).le)
    have hz : ∀ r, r0 < r → F r = 0 := by
      intro r hr
      refine le_antisymm ?_ (hF0 r (hr0.trans hr))
      refine ge_of_tendsto hinf ?_
      filter_upwards [eventually_ge_atTop r] with s hs
      exact hmF hr (lt_of_lt_of_le hr hs) hs
    have h1 : r0 < r0 + 1 := lt_add_one r0
    have h2 : F =ᶠ[𝓝 (r0 + 1)] fun _ => (0 : ℝ) := by filter_upwards [Ioi_mem_nhds h1] with s hs using hz s hs
    have h3 := (hF (r0 + 1) (hr0.trans h1)).unique ((hasDerivAt_const (r0 + 1) (0 : ℝ)).congr_of_eventuallyEq h2)
    exact (div_pos (hpos _ h1) (hW _ (hr0.trans h1))).ne' h3
  have hge : ∀ r, rh < r → 0 ≤ E r := by
    intro r0 hr0
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨c, hc⟩ : ∃ c, c = -E r0 := ⟨_, rfl⟩
    have hc0 : 0 < c := by linarith
    have hall := (hL.and hB).and (Ioo_mem_nhdsGT hr0 : ∀ᶠ r in 𝓝[>] rh, r ∈ Ioo rh r0)
    obtain ⟨r1, hr1, hr1'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
    have hs : ∀ r, rh < r → 0 < F r + 1 := fun r hr => by have := hF0 r hr; linarith
    refine log_blowup (u := fun r => Real.sqrt (F r + 1)) (u' := fun r => E r / W r / (2 * Real.sqrt (F r + 1)))
      (c := c / (|L| + 1)) (B := Real.sqrt (B + 1)) hr1 (by positivity) (fun r hr => ?_) ?_ (fun r hr => ?_)
    · exact ((hF r hr.1).add_const 1).sqrt (hs r hr.1).ne'
    · intro r hr
      obtain ⟨⟨k1, _⟩, k4⟩ := hr1' hr
      have hrr : 0 < r - rh := sub_pos.2 hr.1
      have hpp := hW r hr.1
      have e0 : ∀ s y : ℝ, s ≠ 0 → 2 * (s * (y / (2 * s))) = y := fun s y h => by field_simp
      have e := e0 (Real.sqrt (F r + 1)) (E r / W r) (Real.sqrt_pos.2 (hs r hr.1)).ne'
      have k5 : W r ≤ (|L| + 1) * (r - rh) :=
        k1.trans (mul_le_mul_of_nonneg_right (by have := le_abs_self L; linarith) hrr.le)
      have k6 : E r ≤ E r0 := hm hr.1 hr0 k4.2.le
      have k9 : c / (|L| + 1) / (r - rh) * W r ≤ c := by
        rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left k5 hc0.le
      show 2 * (Real.sqrt (F r + 1) * (E r / W r / (2 * Real.sqrt (F r + 1)))) ≤ -(c / (|L| + 1) / (r - rh))
      rw [e, div_le_iff₀ hpp, neg_mul]
      linarith
    · show |Real.sqrt (F r + 1)| ≤ Real.sqrt (B + 1)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have := (hr1' hr).1.2
      exact Real.sqrt_le_sqrt (by linarith)
  have hd0 : ∀ r, rh < r → HasDerivAt F 0 r := by
    intro r hr
    refine (hF r hr).congr_deriv ?_
    rw [le_antisymm (hle r hr) (hge r hr), zero_div]
  intro r hr
  have h1 : Tendsto F atTop (𝓝 (F r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop rh] with s hs
    exact const_Ioi_real hd0 hr hs
  exact tendsto_nhds_unique h1 hinf

/-! ### Algebra

Below `x = v r²`, `d = f'`, `f = r² + 1 - x`. The hypotheses `tr`, `ri`, `rr` are the three component equations for `a = i a₁`, `T = i T₁`, with real functions. -/

theorem dip_R {n r v w f d x P P' R T a a' b G G' : ℝ} (hx : x = v * r ^ 2) (hd : d = r * (2 + (n - 1) * v)) (hf : f = r ^ 2 + 1 - v * r ^ 2)
    (tr : T - w * r ^ 2 * f * b - f * (2 * r * a + r ^ 2 * a') + r ^ 2 * d * a - w * r * (2 * f * (G + r * G') - r * d * G - f * R) = 0)
    (ri : 2 * r * f ^ 2 * P' + 2 * w * r * T - r * f * d * (R - P) - 2 * (n - 1) * f ^ 2 * R - 2 * f ^ 2 * P + 4 * (n - 1) * r * f ^ 2 * G'
      + 2 * w * r ^ 3 * f * a' + (4 * (n - 1) * r * f ^ 2 - 2 * w ^ 2 * r ^ 3 * f) * b = 0)
    (rr : 2 * (n - 1) * f ^ 2 * (R - 2 * r * G') + 2 * r * f * d * (R - r * G') + 2 * f * P - 2 * r * f ^ 2 * P' + 4 * w ^ 2 * r ^ 2 * G
      - 4 * w * r * T + 4 * w * r ^ 2 * a - (2 * r ^ 2 * f * d + 4 * (n - 1) * r * f ^ 2) * b = 0) :
    f * (2 * w ^ 2 * r ^ 2 + r * d) * (R - 2 * r * (G' + b)) + (n + 1) * x * (f * P + 2 * w * r ^ 2 * a + 2 * w ^ 2 * r ^ 2 * G) = 0 := by
  subst hx hd hf
  linear_combination rr + ri + 2 * w * r * tr

theorem dip_q {n r v w f d dd x P P' R T a a' b G G' q : ℝ} (hx : x = v * r ^ 2) (hd : d = r * (2 + (n - 1) * v))
    (hdd : dd = 2 - n * (n - 1) * v) (hf : f = r ^ 2 + 1 - v * r ^ 2)
    (tr : T - w * r ^ 2 * f * b - f * (2 * r * a + r ^ 2 * a') + r ^ 2 * d * a - w * r * (2 * f * (G + r * G') - r * d * G - f * R) = 0)
    (ri : 2 * r * f ^ 2 * P' + 2 * w * r * T - r * f * d * (R - P) - 2 * (n - 1) * f ^ 2 * R - 2 * f ^ 2 * P + 4 * (n - 1) * r * f ^ 2 * G'
      + 2 * w * r ^ 3 * f * a' + (4 * (n - 1) * r * f ^ 2 - 2 * w ^ 2 * r ^ 3 * f) * b = 0)
    (hR : f * (R - 2 * r * (G' + b)) + (n + 1) * x * (G + q) = 0)
    (hq : (2 * w ^ 2 * r ^ 2 + r * d) * q = f * P + 2 * w * r ^ 2 * a - r * d * G) :
    2 * r * f * (d * P + f * P' + 4 * w * r * a + 2 * w * r ^ 2 * a' - (d + r * dd) * G - r * d * G' - (4 * w ^ 2 * r + d + r * dd) * q
      - (2 * w ^ 2 * r ^ 2 + r * d) * b) + 2 * (2 * w ^ 2 * r ^ 2 + r * d) * (G + q) = 0 := by
  subst hx hd hdd hf
  linear_combination ri - 2 * w * r * tr + (2 * w ^ 2 * r ^ 2 + r * (r * (2 + (n - 1) * v)) + 2 * (n - 1) * (r ^ 2 + 1 - v * r ^ 2)) * hR
    + (2 - 4 * (r ^ 2 + 1 - v * r ^ 2) - (n + 1) * (v * r ^ 2)) * hq

/-- `φ = r (G + q)` satisfies `f φ' = w σ - n f G`, with `σ = r² (a - w q)`. Here `q1 = q'`. -/
theorem dip_phi {n r v w f d x P R a b G G' q q1 : ℝ} (hx : x = v * r ^ 2) (hd : d = r * (2 + (n - 1) * v)) (hf : f = r ^ 2 + 1 - v * r ^ 2)
    (hR : f * (R - 2 * r * (G' + b)) + (n + 1) * x * (G + q) = 0) (hq : (2 * w ^ 2 * r ^ 2 + r * d) * q = f * P + 2 * w * r ^ 2 * a - r * d * G)
    (tc : P + R + 2 * n * G = 0) (h1 : q1 * (r * f) = r * f * b - (G + q)) :
    (1 * (G + q) + r * (G' + q1)) * f = w * (r ^ 2 * (a - w * q)) - n * f * G := by
  subst hx hd hf
  linear_combination h1 - (1 / 2 : ℝ) * hR + (1 / 2 : ℝ) * (r ^ 2 + 1 - v * r ^ 2) * tc + (1 / 2 : ℝ) * hq

/-- `σ = r² (a - w q)` satisfies `f σ' = T + f' σ - w φ`. -/
theorem dip_sigma {n r v w f d x R T a a' b G G' q q1 : ℝ} (hx : x = v * r ^ 2) (hd : d = r * (2 + (n - 1) * v)) (hf : f = r ^ 2 + 1 - v * r ^ 2)
    (tr : T - w * r ^ 2 * f * b - f * (2 * r * a + r ^ 2 * a') + r ^ 2 * d * a - w * r * (2 * f * (G + r * G') - r * d * G - f * R) = 0)
    (hR : f * (R - 2 * r * (G' + b)) + (n + 1) * x * (G + q) = 0) (h1 : q1 * (r * f) = r * f * b - (G + q)) :
    (2 * r * (a - w * q) + r ^ 2 * (a' - w * q1)) * f = T + d * (r ^ 2 * (a - w * q)) - w * (r * (G + q)) := by
  subst hx hd hf
  linear_combination -tr + w * r * hR - w * r * h1

/-- The sum of squares: the mean of `|∇ξ|² + (n+1) |ξ|²` over the sphere. -/
noncomputable def dipD (n r f d w σ φ q T b P R a G : ℝ) : ℝ :=
  (P ^ 2 + R ^ 2 + 2 * (T / f) ^ 2) / 4 + n * (r ^ 2 * a ^ 2 / f + f * r ^ 2 * b ^ 2) / 2 + n * G ^ 2 + ((2 * w * φ - T - d * σ) / f) ^ 2 / 2
    + n * (w * r ^ 2 * q - σ) ^ 2 / (2 * r ^ 2 * f) + n * f * (2 * r * q + r ^ 2 * b - 2 * φ / f) ^ 2 / (2 * r ^ 2)
    + (n + 1) * ((σ ^ 2 + φ ^ 2) / f + n * r ^ 2 * q ^ 2)

/-- `f F'/2` for `F = (σ² + φ²)/f + n r² q²`. -/
noncomputable def dipN (n r f d w σ φ q T b R : ℝ) : ℝ :=
  (T * σ + d * σ ^ 2 / 2 - w * (φ * σ)) / f + R * φ / 2 + n * (r * f * q ^ 2) + n * (r ^ 2 * f * b * q) - n * (q * φ)

/-- The derivative of `F`. -/
theorem dip_first {n r f d w σ φ q T b P R G σ' φ' q' : ℝ} (hr : r ≠ 0) (hf : f ≠ 0) (hG : G = (φ - r * q) / r) (hP : P = (d * φ - 2 * w * σ) / f)
    (hR : R = -P - 2 * n * G) (hφ' : φ' = (w * σ - n * f * G) / f) (hσ' : σ' = (T + d * σ - w * φ) / f) (hq' : q' = (r ^ 2 * f * b - φ) / (r ^ 2 * f)) :
    ((2 * σ * σ' + 2 * φ * φ') * f - (σ ^ 2 + φ ^ 2) * d) / f ^ 2 + n * (2 * r * q ^ 2 + r ^ 2 * (2 * q * q')) = 2 * dipN n r f d w σ φ q T b R / f := by
  subst hφ' hσ' hq' hR hP hG
  unfold dipN
  field_simp
  ring

/-- The derivative of `rⁿ N` is `rⁿ` times the sum of squares. In `hR'` the first bracket is the value of `R'` from `div h = 0`, and the
rest is `P' + 2n G'`, which is `-R'` because the trace vanishes. -/
theorem dip_energy {n r f d dd w σ φ q T b P R a G σ' φ' q' T' b' R' P' G' : ℝ} (hr : r ≠ 0) (hf : f ≠ 0)
    (hd : d = (2 * r ^ 2 + (n - 1) * (r ^ 2 + 1 - f)) / r) (hdd : dd = (2 * r ^ 2 - n * (n - 1) * (r ^ 2 + 1 - f)) / r ^ 2)
    (hG : G = (φ - r * q) / r) (ha : a = (σ + w * r ^ 2 * q) / r ^ 2) (hP : P = (d * φ - 2 * w * σ) / f) (hR : R = -P - 2 * n * G)
    (hφ' : φ' = (w * σ - n * f * G) / f) (hσ' : σ' = (T + d * σ - w * φ) / f) (hq' : q' = (r ^ 2 * f * b - φ) / (r ^ 2 * f))
    (hT' : T' = (n * r * a - n * T - w * r * P) / r)
    (hb' : b' = (w * r ^ 2 * a - 2 * f * G - ((n + 2) * r * f ^ 2 + r ^ 2 * f * d) * b) / (r ^ 2 * f ^ 2))
    (hP' : P' = (dd * φ + d * φ' - 2 * w * σ' - d * P) / f) (hG' : G' = (φ' - G - q - r * q') / r)
    (hR' : R' = 2 * ((r * f * d * (P - R) + 2 * w * r * T + 2 * n * r * f ^ 2 * b - 2 * f ^ 2 * (n * R - 2 * n * G)) / (2 * r * f ^ 2)) + P' + 2 * n * G') :
    ((T' * σ + T * σ' + (dd * σ ^ 2 + d * (2 * σ * σ')) / 2 - w * (φ' * σ + φ * σ')) * f - (T * σ + d * σ ^ 2 / 2 - w * (φ * σ)) * d) / f ^ 2
      + (R' * φ + R * φ') / 2 + n * ((1 * f + r * d) * q ^ 2 + r * f * (2 * q * q')) + n * (((2 * r * f + r ^ 2 * d) * b + r ^ 2 * f * b') * q + r ^ 2 * f * b * q')
      - n * (q' * φ + q * φ') + n / r * dipN n r f d w σ φ q T b R = dipD n r f d w σ φ q T b P R a G := by
  subst hR' hP' hG' hb' hT' hφ' hσ' hq' hR hP ha hG hdd hd
  unfold dipN dipD
  field_simp
  ring

/-! ### Real solutions -/

/-- The component equations for `a = i a₁`, `T = i T₁` with real functions `P, R, T₁, a₁, b, G`. They have real coefficients. -/
structure DipoleReal (n : ℕ) (M rh w : ℝ) (P P' R R' T T' a a' b b' G G' : ℝ → ℝ) : Prop where
  dP : ∀ r, rh < r → HasDerivAt P (P' r) r
  dR : ∀ r, rh < r → HasDerivAt R (R' r) r
  dT : ∀ r, rh < r → HasDerivAt T (T' r) r
  da : ∀ r, rh < r → HasDerivAt a (a' r) r
  db : ∀ r, rh < r → HasDerivAt b (b' r) r
  dG : ∀ r, rh < r → HasDerivAt G (G' r) r
  trace : ∀ r, rh < r → P r + R r + 2 * n * G r = 0
  div_t : ∀ r, rh < r → r * T' r + n * T r + w * r * P r - n * r * a r = 0
  div_r : ∀ r, rh < r → 2 * f n 1 M r ^ 2 * (r * R' r + n * R r - 2 * n * G r) - r * f n 1 M r * fd n M r * (P r - R r) - 2 * w * r * T r
    - 2 * n * r * f n 1 M r ^ 2 * b r = 0
  div_i : ∀ r, rh < r → r ^ 2 * f n 1 M r ^ 2 * b' r + ((n + 2) * r * f n 1 M r ^ 2 + r ^ 2 * f n 1 M r * fd n M r) * b r - w * r ^ 2 * a r
    + 2 * f n 1 M r * G r = 0
  ein_tr : ∀ r, rh < r → T r - w * r ^ 2 * f n 1 M r * b r - f n 1 M r * (2 * r * a r + r ^ 2 * a' r) + r ^ 2 * fd n M r * a r
    - w * r * (2 * f n 1 M r * (G r + r * G' r) - r * fd n M r * G r - f n 1 M r * R r) = 0
  ein_ri : ∀ r, rh < r → 2 * r * f n 1 M r ^ 2 * P' r + 2 * w * r * T r - r * f n 1 M r * fd n M r * (R r - P r) - 2 * (n - 1) * f n 1 M r ^ 2 * R r
    - 2 * f n 1 M r ^ 2 * P r + 4 * (n - 1) * r * f n 1 M r ^ 2 * G' r + 2 * w * r ^ 3 * f n 1 M r * a' r
    + (4 * (n - 1) * r * f n 1 M r ^ 2 - 2 * w ^ 2 * r ^ 3 * f n 1 M r) * b r = 0
  ein_rr : ∀ r, rh < r → 2 * (n - 1) * f n 1 M r ^ 2 * (R r - 2 * r * G' r) + 2 * r * f n 1 M r * fd n M r * (R r - r * G' r) + 2 * f n 1 M r * P r
    - 2 * r * f n 1 M r ^ 2 * P' r + 4 * w ^ 2 * r ^ 2 * G r - 4 * w * r * T r + 4 * w * r ^ 2 * a r
    - (2 * r ^ 2 * f n 1 M r * fd n M r + 4 * (n - 1) * r * f n 1 M r ^ 2) * b r = 0

variable {n : ℕ} {M rh w : ℝ} {P P' R R' T T' a a' b b' G G' : ℝ → ℝ}

theorem background (n : ℕ) (M : ℝ) {r : ℝ} (hr : r ≠ 0) : ∃ v, x n M r = v * r ^ 2 ∧ fd n M r = r * (2 + ((n : ℝ) - 1) * v) ∧
    fdd n M r = 2 - (n : ℝ) * ((n : ℝ) - 1) * v ∧ f n 1 M r = r ^ 2 + 1 - v * r ^ 2 := by
  have e : x n M r = x n M r / r ^ 2 * r ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hr)).symm
  refine ⟨x n M r / r ^ 2, e, ?_, ?_, ?_⟩
  · rw [fd]; field_simp <;> ring
  · rw [fdd]; ring
  · rw [← e, f_eq]

/-- `q`, the component of the gauge vector along the sphere: `ξ_i = r² q ∂_i S`. -/
noncomputable def dq (n : ℕ) (M w : ℝ) (P a G : ℝ → ℝ) (r : ℝ) : ℝ :=
  (f n 1 M r * P r + 2 * w * r ^ 2 * a r - r * fd n M r * G r) / (2 * w ^ 2 * r ^ 2 + r * fd n M r)

theorem weight_pos (h : Hole n 1 M rh) (w : ℝ) {r : ℝ} (hr : rh ≤ r) : 0 < 2 * w ^ 2 * r ^ 2 + r * fd n M r := by
  have h1 := mul_pos (h.rh_pos.trans_le hr) (h.fd_pos hr)
  have h2 : 0 ≤ 2 * w ^ 2 * r ^ 2 := by positivity
  linarith

theorem dq_eq (h : Hole n 1 M rh) (P a G : ℝ → ℝ) {r : ℝ} (hr : rh < r) :
    (2 * w ^ 2 * r ^ 2 + r * fd n M r) * dq n M w P a G r = f n 1 M r * P r + 2 * w * r ^ 2 * a r - r * fd n M r * G r := by
  rw [mul_comm, dq]
  exact div_mul_cancel₀ _ (weight_pos h w hr.le).ne'

/-- The formula for `R`. -/
theorem DipoleReal.R_eq (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') {r : ℝ} (hr : rh < r) :
    f n 1 M r * (R r - 2 * r * (G' r + b r)) + ((n : ℝ) + 1) * x n M r * (G r + dq n M w P a G r) = 0 := by
  obtain ⟨v, e1, e2, _, e4⟩ := background n M (h.rh_pos.trans hr).ne'
  have h1 := dip_R e1 e2 e4 (hm.ein_tr r hr) (hm.ein_ri r hr) (hm.ein_rr r hr)
  have h2 := dq_eq (w := w) h P a G hr
  refine (mul_eq_zero.1 (?_ : (2 * w ^ 2 * r ^ 2 + r * fd n M r) * _ = 0)).resolve_left (weight_pos h w hr.le).ne'
  linear_combination h1 + ((n : ℝ) + 1) * x n M r * h2

/-- `q' = b - (G + q)/(r f)`: the component `ri` of `h = Lie_ξ g`. -/
theorem DipoleReal.hasDerivAt_q (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') {r : ℝ} (hr : rh < r) :
    HasDerivAt (dq n M w P a G) ((r * f n 1 M r * b r - (G r + dq n M w P a G r)) / (r * f n 1 M r)) r := by
  have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  have hrf : r * f n 1 M r ≠ 0 := mul_ne_zero hr0 hf
  have hW := (weight_pos h w hr.le).ne'
  have dF := hasDerivAt_f' h.two_le 1 M hr0
  have dD := hasDerivAt_fd h.two_le M hr0
  have h1 := ((dF.fun_mul (hm.dP r hr)).fun_add (((dsq r).const_mul (2 * w)).fun_mul (hm.da r hr))).fun_sub
    (((hasDerivAt_id' r).fun_mul dD).fun_mul (hm.dG r hr))
  have h2 := ((dsq r).const_mul (2 * w ^ 2)).fun_add ((hasDerivAt_id' r).fun_mul dD)
  refine HasDerivAt.congr_deriv (f := dq n M w P a G) (h1.fun_div h2 hW) ?_
  obtain ⟨v, e1, e2, e3, e4⟩ := background n M hr0
  have hq := dq_eq (w := w) h P a G hr
  have k := dip_q e1 e2 e3 e4 (hm.ein_tr r hr) (hm.ein_ri r hr) (hm.R_eq h hr) hq
  have e : r * f n 1 M r * (r * f n 1 M r)⁻¹ = 1 := mul_inv_cancel₀ hrf
  -- the numerator of the derivative, with `N = W q`
  have k1 : fd n M r * P r + f n 1 M r * P' r + (2 * w * (2 * r) * a r + 2 * w * r ^ 2 * a' r) - ((1 * fd n M r + r * fdd n M r) * G r + r * fd n M r * G' r)
      - dq n M w P a G r * (2 * w ^ 2 * (2 * r) + (1 * fd n M r + r * fdd n M r))
      = (2 * w ^ 2 * r ^ 2 + r * fd n M r) * ((r * f n 1 M r * b r - (G r + dq n M w P a G r)) * (r * f n 1 M r)⁻¹) := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hrf) ?_
    linear_combination k - 2 * (2 * w ^ 2 * r ^ 2 + r * fd n M r) * (r * f n 1 M r * b r - (G r + dq n M w P a G r)) * e
  rw [div_eq_iff (pow_ne_zero 2 hW), div_eq_mul_inv]
  linear_combination (2 * w ^ 2 * r ^ 2 + r * fd n M r) * k1 + (2 * w ^ 2 * (2 * r) + (1 * fd n M r + r * fdd n M r)) * hq

/-- The other two components of the gauge vector: `ξ_t = i σ S`, `f ξ_r = φ S`. -/
noncomputable def dφ (n : ℕ) (M w : ℝ) (P a G : ℝ → ℝ) (r : ℝ) : ℝ := r * (G r + dq n M w P a G r)
noncomputable def dσ (n : ℕ) (M w : ℝ) (P a G : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 2 * (a r - w * dq n M w P a G r)

theorem DipoleReal.hasDerivAt_φ (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') {r : ℝ} (hr : rh < r) :
    HasDerivAt (dφ n M w P a G) ((w * dσ n M w P a G r - n * f n 1 M r * G r) / f n 1 M r) r := by
  have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  refine HasDerivAt.congr_deriv (f := dφ n M w P a G) ((hasDerivAt_id' r).fun_mul ((hm.dG r hr).fun_add (hm.hasDerivAt_q h hr))) ?_
  obtain ⟨v, e1, e2, _, e4⟩ := background n M hr0
  rw [eq_div_iff hf, dσ]
  exact dip_phi e1 e2 e4 (hm.R_eq h hr) (dq_eq h P a G hr) (hm.trace r hr) (div_mul_cancel₀ _ (mul_ne_zero hr0 hf))

theorem DipoleReal.hasDerivAt_σ (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') {r : ℝ} (hr : rh < r) :
    HasDerivAt (dσ n M w P a G) ((T r + fd n M r * dσ n M w P a G r - w * dφ n M w P a G r) / f n 1 M r) r := by
  have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  refine HasDerivAt.congr_deriv (f := dσ n M w P a G) ((dsq r).fun_mul ((hm.da r hr).fun_sub ((hm.hasDerivAt_q h hr).const_mul w))) ?_
  obtain ⟨v, e1, e2, _, e4⟩ := background n M hr0
  rw [eq_div_iff hf, dσ, dφ]
  exact dip_sigma e1 e2 e4 (hm.ein_tr r hr) (hm.R_eq h hr) (div_mul_cancel₀ _ (mul_ne_zero hr0 hf))

/-- The component `tt` of `h = Lie_ξ g`: `f P = f' φ - 2 w σ`. -/
theorem fP_eq (h : Hole n 1 M rh) (P a G : ℝ → ℝ) {r : ℝ} (hr : rh < r) :
    f n 1 M r * P r = fd n M r * dφ n M w P a G r - 2 * w * dσ n M w P a G r := by
  have hq := dq_eq (w := w) h P a G hr
  rw [dφ, dσ]
  linear_combination -hq

/-- The mean of `|ξ|²` over the sphere, up to a constant. -/
noncomputable def dF (n : ℕ) (M w : ℝ) (P a G : ℝ → ℝ) (r : ℝ) : ℝ :=
  (dσ n M w P a G r ^ 2 + dφ n M w P a G r ^ 2) / f n 1 M r + n * (r ^ 2 * dq n M w P a G r ^ 2)

/-- `rⁿ f F'/2`. -/
noncomputable def dE (n : ℕ) (M w : ℝ) (P R T a b G : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ n * ((T r * dσ n M w P a G r + fd n M r * dσ n M w P a G r ^ 2 / 2 - w * (dφ n M w P a G r * dσ n M w P a G r)) / f n 1 M r + R r * dφ n M w P a G r / 2
    + n * (r * f n 1 M r * dq n M w P a G r ^ 2) + n * (r ^ 2 * f n 1 M r * b r * dq n M w P a G r) - n * (dq n M w P a G r * dφ n M w P a G r))

/-- The algebraic relations between the components of `h` and of `ξ`, at one point. -/
theorem DipoleReal.relations (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') {r : ℝ} (hr : rh < r) :
    G r = (dφ n M w P a G r - r * dq n M w P a G r) / r ∧ a r = (dσ n M w P a G r + w * r ^ 2 * dq n M w P a G r) / r ^ 2 ∧
    P r = (fd n M r * dφ n M w P a G r - 2 * w * dσ n M w P a G r) / f n 1 M r ∧ R r = -P r - 2 * n * G r ∧
    (r * f n 1 M r * b r - (G r + dq n M w P a G r)) / (r * f n 1 M r) = (r ^ 2 * f n 1 M r * b r - dφ n M w P a G r) / (r ^ 2 * f n 1 M r) := by
  have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff hr0, dφ]; ring
  · rw [eq_div_iff (pow_ne_zero 2 hr0), dσ]; ring
  · rw [eq_div_iff hf]; linear_combination fP_eq (w := w) h P a G hr
  · linear_combination hm.trace r hr
  · rw [div_eq_div_iff (mul_ne_zero hr0 hf) (mul_ne_zero (pow_ne_zero 2 hr0) hf), dφ]; ring

theorem DipoleReal.hasDerivAt_F (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') {r : ℝ} (hr : rh < r) :
    HasDerivAt (dF n M w P a G) (dE n M w P R T a b G r / (r ^ n * f n 1 M r / 2)) r := by
  have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  obtain ⟨g1, _, g3, g4, g5⟩ := hm.relations h hr
  have k := dip_first (n := (n : ℝ)) (T := T r) (b := b r) hr0 hf g1 g3 g4 rfl rfl rfl
  have hq := hm.hasDerivAt_q h hr
  rw [g5] at hq
  refine HasDerivAt.congr_deriv (f := dF n M w P a G) (((((hm.hasDerivAt_σ h hr).fun_pow 2).fun_add ((hm.hasDerivAt_φ h hr).fun_pow 2)).fun_div
    (hasDerivAt_f' h.two_le 1 M hr0) hf).fun_add (((dsq r).fun_mul (hq.fun_pow 2)).const_mul (n : ℝ))) ?_
  have e : dE n M w P R T a b G r / (r ^ n * f n 1 M r / 2)
      = 2 * dipN n r (f n 1 M r) (fd n M r) w (dσ n M w P a G r) (dφ n M w P a G r) (dq n M w P a G r) (T r) (b r) (R r) / f n 1 M r := by
    have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr0
    rw [div_eq_div_iff (div_ne_zero (mul_ne_zero hrn hf) two_ne_zero) hf, dE, dipN]
    ring
  rw [e, ← k]
  push_cast
  ring

theorem DipoleReal.hasDerivAt_E (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') {r : ℝ} (hr : rh < r) :
    HasDerivAt (dE n M w P R T a b G) (r ^ n * dipD n r (f n 1 M r) (fd n M r) w (dσ n M w P a G r) (dφ n M w P a G r) (dq n M w P a G r) (T r) (b r) (P r)
      (R r) (a r) (G r)) r := by
  have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  obtain ⟨g1, g2, g3, g4, g5⟩ := hm.relations h hr
  have hq := hm.hasDerivAt_q h hr
  rw [g5] at hq
  have hφ := hm.hasDerivAt_φ h hr
  have hσ := hm.hasDerivAt_σ h hr
  have hF := hasDerivAt_f' h.two_le 1 M hr0
  have hD := hasDerivAt_fd h.two_le M hr0
  -- the derivatives of `T`, `b`, `P`, `G`, `R`
  have t1 : T' r = (n * r * a r - n * T r - w * r * P r) / r := by rw [eq_div_iff hr0]; linear_combination hm.div_t r hr
  have t2 : b' r = (w * r ^ 2 * a r - 2 * f n 1 M r * G r - (((n : ℝ) + 2) * r * f n 1 M r ^ 2 + r ^ 2 * f n 1 M r * fd n M r) * b r)
      / (r ^ 2 * f n 1 M r ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hr0) (pow_ne_zero 2 hf))]; linear_combination hm.div_i r hr
  have t3 : P' r = (fdd n M r * dφ n M w P a G r + fd n M r * ((w * dσ n M w P a G r - n * f n 1 M r * G r) / f n 1 M r)
      - 2 * w * ((T r + fd n M r * dσ n M w P a G r - w * dφ n M w P a G r) / f n 1 M r) - fd n M r * P r) / f n 1 M r := by
    have e1 := hF.fun_mul (hm.dP r hr)
    have e2 := (hD.fun_mul hφ).fun_sub (hσ.const_mul (2 * w))
    have e3 : (fun s => f n 1 M s * P s) =ᶠ[𝓝 r] fun s => fd n M s * dφ n M w P a G s - 2 * w * dσ n M w P a G s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using fP_eq (w := w) h P a G hs
    have e4 := e1.unique (e2.congr_of_eventuallyEq e3)
    rw [eq_div_iff hf]
    linear_combination e4
  have t4 : G' r = ((w * dσ n M w P a G r - n * f n 1 M r * G r) / f n 1 M r - G r - dq n M w P a G r
      - r * ((r ^ 2 * f n 1 M r * b r - dφ n M w P a G r) / (r ^ 2 * f n 1 M r))) / r := by
    have e1 : HasDerivAt (dφ n M w P a G) _ r := (hasDerivAt_id' r).fun_mul ((hm.dG r hr).fun_add hq)
    have e2 := hφ.unique e1
    rw [eq_div_iff hr0]
    linear_combination -e2
  have t5 : R' r = 2 * ((r * f n 1 M r * fd n M r * (P r - R r) + 2 * w * r * T r + 2 * n * r * f n 1 M r ^ 2 * b r - 2 * f n 1 M r ^ 2 * (n * R r - 2 * n * G r))
      / (2 * r * f n 1 M r ^ 2)) + P' r + 2 * n * G' r := by
    have e1 : R' r = (r * f n 1 M r * fd n M r * (P r - R r) + 2 * w * r * T r + 2 * n * r * f n 1 M r ^ 2 * b r - 2 * f n 1 M r ^ 2 * (n * R r - 2 * n * G r))
        / (2 * r * f n 1 M r ^ 2) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hr0) (pow_ne_zero 2 hf))]; linear_combination hm.div_r r hr
    have e2 := ((hm.dP r hr).fun_add (hm.dR r hr)).fun_add ((hm.dG r hr).const_mul (2 * (n : ℝ)))
    have e3 : (fun s => P s + R s + 2 * (n : ℝ) * G s) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using hm.trace s hs
    have e4 := e2.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq e3)
    rw [← e1]
    linear_combination -e4
  obtain ⟨v, _, v2, v3, v4⟩ := background n M hr0
  have b1 : fd n M r = (2 * r ^ 2 + ((n : ℝ) - 1) * (r ^ 2 + 1 - f n 1 M r)) / r := by rw [eq_div_iff hr0, v2, v4]; ring
  have b2 : fdd n M r = (2 * r ^ 2 - (n : ℝ) * ((n : ℝ) - 1) * (r ^ 2 + 1 - f n 1 M r)) / r ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr0), v3, v4]; ring
  have k := dip_energy (n := (n : ℝ)) hr0 hf b1 b2 g1 g2 g3 g4 rfl rfl rfl t1 t2 t3 t4 t5
  -- the product rule
  have hA := (((hm.dT r hr).fun_mul hσ).fun_add ((hD.fun_mul (hσ.fun_pow 2)).div_const 2)).fun_sub ((hφ.fun_mul hσ).const_mul w)
  have hN := ((((hA.fun_div hF hf).fun_add (((hm.dR r hr).fun_mul hφ).div_const 2)).fun_add
    ((((hasDerivAt_id' r).fun_mul hF).fun_mul (hq.fun_pow 2)).const_mul (n : ℝ))).fun_add
    ((((dsq r).fun_mul hF).fun_mul (hm.db r hr)).fun_mul hq |>.const_mul (n : ℝ))).fun_sub ((hq.fun_mul hφ).const_mul (n : ℝ))
  refine HasDerivAt.congr_deriv (f := dE n M w P R T a b G) ((hasDerivAt_pow' n hr0).fun_mul hN) ?_
  rw [← k, dipN]
  push_cast
  ring

/-! ### The two ends -/

/-- Near `r_h`: if `P, G` are bounded and `a, w G = O(√f)`, then `F` is bounded. -/
theorem dF_bounded (h : Hole n 1 M rh) (hP : P =O[𝓝[>] rh] fun _ => (1 : ℝ)) (hG : G =O[𝓝[>] rh] fun _ => (1 : ℝ))
    (ha : a =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r)) (hwG : (fun r => w * G r) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r)) :
    ∃ B, ∀ᶠ r in 𝓝[>] rh, dF n M w P a G r ≤ B := by
  have h0 := h.rh_pos.ne'
  -- functions that are continuous at `r_h` are bounded near it
  have hc : ∀ {u : ℝ → ℝ}, ContinuousAt u rh → u =O[𝓝[>] rh] fun _ => (1 : ℝ) := fun hu =>
    (hu.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have cf : ContinuousAt (f n 1 M) rh := (hasDerivAt_f' h.two_le 1 M h0).continuousAt
  have cd : ContinuousAt (fd n M) rh := (hasDerivAt_fd h.two_le M h0).continuousAt
  have cr : ContinuousAt (fun r : ℝ => r) rh := continuousAt_id
  have cW : ContinuousAt (fun r => (2 * w ^ 2 * r ^ 2 + r * fd n M r)⁻¹) rh :=
    ((continuousAt_const.mul (cr.pow 2)).add (cr.mul cd)).inv₀ (weight_pos h w le_rfl).ne'
  have hs1 : (fun r => Real.sqrt (f n 1 M r)) =O[𝓝[>] rh] fun _ => (1 : ℝ) := hc (Real.continuous_sqrt.continuousAt.comp cf)
  -- a bounded function times `O(√f)`
  have hmul : ∀ {u v : ℝ → ℝ}, ContinuousAt u rh → v =O[𝓝[>] rh] (fun r => Real.sqrt (f n 1 M r)) →
      (fun r => u r * v r) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r) := by
    intro u v hu hv
    simpa only [one_mul] using (hc hu).mul hv
  have hfP : (fun r => f n 1 M r * P r) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r) := by
    have e1 : (fun r => Real.sqrt (f n 1 M r) * P r) =O[𝓝[>] rh] fun _ => (1 : ℝ) := by simpa only [one_mul] using hs1.mul hP
    have e2 := (isBigO_refl (fun r => Real.sqrt (f n 1 M r)) (𝓝[>] rh)).mul e1
    simp only [mul_one] at e2
    refine e2.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← mul_assoc, Real.mul_self_sqrt (h.f_pos hr).le]
  -- `s = G + q`
  have hs : (fun r => G r + dq n M w P a G r) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r) := by
    have e1 := hmul cW ((hfP.add (hmul (u := fun r => 2 * w * r ^ 2) (continuousAt_const.mul (cr.pow 2)) ha)).add
      (hmul (u := fun r => 2 * w * r ^ 2) (continuousAt_const.mul (cr.pow 2)) hwG))
    refine e1.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hW := (weight_pos h w (le_of_lt (show rh < r from hr))).ne'
    have hq := dq_eq (w := w) h P a G hr
    refine mul_left_cancel₀ hW ?_
    rw [mul_inv_cancel_left₀ hW]
    linear_combination -hq
  have hφ : (dφ n M w P a G) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r) := hmul cr hs
  have hσ : (dσ n M w P a G) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r) := by
    have e1 := hmul (cr.pow 2) ((ha.add hwG).add (hs.const_mul_left (-w)))
    refine e1.congr_left fun r => ?_
    show r ^ 2 * (a r + w * G r + -w * (G r + dq n M w P a G r)) = r ^ 2 * (a r - w * dq n M w P a G r)
    ring
  have hrq : (fun r => r * dq n M w P a G r) =O[𝓝[>] rh] fun _ => (1 : ℝ) := by
    have e1 := (hc cr).mul ((hs.trans hs1).add (hG.const_mul_left (-1)))
    simp only [mul_one] at e1
    exact e1.congr_left fun r => by ring
  have key : ∀ {u : ℝ → ℝ}, u =O[𝓝[>] rh] (fun r => Real.sqrt (f n 1 M r)) → (fun r => u r ^ 2 / f n 1 M r) =O[𝓝[>] rh] fun _ => (1 : ℝ) := by
    intro u hu
    obtain ⟨C, hC⟩ := hu.bound
    refine IsBigO.of_bound (C ^ 2) ?_
    filter_upwards [hC, self_mem_nhdsWithin] with r h1 h2
    have hf := h.f_pos h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    show ‖u r ^ 2 / f n 1 M r‖ ≤ C ^ 2 * ‖(1 : ℝ)‖
    rw [norm_one, mul_one, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hf.le), div_le_iff₀ hf]
    calc u r ^ 2 = |u r| ^ 2 := (sq_abs _).symm
      _ ≤ (C * Real.sqrt (f n 1 M r)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C ^ 2 * f n 1 M r := by rw [mul_pow, Real.sq_sqrt hf.le]
  have hF : (dF n M w P a G) =O[𝓝[>] rh] fun _ => (1 : ℝ) := by
    have e1 := hrq.mul hrq
    simp only [mul_one] at e1
    refine (((key hσ).add (key hφ)).add (e1.const_mul_left (n : ℝ))).congr_left fun r => ?_
    show dσ n M w P a G r ^ 2 / f n 1 M r + dφ n M w P a G r ^ 2 / f n 1 M r + (n : ℝ) * (r * dq n M w P a G r * (r * dq n M w P a G r)) = dF n M w P a G r
    rw [dF]; ring
  obtain ⟨C, hC⟩ := hF.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with r h1
  rw [norm_one, mul_one] at h1
  exact (Real.le_norm_self _).trans h1

/-- At infinity: if `r P`, `r a`, `r G → 0`, then `F → 0`. -/
theorem dF_tendsto (h : Hole n 1 M rh) (iP : Tendsto (fun r => r * P r) atTop (𝓝 0)) (ia : Tendsto (fun r => r * a r) atTop (𝓝 0))
    (iG : Tendsto (fun r => r * G r) atTop (𝓝 0)) : Tendsto (dF n M w P a G) atTop (𝓝 0) := by
  have hf1 := f_div_tendsto h.two_le 1 M
  have hk : Tendsto (fun r => 2 * w ^ 2 + (r / fd n M r)⁻¹) atTop (𝓝 (2 * w ^ 2 + (1 / 2 : ℝ)⁻¹)) :=
    ((rho_tendsto h.two_le M).inv₀ (by norm_num)).const_add _
  have hk0 : 2 * w ^ 2 + (1 / 2 : ℝ)⁻¹ ≠ 0 := by
    have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [h2]; positivity
  -- `r (G + q)`
  have hs : Tendsto (fun r => r * (G r + dq n M w P a G r)) atTop (𝓝 0) := by
    have e1 := (((hf1.mul iP).add (ia.const_mul (2 * w))).add (iG.const_mul (2 * w ^ 2))).div hk hk0
    simp only [mul_zero, add_zero, zero_div] at e1
    refine e1.congr' ?_
    filter_upwards [eventually_gt_atTop rh] with r hr
    have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
    have hW := (weight_pos h w hr.le).ne'
    have hq := dq_eq (w := w) h P a G hr
    have e2 : 2 * w ^ 2 + (r / fd n M r)⁻¹ = (2 * w ^ 2 * r ^ 2 + r * fd n M r) / r ^ 2 := by
      have e3 : fd n M r / r * r = fd n M r := div_mul_cancel₀ _ hr0
      rw [inv_div, eq_div_iff (pow_ne_zero 2 hr0)]
      linear_combination r * e3
    show (f n 1 M r / r ^ 2 * (r * P r) + 2 * w * (r * a r) + 2 * w ^ 2 * (r * G r)) / (2 * w ^ 2 + (r / fd n M r)⁻¹) = r * (G r + dq n M w P a G r)
    rw [e2, div_eq_iff (div_ne_zero hW (pow_ne_zero 2 hr0))]
    have hi : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr0)
    linear_combination (-(r * (r ^ 2)⁻¹)) * hq - (2 * w * r * a r + 2 * w ^ 2 * r * G r) * hi
  have hq0 : Tendsto (fun r => r * dq n M w P a G r) atTop (𝓝 0) := by
    have e1 := hs.sub iG
    rw [sub_zero] at e1
    exact e1.congr fun r => by ring
  have hσ : Tendsto (fun r => r * (a r - w * dq n M w P a G r)) atTop (𝓝 0) := by
    have e1 := ia.sub (hq0.const_mul w)
    rw [mul_zero, sub_zero] at e1
    exact e1.congr fun r => by ring
  have hinv : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have e1 := (((hσ.pow 2).add ((hs.pow 2).mul hinv)).div hf1 one_ne_zero).add ((hq0.pow 2).const_mul (n : ℝ))
  have e2 : (((0 : ℝ) ^ 2 + 0 ^ 2 * 0) / 1 + (n : ℝ) * 0 ^ 2) = 0 := by simp
  rw [e2] at e1
  refine e1.congr' ?_
  filter_upwards [eventually_gt_atTop rh] with r hr
  have hr0 : r ≠ 0 := (h.rh_pos.trans hr).ne'
  have hf := (h.f_pos hr).ne'
  show ((r * (a r - w * dq n M w P a G r)) ^ 2 + (r * (G r + dq n M w P a G r)) ^ 2 * (r ^ 2)⁻¹) / (f n 1 M r / r ^ 2) + (n : ℝ) * (r * dq n M w P a G r) ^ 2
    = dF n M w P a G r
  rw [dF, dσ, dφ]
  field_simp <;> ring

/-- No real solution. -/
theorem DipoleReal.zero (h : Hole n 1 M rh) (hm : DipoleReal n M rh w P P' R R' T T' a a' b b' G G') (hP : P =O[𝓝[>] rh] fun _ => (1 : ℝ))
    (hG : G =O[𝓝[>] rh] fun _ => (1 : ℝ)) (ha : a =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r))
    (hwG : (fun r => w * G r) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r)) (iP : Tendsto (fun r => r * P r) atTop (𝓝 0))
    (ia : Tendsto (fun r => r * a r) atTop (𝓝 0)) (iG : Tendsto (fun r => r * G r) atTop (𝓝 0)) :
    ∀ r, rh < r → P r = 0 ∧ R r = 0 ∧ T r = 0 ∧ a r = 0 ∧ b r = 0 ∧ G r = 0 := by
  have hpos : ∀ r, rh < r → 0 < r := fun r hr => h.rh_pos.trans hr
  obtain ⟨B, hB⟩ := dF_bounded h hP hG ha hwG
  obtain ⟨L, hL⟩ := linear_bound (P := fun r => r ^ n * f n 1 M r) ((hasDerivAt_pow' n h.rh_pos.ne').fun_mul (hasDerivAt_f' h.two_le 1 M h.rh_pos.ne'))
    (show rh ^ n * f n 1 M rh = 0 by rw [h.zero, mul_zero])
  have hF : ∀ r, rh < r → dF n M w P a G r = 0 := by
    refine subharmonic_zero (W := fun r => r ^ n * f n 1 M r / 2) (L := L / 2) (B := B) (fun r hr => ?_) (fun r hr => hm.hasDerivAt_F h hr)
      (fun r hr => hm.hasDerivAt_E h hr) (fun r hr => ?_) (fun r hr => ?_) ?_ hB (dF_tendsto h iP ia iG)
    · have := hpos r hr
      have := h.f_pos hr
      show 0 < r ^ n * f n 1 M r / 2
      positivity
    · have := hpos r hr
      have := h.f_pos hr
      rw [dipD]; positivity
    · have := h.f_pos hr
      rw [dF]; positivity
    · filter_upwards [hL] with r h1
      have h2 : r ^ n * f n 1 M r ≤ L * (r - rh) := h1
      show r ^ n * f n 1 M r / 2 ≤ L / 2 * (r - rh)
      linarith
  -- so `ξ = 0`
  have hz : ∀ r, rh < r → dσ n M w P a G r = 0 ∧ dφ n M w P a G r = 0 ∧ dq n M w P a G r = 0 := by
    intro r hr
    have hr0 := hpos r hr
    have hf := h.f_pos hr
    have hn : (0 : ℝ) < n := by have := h.n_ge; linarith
    have h1 := hF r hr
    rw [dF] at h1
    have h2 : 0 ≤ (dσ n M w P a G r ^ 2 + dφ n M w P a G r ^ 2) / f n 1 M r := by positivity
    have h3 : 0 ≤ (n : ℝ) * (r ^ 2 * dq n M w P a G r ^ 2) := by positivity
    have h4 : (dσ n M w P a G r ^ 2 + dφ n M w P a G r ^ 2) / f n 1 M r = 0 := by linarith
    have h5 : (n : ℝ) * (r ^ 2 * dq n M w P a G r ^ 2) = 0 := by linarith
    have h6 := (div_eq_zero_iff.1 h4).resolve_right hf.ne'
    have h7 := sq_nonneg (dσ n M w P a G r)
    have h8 := sq_nonneg (dφ n M w P a G r)
    refine ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith), ?_⟩
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hn.ne')).resolve_left (pow_ne_zero 2 hr0.ne'))
  -- a function that vanishes for `r > r_h` has derivative zero there
  have hdz : ∀ {g : ℝ → ℝ} {g' r : ℝ}, (∀ s, rh < s → g s = 0) → rh < r → HasDerivAt g g' r → g' = 0 := by
    intro g g' r h1 hr hd
    have h2 : g =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by filter_upwards [Ioi_mem_nhds hr] with s hs using h1 s hs
    exact hd.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h2)
  intro r hr
  have hr0 := (hpos r hr).ne'
  have hf := (h.f_pos hr).ne'
  obtain ⟨z1, z2, z3⟩ := hz r hr
  obtain ⟨g1, g2, g3, g4, _⟩ := hm.relations h hr
  have hG0 : G r = 0 := by rw [g1, z2, z3]; simp
  have ha0 : a r = 0 := by rw [g2, z1, z3]; simp
  have hP0 : P r = 0 := by rw [g3, z1, z2]; simp
  have hR0 : R r = 0 := by rw [g4, hP0, hG0]; simp
  have hb0 : b r = 0 := by
    have h1 := hdz (fun s hs => (hz s hs).2.2) hr (hm.hasDerivAt_q h hr)
    have h2 := (div_eq_zero_iff.1 h1).resolve_right (mul_ne_zero hr0 hf)
    rw [hG0, z3, add_zero, sub_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hr0 hf)
  have hT0 : T r = 0 := by
    have h1 := hdz (fun s hs => (hz s hs).1) hr (hm.hasDerivAt_σ h hr)
    have h2 := (div_eq_zero_iff.1 h1).resolve_right hf
    rw [z1, z2, mul_zero, mul_zero, add_zero, sub_zero] at h2
    exact h2
  exact ⟨hP0, hR0, hT0, ha0, hb0, hG0⟩

/-! ### The theorem -/

/-- The perturbation `e^{iwt}` times `h_tt = f P S`, `h_tr = (T/f) S`, `h_rr = (R/f) S`, `h_ti = r² a ∂_i S`, `h_ri = r² b ∂_i S`, `h_ij = 2 r² G γ_ij S` with
`∇_i ∇_j S = -γ_ij S` satisfies `tr h = 0`, `div h = 0` and three of the linearised Einstein equations: the components `tr`, `ri`, and the combination of `tt`, `rr` and the
trace along the sphere that contains no second derivatives. All are multiplied by powers of `r` and `f`. The program `check_dipole.py` derives them from the full metric. -/
structure DipoleMode (n : ℕ) (M rh w : ℝ) (P P' R R' T T' a a' b b' G G' : ℝ → ℂ) : Prop where
  dP : ∀ r, rh < r → HasDerivAt P (P' r) r
  dR : ∀ r, rh < r → HasDerivAt R (R' r) r
  dT : ∀ r, rh < r → HasDerivAt T (T' r) r
  da : ∀ r, rh < r → HasDerivAt a (a' r) r
  db : ∀ r, rh < r → HasDerivAt b (b' r) r
  dG : ∀ r, rh < r → HasDerivAt G (G' r) r
  trace : ∀ r, rh < r → P r + R r + 2 * (n : ℂ) * G r = 0
  div_t : ∀ r, rh < r → (r : ℂ) * T' r + (n : ℂ) * T r + I * (w : ℂ) * (r : ℂ) * P r - (n : ℂ) * (r : ℂ) * a r = 0
  div_r : ∀ r, rh < r → 2 * (f n 1 M r : ℂ) ^ 2 * ((r : ℂ) * R' r + (n : ℂ) * R r - 2 * (n : ℂ) * G r)
    - (r : ℂ) * (f n 1 M r : ℂ) * (fd n M r : ℂ) * (P r - R r) + 2 * I * (w : ℂ) * (r : ℂ) * T r - 2 * (n : ℂ) * (r : ℂ) * (f n 1 M r : ℂ) ^ 2 * b r = 0
  div_i : ∀ r, rh < r → (r : ℂ) ^ 2 * (f n 1 M r : ℂ) ^ 2 * b' r
    + (((n : ℂ) + 2) * (r : ℂ) * (f n 1 M r : ℂ) ^ 2 + (r : ℂ) ^ 2 * (f n 1 M r : ℂ) * (fd n M r : ℂ)) * b r + I * (w : ℂ) * (r : ℂ) ^ 2 * a r
    + 2 * (f n 1 M r : ℂ) * G r = 0
  ein_tr : ∀ r, rh < r → T r - I * (w : ℂ) * (r : ℂ) ^ 2 * (f n 1 M r : ℂ) * b r - (f n 1 M r : ℂ) * (2 * (r : ℂ) * a r + (r : ℂ) ^ 2 * a' r)
    + (r : ℂ) ^ 2 * (fd n M r : ℂ) * a r - I * (w : ℂ) * (r : ℂ) * (2 * (f n 1 M r : ℂ) * (G r + (r : ℂ) * G' r) - (r : ℂ) * (fd n M r : ℂ) * G r
    - (f n 1 M r : ℂ) * R r) = 0
  ein_ri : ∀ r, rh < r → 2 * (r : ℂ) * (f n 1 M r : ℂ) ^ 2 * P' r - 2 * I * (w : ℂ) * (r : ℂ) * T r
    - (r : ℂ) * (f n 1 M r : ℂ) * (fd n M r : ℂ) * (R r - P r) - 2 * ((n : ℂ) - 1) * (f n 1 M r : ℂ) ^ 2 * R r - 2 * (f n 1 M r : ℂ) ^ 2 * P r
    + 4 * ((n : ℂ) - 1) * (r : ℂ) * (f n 1 M r : ℂ) ^ 2 * G' r - 2 * I * (w : ℂ) * (r : ℂ) ^ 3 * (f n 1 M r : ℂ) * a' r
    + (4 * ((n : ℂ) - 1) * (r : ℂ) * (f n 1 M r : ℂ) ^ 2 - 2 * (w : ℂ) ^ 2 * (r : ℂ) ^ 3 * (f n 1 M r : ℂ)) * b r = 0
  ein_rr : ∀ r, rh < r → 2 * ((n : ℂ) - 1) * (f n 1 M r : ℂ) ^ 2 * (R r - 2 * (r : ℂ) * G' r)
    + 2 * (r : ℂ) * (f n 1 M r : ℂ) * (fd n M r : ℂ) * (R r - (r : ℂ) * G' r) + 2 * (f n 1 M r : ℂ) * P r - 2 * (r : ℂ) * (f n 1 M r : ℂ) ^ 2 * P' r
    + 4 * (w : ℂ) ^ 2 * (r : ℂ) ^ 2 * G r + 4 * I * (w : ℂ) * (r : ℂ) * T r - 4 * I * (w : ℂ) * (r : ℂ) ^ 2 * a r
    - (2 * (r : ℂ) ^ 2 * (f n 1 M r : ℂ) * (fd n M r : ℂ) + 4 * ((n : ℂ) - 1) * (r : ℂ) * (f n 1 M r : ℂ) ^ 2) * b r = 0

section complex
variable {P P' R R' T T' a a' b b' G G' : ℝ → ℂ}

/-- A multiple of a mode is a mode. -/
theorem DipoleMode.const_mul (hm : DipoleMode n M rh w P P' R R' T T' a a' b b' G G') (c : ℂ) :
    DipoleMode n M rh w (fun r => c * P r) (fun r => c * P' r) (fun r => c * R r) (fun r => c * R' r) (fun r => c * T r) (fun r => c * T' r)
      (fun r => c * a r) (fun r => c * a' r) (fun r => c * b r) (fun r => c * b' r) (fun r => c * G r) (fun r => c * G' r) where
  dP := fun r hr => (hm.dP r hr).const_mul c
  dR := fun r hr => (hm.dR r hr).const_mul c
  dT := fun r hr => (hm.dT r hr).const_mul c
  da := fun r hr => (hm.da r hr).const_mul c
  db := fun r hr => (hm.db r hr).const_mul c
  dG := fun r hr => (hm.dG r hr).const_mul c
  trace := fun r hr => by beta_reduce; linear_combination c * hm.trace r hr
  div_t := fun r hr => by beta_reduce; linear_combination c * hm.div_t r hr
  div_r := fun r hr => by beta_reduce; linear_combination c * hm.div_r r hr
  div_i := fun r hr => by beta_reduce; linear_combination c * hm.div_i r hr
  ein_tr := fun r hr => by beta_reduce; linear_combination c * hm.ein_tr r hr
  ein_ri := fun r hr => by beta_reduce; linear_combination c * hm.ein_ri r hr
  ein_rr := fun r hr => by beta_reduce; linear_combination c * hm.ein_rr r hr

/-- The real parts of `P, R, b, G` and the imaginary parts of `T, a` solve the real system. -/
theorem DipoleMode.real_part (hm : DipoleMode n M rh w P P' R R' T T' a a' b b' G G') :
    DipoleReal n M rh w (fun r => (P r).re) (fun r => (P' r).re) (fun r => (R r).re) (fun r => (R' r).re) (fun r => (T r).im) (fun r => (T' r).im)
      (fun r => (a r).im) (fun r => (a' r).im) (fun r => (b r).re) (fun r => (b' r).re) (fun r => (G r).re) (fun r => (G' r).re) where
  dP := fun r hr => Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hm.dP r hr)
  dR := fun r hr => Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hm.dR r hr)
  dT := fun r hr => Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hm.dT r hr)
  da := fun r hr => Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hm.da r hr)
  db := fun r hr => Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hm.db r hr)
  dG := fun r hr => Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hm.dG r hr)
  trace := by
    intro r hr
    have e : ((1 : ℝ) : ℂ) * P r + ((1 : ℝ) : ℂ) * R r + ((2 * n : ℝ) : ℂ) * G r = 0 := by push_cast; linear_combination hm.trace r hr
    have e1 := congrArg Complex.re e
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at e1
    beta_reduce
    linear_combination e1
  div_t := by
    intro r hr
    have e : ((r : ℝ) : ℂ) * T' r + ((n : ℝ) : ℂ) * T r + ((-(n * r) : ℝ) : ℂ) * a r + I * (((w * r : ℝ) : ℂ) * P r) = 0 := by
      push_cast; linear_combination hm.div_t r hr
    have e1 := congrArg Complex.im e
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.zero_im] at e1
    beta_reduce
    linear_combination e1
  div_r := by
    intro r hr
    have e : ((2 * f n 1 M r ^ 2 * r : ℝ) : ℂ) * R' r + ((2 * f n 1 M r ^ 2 * n + r * f n 1 M r * fd n M r : ℝ) : ℂ) * R r
        + ((-(4 * n * f n 1 M r ^ 2) : ℝ) : ℂ) * G r + ((-(r * f n 1 M r * fd n M r) : ℝ) : ℂ) * P r
        + ((-(2 * n * r * f n 1 M r ^ 2) : ℝ) : ℂ) * b r + I * (((2 * w * r : ℝ) : ℂ) * T r) = 0 := by
      push_cast; linear_combination hm.div_r r hr
    have e1 := congrArg Complex.re e
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.zero_re] at e1
    beta_reduce
    linear_combination e1
  div_i := by
    intro r hr
    have e : ((r ^ 2 * f n 1 M r ^ 2 : ℝ) : ℂ) * b' r + ((((n : ℝ) + 2) * r * f n 1 M r ^ 2 + r ^ 2 * f n 1 M r * fd n M r : ℝ) : ℂ) * b r
        + ((2 * f n 1 M r : ℝ) : ℂ) * G r + I * (((w * r ^ 2 : ℝ) : ℂ) * a r) = 0 := by
      push_cast; linear_combination hm.div_i r hr
    have e1 := congrArg Complex.re e
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.zero_re] at e1
    beta_reduce
    linear_combination e1
  ein_tr := by
    intro r hr
    have e : ((1 : ℝ) : ℂ) * T r + ((-(2 * f n 1 M r * r) + r ^ 2 * fd n M r : ℝ) : ℂ) * a r + ((-(f n 1 M r * r ^ 2) : ℝ) : ℂ) * a' r
        + I * (((-(w * r ^ 2 * f n 1 M r) : ℝ) : ℂ) * b r) + I * (((-(2 * w * r * f n 1 M r) + w * r ^ 2 * fd n M r : ℝ) : ℂ) * G r)
        + I * (((-(2 * w * r ^ 2 * f n 1 M r) : ℝ) : ℂ) * G' r) + I * (((w * r * f n 1 M r : ℝ) : ℂ) * R r) = 0 := by
      push_cast; linear_combination hm.ein_tr r hr
    have e1 := congrArg Complex.im e
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.zero_im] at e1
    beta_reduce
    linear_combination e1
  ein_ri := by
    intro r hr
    have e : ((2 * r * f n 1 M r ^ 2 : ℝ) : ℂ) * P' r + ((r * f n 1 M r * fd n M r - 2 * f n 1 M r ^ 2 : ℝ) : ℂ) * P r
        + ((-(r * f n 1 M r * fd n M r) - 2 * ((n : ℝ) - 1) * f n 1 M r ^ 2 : ℝ) : ℂ) * R r + ((4 * ((n : ℝ) - 1) * r * f n 1 M r ^ 2 : ℝ) : ℂ) * G' r
        + ((4 * ((n : ℝ) - 1) * r * f n 1 M r ^ 2 - 2 * w ^ 2 * r ^ 3 * f n 1 M r : ℝ) : ℂ) * b r
        + I * (((-(2 * w * r) : ℝ) : ℂ) * T r) + I * (((-(2 * w * r ^ 3 * f n 1 M r) : ℝ) : ℂ) * a' r) = 0 := by
      push_cast; linear_combination hm.ein_ri r hr
    have e1 := congrArg Complex.re e
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.zero_re] at e1
    beta_reduce
    linear_combination e1
  ein_rr := by
    intro r hr
    have e : ((2 * ((n : ℝ) - 1) * f n 1 M r ^ 2 + 2 * r * f n 1 M r * fd n M r : ℝ) : ℂ) * R r
        + ((-(4 * ((n : ℝ) - 1) * r * f n 1 M r ^ 2) - 2 * r ^ 2 * f n 1 M r * fd n M r : ℝ) : ℂ) * G' r + ((2 * f n 1 M r : ℝ) : ℂ) * P r
        + ((-(2 * r * f n 1 M r ^ 2) : ℝ) : ℂ) * P' r + ((4 * w ^ 2 * r ^ 2 : ℝ) : ℂ) * G r
        + ((-(2 * r ^ 2 * f n 1 M r * fd n M r + 4 * ((n : ℝ) - 1) * r * f n 1 M r ^ 2) : ℝ) : ℂ) * b r
        + I * (((4 * w * r : ℝ) : ℂ) * T r) + I * (((-(4 * w * r ^ 2) : ℝ) : ℂ) * a r) = 0 := by
      push_cast; linear_combination hm.ein_rr r hr
    have e1 := congrArg Complex.re e
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.zero_re] at e1
    beta_reduce
    linear_combination e1

/-- One half of the theorem: the real parts of `P, R, b, G` and the imaginary parts of `T, a` vanish. -/
theorem DipoleMode.half (h : Hole n 1 M rh) (hm : DipoleMode n M rh w P P' R R' T T' a a' b b' G G') (hP : P =O[𝓝[>] rh] fun _ => (1 : ℝ))
    (hG : G =O[𝓝[>] rh] fun _ => (1 : ℝ)) (ha : a =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r))
    (hG0 : w ≠ 0 → G =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r)) (iP : Tendsto (fun r : ℝ => (r : ℂ) * P r) atTop (𝓝 0))
    (ia : Tendsto (fun r : ℝ => (r : ℂ) * a r) atTop (𝓝 0)) (iG : Tendsto (fun r : ℝ => (r : ℂ) * G r) atTop (𝓝 0)) :
    ∀ r, rh < r → (P r).re = 0 ∧ (R r).re = 0 ∧ (T r).im = 0 ∧ (a r).im = 0 ∧ (b r).re = 0 ∧ (G r).re = 0 := by
  have ore : ∀ {u : ℝ → ℂ} {g : ℝ → ℝ}, u =O[𝓝[>] rh] g → (fun r => (u r).re) =O[𝓝[>] rh] g := fun hu =>
    (IsBigO.of_bound 1 (Eventually.of_forall fun r => by rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)).trans hu
  have oim : ∀ {u : ℝ → ℂ} {g : ℝ → ℝ}, u =O[𝓝[>] rh] g → (fun r => (u r).im) =O[𝓝[>] rh] g := fun hu =>
    (IsBigO.of_bound 1 (Eventually.of_forall fun r => by rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)).trans hu
  have tre : ∀ {u : ℝ → ℂ}, Tendsto (fun r : ℝ => (r : ℂ) * u r) atTop (𝓝 0) → Tendsto (fun r => r * (u r).re) atTop (𝓝 0) := by
    intro u hu
    have h1 := (Complex.continuous_re.tendsto 0).comp hu
    rw [Complex.zero_re] at h1
    exact h1.congr fun r => Complex.re_ofReal_mul r (u r)
  have tim : ∀ {u : ℝ → ℂ}, Tendsto (fun r : ℝ => (r : ℂ) * u r) atTop (𝓝 0) → Tendsto (fun r => r * (u r).im) atTop (𝓝 0) := by
    intro u hu
    have h1 := (Complex.continuous_im.tendsto 0).comp hu
    rw [Complex.zero_im] at h1
    exact h1.congr fun r => Complex.im_ofReal_mul r (u r)
  refine hm.real_part.zero h (ore hP) (ore hG) (oim ha) ?_ (tre iP) (tim ia) (tre iG)
  show (fun r => w * (G r).re) =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r)
  by_cases hw : w = 0
  · have e : (fun r => w * (G r).re) = fun _ => (0 : ℝ) := by funext r; rw [hw, zero_mul]
    rw [e]
    exact IsBigO.of_bound 0 (Eventually.of_forall fun r => by simp)
  · exact (ore (hG0 hw)).const_mul_left w

/-- **No scalar mode with `l = 1` on the round sphere.** Let `h` be such a perturbation with real frequency `w` (`DipoleMode`), for any `n ≥ 2` and any mass with a simple
horizon. Assume

* at `r = r_h`: `P` and `G` are bounded, `a = O(√f)`, and `G = O(√f)` if `w ≠ 0`. This holds for every `h` that is smooth at `r = r_h`: `P` is a component of `h` in an
  orthonormal frame, `r² a/√f` is the component of `h(∂_t/√f, ·)` along the sphere, and a smooth function with nonzero frequency vanishes at the centre of the disc, where
  `√f` is comparable to the distance;
* at infinity: `r P`, `r a`, `r G → 0`. This holds for every `h` in `L²`, by the decay lemma of the paper (a theorem of Lee).

Then `h = 0`. -/
theorem no_dipole_mode (h : Hole n 1 M rh) (hm : DipoleMode n M rh w P P' R R' T T' a a' b b' G G') (hP : P =O[𝓝[>] rh] fun _ => (1 : ℝ))
    (hG : G =O[𝓝[>] rh] fun _ => (1 : ℝ)) (ha : a =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r))
    (hG0 : w ≠ 0 → G =O[𝓝[>] rh] fun r => Real.sqrt (f n 1 M r)) (iP : Tendsto (fun r : ℝ => (r : ℂ) * P r) atTop (𝓝 0))
    (ia : Tendsto (fun r : ℝ => (r : ℂ) * a r) atTop (𝓝 0)) (iG : Tendsto (fun r : ℝ => (r : ℂ) * G r) atTop (𝓝 0)) :
    ∀ r, rh < r → P r = 0 ∧ R r = 0 ∧ T r = 0 ∧ a r = 0 ∧ b r = 0 ∧ G r = 0 := by
  have h1 := hm.half h hP hG ha hG0 iP ia iG
  have hc : ∀ {u : ℝ → ℂ}, Tendsto (fun r : ℝ => (r : ℂ) * u r) atTop (𝓝 0) → Tendsto (fun r : ℝ => (r : ℂ) * (-I * u r)) atTop (𝓝 0) := by
    intro u hu
    have h2 := hu.const_mul (-I)
    rw [mul_zero] at h2
    exact h2.congr fun r => by ring
  have h2 := (hm.const_mul (-I)).half h (hP.const_mul_left (-I)) (hG.const_mul_left (-I)) (ha.const_mul_left (-I)) (fun hw => (hG0 hw).const_mul_left (-I))
    (hc iP) (hc ia) (hc iG)
  have ere : ∀ z : ℂ, (-I * z).re = z.im := fun z => by simp
  have eim : ∀ z : ℂ, (-I * z).im = -z.re := fun z => by simp
  intro r hr
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h1 r hr
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h2 r hr
  exact ⟨Complex.ext p1 ((ere (P r)).symm.trans q1), Complex.ext p2 ((ere (R r)).symm.trans q2), Complex.ext (neg_eq_zero.1 ((eim (T r)).symm.trans q3)) p3,
    Complex.ext (neg_eq_zero.1 ((eim (a r)).symm.trans q4)) p4, Complex.ext p5 ((ere (b r)).symm.trans q5), Complex.ext p6 ((ere (G r)).symm.trans q6)⟩

end complex

end Kottler
