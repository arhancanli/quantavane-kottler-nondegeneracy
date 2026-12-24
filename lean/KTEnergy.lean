import KTPositivity

/-!
# The energy function

For a solution of `(p u')' = Q u` put `En = p u' u + Wd u²` with `Wd = f α / (r^(n-1) H²)`. Its derivative is a sum of squares
with nonnegative coefficients (`hasDerivAt_En`), so `En` is monotone.
-/

open Set Filter
open scoped Topology

namespace Kottler

/-- `(u, u')` solves the radial equation `(p u')' = (q + w²/(f r^(n-2) H²)) u` for `r > r_h`. -/
structure RadialSolution (n : ℕ) (K M rh k2 w : ℝ) (u u' : ℝ → ℝ) : Prop where
  du : ∀ r, rh < r → HasDerivAt u (u' r) r
  eq : ∀ r, rh < r → HasDerivAt (fun r => p n K M k2 r * u' r) (Q n K M k2 w r * u r) r

/-- The weight in the energy. -/
noncomputable def Wd (n : ℕ) (K M k2 A r : ℝ) : ℝ := f n K M r * al K A r / (r ^ (n - 1) * H n K M k2 r ^ 2)

/-- The energy. -/
noncomputable def En (n : ℕ) (K M k2 A : ℝ) (u u' : ℝ → ℝ) (r : ℝ) : ℝ :=
  p n K M k2 r * u' r * u r + Wd n K M k2 A r * u r ^ 2

variable {n : ℕ} {K M rh k2 A w : ℝ}

theorem hasDerivAt_al {r : ℝ} (hA : A = 0 ∨ K + r ^ 2 ≠ 0) :
    HasDerivAt (al K A) (-2 * r * al K A r / (K + r ^ 2)) r := by
  rcases hA with h | h
  · have e : al K A = fun _ => (0 : ℝ) := by funext s; simp [al, h]
    rw [e]; simpa using hasDerivAt_const r (0 : ℝ)
  · have h1 : HasDerivAt (fun r : ℝ => K + r ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r).const_add K
    refine HasDerivAt.congr_deriv (f := al K A) ((h1.inv h).const_mul A) ?_
    rw [al]; field_simp

theorem pow_split (hn : 2 ≤ n) (r : ℝ) : r ^ (n - 1) = r ^ (n - 2) * r ∧ r ^ n = r ^ (n - 2) * r ^ 2 := by
  constructor
  · rw [← pow_succ]; congr 1; omega
  · rw [← pow_add]; congr 1; omega

/-- The derivative of the weight: this is the formula (C) for the deformed potential. -/
theorem hasDerivAt_Wd (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hH : H n K M k2 r ≠ 0) (hA : A = 0 ∨ K + r ^ 2 ≠ 0) :
    HasDerivAt (Wd n K M k2 A) (C n K M k2 A r / (r ^ n * H n K M k2 r ^ 2)
      + p n K M k2 r * al K A r ^ 2 / r ^ 2 - q n K M k2 r) r := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hr0 := hr.ne'
  obtain ⟨e1, e2⟩ := pow_split hn r
  have hP : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr0
  have h1 := (hasDerivAt_f hn K M hr0).mul (hasDerivAt_al hA)
  have h2 := (hasDerivAt_pow' (n - 1) hr0).mul ((hasDerivAt_H hn K M k2 hr0).fun_pow 2)
  have h3 := h1.div h2 (mul_ne_zero (pow_ne_zero _ hr0) (pow_ne_zero 2 hH))
  refine HasDerivAt.congr_deriv (f := Wd n K M k2 A) h3 ?_
  have hx : 2 * M / r ^ (n - 1) = x n M r := rfl
  simp only [Pi.mul_apply, C, p, q, hx, f_eq, cast_pred hn]
  rw [e2, e1]
  obtain ⟨X, hX⟩ : ∃ X, X = x n M r := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = H n K M k2 r := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = r ^ (n - 2) := ⟨_, rfl⟩
  have hk : k2 = h + n * K - n * (n + 1) / 2 * X := by rw [hh, hX, H_eq]; ring
  rw [← hh] at hH ⊢
  rw [← hPd] at hP ⊢
  rw [← hX, hk]
  rcases hA with h0 | h0
  · have ha : al K A r = 0 := by simp [al, h0]
    rw [ha]
    field_simp
    ring
  · obtain ⟨a, ha⟩ : ∃ a, a = al K A r := ⟨_, rfl⟩
    rw [← ha]
    field_simp
    ring

/-- **The derivative of the energy.** -/
theorem hasDerivAt_En (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) (hA : A = 0 ∨ ∀ r, rh ≤ r → 0 < K + r ^ 2)
    {u u' : ℝ → ℝ} (hu : RadialSolution n K M rh k2 w u u') {r : ℝ} (hr : rh < r) :
    HasDerivAt (En n K M k2 A u u') (p n K M k2 r * (u' r + al K A r * u r / r) ^ 2
      + (C n K M k2 A r / (r ^ n * H n K M k2 r ^ 2) + w ^ 2 / (f n K M r * (r ^ (n - 2) * H n K M k2 r ^ 2))) * u r ^ 2) r := by
  have hr0 : 0 < r := h.rh_pos.trans hr
  have hH := (h.H_pos hk hk' hr.le).ne'
  have hA' : A = 0 ∨ K + r ^ 2 ≠ 0 := hA.imp id fun h1 => (h1 r hr.le).ne'
  have h1 := (hu.eq r hr).mul (hu.du r hr)
  have h2 := (hasDerivAt_Wd (A := A) h.two_le hr0 hH hA').mul ((hu.du r hr).fun_pow 2)
  refine HasDerivAt.congr_deriv (f := En n K M k2 A u u') (h1.add h2) ?_
  obtain ⟨e1, _⟩ := pow_split h.two_le r
  have hP : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr0.ne'
  have hW : Wd n K M k2 A r = p n K M k2 r * al K A r / r := by
    rw [Wd, p, e1]; field_simp
  simp only [Q, hW]
  push_cast
  field_simp
  ring

theorem p_pos (h : Hole n K M rh) (hk : 0 < k2) (hk' : n * K < k2) {r : ℝ} (hr : rh < r) : 0 < p n K M k2 r := by
  have hr0 : 0 < r := h.rh_pos.trans hr
  have := h.H_pos hk hk' hr.le
  have := h.f_pos hr
  unfold p; positivity

/-- A function with nonnegative derivative on a half line is monotone there. -/
theorem monotoneOn_Ioi {g g' : ℝ → ℝ} {S : ℝ} (hd : ∀ r, S < r → HasDerivAt g (g' r) r) (hp : ∀ r, S < r → 0 ≤ g' r) :
    MonotoneOn g (Ioi S) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi S) (fun r hr => (hd r hr).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]; exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; intro r hr; rw [(hd r hr).deriv]; exact hp r hr

end Kottler
