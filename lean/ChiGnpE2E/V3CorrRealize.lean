module

public import ChiGnpE2E.V3CorrEndpoint
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

/-!
# The Endpoint Window Is Not Empty (`V3CorrRealize`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Section 17.2 of Paper 13 v4 (Theorem 1.12(b)): for `p = c₀ / log log n` with any fixed `c₀ ≥ 2` there are
infinitely many `n` in the window (15) with `u = α₊`. The crossing argument is discrete: for a fixed size
`j` the quotient `μ_j / T` changes by a factor at most `e` when `n` increases by one, and `T ≤ μ_j ≤ e T`
is precise enough for the window. For fixed `1 ≤ c₀ < 2` the normal limit holds along every sequence
(`normal_fixed_c0`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- The density `c₀ / log log n`. -/
noncomputable def pc (c₀ : ℝ) (n : ℕ) : ℝ := c₀ / Real.log (Real.log n)

/-- Explicit largeness conditions along `p = c₀ / log log n`. -/
structure Big (c₀ : ℝ) (n : ℕ) : Prop where
  hℓ : 100 * c₀ + 100 ≤ Real.log (v3L n)
  hpow : Real.log (v3L n) ^ 100 ≤ v3L n
  hsq : 100 * c₀ ^ 2 ≤ Real.log (v3L n)

theorem big_mono {c₀ : ℝ} (hc : 0 < c₀) : ∃ M : ℕ, ∀ n ≥ M, Big c₀ n := by
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop (100 * c₀ + 100)
  have h1' := (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop (100 * c₀ ^ 2)
  have h2 : ∀ᶠ L : ℝ in atTop, Real.log L ^ 100 ≤ L := by
    have h3 : Tendsto (fun L : ℝ => Real.log L ^ 100 / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 100 one_ne_zero
    filter_upwards [h3.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      eventually_gt_atTop (0 : ℝ)] with L h4 h5
    have h6 : Real.log L ^ 100 / L ≤ 1 := h4
    rwa [div_le_one h5] at h6
  have := hc
  exact eventually_atTop.mp ((h1.and ((hL.eventually h2).and h1')).mono fun n h => ⟨h.1, h.2.1, h.2.2⟩)

namespace Big

variable {c₀ : ℝ} {n : ℕ}

theorem ℓ_pos (B : Big c₀ n) (hc : 0 < c₀) : 100 ≤ Real.log (v3L n) := by linarith [B.hℓ]

theorem L_pos (B : Big c₀ n) (hc : 0 < c₀) : 0 < v3L n :=
  (by have := B.ℓ_pos hc; positivity : 0 < Real.log (v3L n) ^ 100).trans_le B.hpow

theorem pc_eq (n : ℕ) : pc c₀ n = c₀ / Real.log (v3L n) := rfl

theorem p_bounds (B : Big c₀ n) (hc : 0 < c₀) : 0 < pc c₀ n ∧ pc c₀ n ≤ 1 / 100 := by
  have h := B.ℓ_pos hc
  rw [pc_eq]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [B.hℓ]

/-- `H` is between `ℓ / (2 c₀)` and `ℓ / c₀`. -/
theorem H_bounds (B : Big c₀ n) (hc : 0 < c₀) :
    Real.log (v3L n) / (2 * c₀) ≤ v3H (pc c₀ n) ∧ v3H (pc c₀ n) ≤ Real.log (v3L n) / c₀ ∧
      50 ≤ v3H (pc c₀ n) := by
  obtain ⟨p0, p1⟩ := B.p_bounds hc
  have h := B.ℓ_pos hc
  have hq := v3q_pos p0 (by linarith)
  have q1 := v3q_ge_p (p := pc c₀ n) (by linarith)
  have q2 := v3q_le_p_add_sq p0.le (by linarith)
  have q3 : v3q (pc c₀ n) ≤ 2 * pc c₀ n := by nlinarith
  have e1 : Real.log (v3L n) / c₀ = 1 / pc c₀ n := by rw [pc_eq, one_div_div]
  have e2 : Real.log (v3L n) / (2 * c₀) = 1 / (2 * pc c₀ n) := by
    rw [pc_eq]; field_simp
  have h1 : Real.log (v3L n) / (2 * c₀) ≤ v3H (pc c₀ n) := by
    rw [e2]; unfold v3H; exact one_div_le_one_div_of_le hq q3
  refine ⟨h1, ?_, ?_⟩
  · rw [e1]; unfold v3H; exact one_div_le_one_div_of_le p0 q1
  · refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]; linarith [B.hℓ]

/-- The triple `(n, ⌊n / s₀⌋, c₀ / log log n)` is admissible. -/
theorem sz (B : Big c₀ n) (hc : 1 ≤ c₀) : ∃ k, SZ n k (pc c₀ n) := by
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨p0, p1⟩ := B.p_bounds hc0
  obtain ⟨h1, h2, h3⟩ := B.H_bounds hc0
  have hℓ := B.ℓ_pos hc0
  have hL := B.L_pos hc0
  have hpow : v3H (pc c₀ n) ^ 100 ≤ v3L n := by
    refine le_trans (pow_le_pow_left₀ (by linarith) (h2.trans ?_) 100) B.hpow
    exact div_le_self (by linarith) hc
  -- a preliminary triple, to use the bounds on `s₀`; the class number is chosen afterwards
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with h' | h' <;> rw [h'] at hL <;> simp [v3L] at hL
  obtain ⟨s0, s1, s2⟩ := v3S0_spec hn2 p0 (show pc c₀ n < 1 by linarith)
  set s := v3S0 n (pc c₀ n)
  set H := v3H (pc c₀ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnL : (n : ℝ) = Real.exp (v3L n) := (Real.exp_log hn0).symm
  have hL100 : (100 : ℝ) ^ 100 ≤ v3L n := (pow_le_pow_left₀ (by norm_num) hℓ 100).trans B.hpow
  have hHL : H ≤ v3L n := by
    refine le_trans ?_ hpow
    calc H = H ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hs1 : 1 ≤ s := by
    by_contra hcc
    rw [not_le] at hcc
    have h4 : v3L n ≤ Real.log ((n : ℝ) / s) :=
      Real.log_le_log hn0 (by rw [le_div_iff₀ s0]; nlinarith)
    have : 1 ≤ 2 * H * v3L n := by
      have : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) hL100
      nlinarith
    have h5 : 2 * H * v3L n ≤ 2 * H * Real.log ((n : ℝ) / s) := by gcongr
    linarith
  have hsL : s ≤ 2 * v3L n ^ 2 := by
    have h4 : Real.log ((n : ℝ) / s) ≤ v3L n :=
      Real.log_le_log (by positivity) (div_le_self hn0.le hs1)
    have h5 : 0 ≤ Real.log ((n : ℝ) / s) := Real.log_nonneg (by rw [le_div_iff₀ s0]; linarith)
    calc s = 2 * H * Real.log ((n : ℝ) / s) := s2
      _ ≤ 2 * v3L n * v3L n := by gcongr
      _ = _ := by ring
  -- `n ≥ L⁶`
  have hn6 : 100 * v3L n ^ 6 ≤ n := by
    have h4 : v3L n ^ 7 / (7 : ℕ).factorial ≤ Real.exp (v3L n) :=
      Real.pow_div_factorial_le_exp _ hL.le 7
    rw [← hnL] at h4
    refine le_trans ?_ h4
    rw [le_div_iff₀ (by positivity)]
    have h5 : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [h5]
    have h6 : (504000 : ℝ) ≤ v3L n := le_trans (by norm_num) hL100
    have : v3L n ^ 7 = v3L n * v3L n ^ 6 := by ring
    rw [this]
    have := pow_pos hL 6
    nlinarith
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) hL100
  have hns : 2 ≤ (n : ℝ) / s := by
    rw [le_div_iff₀ s0]
    have : v3L n ^ 2 ≤ v3L n ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  set k := ⌊(n : ℝ) / s⌋₊ with hk
  have k1 : (k : ℝ) ≤ n / s := Nat.floor_le (by positivity)
  have k2 : (n : ℝ) / s < k + 1 := Nat.lt_floor_add_one _
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  refine ⟨k, p0, by linarith, by linarith, hpow, hk1, ?_⟩
  have hkn : (n : ℝ) / s / 2 ≤ k := by linarith
  rw [abs_le]
  have hsq : 0 < Real.sqrt (v3L n) := Real.sqrt_pos.mpr hL
  constructor
  · have h4 : s ≤ (n : ℝ) / k := by
      rw [le_div_iff₀ (by linarith)]
      rw [le_div_iff₀ s0] at k1; linarith
    have : 0 < 1 / Real.sqrt (v3L n) := by positivity
    linarith
  · have h4 : (n : ℝ) / k - s ≤ 2 * s ^ 2 / n := by
      have h5 : (n : ℝ) ≤ (k + 1) * s := by rw [div_lt_iff₀ s0] at k2; exact k2.le
      have h6 : (n : ℝ) / k - s ≤ s / k := by
        rw [div_sub' (by linarith : (k : ℝ) ≠ 0)]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      refine h6.trans ?_
      rw [div_le_div_iff₀ (by linarith) hn0]
      rw [div_div, div_le_iff₀ (by positivity)] at hkn
      nlinarith
    refine h4.trans ?_
    rw [div_le_div_iff₀ hn0 hsq, one_mul]
    have h7 : Real.sqrt (v3L n) ≤ v3L n := by
      rw [Real.sqrt_le_iff]; exact ⟨hL.le, by nlinarith⟩
    have h8 : s ^ 2 ≤ 4 * v3L n ^ 4 := by
      calc _ ≤ (2 * v3L n ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    calc 2 * s ^ 2 * Real.sqrt (v3L n) ≤ 2 * (4 * v3L n ^ 4) * v3L n := by gcongr
      _ = 8 * v3L n ^ 5 := by ring
      _ ≤ 100 * v3L n ^ 6 := by
          have : v3L n ^ 5 ≤ v3L n ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
          have := pow_pos hL 5; nlinarith
      _ ≤ _ := hn6

end Big

/-! ### Discrete continuity in `n` -/

/-- One step of `n` changes `ℓ = log log n` by at most `1 / n`. -/
theorem loglog_step {c₀ : ℝ} {n : ℕ} (hc : 0 < c₀) (B : Big c₀ n) :
    v3L n ≤ v3L (n + 1) ∧ v3L (n + 1) ≤ v3L n + 1 / n ∧
      Real.log (v3L n) ≤ Real.log (v3L (n + 1)) ∧
      Real.log (v3L (n + 1)) ≤ Real.log (v3L n) + 1 / n := by
  have hL := B.L_pos hc
  have hℓ := B.ℓ_pos hc
  have hn : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    unfold v3L at hL; rw [h0, Real.log_zero] at hL; exact lt_irrefl _ hL
  have h1 : v3L n ≤ v3L (n + 1) := Real.log_le_log hn (by push_cast; linarith)
  have h2 : v3L (n + 1) ≤ v3L n + 1 / n := by
    unfold v3L
    have h3 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n = Real.log (1 + 1 / n) := by
      rw [← Real.log_div (by positivity) hn.ne']; congr 1; push_cast; field_simp
    have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
    linarith
  have hL1 : 1 ≤ v3L n := by
    have := Real.log_le_sub_one_of_pos hL; linarith
  refine ⟨h1, h2, Real.log_le_log hL h1, ?_⟩
  have h3 : Real.log (v3L (n + 1)) - Real.log (v3L n) = Real.log (v3L (n + 1) / v3L n) :=
    (Real.log_div (hL.trans_le h1).ne' hL.ne').symm
  have h4 := Real.log_le_sub_one_of_pos (div_pos (hL.trans_le h1) hL)
  have h5 : v3L (n + 1) / v3L n - 1 ≤ 1 / n := by
    rw [sub_le_iff_le_add, div_le_iff₀ hL]
    have : 0 < 1 / (n : ℝ) := by positivity
    nlinarith
  linarith

theorem big_n {c₀ : ℝ} {n : ℕ} (hc : 1 ≤ c₀) (B : Big c₀ n) :
    10 ^ 60 ≤ (n : ℝ) ∧ v3L n ^ 100 ≤ n ∧ 10 ^ 60 ≤ v3L n := by
  obtain ⟨k, S⟩ := B.sz hc
  exact ⟨S.n_ge, S.Lpow_n (by norm_num), S.hL⟩

/-- One step of `n` changes `q` by at most `2 c₀ / n`, downwards, and `H` by at most `4 / n`, upwards. -/
theorem q_step {c₀ : ℝ} {n : ℕ} (hc : 1 ≤ c₀) (B : Big c₀ n) (B' : Big c₀ (n + 1)) :
    v3q (pc c₀ (n + 1)) ≤ v3q (pc c₀ n) ∧
    v3q (pc c₀ n) - v3q (pc c₀ (n + 1)) ≤ 2 * (c₀ / (Real.log (v3L n) * Real.log (v3L (n + 1)))) / n ∧
    v3H (pc c₀ n) ≤ v3H (pc c₀ (n + 1)) ∧ v3H (pc c₀ (n + 1)) - v3H (pc c₀ n) ≤ 2 / n := by
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨p0, p1⟩ := B.p_bounds hc0
  obtain ⟨p0', p1'⟩ := B'.p_bounds hc0
  obtain ⟨-, -, l1, l2⟩ := loglog_step hc0 B
  have hn := (big_n hc B).1
  have hn0 : (0 : ℝ) < n := by linarith
  have hℓ := B.ℓ_pos hc0
  have hℓ' := B'.ℓ_pos hc0
  set ℓ := Real.log (v3L n) with hℓd
  set ℓ' := Real.log (v3L (n + 1)) with hℓd'
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ0' : 0 < ℓ' := by linarith
  have hpd : pc c₀ n - pc c₀ (n + 1) = c₀ * (ℓ' - ℓ) / (ℓ * ℓ') := by
    rw [show pc c₀ n = c₀ / ℓ from rfl, show pc c₀ (n + 1) = c₀ / ℓ' from rfl]; field_simp
  have hpd0 : 0 ≤ pc c₀ n - pc c₀ (n + 1) := by
    rw [hpd]; exact div_nonneg (mul_nonneg hc0.le (by linarith)) (by positivity)
  have hpd1 : pc c₀ n - pc c₀ (n + 1) ≤ c₀ / (ℓ * ℓ') / n := by
    rw [hpd]
    calc c₀ * (ℓ' - ℓ) / (ℓ * ℓ') ≤ c₀ * (1 / n) / (ℓ * ℓ') := by gcongr; linarith
      _ = _ := by field_simp
  have hq := v3q_pos p0 (show pc c₀ n < 1 by linarith)
  have hq' := v3q_pos p0' (show pc c₀ (n + 1) < 1 by linarith)
  have q1 : v3q (pc c₀ (n + 1)) ≤ v3q (pc c₀ n) := by
    unfold v3q
    have := Real.log_le_log (show 0 < 1 - pc c₀ n by linarith) (show 1 - pc c₀ n ≤ 1 - pc c₀ (n + 1) by linarith)
    linarith
  have q2 : v3q (pc c₀ n) - v3q (pc c₀ (n + 1)) ≤ 2 * (pc c₀ n - pc c₀ (n + 1)) := by
    unfold v3q
    have h1 : 0 < 1 - pc c₀ n := by linarith
    have h2 : 0 < 1 - pc c₀ (n + 1) := by linarith
    have h3 := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne'] at h3
    have h4 : (1 - pc c₀ (n + 1)) / (1 - pc c₀ n) - 1 = (pc c₀ n - pc c₀ (n + 1)) / (1 - pc c₀ n) := by
      field_simp; ring
    have h5 : (pc c₀ n - pc c₀ (n + 1)) / (1 - pc c₀ n) ≤ 2 * (pc c₀ n - pc c₀ (n + 1)) := by
      rw [div_le_iff₀ h1]; nlinarith
    linarith
  have q3 : v3q (pc c₀ n) - v3q (pc c₀ (n + 1)) ≤ 2 * (c₀ / (ℓ * ℓ')) / n :=
    q2.trans (by linarith [show 2 * (c₀ / (ℓ * ℓ')) / (n : ℝ) = 2 * (c₀ / (ℓ * ℓ') / n) by ring])
  have h1 : v3H (pc c₀ n) ≤ v3H (pc c₀ (n + 1)) := one_div_le_one_div_of_le hq' q1
  refine ⟨q1, q3, h1, ?_⟩
  have b1 := (B.H_bounds hc0).2.1
  have b2 := (B'.H_bounds hc0).2.1
  have hH0 := v3H_pos p0 (show pc c₀ n < 1 by linarith)
  have hH0' := v3H_pos p0' (show pc c₀ (n + 1) < 1 by linarith)
  have e : v3H (pc c₀ (n + 1)) - v3H (pc c₀ n)
      = (v3q (pc c₀ n) - v3q (pc c₀ (n + 1))) * (v3H (pc c₀ n) * v3H (pc c₀ (n + 1))) := by
    unfold v3H; field_simp
  rw [e]
  calc _ ≤ 2 * (c₀ / (ℓ * ℓ')) / n * (ℓ / c₀ * (ℓ' / c₀)) := by
        refine mul_le_mul q3 (mul_le_mul b1 b2 hH0'.le (by positivity)) (by positivity) (by positivity)
    _ = 2 / n * (1 / c₀) := by field_simp
    _ ≤ 2 / n * 1 := by gcongr; rw [div_le_one hc0]; exact hc
    _ = _ := mul_one _

theorem T_form {c₀ : ℝ} {n : ℕ} (hc : 1 ≤ c₀) (B : Big c₀ n) :
    v3TwoLayerT n (pc c₀ n) = n * Real.exp (-(2 * v3H (pc c₀ n)))
      / (v3L n * (v3H (pc c₀ n) * Real.sqrt (v3H (pc c₀ n)))) := by
  obtain ⟨k, S⟩ := B.sz hc
  unfold v3TwoLayerT
  rw [S.rpow_three_half]; congr 3; ring

/-- `T` decreases by a factor at most `5/4` in one step. -/
theorem T_step {c₀ : ℝ} {n : ℕ} (hc : 1 ≤ c₀) (B : Big c₀ n) (B' : Big c₀ (n + 1)) :
    v3TwoLayerT n (pc c₀ n) ≤ 5 / 4 * v3TwoLayerT (n + 1) (pc c₀ (n + 1)) := by
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨-, -, h1, h2⟩ := q_step hc B B'
  obtain ⟨l1, l2, -, -⟩ := loglog_step hc0 B
  obtain ⟨n1, -, n3⟩ := big_n hc B
  have hn0 : (0 : ℝ) < n := by linarith
  have hsm : 2 / (n : ℝ) ≤ 1 / 100 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hsm1 : 1 / (n : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH := (B.H_bounds hc0).2.2
  rw [T_form hc B, T_form hc B']
  set H := v3H (pc c₀ n)
  set H' := v3H (pc c₀ (n + 1))
  have hH0 : 0 < H := by linarith
  have hH0' : 0 < H' := by linarith
  have hL0 : 0 < v3L n := by linarith
  have hL0' : 0 < v3L (n + 1) := by linarith
  have a1 : v3L (n + 1) ≤ 101 / 100 * v3L n := by linarith
  have a2 : H' ≤ 101 / 100 * H := by linarith
  have a3 : Real.sqrt H' ≤ 101 / 100 * Real.sqrt H := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hH0.le]; linarith
  have a4 : Real.exp (-(2 * H)) ≤ 103 / 100 * Real.exp (-(2 * H')) := by
    have h3 : Real.exp (-(2 * H)) = Real.exp (2 * (H' - H)) * Real.exp (-(2 * H')) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h4 : Real.exp (2 * (H' - H)) ≤ Real.exp (1 / 50) := Real.exp_le_exp.mpr (by linarith)
    refine h4.trans ?_
    have h5 := Real.add_one_le_exp (-(1 / 50) : ℝ)
    have h6 : Real.exp (1 / 50 : ℝ) = 1 / Real.exp (-(1 / 50)) := by
      rw [Real.exp_neg, div_inv_eq_mul, one_mul]
    rw [h6, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hsH' : 0 < Real.sqrt H' := Real.sqrt_pos.mpr hH0'
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hE' := Real.exp_pos (-(2 * H'))
  calc (n : ℝ) * Real.exp (-(2 * H)) * (v3L (n + 1) * (H' * Real.sqrt H'))
      ≤ ((n + 1 : ℕ) : ℝ) * (103 / 100 * Real.exp (-(2 * H')))
          * ((101 / 100 * v3L n) * ((101 / 100 * H) * (101 / 100 * Real.sqrt H))) := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        gcongr
    _ = 103 / 100 * (101 / 100) ^ 3 * (((n + 1 : ℕ) : ℝ) * Real.exp (-(2 * H'))
          * (v3L n * (H * Real.sqrt H))) := by ring
    _ ≤ 5 / 4 * (((n + 1 : ℕ) : ℝ) * Real.exp (-(2 * H')) * (v3L n * (H * Real.sqrt H))) := by
        gcongr; norm_num
    _ = _ := by ring

/-- `μ_j` increases by a factor at most `2` in one step, for `j ≤ L⁴`. -/
theorem mu_step_n {c₀ : ℝ} {n j : ℕ} (hc : 1 ≤ c₀) (B : Big c₀ n) (B' : Big c₀ (n + 1))
    (hj : (j : ℝ) ≤ v3L n ^ 4) :
    v3Mu (n + 1) (pc c₀ (n + 1)) j ≤ 2 * v3Mu n (pc c₀ n) j := by
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨q1, q2, -, -⟩ := q_step hc B B'
  obtain ⟨n1, n2, n3⟩ := big_n hc B
  obtain ⟨p0, p1⟩ := B.p_bounds hc0
  obtain ⟨p0', p1'⟩ := B'.p_bounds hc0
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith
  have hjn : 100 * (j : ℝ) ^ 2 ≤ n := by
    have h1 : (j : ℝ) ^ 2 ≤ v3L n ^ 8 := by
      calc _ ≤ (v3L n ^ 4) ^ 2 := by gcongr
        _ = _ := by ring
    have h2 : 100 * v3L n ^ 8 ≤ v3L n ^ 100 := by
      have h3 : v3L n * v3L n ^ 8 ≤ v3L n ^ 100 := by
        have : v3L n * v3L n ^ 8 = v3L n ^ 9 := by ring
        rw [this]; exact pow_le_pow_right₀ hL1 (by norm_num)
      have := pow_pos (show 0 < v3L n by linarith) 8; nlinarith
    linarith
  have hj2 : (j : ℝ) ≤ n / 100 ∨ j = 0 := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inr h
    · left; have : (1 : ℝ) ≤ j := by exact_mod_cast h
      nlinarith
  have hjle : j ≤ n := by
    rcases hj2 with h | h
    · have : (j : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · omega
  have hc1 : ((n + 1).choose j : ℝ) ≤ 11 / 10 * (n.choose j : ℝ) := by
    have h1 : (n + 1 - j) * (n + 1).choose j = (n + 1) * n.choose j := by
      have h2 := Nat.choose_mul_succ_eq n j
      rw [mul_comm]; linarith [h2]
    have h2 : ((n : ℝ) + 1 - j) * ((n + 1).choose j : ℝ) = ((n : ℝ) + 1) * (n.choose j : ℝ) := by
      have h3 : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h3]; exact_mod_cast h1
    have h3 : (j : ℝ) ≤ n / 100 := by
      rcases hj2 with h | h
      · exact h
      · rw [h]; push_cast; positivity
    have h4 : 0 < (n : ℝ) + 1 - j := by linarith
    refine le_of_mul_le_mul_left ?_ h4
    rw [h2]
    have : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hq : (1 - pc c₀ (n + 1)) ^ (j.choose 2) ≤ 3 / 2 * (1 - pc c₀ n) ^ (j.choose 2) := by
    have e : ∀ m : ℕ, 0 < 1 - pc c₀ m → (1 - pc c₀ m) ^ (j.choose 2)
        = Real.exp (-(v3q (pc c₀ m) * (j.choose 2 : ℕ))) := fun m hm => by
      unfold v3q
      rw [neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hm]
    rw [e _ (by linarith), e _ (by linarith)]
    have h1 : Real.exp (-(v3q (pc c₀ (n + 1)) * (j.choose 2 : ℕ)))
        = Real.exp ((v3q (pc c₀ n) - v3q (pc c₀ (n + 1))) * (j.choose 2 : ℕ))
          * Real.exp (-(v3q (pc c₀ n) * (j.choose 2 : ℕ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hℓ := B.ℓ_pos hc0
    have hℓ' := B'.ℓ_pos hc0
    have h2 : c₀ / (Real.log (v3L n) * Real.log (v3L (n + 1))) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [B.hℓ]
    have h3 : (v3q (pc c₀ n) - v3q (pc c₀ (n + 1))) * (j.choose 2 : ℕ) ≤ 1 / 50 := by
      have h4 : ((j.choose 2 : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 / 2 := by
        rw [Nat.cast_choose_two]
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        nlinarith
      calc _ ≤ 2 * (c₀ / (Real.log (v3L n) * Real.log (v3L (n + 1)))) / n * ((j : ℝ) ^ 2 / 2) := by
            gcongr
        _ ≤ 2 * 1 / n * ((j : ℝ) ^ 2 / 2) := by gcongr
        _ = (j : ℝ) ^ 2 / n := by ring
        _ ≤ 1 / 50 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
    refine (Real.exp_le_exp.mpr h3).trans ?_
    have h5 := Real.add_one_le_exp (-(1 / 50) : ℝ)
    have h6 : Real.exp (1 / 50 : ℝ) = 1 / Real.exp (-(1 / 50)) := by
      rw [Real.exp_neg, div_inv_eq_mul, one_mul]
    rw [h6, div_le_iff₀ (Real.exp_pos _)]; linarith
  unfold v3Mu
  have h0 : (0 : ℝ) ≤ (1 - pc c₀ n) ^ (j.choose 2) := pow_nonneg (by linarith) _
  calc _ ≤ 11 / 10 * (n.choose j : ℝ) * (3 / 2 * (1 - pc c₀ n) ^ (j.choose 2)) := by
        refine mul_le_mul hc1 hq (pow_nonneg (by linarith) _) (by positivity)
    _ ≤ _ := by
        have : 0 ≤ (n.choose j : ℝ) * (1 - pc c₀ n) ^ (j.choose 2) := by positivity
        nlinarith

/-! ### The crossing -/

/-- Unimodality of `i ↦ μ_i`. -/
theorem mu_unimodal {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hm : m ≤ n) : min (v3Mu n p 1) (v3Mu n p m) ≤ v3Mu n p j := by
  have hq := v3q_pos hp0 hp1
  let φ : ℕ → ℝ := fun i => ((n : ℝ) - i) / (i + 1) * Real.exp (-(v3q p * i))
  have hmu : ∀ i ≤ n, 0 < v3Mu n p i := fun i hi => by
    unfold v3Mu
    have : 0 < n.choose i := Nat.choose_pos hi
    have : 0 < 1 - p := by linarith
    positivity
  have hstep : ∀ i, i + 1 ≤ n → v3Mu n p (i + 1) = v3Mu n p i * φ i := by
    intro i hi
    have h := v3Mu_pred_div_v3Mu (n := n) (j := i + 1) (by omega) hi hp1
    rw [Nat.add_sub_cancel, div_eq_iff (hmu _ hi).ne'] at h
    have h1 : ((n - (i + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - i := by
      rw [show n - (i + 1) + 1 = n - i by omega, Nat.cast_sub (by omega)]
    rw [h1] at h
    have h2 : (0 : ℝ) < (n : ℝ) - i := by
      have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
      push_cast at this; linarith
    rw [h]
    simp only [φ]
    rw [Real.exp_neg]
    push_cast
    have := (Real.exp_pos (v3q p * i)).ne'
    field_simp
  have hanti : ∀ i i', i ≤ i' → i' ≤ n → φ i' ≤ φ i := by
    intro i i' h h'
    have h1 : (i : ℝ) ≤ i' := by exact_mod_cast h
    have h2 : (i' : ℝ) ≤ n := by exact_mod_cast h'
    simp only [φ]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (div_nonneg (by linarith) (by positivity))
    · exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
    · nlinarith
  rcases le_or_gt 1 (φ (j - 1)) with h | h
  · refine (min_le_left _ _).trans ?_
    have : ∀ i, 1 ≤ i → i ≤ j → v3Mu n p 1 ≤ v3Mu n p i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ i hi ih =>
        intro hij
        have hin : i + 1 ≤ n := hij.trans (hjm.trans hm)
        rw [hstep i hin]
        exact (ih (by omega)).trans (le_mul_of_one_le_right (hmu i (by omega)).le
          (h.trans (hanti i (j - 1) (by omega) (by omega))))
    exact this j hj le_rfl
  · refine (min_le_right _ _).trans ?_
    have : ∀ i, j ≤ i → i ≤ n → v3Mu n p i ≤ v3Mu n p j := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ i hi ih =>
        intro hin
        have h1 : j - 1 ≤ i := (Nat.sub_le _ _).trans hi
        rw [hstep i hin]
        exact (mul_le_of_le_one_right (hmu i (by omega)).le
          ((hanti (j - 1) i h1 (by omega)).trans h.le)).trans (ih (by omega))
    exact this m hjm hm

/-- `5 log L < e^{2H}` along `p = c₀ / log log n`. -/
theorem Big.exp_big {c₀ : ℝ} {n : ℕ} (hc : 1 ≤ c₀) (B : Big c₀ n) :
    50 * Real.log (v3L n) ≤ Real.exp (2 * v3H (pc c₀ n)) := by
  have hc0 : 0 < c₀ := by linarith
  have hℓ := B.ℓ_pos hc0
  have hH := (B.H_bounds hc0).1
  set ℓ := Real.log (v3L n)
  have hs : 10 * c₀ ≤ Real.sqrt ℓ := Real.le_sqrt_of_sq_le (by have := B.hsq; nlinarith)
  have hsq := Real.mul_self_sqrt (show 0 ≤ ℓ by linarith)
  have hs0 : 0 < Real.sqrt ℓ := by linarith
  have h1 : 10 * Real.sqrt ℓ ≤ 2 * v3H (pc c₀ n) := by
    have : 5 * Real.sqrt ℓ ≤ ℓ / (2 * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      nth_rewrite 2 [← hsq]
      nlinarith
    linarith
  have h2 := Real.pow_div_factorial_le_exp (10 * Real.sqrt ℓ) (by positivity) 2
  have h3 : (10 * Real.sqrt ℓ) ^ 2 / ((2 : ℕ).factorial : ℝ) = 50 * ℓ := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num [Nat.factorial]; ring
  rw [h3] at h2
  exact h2.trans (Real.exp_le_exp.mpr h1)

/-- At the crossing the size is `α₊`. -/
theorem acut_eq {c₀ : ℝ} {n j : ℕ} (hc : 1 ≤ c₀) (B : Big c₀ n) (hj1 : 1 ≤ j)
    (h1 : v3TwoLayerT n (pc c₀ n) ≤ v3Mu n (pc c₀ n) j)
    (h2 : v3Mu n (pc c₀ n) j ≤ 5 / 2 * v3TwoLayerT n (pc c₀ n)) : v3ACut n (pc c₀ n) = j := by
  obtain ⟨k, S⟩ := B.sz hc
  have hc0 : 0 < c₀ := by linarith
  have hℓ := B.ℓ_pos hc0
  have hT := S.T_pos
  have hT1 : 1 ≤ v3TwoLayerT n (pc c₀ n) :=
    (Real.one_le_exp (by have := S.L_pos; positivity)).trans S.T_ge.1
  have hjn : j ≤ n := by
    by_contra h
    have : v3Mu n (pc c₀ n) j = 0 := by unfold v3Mu; rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]; simp
    linarith
  have hle : j ≤ v3ACut n (pc c₀ n) := by
    unfold v3ACut
    refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
    have : 1 / Real.log (Real.log (n : ℝ)) ≤ 1 := by
      change 1 / Real.log (v3L n) ≤ 1
      rw [div_le_one (by linarith)]; linarith
    linarith
  by_contra hne
  have hlt : j ≤ v3ACut n (pc c₀ n) - 1 := by omega
  obtain ⟨a1, a2, a3, a4⟩ := S.aCut_loc
  have hun := mu_unimodal S.hp0 S.hp1 hj1 hlt ((Nat.sub_le _ _).trans a4)
  have hH0 := S.H_pos
  have hH := (B.H_bounds hc0).2.2
  have hs0 := S.s0_pos
  have hn := S.n_pos
  have ha := S.a_nat
  -- `μ_1 = n > (5/2) T`
  have hm1 : 5 / 2 * v3TwoLayerT n (pc c₀ n) < v3Mu n (pc c₀ n) 1 := by
    have e : v3Mu n (pc c₀ n) 1 = n := by unfold v3Mu; simp
    rw [e]
    have h3 := S.T_eq
    have h4 : 3 ≤ Real.exp (2 * v3H (pc c₀ n)) := by linarith [Real.add_one_le_exp (2 * v3H (pc c₀ n))]
    have h5 : 1 ≤ v3L n * v3H (pc c₀ n) * Real.sqrt (v3H (pc c₀ n)) := by
      have h6 : 1 ≤ Real.sqrt (v3H (pc c₀ n)) := Real.one_le_sqrt.mpr (by linarith)
      have h7 := S.hL
      have : 1 ≤ v3L n * v3H (pc c₀ n) := by nlinarith
      nlinarith
    calc 5 / 2 * v3TwoLayerT n (pc c₀ n) < v3TwoLayerT n (pc c₀ n) * 3 * 1 := by linarith
      _ ≤ v3TwoLayerT n (pc c₀ n) * Real.exp (2 * v3H (pc c₀ n))
          * (v3L n * v3H (pc c₀ n) * Real.sqrt (v3H (pc c₀ n))) := by gcongr
      _ = _ := h3
  -- `μ_{a-1} > (5/2) T`
  have hm2 : 5 / 2 * v3TwoLayerT n (pc c₀ n) < v3Mu n (pc c₀ n) (v3ACut n (pc c₀ n) - 1) := by
    have hsn : (0 : ℝ) < n / v3S0 n (pc c₀ n) := by positivity
    have h2a : 2 * v3ACut n (pc c₀ n) ≤ n := by
      have := S.room; nlinarith
    have h3 := S.ratio_mu (j := v3ACut n (pc c₀ n)) (by omega) h2a
    have hmu := S.mu_pos a4
    have ha0 : (v3S0 n (pc c₀ n)) ≤ v3ACut n (pc c₀ n) := by linarith
    have han : (v3ACut n (pc c₀ n) : ℝ) ≤ n := by exact_mod_cast a4
    have h4 : (n : ℝ) / v3S0 n (pc c₀ n) ≤ (v3ACut n (pc c₀ n) : ℝ) / ((n : ℝ) - v3ACut n (pc c₀ n) + 1)
        * ((n / v3S0 n (pc c₀ n)) ^ 2
          * Real.exp (((v3ACut n (pc c₀ n) : ℝ) - 1 - v3S0 n (pc c₀ n)) / v3H (pc c₀ n))) := by
      have h5 : 1 ≤ Real.exp (((v3ACut n (pc c₀ n) : ℝ) - 1 - v3S0 n (pc c₀ n)) / v3H (pc c₀ n)) :=
        Real.one_le_exp (div_nonneg (by linarith) hH0.le)
      have h6 : v3S0 n (pc c₀ n) / n ≤ (v3ACut n (pc c₀ n) : ℝ) / ((n : ℝ) - v3ACut n (pc c₀ n) + 1) := by
        have : (1 : ℝ) ≤ v3ACut n (pc c₀ n) := by exact_mod_cast (show 1 ≤ _ by omega)
        exact div_le_div₀ (by linarith) ha0 (by linarith) (by linarith)
      calc (n : ℝ) / v3S0 n (pc c₀ n) = v3S0 n (pc c₀ n) / n * ((n / v3S0 n (pc c₀ n)) ^ 2 * 1) := by
            field_simp
        _ ≤ _ := by gcongr
    have h5 : (n : ℝ) / v3S0 n (pc c₀ n) / Real.log (v3L n) ≤ v3Mu n (pc c₀ n) (v3ACut n (pc c₀ n) - 1) := by
      rw [h3]
      calc _ = 1 / Real.log (v3L n) * (n / v3S0 n (pc c₀ n)) := by ring
        _ ≤ _ := mul_le_mul a3 h4 hsn.le hmu.le
    refine lt_of_lt_of_le ?_ h5
    have h6 := S.T_xG.2
    have h7 := B.exp_big hc
    have h8 : SZ.xG (pc c₀ n) ≤ 1 / (50 * Real.log (v3L n)) := by
      unfold SZ.xG
      rw [Real.exp_neg, inv_eq_one_div, div_div]
      refine one_div_le_one_div_of_le (by linarith) (h7.trans ?_)
      exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_sqrt.mpr (by linarith))
    calc 5 / 2 * v3TwoLayerT n (pc c₀ n) ≤ 5 * (n / v3S0 n (pc c₀ n) * SZ.xG (pc c₀ n)) := by linarith
      _ ≤ 5 * (n / v3S0 n (pc c₀ n) * (1 / (50 * Real.log (v3L n)))) := by gcongr
      _ = (n / v3S0 n (pc c₀ n) / Real.log (v3L n)) * (1 / 10) := by field_simp; norm_num
      _ < _ := by
          have : 0 < n / v3S0 n (pc c₀ n) / Real.log (v3L n) := by positivity
          linarith
  exact absurd ((lt_min hm1 hm2).trans_le (hun.trans h2)) (lt_irrefl _)

/-- **Crossing.** Beyond every bound there is an `n` with `T ≤ μ_{α₊} ≤ (5/2) T`. -/
theorem exists_crossing {c₀ : ℝ} (hc : 1 ≤ c₀) (M : ℕ) : ∃ n ≥ M, Big c₀ n ∧
    v3TwoLayerT n (pc c₀ n) ≤ v3Mu n (pc c₀ n) (v3ACut n (pc c₀ n)) ∧
    v3Mu n (pc c₀ n) (v3ACut n (pc c₀ n)) ≤ 5 / 2 * v3TwoLayerT n (pc c₀ n) := by
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨M₀, hM₀⟩ := big_mono hc0
  set n₀ := max M M₀ with hn₀
  have B₀ := hM₀ n₀ (le_max_right _ _)
  have hB : ∀ n ≥ n₀, Big c₀ n := fun n hn => hM₀ n ((le_max_right _ _).trans hn)
  obtain ⟨k₀, S₀⟩ := B₀.sz hc
  set j := v3ACut n₀ (pc c₀ n₀) + 1 with hj
  have ha := S₀.a_nat
  have hTge : ∀ n ≥ n₀, 1 ≤ v3TwoLayerT n (pc c₀ n) ∧ v3TwoLayerT n (pc c₀ n) ≤ n := by
    intro n hn
    obtain ⟨k, S⟩ := (hB n hn).sz hc
    exact ⟨(Real.one_le_exp (by have := S.L_pos; positivity)).trans S.T_ge.1, S.T_ge.2⟩
  have hLmono : ∀ n ≥ n₀, v3L n₀ ≤ v3L n := fun n hn =>
    Real.log_le_log S₀.n_pos (by exact_mod_cast hn)
  have hjL : ∀ n ≥ n₀, (j : ℝ) ≤ v3L n ^ 4 := by
    intro n hn
    have h1 := S₀.a_le_cube
    have h2 := S₀.hL
    have h3 : (j : ℝ) ≤ v3L n₀ ^ 4 := by
      rw [hj]; push_cast
      have h4 : (1 : ℝ) ≤ v3L n₀ ^ 3 := one_le_pow₀ (by linarith)
      have h5 : v3L n₀ ^ 4 = v3L n₀ * v3L n₀ ^ 3 := by ring
      rw [h5]; nlinarith
    exact h3.trans (pow_le_pow_left₀ S₀.L_pos.le (hLmono n hn) 4)
  -- start: `μ_j(n₀) < T(n₀)`
  have hstart : v3Mu n₀ (pc c₀ n₀) j < v3TwoLayerT n₀ (pc c₀ n₀) := by
    have h1 := (hTge n₀ le_rfl).1
    have hℓ := B₀.ℓ_pos hc0
    by_cases h : j ≤ n₀
    · have h2 : ¬ 1 / Real.log (Real.log (n₀ : ℝ)) ≤ v3Mu n₀ (pc c₀ n₀) j := by
        intro h3
        have : j ≤ v3ACut n₀ (pc c₀ n₀) := by
          unfold v3ACut
          exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩)
        omega
      have h3 : 1 / Real.log (Real.log (n₀ : ℝ)) ≤ 1 := by
        change 1 / Real.log (v3L n₀) ≤ 1
        rw [div_le_one (by linarith)]; linarith
      linarith [not_le.mp h2]
    · have : v3Mu n₀ (pc c₀ n₀) j = 0 := by
        unfold v3Mu; rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]; simp
      linarith
  -- end: `μ_j(n) ≥ n ≥ T(n)` for large `n`
  have hend : ∃ n, n₀ ≤ n ∧ v3TwoLayerT n (pc c₀ n) ≤ v3Mu n (pc c₀ n) j := by
    set κ : ℝ := (99 / 100 : ℝ) ^ (j.choose 2) with hκ
    have hκ0 : 0 < κ := by positivity
    set n := max (max n₀ (2 * j)) (max 2 ⌈4 * (j.factorial : ℝ) / κ⌉₊) with hn
    have b1 : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have b2 : 2 * j ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have b3 : 2 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have b4' : ⌈4 * (j.factorial : ℝ) / κ⌉₊ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have b4 : 4 * (j.factorial : ℝ) / κ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr b4')
    refine ⟨n, b1, (hTge n b1).2.trans ?_⟩
    have hp := ((hB n b1).p_bounds hc0).2
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    have h1 : ((n : ℝ) / 2) ^ 2 ≤ (j.factorial : ℝ) * (n.choose j : ℝ) := by
      have h2 := Nat.pow_sub_le_descFactorial n j
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
      have h3 : ((n + 1 - j : ℕ) : ℝ) ^ j ≤ (j.factorial : ℝ) * (n.choose j : ℝ) := by exact_mod_cast h2
      refine le_trans ?_ h3
      have h4 : (n : ℝ) / 2 ≤ ((n + 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have : (2 : ℝ) * j ≤ n := by exact_mod_cast b2
        linarith
      have h5 : (1 : ℝ) ≤ n / 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast b3
        linarith
      calc ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) / 2) ^ j := pow_le_pow_right₀ h5 (by omega)
        _ ≤ _ := pow_le_pow_left₀ (by linarith) h4 _
    have h2 : κ ≤ (1 - pc c₀ n) ^ (j.choose 2) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    rw [div_le_iff₀ hκ0] at b4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold v3Mu
    refine le_of_mul_le_mul_left ?_ hf
    calc (j.factorial : ℝ) * n ≤ ((n : ℝ) / 2) ^ 2 * κ := by nlinarith
      _ ≤ (j.factorial : ℝ) * (n.choose j : ℝ) * (1 - pc c₀ n) ^ (j.choose 2) := by gcongr
      _ = _ := by ring
  -- the first crossing
  set n := Nat.find hend with hn
  obtain ⟨c1, c2⟩ := Nat.find_spec hend
  rw [← hn] at c1 c2
  have hne : n ≠ n₀ := fun h => by rw [h] at c2; linarith
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm0 : n₀ ≤ m := by omega
  have hprev : v3Mu m (pc c₀ m) j < v3TwoLayerT m (pc c₀ m) := by
    have := Nat.find_min hend (show m < Nat.find hend by rw [← hn]; omega)
    rw [not_and, not_le] at this
    exact this hm0
  have B1 := hB m hm0
  have B2 : Big c₀ (m + 1) := hB (m + 1) (by omega)
  have s1 := mu_step_n hc B1 B2 (hjL m hm0)
  have s2 := T_step hc B1 B2
  rw [← hm] at s1 s2 B2
  have hup : v3Mu n (pc c₀ n) j ≤ 5 / 2 * v3TwoLayerT n (pc c₀ n) := by linarith
  have heq := acut_eq hc B2 (by omega) c2 hup
  exact ⟨n, (le_max_left _ _).trans c1, B2, by rw [heq]; exact c2, by rw [heq]; exact hup⟩

/-- **Section 17.2.** For every fixed `c₀ ≥ 2` there are a strictly increasing sequence `N` and integers `K`
in the band such that, with `p = c₀ / log log n` and `u = α₊`, all hypotheses of `CSeq.collapse` hold. -/
theorem window_realized {c₀ : ℝ} (hc : 2 ≤ c₀) : ∃ N K : ℕ → ℕ, StrictMono N ∧
    CSeq N K (fun j => pc c₀ (N j)) ∧
    Tendsto (fun j => v3H (pc c₀ (N j))) atTop atTop ∧
    Tendsto (fun j => SZ.PPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j)))) atTop atTop ∧
    Tendsto (fun j => v3Mu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j)))
      / (v3TwoLayerT (N j) (pc c₀ (N j)) * SZ.hPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j)))))
      atTop atTop ∧
    Tendsto (fun j => v3Mu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j)))
      * Real.sqrt (SZ.hPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j))))
      / v3TwoLayerT (N j) (pc c₀ (N j))) atTop (𝓝 0) := by
  have hc1 : 1 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  have hfreq : ∃ᶠ n in atTop, Big c₀ n ∧
      v3TwoLayerT n (pc c₀ n) ≤ v3Mu n (pc c₀ n) (v3ACut n (pc c₀ n)) ∧
      v3Mu n (pc c₀ n) (v3ACut n (pc c₀ n)) ≤ 5 / 2 * v3TwoLayerT n (pc c₀ n) :=
    frequently_atTop.mpr fun M => exists_crossing hc1 M
  obtain ⟨N, hNm, hN⟩ := extraction_of_frequently_atTop hfreq
  choose K hK using fun j => (hN j).1.sz hc1
  have hNt : Tendsto N atTop atTop := hNm.tendsto_atTop
  have hL : Tendsto (fun j => v3L (N j)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hNt
  have hH : Tendsto (fun j => v3H (pc c₀ (N j))) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ((hN j).1.H_bounds hc0).1) ?_
    exact (Real.tendsto_log_atTop.comp hL).atTop_div_const (by positivity)
  have hP : Tendsto (fun j => SZ.PPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j)))) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (Real.tendsto_sqrt_atTop.comp hH)
    have S := hK j
    have B := (hN j).1
    have hHb := B.H_bounds hc0
    have hs0 := S.s0_pos
    have hn := S.n_pos
    have hL0 := S.L_pos
    have hH0 := S.H_pos
    have hr : 0 < Real.sqrt (v3H (pc c₀ (N j))) := Real.sqrt_pos.mpr hH0
    have hrr := Real.mul_self_sqrt hH0.le
    have h1 := S.T_xG.1
    have h2 : 1 / v3L (N j) ≤ Real.exp (-(2 * v3H (pc c₀ (N j)))) := by
      have h3 : 2 * v3H (pc c₀ (N j)) ≤ Real.log (v3L (N j)) := by
        have h4 : Real.log (v3L (N j)) / c₀ ≤ Real.log (v3L (N j)) / 2 := by
          have := B.ℓ_pos hc0
          gcongr
        linarith [hHb.2.1]
      calc 1 / v3L (N j) = Real.exp (-Real.log (v3L (N j))) := by
            rw [Real.exp_neg, Real.exp_log hL0, one_div]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have ha : v3S0 (N j) (pc c₀ (N j)) ≤ v3ACut (N j) (pc c₀ (N j)) := by
      linarith [S.aCut_loc.1, S.hH]
    simp only [Function.comp]
    unfold SZ.PPu
    rw [le_div_iff₀ hn]
    have h5 : Real.sqrt (v3H (pc c₀ (N j))) * v3S0 (N j) (pc c₀ (N j))
        ≤ v3S0 (N j) (pc c₀ (N j)) ^ 2 * SZ.xG (pc c₀ (N j)) := by
      -- `√H ≤ s₀ e^{-2H} / √H`
      have h6 : v3H (pc c₀ (N j)) ≤ v3S0 (N j) (pc c₀ (N j)) * Real.exp (-(2 * v3H (pc c₀ (N j)))) := by
        calc v3H (pc c₀ (N j)) = v3H (pc c₀ (N j)) * v3L (N j) * (1 / v3L (N j)) := by field_simp
          _ ≤ v3S0 (N j) (pc c₀ (N j)) * Real.exp (-(2 * v3H (pc c₀ (N j)))) := by
              refine mul_le_mul ?_ h2 (by positivity) hs0.le
              have := S.s0_ge; have := mul_pos hH0 hL0; linarith
      unfold SZ.xG
      rw [mul_div_assoc', le_div_iff₀ hr]
      calc _ = (Real.sqrt (v3H (pc c₀ (N j))) * Real.sqrt (v3H (pc c₀ (N j)))) * v3S0 (N j) (pc c₀ (N j)) := by ring
        _ = v3H (pc c₀ (N j)) * v3S0 (N j) (pc c₀ (N j)) := by rw [hrr]
        _ ≤ v3S0 (N j) (pc c₀ (N j)) * Real.exp (-(2 * v3H (pc c₀ (N j)))) * v3S0 (N j) (pc c₀ (N j)) := by
            gcongr
        _ = _ := by ring
    have hx := S.xG_pos
    calc Real.sqrt (v3H (pc c₀ (N j))) * (N j : ℝ)
        = Real.sqrt (v3H (pc c₀ (N j))) * v3S0 (N j) (pc c₀ (N j)) * ((N j : ℝ) / v3S0 (N j) (pc c₀ (N j))) := by
          field_simp
      _ ≤ v3S0 (N j) (pc c₀ (N j)) ^ 2 * SZ.xG (pc c₀ (N j)) * ((N j : ℝ) / v3S0 (N j) (pc c₀ (N j))) := by
          gcongr
      _ = (N j : ℝ) / v3S0 (N j) (pc c₀ (N j)) * SZ.xG (pc c₀ (N j)) * v3S0 (N j) (pc c₀ (N j)) ^ 2 := by ring
      _ ≤ v3TwoLayerT (N j) (pc c₀ (N j)) * (v3ACut (N j) (pc c₀ (N j)) : ℝ) ^ 2 := by
          have h7 : (0 : ℝ) < (N j : ℝ) / v3S0 (N j) (pc c₀ (N j)) * SZ.xG (pc c₀ (N j)) := by positivity
          have h8 : (N j : ℝ) / v3S0 (N j) (pc c₀ (N j)) * SZ.xG (pc c₀ (N j))
              ≤ v3TwoLayerT (N j) (pc c₀ (N j)) := by linarith
          exact mul_le_mul h8 (pow_le_pow_left₀ hs0.le ha 2) (by positivity) S.T_pos.le
  have hh : Tendsto (fun j => SZ.hPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp hP
  have hhpos : ∀ᶠ j in atTop, 0 < SZ.hPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j))) := by
    filter_upwards [hP.eventually_gt_atTop 1] with j hj
    unfold SZ.hPu
    have := Real.log_pos hj
    positivity
  refine ⟨N, K, hNm, ⟨hK, hL⟩, hH, hP, ?_, ?_⟩
  · have h1 : Tendsto (fun j => (SZ.hPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j))))⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hh, hhpos⟩)
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hhpos] with j hj
    have hT := (hK j).T_pos
    rw [inv_eq_one_div, div_le_div_iff₀ hj (by positivity)]
    have := (hN j).2.1
    nlinarith
  · have h1 := (Real.continuous_sqrt.tendsto _).comp hh
    rw [Real.sqrt_zero] at h1
    have h2 := h1.const_mul (5 / 2)
    rw [mul_zero] at h2
    refine squeeze_zero (fun j => ?_) (fun j => ?_) h2
    · exact div_nonneg (mul_nonneg (v3Mu_nonneg _ _ (hK j).hp1.le) (Real.sqrt_nonneg _)) (hK j).T_pos.le
    · have hT := (hK j).T_pos
      rw [div_le_iff₀ hT]
      have h3 := mul_le_mul_of_nonneg_right (hN j).2.2
        (Real.sqrt_nonneg (SZ.hPu (N j) (pc c₀ (N j)) (v3ACut (N j) (pc c₀ (N j)))))
      simp only [Function.comp]
      linarith

/-- **Theorem 1.12(b), logarithmic side**: for `p = c₀ / log log n` with fixed `c₀ ≥ 2`, along an infinite
sequence of integers `n` the centred `𝔉_k` divided by `A` tends to `0` in probability. So the normal limit
at the scale `A`, which holds for every `n` when `P_∘ → 0`, fails here. -/
theorem crowding_fixed_c0 {c₀ : ℝ} (hc : 2 ≤ c₀) : ∃ N K : ℕ → ℕ, StrictMono N ∧
    CSeq N K (fun j => pc c₀ (N j)) ∧ ∀ η > 0,
      Tendsto (fun j => gnpProb (N j) (pc c₀ (N j)) (fun G =>
        η * SZ.AA (N j) (K j) (pc c₀ (N j))
          < |F (N j) (K j) (pc c₀ (N j)) G - gnpExp (N j) (pc c₀ (N j)) (F (N j) (K j) (pc c₀ (N j)))|))
        atTop (𝓝 0) := by
  obtain ⟨N, K, h1, Q, -, h3, h4, h5⟩ := window_realized hc
  exact ⟨N, K, h1, Q, fun η hη => Q.collapse (fun j => Or.inl rfl) h3 h4 h5 hη⟩

/-- **The other side of `c₀ = 2`** (Theorem 1.11(b), logarithmic side): for `p = c₀ / log log n` with
fixed `1 ≤ c₀ < 2` the normal limit at the scale `A` holds along **every** sequence `N → ∞`, with class
numbers `K` in the band. -/
theorem normal_fixed_c0 {c₀ : ℝ} (hc : 1 ≤ c₀) (hc2 : c₀ < 2) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    ∃ (J : ℕ) (K : ℕ → ℕ), CSeq (fun j => N (j + J)) K (fun j => pc c₀ (N (j + J))) ∧ ∀ x : ℝ,
      Tendsto (fun j => gnpProb (N (j + J)) (pc c₀ (N (j + J))) (fun G =>
        F (N (j + J)) (K j) (pc c₀ (N (j + J))) G
          - gnpExp (N (j + J)) (pc c₀ (N (j + J))) (F (N (j + J)) (K j) (pc c₀ (N (j + J))))
          ≤ x * SZ.AA (N (j + J)) (K j) (pc c₀ (N (j + J))))) atTop (𝓝 (stdNormalCDF x)) := by
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨M, hM⟩ := big_mono hc0
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hN.eventually_ge_atTop M)
  have hB : ∀ j, Big c₀ (N (j + J)) := fun j => hM _ (hJ _ (by omega))
  choose K hK using fun j => (hB j).sz hc
  have hNt : Tendsto (fun j => N (j + J)) atTop atTop := hN.comp (tendsto_add_atTop_nat J)
  have hL : Tendsto (fun j => v3L (N (j + J))) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hNt
  have hℓ : Tendsto (fun j => Real.log (v3L (N (j + J)))) atTop atTop := Real.tendsto_log_atTop.comp hL
  have Q : CSeq (fun j => N (j + J)) K (fun j => pc c₀ (N (j + J))) := ⟨hK, hL⟩
  have hH : Tendsto (fun j => v3H (pc c₀ (N (j + J)))) atTop atTop :=
    tendsto_atTop_mono (fun j => ((hB j).H_bounds hc0).1) (hℓ.atTop_div_const (by positivity))
  refine ⟨J, K, Q, fun x => Q.clt_cheap hH ?_ x⟩
  -- `P_∘ ≤ 40 ℓ e^{-(2/c₀ - 1) ℓ}`
  set b := 2 / c₀ - 1 with hb
  have hb0 : 0 < b := by rw [hb, sub_pos, lt_div_iff₀ hc0]; linarith
  have hlim : Tendsto (fun j => 40 * (Real.log (v3L (N (j + J)))
      * Real.exp (-(b * Real.log (v3L (N (j + J))))))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun x : ℝ => b * x) atTop atTop := tendsto_id.const_mul_atTop hb0
    have h3 := ((h1.comp h2).comp hℓ).const_mul (40 / b)
    rw [mul_zero] at h3
    refine h3.congr fun j => ?_
    simp only [Function.comp, pow_one]; field_simp
  refine squeeze_zero (fun j => ?_) (fun j => ?_) hlim
  · have S := hK j
    unfold Pcirc
    have := S.T_pos; have := S.n_pos; positivity
  · have S := hK j
    have B := hB j
    set n := N (j + J)
    set ℓ := Real.log (v3L n) with hℓd
    have hℓ100 := B.ℓ_pos hc0
    obtain ⟨p0, p1⟩ := B.p_bounds hc0
    have hHb := B.H_bounds hc0
    have hs0 := S.s0_pos
    have hn := S.n_pos
    have hL0 := S.L_pos
    have hH0 := S.H_pos
    have hr : 0 < Real.sqrt (v3H (pc c₀ n)) := Real.sqrt_pos.mpr hH0
    have hrr := Real.mul_self_sqrt hH0.le
    have hxG := S.xG_pos
    -- `H ≥ ℓ / c₀ - 1`
    have hHlo : ℓ / c₀ - 1 ≤ v3H (pc c₀ n) := by
      have q2 := v3q_le_p_add_sq p0.le (by linarith)
      have hq := v3q_pos p0 (show pc c₀ n < 1 by linarith)
      have e1 : ℓ / c₀ = 1 / pc c₀ n := by rw [Big.pc_eq, one_div_div]
      rw [e1]; unfold v3H
      rw [le_div_iff₀ hq, sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ p0]
      nlinarith [sq_nonneg (pc c₀ n), mul_pos p0 hq, v3q_ge_p (p := pc c₀ n) (by linarith)]
    have h1 : Pcirc n (pc c₀ n) ≤ 2 * (v3S0 n (pc c₀ n) * SZ.xG (pc c₀ n)) := by
      unfold Pcirc
      rw [div_le_iff₀ hn]
      calc _ ≤ 2 * (n / v3S0 n (pc c₀ n) * SZ.xG (pc c₀ n)) * v3S0 n (pc c₀ n) ^ 2 := by
            gcongr; exact S.T_xG.2
        _ = _ := by field_simp
    refine h1.trans ?_
    have h2 : v3S0 n (pc c₀ n) * SZ.xG (pc c₀ n)
        ≤ 2 * v3L n * Real.sqrt (v3H (pc c₀ n)) * Real.exp (-(2 * v3H (pc c₀ n))) := by
      unfold SZ.xG
      rw [mul_div_assoc', div_le_iff₀ hr]
      calc _ ≤ 2 * v3H (pc c₀ n) * v3L n * Real.exp (-(2 * v3H (pc c₀ n))) := by
            gcongr; exact S.s0_bounds.2
        _ = 2 * (Real.sqrt (v3H (pc c₀ n)) * Real.sqrt (v3H (pc c₀ n))) * v3L n
            * Real.exp (-(2 * v3H (pc c₀ n))) := by rw [hrr]
        _ = _ := by ring
    have h3 : Real.sqrt (v3H (pc c₀ n)) ≤ ℓ := by
      have h4 : v3H (pc c₀ n) ≤ ℓ := hHb.2.1.trans (div_le_self (by linarith) hc)
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have h5 : v3L n * Real.exp (-(2 * v3H (pc c₀ n))) ≤ 10 * Real.exp (-(b * ℓ)) := by
      have h6 : v3L n = Real.exp ℓ := (Real.exp_log hL0).symm
      have h7 : Real.exp 2 ≤ 10 := by
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [this]
        calc Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
          _ ≤ _ := by norm_num
      calc _ = Real.exp (ℓ - 2 * v3H (pc c₀ n)) := by rw [h6, ← Real.exp_add]; congr 1
        _ ≤ Real.exp (2 + -(b * ℓ)) := by
            refine Real.exp_le_exp.mpr ?_
            have e2 : b * ℓ = 2 * (ℓ / c₀) - ℓ := by rw [hb]; ring
            rw [e2]; linarith
        _ = Real.exp 2 * Real.exp (-(b * ℓ)) := Real.exp_add _ _
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * (2 * v3L n * Real.sqrt (v3H (pc c₀ n)) * Real.exp (-(2 * v3H (pc c₀ n)))) := by gcongr
      _ = 4 * Real.sqrt (v3H (pc c₀ n)) * (v3L n * Real.exp (-(2 * v3H (pc c₀ n)))) := by ring
      _ ≤ 4 * ℓ * (10 * Real.exp (-(b * ℓ))) := by gcongr
      _ = _ := by ring

end ChiGnpE2E.Corr
