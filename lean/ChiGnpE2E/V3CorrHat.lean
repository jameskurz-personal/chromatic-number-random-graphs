module

public import ChiGnpE2E.V3CorrCoef
import Mathlib.Tactic

/-!
# The Saddle with Cap `α₊ - 1` (`V3CorrHat`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Analytic input for Proposition 16.5 of Paper 13 v4. `π̂` is the saddle law with cap `α₊ - 1` and mean
`n / k`; `ν̂` is its tilt. Conditioned on sizes at most `d = α₊ - 3` it has the mean `ŝ_d`, and there the
saddle with cap `d` has the same tilt, so that `π^{[d]}_u(ŝ_d) = π̂_u / (1 - π̂_{a-1} - π̂_{a-2})`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-! ### Part 1: Bounds at a general cap -/

/-- One label size, `u = a - r`, at any cap between `a - 3` and `a`. -/
theorem pi_labelC (S : SZ n k p) {h u : ℕ} (hh1 : v3ACut n p ≤ h + 3) (hh2 : h ≤ v3ACut n p) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 2)
    (hu : (u : ℝ) = v3ACut n p - r) :
    v3PiExtrap h (v3q p) ((n : ℝ) / k) u
      ≤ 10859 / 10000 * (Real.exp (-((12 - r) ^ 2 / 12)) * Real.exp (-(194 / 100 * (v3H p - 6))))
        / (6139 / 1000) := by
  have hH := S.hH
  have hH0 := S.H_pos
  obtain ⟨s1, s2⟩ := S.s_bounds
  have G := S.gaussReg (s' := (n : ℝ) / k) (h := h) (by linarith) s2
    hh1 hh2
  obtain ⟨β, B⟩ := G.sadB
  have hsq := G.sqrt_ge
  have h1 := B.piHi u
  rw [S.q_eq]
  refine h1.trans ?_
  have hloc := S.aCut_loc.1
  set y := (u : ℝ) - (n : ℝ) / k with hy
  have hylo : 2 * v3H p - r - 11 / 10 ^ 5 ≤ y := by rw [hy, hu]; linarith
  have hβ := (abs_le.mp B.hβ).2
  have hy0 : 0 < y := by linarith
  have hg : gw (v3H p) β y ≤ 10837 / 10000 * Real.exp (-((2 * v3H p - r) ^ 2 / (2 * v3H p))) := by
    have h2 : -y ^ 2 / (2 * v3H p) + β * y ≤ 803 / 10000 + -((2 * v3H p - r) ^ 2 / (2 * v3H p)) := by
      have h3 : β * y ≤ 1 / (25 * v3H p) * y := mul_le_mul_of_nonneg_right hβ hy0.le
      have h4 : -y ^ 2 / (2 * v3H p) + 1 / (25 * v3H p) * y
          = -(y * (y - 2 / 25)) / (2 * v3H p) := by field_simp; ring
      have h5 : 803 / 10000 + -((2 * v3H p - r) ^ 2 / (2 * v3H p))
          = (803 / 10000 * (2 * v3H p) - (2 * v3H p - r) ^ 2) / (2 * v3H p) := by field_simp; ring
      rw [h5]
      refine le_trans (add_le_add_right h3 _) ?_
      rw [h4]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      set Y := 2 * v3H p - r - 11 / 10 ^ 5 with hY
      have h6 : Y * (Y - 2 / 25) ≤ y * (y - 2 / 25) :=
        mul_le_mul hylo (by linarith) (by linarith) hy0.le
      have h7 : 2 * v3H p - r = Y + 11 / 10 ^ 5 := by rw [hY]; ring
      have h8 : Y ≤ 2 * v3H p := by linarith
      rw [h7]
      nlinarith
    unfold gw
    refine (Real.exp_le_exp.mpr h2).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h9 := Real.exp_bound' (x := (803 / 10000 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)
    refine h9.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold gd
  have h11 := supply_mono hH hr0 hr
  have hgw := gw_pos (v3H p) β y
  calc 1002 / 1000 * (gw (v3H p) β y / Real.sqrt (2 * Real.pi * v3H p))
      ≤ 1002 / 1000 * (gw (v3H p) β y / (6139 / 1000)) := by gcongr
    _ ≤ 1002 / 1000 * (10837 / 10000 * (Real.exp (-((12 - r) ^ 2 / 12))
          * Real.exp (-(194 / 100 * (v3H p - 6)))) / (6139 / 1000)) := by
        gcongr
        exact hg.trans (mul_le_mul_of_nonneg_left h11 (by norm_num))
    _ ≤ _ := by
        have : 0 < Real.exp (-((12 - r) ^ 2 / 12)) * Real.exp (-(194 / 100 * (v3H p - 6))) := by
          positivity
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by norm_num)]
        nlinarith

theorem demandC (S : SZ n k p) {h : ℕ} (hh1 : v3ACut n p ≤ h + 3) (hh2 : h ≤ v3ACut n p) :
    ∑ u ∈ {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}, (k : ℝ) * v3PiExtrap h (v3q p) ((n : ℝ) / k) u
      ≤ 32495 / 100000 * (m0 n p : ℝ) := by
  obtain ⟨m1, m2, m3⟩ := S.m0_bounds
  obtain ⟨hν, -, -⟩ := S.nu_bounds
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  have ha := S.a_nat
  have hs := S.s0_pos
  have hsb := S.s0_big
  have hk := S.k_pos
  have hn := S.n_pos
  have hX := S.nu_bounds
  have p0 := S.pi_labelC hh1 hh2 (u := v3ACut n p) (r := 0) le_rfl (by norm_num) (by ring)
  have p1 := S.pi_labelC hh1 hh2 (u := v3ACut n p - 1) (r := 1) (by norm_num) (by norm_num)
    (by rw [Nat.cast_sub (by omega)]; norm_num)
  have p2 := S.pi_labelC hh1 hh2 (u := v3ACut n p - 2) (r := 2) (by norm_num) (by norm_num)
    (by rw [Nat.cast_sub (by omega)]; norm_num)
  have hE := Real.exp_pos (-(194 / 100 * (v3H p - 6)))
  have hnum := supply_num
  have hsup := supply_nu S.hH
  norm_num at p0 p1 p2 hnum
  have hsum : ∑ u ∈ {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}, (k : ℝ) * v3PiExtrap h (v3q p) ((n : ℝ) / k) u
      ≤ k * (3249 / 10000 * nu (v3H p)) := by
    rw [Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]),
      Finset.sum_singleton, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsup) hk.le
    have h1 := mul_le_mul_of_nonneg_right hnum hE.le
    norm_num at h1 ⊢
    linarith
  have hkn : (k : ℝ) * nu (v3H p) ≤ (1 + 1 / 10 ^ 10) * (n * nu (v3H p) / v3S0 n p) := by
    have h1 := S.s_bounds.1
    rw [le_div_iff₀ hk] at h1
    have h2 : (k : ℝ) ≤ (1 + 1 / 10 ^ 10) * (n / v3S0 n p) := by
      rw [mul_div_assoc', le_div_iff₀ hs]; nlinarith
    calc _ ≤ (1 + 1 / 10 ^ 10) * (n / v3S0 n p) * nu (v3H p) := by gcongr
      _ = _ := by ring
  linarith

/-- `log π_u` is Lipschitz in the mean, with constant `24`, at any cap. -/
theorem pi_lipC (S : SZ n k p) {h : ℕ} (hh1 : v3ACut n p ≤ h + 3) (hh2 : h ≤ v3ACut n p) {s₁ s₂ : ℝ} {u : ℕ} (h1 : v3S0 n p - 1 / 50 ≤ s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ v3S0 n p + 1 / 10 ^ 30) (hu : |(u : ℝ) - v3S0 n p| ≤ 2 * v3H p + 2) :
    |Real.log (v3PiExtrap h (v3q p) s₂ u) - Real.log (v3PiExtrap h (v3q p) s₁ u)|
      ≤ 24 * (s₂ - s₁) := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hsb := S.s0_big
  have hd : 1 ≤ h := by have := S.a_nat; omega
  have hcap : (v3ACut n p : ℝ) ≤ h + 3 := by exact_mod_cast hh1
  have hloc := S.aCut_loc.1
  have hs1 : 0 < s₁ := by linarith
  have hs1d : s₁ < (h : ℝ) := by linarith
  have hs2d : s₂ < (h : ℝ) := by linarith
  obtain ⟨n1, m1⟩ := v3SaddleNu_spec hd (v3q p) hs1 hs1d
  obtain ⟨n2, m2⟩ := v3SaddleNu_spec hd (v3q p) (hs1.trans_le h12) hs2d
  set ν₁ := v3SaddleNu h (v3q p) s₁
  set ν₂ := v3SaddleNu h (v3q p) s₂
  set t₁ := Real.log ν₁
  set t₂ := Real.log ν₂
  set μ : ℝ → ℝ := fun t => finMean h (tiltedPMF h (Real.exp t) (v3q p)) with hμ
  have e1 : μ t₁ = s₁ := by simp only [hμ, t₁, Real.exp_log n1, m1]
  have e2 : μ t₂ = s₂ := by simp only [hμ, t₂, Real.exp_log n2, m2]
  have hder := hasDerivAt_finMean_tiltedPMF_exp h (v3q p)
  have hmono : StrictMono μ := strictMono_of_deriv_pos fun t => by
    rw [(hder t).deriv]; exact finVariance_tiltedPMF_pos hd (Real.exp_pos t) _
  have ht : t₁ ≤ t₂ := hmono.le_iff_le.mp (by rw [e1, e2]; exact h12)
  -- the variance at every intermediate tilt
  have hvar : ∀ t ∈ Set.Icc t₁ t₂, v3H p / 10
      ≤ finVariance h (tiltedPMF h (Real.exp t) (v3q p)) := by
    intro t htt
    have a1 : s₁ ≤ μ t := e1 ▸ hmono.monotone htt.1
    have a2 : μ t ≤ s₂ := e2 ▸ hmono.monotone htt.2
    have G := S.gaussReg (s' := μ t) (h := h) (h1.trans a1) (a2.trans h2)
      hh1 hh2
    have h3 := G.var_ge
    rw [← S.q_eq] at h3
    obtain ⟨n3, m3⟩ := v3SaddleNu_spec hd (v3q p) (hs1.trans_le a1) (a2.trans_lt hs2d)
    have h4 : v3SaddleNu h (v3q p) (μ t) = Real.exp t := by
      refine (strictMonoOn_finMean_tiltedPMF hd (v3q p)).injOn n3 (Real.exp_pos t) ?_
      simp only [m3]; rfl
    rw [h4] at h3; exact h3
  have hdt : v3H p / 10 * (t₂ - t₁) ≤ s₂ - s₁ := by
    rw [← e1, ← e2]
    exact Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t₁ t₂)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
      (fun t htt => by rw [(hder t).deriv]; exact hvar t (interior_subset htt))
      t₁ (Set.left_mem_Icc.mpr ht) t₂ (Set.right_mem_Icc.mpr ht) ht
  have l1 := tilted_legendre_min hd (v3q p) (v := s₁) (l := 1) one_pos n1 n2 (by rw [div_one]; exact m1)
  have l2 := tilted_legendre_min hd (v3q p) (v := s₂) (l := 1) one_pos n2 n1 (by rw [div_one]; exact m2)
  have hZ1 := tiltedZ_pos h n1 (v3q p)
  have hZ2 := tiltedZ_pos h n2 (v3q p)
  have hπ : ∀ ν : ℝ, 0 < ν → Real.log (tiltedWeight ν (v3q p) u / tiltedZ h ν (v3q p))
      = u * Real.log ν - Real.log (u.factorial : ℝ) + -v3q p * ((u.choose 2 : ℕ) : ℝ)
        - Real.log (tiltedZ h ν (v3q p)) := by
    intro ν hν
    have hz := tiltedZ_pos h hν (v3q p)
    rw [Real.log_div (tiltedWeight_pos hν _ _).ne' hz.ne']
    unfold tiltedWeight
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
  unfold v3PiExtrap
  rw [hπ ν₂ n2, hπ ν₁ n1]
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have hdt0 : 0 ≤ t₂ - t₁ := by linarith
  have hfin : (2 * v3H p + 203 / 100) * (t₂ - t₁) ≤ 24 * (s₂ - s₁) := by
    have : (2 * v3H p + 203 / 100) * (t₂ - t₁) ≤ 24 * (v3H p / 10 * (t₂ - t₁)) := by
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · have : -(2 * v3H p + 203 / 100) * (t₂ - t₁) ≤ ((u : ℝ) - s₂) * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_right (by linarith) hdt0
    linarith
  · have : ((u : ℝ) - s₁) * (t₂ - t₁) ≤ (2 * v3H p + 203 / 100) * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_right (by linarith) hdt0
    linarith

/-- Weights at two caps differ by a factor at most `2`. -/
theorem pi_caps (S : SZ n k p) {h h' u : ℕ} (hh1 : v3ACut n p ≤ h + 3) (hh2 : h ≤ v3ACut n p)
    (hh1' : v3ACut n p ≤ h' + 3) (hh2' : h' ≤ v3ACut n p) (hu : |(u : ℝ) - v3S0 n p| ≤ 2 * v3H p + 2) :
    v3PiExtrap h (v3q p) ((n : ℝ) / k) u ≤ 2 * v3PiExtrap h' (v3q p) ((n : ℝ) / k) u := by
  have hH := S.hH
  have hH0 := S.H_pos
  obtain ⟨s1, s2⟩ := S.s_bounds
  have g1 := S.gaussReg (s' := (n : ℝ) / k) (h := h) (by linarith) s2 hh1 hh2
  have g2 := S.gaussReg (s' := (n : ℝ) / k) (h := h') (by linarith) s2 hh1' hh2'
  obtain ⟨β₁, B₁⟩ := g1.sadB
  obtain ⟨β₂, B₂⟩ := g2.sadB
  have hR := g2.hR
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  rw [S.q_eq]
  set y := (u : ℝ) - (n : ℝ) / k with hy
  have hyb : |y| ≤ 2 * v3H p + 202 / 100 := by rw [abs_le]; constructor <;> linarith
  have e1 := B₁.piHi u
  have e2 := B₂.piLo u (hyb.trans (by linarith))
  have b1 : |β₁ * y| ≤ 1 / (25 * v3H p) * (2 * v3H p + 202 / 100) := by
    rw [abs_mul]; exact mul_le_mul B₁.hβ hyb (abs_nonneg _) (by positivity)
  have b2 : |β₂ * y| ≤ 1 / (25 * v3H p) * (2 * v3H p + 202 / 100) := by
    rw [abs_mul]; exact mul_le_mul B₂.hβ hyb (abs_nonneg _) (by positivity)
  have b3 : 1 / (25 * v3H p) * (2 * v3H p + 202 / 100) ≤ 94 / 1000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have key : gd (v3H p) β₁ y ≤ 5 / 4 * gd (v3H p) β₂ y := by
    unfold gd
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    unfold gw
    have h1 : -y ^ 2 / (2 * v3H p) + β₁ * y ≤ 188 / 1000 + (-y ^ 2 / (2 * v3H p) + β₂ * y) := by
      have := (abs_le.mp b1).2; have := (abs_le.mp b2).1; linarith
    refine (Real.exp_le_exp.mpr h1).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 188 / 1000 by norm_num) (by norm_num)
    refine this.trans (by norm_num)
  have hg0 : 0 ≤ gd (v3H p) β₂ y := div_nonneg (gw_pos _ _ _).le (Real.sqrt_nonneg _)
  linarith

/-- The logarithms of two tilts differ by at most `1`. -/
theorem nu_caps (S : SZ n k p) {h h' : ℕ} (hh1 : v3ACut n p ≤ h + 3) (hh2 : h ≤ v3ACut n p)
    (hh1' : v3ACut n p ≤ h' + 3) (hh2' : h' ≤ v3ACut n p) {s s' : ℝ} (h1 : v3S0 n p - 1 / 50 ≤ s)
    (h2 : s ≤ v3S0 n p + 1 / 10 ^ 30) (h3 : v3S0 n p - 1 / 50 ≤ s') (h4 : s' ≤ v3S0 n p + 1 / 10 ^ 30) :
    |Real.log (v3SaddleNu h (v3q p) s) - Real.log (v3SaddleNu h' (v3q p) s')| ≤ 1 := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hsb := S.s0_big
  obtain ⟨β₁, b1, e1⟩ := (S.gaussReg h1 h2 hh1 hh2).saddle
  obtain ⟨β₂, b2, e2⟩ := (S.gaussReg h3 h4 hh1' hh2').saddle
  rw [S.q_eq, e1, e2]
  unfold tl
  rw [Real.log_exp, Real.log_exp]
  have c0 : 1 / (25 * v3H p) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have c1 : |s / v3H p - s' / v3H p| ≤ 1 / 100 := by
    rw [← sub_div, abs_div, abs_of_pos hH0, div_le_iff₀ hH0, abs_le]
    constructor <;> linarith
  have hs0 : 0 < s := by linarith
  have hs0' : 0 < s' := by linarith
  have c2 : |Real.log s - Real.log s'| ≤ 1 / 10 := by
    rw [abs_le]
    constructor
    · have := Real.log_le_sub_one_of_pos (div_pos hs0' hs0)
      rw [Real.log_div hs0'.ne' hs0.ne'] at this
      have h5 : s' / s ≤ 1 + 1 / 10 := by rw [div_le_iff₀ hs0]; linarith
      linarith
    · have := Real.log_le_sub_one_of_pos (div_pos hs0 hs0')
      rw [Real.log_div hs0.ne' hs0'.ne'] at this
      have h5 : s / s' ≤ 1 + 1 / 10 := by rw [div_le_iff₀ hs0']; linarith
      linarith
  obtain ⟨a1, a2⟩ := abs_le.mp c1
  obtain ⟨a3, a4⟩ := abs_le.mp c2
  obtain ⟨a5, a6⟩ := abs_le.mp b1
  obtain ⟨a7, a8⟩ := abs_le.mp b2
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 2: The law `π̂` -/

/-- The tilt `ν̂` of the saddle with cap `α₊ - 1` and mean `n / k`. -/
noncomputable def hnu (n k : ℕ) (p : ℝ) : ℝ := v3SaddleNu (v3ACut n p - 1) (v3q p) ((n : ℝ) / k)

/-- `π̂_u`, with the same formula for `u = α₊`. -/
noncomputable def hpi (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ := v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / k) u

/-- The normaliser of the sizes at most `d` at the tilt `ν̂`. -/
noncomputable def hZd (n k : ℕ) (p : ℝ) : ℝ := tiltedZ (cap n p) (hnu n k p) (v3q p)

/-- `θ = 1 - π̂_{a-1} - π̂_{a-2}`, the proportion of classes of size at most `d`. -/
noncomputable def hth (n k : ℕ) (p : ℝ) : ℝ := 1 - hpi n k p (v3ACut n p - 1) - hpi n k p (v3ACut n p - 2)

/-- The mean of `π̂` conditioned on sizes at most `d`. -/
noncomputable def hsd (n k : ℕ) (p : ℝ) : ℝ := finMean (cap n p) (tiltedPMF (cap n p) (hnu n k p) (v3q p))

/-- The coefficients `ρ̂_u = k π̂_u / μ_u`. -/
noncomputable def hrho (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ := (k : ℝ) * hpi n k p u / v3Mu n p u

theorem capb (S : SZ n k p) : v3ACut n p ≤ (v3ACut n p - 1) + 3 ∧ v3ACut n p - 1 ≤ v3ACut n p ∧
    1 ≤ v3ACut n p - 1 ∧ v3ACut n p - 1 = cap n p + 2 ∧ v3ACut n p - 2 = cap n p + 1 := by
  have := S.a_nat; unfold cap; omega

theorem hnu_spec (S : SZ n k p) : 0 < hnu n k p ∧
    finMean (v3ACut n p - 1) (tiltedPMF (v3ACut n p - 1) (hnu n k p) (v3q p)) = (n : ℝ) / k := by
  have ha := S.a_nat
  have h2 : ((v3ACut n p - 1 : ℕ) : ℝ) = v3ACut n p - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  refine v3SaddleNu_spec S.capb.2.2.1 (v3q p) (div_pos S.n_pos S.k_pos) ?_
  rw [h2]
  have := S.s_bounds.2; have := S.aCut_loc.1; have := S.hH; linarith

theorem hpi_pos (n k : ℕ) (p : ℝ) (u : ℕ) : 0 < hpi n k p u := pi_pos _ _ _ _

theorem hZd_pos (S : SZ n k p) : 0 < hZd n k p := tiltedZ_pos _ S.hnu_spec.1 _

/-- The supply bound for `π̂`. -/
theorem hpi_sum (S : SZ n k p) : (k : ℝ) * hpi n k p (v3ACut n p) + (k : ℝ) * hpi n k p (v3ACut n p - 1)
      + (k : ℝ) * hpi n k p (v3ACut n p - 2) ≤ 32495 / 100000 * (m0 n p : ℝ) ∧
    (hpi n k p (v3ACut n p) + hpi n k p (v3ACut n p - 1) + hpi n k p (v3ACut n p - 2)) * v3H p
      ≤ 1 / 1000 := by
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  have h1 := S.demandC S.capb.1 S.capb.2.1
  rw [Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]), Finset.sum_singleton,
    ← add_assoc] at h1
  refine ⟨h1, ?_⟩
  change (k : ℝ) * hpi n k p (v3ACut n p) + (k : ℝ) * hpi n k p (v3ACut n p - 1)
      + (k : ℝ) * hpi n k p (v3ACut n p - 2) ≤ 32495 / 100000 * (m0 n p : ℝ) at h1
  have hk := S.k_pos
  have hH0 := S.H_pos
  have hs := S.s0_pos
  have h2 := S.m0_bounds.1
  have h3 := S.nu_bounds.2.1
  have h4 : (n : ℝ) / v3S0 n p ≤ 2 * k := by
    have := S.k_bounds.1
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hs]; linarith
  have h5 : (m0 n p : ℝ) * v3H p ≤ 196 / 100000 * k := by
    calc (m0 n p : ℝ) * v3H p ≤ n * nu (v3H p) / v3S0 n p * v3H p := by gcongr
      _ = n / v3S0 n p * (nu (v3H p) * v3H p) := by ring
      _ ≤ 2 * k * (98 / (100000 * v3H p) * v3H p) := by
          have := S.nu_bounds.1; gcongr
      _ = _ := by field_simp; norm_num
  have h6 : (k : ℝ) * ((hpi n k p (v3ACut n p) + hpi n k p (v3ACut n p - 1) + hpi n k p (v3ACut n p - 2)) * v3H p)
      ≤ k * (1 / 1000) := by nlinarith
  exact le_of_mul_le_mul_left h6 hk

theorem hth_facts (S : SZ n k p) : 99 / 100 ≤ hth n k p ∧ hth n k p ≤ 1 := by
  have h1 := S.hpi_sum.2
  have p1 := hpi_pos n k p (v3ACut n p)
  have p2 := hpi_pos n k p (v3ACut n p - 1)
  have p3 := hpi_pos n k p (v3ACut n p - 2)
  have hH := S.hH
  unfold hth
  constructor <;> nlinarith

/-- `Ẑ = Ẑ_d + ŵ_{a-2} + ŵ_{a-1}` and its consequences. -/
theorem hZ_split (S : SZ n k p) :
    hZd n k p = hth n k p * tiltedZ (v3ACut n p - 1) (hnu n k p) (v3q p) ∧
      (∀ u, tiltedWeight (hnu n k p) (v3q p) u / hZd n k p = hpi n k p u / hth n k p) ∧
      hsd n k p - (n : ℝ) / k = -((((v3ACut n p - 1 : ℕ) : ℝ) - (n : ℝ) / k) * hpi n k p (v3ACut n p - 1)
        + (((v3ACut n p - 2 : ℕ) : ℝ) - (n : ℝ) / k) * hpi n k p (v3ACut n p - 2)) / hth n k p := by
  obtain ⟨-, -, -, c1, c2⟩ := S.capb
  obtain ⟨hν, hm⟩ := S.hnu_spec
  have hZ := tiltedZ_pos (v3ACut n p - 1) hν (v3q p)
  have hd := S.hZd_pos
  have hθ : 0 < hth n k p := by linarith [S.hth_facts.1]
  set ν := hnu n k p with hνd
  set Z := tiltedZ (v3ACut n p - 1) ν (v3q p) with hZdef
  have hw : ∀ u, tiltedWeight ν (v3q p) u = hpi n k p u * Z := by
    intro u
    unfold hpi v3PiExtrap
    change _ = tiltedWeight ν (v3q p) u / Z * Z
    rw [div_mul_cancel₀ _ hZ.ne']
  have e1 : Z = hZd n k p + tiltedWeight ν (v3q p) (v3ACut n p - 2) + tiltedWeight ν (v3q p) (v3ACut n p - 1) := by
    rw [hZdef, c1, c2]
    unfold hZd tiltedZ
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have e2 : hZd n k p = hth n k p * Z := by
    rw [hw, hw] at e1
    unfold hth; linarith
  have e3 : ∀ u, tiltedWeight ν (v3q p) u / hZd n k p = hpi n k p u / hth n k p := by
    intro u; rw [e2, hw]; field_simp
  refine ⟨e2, e3, ?_⟩
  -- first moments
  have f1 : ∑ i ∈ Finset.range (v3ACut n p - 1 + 1), (i : ℝ) * tiltedWeight ν (v3q p) i = (n : ℝ) / k * Z := by
    rw [← hm]
    unfold finMean
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold tiltedPMF
    rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    change _ = (i : ℝ) * (tiltedWeight ν (v3q p) i / Z) * Z
    field_simp
  have f2 : ∑ i ∈ Finset.range (cap n p + 1), (i : ℝ) * tiltedWeight ν (v3q p) i = hsd n k p * hZd n k p := by
    unfold hsd finMean
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold tiltedPMF
    rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    change _ = (i : ℝ) * (tiltedWeight ν (v3q p) i / hZd n k p) * hZd n k p
    field_simp
  have f3 : hsd n k p * hZd n k p + ((v3ACut n p - 2 : ℕ) : ℝ) * tiltedWeight ν (v3q p) (v3ACut n p - 2)
      + ((v3ACut n p - 1 : ℕ) : ℝ) * tiltedWeight ν (v3q p) (v3ACut n p - 1) = (n : ℝ) / k * Z := by
    rw [← f1, ← f2, c1, c2, Finset.sum_range_succ _ (cap n p + 1 + 1), Finset.sum_range_succ _ (cap n p + 1)]
  rw [hw, hw, e2] at f3
  rw [eq_div_iff hθ.ne']
  have f4 : (hsd n k p * hth n k p + ((v3ACut n p - 2 : ℕ) : ℝ) * hpi n k p (v3ACut n p - 2)
      + ((v3ACut n p - 1 : ℕ) : ℝ) * hpi n k p (v3ACut n p - 1)) * Z = (n : ℝ) / k * Z := by linarith
  have f5 := mul_right_cancel₀ hZ.ne' f4
  have f6 : hth n k p = 1 - hpi n k p (v3ACut n p - 1) - hpi n k p (v3ACut n p - 2) := rfl
  linear_combination f5 - ((n : ℝ) / k) * f6

theorem size_dist (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    |(u : ℝ) - v3S0 n p| ≤ 2 * v3H p + 2 ∧ |(u : ℝ) - (n : ℝ) / k| ≤ 3 * v3H p ∧
      0 ≤ (u : ℝ) - (n : ℝ) / k := by
  have h1 := S.sz_loc hu
  have h2 := S.s_bounds
  have h3 := S.hH
  have ha := S.a_nat
  have h4 := S.aCut_loc
  refine ⟨?_, by rw [abs_le]; constructor <;> linarith [h1.1, h1.2], by linarith [h1.1]⟩
  have h5 : (v3ACut n p : ℝ) - 2 ≤ u ∧ (u : ℝ) ≤ v3ACut n p := by
    unfold sz at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    constructor
    · have : v3ACut n p ≤ u + 2 := by omega
      have : (v3ACut n p : ℝ) ≤ u + 2 := by exact_mod_cast this
      linarith
    · exact_mod_cast (show u ≤ v3ACut n p by omega)
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2.1]

/-- `ŝ_d` is close to `n / k`, and the saddle with cap `d` at `ŝ_d` has the tilt `ν̂`. -/
theorem hsd_facts (S : SZ n k p) :
    v3S0 n p - 1 / 100 ≤ hsd n k p ∧ hsd n k p ≤ (n : ℝ) / k ∧
      ∀ u, v3PiExtrap (cap n p) (v3q p) (hsd n k p) u = hpi n k p u / hth n k p := by
  have h1 := S.hpi_sum.2
  have p1 := hpi_pos n k p (v3ACut n p)
  have p2 := hpi_pos n k p (v3ACut n p - 1)
  have p3 := hpi_pos n k p (v3ACut n p - 2)
  have hH := S.hH
  obtain ⟨t1, t2⟩ := S.hth_facts
  obtain ⟨-, e2, e3⟩ := S.hZ_split
  obtain ⟨-, a1, a2⟩ := S.size_dist (u := v3ACut n p - 1) (by simp [sz])
  obtain ⟨-, b1, b2⟩ := S.size_dist (u := v3ACut n p - 2) (by simp [sz])
  rw [abs_of_nonneg a2] at a1
  rw [abs_of_nonneg b2] at b1
  set X := (((v3ACut n p - 1 : ℕ) : ℝ) - (n : ℝ) / k) * hpi n k p (v3ACut n p - 1)
        + (((v3ACut n p - 2 : ℕ) : ℝ) - (n : ℝ) / k) * hpi n k p (v3ACut n p - 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 3 / 1000 := by
    have c1 := mul_le_mul_of_nonneg_right a1 p2.le
    have c2 := mul_le_mul_of_nonneg_right b1 p3.le
    nlinarith [mul_pos p1 S.H_pos]
  have hθ : 0 < hth n k p := by linarith
  have h2 : X / hth n k p ≤ 4 / 1000 := by rw [div_le_iff₀ hθ]; linarith
  have h3 : 0 ≤ X / hth n k p := by positivity
  rw [neg_div] at e3
  have hs := S.s_bounds.1
  refine ⟨by linarith, by linarith, fun u => ?_⟩
  rw [← e2 u]
  have hsd0 : 0 < hsd n k p := by have := S.s0_big; linarith
  have hsdc : hsd n k p < (cap n p : ℝ) := lt_of_le_of_lt (by linarith) (S.mean_lt_cap le_rfl)
  obtain ⟨n3, m3⟩ := v3SaddleNu_spec S.cap_pos (v3q p) hsd0 hsdc
  have h4 : v3SaddleNu (cap n p) (v3q p) (hsd n k p) = hnu n k p := by
    refine (strictMonoOn_finMean_tiltedPMF S.cap_pos (v3q p)).injOn n3 S.hnu_spec.1 ?_
    simp only [m3]; rfl
  unfold v3PiExtrap
  rw [h4]; rfl

/-- `ρ̂` is comparable with `ρ`. -/
theorem coef_hat (S : SZ n k p) : Coef n k p (hrho n k p) := by
  intro u hu
  have hm := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  have hd := (S.size_dist hu).1
  have ha := S.a_nat
  have c1 : v3ACut n p ≤ cap n p + 3 := by unfold cap; omega
  have c2 : cap n p ≤ v3ACut n p := by unfold cap; omega
  have h1 := S.pi_caps c1 c2 S.capb.1 S.capb.2.1 hd
  have h2 := S.pi_caps S.capb.1 S.capb.2.1 c1 c2 hd
  have hk := S.k_pos
  rw [rho_eq]
  unfold hrho dem hpi
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) hm]
    have := mul_le_mul_of_nonneg_left h1 (mul_pos hk hm).le
    nlinarith
  · rw [mul_div_assoc', div_le_div_iff_of_pos_right hm]
    have := mul_le_mul_of_nonneg_left h2 hk.le
    linarith

end SZ

end ChiGnpE2E.Corr
