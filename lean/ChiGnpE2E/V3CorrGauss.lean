module

public import ChiGnpE2E.V3CorrDefs
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic

/-!
# Lattice Gaussian Sums and the Tilted Weights (`V3CorrGauss`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Poisson summation -/

theorem summable_gauss_int {H : ℝ} (hH : 0 < H) (x : ℝ) :
    Summable (fun j : ℤ => Real.exp (-((j : ℝ) - x) ^ 2 / (2 * H))) := by
  have him : (0 : ℝ) < (Complex.I * ((1 / (2 * Real.pi * H) : ℝ) : ℂ)).im := by
    rw [Complex.I_mul_im, Complex.ofReal_re]; positivity
  have h := ((summable_jacobiTheta₂_term_iff
    (-(Complex.I * ((x / (2 * Real.pi * H) : ℝ) : ℂ))) _).mpr him).norm.mul_left
      (Real.exp (-x ^ 2 / (2 * H)))
  refine h.congr fun j => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add, Complex.neg_im, Complex.I_mul_im, Complex.I_mul_im,
    Complex.ofReal_re, Complex.ofReal_re]
  congr 1
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- Poisson summation for a shifted lattice Gaussian of variance `H ≥ 6`: the lattice sum is
`√(2πH)` up to a relative error `10⁻⁶ / H`. -/
theorem theta_near {H : ℝ} (hH : 6 ≤ H) (x : ℝ) :
    |(∑' j : ℤ, Real.exp (-((j : ℝ) - x) ^ 2 / (2 * H))) - Real.sqrt (2 * Real.pi * H)|
      ≤ Real.sqrt (2 * Real.pi * H) * (1 / (10 ^ 6 * H)) := by
  have hH0 : 0 < H := by linarith
  have hpi := Real.pi_pos
  set c : ℝ := 2 * Real.pi * H with hc
  have hc0 : 0 < c := by positivity
  -- the dual sum
  let r : ℤ → ℝ := fun n => Real.exp (-Real.pi * (n : ℝ) ^ 2 * c)
  let z : ℤ → ℂ := fun n => Complex.exp (((-Real.pi * (n : ℝ) ^ 2 * c : ℝ) : ℂ)
    + ((-(2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I)
  have him : (0 : ℝ) < (Complex.I * (c : ℂ)).im := by
    rw [Complex.I_mul_im, Complex.ofReal_re]; exact hc0
  have hznorm : ∀ n, ‖z n‖ = r n := by
    intro n
    simp only [z, r]
    rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
  have hrterm : ∀ n : ℤ, Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * (Complex.I * (c : ℂ)))
      = ((r n : ℝ) : ℂ) := by
    intro n
    simp only [r]
    push_cast
    congr 1
    linear_combination (Real.pi * (n : ℂ) ^ 2 * c) * Complex.I_sq
  have hrsum : Summable r := by
    have h := (summable_jacobiTheta₂_term_iff 0 _).mpr him
    have h2 := h.norm
    refine h2.congr fun n => ?_
    rw [norm_jacobiTheta₂_term, Complex.I_mul_im, Complex.ofReal_re]
    simp [r]
  have hzsum : Summable z := Summable.of_norm (by simpa only [hznorm] using hrsum)
  have hrθ : ((∑' n, r n : ℝ) : ℂ) = jacobiTheta (Complex.I * (c : ℂ)) := by
    unfold jacobiTheta
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => (hrterm n).symm
  -- size of the nonconstant terms
  have hexp : Real.exp (-Real.pi * c) ≤ 1 / (10 ^ 7 * H) := by
    have h1 : 18 * H ≤ Real.pi * c := by
      have := Real.pi_gt_three
      rw [hc]; nlinarith [mul_pos hpi hH0]
    have h2 : (2 : ℝ) ^ 102 * H ≤ Real.exp (18 * H) := by
      have e1 : Real.exp (18 * H) = Real.exp 1 ^ 102 * Real.exp (18 * H - 102) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [e1]
      have e2 : (2 : ℝ) ^ 102 ≤ Real.exp 1 ^ 102 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      have e3 : H ≤ Real.exp (18 * H - 102) := by linarith [Real.add_one_le_exp (18 * H - 102)]
      exact mul_le_mul e2 e3 hH0.le (by positivity)
    calc Real.exp (-Real.pi * c) ≤ Real.exp (-(18 * H)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (18 * H))⁻¹ := Real.exp_neg _
      _ ≤ (10 ^ 7 * H)⁻¹ := by
          refine inv_anti₀ (by positivity) (le_trans ?_ h2)
          exact mul_le_mul_of_nonneg_right (by norm_num) hH0.le
      _ = _ := by rw [one_div]
  have hθ : (∑' n, r n) - 1 ≤ 1 / (10 ^ 6 * H) := by
    have h1 := norm_jacobiTheta_sub_one_le him
    rw [Complex.I_mul_im, Complex.ofReal_re, ← hrθ] at h1
    have h2 : (∑' n, r n) - 1 ≤ ‖((∑' n, r n : ℝ) : ℂ) - 1‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact le_abs_self _
    have hy0 := Real.exp_pos (-Real.pi * c)
    have hy1 : Real.exp (-Real.pi * c) ≤ 1 / 2 := hexp.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    have h3 : 2 / (1 - Real.exp (-Real.pi * c)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc _ ≤ _ := h2.trans h1
      _ ≤ 4 * (1 / (10 ^ 7 * H)) := mul_le_mul h3 hexp hy0.le (by norm_num)
      _ ≤ _ := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hzdist : ‖(∑' n, z n) - 1‖ ≤ (∑' n, r n) - 1 := by
    have hδ : HasSum (fun n : ℤ => if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
    have hδ' : HasSum (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    have h1 := hzsum.hasSum.sub hδ
    have h2 := hrsum.hasSum.sub hδ'
    refine le_of_eq_of_le (by rw [h1.tsum_eq]) (tsum_of_norm_bounded h2 fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp [z, r]
    · simp only [hn, ite_false, sub_zero]; exact (hznorm n).le
  -- Poisson summation
  have ha : (0 : ℝ) < (((1 / c : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have hP := Complex.tsum_exp_neg_quadratic ha (((x / c : ℝ) : ℂ))
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hπC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hHC : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH0.ne'
  have hcval : (c : ℂ) = 2 * Real.pi * H := by rw [hc]; push_cast; ring
  have hL : ∀ n : ℤ, Complex.exp (-Real.pi * ((1 / c : ℝ) : ℂ) * (n : ℂ) ^ 2
        + 2 * Real.pi * ((x / c : ℝ) : ℂ) * n)
      = ((Real.exp (x ^ 2 / (2 * H)) * Real.exp (-((n : ℝ) - x) ^ 2 / (2 * H)) : ℝ) : ℂ) := by
    intro n
    rw [← Real.exp_add]
    push_cast
    congr 1
    rw [hcval]; field_simp; ring
  have hR : ∀ n : ℤ, Complex.exp (-Real.pi / ((1 / c : ℝ) : ℂ)
        * ((n : ℂ) + Complex.I * ((x / c : ℝ) : ℂ)) ^ 2)
      = ((Real.exp (x ^ 2 / (2 * H)) : ℝ) : ℂ) * z n := by
    intro n
    simp only [z]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    rw [hcval]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsqrt : (1 : ℂ) / ((1 / c : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt c : ℝ) : ℂ) := by
    have e1 : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [e1, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    push_cast
    rw [one_div_one_div]
  simp only [hL, hR] at hP
  rw [hsqrt, tsum_mul_left, ← Complex.ofReal_tsum, tsum_mul_left, Complex.ofReal_mul] at hP
  have hE : ((Real.exp (x ^ 2 / (2 * H)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hfin : ((∑' j : ℤ, Real.exp (-((j : ℝ) - x) ^ 2 / (2 * H)) : ℝ) : ℂ)
      = ((Real.sqrt c : ℝ) : ℂ) * ∑' n, z n := by
    apply mul_left_cancel₀ hE
    rw [hP]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hfin]
  have e2 : ((Real.sqrt c : ℝ) : ℂ) * (∑' n, z n) - ((Real.sqrt c : ℝ) : ℂ)
      = ((Real.sqrt c : ℝ) : ℂ) * ((∑' n, z n) - 1) := by ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c)]
  exact mul_le_mul_of_nonneg_left (hzdist.trans hθ) (Real.sqrt_nonneg c)

/-! ### Part 2: Gaussian profile and its tails -/

/-- The Gaussian profile `exp(-y² / (2H) + β y)`. -/
noncomputable def gw (H β y : ℝ) : ℝ := Real.exp (-y ^ 2 / (2 * H) + β * y)

theorem gw_pos (H β y : ℝ) : 0 < gw H β y := Real.exp_pos _

theorem gw_square {H : ℝ} (hH : 0 < H) (β y : ℝ) :
    gw H β y = Real.exp (β ^ 2 * H / 2) * Real.exp (-(y - β * H) ^ 2 / (2 * H)) := by
  unfold gw
  rw [← Real.exp_add]; congr 1; field_simp; ring

theorem summable_gw {H : ℝ} (hH : 0 < H) (β s : ℝ) :
    Summable (fun j : ℤ => gw H β ((j : ℝ) - s)) := by
  refine ((summable_gauss_int hH (s + β * H)).mul_left (Real.exp (β ^ 2 * H / 2))).congr fun j => ?_
  rw [gw_square hH]; congr 3; ring

theorem tsum_gw {H : ℝ} (hH : 6 ≤ H) (β s : ℝ) :
    |(∑' j : ℤ, gw H β ((j : ℝ) - s))
        - Real.exp (β ^ 2 * H / 2) * Real.sqrt (2 * Real.pi * H)|
      ≤ Real.exp (β ^ 2 * H / 2) * (Real.sqrt (2 * Real.pi * H) * (1 / (10 ^ 6 * H))) := by
  have hH0 : 0 < H := by linarith
  have h1 : (∑' j : ℤ, gw H β ((j : ℝ) - s))
      = Real.exp (β ^ 2 * H / 2)
        * ∑' j : ℤ, Real.exp (-((j : ℝ) - (s + β * H)) ^ 2 / (2 * H)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [gw_square hH0]; congr 3; ring
  rw [h1, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (theta_near hH _) (Real.exp_pos _).le

/-- Any finite sum of Gaussian profile values over natural numbers. -/
theorem sum_gw_le {H : ℝ} (hH : 6 ≤ H) (β s : ℝ) (S : Finset ℕ) :
    ∑ j ∈ S, gw H β ((j : ℝ) - s)
      ≤ Real.exp (β ^ 2 * H / 2) * Real.sqrt (2 * Real.pi * H) * (1 + 1 / (10 ^ 6 * H)) := by
  have hH0 : 0 < H := by linarith
  have h1 := (summable_gw hH0 β s).sum_le_tsum (S.map Nat.castEmbedding)
    (fun j _ => (gw_pos H β _).le)
  rw [Finset.sum_map] at h1
  simp only [Nat.castEmbedding_apply, Int.cast_natCast] at h1
  have h2 := (abs_le.mp (tsum_gw hH β s)).2
  calc _ ≤ _ := h1
    _ ≤ _ := by nlinarith

/-- A geometrically dominated finite sum. -/
theorem sum_le_geom {T : Finset ℤ} {g : ℤ → ℝ} {φ : ℤ → ℕ} {g₀ r : ℝ} (hg₀ : 0 ≤ g₀) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hφ : Set.InjOn φ T) (hg : ∀ j ∈ T, g j ≤ g₀ * r ^ φ j) :
    ∑ j ∈ T, g j ≤ g₀ / (1 - r) := by
  have h1 : ∑ j ∈ T, r ^ φ j = ∑ m ∈ T.image φ, r ^ m := (Finset.sum_image hφ).symm
  have h2 : ∑ m ∈ T.image φ, r ^ m ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun m _ => pow_nonneg hr0 m
  calc ∑ j ∈ T, g j ≤ ∑ j ∈ T, g₀ * r ^ φ j := Finset.sum_le_sum hg
    _ = g₀ * ∑ j ∈ T, r ^ φ j := by rw [Finset.mul_sum]
    _ ≤ g₀ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (h1 ▸ h2) hg₀
    _ = _ := (div_eq_mul_inv _ _).symm

/-- Decay of the profile beyond a point `y₀ ≥ 0`. -/
theorem gw_decay {H β y₀ y : ℝ} (hH : 0 < H) :
    gw H β y ≤ gw H β y₀ * Real.exp (-(y₀ / H - β) * (y - y₀)) := by
  unfold gw
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have : 0 ≤ (y - y₀) ^ 2 / (2 * H) := by positivity
  have e : -y ^ 2 / (2 * H) + β * y
      = -y₀ ^ 2 / (2 * H) + β * y₀ + -(y₀ / H - β) * (y - y₀) - (y - y₀) ^ 2 / (2 * H) := by
    field_simp; ring
  linarith

/-- Upper tail of the profile, for lattice points `j ≥ m`. -/
theorem gw_upper_tail {H β s : ℝ} (hH : 0 < H) {m : ℤ} {r : ℝ}
    (hr : Real.exp (-(((m : ℝ) - s) / H - β)) ≤ r) (hr1 : r < 1) (T : Finset ℤ)
    (hT : ∀ j ∈ T, m ≤ j) :
    ∑ j ∈ T, gw H β ((j : ℝ) - s) ≤ gw H β ((m : ℝ) - s) / (1 - r) := by
  have hr0 : 0 ≤ r := (Real.exp_pos _).le.trans hr
  refine sum_le_geom (φ := fun j => (j - m).toNat) (gw_pos _ _ _).le hr0 hr1 ?_ ?_
  · intro i hi j hj hij
    have h1 := hT i hi
    have h2 := hT j hj
    simp only at hij
    omega
  · intro j hj
    have h1 := hT j hj
    refine (gw_decay hH).trans (mul_le_mul_of_nonneg_left ?_ (gw_pos _ _ _).le)
    have h3 : ((j - m).toNat : ℝ) = (j : ℝ) - m := by
      have : (((j - m).toNat : ℤ) : ℝ) = ((j - m : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this ⊢; exact this
    calc _ = Real.exp (-(((m : ℝ) - s) / H - β)) ^ (j - m).toNat := by
          rw [← Real.exp_natCast_mul, h3]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hr _

/-- Lower tail of the profile, for lattice points `j ≤ m`. -/
theorem gw_lower_tail {H β s : ℝ} (hH : 0 < H) {m : ℤ} {r : ℝ}
    (hr : Real.exp (-((s - (m : ℝ)) / H + β)) ≤ r) (hr1 : r < 1) (T : Finset ℤ)
    (hT : ∀ j ∈ T, j ≤ m) :
    ∑ j ∈ T, gw H β ((j : ℝ) - s) ≤ gw H β ((m : ℝ) - s) / (1 - r) := by
  have hneg : ∀ y, gw H β y = gw H (-β) (-y) := fun y => by unfold gw; congr 1; ring
  have h1 := gw_upper_tail (H := H) (β := -β) (s := -s) hH (m := -m) (r := r)
    (by refine le_of_eq_of_le ?_ hr; congr 1; push_cast; ring) hr1
    (T.map (Equiv.neg ℤ).toEmbedding) (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      have := hT i hi
      simp only [Equiv.coe_toEmbedding, Equiv.neg_apply]
      omega)
  rw [Finset.sum_map] at h1
  have e : ∀ i : ℤ, gw H (-β) (((-i : ℤ) : ℝ) - -s) = gw H β ((i : ℝ) - s) := fun i => by
    rw [hneg ((i : ℝ) - s)]; congr 1; push_cast; ring
  simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, e] at h1
  exact h1

/-! ### Part 3: Comparison of tilted weights with the profile -/

/-- The tilt `exp(s/H + log s - 1/(2H) + β)`: at `β = 0` the weights are nearly stationary at `s`. -/
noncomputable def tl (H s β : ℝ) : ℝ := Real.exp (s / H + Real.log s - 1 / (2 * H) + β)

theorem tl_pos (H s β : ℝ) : 0 < tl H s β := Real.exp_pos _

theorem tw_succ {H s : ℝ} (hs : 0 < s) (β : ℝ) (j : ℕ) :
    tiltedWeight (tl H s β) (1 / H) (j + 1)
      = tiltedWeight (tl H s β) (1 / H) j
        * (s / (j + 1 : ℝ) * Real.exp (-((j : ℝ) - s) / H - 1 / (2 * H) + β)) := by
  have h1 : tl H s β = s * Real.exp (s / H - 1 / (2 * H) + β) := by
    unfold tl
    rw [show s / H + Real.log s - 1 / (2 * H) + β = Real.log s + (s / H - 1 / (2 * H) + β) by ring,
      Real.exp_add, Real.exp_log hs]
  have hch : ((j + 1).choose 2 : ℝ) = (j.choose 2 : ℝ) + j := by
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]; push_cast; ring
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  unfold tiltedWeight
  rw [hch, Nat.factorial_succ, pow_succ]
  have e1 : Real.exp (-(1 / H) * ((j.choose 2 : ℝ) + j))
      = Real.exp (-(1 / H) * (j.choose 2 : ℝ)) * Real.exp (-(j : ℝ) / H) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-((j : ℝ) - s) / H - 1 / (2 * H) + β)
      = Real.exp (s / H - 1 / (2 * H) + β) * Real.exp (-(j : ℝ) / H) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  nth_rewrite 2 [h1]
  push_cast
  field_simp

theorem gw_succ {H : ℝ} (hH : 0 < H) (β s : ℝ) (j : ℕ) :
    gw H β (((j + 1 : ℕ) : ℝ) - s)
      = gw H β ((j : ℝ) - s) * Real.exp (-((j : ℝ) - s) / H - 1 / (2 * H) + β) := by
  unfold gw
  rw [← Real.exp_add]; congr 1; push_cast; field_simp; ring

/-- Ratio of the tilted weight to the Gaussian profile. -/
noncomputable def rat (H s β : ℝ) (j : ℕ) : ℝ :=
  tiltedWeight (tl H s β) (1 / H) j / gw H β ((j : ℝ) - s)

theorem rat_pos (H s β : ℝ) (j : ℕ) : 0 < rat H s β j :=
  div_pos (tiltedWeight_pos (tl_pos _ _ _) _ _) (gw_pos _ _ _)

theorem tw_eq_rat (H s β : ℝ) (j : ℕ) :
    tiltedWeight (tl H s β) (1 / H) j = rat H s β j * gw H β ((j : ℝ) - s) := by
  unfold rat; rw [div_mul_cancel₀ _ (gw_pos _ _ _).ne']

/-- The exact increment of the ratio. All curvature of `log Γ` is contained in the factor `s / j`. -/
theorem rat_succ {H s : ℝ} (hH : 0 < H) (hs : 0 < s) (β : ℝ) (j : ℕ) :
    rat H s β (j + 1) = rat H s β j * (s / (j + 1 : ℝ)) := by
  unfold rat
  rw [tw_succ hs, gw_succ hH]
  have := (gw_pos H β ((j : ℝ) - s)).ne'
  have := (Real.exp_pos (-((j : ℝ) - s) / H - 1 / (2 * H) + β)).ne'
  field_simp

/-- The constant in the comparison: the ratio at `⌊s⌋`. -/
noncomputable def ratC (H s β : ℝ) : ℝ := rat H s β ⌊s⌋₊

theorem ratC_pos (H s β : ℝ) : 0 < ratC H s β := rat_pos _ _ _ _

theorem rat_add_le {H s : ℝ} (hH : 0 < H) (hs : 0 < s) (β : ℝ) (m : ℕ) :
    rat H s β (⌊s⌋₊ + m) ≤ ratC H s β := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [← add_assoc, rat_succ hH hs]
    have h1 : s / (((⌊s⌋₊ + m : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Nat.lt_floor_add_one s
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_of_le_one_right (rat_pos _ _ _ _).le h1).trans ih

theorem rat_sub_le {H s : ℝ} (hH : 0 < H) (hs : 0 < s) (β : ℝ) (m j : ℕ) (hj : j + m = ⌊s⌋₊) :
    rat H s β j ≤ ratC H s β := by
  induction m generalizing j with
  | zero => rw [add_zero] at hj; rw [hj]; exact le_rfl
  | succ m ih =>
    refine le_trans ?_ (ih (j + 1) (by omega))
    rw [rat_succ hH hs]
    refine le_mul_of_one_le_right (rat_pos _ _ _ _).le ?_
    rw [one_le_div (by positivity)]
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast (show j + 1 ≤ ⌊s⌋₊ by omega)
    push_cast at h1
    exact h1.trans (Nat.floor_le hs.le)

/-- The profile bounds the tilted weights from above **at every size**. -/
theorem tw_le {H s : ℝ} (hH : 0 < H) (hs : 0 < s) (β : ℝ) (j : ℕ) :
    tiltedWeight (tl H s β) (1 / H) j ≤ ratC H s β * gw H β ((j : ℝ) - s) := by
  rw [tw_eq_rat]
  refine mul_le_mul_of_nonneg_right ?_ (gw_pos _ _ _).le
  rcases le_total ⌊s⌋₊ j with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact rat_add_le hH hs β m
  · exact rat_sub_le hH hs β (⌊s⌋₊ - j) j (by omega)

theorem rat_add_ge {H s R : ℝ} (hH : 0 < H) (hs : 0 < s) (hR0 : 0 ≤ R) (hRs : R ≤ s) (β : ℝ) (m : ℕ)
    (hm : ((⌊s⌋₊ + m : ℕ) : ℝ) ≤ s + R) :
    ratC H s β * (1 - R / s) ^ m ≤ rat H s β (⌊s⌋₊ + m) := by
  have h0 : 0 ≤ 1 - R / s := by rw [sub_nonneg, div_le_one hs]; exact hRs
  induction m with
  | zero => simp [ratC]
  | succ m ih =>
    rw [← add_assoc, rat_succ hH hs, pow_succ, ← mul_assoc]
    have hm' : ((⌊s⌋₊ + m : ℕ) : ℝ) + 1 ≤ s + R := by push_cast at hm ⊢; linarith
    refine mul_le_mul (ih (by linarith)) ?_ h0 (rat_pos _ _ _ _).le
    have hp : (0 : ℝ) < ((⌊s⌋₊ + m : ℕ) : ℝ) + 1 := by positivity
    calc 1 - R / s ≤ s / (s + R) := by
          rw [le_div_iff₀ (by linarith)]
          have : (1 - R / s) * (s + R) = s - R ^ 2 / s := by field_simp; ring
          rw [this]; have : 0 ≤ R ^ 2 / s := by positivity
          linarith
      _ ≤ _ := div_le_div_of_nonneg_left hs.le hp hm'

theorem rat_sub_ge {H s R : ℝ} (hH : 0 < H) (hs : 0 < s) (hRs : R ≤ s) (β : ℝ) (m j : ℕ)
    (hj : j + m = ⌊s⌋₊) (hjR : s - R ≤ (j : ℝ)) :
    ratC H s β * (1 - R / s) ^ m ≤ rat H s β j := by
  have h0 : 0 ≤ 1 - R / s := by rw [sub_nonneg, div_le_one hs]; exact hRs
  induction m generalizing j with
  | zero => rw [add_zero] at hj; rw [hj]; simp [ratC]
  | succ m ih =>
    have h1 := ih (j + 1) (by omega) (by push_cast; linarith)
    rw [rat_succ hH hs] at h1
    have hp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : 1 - R / s ≤ ((j : ℝ) + 1) / s := by
      rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']; linarith
    calc _ = ratC H s β * (1 - R / s) ^ m * (1 - R / s) := by rw [pow_succ]; ring
      _ ≤ rat H s β j * (s / ((j : ℝ) + 1)) * (((j : ℝ) + 1) / s) :=
          mul_le_mul h1 h2 h0 (mul_pos (rat_pos _ _ _ _) (by positivity)).le
      _ = _ := by field_simp

/-- The matching lower bound on the window `|j - s| ≤ R`. -/
theorem tw_ge {H s R : ℝ} (hH : 0 < H) (hs : 0 < s) (hR0 : 0 ≤ R) (hRs : R ≤ s) (β : ℝ) {j : ℕ}
    (hj : |(j : ℝ) - s| ≤ R) :
    ratC H s β * (1 - (R + 1) ^ 2 / s) * gw H β ((j : ℝ) - s)
      ≤ tiltedWeight (tl H s β) (1 / H) j := by
  rw [tw_eq_rat]
  refine mul_le_mul_of_nonneg_right ?_ (gw_pos _ _ _).le
  have hR1 : R / s ≤ 1 := by rw [div_le_one hs]; exact hRs
  have hRd : 0 ≤ R / s := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp hj
  have hf1 := Nat.floor_le hs.le
  have hf2 := Nat.lt_floor_add_one s
  have key : ∀ m : ℕ, (m : ℝ) ≤ R + 1 → 1 - (R + 1) ^ 2 / s ≤ (1 - R / s) ^ m := by
    intro m hm
    have hb := one_add_mul_le_pow (a := -(R / s)) (by linarith) m
    rw [← sub_eq_add_neg] at hb
    refine le_trans ?_ hb
    have h3 : (m : ℝ) * (R / s) ≤ (R + 1) ^ 2 / s := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hs]; nlinarith
    linarith
  have hC := (ratC_pos H s β).le
  rcases le_total ⌊s⌋₊ j with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    refine le_trans (mul_le_mul_of_nonneg_left (key m ?_) hC)
      (rat_add_ge hH hs hR0 hRs β m (by linarith))
    push_cast at h2; linarith
  · refine le_trans (mul_le_mul_of_nonneg_left (key (⌊s⌋₊ - j) ?_) hC)
      (rat_sub_ge hH hs hRs β (⌊s⌋₊ - j) j (by omega) (by linarith))
    rw [Nat.cast_sub h]; linarith

/-! ### Part 4: The saddle -/

/-- Standing numerical hypotheses for a saddle with mean `s` and cap `d`. -/
structure GaussReg (H s R : ℝ) (d : ℕ) : Prop where
  hH : 6 ≤ H
  hs : 0 < s
  hR : 4 * H ≤ R
  hRs : (R + 1) ^ 2 / s ≤ 1 / (10 ^ 6 * H)
  hRe : Real.exp (-R ^ 2 / (4 * H)) ≤ 1 / (10 ^ 6 * H)
  hlo : 2 * H - 201 / 100 ≤ (d : ℝ) + 1 - s
  hhi : (d : ℝ) ≤ s + R

theorem GaussReg.R_le {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) : R ≤ s := by
  have h1 := h.hRs
  have hH := h.hH
  have h2 := h.hR
  rw [div_le_iff₀ h.hs] at h1
  have h3 : 1 / (10 ^ 6 * H) * s ≤ 1 * s := by
    refine mul_le_mul_of_nonneg_right ?_ h.hs.le
    rw [div_le_one (by positivity)]; nlinarith
  nlinarith

theorem GaussReg.sqrt_ge {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) :
    6139 / 1000 ≤ Real.sqrt (2 * Real.pi * H) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := Real.pi_gt_d4
  have := h.hH
  nlinarith

theorem exp_num_a : Real.exp (-(33 / 20 : ℝ)) ≤ 1 / 5 := by
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have h1 : Real.exp (33 / 20 : ℝ) ^ 20 = Real.exp 1 ^ 33 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (20 : ℕ) ≠ 0) (Real.exp_pos _).le ?_
  rw [h1]
  calc (5 : ℝ) ^ 20 ≤ (2718 / 1000 : ℝ) ^ 33 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _

theorem exp_num_b : Real.exp (-(79 / 10 : ℝ)) ≤ 372 / 10 ^ 6 := by
  rw [Real.exp_neg, inv_eq_one_div, show (372 / 10 ^ 6 : ℝ) = 1 / (10 ^ 6 / 372) by norm_num]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have h1 : Real.exp (79 / 10 : ℝ) ^ 10 = Real.exp 1 ^ 79 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (Real.exp_pos _).le ?_
  rw [h1]
  calc (10 ^ 6 / 372 : ℝ) ^ 10 ≤ (27182 / 10000 : ℝ) ^ 79 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _

/-- The first omitted weight and all later ones. -/
theorem GaussReg.upper_tail {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) {β : ℝ}
    (hβ : |β| ≤ 1 / (25 * H)) (T : Finset ℤ) (hT : ∀ j ∈ T, (d : ℤ) + 1 ≤ j) :
    ∑ j ∈ T, gw H β ((j : ℝ) - s) ≤ 279 / (10 ^ 5 * H) := by
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  obtain ⟨hβ1, hβ2⟩ := abs_le.mp hβ
  have hlo := h.hlo
  set y : ℝ := (((d : ℤ) + 1 : ℤ) : ℝ) - s with hy
  have hy' : 2 * H - 201 / 100 ≤ y := by rw [hy]; push_cast; linarith
  have hy0 : 0 < y := by linarith
  have hb : 1 / (25 * H) ≤ 1 / 150 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr : Real.exp (-(y / H - β)) ≤ 1 / 5 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) exp_num_a
    have h1 : (166 / 100 : ℝ) ≤ y / H := by rw [le_div_iff₀ hH0]; linarith
    linarith
  refine (gw_upper_tail hH0 hr (by norm_num) T hT).trans ?_
  have hg : gw H β y ≤ 372 / 10 ^ 6 * (6 / H) := by
    unfold gw
    have h1 : -y ^ 2 / (2 * H) + β * y ≤ -(79 / 10) + -(2 * (H - 6)) := by
      have h2 : β * y ≤ 1 / (25 * H) * y := mul_le_mul_of_nonneg_right hβ2 hy0.le
      have h3 : -y ^ 2 / (2 * H) + 1 / (25 * H) * y = -(y * (y - 2 / 25)) / (2 * H) := by
        field_simp; ring
      have h4 : -(y * (y - 2 / 25)) / (2 * H) ≤ -(79 / 10) + -(2 * (H - 6)) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul hy' (show 2 * H - 201 / 100 - 2 / 25 ≤ y - 2 / 25 by linarith)
          (by linarith) hy0.le]
      linarith
    refine (Real.exp_le_exp.mpr h1).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul exp_num_b ?_ (Real.exp_pos _).le (by norm_num)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hH0]
    nlinarith [Real.add_one_le_exp (2 * (H - 6))]
  calc gw H β y / (1 - 1 / 5) ≤ (372 / 10 ^ 6 * (6 / H)) / (1 - 1 / 5) :=
        div_le_div_of_nonneg_right hg (by norm_num)
    _ = _ := by field_simp; norm_num

theorem GaussReg.lower_tail {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) {β : ℝ}
    (hβ : |β| ≤ 1 / (25 * H)) (T : Finset ℤ) (hT : ∀ j ∈ T, (j : ℝ) < s - R) :
    ∑ j ∈ T, gw H β ((j : ℝ) - s) ≤ 2 / (10 ^ 6 * H) := by
  have hH := h.hH
  have hR := h.hR
  have hH0 : 0 < H := by linarith
  obtain ⟨hβ1, hβ2⟩ := abs_le.mp hβ
  have hT' : ∀ j ∈ T, j ≤ ⌈s - R⌉ - 1 := fun j hj => by
    have := Int.lt_ceil.mpr (hT j hj); omega
  have hm : ((⌈s - R⌉ - 1 : ℤ) : ℝ) < s - R := by
    have := Int.ceil_lt_add_one (s - R); push_cast; linarith
  set m : ℤ := ⌈s - R⌉ - 1
  have hb : 1 / (25 * H) ≤ 1 / 150 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz : R < s - (m : ℝ) := by linarith
  set z := s - (m : ℝ) with hzdef
  have hz0 : 0 < z := by linarith
  have hr : Real.exp (-(z / H + β)) ≤ 1 / 2 := by
    have h1 : (4 : ℝ) ≤ z / H := by rw [le_div_iff₀ hH0]; linarith
    have h2 := Real.add_one_le_exp (z / H + β)
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine (gw_lower_tail hH0 hr (by norm_num) T hT').trans ?_
  have hg : gw H β ((m : ℝ) - s) ≤ 1 / (10 ^ 6 * H) := by
    refine le_trans ?_ h.hRe
    unfold gw
    refine Real.exp_le_exp.mpr ?_
    have e1 : (m : ℝ) - s = -z := by rw [hzdef]; ring
    rw [e1]
    have h2 : β * -z ≤ 1 / (25 * H) * z := by nlinarith
    have h3 : -(-z) ^ 2 / (2 * H) + 1 / (25 * H) * z ≤ -R ^ 2 / (4 * H) := by
      have e2 : -(-z) ^ 2 / (2 * H) + 1 / (25 * H) * z = (-2 * z ^ 2 + 4 / 25 * z) / (4 * H) := by
        field_simp; ring
      rw [e2]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    linarith
  calc _ ≤ 1 / (10 ^ 6 * H) / (1 - 1 / 2) := div_le_div_of_nonneg_right hg (by norm_num)
    _ = _ := by field_simp; norm_num

/-- The Gaussian profile summed over the sizes `j ≤ d` in the window. -/
theorem GaussReg.window_ge {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) {β : ℝ}
    (hβ : |β| ≤ 1 / (25 * H)) :
    Real.exp (β ^ 2 * H / 2) * (Real.sqrt (2 * Real.pi * H) * (1 - 1 / (10 ^ 6 * H)))
        - 280 / (10 ^ 5 * H)
      ≤ ∑ j ∈ (Finset.range (d + 1)).filter (fun j : ℕ => |(j : ℝ) - s| ≤ R),
          gw H β ((j : ℝ) - s) := by
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  set W := (Finset.range (d + 1)).filter (fun j : ℕ => |(j : ℝ) - s| ≤ R)
  have h1 : (∑' j : ℤ, gw H β ((j : ℝ) - s))
      ≤ ∑ j ∈ W, gw H β ((j : ℝ) - s) + 279 / (10 ^ 5 * H) + 2 / (10 ^ 6 * H) := by
    refine (summable_gw hH0 β s).tsum_le_of_sum_le fun S => ?_
    set S1 := S.filter (fun j => (d : ℤ) + 1 ≤ j)
    set S2 := (S.filter (fun j => ¬ (d : ℤ) + 1 ≤ j)).filter (fun j : ℤ => (j : ℝ) < s - R)
    set S3 := (S.filter (fun j => ¬ (d : ℤ) + 1 ≤ j)).filter (fun j : ℤ => ¬ (j : ℝ) < s - R)
    have e1 : ∑ j ∈ S, gw H β ((j : ℝ) - s) = ∑ j ∈ S1, gw H β ((j : ℝ) - s)
        + (∑ j ∈ S2, gw H β ((j : ℝ) - s) + ∑ j ∈ S3, gw H β ((j : ℝ) - s)) := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]
    have e2 := h.upper_tail hβ S1 fun j hj => (Finset.mem_filter.mp hj).2
    have e3 := h.lower_tail hβ S2 fun j hj => (Finset.mem_filter.mp hj).2
    have e4 : ∑ j ∈ S3, gw H β ((j : ℝ) - s) ≤ ∑ j ∈ W, gw H β ((j : ℝ) - s) := by
      have e5 : ∑ j ∈ W, gw H β ((j : ℝ) - s)
          = ∑ j ∈ W.map Nat.castEmbedding, gw H β (((j : ℤ) : ℝ) - s) := by
        rw [Finset.sum_map]; simp
      rw [e5]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => (gw_pos _ _ _).le
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      obtain ⟨-, hj3⟩ := Finset.mem_filter.mp hj1
      rw [not_lt] at hj2
      have hj0 : 0 ≤ j := by
        have : (0 : ℝ) ≤ (j : ℝ) := by linarith [h.R_le]
        exact_mod_cast this
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
      have hid : (i : ℝ) ≤ d := by exact_mod_cast (show i ≤ d by omega)
      push_cast at hj2
      rw [abs_le]; constructor <;> linarith [h.hhi]
    linarith
  have h2 := (abs_le.mp (tsum_gw hH β s)).1
  have h3 : 279 / (10 ^ 5 * H) + 2 / (10 ^ 6 * H) ≤ 280 / (10 ^ 5 * H) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < H ^ 2 := by positivity
    ring_nf; nlinarith
  nlinarith

theorem GaussReg.ratio_lower {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) {β : ℝ} {j : ℕ}
    (hj : |(j : ℝ) - s| ≤ R) :
    ratC H s β * (1 - 1 / (10 ^ 6 * H)) * gw H β ((j : ℝ) - s)
      ≤ tiltedWeight (tl H s β) (1 / H) j := by
  have hH0 : 0 < H := by linarith [h.hH]
  refine le_trans ?_ (tw_ge hH0 h.hs (by linarith [h.hR]) h.R_le β hj)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (ratC_pos _ _ _).le) (gw_pos _ _ _).le
  linarith [h.hRs]

theorem expb_bounds {H β : ℝ} (hH : 6 ≤ H) (hβ : |β| ≤ 1 / (25 * H)) :
    1 ≤ Real.exp (β ^ 2 * H / 2) ∧ Real.exp (β ^ 2 * H / 2) ≤ 1 + 9 / (10 ^ 4 * H) := by
  have hH0 : 0 < H := by linarith
  have h1 : β ^ 2 * H / 2 ≤ 8 / (10 ^ 4 * H) := by
    have h2 : β ^ 2 ≤ (1 / (25 * H)) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hβ).1]) (abs_le.mp hβ).2
    calc β ^ 2 * H / 2 ≤ (1 / (25 * H)) ^ 2 * H / 2 := by gcongr
      _ = _ := by field_simp; norm_num
  have h0 : 0 ≤ β ^ 2 * H / 2 := by positivity
  refine ⟨Real.one_le_exp h0, ?_⟩
  set x := 8 / (10 ^ 4 * H) with hx
  have hx1 : x ≤ 1 / 100 := by rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hH]
  have hx0 : 0 < x := by positivity
  have h3 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_pos hx0]; linarith)
    linarith [(abs_le.mp this).2]
  have h4 : 9 / (10 ^ 4 * H) = 9 / 8 * x := by rw [hx]; field_simp
  rw [h4]
  have := Real.exp_le_exp.mpr h1
  nlinarith

/-- Lower bound for the normaliser: the two tails cost at most `5.2 · 10⁻⁴ / H` (relative). -/
theorem GaussReg.Z_ge {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) {β : ℝ} (hβ : |β| ≤ 1 / (25 * H)) :
    ratC H s β * (Real.sqrt (2 * Real.pi * H)
        * (Real.exp (β ^ 2 * H / 2) - 52 / (10 ^ 5 * H)))
      ≤ tiltedZ d (tl H s β) (1 / H) := by
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  have hC := ratC_pos H s β
  have h1 := h.window_ge hβ
  have hsq := h.sqrt_ge
  obtain ⟨hx1, hx2⟩ := expb_bounds hH hβ
  set W := (Finset.range (d + 1)).filter (fun j : ℕ => |(j : ℝ) - s| ≤ R)
  set S := Real.sqrt (2 * Real.pi * H)
  set E := Real.exp (β ^ 2 * H / 2)
  set u : ℝ := 1 / (10 ^ 6 * H) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 10 ^ 6 := by
    rw [hu]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hE2 : E ≤ 2 := hx2.trans (by
    have : 9 / (10 ^ 4 * H) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith)
  have e1 : 280 / (10 ^ 5 * H) = 2800 * u := by rw [hu]; field_simp; norm_num
  have e2 : 52 / (10 ^ 5 * H) = 520 * u := by rw [hu]; field_simp; norm_num
  rw [e1] at h1
  rw [e2]
  have h2 : ∑ j ∈ W, ratC H s β * (1 - u) * gw H β ((j : ℝ) - s)
      ≤ tiltedZ d (tl H s β) (1 / H) := by
    unfold tiltedZ
    refine (Finset.sum_le_sum fun j hj => h.ratio_lower (Finset.mem_filter.mp hj).2).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => (tiltedWeight_pos (tl_pos _ _ _) _ _).le
  rw [← Finset.mul_sum] at h2
  refine le_trans ?_ h2
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h3 : (1 - u) * (E * (S * (1 - u)) - 2800 * u) ≤ (1 - u) * ∑ j ∈ W, gw H β ((j : ℝ) - s) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  refine le_trans ?_ h3
  -- `2800 / 6.139 < 457`
  have hS0 : 0 < S := by linarith
  have hES : E * S * u ≤ 2 * S * u := by gcongr
  have h4 : 2800 * u ≤ 457 * S * u := by
    have : 2800 ≤ 457 * S := by linarith
    exact mul_le_mul_of_nonneg_right this hu0.le
  have e3 : (1 - u) * (E * (S * (1 - u)) - 2800 * u)
      = S * E - 2 * (E * S * u) + E * S * u * u - 2800 * u + 2800 * u * u := by ring
  rw [e3]
  have : 0 ≤ E * S * u * u := by positivity
  have : 0 ≤ 2800 * u * u := by positivity
  nlinarith

theorem Z_le {H s : ℝ} (hH : 6 ≤ H) (hs : 0 < s) (β : ℝ) (d : ℕ) :
    tiltedZ d (tl H s β) (1 / H)
      ≤ ratC H s β * (Real.exp (β ^ 2 * H / 2) * Real.sqrt (2 * Real.pi * H)
          * (1 + 1 / (10 ^ 6 * H))) := by
  unfold tiltedZ
  calc _ ≤ ∑ j ∈ Finset.range (d + 1), ratC H s β * gw H β ((j : ℝ) - s) :=
        Finset.sum_le_sum fun j _ => tw_le (by linarith) hs β j
    _ = ratC H s β * ∑ j ∈ Finset.range (d + 1), gw H β ((j : ℝ) - s) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_gw_le hH β s _) (ratC_pos _ _ _).le

theorem ratC_shift {H s : ℝ} (β : ℝ) :
    ratC H s β = ratC H s 0 * Real.exp (β * s) := by
  unfold ratC rat gw tiltedWeight tl
  set c := ⌊s⌋₊
  have e1 : Real.exp (s / H + Real.log s - 1 / (2 * H) + β) ^ c
      = Real.exp (s / H + Real.log s - 1 / (2 * H) + 0) ^ c * Real.exp (β * c) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-((c : ℝ) - s) ^ 2 / (2 * H) + β * ((c : ℝ) - s))
      = Real.exp (-((c : ℝ) - s) ^ 2 / (2 * H) + 0 * ((c : ℝ) - s)) * Real.exp (β * c)
        * (Real.exp (β * s))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  have h1 := (Real.exp_pos (β * c)).ne'
  have h2 := (Real.exp_pos (β * s)).ne'
  have h3 := (Real.exp_pos (-((c : ℝ) - s) ^ 2 / (2 * H) + 0 * ((c : ℝ) - s))).ne'
  field_simp

/-- Convexity of `log Z` along the tilt. -/
theorem logZ_slope {d : ℕ} (hd : 1 ≤ d) (H s β₁ β₂ : ℝ) :
    finMean d (tiltedPMF d (tl H s β₁) (1 / H)) * (β₂ - β₁)
        ≤ Real.log (tiltedZ d (tl H s β₂) (1 / H)) - Real.log (tiltedZ d (tl H s β₁) (1 / H)) ∧
    Real.log (tiltedZ d (tl H s β₂) (1 / H)) - Real.log (tiltedZ d (tl H s β₁) (1 / H))
        ≤ finMean d (tiltedPMF d (tl H s β₂) (1 / H)) * (β₂ - β₁) := by
  have h1 := tilted_legendre_min hd (1 / H)
    (v := finMean d (tiltedPMF d (tl H s β₁) (1 / H))) (l := 1) one_pos (tl_pos H s β₁)
    (tl_pos H s β₂) (div_one _).symm
  have h2 := tilted_legendre_min hd (1 / H)
    (v := finMean d (tiltedPMF d (tl H s β₂) (1 / H))) (l := 1) one_pos (tl_pos H s β₂)
    (tl_pos H s β₁) (div_one _).symm
  have e : ∀ β, Real.log (tl H s β) = s / H + Real.log s - 1 / (2 * H) + β :=
    fun β => Real.log_exp _
  rw [e, e] at h1 h2
  constructor <;> nlinarith

theorem GaussReg.gain {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) {β : ℝ} (hβ : β ^ 2 = (1 / (25 * H)) ^ 2) :
    Real.exp (β * s) * tiltedZ d (tl H s 0) (1 / H) < tiltedZ d (tl H s β) (1 / H) := by
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  have hβ' : |β| ≤ 1 / (25 * H) := by
    rw [← abs_of_pos (show 0 < 1 / (25 * H) by positivity)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hβ |>.le
  have h1 := h.Z_ge hβ'
  have h2 := Z_le hH h.hs 0 d
  have hsq := h.sqrt_ge
  rw [ratC_shift] at h1
  set S := Real.sqrt (2 * Real.pi * H)
  set C := ratC H s 0
  have hC : 0 < C := ratC_pos _ _ _
  have hE := Real.exp_pos (β * s)
  have hx : 1 + 8 / (10 ^ 4 * H) ≤ Real.exp (β ^ 2 * H / 2) := by
    have e : β ^ 2 * H / 2 = 8 / (10 ^ 4 * H) := by rw [hβ]; field_simp; norm_num
    rw [e]; linarith [Real.add_one_le_exp (8 / (10 ^ 4 * H))]
  have e0 : Real.exp ((0 : ℝ) ^ 2 * H / 2) = 1 := by simp
  rw [e0, one_mul] at h2
  have hu : 0 < 1 / (10 ^ 6 * H) := by positivity
  have e1 : 8 / (10 ^ 4 * H) = 800 * (1 / (10 ^ 6 * H)) := by field_simp; norm_num
  have e2 : 52 / (10 ^ 5 * H) = 520 * (1 / (10 ^ 6 * H)) := by field_simp; norm_num
  have hS0 : 0 < S := by linarith
  calc _ ≤ Real.exp (β * s) * (C * (S * (1 + 1 / (10 ^ 6 * H)))) :=
        mul_le_mul_of_nonneg_left h2 hE.le
    _ = C * Real.exp (β * s) * (S * (1 + 1 / (10 ^ 6 * H))) := by ring
    _ < C * Real.exp (β * s) * (S * (Real.exp (β ^ 2 * H / 2) - 52 / (10 ^ 5 * H))) := by
        refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ hS0) (mul_pos hC hE)
        rw [e2]; rw [e1] at hx; linarith
    _ ≤ _ := h1

/-- **Lemma 13.1**: the tilt with mean `s` is `s/H + log s - 1/(2H) + β` with `|β| ≤ 0.04 / H`. -/
theorem GaussReg.saddle {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) :
    ∃ β : ℝ, |β| ≤ 1 / (25 * H) ∧ v3SaddleNu d (1 / H) s = tl H s β := by
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  have hsd : s < (d : ℝ) := by linarith [h.hlo]
  have hd : 1 ≤ d := by
    have : (0 : ℝ) < d := h.hs.trans hsd
    exact_mod_cast this
  obtain ⟨hν0, hν⟩ := v3SaddleNu_spec hd (1 / H) h.hs hsd
  set b : ℝ := 1 / (25 * H) with hb
  have hb0 : 0 < b := by positivity
  have hZ : ∀ β, 0 < tiltedZ d (tl H s β) (1 / H) := fun β => tiltedZ_pos d (tl_pos _ _ _) _
  have hm1 : s < finMean d (tiltedPMF d (tl H s b) (1 / H)) := by
    have h1 := h.gain (β := b) rfl
    have h2 := (logZ_slope hd H s 0 b).2
    have h3 := Real.log_lt_log (mul_pos (Real.exp_pos _) (hZ 0)) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (hZ 0).ne', Real.log_exp] at h3
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hm2 : finMean d (tiltedPMF d (tl H s (-b)) (1 / H)) < s := by
    have h1 := h.gain (β := -b) (neg_sq b)
    have h2 := (logZ_slope hd H s (-b) 0).1
    have h3 := Real.log_lt_log (mul_pos (Real.exp_pos _) (hZ 0)) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (hZ 0).ne', Real.log_exp] at h3
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hmono := strictMonoOn_finMean_tiltedPMF hd (1 / H)
  refine ⟨Real.log (v3SaddleNu d (1 / H) s) - (s / H + Real.log s - 1 / (2 * H)), ?_, ?_⟩
  · have h1 : v3SaddleNu d (1 / H) s < tl H s b := by
      refine (hmono.lt_iff_lt hν0 (tl_pos _ _ _)).mp ?_
      simp only [hν]; exact hm1
    have h2 : tl H s (-b) < v3SaddleNu d (1 / H) s := by
      refine (hmono.lt_iff_lt (tl_pos _ _ _) hν0).mp ?_
      simp only [hν]; exact hm2
    have h3 := Real.log_lt_log hν0 h1
    have h4 := Real.log_lt_log (tl_pos _ _ _) h2
    unfold tl at h3 h4
    rw [Real.log_exp] at h3 h4
    rw [abs_le]; constructor <;> linarith
  · unfold tl
    rw [add_sub_cancel, Real.exp_log hν0]

/-- The normalised Gaussian density. -/
noncomputable def gd (H β y : ℝ) : ℝ := gw H β y / Real.sqrt (2 * Real.pi * H)

/-- Consequences of the saddle estimate for one mean `s`. The error `10⁻³` is absolute. -/
structure SadB (H s R : ℝ) (d : ℕ) (β : ℝ) : Prop where
  hβ : |β| ≤ 1 / (25 * H)
  nu : v3SaddleNu d (1 / H) s = tl H s β
  Zlo : ratC H s β * (Real.sqrt (2 * Real.pi * H) * (999 / 1000)) ≤ tiltedZ d (tl H s β) (1 / H)
  Zhi : tiltedZ d (tl H s β) (1 / H) ≤ ratC H s β * (Real.sqrt (2 * Real.pi * H) * (1001 / 1000))
  piHi : ∀ u, v3PiExtrap d (1 / H) s u ≤ 1002 / 1000 * gd H β ((u : ℝ) - s)
  piLo : ∀ u : ℕ, |(u : ℝ) - s| ≤ R →
    998 / 1000 * gd H β ((u : ℝ) - s) ≤ v3PiExtrap d (1 / H) s u

theorem GaussReg.sadB {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) : ∃ β, SadB H s R d β := by
  obtain ⟨β, hβ, hν⟩ := h.saddle
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  have hsq := h.sqrt_ge
  obtain ⟨hx1, hx2⟩ := expb_bounds hH hβ
  have h1 := h.Z_ge hβ
  have h2 := Z_le hH h.hs β d
  have hC := ratC_pos H s β
  have hw : ∀ u, 0 < gw H β ((u : ℝ) - s) := fun u => gw_pos _ _ _
  set S := Real.sqrt (2 * Real.pi * H) with hS
  have hS0 : 0 < S := by linarith
  have hu : 1 / (10 ^ 6 * H) ≤ 1 / 10 ^ 6 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hu0 : 0 < 1 / (10 ^ 6 * H) := by positivity
  have e1 : 9 / (10 ^ 4 * H) = 900 * (1 / (10 ^ 6 * H)) := by field_simp; norm_num
  have e2 : 52 / (10 ^ 5 * H) = 520 * (1 / (10 ^ 6 * H)) := by field_simp; norm_num
  have hHu : 1 / (10 ^ 6 * H) ≤ 1 / (6 * 10 ^ 6) :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [e2] at h1
  rw [e1] at hx2
  have hlo : ratC H s β * (S * (999 / 1000)) ≤ tiltedZ d (tl H s β) (1 / H) := by
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hS0.le) hC.le
  have hhi : tiltedZ d (tl H s β) (1 / H) ≤ ratC H s β * (S * (1001 / 1000)) := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [mul_comm (Real.exp _) S, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hS0.le
    nlinarith
  have hZ := tiltedZ_pos d (tl_pos H s β) (1 / H)
  refine ⟨β, hβ, hν, hlo, hhi, fun u => ?_, fun u hu' => ?_⟩
  · unfold v3PiExtrap gd
    rw [hν, div_le_iff₀ hZ]
    refine (tw_le hH0 h.hs β u).trans ?_
    calc ratC H s β * gw H β ((u : ℝ) - s)
        ≤ 1002 / 1000 * (999 / 1000) * (ratC H s β * gw H β ((u : ℝ) - s)) := by
          have := mul_pos hC (hw u)
          linarith
      _ = 1002 / 1000 * (gw H β ((u : ℝ) - s) / S) * (ratC H s β * (S * (999 / 1000))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by have := hw u; positivity)
  · unfold v3PiExtrap gd
    rw [hν, le_div_iff₀ hZ]
    refine le_trans ?_ (h.ratio_lower hu')
    calc 998 / 1000 * (gw H β ((u : ℝ) - s) / S) * tiltedZ d (tl H s β) (1 / H)
        ≤ 998 / 1000 * (gw H β ((u : ℝ) - s) / S) * (ratC H s β * (S * (1001 / 1000))) :=
          mul_le_mul_of_nonneg_left hhi (by have := hw u; positivity)
      _ = 998 / 1000 * (1001 / 1000) * (ratC H s β * gw H β ((u : ℝ) - s)) := by field_simp
      _ ≤ (1 - 1 / (10 ^ 6 * H)) * (ratC H s β * gw H β ((u : ℝ) - s)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_pos hC (hw u)).le
      _ = _ := by ring

/-- Exponential moments of the saddle law around its mean. -/
theorem SadB.expMom {H s R : ℝ} {d : ℕ} {β : ℝ} (h : SadB H s R d β) (hH : 6 ≤ H)
    (t : ℝ) (S : Finset ℕ) :
    ∑ i ∈ S, v3PiExtrap d (1 / H) s i * Real.exp (t * ((i : ℝ) - s))
      ≤ 1003 / 1000 * Real.exp ((β + t) ^ 2 * H / 2) := by
  have hH0 : 0 < H := by linarith
  have hS0 : 0 < Real.sqrt (2 * Real.pi * H) := Real.sqrt_pos.mpr (by positivity)
  have e : ∀ y, gw H β y * Real.exp (t * y) = gw H (β + t) y := fun y => by
    unfold gw; rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ ∑ i ∈ S, 1002 / 1000 * (gw H (β + t) ((i : ℝ) - s) / Real.sqrt (2 * Real.pi * H)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (mul_le_mul_of_nonneg_right (h.piHi i) (Real.exp_pos _).le).trans (le_of_eq ?_)
        unfold gd; rw [← e]; ring
    _ = 1002 / 1000 / Real.sqrt (2 * Real.pi * H) * ∑ i ∈ S, gw H (β + t) ((i : ℝ) - s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1002 / 1000 / Real.sqrt (2 * Real.pi * H)
          * (Real.exp ((β + t) ^ 2 * H / 2) * Real.sqrt (2 * Real.pi * H)
            * (1 + 1 / (10 ^ 6 * H))) :=
        mul_le_mul_of_nonneg_left (sum_gw_le hH _ _ _) (by positivity)
    _ = 1002 / 1000 * (1 + 1 / (10 ^ 6 * H)) * Real.exp ((β + t) ^ 2 * H / 2) := by
        field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have : 1 / (10 ^ 6 * H) ≤ 1 / 10 ^ 6 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith

end ChiGnpE2E.Corr
