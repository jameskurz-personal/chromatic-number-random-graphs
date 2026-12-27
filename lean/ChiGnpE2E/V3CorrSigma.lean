module

public import ChiGnpE2E.V3CorrFixed
import Mathlib.Tactic

/-!
# The Scale `σ_tot` (`V3CorrSigma`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

If `H → ∞` then `A / D = (1 + o(1)) σ_tot` for every `k` in the band (`SZ.sigma_ratio`, with relative error
`e^{±10^{12}/√H}`). So the limit laws of `V3CorrChi` and `V3CorrFixed` hold with the paper's scale
`σ_tot` (`v3TwoLayerSigma`): `chi_interior_tot`, `chi_cheap_14_tot`, `chi_collapse_tot`, `chi_normal_iff_tot`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: The saddle weights for large `H` -/

/-- The saddle weights are Gaussian up to the factor `1 ± 1/H`. -/
theorem GaussReg.sharp {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) :
    ∃ β : ℝ, v3SaddleNu d (1 / H) s = tl H s β ∧ ∀ u : ℕ, |(u : ℝ) - s| ≤ R →
      (1 - 1 / H) * gd H β ((u : ℝ) - s) ≤ v3PiExtrap d (1 / H) s u ∧
      v3PiExtrap d (1 / H) s u ≤ (1 + 1 / H) * gd H β ((u : ℝ) - s) := by
  obtain ⟨β, hβ, hν⟩ := h.saddle
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  have hsq := h.sqrt_ge
  obtain ⟨hx1, hx2⟩ := expb_bounds hH hβ
  have h1 := h.Z_ge hβ
  have h2 := Z_le hH h.hs β d
  have hC := ratC_pos H s β
  set S := Real.sqrt (2 * Real.pi * H) with hS
  have hS0 : 0 < S := by linarith
  set v := 1 / H with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hH
  have e1 : 9 / (10 ^ 4 * H) = 9 / 10 ^ 4 * v := by rw [hv]; field_simp
  have e2 : 52 / (10 ^ 5 * H) = 52 / 10 ^ 5 * v := by rw [hv]; field_simp
  have e3 : 1 / (10 ^ 6 * H) = 1 / 10 ^ 6 * v := by rw [hv]; field_simp
  rw [e2] at h1
  rw [e1] at hx2
  rw [e3] at h2
  have hlo : ratC H s β * (S * (1 - v / 100)) ≤ tiltedZ d (tl H s β) v := by
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hS0.le) hC.le
  have hhi : tiltedZ d (tl H s β) v ≤ ratC H s β * (S * (1 + v / 100)) := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [mul_comm (Real.exp _) S, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hS0.le
    nlinarith
  have hZ := tiltedZ_pos d (tl_pos H s β) v
  refine ⟨β, hν, fun u hu => ⟨?_, ?_⟩⟩
  · have hw := gw_pos H β ((u : ℝ) - s)
    unfold v3PiExtrap gd
    rw [hν, le_div_iff₀ hZ]
    refine le_trans ?_ (h.ratio_lower hu)
    rw [e3]
    calc (1 - v) * (gw H β ((u : ℝ) - s) / S) * tiltedZ d (tl H s β) v
        ≤ (1 - v) * (gw H β ((u : ℝ) - s) / S) * (ratC H s β * (S * (1 + v / 100))) :=
          mul_le_mul_of_nonneg_left hhi (mul_nonneg (by linarith) (by positivity))
      _ = (1 - v) * (1 + v / 100) * (ratC H s β * gw H β ((u : ℝ) - s)) := by field_simp
      _ ≤ (1 - 1 / 10 ^ 6 * v) * (ratC H s β * gw H β ((u : ℝ) - s)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (mul_pos hC hw).le
      _ = _ := by ring
  · have hw := gw_pos H β ((u : ℝ) - s)
    unfold v3PiExtrap gd
    rw [hν, div_le_iff₀ hZ]
    refine (tw_le hH0 h.hs β u).trans ?_
    calc ratC H s β * gw H β ((u : ℝ) - s)
        ≤ (1 + v) * (1 - v / 100) * (ratC H s β * gw H β ((u : ℝ) - s)) := by
          have h5 : 1 ≤ (1 + v) * (1 - v / 100) := by nlinarith
          exact le_mul_of_one_le_left (mul_pos hC hw).le h5
      _ = (1 + v) * (gw H β ((u : ℝ) - s) / S) * (ratC H s β * (S * (1 - v / 100))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

/-- The logarithm of a quantity within a factor `1 ± v` of another. -/
theorem log_within {x g v : ℝ} (hg : 0 < g) (hx : 0 < x) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 4)
    (h1 : (1 - v) * g ≤ x) (h2 : x ≤ (1 + v) * g) : |Real.log x - Real.log g| ≤ 2 * v := by
  have h3 := Real.log_le_log (mul_pos (by linarith) hg) h1
  have h4 := Real.log_le_log hx h2
  rw [Real.log_mul (by linarith) hg.ne'] at h3
  rw [Real.log_mul (by linarith) hg.ne'] at h4
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + v by linarith)
  have h6 : -(2 * v) ≤ Real.log (1 - v) := by
    have h7 := Real.log_le_sub_one_of_pos (show 0 < (1 - v)⁻¹ by apply inv_pos.mpr; linarith)
    rw [Real.log_inv] at h7
    have h8 : (1 - v)⁻¹ ≤ 1 + 2 * v := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  rw [abs_le]; constructor <;> linarith

/-- The change of the Gaussian exponent when the centre moves from `s` to `s₀`. -/
theorem exponent_pieces {H s s0 u : ℝ} (hH : 10 ^ 16 ≤ H) (hs0 : H ^ 3 ≤ s0) (hδ : |s - s0| ≤ 1 / H ^ 2)
    (hy : |u - s| ≤ 3 * H) :
    |Real.log s - Real.log s0| ≤ 1 / H ∧
      |(u - s) ^ 2 / (2 * H) - (u - s0) ^ 2 / (2 * H)| ≤ 1 / H ∧
      0 ≤ (u - s0) ^ 2 / 2 * (1 / s0) ∧ (u - s0) ^ 2 / 2 * (1 / s0) ≤ 8 * (1 / H) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hv0 : 0 < 1 / H := by positivity
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH1
  have hs1 : 2 ≤ s0 := by
    refine le_trans ?_ hs0
    calc (2 : ℝ) ≤ H := by linarith
      _ = H ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hH1 (by norm_num)
  have hs00 : 0 < s0 := by linarith
  have hδ1 : 1 / H ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hH2
  have hδ' : 1 / H ^ 2 ≤ 1 / 10 ^ 16 * (1 / H) := by
    have e : 1 / H ^ 2 = 1 / H * (1 / H) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hH) hv0.le
  obtain ⟨b3, b4⟩ := abs_le.mp hδ
  obtain ⟨b1, b2⟩ := abs_le.mp hy
  have hs' : 1 ≤ s := by linarith
  have hs'0 : 0 < s := by linarith
  have habs := abs_nonneg (s - s0)
  refine ⟨?_, ?_, by positivity, ?_⟩
  · have a1 := Real.log_le_sub_one_of_pos (div_pos hs'0 hs00)
    have a2 := Real.log_le_sub_one_of_pos (div_pos hs00 hs'0)
    rw [Real.log_div hs'0.ne' hs00.ne'] at a1
    rw [Real.log_div hs00.ne' hs'0.ne'] at a2
    have a3 : s / s0 - 1 ≤ |s - s0| := by
      have e : s / s0 - 1 = (s - s0) / s0 := by field_simp
      rw [e, div_le_iff₀ hs00]
      nlinarith [le_abs_self (s - s0)]
    have a4 : s0 / s - 1 ≤ |s - s0| := by
      have e : s0 / s - 1 = -(s - s0) / s := by field_simp; ring
      rw [e, div_le_iff₀ hs'0]
      nlinarith [neg_abs_le (s - s0)]
    rw [abs_le]; constructor <;> linarith
  · have e : (u - s) ^ 2 / (2 * H) - (u - s0) ^ 2 / (2 * H)
        = -(s - s0) * (2 * (u - s) + (s - s0)) / (2 * H) := by ring
    rw [e, abs_div, abs_of_pos (show 0 < 2 * H by positivity), div_le_iff₀ (by positivity), abs_mul, abs_neg]
    have a1 : |2 * (u - s) + (s - s0)| ≤ 7 * H := by
      rw [abs_le]; constructor <;> linarith
    calc |s - s0| * |2 * (u - s) + (s - s0)| ≤ 1 / 10 ^ 16 * (1 / H) * (7 * H) :=
          mul_le_mul (hδ.trans hδ') a1 (abs_nonneg _) (by positivity)
      _ = 7 / 10 ^ 16 := by field_simp
      _ ≤ 2 := by norm_num
      _ = _ := by field_simp
  · have a1 : |u - s0| ≤ 4 * H := by rw [abs_le]; constructor <;> linarith
    have a2 : (u - s0) ^ 2 ≤ 16 * H ^ 2 := by
      rw [← sq_abs]
      calc |u - s0| ^ 2 ≤ (4 * H) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
        _ = _ := by ring
    have a3 : 1 / s0 ≤ 1 / H ^ 3 := one_div_le_one_div_of_le (by positivity) hs0
    calc _ ≤ 16 * H ^ 2 / 2 * (1 / H ^ 3) :=
          mul_le_mul (by linarith) a3 (by positivity) (by positivity)
      _ = _ := by field_simp; norm_num

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The tilt shift is `O(H^{-3/2})`, from the Stein expansion of v3. -/
theorem beta_small (S : SZ n k p) (hH : 10 ^ 16 ≤ v3H p) {β : ℝ}
    (hν : v3SaddleNu (cap n p) (1 / v3H p) ((n : ℝ) / k) = tl (v3H p) ((n : ℝ) / k) β) :
    |β| * v3H p ≤ 2 * 10 ^ 11 * (1 / Real.sqrt (v3H p)) := by
  have hH0 := S.H_pos
  have hs1 := S.s_bounds.1
  have hsb := S.s0_bigH
  have hs0b := S.s0_big
  have hs0g := S.s0_ge
  have hHL := S.Hpow (i := 2) (by norm_num)
  have hcap := S.cap_cast
  have haloc := S.aCut_loc.1
  have hs2 := S.s_bounds.2
  set s := (n : ℝ) / k
  set H := v3H p
  have hs' : 0 < s := by linarith
  have hrH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hrr := Real.mul_self_sqrt hH0.le
  have hrH' : Real.sqrt H ≤ H := by nlinarith [Real.one_le_sqrt.mpr (show 1 ≤ H by linarith)]
  have hinvH : 1 / H ≤ 1 / Real.sqrt H := one_div_le_one_div_of_le hrH hrH'
  have hq16 : (1 : ℝ) / H ≤ (10 : ℝ) ^ (-16 : ℤ) := by
    rw [div_le_iff₀ hH0]
    calc (1 : ℝ) = (10 : ℝ) ^ (-16 : ℤ) * 10 ^ 16 := by norm_num
      _ ≤ _ := by gcongr
  have hst := (v3SaddleNu_stein_asymp S.cap_pos (q := 1 / H) (s' := s) (by positivity) hq16
    (by rw [div_div_eq_mul_div, div_one]; linarith)
    (by rw [one_div_one_div, hcap]; linarith)).2
  have e1 : Real.log (v3SaddleNu (cap n p) (1 / H) s) - (1 / H * s + Real.log s - 1 / H / 2) = β := by
    rw [hν]; unfold tl; rw [Real.log_exp]; ring
  rw [e1, Real.sqrt_div zero_le_one, Real.sqrt_one] at hst
  have h3 := mul_le_mul_of_nonneg_right hst hH0.le
  refine h3.trans ?_
  have e2 : ((10 : ℝ) ^ 11 * (1 / H * (1 / Real.sqrt H)) + (10 : ℝ) ^ 5 / s) * H
      = 10 ^ 11 * (1 / Real.sqrt H) + 10 ^ 5 * (H / s) := by field_simp
  have h4 : H / s ≤ 1 / H := by
    rw [div_le_div_iff₀ hs' hH0]
    have h5 : H * H ≤ v3L n := by nlinarith
    have h6 : v3L n ≤ v3S0 n p - 1 := by have := S.L_pos; nlinarith
    linarith
  have hsz : 0 < 1 / Real.sqrt H := by positivity
  rw [e2]; linarith

/-- `k π_u = (1 + o(1)) T_u` as `H → ∞`, with an explicit error. -/
theorem dem_proxy (S : SZ n k p) (hH : 10 ^ 16 ≤ v3H p) {u : ℕ} (hu : u ∈ sz n p) :
    |Real.log (dem n k p u) - Real.log (v3TProxy n p u)| ≤ 10 ^ 12 / Real.sqrt (v3H p) := by
  have hH0 := S.H_pos
  have hs0 := S.s0_pos
  have hn := S.n_pos
  have hk := S.k_pos
  obtain ⟨s1, s2⟩ := S.s_bounds
  have hs' : 0 < (n : ℝ) / k := div_pos hn hk
  have hrH : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH0
  have hrr := Real.mul_self_sqrt hH0.le
  have hrH' : Real.sqrt (v3H p) ≤ v3H p := by
    nlinarith [Real.one_le_sqrt.mpr (show 1 ≤ v3H p by linarith)]
  have hinvH : 1 / v3H p ≤ 1 / Real.sqrt (v3H p) := one_div_le_one_div_of_le hrH hrH'
  have hHs : v3H p ^ 3 ≤ v3S0 n p := by
    have h1 := S.Hpow (i := 3) (by norm_num)
    have h2 := S.s0_ge
    have h3 := S.L_pos
    have h4 : 0 < v3H p ^ 3 := by positivity
    nlinarith
  have G := S.gaussReg (s' := (n : ℝ) / k) (h := cap n p) (by linarith) s2 (by unfold cap; omega)
    (by unfold cap; omega)
  obtain ⟨β, hν, hπ⟩ := G.sharp
  have hβ := S.beta_small hH hν
  obtain ⟨g1, g2⟩ := S.sz_loc hu
  have hyb : |(u : ℝ) - (n : ℝ) / k| ≤ 3 * v3H p := by rw [abs_le]; constructor <;> linarith
  have hR : |(u : ℝ) - (n : ℝ) / k| ≤ Real.sqrt (v3L n) / 10 ^ 4 := by
    refine hyb.trans ?_
    rw [le_div_iff₀ (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have := S.Hpow (i := 2) (by norm_num)
    have h4 : 0 < v3H p ^ 2 := by positivity
    calc (3 * v3H p * 10 ^ 4) ^ 2 = 9 * 10 ^ 8 * v3H p ^ 2 := by ring
      _ ≤ 10 ^ 60 * v3H p ^ 2 := by gcongr; norm_num
      _ ≤ _ := this
  obtain ⟨π1, π2⟩ := hπ u hR
  rw [← S.q_eq (k := k)] at π1 π2
  have hS : 0 < Real.sqrt (2 * Real.pi * v3H p) := Real.sqrt_pos.mpr (by positivity)
  have hgd : 0 < gd (v3H p) β ((u : ℝ) - (n : ℝ) / k) := div_pos (gw_pos _ _ _) hS
  have hπ0 := pi_pos (cap n p) (v3q p) ((n : ℝ) / k) u
  have hqv : v3q p ≤ 1 / 4 := by
    rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl := log_within hgd hπ0 (by rw [S.q_eq]; positivity) hqv π1 π2
  rw [S.q_eq] at hl
  have hδ : |(n : ℝ) / k - v3S0 n p| ≤ 1 / v3H p ^ 2 := by
    refine S.band.trans (one_div_le_one_div_of_le (by positivity) (Real.le_sqrt_of_sq_le ?_))
    have := S.Hpow (i := 4) (by norm_num)
    have h4 : 0 < v3H p ^ 4 := by positivity
    calc (v3H p ^ 2) ^ 2 = 1 * v3H p ^ 4 := by ring
      _ ≤ 10 ^ 60 * v3H p ^ 4 := by gcongr; norm_num
      _ ≤ _ := this
  obtain ⟨p1, p2, p3, p3'⟩ := exponent_pieces hH hHs hδ hyb
  have p4 : |β * ((u : ℝ) - (n : ℝ) / k)| ≤ 6 * 10 ^ 11 * (1 / Real.sqrt (v3H p)) := by
    rw [abs_mul]
    calc |β| * |(u : ℝ) - (n : ℝ) / k| ≤ |β| * (3 * v3H p) := by gcongr
      _ = 3 * (|β| * v3H p) := by ring
      _ ≤ 3 * (2 * 10 ^ 11 * (1 / Real.sqrt (v3H p))) := by gcongr
      _ = _ := by ring
  have e1 : Real.log (dem n k p u)
      = Real.log k + Real.log (v3PiExtrap (cap n p) (1 / v3H p) ((n : ℝ) / k) u) := by
    rw [S.q_eq] at hπ0
    unfold dem; rw [S.q_eq, Real.log_mul hk.ne' hπ0.ne']
  have e2 : Real.log (gd (v3H p) β ((u : ℝ) - (n : ℝ) / k))
      = -((u : ℝ) - (n : ℝ) / k) ^ 2 / (2 * v3H p) + β * ((u : ℝ) - (n : ℝ) / k)
        - Real.log (Real.sqrt (2 * Real.pi * v3H p)) := by
    unfold gd gw
    rw [Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  have e3 : Real.log (v3TProxy n p u) = Real.log n - Real.log (v3S0 n p)
      - Real.log (Real.sqrt (2 * Real.pi * v3H p))
      - ((u : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / v3H p + 1 / v3S0 n p) := by
    unfold v3TProxy
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_div hn.ne' (by positivity),
      Real.log_mul hs0.ne' hS.ne']
    ring
  have e4 : Real.log k = Real.log n - Real.log ((n : ℝ) / k) := by
    rw [Real.log_div hn.ne' hk.ne']; ring
  have e : Real.log (dem n k p u) - Real.log (v3TProxy n p u)
      = (Real.log (v3PiExtrap (cap n p) (1 / v3H p) ((n : ℝ) / k) u)
          - Real.log (gd (v3H p) β ((u : ℝ) - (n : ℝ) / k)))
        - (Real.log ((n : ℝ) / k) - Real.log (v3S0 n p))
        - (((u : ℝ) - (n : ℝ) / k) ^ 2 / (2 * v3H p) - ((u : ℝ) - v3S0 n p) ^ 2 / (2 * v3H p))
        + ((u : ℝ) - v3S0 n p) ^ 2 / 2 * (1 / v3S0 n p) + β * ((u : ℝ) - (n : ℝ) / k) := by
    rw [e1, e3, e4, e2]; ring
  have hfin : (10 : ℝ) ^ 12 / Real.sqrt (v3H p) = 10 ^ 12 * (1 / Real.sqrt (v3H p)) := by ring
  rw [e, hfin]
  have hsz : 0 < 1 / Real.sqrt (v3H p) := by positivity
  obtain ⟨q1, q2⟩ := abs_le.mp hl
  obtain ⟨q3, q4⟩ := abs_le.mp p1
  obtain ⟨q5, q6⟩ := abs_le.mp p2
  obtain ⟨q7, q8⟩ := abs_le.mp p4
  rw [abs_le]; constructor <;> linarith

/-- **`A / D = (1 + o(1)) σ_tot` as `H → ∞`**, for every `k` in the band, with an explicit error. -/
theorem sigma_ratio (S : SZ n k p) (hH : 10 ^ 16 ≤ v3H p) :
    AA n k p / v3D n p ≤ Real.exp (10 ^ 12 / Real.sqrt (v3H p)) * v3TwoLayerSigma n p ∧
      v3TwoLayerSigma n p ≤ Real.exp (10 ^ 12 / Real.sqrt (v3H p)) * (AA n k p / v3D n p) := by
  set δ := 10 ^ 12 / Real.sqrt (v3H p) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hD : 0 < v3D n p := by linarith [S.D_bounds.1]
  have hA := S.AA_pos
  set lt : ℕ → ℝ := fun u => v3Mu n p u * Real.log (1 + v3TProxy n p u / v3Mu n p u) ^ 2 with hlt
  have hT0 : ∀ u, 0 < v3TProxy n p u := fun u => by
    unfold v3TProxy
    have := S.n_pos; have := S.s0_pos
    have : 0 < Real.sqrt (2 * Real.pi * v3H p) := Real.sqrt_pos.mpr (by have := S.H_pos; positivity)
    positivity
  have key : ∀ u, ∀ {x y : ℝ}, 0 < x → 0 < y → Real.log x ≤ δ + Real.log y →
      v3Mu n p u * Real.log (1 + x / v3Mu n p u) ^ 2
        ≤ Real.exp δ ^ 2 * (v3Mu n p u * Real.log (1 + y / v3Mu n p u) ^ 2) := by
    intro u x y hx hy h
    have hmu := v3Mu_nonneg n u S.hp1.le
    have hxy : x ≤ Real.exp δ * y := by
      rw [← Real.log_le_log_iff hx (by positivity), Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp]
      exact h
    have h0 : 0 ≤ x / v3Mu n p u := by positivity
    have h0' : 0 ≤ y / v3Mu n p u := by positivity
    have h1 : Real.log (1 + x / v3Mu n p u) ≤ Real.exp δ * Real.log (1 + y / v3Mu n p u) := by
      refine le_trans (Real.log_le_log (by linarith) ?_) (log_scale h0' hδ0)
      rw [mul_div_assoc']; gcongr
    calc _ ≤ v3Mu n p u * (Real.exp δ * Real.log (1 + y / v3Mu n p u)) ^ 2 := by
          gcongr; exact Real.log_nonneg (by linarith)
      _ = _ := by ring
  have hsqT : v3TwoLayerA n p ^ 2 = lt (v3ACut n p) + lt (v3ACut n p - 1) := by
    unfold v3TwoLayerA
    simp only
    rw [Real.sq_sqrt]
    have := v3Mu_nonneg n (v3ACut n p) S.hp1.le
    have := v3Mu_nonneg n (v3ACut n p - 1) S.hp1.le
    positivity
  have hTA : 0 ≤ v3TwoLayerA n p := Real.sqrt_nonneg _
  have ha : v3ACut n p ∈ sz n p := by simp [sz]
  have hb : v3ACut n p - 1 ∈ sz n p := by simp [sz]
  have da := abs_le.mp (S.dem_proxy hH ha)
  have db := abs_le.mp (S.dem_proxy hH hb)
  have hlay : ∀ u, lay n k p u = v3Mu n p u * Real.log (1 + dem n k p u / v3Mu n p u) ^ 2 := fun u => rfl
  have r1 : AA n k p ≤ Real.exp δ * v3TwoLayerA n p := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, S.AA_sq, hsqT, mul_add, hlay, hlay]
    exact add_le_add (key _ (S.dem_pos _) (hT0 _) (by linarith [da.2]))
      (key _ (S.dem_pos _) (hT0 _) (by linarith [db.2]))
  have r2 : v3TwoLayerA n p ≤ Real.exp δ * AA n k p := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, S.AA_sq, hsqT, mul_add, hlay, hlay]
    exact add_le_add (key _ (hT0 _) (S.dem_pos _) (by linarith [da.1]))
      (key _ (hT0 _) (S.dem_pos _) (by linarith [db.1]))
  unfold v3TwoLayerSigma
  rw [mul_div_assoc', mul_div_assoc']
  exact ⟨by gcongr, by gcongr⟩

end SZ

/-! ### Part 2: Limit laws on the scale `σ_tot` -/

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

/-- `σ_tot / σ_n → 1` if `H → ∞`. -/
theorem sigma_tot (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) :
    Tendsto (fun j => v3TwoLayerSigma (N j) (P j) / RG.sig (N j) (P j)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun j => 10 ^ 12 / Real.sqrt (v3H (P j))) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hH).const_div_atTop _
  have h1 : Tendsto (fun j => Real.exp (10 ^ 12 / Real.sqrt (v3H (P j)))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp h0
    rw [Real.exp_zero] at this; exact this
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [hH.eventually_ge_atTop (10 ^ 16)] with j hj
    have hs := (Q.R j).sig_facts.2.2.1
    rw [le_div_iff₀ hs, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact ((Q.R j).sz_k0.sigma_ratio hj).1
  · filter_upwards [hH.eventually_ge_atTop (10 ^ 16)] with j hj
    have hs := (Q.R j).sig_facts.2.2.1
    rw [div_le_iff₀ hs]
    exact ((Q.R j).sz_k0.sigma_ratio hj).2

theorem shift_tot (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) (x : ℝ) :
    Tendsto (fun j => x * v3TwoLayerSigma (N j) (P j) / RG.sig (N j) (P j)) atTop (𝓝 x) := by
  have h := (Q.sigma_tot hH).const_mul x
  rw [mul_one] at h
  exact h.congr fun j => by ring

/-- **Theorem 1.11(a) for `G(n, p)`**: if `H → ∞` and the phase stays in a compact part of `(0, 1)`, then
`(χ - z_n) / σ_tot → N(0, 1)` in distribution. -/
theorem chi_interior_tot (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {c₀ : ℝ} (hc : 0 < c₀)
    (hlo : ∀ᶠ j in atTop, c₀ * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c₀) * v3L (N j)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      chiR G ≤ center 3000 (N j) (P j) + x * v3TwoLayerSigma (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  have h := Q.chi_shift (Ψ := stdNormalCDF) (x := x) continuous_stdNormalCDF.continuousAt (Q.shift_tot hH x)
    fun K QK y _ => QK.clt_interior hH hc hlo hhi y
  rwa [show 1 - stdNormalCDF (-x) = stdNormalCDF x by linarith [stdNormalCDF_symm x]] at h

theorem H_of_14 (Q : RSeq N P)
    (h14 : Tendsto (fun j => 2 * v3H (P j) - Real.log (v3L (N j)) - Real.log (v3H (P j)) / 2) atTop atTop) :
    Tendsto (fun j => v3H (P j)) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) (h14.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
  have h1 := (Q.R j).logL_pos
  have h2 : 0 ≤ Real.log (v3H (P j)) := Real.log_nonneg (by linarith [(Q.R j).hH])
  linarith

/-- **Theorem 1.11(b) for `G(n, p)`**: if `2H - log log n - ½ log H → ∞`, condition (14), then
`(χ - z_n) / σ_tot → N(0, 1)` in distribution, at every phase. -/
theorem chi_cheap_14_tot (Q : RSeq N P)
    (h14 : Tendsto (fun j => 2 * v3H (P j) - Real.log (v3L (N j)) - Real.log (v3H (P j)) / 2) atTop atTop)
    (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      chiR G ≤ center 3000 (N j) (P j) + x * v3TwoLayerSigma (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  have hH := Q.H_of_14 h14
  have hP : Tendsto (fun j => Pcirc (N j) (P j)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h14).const_mul 4
    rw [mul_zero] at h1
    refine squeeze_zero (fun j => ?_) (fun j => (Q.R j).sz_k0.Pcirc_le) h1
    have S := (Q.R j).sz_k0
    unfold Pcirc
    have := S.T_pos; have := S.n_pos; positivity
  have h := Q.chi_shift (Ψ := stdNormalCDF) (x := x) continuous_stdNormalCDF.continuousAt (Q.shift_tot hH x)
    fun K QK y _ => QK.clt_cheap hH hP y
  rwa [show 1 - stdNormalCDF (-x) = stdNormalCDF x by linarith [stdNormalCDF_symm x]] at h

/-- Collapse on the scale `σ_n` is collapse on the scale `σ_tot`. -/
theorem collapse_to_tot (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop)
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * RG.sig (N j) (P j) < |chiR G - center 3000 (N j) (P j)|)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * v3TwoLayerSigma (N j) (P j) < |chiR G - center 3000 (N j) (P j)|)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j => gnpProb_nonneg (Q.R j).hp0.le (Q.R j).hp1.le _) ?_
    (h (η / 2) (by positivity))
  filter_upwards [(Q.sigma_tot hH).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with j hj
  refine gnpProb_mono (Q.R j).hp0.le (Q.R j).hp1.le fun G hG => lt_of_le_of_lt ?_ hG
  have hs := (Q.R j).sig_facts.2.2.1
  rw [lt_div_iff₀ hs] at hj
  nlinarith

/-- **Theorem 1.12(a) for `G(n, p)`**: if `H → ∞` and the window (15) holds, then `(χ - z_n) / σ_tot → 0` in
probability. -/
theorem chi_collapse_tot (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {u : ℕ → ℕ}
    (hu : ∀ j, u j = v3ACut (N j) (P j) ∨ u j = v3ACut (N j) (P j) - 1)
    (h1 : Tendsto (fun j => SZ.PPu (N j) (P j) (u j)) atTop atTop)
    (h2 : Tendsto (fun j => v3Mu (N j) (P j) (u j) / (v3TwoLayerT (N j) (P j) * SZ.hPu (N j) (P j) (u j)))
      atTop atTop)
    (h3 : Tendsto (fun j => v3Mu (N j) (P j) (u j) * Real.sqrt (SZ.hPu (N j) (P j) (u j))
      / v3TwoLayerT (N j) (P j)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * v3TwoLayerSigma (N j) (P j) < |chiR G - center 3000 (N j) (P j)|)) atTop (𝓝 0) :=
  Q.collapse_to_tot hH (fun _ h => Q.chi_collapse hu h1 h2 h3 h) hη

end RSeq

/-- `H → ∞` along `p = c₀ / log log n`. -/
theorem H_fixed {c₀ : ℝ} (hc : 0 < c₀) : Tendsto (fun n => v3H (pc c₀ n)) atTop atTop := by
  obtain ⟨M, hM⟩ := rg_fixed hc
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hℓ : Tendsto (fun n : ℕ => Real.log (v3L n) / (2 * c₀)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hL).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ hℓ
  filter_upwards [eventually_ge_atTop M] with n hn
  exact ((hM n hn).1.H_bounds hc).1

/-- **Theorem 1.12(b) for `G(n, p)`**, on the scale `σ_tot`. -/
theorem chi_crowding_fixed_c0_tot {c₀ : ℝ} (hc : 2 ≤ c₀) : ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ η > 0,
    Tendsto (fun j => gnpProb (N j) (pc c₀ (N j)) (fun G => η * v3TwoLayerSigma (N j) (pc c₀ (N j))
      < |chiR G - center 3000 (N j) (pc c₀ (N j))|)) atTop (𝓝 0) := by
  have hc0 : 0 < c₀ := by linarith
  obtain ⟨N, hN, h⟩ := chi_crowding_fixed_c0 hc
  obtain ⟨M, hM⟩ := rg_fixed hc0
  refine ⟨N, hN, fun η hη => ?_⟩
  have hsh := tendsto_add_atTop_nat M
  have hNt : Tendsto (fun j => N (j + M)) atTop atTop := hN.tendsto_atTop.comp hsh
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Q : RSeq (fun j => N (j + M)) (fun j => pc c₀ (N (j + M))) :=
    ⟨fun j => (hM _ (by have h6 : j + M ≤ N (j + M) := hN.id_le _; omega)).2, hL.comp hNt⟩
  rw [← tendsto_add_atTop_iff_nat M]
  exact Q.collapse_to_tot ((H_fixed hc0).comp hNt) (fun η hη => (h η hη).comp hsh) hη

/-- **The change at `c₀ = 2` on the scale `σ_tot`.** For `p = c₀ / log log n` with fixed `c₀ > 0`,
`(χ(G(n, p)) - z_n) / σ_tot` converges to `N(0, 1)` in distribution as `n → ∞` through all integers if and only
if `c₀ < 2`. -/
theorem chi_normal_iff_tot {c₀ : ℝ} (hc : 0 < c₀) :
    (∀ x : ℝ, Tendsto (fun n => gnpProb n (pc c₀ n) (fun G =>
      chiR G ≤ center 3000 n (pc c₀ n) + x * v3TwoLayerSigma n (pc c₀ n))) atTop (𝓝 (stdNormalCDF x))) ↔
      c₀ < 2 := by
  obtain ⟨M, hM⟩ := rg_fixed hc
  constructor
  · intro h
    by_contra h2
    obtain ⟨N, hN, hcol⟩ := chi_crowding_fixed_c0_tot (not_lt.mp h2)
    have h3 := (h 1).comp hN.tendsto_atTop
    have h4 := (hcol (1 / 2) (by norm_num)).const_sub 1
    rw [sub_zero] at h4
    have h5 : (1 : ℝ) ≤ stdNormalCDF 1 := by
      refine le_of_tendsto_of_tendsto h4 h3 ?_
      filter_upwards [eventually_ge_atTop M] with j hj
      have R := (hM (N j) (hj.trans (hN.id_le j))).2
      have hs : 0 ≤ v3TwoLayerSigma (N j) (pc c₀ (N j)) :=
        div_nonneg (Real.sqrt_nonneg _) (by linarith [R.sz_k0.D_bounds.1])
      simp only [Function.comp]
      rw [← gnpProb_compl]
      refine gnpProb_mono R.hp0.le R.hp1.le fun G hG => ?_
      have := (le_abs_self _).trans (not_lt.mp hG)
      linarith
    exact absurd h5 (not_le.mpr (stdNormalCDF_mem_Ioo 1).2)
  · intro h x
    have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsh := tendsto_add_atTop_nat M
    have Q : RSeq (fun j => j + M) (fun j => pc c₀ (j + M)) := ⟨fun j => (hM _ (by omega)).2, hL.comp hsh⟩
    rw [← tendsto_add_atTop_iff_nat M]
    exact Q.chi_cheap_14_tot (cond14_fixed hc h hM) x

end ChiGnpE2E.Corr
