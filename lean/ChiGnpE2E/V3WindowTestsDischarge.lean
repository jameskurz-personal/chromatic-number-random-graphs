module

public import ChiGnpE2E.V3UpperTestMain
public import ChiGnpE2E.V3LowerTest
import Mathlib.Tactic

/-!
# The window tests hold unconditionally

For densities with `1 ≤ p ln n ≤ 4` and supply `μ ≤ √n / (ln n)⁴` we prove
`V3WindowTests`. We also construct the random root of the family potential and
show that the chromatic number lies within `ε` of the unit interval above it.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Potential of a family near the centre: the common linearization. -/
theorem v3_pot_linear {n : ℕ} {p e : ℝ} (h : V3Loc 1 n p) (hf : V3PotFacts e n p) (he : 0 < e)
    (hlog : ∀ k : ℕ, v3BandLo n p ≤ k → k ≤ v3BandHi n p → |(n : ℝ) / k - v3S0 n p| ≤ 4 * Real.log (v3L n) / v3L n →
      |Real.log (1 + v3TildeRhoInt n p k) - Real.log (1 + v3RhoProxy n p)| ≤ e * Real.log (1 + v3RhoProxy n p))
    (F : Finset (Finset (Fin n))) (hF : (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3) {k : ℕ}
    (h1 : v3BandLo n p ≤ k) (h2 : k ≤ v3BandHi n p) (hk : |(n : ℝ) / k - v3S0 n p| ≤ 4 * Real.log (v3L n) / v3L n) :
    |v3FamPot n p F k - (v3D n p * (k - v3ZCenter n p) + ((F.card : ℝ) - v3Mu n p (v3ACut n p)) * Real.log (1 + v3RhoProxy n p))| ≤
      e * (v3D n p * |(k : ℝ) - v3ZCenter n p|) + e * |((F.card : ℝ) - v3Mu n p (v3ACut n p)) * Real.log (1 + v3RhoProxy n p)| + e := by
  obtain ⟨z1, z2, z3, _⟩ := hf.z
  set z := v3ZCenter n p
  set D := v3D n p
  set y := (F.card : ℝ) - v3Mu n p (v3ACut n p)
  set R := Real.log (1 + v3RhoProxy n p)
  have hD := h.D0
  have hlin := abs_le.mp (hf.lin F hF k h1 (by omega))
  have hr := hlog k h1 h2 hk
  have hk1 : (v3BandLo n p : ℝ) ≤ k := by exact_mod_cast h1
  have hk2 : (k : ℝ) ≤ v3BandHi n p := by exact_mod_cast h2
  have hT : |v3TiltedPot n p k - D * (k - z)| ≤ e * (D * |(k : ℝ) - z|) := by
    rcases le_total (k : ℝ) z with hle | hle
    · have h3 := v3Pwl_slope_bounds (v3TiltedPot n p) (a := v3BandLo n p) (b := v3BandHi n p) (fun i hi hi' => hf.step i hi hi'.le) hk1 hle z2
      rw [z3, v3Pwl_nat] at h3
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_le]
      constructor <;> linarith only [h3.1, h3.2]
    · have h3 := v3Pwl_slope_bounds (v3TiltedPot n p) (a := v3BandLo n p) (b := v3BandHi n p) (fun i hi hi' => hf.step i hi hi'.le) z1 hle hk2
      rw [z3, v3Pwl_nat] at h3
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]
      constructor <;> linarith only [h3.1, h3.2]
  have hW : |y * Real.log (1 + v3TildeRhoInt n p k) - y * R| ≤ e * |y * R| := by
    have hR0 : 0 ≤ e * R := (abs_nonneg _).trans hr
    have hR : 0 ≤ R := nonneg_of_mul_nonneg_right hR0 he
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hR]
    have h3 := mul_le_mul_of_nonneg_left hr (abs_nonneg y)
    linarith only [h3]
  obtain ⟨t1, t2⟩ := abs_le.mp hT
  obtain ⟨w1, w2⟩ := abs_le.mp hW
  rw [abs_le]
  constructor <;> linarith only [hlin.1, hlin.2, t1, t2, w1, w2]

/-- Quantities at a typical family. -/
structure V3Typical (B : ℝ) (n : ℕ) (p : ℝ) (I : ℕ) : Prop where
  small : (I : ℝ) ≤ Real.sqrt n / v3L n ^ 3
  rel : (I : ℝ) ≤ v3L n * v3Mu n p (v3ACut n p)
  dev : |(I : ℝ) - v3Mu n p (v3ACut n p)| ≤ B * Real.sqrt (v3Mu n p (v3ACut n p))

theorem v3_typical {B : ℝ} (hB : 0 < B) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n / v3L n ^ 4 → ∀ I : ℕ,
    |(v3Mu n p (v3ACut n p) - I) / Real.sqrt (v3Mu n p (v3ACut n p))| ≤ B → V3Typical B n p I := by
  refine ⟨max 1 ((B + 1) ^ 2 * 4), le_max_left _ _, fun n p h hμ I hI => ?_⟩
  have hL := h.L0
  have hL4 := h.L4
  have hmu := h.mu0
  have hmuL := h.muL
  have hbig : (B + 1) ^ 2 * 4 ≤ v3L n := (le_max_right _ _).trans h.big
  set μ := v3Mu n p (v3ACut n p)
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hmu
  have hss : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hmu.le
  have hdev : |(I : ℝ) - μ| ≤ B * Real.sqrt μ := by
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_sub_comm] at hI; exact hI
  set r := Real.sqrt (v3L n)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hL
  have hrr : r * r = v3L n := Real.mul_self_sqrt hL.le
  have hrB : 2 * (B + 1) ≤ r := Real.le_sqrt_of_sq_le (by linarith only [hbig, show (2 * (B + 1)) ^ 2 = (B + 1) ^ 2 * 4 by ring])
  have hsr : 1 ≤ r * Real.sqrt μ := by
    rw [← Real.sqrt_mul hL.le]; exact Real.one_le_sqrt.mpr hmuL
  have h1 : Real.sqrt μ ≤ r * μ := by
    have := mul_le_mul_of_nonneg_right hsr hs0.le
    rw [one_mul, mul_assoc, hss] at this; exact this
  have hrel : (I : ℝ) ≤ v3L n * μ := by
    have h2 := (abs_le.mp hdev).2
    have h3 := mul_le_mul_of_nonneg_left h1 hB.le
    have h4 : 1 + B * r ≤ v3L n := by
      rw [← hrr]
      have h5 := mul_le_mul_of_nonneg_right hrB hr0.le
      have h6 := mul_nonneg hB.le hr0.le
      linarith only [h5, h6, hrB, hB]
    have h5 := mul_le_mul_of_nonneg_right h4 hmu.le
    linarith only [h2, h3, h5]
  refine ⟨hrel.trans ?_, hrel, hdev⟩
  have h2 := mul_le_mul_of_nonneg_left hμ hL.le
  refine h2.trans_eq ?_
  field_simp

/-- Integers at bounded distance (in units of the fluctuation) from the centre stay in the band. -/
theorem v3_near_centre {C : ℝ} (hC : 0 < C) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n / v3L n ^ 4 → ∀ e : ℝ, e ≤ 1 / 4 → V3PotFacts e n p →
    0 ≤ v3Sigma n p → v3Sigma n p * v3D n p = Real.sqrt (v3Mu n p (v3ACut n p)) * Real.log (1 + v3RhoProxy n p) →
    Real.log (1 + v3RhoProxy n p) ≤ 6 * v3L n → ∀ x : ℝ, |x - v3ZCenter n p| ≤ C * (1 + v3Sigma n p) →
    (v3BandLo n p : ℝ) + 1 ≤ x ∧ x + 1 ≤ v3BandHi n p ∧ 0 < x ∧ |(n : ℝ) / x - v3S0 n p| ≤ 4 * Real.log (v3L n) / v3L n ∧
      4 * Real.log (v3L n) / v3L n ≤ 1 / 4 := by
  obtain ⟨Λ₁, h1, hΛ₁⟩ := v3_poly_exp 8 (10 ^ 6 * (C + 1)) (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨Λ₂, _, hgeo⟩ := v3_band_geometry
  refine ⟨max Λ₁ Λ₂, h1.trans (le_max_left _ _), fun n p h hμ e he hf hσ hσD hR x hx => ?_⟩
  have hP := hΛ₁ _ ((le_max_left _ _).trans h.big)
  obtain ⟨hband, hlo, hhi⟩ := hgeo n p (h.mono (le_max_right _ _))
  obtain ⟨z1, z2, _, z4⟩ := hf.z
  have hlt := hf.lt
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hD1 := h.D1
  have hs1 := h.s1
  have hs2 := h.s2
  have hmu := h.mu0
  set z := v3ZCenter n p
  set s₀ := v3S0 n p
  set σ := v3Sigma n p
  set E := Real.exp (1 / 4 * v3L n)
  have hE0 : 0 < E := Real.exp_pos _
  have hEn : (n : ℝ) = E ^ 4 := by rw [h.nexp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hsqE : Real.sqrt n = E ^ 2 := by rw [hEn, show E ^ 4 = (E ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hEL : 10 ^ 6 * v3L n ^ 8 ≤ E := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ C + 1 by linarith only [hC]) (show 0 ≤ 10 ^ 6 * v3L n ^ 8 by positivity)
    linarith only [this, hP]
  have hE1 : 1 ≤ E := by linarith only [hEL, hpow1 8]
  -- the fluctuation is at most `E`
  have hσE : σ ≤ E := by
    have h2 : Real.sqrt (v3Mu n p (v3ACut n p)) ≤ E := by
      rw [Real.sqrt_le_left hE0.le, ← hsqE]; exact hμ.trans (div_le_self (Real.sqrt_nonneg _) (hpow1 4))
    have h3 : σ * v3D n p ≤ E * (6 * v3L n) := by
      rw [hσD]; exact mul_le_mul h2 hR (by
        by_contra hneg
        push Not at hneg
        have h4 := mul_nonneg hσ h.D0.le
        rw [hσD] at h4
        have h5 := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hmu) hneg
        linarith only [h4, h5]) hE0.le
    have h4 : 6 * v3L n ≤ v3D n p := by
      have := mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ v3L n ^ 2 by nlinarith only [hL4]) hL.le
      linarith only [this, hD1, show v3L n ^ 2 * v3L n = v3L n ^ 3 by ring, hL]
    have h5 := mul_le_mul_of_nonneg_left h4 hE0.le
    exact le_of_mul_le_mul_right (h3.trans h5) h.D0
  have hQ : C * (1 + σ) ≤ E ^ 2 / (10 ^ 6 * v3L n ^ 8) * 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h2 : C * (1 + σ) ≤ C * (2 * E) := mul_le_mul_of_nonneg_left (by linarith only [hσE, hE1]) hC.le
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 10 ^ 6 * v3L n ^ 8 by positivity)
    have h4 := mul_le_mul_of_nonneg_right hP hE0.le
    have h5 : 0 ≤ v3L n ^ 8 * E := by positivity
    linarith only [h3, h4, h5]
  have hQ1 : C * (1 + σ) ≤ E ^ 2 := by
    refine hQ.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 10 ^ 6 * v3L n ^ 8 by linarith only [hpow1 8]) (sq_nonneg E)
    linarith only [this]
  have hsmall : 4 * Real.log (v3L n) / v3L n ≤ 1 / 4 := by
    rw [div_le_iff₀ hL]
    have h2 : Real.log (v3L n) = 2 * Real.log (Real.sqrt (v3L n)) := by rw [Real.log_sqrt hL.le]; ring
    have hr0 : 0 < Real.sqrt (v3L n) := Real.sqrt_pos.mpr hL
    have h3 := Real.log_le_sub_one_of_pos hr0
    have h4 : Real.sqrt (v3L n) * Real.sqrt (v3L n) = v3L n := Real.mul_self_sqrt hL.le
    have h5 : 100 ≤ Real.sqrt (v3L n) := Real.le_sqrt_of_sq_le (by linarith only [hL4])
    have h6 := mul_le_mul_of_nonneg_right h5 hr0.le
    linarith only [h2, h3, h4, h6, hr0]
  have hlogL1 : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL]; linarith only [Real.exp_one_lt_d9, hL4]
  obtain ⟨hlo0, _, hlob⟩ := hband (v3BandLo n p) le_rfl (by omega)
  have hlo0' : (0 : ℝ) < v3BandLo n p := by exact_mod_cast hlo0
  have hz0 : 0 < z := lt_of_lt_of_le hlo0' z1
  have hnz : n / z * z = n := div_mul_cancel₀ _ hz0.ne'
  have h34 : 3 * Real.log (v3L n) / v3L n ≤ 3 / 16 := by
    have : 3 * Real.log (v3L n) / v3L n = 3 / 4 * (4 * Real.log (v3L n) / v3L n) := by ring
    rw [this]; linarith only [hsmall]
  obtain ⟨zz1, zz2⟩ := abs_le.mp (z4.trans h34)
  have hs100 : 100 ≤ s₀ := by nlinarith only [hs1, hL4]
  have hzlow : (n : ℝ) ≤ 3 * v3L n ^ 2 * z := by
    have h2 := mul_le_mul_of_nonneg_right (show n / z ≤ 3 * v3L n ^ 2 by linarith only [zz2, hs2, hpow1 2]) hz0.le
    rwa [hnz] at h2
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  have hE2n : 100 * v3L n ^ 6 * E ^ 2 ≤ n := by
    rw [hEn]
    have h2 := mul_le_mul_of_nonneg_right (show 100 * v3L n ^ 6 ≤ E ^ 2 by
      have h3 : E ≤ E ^ 2 := le_self_pow₀ hE1 (by norm_num)
      linarith only [h3, hEL, hpow 6 8 (by norm_num), hpow1 8]) (sq_nonneg E)
    linarith only [h2, show E ^ 2 * E ^ 2 = E ^ 4 by ring]
  have hzbig : 30 * v3L n ^ 4 * E ^ 2 ≤ z := by
    have h2 : 3 * v3L n ^ 2 * (30 * v3L n ^ 4 * E ^ 2) ≤ 3 * v3L n ^ 2 * z := by
      have h3 : 0 ≤ v3L n ^ 6 * E ^ 2 := by positivity
      linarith only [hE2n, hzlow, h3]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hE21 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
  have hzx : E ^ 2 * 10 ≤ z := by
    have h2 := mul_le_mul_of_nonneg_right (hpow1 4) (show 0 ≤ E ^ 2 by positivity)
    linarith only [hzbig, h2, sq_nonneg E]
  have hx0 : 0 < x := by linarith only [x1, hQ1, hzx, hE21]
  have hxz : z / 2 ≤ x := by linarith only [x1, hQ1, hzx, hE21]
  -- distances to the ends of the band
  have hends : (v3BandLo n p : ℝ) + E ^ 2 + 1 ≤ z ∧ z + E ^ 2 + 1 ≤ v3BandHi n p := by
    have hgap : 2 * E ^ 2 * (s₀ + 1) * (s₀ + 1) ≤ n / 2 := by
      have h2 : s₀ + 1 ≤ 3 * v3L n ^ 2 := by linarith only [hs2, hpow1 2]
      have h3 := mul_le_mul h2 h2 (by linarith only [hs100]) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * E ^ 2 by positivity)
      have h5 := mul_le_mul_of_nonneg_right (hpow 4 6 (by norm_num)) (show 0 ≤ E ^ 2 by positivity)
      have h6 : 0 ≤ v3L n ^ 6 * E ^ 2 := by positivity
      linarith only [h4, h5, h6, hE2n, show 2 * E ^ 2 * (3 * v3L n ^ 2 * (3 * v3L n ^ 2)) = 18 * (v3L n ^ 4 * E ^ 2) by ring]
    constructor
    · refine le_trans (show (v3BandLo n p : ℝ) + E ^ 2 + 1 ≤ n / (s₀ + 1) + 2 * E ^ 2 by linarith only [hlo, hE21]) ?_
      rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith only [hs100])]
      have h2 := mul_le_mul_of_nonneg_right zz2 hz0.le
      have h3 := mul_le_mul_of_nonneg_right (show s₀ + 1 ≤ n / z * 2 by linarith only [zz1, hs100]) hz0.le
      rw [show n / z * 2 * z = n / z * z * 2 by ring, hnz] at h3
      have h4 : (13 / 16 : ℝ) * z ≥ 2 * E ^ 2 * (s₀ + 1) := by
        have h5 : 2 * E ^ 2 * (s₀ + 1) * (s₀ + 1) ≤ 13 / 16 * z * (s₀ + 1) := by
          have h6 : (n : ℝ) ≤ (s₀ + 1) * z := by
            have := mul_le_mul_of_nonneg_right (show n / z ≤ s₀ + 1 by linarith only [zz2]) hz0.le
            rwa [hnz] at this
          have h7 : 0 ≤ (s₀ + 1) * z := by positivity
          linarith only [hgap, h6, h7]
        exact le_of_mul_le_mul_right h5 (by linarith only [hs100])
      linarith only [h2, h4, hnz]
    · refine le_trans ?_ hhi
      rw [le_div_iff₀ (by linarith only [hs100])]
      have h2 := mul_le_mul_of_nonneg_right zz1 hz0.le
      have h4 : (13 / 16 : ℝ) * z ≥ 2 * E ^ 2 * (s₀ + 1) := by
        have h5 : 2 * E ^ 2 * (s₀ + 1) * (s₀ + 1) ≤ 13 / 16 * z * (s₀ + 1) := by
          have h6 : (n : ℝ) ≤ (s₀ + 1) * z := by
            have := mul_le_mul_of_nonneg_right (show n / z ≤ s₀ + 1 by linarith only [zz2]) hz0.le
            rwa [hnz] at this
          have h7 : 0 ≤ (s₀ + 1) * z := by positivity
          linarith only [hgap, h6, h7]
        exact le_of_mul_le_mul_right h5 (by linarith only [hs100])
      have h5 := mul_le_mul_of_nonneg_right (show E ^ 2 + 1 ≤ 2 * E ^ 2 by linarith only [hE21]) (show 0 ≤ s₀ - 1 by linarith only [hs100])
      have h6 : 0 ≤ E ^ 2 := sq_nonneg E
      linarith only [h2, h4, h5, h6, hnz]
  refine ⟨by linarith only [x1, hQ1, hends.1], by linarith only [x2, hQ1, hends.2], hx0, ?_, hsmall⟩
  have h2 : |(n : ℝ) / x - n / z| ≤ 1 / v3L n := by
    have h3 : (n : ℝ) / x - n / z = n * (z - x) / (x * z) := by field_simp
    rw [h3, abs_div, abs_mul, abs_of_pos hn, abs_of_pos (mul_pos hx0 hz0), abs_sub_comm, div_le_div_iff₀ (mul_pos hx0 hz0) hL, one_mul]
    have h4 : (n : ℝ) * |x - z| * v3L n ≤ n * (E ^ 2) * v3L n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx.trans hQ1) hn.le) hL.le
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_right hxz hz0.le
    have h6 : (n : ℝ) * (E ^ 2) * v3L n ≤ z / 2 * z := by
      have h7 := mul_le_mul_of_nonneg_left hzbig hz0.le
      have h8 := mul_le_mul_of_nonneg_right hzlow (show 0 ≤ E ^ 2 * v3L n by positivity)
      have h9 := mul_le_mul_of_nonneg_left (hpow 3 4 (by norm_num)) (show 0 ≤ z * E ^ 2 by positivity)
      linarith only [h7, h8, h9, show 0 ≤ z * E ^ 2 * v3L n ^ 4 by positivity]
    linarith only [h5, h6]
  have h3 := abs_sub_le ((n : ℝ) / x) (n / z) s₀
  have h4 : 1 / v3L n ≤ Real.log (v3L n) / v3L n := div_le_div_of_nonneg_right hlogL1 hL.le
  have h5 : 4 * Real.log (v3L n) / v3L n = 3 * Real.log (v3L n) / v3L n + Real.log (v3L n) / v3L n := by ring
  rw [h5]; linarith only [h2, h3, h4, z4]

/-- Scalars entering the prediction. -/
theorem v3_scalars {p : ℕ → ℝ} (hp : V3Narrow p) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 4) :
    ∀ᶠ n in atTop, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4 →
      V3PotFacts e n (p n) ∧ 0 ≤ v3Sigma n (p n) ∧
      v3Sigma n (p n) * v3D n (p n) = Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) * Real.log (1 + v3RhoProxy n (p n)) ∧
      0 ≤ Real.log (1 + v3RhoProxy n (p n)) ∧ Real.log (1 + v3RhoProxy n (p n)) ≤ 6 * v3L n ∧
      (∀ k : ℕ, v3BandLo n (p n) ≤ k → k ≤ v3BandHi n (p n) → |(n : ℝ) / k - v3S0 n (p n)| ≤ 4 * Real.log (v3L n) / v3L n →
        |Real.log (1 + v3TildeRhoInt n (p n) k) - Real.log (1 + v3RhoProxy n (p n))| ≤ e * Real.log (1 + v3RhoProxy n (p n))) := by
  obtain ⟨Λ₁, _, hle⟩ := v3_log_rho_le
  obtain ⟨Λ₂, _, hgeo⟩ := v3_band_geometry
  have hr := v3_regime_one_four hp
  filter_upwards [v3_pot_facts hp he he1, v3_loc hp Λ₁, v3_loc hp Λ₂, v3_log_tilt_uniform hr he, v3_sigma_nonneg hr] with n hf l₁ l₂ ht hσ hμ
  have hf := hf hμ
  have h := l₁
  obtain ⟨hband, _, _⟩ := hgeo n (p n) l₂
  have hD := h.D0
  have hT : 0 < v3TProxy n (p n) (v3ACut n (p n)) := by
    unfold v3TProxy
    exact mul_pos (div_pos h.n0 (mul_pos h.s0 (Real.sqrt_pos.mpr (by have := h.H0; positivity)))) (Real.exp_pos _)
  have hρ : 0 < v3RhoProxy n (p n) := div_pos hT h.mu0
  have hR0 : 0 ≤ Real.log (1 + v3RhoProxy n (p n)) := Real.log_nonneg (by linarith only [hρ])
  refine ⟨hf, hσ, ?_, hR0, ?_, fun k h1 h2 h3 => (ht k h1 h2 h3).2⟩
  · unfold v3Sigma; exact div_mul_cancel₀ _ hD.ne'
  · -- evaluate at an integer next to the centre
    obtain ⟨z1, z2, _, z4⟩ := hf.z
    have hlt := hf.lt
    have hlo := hband (v3BandLo n (p n)) le_rfl (by omega)
    have hz0 : 0 < v3ZCenter n (p n) := lt_of_lt_of_le (by exact_mod_cast hlo.1) z1
    have hk1 : v3BandLo n (p n) ≤ ⌊v3ZCenter n (p n)⌋₊ := Nat.le_floor z1
    have hk2 : ⌊v3ZCenter n (p n)⌋₊ ≤ v3BandHi n (p n) := by exact_mod_cast (Nat.floor_le hz0.le).trans z2
    obtain ⟨hk0, hkn, hks⟩ := hband _ hk1 (by omega)
    have h1 := (hle n (p n) l₁ _ hk0 hkn (hks.trans (by norm_num))).2.1
    -- distance of the integer from the centre
    have hL := h.L0
    have hL4 := h.L4
    have hlogL1 : 1 ≤ Real.log (v3L n) := by
      rw [Real.le_log_iff_exp_le hL]; linarith only [Real.exp_one_lt_d9, hL4]
    have hk0' : (0 : ℝ) < ⌊v3ZCenter n (p n)⌋₊ := by exact_mod_cast hk0
    have hd : |(n : ℝ) / ⌊v3ZCenter n (p n)⌋₊ - n / v3ZCenter n (p n)| ≤ Real.log (v3L n) / v3L n := by
      set z := v3ZCenter n (p n)
      set k := ⌊z⌋₊
      have h2 : (n : ℝ) / k - n / z = n * (z - k) / (k * z) := by field_simp
      have h3 : 0 ≤ z - k := sub_nonneg.mpr (Nat.floor_le hz0.le)
      have h4 : z - k ≤ 1 := by have := Nat.lt_floor_add_one z; linarith only [this]
      rw [h2, abs_of_nonneg (by have := h.n0; positivity)]
      have h5 : (n : ℝ) * (z - k) / (k * z) ≤ n / (k * k) := by
        have h6 : (k : ℝ) ≤ z := Nat.floor_le hz0.le
        refine div_le_div₀ h.n0.le (mul_le_of_le_one_right h.n0.le h4) (by positivity) (mul_le_mul_of_nonneg_left h6 hk0'.le)
      refine h5.trans ((?_ : _ ≤ 1 / v3L n).trans (div_le_div_of_nonneg_right hlogL1 hL.le))
      have h6 : (n : ℝ) / k ≤ 3 * v3L n ^ 2 := by
        have := (abs_le.mp hks).2; nlinarith only [this, h.s2, hL4]
      rw [div_mul_eq_div_div, div_le_div_iff₀ hk0' hL, one_mul]
      have h7 := mul_le_mul_of_nonneg_right h6 hL.le
      refine h7.trans ?_
      -- `k ≥ 3 L³`
      have h8 := (hle n (p n) l₁ _ hk0 hkn (hks.trans (by norm_num)))
      have h9 : (n : ℝ) ≤ 3 * v3L n ^ 2 * k := by rwa [div_le_iff₀ hk0'] at h6
      have h10 : 100 * v3L n ^ 6 ≤ (n : ℝ) := by
        -- from `a² ≤ n` and `a ≥ L² / 3`, applied twice through the exponential
        have e1 := h.nexp
        have e2 : v3L n ^ 7 / 5040 ≤ Real.exp (v3L n) := by
          have := Real.pow_div_factorial_le_exp (v3L n) hL.le 7
          norm_num [Nat.factorial] at this; exact this
        have e3 := mul_le_mul_of_nonneg_right (show (504000 : ℝ) ≤ v3L n * 51 by linarith only [hL4]) (show 0 ≤ v3L n ^ 6 by positivity)
        have e4 : v3L n ^ 8 / 40320 ≤ Real.exp (v3L n) := by
          have := Real.pow_div_factorial_le_exp (v3L n) hL.le 8
          norm_num [Nat.factorial] at this; exact this
        have e5 := mul_le_mul_of_nonneg_right (show (100000000 : ℝ) ≤ v3L n ^ 2 by nlinarith only [hL4]) (show 0 ≤ v3L n ^ 6 by positivity)
        rw [e1]; linarith only [e4, e5, show v3L n ^ 2 * v3L n ^ 6 = v3L n ^ 8 by ring, show 0 ≤ v3L n ^ 6 by positivity]
      have h11 : 3 * v3L n ^ 2 * (3 * v3L n ^ 2 * v3L n) ≤ 3 * v3L n ^ 2 * k := by
        have h12 : v3L n ^ 5 ≤ v3L n ^ 6 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
        have h13 : 0 ≤ v3L n ^ 6 := by positivity
        linarith only [h9, h10, h12, h13]
      exact le_of_mul_le_mul_left h11 (by positivity)
    have hks' : |(n : ℝ) / ⌊v3ZCenter n (p n)⌋₊ - v3S0 n (p n)| ≤ 4 * Real.log (v3L n) / v3L n := by
      have h2 := abs_sub_le ((n : ℝ) / ⌊v3ZCenter n (p n)⌋₊) (n / v3ZCenter n (p n)) (v3S0 n (p n))
      have h5 : 4 * Real.log (v3L n) / v3L n = 3 * Real.log (v3L n) / v3L n + Real.log (v3L n) / v3L n := by ring
      rw [h5]; linarith only [h2, hd, z4]
    have h2 := (abs_le.mp (ht _ hk1 hk2 hks').2).1
    have h3 := mul_le_mul_of_nonneg_right he1 hR0
    linarith only [h1, h2, h3, hR0]

/-- **Discharge of the window tests.** -/
theorem v3_window_tests {p : ℕ → ℝ} (hp : V3Narrow p) {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4) : V3WindowTests p l := by
  intro ε hε δ hδ B hB
  set e := min (ε / (2 * (2 * B + ε + 3))) (1 / 4) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : e * (2 * B + ε + 3) ≤ ε / 2 := by
    have h1 : e ≤ ε / (2 * (2 * B + ε + 3)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith only [h1]
  set η := min (ε / 2) 1 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨Λ₁, _, htyp⟩ := v3_typical hB
  obtain ⟨Λ₂, _, hnear⟩ := v3_near_centre (show 0 < B + ε + 1 by positivity)
  obtain ⟨Λ₃, _, hlow⟩ := v3_lower_test hη0 hδ
  obtain ⟨Λ₄, _, hupp⟩ := v3_upper_test hη0 (min_le_right _ _) (show 0 < min δ 1 by positivity) (min_le_right _ _)
  obtain ⟨Λ₅, _, hgeo⟩ := v3_band_geometry
  filter_upwards [hμ, (v3_scalars hp he0 he1).filter_mono hl, (v3_loc hp Λ₁).filter_mono hl, (v3_loc hp Λ₂).filter_mono hl,
    (v3_loc hp Λ₃).filter_mono hl, (v3_loc hp Λ₄).filter_mono hl, (v3_loc hp Λ₅).filter_mono hl, (v3_loc hp 1).filter_mono hl]
    with n hμn hsc l₁ l₂ l₃ l₄ l₅ h
  intro M hM G hG hdis hnoise
  obtain ⟨hf, hσ, hσD, hR0, hR, hlog⟩ := hsc hμn
  set a := v3ACut n (p n) with ha
  set F := v3Family G a with hF
  have hFsub : F ⊆ univ.powersetCard a := filter_subset _ _
  have hIc : F.card = indepSetCount G a := rfl
  have hT := htyp n (p n) l₁ hμn F.card (by rw [hIc]; exact hnoise)
  have hmu := h.mu0
  have hD := h.D0
  have hs0 : 0 < Real.sqrt (v3Mu n (p n) a) := Real.sqrt_pos.mpr hmu
  set μ := v3Mu n (p n) a
  set D := v3D n (p n)
  set σ := v3Sigma n (p n)
  set z := v3ZCenter n (p n)
  set R := Real.log (1 + v3RhoProxy n (p n))
  set y := (F.card : ℝ) - μ
  set x := v3Prediction (p n) G with hx
  -- the prediction, linear in the family size
  have hxD : D * (x - z) = -(y * R) := by
    rw [hx, v3_prediction_eq G hmu, ← hIc]
    change D * (z - R / D * y - z) = _
    field_simp; ring
  have hyR : |y * R| ≤ B * (σ * D) := by
    rw [hσD, abs_mul, abs_of_nonneg hR0]
    have := mul_le_mul_of_nonneg_right hT.dev hR0; linarith only [this]
  have hxz : |x - z| ≤ B * σ := by
    have h1 : D * |x - z| ≤ D * (B * σ) := by
      rw [← abs_of_pos hD, ← abs_mul, hxD, abs_neg, abs_of_pos hD]; linarith only [hyR]
    exact le_of_mul_le_mul_left h1 hD
  have hpredS : ∀ H ∈ (graphsWithEdges n M).filter (fun H => v3Family H a = F), v3Prediction (p n) H = x := by
    intro H hH
    have h1 : indepSetCount H a = indepSetCount G a := by
      rw [← v3Family_card, ← v3Family_card, (mem_filter.mp hH).2]
    unfold v3Prediction v3SupplyNoise at hx ⊢
    dsimp only at hx ⊢
    rw [hx, ← ha, h1]
  have hnearx : ∀ w : ℝ, |w - x| ≤ ε * (1 + σ) + 1 → |w - z| ≤ (B + ε + 1) * (1 + σ) := by
    intro w hw
    have h1 := abs_sub_le w x z
    have h2 : 0 ≤ B * 1 + ε * 0 + 1 * σ := by positivity
    linarith only [h1, hw, hxz, h2]
  have hw0 : 0 ≤ ε * (1 + σ) := by positivity
  -- the two integers
  have hx1 := hnear n (p n) l₂ hμn e he1 hf hσ hσD hR (x - ε * (1 + σ)) (hnearx _ (by
    rw [show x - ε * (1 + σ) - x = -(ε * (1 + σ)) by ring, abs_neg, abs_of_nonneg hw0]; linarith only))
  set k := ⌊x - ε * (1 + σ)⌋₊ with hk
  set j := ⌈x + ε * (1 + σ)⌉₊ with hj
  have hk1 : (k : ℝ) ≤ x - ε * (1 + σ) := Nat.floor_le hx1.2.2.1.le
  have hk2 : x - ε * (1 + σ) < k + 1 := Nat.lt_floor_add_one _
  have hj1 : x + ε * (1 + σ) ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < x + ε * (1 + σ) + 1 := Nat.ceil_lt_add_one (by linarith only [hx1.2.2.1, hw0])
  have hkx : |(k : ℝ) - x| ≤ ε * (1 + σ) + 1 := by rw [abs_le]; constructor <;> linarith only [hk1, hk2, hw0]
  have hjx : |(j : ℝ) - x| ≤ ε * (1 + σ) + 1 := by rw [abs_le]; constructor <;> linarith only [hj1, hj2, hw0]
  obtain ⟨kb1, kb2, _, kb4, kb5⟩ := hnear n (p n) l₂ hμn e he1 hf hσ hσD hR k (hnearx _ hkx)
  obtain ⟨jb1, jb2, _, jb4, _⟩ := hnear n (p n) l₂ hμn e he1 hf hσ hσD hR j (hnearx _ hjx)
  have hkL : v3BandLo n (p n) ≤ k := by exact_mod_cast (by linarith only [kb1] : (v3BandLo n (p n) : ℝ) ≤ k)
  have hkH : k ≤ v3BandHi n (p n) := by exact_mod_cast (by linarith only [kb2] : (k : ℝ) ≤ v3BandHi n (p n))
  have hjL : v3BandLo n (p n) ≤ j := by exact_mod_cast (by linarith only [jb1] : (v3BandLo n (p n) : ℝ) ≤ j)
  have hjH : j ≤ v3BandHi n (p n) := by exact_mod_cast (by linarith only [jb2] : (j : ℝ) ≤ v3BandHi n (p n))
  have hkpot := abs_le.mp (v3_pot_linear h hf he0 hlog F hT.small hkL hkH kb4)
  have hjpot := abs_le.mp (v3_pot_linear h hf he0 hlog F hT.small hjL hjH jb4)
  have hD1 : 1 ≤ D := by
    have h1 := h.D1
    have h2 : (10000 : ℝ) ^ 3 ≤ v3L n ^ 3 := pow_le_pow_left₀ (by norm_num) h.L4 3
    linarith only [h1, h2]
  -- error budget
  have hbud : ∀ w : ℝ, |w - z| ≤ B * σ + ε * (1 + σ) + 1 → e * (D * |w - z|) + e * |y * R| + e ≤ ε / 2 * (1 + σ) * D := by
    intro w hw
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hD.le) he0.le
    have h2 := mul_le_mul_of_nonneg_left hyR he0.le
    have h3 := mul_le_mul_of_nonneg_left hD1 he0.le
    have h4 := mul_le_mul_of_nonneg_right heε (show 0 ≤ (1 + σ) * D by positivity)
    have h5 : 0 ≤ e * (B * D) := by positivity
    have h6 : 0 ≤ e * (σ * D) := by positivity
    linarith only [h1, h2, h3, h4, h5, h6, he0]
  have hkz : |(k : ℝ) - z| ≤ B * σ + ε * (1 + σ) + 1 := by linarith only [abs_sub_le (k : ℝ) x z, hkx, hxz]
  have hjz : |(j : ℝ) - z| ≤ B * σ + ε * (1 + σ) + 1 := by linarith only [abs_sub_le (j : ℝ) x z, hjx, hxz]
  have hσD0 : 0 ≤ ε / 2 * σ * D := by positivity
  have hηD : η * D ≤ ε / 2 * D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le
  have hPk : v3FamPot n (p n) F k ≤ -(η * D) := by
    have h1 := mul_le_mul_of_nonneg_left hk1 hD.le
    linarith only [hkpot.2, hbud _ hkz, h1, hxD, hσD0, hηD]
  have hPj : η * D ≤ v3FamPot n (p n) F j := by
    have h1 := mul_le_mul_of_nonneg_left hj1 hD.le
    linarith only [hjpot.1, hbud _ hjz, h1, hxD, hσD0, hηD]
  have hkn := ((hgeo n (p n) l₅).1 k hkL (by omega)).2.1
  have hlowt := hlow n (p n) l₃ hμn F hFsub hdis hT.small hT.rel M hM k (kb4.trans (kb5.trans (by norm_num))) hPk
  obtain ⟨A, hA1, hA2⟩ := hupp n (p n) l₄ hμn F hFsub hdis hT.small M hM j (jb4.trans kb5) hPj
  refine ⟨k, j, A, by exact_mod_cast hkn, fun H hH => ?_, hlowt, hA1, hA2.trans ?_⟩
  · rw [hpredS H hH]
    exact ⟨by linarith only [hk2], by linarith only [hj2]⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [min_le_left δ 1]) (sq_nonneg _)

end ChiGnpE2E
