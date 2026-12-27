module

public import ChiGnpE2E.V3CorrDisc
public import ChiGnpE2E.V3CorrRoot
import Mathlib.Tactic

/-!
# The Scale `σ̂_n` at the Real Centre (`V3CorrHatRoot`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The paper's scale (13): `π̂` is the law on the **nonempty** sizes `{1, …, α₊ - 1}` with mean `n / z_n`, extrapolated
to `α₊` with the same normaliser, and `σ̂_n = (∑_{u ∈ {a, a-1}} μ_u log²(1 + z_n π̂_u / μ_u))^{1/2} / D`.
* `sigHat`: this scale at any real `z`;
* `RG.sigHat_ratio`: at the centre `z_n` it is asymptotic to the integer scale `RG.hsig` of `V3CorrDisc`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- `π̂_u`: the saddle law on the sizes `1, …, α₊ - 1` with mean `n / z`, at the size `u`. -/
noncomputable def piHat (n : ℕ) (p z : ℝ) (u : ℕ) : ℝ :=
  tiltedWeight (plusNu (v3ACut n p - 1) (v3q p) ((n : ℝ) / z)) (v3q p) u
    / tiltedZp (v3ACut n p - 1) (plusNu (v3ACut n p - 1) (v3q p) ((n : ℝ) / z)) (v3q p)

/-- **The scale `σ̂` of (13)** at the real parameter `z`. -/
noncomputable def sigHat (n : ℕ) (p z : ℝ) : ℝ :=
  Real.sqrt (∑ u ∈ {v3ACut n p, v3ACut n p - 1},
    v3Mu n p u * Real.log (1 + z * piHat n p z u / v3Mu n p u) ^ 2) / v3D n p

/-- The normaliser over nonempty sizes is large. -/
theorem Zp_lower {A : ℕ} {q s : ℝ} (hA : 4 ≤ A) (hq : 0 < q) (hq6 : q ≤ 1 / 6) (hs : 10 ≤ s) (hc : s < A) :
    s ^ 4 / 1152 ≤ tiltedZp A (plusNu A q s) q := by
  obtain ⟨p1, p2⟩ := plusNu_spec q (by linarith) hc
  set ν := plusNu A q s
  have hA1 : 1 ≤ A := by omega
  have hZ := tiltedZp_pos hA1 p1 q
  have hw1 : ν ≤ tiltedZp A ν q := by
    have := Finset.single_le_sum (f := tiltedWeight ν q) (fun i _ => (tiltedWeight_pos p1 q i).le)
      (Finset.mem_Icc.mpr ⟨le_rfl, hA1⟩)
    rwa [tiltedWeight_one] at this
  have hM : tiltedMp A ν q ≤ ν * (1 + tiltedZp A ν q) := by
    have h3 : ∀ i ∈ Finset.Icc 1 A, (i : ℝ) * tiltedWeight ν q i ≤ ν * tiltedWeight ν q (i - 1) := by
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
      rw [Nat.add_sub_cancel]
      have h4 : ((j + 1 : ℕ) : ℝ) * tiltedWeight ν q (j + 1)
          = ν * (ν ^ j / (j.factorial : ℝ) * Real.exp (-q * (((j + 1).choose 2 : ℕ) : ℝ))) := by
        unfold tiltedWeight
        rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
      rw [h4]
      refine mul_le_mul_of_nonneg_left ?_ p1.le
      unfold tiltedWeight
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h5 : ((j.choose 2 : ℕ) : ℝ) ≤ (((j + 1).choose 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (Nat.le_succ j)
      nlinarith
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum, ← tiltedZ_eq_plus]
    refine mul_le_mul_of_nonneg_left ?_ p1.le
    have h6 : ∑ i ∈ Finset.Icc 1 A, tiltedWeight ν q (i - 1) = ∑ j ∈ Finset.range A, tiltedWeight ν q j := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range]
      rw [show Finset.Icc 1 A = Finset.Ico 1 (A + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range]
      simp
    rw [h6]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ A))
      fun i _ _ => (tiltedWeight_pos p1 q i).le
  have hνs : s / 2 ≤ ν := by
    by_contra h
    push Not at h
    rw [p2] at hM
    nlinarith
  refine le_trans ?_ (Finset.single_le_sum (f := tiltedWeight ν q)
    (fun i _ => (tiltedWeight_pos p1 q i).le) (Finset.mem_Icc.mpr ⟨by norm_num, hA⟩))
  unfold tiltedWeight
  have h3 : Real.exp (-1) ≤ Real.exp (-q * ((Nat.choose 4 2 : ℕ) : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show Nat.choose 4 2 = 6 by decide]; push_cast; linarith
  have h4 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have h5 : (s / 2) ^ 4 ≤ ν ^ 4 := pow_le_pow_left₀ (by linarith) hνs 4
  rw [show Nat.factorial 4 = 24 by decide]
  calc s ^ 4 / 1152 = (s / 2) ^ 4 / ((24 : ℕ) : ℝ) * (1 / 3) := by push_cast; ring
    _ ≤ _ := by gcongr; exact h4.trans h3

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- `A_r` is monotone up to a factor. -/
theorem AC_mono (S : SZ n k p) {r r' : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u ∈ sz n p, 0 ≤ r u ∧ 0 ≤ r' u ∧ r' u ≤ Real.exp δ * r u) : AC n p r' ≤ Real.exp δ * AC n p r := by
  have hlay : ∀ u ∈ sz n p, layC n p r' u ≤ Real.exp δ ^ 2 * layC n p r u := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := h u hu
    have hm := v3Mu_nonneg n u S.hp1.le
    have h4 : Real.log (1 + r' u) ≤ Real.exp δ * Real.log (1 + r u) :=
      (Real.log_le_log (by linarith) (by linarith)).trans (log_scale h1 hδ)
    have h5 : 0 ≤ Real.log (1 + r' u) := Real.log_nonneg (by linarith)
    unfold layC
    calc _ ≤ v3Mu n p u * (Real.exp δ * Real.log (1 + r u)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h4 2) hm
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  rw [mul_pow, S.AC_sq, S.AC_sq, mul_add]
  exact add_le_add (hlay _ (by simp [sz])) (hlay _ (by simp [sz]))

/-- The law over nonempty sizes is the saddle law over all sizes at a slightly smaller mean. -/
theorem piHat_eq (S : SZ n k p) {z : ℝ} (hs1 : v3S0 n p - 1 / 100 ≤ (n : ℝ) / z)
    (hs2 : (n : ℝ) / z ≤ v3S0 n p + 1 / 10 ^ 30) :
    ∃ s'' w : ℝ, (n : ℝ) / z - 1 / v3L n ≤ s'' ∧ s'' ≤ (n : ℝ) / z ∧ 1 ≤ w ∧ w ≤ 1 + 1 / v3L n ∧
      ∀ u, piHat n p z u = v3PiExtrap (v3ACut n p - 1) (v3q p) s'' u * w := by
  have hL := S.L_pos
  have hL1 := S.hL
  have hH := S.hH
  have hsb := S.s0_big
  have ha := S.a_nat
  have hs0L : v3L n ≤ v3S0 n p := by
    have := S.s0_ge; have := mul_le_mul_of_nonneg_right hH hL.le; linarith
  set b := v3ACut n p - 1 with hbd
  set s := (n : ℝ) / z with hs
  have hbr : (b : ℝ) = v3ACut n p - 1 := by rw [hbd, Nat.cast_sub (by omega)]; norm_num
  have hsb' : s < (b : ℝ) := by rw [hbr]; have := S.aCut_loc.1; linarith
  have hq0 : 0 < v3q p := v3q_pos S.hp0 S.hp1
  have hq6 : v3q p ≤ 1 / 6 := by rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) hH
  have hZl := Zp_lower (A := b) (q := v3q p) (s := s) (by omega) hq0 hq6 (by linarith) hsb'
  obtain ⟨p1, p2⟩ := plusNu_spec (A := b) (v3q p) (s := s) (by linarith) hsb'
  set ν := plusNu b (v3q p) s with hν
  have hZp := tiltedZp_pos (A := b) (by omega) p1 (v3q p)
  set Zp := tiltedZp b ν (v3q p) with hZpd
  have hsL : v3L n / 2 ≤ s := by linarith
  have hs4 : (10 : ℝ) ^ 4 ≤ s := by linarith
  have hZs : 1000 * (s * v3L n) ≤ Zp := by
    refine le_trans ?_ hZl
    have h3 : (2000 * 1152 : ℝ) ≤ s * s := by
      calc (2000 * 1152 : ℝ) ≤ 10 ^ 4 * 10 ^ 4 := by norm_num
        _ ≤ s * s := mul_le_mul hs4 hs4 (by norm_num) (by linarith)
    have h4 : 0 ≤ s * s := mul_self_nonneg s
    have h2 : 2000 * 1152 * (s * s) ≤ s ^ 4 := by
      calc _ ≤ (s * s) * (s * s) := mul_le_mul_of_nonneg_right h3 h4
        _ = _ := by ring
    have h5 : s * v3L n ≤ s * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hZ1 : 1000 * v3L n ≤ Zp := by
    refine le_trans ?_ hZs
    have h6 : 1 * v3L n ≤ s * v3L n := mul_le_mul_of_nonneg_right (by linarith) hL.le
    linarith
  set s'' := finMean b (tiltedPMF b ν (v3q p)) with hs''
  have hmean : s'' * (1 + Zp) = s * Zp := by
    rw [hZpd, ← tiltedZ_eq_plus, hs'', finMean_eq_plus b p1 (v3q p), p2]
  have hZ0 : 0 < 1 + Zp := by linarith
  have hd1 : s'' ≤ s := by
    refine le_of_mul_le_mul_right ?_ hZ0
    rw [hmean, mul_add]; linarith
  have hd2 : s - 1 / v3L n ≤ s'' := by
    have h4 : (s - s'') * (1 + Zp) ≤ 1 / v3L n * (1 + Zp) := by
      have h3 : (s - s'') * (1 + Zp) = s := by linarith
      rw [h3, div_mul_eq_mul_div, one_mul, le_div_iff₀ hL]; linarith
    have := le_of_mul_le_mul_right h4 hZ0
    linarith
  have h1L : 1 / v3L n ≤ 1 := by rw [div_le_one hL]; linarith
  have hνeq : v3SaddleNu b (v3q p) s'' = ν := by
    obtain ⟨n3, m3⟩ := v3SaddleNu_spec S.capb.2.2.1 (v3q p) (show 0 < s'' by linarith) (hd1.trans_lt hsb')
    refine (strictMonoOn_finMean_tiltedPMF S.capb.2.2.1 (v3q p)).injOn n3 p1 ?_
    simp only [m3]; rfl
  refine ⟨s'', (1 + Zp) / Zp, hd2, hd1, by rw [le_div_iff₀ hZp]; linarith, ?_, fun u => ?_⟩
  · have h5 : (1 + Zp) / Zp = 1 + 1 / Zp := by field_simp; ring
    rw [h5]
    have := one_div_le_one_div_of_le hL (show v3L n ≤ Zp by linarith)
    linarith
  · unfold piHat v3PiExtrap
    rw [hνeq]
    change tiltedWeight ν (v3q p) u / Zp = tiltedWeight ν (v3q p) u / tiltedZ b ν (v3q p) * ((1 + Zp) / Zp)
    rw [tiltedZ_eq_plus, ← hZpd]
    field_simp

/-- `log z` against `log k`. -/
theorem log_close (S : SZ n k p) {z : ℝ} (hz : |z - k| ≤ 2) : 0 < z ∧ |Real.log z - Real.log k| ≤ 4 / v3L n := by
  have hL := S.L_pos
  have hL1 := S.hL
  have hk := S.k_pos
  have hkb : v3L n ^ 10 ≤ k := S.k_big
  obtain ⟨z1, z2⟩ := abs_le.mp hz
  have hkL2 : v3L n * v3L n ≤ k := by
    refine le_trans ?_ hkb
    calc v3L n * v3L n = v3L n ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hkL : 10 * v3L n ≤ k := by nlinarith
  have hz0 : 0 < z := by linarith
  have g1 := Real.log_le_sub_one_of_pos (div_pos hz0 hk)
  have g2 := Real.log_le_sub_one_of_pos (div_pos hk hz0)
  rw [Real.log_div hz0.ne' hk.ne'] at g1
  rw [Real.log_div hk.ne' hz0.ne'] at g2
  have g3 : z / k ≤ 1 + 4 / v3L n := by
    have e : (1 + 4 / v3L n) * k = k + 4 * (k / v3L n) := by ring
    rw [div_le_iff₀ hk, e]
    have : 1 ≤ k / v3L n := by rw [le_div_iff₀ hL]; linarith
    linarith
  have g4 : k / z ≤ 1 + 4 / v3L n := by
    have e : (1 + 4 / v3L n) * z = z + 4 * (z / v3L n) := by ring
    rw [div_le_iff₀ hz0, e]
    have : 1 ≤ z / v3L n := by rw [le_div_iff₀ hL]; linarith
    linarith
  refine ⟨hz0, ?_⟩
  rw [abs_le]; constructor <;> linarith

/-- `z π̂_u` at a real `z` within `2` of `k` against `k π̂_u`. -/
theorem piHat_close (S : SZ n k p) {z : ℝ} (hz : |z - k| ≤ 2)
    (hb : |(n : ℝ) / z - (n : ℝ) / k| ≤ 1 / v3L n) (hs2 : (n : ℝ) / z ≤ v3S0 n p + 1 / 10 ^ 30) {u : ℕ}
    (hu : u ∈ sz n p) :
    0 < piHat n p z u ∧ |Real.log (z * piHat n p z u) - Real.log (k * hpi n k p u)| ≤ 60 / v3L n := by
  have hL := S.L_pos
  have hL1 := S.hL
  have hk := S.k_pos
  obtain ⟨s1, s2⟩ := S.s_bounds
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have h1L : 1 / v3L n ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1L0 : 0 < 1 / v3L n := by positivity
  obtain ⟨hz0, l3⟩ := S.log_close hz
  obtain ⟨s'', w, d1, d2, w1, w2, hw⟩ := S.piHat_eq (z := z) (by linarith) hs2
  have hdist := (S.size_dist hu).1
  have hπ := pi_pos (v3ACut n p - 1) (v3q p) s'' u
  have hπk := hpi_pos n k p u
  have hw0 : 0 < w := by linarith
  have hpos : 0 < piHat n p z u := by rw [hw u]; positivity
  refine ⟨hpos, ?_⟩
  have l1 : |Real.log (v3PiExtrap (v3ACut n p - 1) (v3q p) s'' u) - Real.log (hpi n k p u)| ≤ 24 * (2 * (1 / v3L n)) := by
    unfold hpi
    rcases le_total s'' ((n : ℝ) / k) with h | h
    · have := S.pi_lipC S.capb.1 S.capb.2.1 (show v3S0 n p - 1 / 50 ≤ s'' by linarith) h s2 hdist
      rw [abs_sub_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
    · have := S.pi_lipC S.capb.1 S.capb.2.1 (show v3S0 n p - 1 / 50 ≤ (n : ℝ) / k by linarith) h
        (d2.trans hs2) hdist
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
  have l2 : 0 ≤ Real.log w ∧ Real.log w ≤ 1 / v3L n := by
    refine ⟨Real.log_nonneg w1, ?_⟩
    have := Real.log_le_sub_one_of_pos hw0; linarith
  rw [hw u, Real.log_mul hz0.ne' (by positivity), Real.log_mul hπ.ne' hw0.ne', Real.log_mul hk.ne' hπk.ne']
  obtain ⟨c1, c2⟩ := abs_le.mp l1
  obtain ⟨c5, c6⟩ := abs_le.mp l3
  have e60 : 60 / v3L n = 60 * (1 / v3L n) := by ring
  have e4 : 4 / v3L n = 4 * (1 / v3L n) := by ring
  rw [e60, abs_le]
  rw [e4] at c5 c6
  constructor <;> linarith [l2.1, l2.2]

end SZ

namespace RG

variable {n : ℕ} {p : ℝ}

/-- **`σ̂` at the real centre against the integer scale.** -/
theorem sigHat_close (R : RG 3000 n p) :
    sigHat n p (zStar n p) ≤ Real.exp (60 / v3L n) * hsig n p ∧
      hsig n p ≤ Real.exp (60 / v3L n) * sigHat n p (zStar n p) ∧ 0 < sigHat n p (zStar n p) := by
  have S := R.sz_k0
  have hL := S.L_pos
  have hD := R.sig_facts.1
  obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := R.zStar_spec
  obtain ⟨c1, c2, -⟩ := R.center_spec le_rfl
  have hk : |zStar n p - (k0 n p : ℝ)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hroom := R.two_le_room
  -- `n / z` against `n / k`
  have hnz : |(n : ℝ) / zStar n p - (n : ℝ) / (k0 n p : ℝ)| ≤ 1 / v3L n := by
    have h8 := (R.sz_near h1 h2 (k := k0 n p) (by rw [abs_sub_comm]; linarith)).2.1
    rw [abs_sub_comm]
    refine h8.trans (one_div_le_one_div_of_le hL ?_)
    exact le_self_pow₀ (by linarith [S.hL]) (by norm_num)
  have hs2 : (n : ℝ) / zStar n p ≤ v3S0 n p + 1 / 10 ^ 30 := by
    have h8 := (abs_le.mp h2).2
    have h9 := R.hK
    have h10 : 1 / Real.sqrt (v3L n) ≤ 1 / 10 ^ 30 := one_div_le_one_div_of_le (by norm_num) S.L_sqrt
    have h11 : 0 < 1 / v3L n := by positivity
    linarith
  set δ := 60 / v3L n with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set r : ℕ → ℝ := fun u => zStar n p * piHat n p (zStar n p) u / v3Mu n p u with hr
  have hsig' : sigHat n p (zStar n p) = SZ.AC n p r / v3D n p := rfl
  have hcmp : ∀ u ∈ SZ.sz n p, 0 < r u ∧ 0 < SZ.hrho n (k0 n p) p u ∧ r u ≤ Real.exp δ * SZ.hrho n (k0 n p) p u ∧
      SZ.hrho n (k0 n p) p u ≤ Real.exp δ * r u := by
    intro u hu
    have hm := S.mu_pos ((SZ.sz_le hu).trans S.aCut_loc.2.2.2)
    obtain ⟨g1, g2⟩ := S.piHat_close hk hnz hs2 hu
    have g3 := SZ.hpi_pos n (k0 n p) p u
    have g4 := S.k_pos
    obtain ⟨g5, g6⟩ := abs_le.mp g2
    have x1 : zStar n p * piHat n p (zStar n p) u ≤ Real.exp δ * ((k0 n p : ℝ) * SZ.hpi n (k0 n p) p u) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp]; linarith
    have x2 : (k0 n p : ℝ) * SZ.hpi n (k0 n p) p u ≤ Real.exp δ * (zStar n p * piHat n p (zStar n p) u) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
        Real.log_exp]; linarith
    refine ⟨by simp only [hr]; positivity, by unfold SZ.hrho; positivity, ?_, ?_⟩
    · simp only [hr]; unfold SZ.hrho
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right x1 hm.le
    · simp only [hr]; unfold SZ.hrho
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right x2 hm.le
  have y1 := S.AC_mono hδ0 fun u hu => ⟨(hcmp u hu).2.1.le, (hcmp u hu).1.le, (hcmp u hu).2.2.1⟩
  have y2 := S.AC_mono hδ0 fun u hu => ⟨(hcmp u hu).1.le, (hcmp u hu).2.1.le, (hcmp u hu).2.2.2⟩
  have y3 := (S.AC_bounds S.coef_hat).2.2
  have y4 : 0 < SZ.AC n p r := by
    by_contra h
    have h12 : Real.exp δ * SZ.AC n p r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.mp h)
    linarith
  rw [hsig']
  unfold hsig
  refine ⟨?_, ?_, by positivity⟩
  · rw [mul_div_assoc']; exact div_le_div_of_nonneg_right y1 hD.le
  · rw [mul_div_assoc']; exact div_le_div_of_nonneg_right y2 hD.le

end RG

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

theorem sigHat_ratio (Q : RSeq N P) :
    Tendsto (fun j => sigHat (N j) (P j) (zStar (N j) (P j)) / RG.hsig (N j) (P j)) atTop (𝓝 1) := by
  have hE : Tendsto (fun j => Real.exp (60 / v3L (N j))) atTop (𝓝 1) := by
    have h1 := Q.base.one_div_L.const_mul 60
    rw [mul_zero] at h1
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    rw [Real.exp_zero] at h2
    exact h2.congr fun j => by simp only [Function.comp]; congr 1; ring
  have hE' := hE.inv₀ one_ne_zero
  rw [inv_one] at hE'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hE' hE (fun j => ?_) (fun j => ?_)
  all_goals
    obtain ⟨h1, h2, h3⟩ := (Q.R j).sigHat_close
    have h4 := (Q.R j).hsig_bounds.2.2
  · rw [le_div_iff₀ h4, inv_mul_le_iff₀ (Real.exp_pos _)]; exact h2
  · rw [div_le_iff₀ h4]; exact h1

/-- **Theorem 1.11(c) with the paper's centre and scale**, in both models. -/
theorem chi_discrete_star (Q : RSeq N P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 100)
    (hlo : ∀ᶠ j in atTop, (1 / 500 + c) * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c) * v3L (N j)) (M : V3Model)
    (x : ℝ) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      chiR G ≤ zStar (N j) (P j) + x * sigHat (N j) (P j) (zStar (N j) (P j)))) atTop (𝓝 (stdNormalCDF x)) := by
  have hinv : Tendsto (fun j => 1 / RG.hsig (N j) (P j)) atTop (𝓝 0) := by
    have h1 := Q.inv_sig.const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero (fun j => (one_div_pos.mpr (Q.R j).hsig_bounds.2.2).le) (fun j => ?_) h1
    obtain ⟨h2, -, h3⟩ := (Q.R j).hsig_bounds
    have h4 := (Q.R j).sig_facts.2.2.1
    rw [mul_one_div, div_le_div_iff₀ h3 h4]; linarith
  have hd : Tendsto (fun j => (zStar (N j) (P j) - center 3000 (N j) (P j)
      + x * sigHat (N j) (P j) (zStar (N j) (P j))) / RG.hsig (N j) (P j)) atTop (𝓝 x) := by
    have h1 : Tendsto (fun j => (zStar (N j) (P j) - center 3000 (N j) (P j)) / RG.hsig (N j) (P j)) atTop (𝓝 0) := by
      have h2 := hinv.const_mul 2
      rw [mul_zero] at h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h2
      have h3 := (Q.R j).hsig_bounds.2.2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h3, mul_one_div]
      exact div_le_div_of_nonneg_right (Q.R j).zStar_spec.2.2.2.2.1 h3.le
    have h3 := h1.add (Q.sigHat_ratio.const_mul x)
    rw [zero_add, mul_one] at h3
    exact h3.congr fun j => by ring
  refine (Q.chi_discrete hc hc1 hlo hhi x M hd).congr fun j => ?_
  congr 1; funext G; congr 1; ring

end RSeq

end ChiGnpE2E.Corr
