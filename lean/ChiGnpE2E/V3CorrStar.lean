module

public import ChiGnpE2E.V3CorrHatRoot
public import ChiGnpE2E.V3CorrSparse
import Mathlib.Tactic

/-!
# The Corridor Laws at the Centre `z_n` (`V3CorrStar`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Theorems 1.10, 1.11 and 1.12 of Paper 13 v4 along sequences in the corridor, in both models, with the exact
centre `zStar` (the zero of `E_p[𝔉_z]` at real `z`) and the paper's scales `σ_tot` and `σ̂_n`:
* `star_width`: upper bound (12);
* `star_interior`, `star_cheap`: the normal limits (a) and (b) on the scale `σ_tot`;
* `star_collapse_chi`, `star_collapse_F`: collapse in the window (15), for `χ` and for `𝔉_{z_n}`.
Part (c) is `RSeq.chi_discrete_star`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

/-- Moving the centre by at most `2` does not matter on the scale `σ`. -/
theorem star_shift (Q : RSeq N P) :
    Tendsto (fun j => (zStar (N j) (P j) - center 3000 (N j) (P j)) / RG.sig (N j) (P j)) atTop (𝓝 0) := by
  have h1 := Q.inv_sig.const_mul 2
  rw [mul_zero] at h1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h1
  have h3 := (Q.R j).sig_facts.2.2.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h3, mul_one_div]
  exact div_le_div_of_nonneg_right (Q.R j).zStar_spec.2.2.2.2.1 h3.le

/-- Normal limits at `z_n` on the scale `σ_tot`, in both models. -/
theorem star_normal (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop)
    (hF : ∀ K : ℕ → ℕ, CSeq N K P → ∀ y : ℝ, Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
        F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))
          ≤ y * SZ.AA (N j) (K j) (P j))) atTop (𝓝 (stdNormalCDF y))) (M : V3Model) (x : ℝ) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      chiR G ≤ zStar (N j) (P j) + x * v3TwoLayerSigma (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  have hd : Tendsto (fun j => (zStar (N j) (P j) - center 3000 (N j) (P j)
      + x * v3TwoLayerSigma (N j) (P j)) / RG.sig (N j) (P j)) atTop (𝓝 x) := by
    have h := Q.star_shift.add (Q.shift_tot hH x)
    rw [zero_add] at h
    exact h.congr fun j => by ring
  have h := Q.both_laws (x := x) (c := stdNormalCDF x) (fun d hd' => by
    have h1 := Q.chi_shift (Ψ := stdNormalCDF) (x := x) continuous_stdNormalCDF.continuousAt hd'
      fun K QK y _ => hF K QK y
    rwa [show 1 - stdNormalCDF (-x) = stdNormalCDF x by linarith [stdNormalCDF_symm x]] at h1) M hd
  refine h.congr fun j => ?_
  congr 1; funext G; congr 1; ring

/-- A phase that converges to an interior point is eventually in a compact part of `(0, 1)`. -/
theorem phase_ev (Q : RSeq N P) {x₀ : ℝ}
    (h : Tendsto (fun j => Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) / v3L (N j)) atTop (𝓝 x₀))
    {a b : ℝ} (ha : a < x₀) (hb : x₀ < b) :
    (∀ᶠ j in atTop, a * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j)))) ∧
      ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ b * v3L (N j) := by
  constructor
  · filter_upwards [h.eventually (Ioi_mem_nhds ha)] with j hj
    have hj' : a < Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) / v3L (N j) := hj
    rw [lt_div_iff₀ (Q.R j).sz_k0.L_pos] at hj'; exact hj'.le
  · filter_upwards [h.eventually (Iio_mem_nhds hb)] with j hj
    have hj' : Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) / v3L (N j) < b := hj
    rw [div_lt_iff₀ (Q.R j).sz_k0.L_pos] at hj'; exact hj'.le

/-- **Theorem 1.11(a) in the corridor.** -/
theorem star_interior (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {x₀ : ℝ} (h0 : 0 < x₀)
    (h1 : x₀ < 1)
    (h : Tendsto (fun j => Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) / v3L (N j)) atTop (𝓝 x₀))
    (M : V3Model) (x : ℝ) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      chiR G ≤ zStar (N j) (P j) + x * v3TwoLayerSigma (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  set c := min x₀ (1 - x₀) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; have := lt_min h0 (sub_pos.mpr h1); positivity
  have m1 := min_le_left x₀ (1 - x₀)
  have m2 := min_le_right x₀ (1 - x₀)
  obtain ⟨a1, a2⟩ := Q.phase_ev h (a := c) (b := 1 - c) (by linarith) (by linarith)
  exact Q.star_normal hH (fun K QK y => QK.clt_interior hH hc0 a1 a2 y) M x

/-- **Theorem 1.11(b) in the corridor.** -/
theorem star_cheap (Q : RSeq N P)
    (h14 : Tendsto (fun j => 2 * v3H (P j) - Real.log (v3L (N j)) - Real.log (v3H (P j)) / 2) atTop atTop)
    (M : V3Model) (x : ℝ) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      chiR G ≤ zStar (N j) (P j) + x * v3TwoLayerSigma (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  have hH := Q.H_of_14 h14
  have hP : Tendsto (fun j => Pcirc (N j) (P j)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h14).const_mul 4
    rw [mul_zero] at h1
    refine squeeze_zero (fun j => ?_) (fun j => (Q.R j).sz_k0.Pcirc_le) h1
    have S := (Q.R j).sz_k0
    have := S.T_pos; have := S.n_pos
    unfold Pcirc; positivity
  exact Q.star_normal hH (fun K QK y => QK.clt_cheap hH hP y) M x

/-- **Theorem 1.10, upper bound (12), in the corridor.** -/
theorem star_width (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {ε : ℝ} (hε : 0 < ε)
    (M : V3Model) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) < |chiR G - zStar (N j) (P j)|)) atTop (𝓝 0) := by
  have h := Q.width_upper hH (show 0 < ε / 2 by positivity) M
  refine squeeze_zero' (Eventually.of_forall fun j =>
    v3Prob_nonneg M (Q.R j).hp0.le (Q.R j).hp1.le _) ?_ h
  filter_upwards [Q.lin_ev (κ := fun _ => 0) tendsto_const_nhds (show 0 < ε / 2 by positivity)] with j hj
  have S := (Q.R j).sz_k0
  have hL := S.L_pos
  have hH0 := S.H_pos
  have hll := S.logL_ge
  have hz := (Q.R j).zStar_spec.2.2.2.2.1
  refine v3Prob_mono M (Q.R j).hp0.le (Q.R j).hp1.le fun G hG => ?_
  set x := Real.exp ((varpi (N j) (P j) + ε / 2) * v3L (N j)) with hx
  have h1 : x + 2 ≤ Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) := by
    have e : Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) = Real.exp (ε / 2 * v3L (N j)) * x := by
      rw [hx, ← Real.exp_add]; congr 1; ring
    have h2 : 3 ≤ Real.exp (ε / 2 * v3L (N j)) := by
      have := Real.add_one_le_exp (ε / 2 * v3L (N j)); linarith
    have h3 : 1 ≤ x := by
      refine Real.one_le_exp ?_
      have a1 := S.varpi_wL.2
      have a2 := S.wL_half.1
      have a3 := S.HL
      have a4 := S.logL
      have : 0 ≤ ε / 2 * v3L (N j) := by positivity
      rw [add_mul]; linarith
    rw [e]; nlinarith
  have h4 := abs_sub_abs_le_abs_sub (chiR G - zStar (N j) (P j)) (chiR G - center 3000 (N j) (P j))
  have e2 : chiR G - zStar (N j) (P j) - (chiR G - center 3000 (N j) (P j))
      = -(zStar (N j) (P j) - center 3000 (N j) (P j)) := by ring
  rw [e2, abs_neg] at h4
  linarith

/-- `σ_tot → ∞` and bounds against `σ`. -/
theorem tot_ev (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) (C : ℝ) :
    ∀ᶠ j in atTop, RG.sig (N j) (P j) / 2 ≤ v3TwoLayerSigma (N j) (P j) ∧
      v3TwoLayerSigma (N j) (P j) ≤ 2 * RG.sig (N j) (P j) ∧ C ≤ v3TwoLayerSigma (N j) (P j) := by
  have h1 := Q.sigma_tot hH
  have h2 := Q.inv_sig.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (2 * |C| + 1) by positivity))
  filter_upwards [h1.eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)),
    h2] with j ⟨a1, a2⟩ a3
  have hs := (Q.R j).sig_facts.2.2.1
  rw [lt_div_iff₀ hs] at a1
  rw [div_lt_iff₀ hs] at a2
  have a3' : 1 / RG.sig (N j) (P j) < 1 / (2 * |C| + 1) := a3
  rw [one_div_lt_one_div hs (by positivity)] at a3'
  refine ⟨by linarith, a2.le, ?_⟩
  linarith [le_abs_self C]

/-- **Theorem 1.12(a) for `χ`**, in both models, from collapse of `𝔉` along all `K`. -/
theorem star_collapse_chi (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop)
    (hcol : ∀ K : ℕ → ℕ, CSeq N K P → ∀ η : ℝ, 0 < η → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * SZ.AA (N j) (K j) (P j)
        < |F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))|)) atTop (𝓝 0))
    (M : V3Model) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      η * v3TwoLayerSigma (N j) (P j) < |chiR G - zStar (N j) (P j)|)) atTop (𝓝 0) := by
  -- the product model, for every tolerance
  have hp : ∀ η : ℝ, 0 < η → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * v3TwoLayerSigma (N j) (P j) < |chiR G - zStar (N j) (P j)|)) atTop (𝓝 0) := by
    intro η hη
    refine squeeze_zero' (Eventually.of_forall fun j => gnpProb_nonneg (Q.R j).hp0.le (Q.R j).hp1.le _) ?_
      (Q.chi_collapse_of hcol (show 0 < η / 4 by positivity))
    filter_upwards [Q.tot_ev hH (8 / η)] with j ⟨a1, a2, a3⟩
    refine gnpProb_mono (Q.R j).hp0.le (Q.R j).hp1.le fun G hG => ?_
    have hz := (Q.R j).zStar_spec.2.2.2.2.1
    rw [div_le_iff₀ hη] at a3
    have h4 := abs_sub_abs_le_abs_sub (chiR G - zStar (N j) (P j)) (chiR G - center 3000 (N j) (P j))
    have e2 : chiR G - zStar (N j) (P j) - (chiR G - center 3000 (N j) (P j))
        = -(zStar (N j) (P j) - center 3000 (N j) (P j)) := by ring
    rw [e2, abs_neg] at h4
    have h5 := mul_le_mul_of_nonneg_left a1 hη.le
    linarith
  cases M with
  | gnp => exact hp η hη
  | gnm =>
    have h1 := ((hp (η / 2) (by positivity)).const_mul 2).add (Q.inv_logL 14)
    simp only [mul_zero, add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun j => gnmProb_nonneg _ _ _) ?_ h1
    filter_upwards [Q.tot_ev hH 1, Q.tL_sig.eventually (Iio_mem_nhds (show (0 : ℝ) < η / 4 by positivity))]
      with j ⟨a1, a2, a3⟩ a4
    refine (Q.R j).sz_k0.chi_dev_gnm ?_
    have hs := (Q.R j).sig_facts.2.2.1
    have a4' : (tL (N j) : ℝ) / RG.sig (N j) (P j) < η / 4 := a4
    rw [div_lt_iff₀ hs] at a4'
    have h5 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ η / 2 by positivity)
    linarith

/-- **Theorem 1.12(a) for `𝔉_{z_n}`**, in both models, with the product mean. -/
theorem star_collapse_F (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop)
    (hcol : ∀ K : ℕ → ℕ, CSeq N K P → ∀ η : ℝ, 0 < η → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * SZ.AA (N j) (K j) (P j)
        < |F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))|)) atTop (𝓝 0))
    (M : V3Model) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      η * (v3D (N j) (P j) * v3TwoLayerSigma (N j) (P j)) < |FpR (N j) (P j) (zStar (N j) (P j)) G
        - gnpExp (N j) (P j) (FpR (N j) (P j) (zStar (N j) (P j)))|)) atTop (𝓝 0) := by
  set A : ℕ → ℝ := fun j => SZ.AA (N j) (RG.k0 (N j) (P j)) (P j) with hA
  set m : ℕ → ℝ := fun j => gnpExp (N j) (P j) (F (N j) (RG.k0 (N j) (P j)) (P j)) with hm
  -- reduction to the integer below the centre
  have hred : ∀ᶠ j in atTop, ∀ G : SimpleGraph (Fin (N j)),
      η * (v3D (N j) (P j) * v3TwoLayerSigma (N j) (P j)) < |FpR (N j) (P j) (zStar (N j) (P j)) G
        - gnpExp (N j) (P j) (FpR (N j) (P j) (zStar (N j) (P j)))| →
      η / 4 * A j < |F (N j) (RG.k0 (N j) (P j)) (P j) G - m j| := by
    filter_upwards [Q.tot_ev hH (32 / η * 2)] with j ⟨a1, a2, a3⟩ G hG
    have R := Q.R j
    have S := R.sz_k0
    obtain ⟨d1, d2, d3, -, -⟩ := R.sig_facts
    have h1 := R.FpR_centre G
    have h2 := S.gnpExp_slope (f := FpR (N j) (P j) (zStar (N j) (P j))) (g := F (N j) (RG.k0 (N j) (P j)) (P j))
      (D := 0) (ε := 4 * v3D (N j) (P j)) fun G => by rw [sub_zero]; exact R.FpR_centre G
    rw [sub_zero] at h2
    obtain ⟨b1, b2⟩ := abs_le.mp h1
    obtain ⟨b3, b4⟩ := abs_le.mp h2
    have h3 : A j = RG.sig (N j) (P j) * v3D (N j) (P j) := d2
    have h4 : η / 2 * A j ≤ η * (v3D (N j) (P j) * v3TwoLayerSigma (N j) (P j)) := by
      rw [h3]
      have := mul_le_mul_of_nonneg_left a1 (mul_pos hη d1).le
      linarith
    have h5 : 8 * v3D (N j) (P j) ≤ η / 4 * A j := by
      rw [h3]
      have h6 : 32 / η * 2 ≤ 2 * RG.sig (N j) (P j) := a3.trans a2
      have h7 : 64 ≤ η * (2 * RG.sig (N j) (P j)) := by
        have := mul_le_mul_of_nonneg_left h6 hη.le
        have e : η * (32 / η * 2) = 64 := by field_simp; norm_num
        linarith
      nlinarith
    rcases lt_abs.mp hG with h | h
    · refine lt_abs.mpr (Or.inl ?_); simp only [hm]; linarith
    · refine lt_abs.mpr (Or.inr ?_); simp only [hm]; linarith
  have hp : ∀ η : ℝ, 0 < η → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * A j < |F (N j) (RG.k0 (N j) (P j)) (P j) G - m j|)) atTop (𝓝 0) :=
    fun η hη => hcol _ Q.base η hη
  cases M with
  | gnp =>
    refine squeeze_zero' (Eventually.of_forall fun j => gnpProb_nonneg (Q.R j).hp0.le (Q.R j).hp1.le _) ?_
      (hp (η / 4) (by positivity))
    filter_upwards [hred] with j hj
    exact gnpProb_mono (Q.R j).hp0.le (Q.R j).hp1.le hj
  | gnm =>
    -- the error of Lemma 16.7
    set ω : ℕ → ℝ := fun j => (Real.exp (1 / 500 * v3L (N j)) * v3L (N j) ^ 10 + 1) / (η / 16 * A j)
      + 3 / Real.log (v3L (N j)) with hω
    have hω0 : Tendsto ω atTop (𝓝 0) := by
      have h1 := (Q.base.div_AA (f := fun j => Real.exp (1 / 500 * v3L (N j)) * v3L (N j) ^ 10 + 1)
        (fun j => by have := (Q.R j).sz_k0.L_pos; positivity) (fun j => by
          have S := (Q.R j).sz_k0
          have hL := S.L_pos
          have h2 := S.Lpow (i := 10) (by norm_num)
          have h3 : (1 : ℝ) ≤ Real.exp (1 / 5 * v3L (N j)) := Real.one_le_exp (by positivity)
          have h4 : (2 : ℝ) ≤ Real.exp (1 / 100 * v3L (N j)) := by
            have := Real.add_one_le_exp (1 / 100 * v3L (N j)); have := S.hL; linarith
          calc _ ≤ Real.exp (1 / 500 * v3L (N j)) * Real.exp (v3L (N j) / 10 ^ 20) + Real.exp (1 / 5 * v3L (N j)) := by
                gcongr
            _ ≤ Real.exp (1 / 5 * v3L (N j)) + Real.exp (1 / 5 * v3L (N j)) := by
                rw [← Real.exp_add]; gcongr; linarith
            _ ≤ Real.exp (1 / 100 * v3L (N j)) * Real.exp (1 / 5 * v3L (N j)) := by
                have := Real.exp_pos (1 / 5 * v3L (N j)); nlinarith
            _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))).const_mul (16 / η)
      rw [mul_zero] at h1
      have h2 := h1.add (Q.inv_logL 3)
      rw [add_zero] at h2
      refine h2.congr fun j => ?_
      have := (Q.R j).sz_k0.AA_pos
      simp only [hω, hA]; field_simp
    have h1 := ((hp (η / 8) (by positivity)).const_mul 2).add (hω0.const_mul 2)
    simp only [mul_zero, add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun j => gnmProb_nonneg _ _ _) ?_ h1
    filter_upwards [hred] with j hj
    have R := Q.R j
    have S := R.sz_k0
    have hAj : 0 < A j := S.AA_pos
    have hp0 := R.hp0.le
    have hp1 := R.hp1.le
    have hQ : ∀ u ≤ v3ACut (N j) (P j), (Qfit (N j) (N j - v3ACut (N j) (P j) * m0 (N j) (P j)) u)⁻¹
        ≤ Real.exp (1 / 500 * v3L (N j)) := fun u hu => (S.Qinv_le hu).2.trans (Real.exp_le_exp.mpr (by linarith))
    have hmm : v3EdgeCount (N j) (P j) ≤ (N j).choose 2 := by
      have h3 : (v3EdgeCount (N j) (P j) : ℝ) ≤ P j * ((N j).choose 2 : ℝ) :=
        Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg _))
      have h4 : P j * ((N j).choose 2 : ℝ) ≤ ((N j).choose 2 : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hp1
      exact_mod_cast h3.trans h4
    have ht : 0 < η / 16 * A j := by positivity
    have u1 := (S.F_gnm hQ ht (m j + 3 * (η / 16 * A j))).1
    have u2 := (S.F_gnm hQ ht (m j - 4 * (η / 16 * A j))).2
    change gnmProb _ _ _ ≤ _
    have h3 : gnmProb (N j) (v3EdgeCount (N j) (P j)) (fun G =>
        η * (v3D (N j) (P j) * v3TwoLayerSigma (N j) (P j)) < |FpR (N j) (P j) (zStar (N j) (P j)) G
          - gnpExp (N j) (P j) (FpR (N j) (P j) (zStar (N j) (P j)))|)
        ≤ gnmProb (N j) (v3EdgeCount (N j) (P j)) (fun G => m j + 3 * (η / 16 * A j) + η / 16 * A j
            ≤ F (N j) (RG.k0 (N j) (P j)) (P j) G)
          + gnmProb (N j) (v3EdgeCount (N j) (P j)) (fun G => ¬ m j - 4 * (η / 16 * A j)
            ≤ F (N j) (RG.k0 (N j) (P j)) (P j) G) := by
      refine le_trans (gnmProb_mono _ _ fun G hG => ?_) (gnmProb_union_le (N j) _ _ _)
      rcases lt_abs.mp (hj G hG) with h | h
      · left; linarith
      · right; rw [not_le]; linarith
    rw [gnmProb_compl hmm] at h3
    have h4 : gnpProb (N j) (P j) (fun G => m j + 3 * (η / 16 * A j) ≤ F (N j) (RG.k0 (N j) (P j)) (P j) G)
        ≤ gnpProb (N j) (P j) (fun G => η / 8 * A j < |F (N j) (RG.k0 (N j) (P j)) (P j) G - m j|) := by
      refine gnpProb_mono hp0 hp1 fun G hG => lt_abs.mpr (Or.inl ?_); linarith
    have h5 : 1 - gnpProb (N j) (P j) (fun G => m j - 4 * (η / 16 * A j) + η / 16 * A j
          ≤ F (N j) (RG.k0 (N j) (P j)) (P j) G)
        ≤ gnpProb (N j) (P j) (fun G => η / 8 * A j < |F (N j) (RG.k0 (N j) (P j)) (P j) G - m j|) := by
      rw [← gnpProb_compl]
      refine gnpProb_mono hp0 hp1 fun G hG => lt_abs.mpr (Or.inr ?_)
      linarith [not_le.mp hG]
    simp only [hω]
    linarith

end RSeq

end ChiGnpE2E.Corr
