module

public import ChiGnpE2E.V3CorrLoc
public import ChiGnpE2E.V3CorrDelete
import Mathlib.Tactic

/-!
# Anti-Concentration of the Chromatic Number in the Corridor (`V3CorrWidth`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The lower bound of Theorem 1.10 of Paper 13 v4 for `G(n, p)` with `6 ≤ H ≤ C log L`: no interval of length
`n^{ϖ - ε}` has probability bounded away from `0`, uniformly in `n`, `p` and the interval (`chi_width`).
Here `ϖ = max(x, 1 - x) / 2` with `μ_{α₊} = n^x`; this agrees with (10) up to `o(1)` in this range of `p`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- `𝔉` over several steps, for every graph. -/
theorem F_steps {a b : ℕ} (hab : a ≤ b) (h : ∀ k, a ≤ k → k ≤ b → SZ n k p) (G : SimpleGraph (Fin n)) :
    F n b p G ≤ F n a p G + ((b : ℝ) - a) * (2 * v3D n p) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h1 := ih fun k h1 h2 => h k h1 (by omega)
    have S := h b hb (by omega)
    have h2 := (abs_le.mp (S.F_slope (h (b + 1) (by omega) le_rfl) G)).2
    have h3 := S.slope_err
    have hD := S.D_bounds.1
    have h4 : 11 / v3L n * v3D n p ≤ 1 * v3D n p := by
      have := S.hL
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_le_one (by linarith)]; linarith
    push_cast
    linarith

/-- Below the band `χ ≤ k` is unlikely. -/
theorem chi_low (S : SZ n k p) (h : v3S0 n p + 2000 * Real.log (v3L n) / v3L n ≤ (n : ℝ) / k) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) ≤ 4 / Real.log (v3L n) := by
  have hp0 := S.hp0.le
  have hp1 := S.hp1.le
  have hk := S.k_pos
  have hll := S.logL_ge
  have hs := S.s0_pos
  have hL := S.L_pos
  have hnk : (k : ℝ) ≤ n := S.k_bounds.2.2
  have hst := (abs_le.mp S.S_stirling).2
  have hbb := S.band_beats (y := (n : ℝ) / k - v3S0 n p) (by linarith)
  have hT4 := S.T_le_k
  have hy : v3S0 n p ≤ (n : ℝ) / k := by
    have : 0 ≤ 2000 * Real.log (v3L n) / v3L n := by positivity
    linarith
  have h5 : Real.log k ≤ v3S0 n p / (2 * v3H p) := by
    rw [← S.log_ns0]
    refine Real.log_le_log hk ?_
    rw [le_div_iff₀ hs]; rw [le_div_iff₀ hk] at hy; linarith
  have h6 : ((n : ℝ) - k) * (Real.log k - (n : ℝ) / k / (2 * v3H p))
      ≤ -(((n : ℝ) - k) * (((n : ℝ) / k - v3S0 n p) / (2 * v3H p))) := by
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [sub_div]; linarith
  have hW : Real.log (wt n k p ∅) ≤ -(890 * (k * Real.log (v3L n))) := by linarith
  -- `L^12 ≤ k`
  have hT : v3L n ^ 12 ≤ k * Real.log (v3L n) := by
    have h7 : v3L n ^ 12 ≤ k := by
      have h8 := S.k_bounds.1
      refine le_trans ?_ h8
      rw [le_div_iff₀ (by positivity)]
      have h9 : v3S0 n p ≤ v3L n ^ 3 := by
        have := S.a_le_cube; have := S.aCut_loc.1; have := S.hH; linarith
      calc v3L n ^ 12 * (2 * v3S0 n p) ≤ v3L n ^ 12 * (v3L n * v3L n ^ 3) := by
            gcongr; linarith [S.hL]
        _ = v3L n ^ 16 := by ring
        _ ≤ Real.exp (v3L n / 10 ^ 20) := S.Lpow (by norm_num)
        _ ≤ Real.exp (v3L n) := Real.exp_le_exp.mpr (by linarith)
        _ = n := S.exp_L
    nlinarith
  have hm := gnpExp_markov (n := n) hp0 hp1 (t := 800 * (k * Real.log (v3L n))) (by positivity)
    (fun G => F n k p G - Real.log (wt n k p ∅)) (fun G => by linarith [F_ge n k p G])
  have hmean : gnpExp n p (fun G => F n k p G - Real.log (wt n k p ∅)) ≤ 480 * k := by
    have e : gnpExp n p (fun G => F n k p G - Real.log (wt n k p ∅))
        = gnpExp n p (F n k p) - Real.log (wt n k p ∅) := by
      have := gnpExp_add (n := n) p (F n k p) (fun _ => -Real.log (wt n k p ∅))
      rw [gnpExp_const] at this
      rw [sub_eq_add_neg, ← this]; rfl
    rw [e]; linarith [S.mean_bounds.2]
  have h7 : gnpProb n p (fun G => ¬ F n k p G < -v3L n ^ 12) ≤ 1 / Real.log (v3L n) := by
    refine (gnpProb_mono hp0 hp1 fun G hG => ?_).trans (hm.trans ?_)
    · have h8 := not_lt.mp hG
      have h9 : 0 < (k : ℝ) * Real.log (v3L n) := by positivity
      linarith
    · rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [mul_pos hk (show 0 < Real.log (v3L n) by linarith)]
  have h8 := S.chi_prob_le
  rw [gnpProb_compl] at h7
  have e : 4 / Real.log (v3L n) = 3 / Real.log (v3L n) + 1 / Real.log (v3L n) := by ring
  linarith

/-- Above the band `χ ≤ k` is likely. -/
theorem chi_high (S : SZ n k p) (h : (n : ℝ) / k ≤ v3S0 n p - 2000 * Real.log (v3L n) / v3L n) :
    gnpProb n p (fun G => ¬ G.chromaticNumber ≤ (k : ℕ∞)) ≤ 5 * Real.exp (-(1 / 1000) * v3L n) := by
  have hk := S.k_pos
  have hs := S.s0_pos
  have hll := S.logL_ge
  have hnk : (k : ℝ) ≤ n := S.k_bounds.2.2
  have hL := S.L_pos
  have h1 := (abs_le.mp S.S_stirling).1
  have h4 := S.band_beats (y := v3S0 n p - (n : ℝ) / k) (by linarith)
  have hy : (n : ℝ) / k ≤ v3S0 n p := by
    have : 0 ≤ 2000 * Real.log (v3L n) / v3L n := by positivity
    linarith
  have h5 : v3S0 n p / (2 * v3H p) ≤ Real.log k := by
    rw [← S.log_ns0]
    refine Real.log_le_log (div_pos S.n_pos hs) ?_
    rw [div_le_iff₀ hs]; rw [div_le_iff₀ hk] at hy; linarith
  have h6 : ((n : ℝ) - k) * ((v3S0 n p - (n : ℝ) / k) / (2 * v3H p))
      ≤ ((n : ℝ) - k) * (Real.log k - (n : ℝ) / k / (2 * v3H p)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [sub_div]; linarith
  have hT : v3L n ^ 12 ≤ k * Real.log (v3L n) := by
    have h7 : v3L n ^ 12 ≤ k := by
      have h8 := S.k_bounds.1
      refine le_trans ?_ h8
      rw [le_div_iff₀ (by positivity)]
      have h9 : v3S0 n p ≤ v3L n ^ 3 := by
        have := S.a_le_cube; have := S.aCut_loc.1; have := S.hH; linarith
      calc v3L n ^ 12 * (2 * v3S0 n p) ≤ v3L n ^ 12 * (v3L n * v3L n ^ 3) := by
            gcongr; linarith [S.hL]
        _ = v3L n ^ 16 := by ring
        _ ≤ Real.exp (v3L n / 10 ^ 20) := S.Lpow (by norm_num)
        _ ≤ Real.exp (v3L n) := Real.exp_le_exp.mpr (by linarith)
        _ = n := S.exp_L
    nlinarith
  refine (gnpProb_mono S.hp0.le S.hp1.le fun G hG => ⟨?_, hG⟩).trans S.lower_event_F
  have := F_ge n k p G
  have : 0 < (k : ℝ) * Real.log (v3L n) := by positivity
  linarith

end SZ

/-- **Theorem 1.10, lower bound, for `G(n, p)` in the corridor.** For all `C, ε, δ > 0` and all `n` large,
uniformly in `p` with `6 ≤ H ≤ C log L` and in `y`, `P(y ≤ χ ≤ y + n^{ϖ - ε}) ≤ δ`. -/
theorem chi_width (C ε δ : ℝ) (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) : ∃ L₀ : ℝ, ∀ (n : ℕ) (p : ℝ),
    L₀ ≤ v3L n → 0 < p → p < 1 → 6 ≤ v3H p → v3H p ≤ C * Real.log (v3L n) → ∀ y : ℝ,
    gnpProb n p (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
      (G.chromaticNumber.toNat : ℝ) ≤ y + Real.exp (SZ.wL n p - ε * v3L n)) ≤ δ := by
  set ε' := min ε (1 / 8) with hε'
  have hε0 : 0 < ε' := lt_min hε (by norm_num)
  have hε1 : ε' ≤ 1 / 8 := min_le_right _ _
  obtain ⟨L₁, h1⟩ := anti_concentration C 3001 (ε' / 2) (δ / 4) hC (by norm_num) (by positivity) (by positivity)
  obtain ⟨L₂, h2⟩ := exists_RG C 3000 hC (by norm_num)
  obtain ⟨L₃, h3⟩ := errors_small (show 0 < δ / 8 by positivity)
  have hexp : ∀ᶠ L : ℝ in atTop, 100 * L ^ 12 ≤ Real.exp (ε' / 2 * L) := by
    have h4 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12
    have h5 : Tendsto (fun x : ℝ => ε' / 2 * x) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
    have h6 := (h4.comp h5).const_mul (100 * (2 / ε') ^ 12)
    rw [mul_zero] at h6
    filter_upwards [h6.eventually (Iic_mem_nhds one_pos)] with L hL
    have hL' : 100 * (2 / ε') ^ 12 * ((ε' / 2 * L) ^ 12 * Real.exp (-(ε' / 2 * L))) ≤ 1 := hL
    rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_one (Real.exp_pos _)] at hL'
    refine le_trans (le_of_eq ?_) hL'
    rw [mul_pow, div_pow, div_pow]; field_simp
  obtain ⟨L₄, h4⟩ := eventually_atTop.mp hexp
  refine ⟨max (max L₁ L₂) (max L₃ L₄), fun n p hL hp0 hp1 hH hHC y => ?_⟩
  have l1 : L₁ ≤ v3L n := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : L₂ ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l3 : L₃ ≤ v3L n := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l4 : L₄ ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have R := h2 n p l2 hp0 hp1 hH hHC
  obtain ⟨e1, e2, -, -⟩ := h3 _ l3
  have hbig := h4 _ l4
  have hL60 := R.hL
  have hL0 : 0 < v3L n := by linarith
  have hl := R.logL_pos
  have hn := R.n_pos
  obtain ⟨s1, s2⟩ := R.s0
  have hbl := R.band_le
  have hl1 : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL0]; linarith [Real.exp_one_lt_d9]
  -- the two ends of the band
  set η := 3000 * Real.log (v3L n) / v3L n with hη
  have hη1 : 2000 * Real.log (v3L n) / v3L n + 1 / v3L n ≤ η := by
    rw [hη, ← add_div]; gcongr; linarith
  have hinv : 0 < 1 / v3L n := by positivity
  have hη0 : 0 < η := by
    have : 0 < 2000 * Real.log (v3L n) / v3L n := by positivity
    linarith
  have hx1 : 0 < v3S0 n p + η := by linarith
  have hx2 : 0 < v3S0 n p - η := by linarith
  set u := (n : ℝ) / (v3S0 n p + η) with hu
  set z := (n : ℝ) / (v3S0 n p - η) with hz
  have hu0 : 0 < u := div_pos hn hx1
  have hz0 : 0 < z := div_pos hn hx2
  have eu : (n : ℝ) / u = v3S0 n p + η := by rw [hu]; field_simp
  have ez : (n : ℝ) / z = v3S0 n p - η := by rw [hz]; field_simp
  have hbu : |(n : ℝ) / u - v3S0 n p| ≤ η := by rw [eu, add_sub_cancel_left, abs_of_pos hη0]
  have hbz : |(n : ℝ) / z - v3S0 n p| ≤ η := by rw [ez, sub_sub_cancel_left, abs_neg, abs_of_pos hη0]
  have huz : u ≤ z := by rw [hu, hz]; exact div_le_div_of_nonneg_left hn.le hx2 (by linarith)
  have fu := Nat.floor_le hu0.le
  have fu' := Nat.lt_floor_add_one u
  have fz := Nat.floor_le hz0.le
  have fz' := Nat.lt_floor_add_one z
  set ka := ⌊u⌋₊
  set kb := ⌊z⌋₊
  obtain ⟨a1, A1⟩ := R.sz_next hu0 hbu (k := ka) (by linarith) (by linarith)
  obtain ⟨b1, B1⟩ := R.sz_next hz0 hbz (k := kb) (by linarith) (by linarith)
  have hka := A1.chi_low (by have := (abs_le.mp a1).1; rw [eu] at this; linarith)
  have hkb := B1.chi_high (by have := (abs_le.mp b1).2; rw [ez] at this; linarith)
  have hsz : ∀ k, ka ≤ k → k ≤ kb → SZ n k p := fun k h5 h6 =>
    R.sz_between hu0 huz hbu hbz h5 (by omega)
  -- the test values
  set w := Real.exp (SZ.wL n p - ε * v3L n) with hw
  set a := max (⌈y⌉₊ - 1) ka with ha
  set b := min ⌊y + w⌋₊ kb with hb
  have hmain : gnpProb n p (fun G => ¬ G.chromaticNumber ≤ (a : ℕ∞) ∧ G.chromaticNumber ≤ (b : ℕ∞))
      ≤ δ / 2 := by
    by_cases hab : b ≤ a
    · refine le_trans (gnpProb_mono (E₂ := fun _ => False) hp0.le hp1.le fun G hG => ?_)
        (by simp [gnpProb]; positivity)
      exact hG.1 (hG.2.trans (by exact_mod_cast hab))
    push Not at hab
    have hb1 : 1 ≤ ⌊y + w⌋₊ := by have := min_le_left ⌊y + w⌋₊ kb; omega
    have hyw : 0 ≤ y + w := by
      by_contra h5
      rw [Nat.floor_of_nonpos (not_le.mp h5).le] at hb1; omega
    have hba : (b : ℝ) - a ≤ w + 1 := by
      have h5 : (b : ℝ) ≤ y + w := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hyw)
      have h6 : y - 1 ≤ a := by
        have h7 := Nat.le_ceil y
        have h8 : (⌈y⌉₊ : ℝ) ≤ a + 1 := by
          have : ⌈y⌉₊ ≤ a + 1 := by have := le_max_left (⌈y⌉₊ - 1) ka; omega
          exact_mod_cast this
        linarith
      linarith
    have hka_a : ka ≤ a := le_max_right _ _
    have hb_kb : b ≤ kb := min_le_right _ _
    have Sa := hsz a hka_a (by omega)
    have Sb := hsz b (by omega) hb_kb
    have hD := Sa.D_bounds
    have hreg : Reg L₁ C 3001 n a p := by
      refine ⟨l1, hp0, hp1, hH, hHC, Sa.hk, ?_⟩
      have hk0 := A1.k_pos
      have hkk := Sa.k_pos
      have g1 : (n : ℝ) / a ≤ n / ka := by gcongr
      have g2 : (n : ℝ) / z ≤ n / a := by
        have : (a : ℝ) ≤ z := le_trans (by exact_mod_cast (show a ≤ kb by omega)) fz
        gcongr
      have g3 := (abs_le.mp a1).2
      rw [eu] at g3
      rw [ez] at g2
      have g4 : 3001 * Real.log (v3L n) / v3L n = η + Real.log (v3L n) / v3L n := by rw [hη]; ring
      have g5 : 1 / v3L n ≤ Real.log (v3L n) / v3L n := by gcongr
      rw [g4, abs_le]; constructor <;> linarith
    -- the window for `𝔉_a`
    have hwL : v3L n / 4 ≤ SZ.wL n p := by
      unfold SZ.wL
      have h5 := le_max_left (Real.log (v3Mu n p (v3ACut n p))) (v3L n - Real.log (v3Mu n p (v3ACut n p)))
      have h6 := le_max_right (Real.log (v3Mu n p (v3ACut n p))) (v3L n - Real.log (v3Mu n p (v3ACut n p)))
      linarith
    set E := Real.exp (SZ.wL n p - ε' / 2 * v3L n) with hE
    have hE1 : 100 * v3L n ^ 12 ≤ E := by
      refine hbig.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hE2 : 100 * v3L n ^ 12 * w ≤ E := by
      calc _ ≤ Real.exp (ε' / 2 * v3L n) * w := by gcongr
        _ ≤ E := by
          rw [hw, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : ε' * v3L n ≤ ε * v3L n := mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le
          linarith
    have hL612 : v3L n ^ 6 ≤ v3L n ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hw0 : 0 < w := Real.exp_pos _
    have hlen : 2 * v3L n ^ 12 + ((b : ℝ) - a) * (2 * v3D n p) ≤ E := by
      have hD0 : 0 ≤ 2 * v3D n p := by linarith [hD.1]
      have h5 : ((b : ℝ) - a) * (2 * v3D n p) ≤ (w + 1) * (2 * v3L n ^ 12) := by
        have h6 : 2 * v3D n p ≤ 2 * v3L n ^ 12 := by linarith [hD.2]
        exact (mul_le_mul_of_nonneg_right hba hD0).trans (mul_le_mul_of_nonneg_left h6 (by linarith))
      have h7 : 0 < v3L n ^ 12 * w := by positivity
      have h8 : 0 < v3L n ^ 12 := by positivity
      linarith
    have hanti := h1 n a p hreg (-v3L n ^ 12 - ((b : ℝ) - a) * (2 * v3D n p))
    have hev := gnpProb_mono (n := n) hp0.le hp1.le
      (E₁ := fun G => ¬ G.chromaticNumber ≤ (a : ℕ∞) ∧ G.chromaticNumber ≤ (b : ℕ∞))
      (E₂ := fun G => (-v3L n ^ 12 - ((b : ℝ) - a) * (2 * v3D n p) ≤ F n a p G ∧
          F n a p G ≤ -v3L n ^ 12 - ((b : ℝ) - a) * (2 * v3D n p) + E) ∨
        ((v3L n ^ 12 ≤ F n a p G ∧ ¬ G.chromaticNumber ≤ (a : ℕ∞)) ∨
          (G.chromaticNumber ≤ (b : ℕ∞) ∧ F n b p G < -v3L n ^ 12))) (fun G hG => by
        by_cases c1 : v3L n ^ 12 ≤ F n a p G
        · exact Or.inr (Or.inl ⟨c1, hG.1⟩)
        by_cases c2 : F n b p G < -v3L n ^ 12
        · exact Or.inr (Or.inr ⟨hG.2, c2⟩)
        push Not at c1 c2
        have c3 := SZ.F_steps hab.le (fun k h5 h6 => hsz k (by omega) (by omega)) G
        exact Or.inl ⟨by linarith, by linarith⟩)
    have h5 := hev.trans (gnpProb_union_le hp0.le hp1.le _ _)
    have h6 := gnpProb_union_le (n := n) hp0.le hp1.le
      (fun G => v3L n ^ 12 ≤ F n a p G ∧ ¬ G.chromaticNumber ≤ (a : ℕ∞))
      (fun G => G.chromaticNumber ≤ (b : ℕ∞) ∧ F n b p G < -v3L n ^ 12)
    have h7 := Sa.lower_event_F
    have h8 := Sb.upper_event_F
    have h9 : 3 / Real.log (v3L n) ≤ 4 / Real.log (v3L n) := by gcongr; norm_num
    linarith
  have hfinal := gnpProb_mono (n := n) hp0.le hp1.le
    (E₁ := fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + w)
    (E₂ := fun G => G.chromaticNumber ≤ (ka : ℕ∞) ∨ (¬ G.chromaticNumber ≤ (kb : ℕ∞) ∨
      (¬ G.chromaticNumber ≤ (a : ℕ∞) ∧ G.chromaticNumber ≤ (b : ℕ∞)))) (fun G hG => by
      have hfin : G.chromaticNumber ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top n) (by simpa using G.colorable_of_fintype.chromaticNumber_le)
      obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hc] at hG ⊢
      rw [ENat.toNat_natCast] at hG
      have g1 : ⌈y⌉₊ ≤ c := Nat.ceil_le.mpr hG.1
      have g2 : c ≤ ⌊y + w⌋₊ := Nat.le_floor hG.2
      simp only [Nat.cast_le]
      by_cases c1 : c ≤ ka
      · exact Or.inl c1
      by_cases c2 : c ≤ kb
      · refine Or.inr (Or.inr ⟨?_, le_min g2 c2⟩)
        rw [ha]; intro h5
        rcases le_max_iff.mp h5 with h6 | h6 <;> omega
      · exact Or.inr (Or.inl c2))
  have h5 := hfinal.trans (gnpProb_union_le hp0.le hp1.le _ _)
  have h6 := gnpProb_union_le (n := n) hp0.le hp1.le (fun G => ¬ G.chromaticNumber ≤ (kb : ℕ∞))
    (fun G => ¬ G.chromaticNumber ≤ (a : ℕ∞) ∧ G.chromaticNumber ≤ (b : ℕ∞))
  linarith

end ChiGnpE2E.Corr
