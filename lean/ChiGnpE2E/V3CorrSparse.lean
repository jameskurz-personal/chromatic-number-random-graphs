module

public import ChiGnpE2E.V3CorrVar
public import ChiGnpE2E.V3Window52
import Mathlib.Tactic

/-!
# Both Sides of the Density Range (`V3CorrSparse`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The corridor results hold whenever `H^100 ≤ log n`, and the two-layer results of v3.1 whenever
`H / log log n → ∞`. These ranges overlap, so no diagonal argument is needed: split at `H^100 = log n`.
* `chi_width_RG`: the lower width bound (11) for `G(n, p)`, uniformly over the corridor `RG`;
* `chi_width_gnm`: the same for `G(n, ⌊pN⌋)`;
* `sigma_varpi`: on the sparse side `σ_tot = n^{ϖ_n + O(log log n / log n)}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: The lower width bound uniformly over `RG` -/

/-- Anti-concentration of `𝔉_k` for all admissible triples. -/
theorem anti_RG (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), L₀ ≤ v3L n → SZ n k p → ∀ y : ℝ,
      gnpProb n p (fun G => y ≤ F n k p G ∧ F n k p G ≤ y + Real.exp (SZ.wL n p - ε * v3L n)) ≤ δ := by
  obtain ⟨c, hc, h⟩ := anti_gnp
  set ε' := min ε (1 / 8) with hε'
  have hε0 : 0 < ε' := lt_min hε (by norm_num)
  have e1 : ∀ᶠ L : ℝ in atTop, 120 * Real.sqrt L ≤ ε' / 2 * L := by
    filter_upwards [eventually_ge_atTop ((240 / ε') ^ 2), eventually_gt_atTop 0] with L h1 h2
    have h3 : 240 / ε' ≤ Real.sqrt L := Real.le_sqrt_of_sq_le h1
    rw [div_le_iff₀ hε0] at h3
    have h4 := Real.mul_self_sqrt h2.le
    have h5 := Real.sqrt_nonneg L
    nlinarith
  have e2 : ∀ᶠ L : ℝ in atTop, L ^ 100 ≤ Real.exp (ε' / 2 / 2 * L) := by
    have h4 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 100
    have h5 : Tendsto (fun x : ℝ => ε' / 2 / 2 * x) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
    have h6 := (h4.comp h5).const_mul ((4 / ε') ^ 100)
    rw [mul_zero] at h6
    filter_upwards [h6.eventually (Iic_mem_nhds one_pos)] with L hL
    have hL' : (4 / ε') ^ 100 * ((ε' / 2 / 2 * L) ^ 100 * Real.exp (-(ε' / 2 / 2 * L))) ≤ 1 := hL
    rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_one (Real.exp_pos _), ← mul_pow] at hL'
    refine le_trans (le_of_eq ?_) hL'
    congr 1; field_simp; norm_num
  obtain ⟨L₁, h1⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨max L₁ ((8 + c) / δ), fun n k p hL S y => ?_⟩
  obtain ⟨g1, g2⟩ := h1 _ ((le_max_left _ _).trans hL)
  have hL0 := S.L_pos
  have hH0 := S.H_pos
  have hsq := Real.mul_self_sqrt hL0.le
  have hs0 := Real.sqrt_nonneg (v3L n)
  have hH : v3H p ≤ Real.sqrt (v3L n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := S.Hpow (i := 2) (by norm_num); have := pow_pos hH0 2; linarith
  have hlog : Real.log (v3L n) ≤ Real.sqrt (v3L n) := by
    have h2 := S.logL
    have h3 := S.L_sqrt
    have h4 := log_le_two_sqrt hL0
    -- `log L = 2 log √L ≤ 2 (√L / 2)`
    have h5 : Real.log (v3L n) = 2 * Real.log (Real.sqrt (v3L n)) := by
      rw [Real.log_sqrt hL0.le]; ring
    have h6 := log_le_two_sqrt (show 0 < Real.sqrt (v3L n) by linarith)
    have h7 : 2 * Real.sqrt (Real.sqrt (v3L n)) ≤ Real.sqrt (v3L n) / 2 := by
      have h8 : (4 : ℝ) ≤ Real.sqrt (Real.sqrt (v3L n)) := Real.le_sqrt_of_sq_le (by linarith)
      have h9 := Real.mul_self_sqrt hs0
      nlinarith
    linarith
  have hE : SZ.Eps n p (ε' / 2) := ⟨by linarith, g2⟩
  have hm := h n k p ε' S hE hε0 (min_le_right _ _) y
  have hfin : (8 + c) / v3L n ≤ δ := by
    have h2 := (le_max_right L₁ ((8 + c) / δ)).trans hL
    rw [div_le_iff₀ hδ] at h2
    rw [div_le_iff₀ hL0]; linarith
  refine le_trans (gnpProb_mono S.hp0.le S.hp1.le fun G hG => ⟨hG.1, hG.2.trans ?_⟩) (hm.trans hfin)
  have : ε' * v3L n ≤ ε * v3L n := mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le
  have h3 := Real.exp_le_exp.mpr (show SZ.wL n p - ε * v3L n ≤ SZ.wL n p - ε' * v3L n by linarith)
  linarith

/-- **Theorem 1.10, lower bound, for `G(n, p)`, uniformly over `RG`**, that is for `6 ≤ H ≤ L^{1/100}`. -/
theorem chi_width_RG (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) : ∃ L₀ : ℝ, ∀ (n : ℕ) (p : ℝ),
    L₀ ≤ v3L n → RG 3000 n p → ∀ y : ℝ,
    gnpProb n p (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
      (G.chromaticNumber.toNat : ℝ) ≤ y + Real.exp (SZ.wL n p - ε * v3L n)) ≤ δ := by
  set ε' := min ε (1 / 8) with hε'
  have hε0 : 0 < ε' := lt_min hε (by norm_num)
  have hε1 : ε' ≤ 1 / 8 := min_le_right _ _
  obtain ⟨L₁, h1⟩ := anti_RG (ε' / 2) (δ / 4) (by positivity) (by positivity)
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
  refine ⟨max L₁ (max L₃ L₄), fun n p hL R y => ?_⟩
  have hp0 := R.hp0
  have hp1 := R.hp1
  have l1 : L₁ ≤ v3L n := (le_max_left _ _).trans hL
  have l3 : L₃ ≤ v3L n := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l4 : L₄ ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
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
    have hanti := h1 n a p l1 Sa (-v3L n ^ 12 - ((b : ℝ) - a) * (2 * v3D n p))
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

/-- The lower width bound in both models, for small `ε`. -/
theorem chi_width_small (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) (hδ : 0 < δ) : ∃ L₀ : ℝ, ∀ (n : ℕ) (p : ℝ),
    L₀ ≤ v3L n → RG 3000 n p → ∀ (M : V3Model) (y : ℝ),
    v3Prob M n p (fun G => y ≤ chiR G ∧ chiR G ≤ y + Real.exp ((varpi n p - ε) * v3L n)) ≤ δ := by
  obtain ⟨L₁, h1⟩ := chi_width_RG (ε / 2) (δ / 4) (by positivity) (by positivity)
  have e1 : ∀ᶠ L : ℝ in atTop, 56 / δ ≤ Real.log L := Real.tendsto_log_atTop.eventually_ge_atTop _
  have e2 : ∀ᶠ L : ℝ in atTop, 8 ≤ ε * L := (tendsto_id.const_mul_atTop hε).eventually_ge_atTop _
  obtain ⟨L₂, h2⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨max L₁ (max L₂ 1), fun n p hL R M y => ?_⟩
  have l1 : L₁ ≤ v3L n := (le_max_left _ _).trans hL
  obtain ⟨g1, g2⟩ := h2 _ (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
  have S := R.sz_k0
  have hL0 := S.L_pos
  have hL60 := S.hL
  have hp0 := S.hp0.le
  have hp1 := S.hp1.le
  have hmain := h1 n p l1 R
  have hw := S.varpi_wL.1
  have hle : Real.exp ((varpi n p - ε) * v3L n) ≤ Real.exp (SZ.wL n p - ε / 2 * v3L n) :=
    Real.exp_le_exp.mpr (by nlinarith)
  cases M with
  | gnp =>
    change gnpProb n p _ ≤ δ
    refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ⟨hG.1, hG.2.trans (by linarith)⟩) ((hmain y).trans (by linarith))
  | gnm =>
    change gnmProb n _ _ ≤ δ
    set w := Real.exp ((varpi n p - ε) * v3L n) with hwd
    set W := Real.exp (SZ.wL n p - ε / 2 * v3L n) with hWd
    set t : ℝ := (tL n : ℝ) with ht
    have hw0 : 0 < w := Real.exp_pos _
    have hm : v3EdgeCount n p ≤ n.choose 2 := by
      have h3 : (v3EdgeCount n p : ℝ) ≤ p * (n.choose 2 : ℝ) :=
        Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg _))
      have h4 : p * (n.choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hp1
      exact_mod_cast h3.trans h4
    -- split off the lower tail
    have hsplit : gnmProb n (v3EdgeCount n p) (fun G => y ≤ chiR G ∧ chiR G ≤ y + w)
        ≤ gnmProb n (v3EdgeCount n p) (fun G => chiR G ≤ y + w)
          - gnmProb n (v3EdgeCount n p) (fun G => chiR G ≤ y - 1) := by
      have h3 := v3Prob_add_le V3Model.gnm (n := n) (p := p) hp0 hp1
        (A := fun G => y ≤ chiR G ∧ chiR G ≤ y + w) (B := fun G => chiR G ≤ y - 1)
        (C := fun G => chiR G ≤ y + w) (fun G hG => hG.2) (fun G hG => by linarith)
        (fun G hG hB => by linarith [hG.1])
      change gnmProb n _ _ + gnmProb n _ _ ≤ gnmProb n _ _ at h3
      linarith
    have h3 := (S.chiR_gnm (y + w)).1
    have h4 := (S.chiR_gnm (y - 1)).2
    -- the enlarged interval in `G(n, p)`
    have h5 : gnpProb n p (fun G => chiR G ≤ y + w + t)
        ≤ gnpProb n p (fun G => chiR G ≤ y - 1 - t)
          + gnpProb n p (fun G => y - 1 - t ≤ chiR G ∧ chiR G ≤ y - 1 - t + (w + 2 * t + 1)) := by
      refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ?_) (gnpProb_union_le hp0 hp1 _ _)
      by_cases h6 : chiR G ≤ y - 1 - t
      · exact Or.inl h6
      · exact Or.inr ⟨(not_le.mp h6).le, by linarith⟩
    have hlen : w + 2 * t + 1 ≤ W := by
      have h6 : 4 * w ≤ W := by
        have h7 : (4 : ℝ) ≤ Real.exp (ε / 2 * v3L n) := by
          have := Real.add_one_le_exp (ε / 2 * v3L n); linarith
        calc 4 * w ≤ Real.exp (ε / 2 * v3L n) * w := by gcongr
          _ ≤ W := by rw [hwd, hWd, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have h8 : 8 * v3L n ^ 6 ≤ W := by
        have h9 : (8 : ℝ) ≤ v3L n ^ 6 := by
          calc (8 : ℝ) ≤ v3L n := by linarith
            _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
        calc 8 * v3L n ^ 6 ≤ v3L n ^ 6 * v3L n ^ 6 := by gcongr
          _ ≤ Real.exp (1 / 100 * v3L n) * Real.exp (1 / 100 * v3L n) := by
            have h10 : v3L n ^ 6 ≤ Real.exp (1 / 100 * v3L n) :=
              (S.Lpow (i := 6) (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith))
            exact mul_le_mul h10 h10 (by positivity) (Real.exp_pos _).le
          _ ≤ W := by
            rw [hWd, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have := S.wL_half.1
            have : ε / 2 * v3L n ≤ 1 / 16 * v3L n := mul_le_mul_of_nonneg_right (by linarith) hL0.le
            linarith
      have h10 : t ≤ v3L n ^ 6 := by
        have b1 := (Nat.ceil_lt_add_one (show 0 ≤ v3L n ^ 5 by positivity)).le
        have b3 : 1 ≤ v3L n ^ 5 := one_le_pow₀ (by linarith)
        calc t ≤ v3L n ^ 5 + 1 := b1
          _ ≤ 2 * v3L n ^ 5 := by linarith
          _ ≤ v3L n * v3L n ^ 5 := by gcongr; linarith
          _ = _ := by ring
      have h11 : (1 : ℝ) ≤ v3L n ^ 6 := one_le_pow₀ (by linarith)
      linarith
    have h12 := hmain (y - 1 - t)
    have h13 : gnpProb n p (fun G => y - 1 - t ≤ chiR G ∧ chiR G ≤ y - 1 - t + (w + 2 * t + 1)) ≤ δ / 4 :=
      le_trans (gnpProb_mono hp0 hp1 fun G hG => ⟨hG.1, hG.2.trans (by linarith)⟩) h12
    have h14 : 7 / Real.log (v3L n) ≤ δ / 8 := by
      have hl := S.logL_ge
      rw [div_le_iff₀ hδ] at g1
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith

/-- **Theorem 1.10, lower bound (11) in the corridor, for both models** and with the exponent `ϖ_n` of (10). -/
theorem chi_width_both (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) : ∃ L₀ : ℝ, ∀ (n : ℕ) (p : ℝ),
    L₀ ≤ v3L n → RG 3000 n p → ∀ (M : V3Model) (y : ℝ),
    v3Prob M n p (fun G => y ≤ chiR G ∧ chiR G ≤ y + Real.exp ((varpi n p - ε) * v3L n)) ≤ δ := by
  obtain ⟨L₀, h⟩ := chi_width_small (min ε (1 / 8)) δ (lt_min hε (by norm_num)) (min_le_right _ _) hδ
  refine ⟨L₀, fun n p hL R M y => le_trans (v3Prob_mono M R.hp0.le R.hp1.le fun G hG => ⟨hG.1, hG.2.trans ?_⟩)
    (h n p hL R M y)⟩
  have hL0 := R.sz_k0.L_pos
  have : min ε (1 / 8) * v3L n ≤ ε * v3L n := mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le
  have h3 := Real.exp_le_exp.mpr (show (varpi n p - ε) * v3L n ≤ (varpi n p - min ε (1 / 8)) * v3L n by linarith)
  linarith

/-! ### Part 2: The width on the sparse side -/

/-- `m log²(1 + T/m)` is `min(m, T²/m)` up to logarithmic factors. -/
theorem layer_size {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    min m (T ^ 2 / m) / 4 ≤ m * Real.log (1 + T / m) ^ 2 ∧ m * Real.log (1 + T / m) ^ 2 ≤ T ^ 2 / m := by
  have hy : 0 < T / m := div_pos hT hm
  constructor
  · have h1 := SZ.log_half hy.le
    have h0 : 0 ≤ min (T / m) 1 / 2 := by positivity
    have h2 := pow_le_pow_left₀ h0 h1 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hm.le)
    rw [div_pow, mul_div_assoc', show (2 : ℝ) ^ 2 = 4 by norm_num]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rcases le_total (T / m) 1 with h | h
    · rw [min_eq_left h]
      refine (min_le_right _ _).trans (le_of_eq ?_); field_simp
    · rw [min_eq_right h]; refine (min_le_left _ _).trans (le_of_eq ?_); ring
  · have h1 : Real.log (1 + T / m) ≤ T / m := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + T / m by linarith); linarith
    have h2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2
    refine (mul_le_mul_of_nonneg_left h2 hm.le).trans (le_of_eq ?_); field_simp

/-- The data of the two layers in logarithmic form. -/
structure LayD (L H l X ma mb Ta Tb V : ℝ) : Prop where
  hL : L = Real.exp l
  hl : 100 ≤ l
  hH : 100 * l ≤ H
  hlL : 200 * l ≤ L
  ma0 : 0 < ma
  mb0 : 0 < mb
  Ta0 : 0 < Ta
  Tb0 : 0 < Tb
  hX : ma = Real.exp X
  hXl : -l ≤ X
  hb : |Real.log mb - (X + L)| ≤ 4 * l
  ha' : |Real.log Ta - (L - 2 * H)| ≤ 3 * l
  hb' : |Real.log Tb - (L - 2 * H)| ≤ 3 * l
  hV : 2 * V = max (min X (2 * L - 4 * H - X)) (L - 4 * H - X)

namespace LayD

variable {L H l X ma mb Ta Tb V : ℝ}

theorem sqa (D : LayD L H l X ma mb Ta Tb V) : Ta ^ 2 / ma = Real.exp (2 * Real.log Ta - X) := by
  rw [Real.exp_sub, ← D.hX, two_mul, Real.exp_add, Real.exp_log D.Ta0]; ring

theorem sqb (D : LayD L H l X ma mb Ta Tb V) : Tb ^ 2 / mb = Real.exp (2 * Real.log Tb - Real.log mb) := by
  rw [Real.exp_sub, Real.exp_log D.mb0, two_mul, Real.exp_add, Real.exp_log D.Tb0]; ring

theorem lower (D : LayD L H l X ma mb Ta Tb V) :
    Real.exp (2 * V - 12 * l) ≤ ma * Real.log (1 + Ta / ma) ^ 2 + mb * Real.log (1 + Tb / mb) ^ 2 := by
  have hl := D.hl
  have hH := D.hH
  have hXl := D.hXl
  obtain ⟨m1, m2⟩ := abs_le.mp D.hb
  obtain ⟨la, -⟩ := abs_le.mp D.ha'
  obtain ⟨lb, lb2⟩ := abs_le.mp D.hb'
  have fa1 := (layer_size D.ma0 D.Ta0).1
  have fb1 := (layer_size D.mb0 D.Tb0).1
  have hfa0 : 0 ≤ ma * Real.log (1 + Ta / ma) ^ 2 := mul_nonneg D.ma0.le (sq_nonneg _)
  have hfb0 : 0 ≤ mb * Real.log (1 + Tb / mb) ^ 2 := mul_nonneg D.mb0.le (sq_nonneg _)
  have e4 : (4 : ℝ) ≤ Real.exp l := by have := Real.add_one_le_exp l; linarith
  have hquarter : ∀ z : ℝ, Real.exp (z - l) ≤ Real.exp z / 4 := by
    intro z
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) e4
  have ha' : Real.exp (min X (2 * L - 4 * H - X) - 12 * l) ≤ ma * Real.log (1 + Ta / ma) ^ 2 := by
    refine le_trans ?_ fa1
    have h1 : Real.exp (min X (2 * L - 4 * H - X) - 11 * l) ≤ min ma (Ta ^ 2 / ma) := by
      refine le_min ?_ ?_
      · rw [D.hX]; exact Real.exp_le_exp.mpr (by linarith [min_le_left X (2 * L - 4 * H - X)])
      · rw [D.sqa]; exact Real.exp_le_exp.mpr (by linarith [min_le_right X (2 * L - 4 * H - X)])
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by norm_num))
    refine le_trans (le_of_eq ?_) (hquarter _); congr 1; ring
  have hb' : Real.exp (L - 4 * H - X - 12 * l) ≤ mb * Real.log (1 + Tb / mb) ^ 2 := by
    refine le_trans ?_ fb1
    have h1 : Real.exp (L - 4 * H - X - 11 * l) ≤ min mb (Tb ^ 2 / mb) := by
      refine le_min ?_ ?_
      · rw [← Real.exp_log D.mb0]; exact Real.exp_le_exp.mpr (by linarith)
      · rw [D.sqb]; exact Real.exp_le_exp.mpr (by linarith)
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by norm_num))
    refine le_trans (le_of_eq ?_) (hquarter _); congr 1; ring
  rcases le_total (min X (2 * L - 4 * H - X)) (L - 4 * H - X) with h | h
  · rw [D.hV, max_eq_right h]; linarith
  · rw [D.hV, max_eq_left h]; linarith

theorem upper_a (D : LayD L H l X ma mb Ta Tb V) :
    ma * Real.log (1 + Ta / ma) ^ 2 ≤ Real.exp (X + 10 * l) := by
  have hl := D.hl
  have hL := D.hL
  have hlL := D.hlL
  have hma0 := D.ma0
  have hTa0 := D.Ta0
  have hH := D.hH
  obtain ⟨-, la⟩ := abs_le.mp D.ha'
  have e2 : (2 : ℝ) ≤ Real.exp l := by have := Real.add_one_le_exp l; linarith
  have hTa' : Ta ≤ Real.exp L := by
    rw [← Real.exp_log hTa0]; exact Real.exp_le_exp.mpr (by linarith)
  have hma' : Real.exp (-l) ≤ ma := by rw [D.hX]; exact Real.exp_le_exp.mpr D.hXl
  have hy := div_pos hTa0 hma0
  have h1 : Real.log (1 + Ta / ma) ≤ 2 * L := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    have h2 : Ta / ma ≤ Real.exp (L + l) := by
      rw [div_le_iff₀ hma0]
      calc Ta ≤ Real.exp L := hTa'
        _ = Real.exp (L + l) * Real.exp (-l) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hma' (Real.exp_pos _).le
    have h3 : 1 ≤ Real.exp (L + l) := Real.one_le_exp (by linarith)
    have h4 : 2 * Real.exp (L + l) ≤ Real.exp (2 * L) := by
      calc _ ≤ Real.exp l * Real.exp (L + l) := mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have h5 : 0 ≤ Real.log (1 + Ta / ma) := Real.log_nonneg (by linarith)
  have h6 : Real.log (1 + Ta / ma) ≤ Real.exp (2 * l) := by
    refine h1.trans ?_
    calc 2 * L ≤ Real.exp l * Real.exp l := by rw [← hL]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ ma * Real.exp (2 * l) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h6 2) hma0.le
    _ = Real.exp (X + 4 * l) := by
        rw [D.hX, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem upper (D : LayD L H l X ma mb Ta Tb V) :
    ma * Real.log (1 + Ta / ma) ^ 2 + mb * Real.log (1 + Tb / mb) ^ 2 ≤ Real.exp (V + 20 * l) ^ 2 := by
  have hl := D.hl
  obtain ⟨m1, m2⟩ := abs_le.mp D.hb
  obtain ⟨-, la⟩ := abs_le.mp D.ha'
  obtain ⟨-, lb⟩ := abs_le.mp D.hb'
  have hV := D.hV
  have v1 : min X (2 * L - 4 * H - X) ≤ 2 * V := by rw [hV]; exact le_max_left _ _
  have v2 : L - 4 * H - X ≤ 2 * V := by rw [hV]; exact le_max_right _ _
  have e2 : (2 : ℝ) ≤ Real.exp l := by have := Real.add_one_le_exp l; linarith
  have hb' : mb * Real.log (1 + Tb / mb) ^ 2 ≤ Real.exp (2 * V + 10 * l) := by
    refine (layer_size D.mb0 D.Tb0).2.trans ?_
    rw [D.sqb]; exact Real.exp_le_exp.mpr (by linarith)
  have ha' : ma * Real.log (1 + Ta / ma) ^ 2 ≤ Real.exp (2 * V + 10 * l) := by
    rcases le_total X (2 * L - 4 * H - X) with h | h
    · rw [min_eq_left h] at v1; exact D.upper_a.trans (Real.exp_le_exp.mpr (by linarith))
    · rw [min_eq_right h] at v1
      refine (layer_size D.ma0 D.Ta0).2.trans ?_
      rw [D.sqa]; exact Real.exp_le_exp.mpr (by linarith)
  have h6 : 2 * Real.exp (2 * V + 10 * l) ≤ Real.exp (V + 20 * l) ^ 2 := by
    calc _ ≤ Real.exp l * Real.exp (2 * V + 10 * l) := mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  linarith

end LayD

/-- The two layers in the range of v3.1. -/
theorem layD_of_base {n : ℕ} {p : ℝ} (B : V3Base n p) :
    LayD (v3L n) (v3H p) (Real.log (v3L n)) (Real.log (v3Mu n p (v3ACut n p))) (v3Mu n p (v3ACut n p))
      (v3Mu n p (v3ACut n p - 1)) (v3TProxy n p (v3ACut n p)) (v3TProxy n p (v3ACut n p - 1))
      (varpi n p * v3L n) := by
  have S := B.sizes
  have hL := S.L_pos
  have hLb := S.L_big
  have hH0 : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
  have hl := S.logL_pos
  have hHl := S.logL_le_H
  have hHL := S.H_le
  have hn := S.n_pos
  have hl100 : 100 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL]
    refine le_trans ?_ hLb
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 100 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ 10 ^ 110 := by norm_num
  obtain ⟨-, ⟨a1, -⟩, ⟨b1, b2⟩, -, t1, -⟩ := v3ACut_location_bounds (le_trans (by norm_num) hLb) B.hp0 B.hp1
    hHl (by linarith) B.hL_n
  obtain ⟨-, -, s1, s2, -, -⟩ := v3S0_and_v3D_bounds (le_trans (by norm_num) hLb) B.hp0 B.hp1 hHl (by linarith)
  have hs0 : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) S.s0_lo
  obtain ⟨ta1, ta2⟩ := t1 (v3ACut n p) (by simp)
  obtain ⟨tb1, tb2⟩ := t1 (v3ACut n p - 1) (by simp)
  have hT0 : 0 < v3TwoLayerT n p := by unfold v3TwoLayerT; positivity
  have lH0 : 0 ≤ Real.log (v3H p) := Real.log_nonneg (le_trans (by norm_num) S.H_big)
  have lH1 : Real.log (v3H p) ≤ Real.log (v3L n) := Real.log_le_log hH0 (by linarith)
  have lT : Real.log (v3TwoLayerT n p)
      = v3L n - 2 * v3H p - Real.log (v3L n) - 3 / 2 * Real.log (v3H p) := by
    unfold v3TwoLayerT
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hL.ne' (by positivity), Real.log_rpow hH0]
    change v3L n + -2 * v3H p - (Real.log (v3L n) + 3 / 2 * Real.log (v3H p)) = _
    ring
  have logs : ∀ X : ℝ, 0 < X → Real.exp (-12) * v3TwoLayerT n p ≤ X → X ≤ Real.exp 12 * v3TwoLayerT n p →
      |Real.log X - (v3L n - 2 * v3H p)| ≤ 3 * Real.log (v3L n) := by
    intro X hX h1 h2
    have g1 := Real.log_le_log (by positivity) h1
    have g2 := Real.log_le_log hX h2
    rw [Real.log_mul (Real.exp_pos _).ne' hT0.ne', Real.log_exp] at g1 g2
    rw [abs_le]; constructor <;> linarith
  have hma0 : 0 < v3Mu n p (v3ACut n p) := lt_of_lt_of_le (by positivity) a1
  have hns : 0 < (n : ℝ) / v3S0 n p := by positivity
  have hmb0 : 0 < v3Mu n p (v3ACut n p - 1) := lt_of_lt_of_le (by positivity) b1
  have hTa0 : 0 < v3TProxy n p (v3ACut n p) := lt_of_lt_of_le (by positivity) ta1
  have hTb0 : 0 < v3TProxy n p (v3ACut n p - 1) := lt_of_lt_of_le (by positivity) tb1
  refine ⟨(Real.exp_log hL).symm, hl100, hHl, S.logL_le_L, hma0, hmb0, hTa0, hTb0, (Real.exp_log hma0).symm,
    ?_, ?_, logs _ hTa0 ta1 ta2, logs _ hTb0 tb1 tb2, ?_⟩
  · have h1 := Real.log_le_log (by positivity) a1
    rw [one_div, Real.log_inv] at h1
    have h2 := Real.log_le_sub_one_of_pos hl
    linarith
  · have g1 := Real.log_le_log (by positivity) b1
    have g2 := Real.log_le_log hmb0 b2
    rw [Real.log_mul (by positivity) hma0.ne', Real.log_mul (by norm_num) hns.ne'] at g1 g2
    have h2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
    have h20 : Real.log 20 ≤ 20 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num); linarith
    rw [abs_le]; constructor <;> linarith
  · set X := Real.log (v3Mu n p (v3ACut n p))
    change 2 * (max (min (X / v3L n) (2 - 2 * (2 * v3H p / v3L n) - X / v3L n))
      (1 - 2 * (2 * v3H p / v3L n) - X / v3L n) / 2 * v3L n) = _
    rw [div_mul_eq_mul_div, max_mul_of_nonneg _ _ hL.le, min_mul_of_nonneg _ _ hL.le]
    have e1 : X / v3L n * v3L n = X := div_mul_cancel₀ _ hL.ne'
    have e2 : (2 - 2 * (2 * v3H p / v3L n) - X / v3L n) * v3L n = 2 * v3L n - 4 * v3H p - X := by
      field_simp; ring
    have e3 : (1 - 2 * (2 * v3H p / v3L n) - X / v3L n) * v3L n = v3L n - 4 * v3H p - X := by
      field_simp; ring
    rw [e1, e2, e3]; ring

/-- **`σ_tot = n^{ϖ_n + o(1)}`** in the range of v3.1, with the error `n^{± 20 log log n / log n}`. -/
theorem sigma_varpi {n : ℕ} {p : ℝ} (B : V3Base n p) :
    Real.exp (varpi n p * v3L n - 20 * Real.log (v3L n)) ≤ v3TwoLayerSigma n p ∧
      v3TwoLayerSigma n p ≤ Real.exp (varpi n p * v3L n + 20 * Real.log (v3L n)) := by
  have S := B.sizes
  have D := layD_of_base B
  have hL := S.L_pos
  have hl := D.hl
  have hLb := S.L_big
  have hD1 : 1 ≤ v3D n p := by
    refine le_trans ?_ S.D_lo
    have h1 : 1 ≤ v3H p * v3L n ^ 2 :=
      one_le_mul_of_one_le_of_one_le (le_trans (by norm_num) S.H_big) (one_le_pow₀ (by linarith))
    linarith
  have hD2 : v3D n p ≤ Real.exp (3 * Real.log (v3L n)) := by
    refine S.D_hi.trans ?_
    calc 2 * (v3H p * v3L n ^ 2) ≤ v3L n * v3L n ^ 2 := by
          have := S.H_le; nlinarith [pow_pos hL 2]
      _ = v3L n ^ 3 := by ring
      _ = _ := by
          rw [show (3 : ℝ) * Real.log (v3L n) = ((3 : ℕ) : ℝ) * Real.log (v3L n) by norm_num,
            Real.exp_natCast_mul, Real.exp_log hL]
  have hlow := D.lower
  have hup := D.upper
  set V := varpi n p * v3L n
  set l := Real.log (v3L n)
  unfold v3TwoLayerSigma v3TwoLayerA
  constructor
  · rw [le_div_iff₀ (by linarith)]
    have h1 : Real.exp (V - 6 * l) ≤ Real.sqrt (v3Mu n p (v3ACut n p)
        * Real.log (1 + v3TProxy n p (v3ACut n p) / v3Mu n p (v3ACut n p)) ^ 2
        + v3Mu n p (v3ACut n p - 1) * Real.log (1 + v3TProxy n p (v3ACut n p - 1) / v3Mu n p (v3ACut n p - 1)) ^ 2) := by
      refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hlow)
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    refine le_trans ?_ h1
    calc Real.exp (V - 20 * l) * v3D n p ≤ Real.exp (V - 20 * l) * Real.exp (3 * l) :=
          mul_le_mul_of_nonneg_left hD2 (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  · exact (div_le_self (Real.sqrt_nonneg _) hD1).trans (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, hup⟩)

end ChiGnpE2E.Corr
