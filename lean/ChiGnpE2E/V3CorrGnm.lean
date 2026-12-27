module

public import ChiGnpE2E.V3CorrSprinkle
public import ChiGnpE2E.V3CorrSigma
public import ChiGnpE2E.V3FiberBounds
import Mathlib.Tactic

/-!
# Transfer to `G(n, m)` (`V3CorrGnm`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 16.7 of Paper 13 v4 in the corridor, with `m = ⌊p N⌋`. The two models are compared through the
outer densities `p ∓ 2 log L √(p / N)`.
* `SZ.chi_gnm`: `P_m(χ ≤ k) ≤ P_p(χ ≤ k + L⁵) + 7 / log L` and conversely, for **every** integer `k`;
* `SZ.F_outer`: between the outer densities the mean of `𝔉_k` (sizes, weights and cutoffs frozen at `p`)
  changes by at most `n^κ L^10 + 1`, where `n^κ` bounds the fitting price;
* `SZ.F_gnm`: `P_m(𝔉_k ≥ y + 2t) ≤ P_p(𝔉_k ≥ y) + …` and conversely;
* `RSeq.both_laws`: a limit law for `χ(G(n, p))` that holds for all equivalent thresholds holds in `G(n, m)`
  with the same centre.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: The outer densities -/

/-- Half the distance between the outer densities. -/
noncomputable def gapD (n : ℕ) (p : ℝ) : ℝ := 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ))

/-- `t = ⌈L⁵⌉`, the change of the chromatic number between the two models. -/
noncomputable def tL (n : ℕ) : ℕ := ⌈v3L n ^ 5⌉₊

/-- Splitting a larger density. -/
theorem split_dens {r r' : ℝ} (h : r ≤ r') (h1 : r ≤ 1 / 2) (h1' : r' ≤ 1) :
    1 - r' = (1 - r) * (1 - (r' - r) / (1 - r)) ∧ 0 ≤ (r' - r) / (1 - r) ∧ (r' - r) / (1 - r) ≤ 1 ∧
      (r' - r) / (1 - r) ≤ 2 * (r' - r) := by
  have h2 : 0 < 1 - r := by linarith
  refine ⟨by field_simp; ring, div_nonneg (by linarith) h2.le, ?_, ?_⟩
  · rw [div_le_one h2]; linarith
  · rw [div_le_iff₀ h2]; nlinarith

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- Facts about the outer densities. -/
theorem outer (S : SZ n k p) : 0 ≤ gapD n p ∧ gapD n p ≤ 4 * Real.log (v3L n) / n ∧ gapD n p ≤ v3L n / n ∧
    v3PLo n p = p - gapD n p ∧ v3PHi n p = p + gapD n p ∧ 0 ≤ v3PLo n p ∧ v3PHi n p ≤ 1 ∧
      1 ≤ p * (n.choose 2 : ℝ) := by
  have hL := S.L_pos
  have hL1 := S.hL
  have hn := S.n_pos
  have hp := S.hp0
  have hp2 := S.p_le_half
  have hll := S.logL_ge
  have hl := S.logL
  have hN := (v3_choose_two_bounds S.two_le_n).1
  have hN0 : 0 < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hn3 : v3L n ^ 3 ≤ n := S.Lpow_n (by norm_num)
  have h0 : 0 ≤ gapD n p := by unfold gapD; have := Real.sqrt_nonneg (p / (n.choose 2 : ℝ)); positivity
  have hr : Real.sqrt (p / (n.choose 2 : ℝ)) ≤ 2 / n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN0]
    calc p ≤ 1 := by linarith
      _ = (2 / (n : ℝ)) ^ 2 * ((n : ℝ) ^ 2 / 4) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have h1 : gapD n p ≤ 4 * Real.log (v3L n) / n := by
    unfold gapD
    calc _ ≤ 2 * Real.log (v3L n) * (2 / n) := by gcongr
      _ = _ := by ring
  have h2 : gapD n p ≤ v3L n / n := h1.trans (div_le_div_of_nonneg_right (by linarith) hn.le)
  -- `p ≥ 1 / (2L)`
  have hpL : 1 / (2 * v3L n) ≤ p := by
    have h3 := v3q_le_p_add_sq hp.le hp2
    rw [S.q_eq] at h3
    have h4 : 1 / v3H p ≤ 2 * p := by nlinarith
    have h5 : 1 / v3L n ≤ 1 / v3H p := one_div_le_one_div_of_le S.H_pos (by have := S.HL; linarith [S.H_pos])
    have h6 : 1 / (2 * v3L n) = 1 / v3L n / 2 := by field_simp
    rw [h6]; linarith
  have h3 : v3L n / n ≤ 1 / (2 * v3L n) := by
    rw [div_le_div_iff₀ hn (by positivity)]
    nlinarith [pow_pos hL 2]
  have h4 : v3L n / n ≤ 1 / 4 := by
    rw [div_le_iff₀ hn]; nlinarith [pow_pos hL 2]
  refine ⟨h0, h1, h2, rfl, rfl, ?_, ?_, ?_⟩
  · change 0 ≤ p - gapD n p; linarith
  · change p + gapD n p ≤ 1; linarith
  · calc (1 : ℝ) = 1 / (2 * v3L n) * (2 * v3L n) := by field_simp
      _ ≤ p * (n.choose 2 : ℝ) := by
        refine mul_le_mul hpL (le_trans ?_ hN) (by positivity) hp.le
        have : v3L n ^ 3 * v3L n ^ 3 ≤ (n : ℝ) * n := by gcongr
        nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ v3L n by linarith) (show 2 ≤ 6 by norm_num)]

/-- Powers of `1 - p` at the lower outer density. -/
theorem pow_lo (S : SZ n k p) (B : ℕ) :
    (1 - v3PLo n p) ^ B ≤ (1 - p) ^ B * Real.exp (2 * gapD n p * B) := by
  obtain ⟨h0, -, -, h1, -, -, -, -⟩ := S.outer
  have hp2 := S.p_le_half
  rw [show 2 * gapD n p * (B : ℝ) = B * (2 * gapD n p) by ring, Real.exp_natCast_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by rw [h1]; linarith) ?_ B
  have := Real.add_one_le_exp (2 * gapD n p)
  rw [h1]; nlinarith

/-- Powers of `1 - p` at the upper outer density. -/
theorem pow_hi (S : SZ n k p) (B : ℕ) :
    (1 - p) ^ B * (1 - 2 * gapD n p * B) ≤ (1 - v3PHi n p) ^ B := by
  obtain ⟨h0, -, h2, -, h1, -, h3, -⟩ := S.outer
  have hp2 := S.p_le_half
  have hn := S.n_pos
  have h4 : gapD n p ≤ 1 / 4 := h2.trans (by
    rw [div_le_iff₀ hn]
    have := S.Lpow_n (i := 3) (by norm_num); have := S.hL; nlinarith [pow_pos S.L_pos 2])
  have h5 : 1 - 2 * gapD n p * B ≤ (1 - 2 * gapD n p) ^ B := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * gapD n p) by linarith) B
    calc _ = 1 + (B : ℝ) * -(2 * gapD n p) := by ring
      _ ≤ _ := this
      _ = _ := by ring_nf
  calc _ ≤ (1 - p) ^ B * (1 - 2 * gapD n p) ^ B := by
        refine mul_le_mul_of_nonneg_left h5 (pow_nonneg (by linarith) _)
    _ = ((1 - p) * (1 - 2 * gapD n p)) ^ B := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by rw [h1]; nlinarith) B

theorem gap_small (S : SZ n k p) {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ v3L n ^ 7) :
    2 * gapD n p * B ≤ v3L n ^ 9 / n ∧ v3L n ^ 9 / n ≤ 1 / 10 ^ 20 := by
  obtain ⟨h0, -, h2, -⟩ := S.outer
  have hL := S.L_pos
  have hn := S.n_pos
  constructor
  · calc 2 * gapD n p * B ≤ 2 * (v3L n / n) * v3L n ^ 7 := by gcongr
      _ = 2 * v3L n ^ 8 / n := by ring
      _ ≤ v3L n ^ 9 / n := by
        refine div_le_div_of_nonneg_right ?_ hn.le
        have := S.hL; have := pow_pos hL 8; nlinarith
  · rw [div_le_iff₀ hn]
    have h1 := S.Lpow_n (i := 10) (by norm_num)
    have := S.hL; have := pow_pos hL 9
    nlinarith

/-- **Lemma 16.7 for the chromatic number**, for every integer `j`. -/
theorem chi_gnm (S : SZ n k p) (j : ℕ) :
    gnmProb n (v3EdgeCount n p) (fun G => G.chromaticNumber ≤ (j : ℕ∞))
        ≤ gnpProb n p (fun G => G.chromaticNumber ≤ ((j + tL n : ℕ) : ℕ∞)) + 7 / Real.log (v3L n) ∧
      gnpProb n p (fun G => G.chromaticNumber ≤ (j : ℕ∞))
        ≤ gnmProb n (v3EdgeCount n p) (fun G => G.chromaticNumber ≤ ((j + tL n : ℕ) : ℕ∞))
          + 7 / Real.log (v3L n) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := S.outer
  have hL := S.L_pos
  have hL1 := S.hL
  have hn := S.n_pos
  have hp2 := S.p_le_half
  have hll := S.logL_ge
  have hl := S.logL
  have hE : ∀ i : ℕ, ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → G₂.chromaticNumber ≤ (i : ℕ∞) →
      G₁.chromaticNumber ≤ (i : ℕ∞) := fun i G₁ G₂ h12 h => (SimpleGraph.chromaticNumber_mono G₂ h12).trans h
  have hsw := fun i : ℕ => gnm_sandwich S.hp0 S.hp1.le (by linarith [Real.exp_one_lt_d9]) h7 h5 h6
    (fun G => G.chromaticNumber ≤ (i : ℕ∞)) (hE i)
  have ht0 : v3L n ^ 5 ≤ tL n := Nat.le_ceil _
  have ht1 : 0 < tL n := by
    have : (0 : ℝ) < tL n := lt_of_lt_of_le (by positivity) ht0
    exact_mod_cast this
  have ha3 := S.a_le_cube
  -- the cost of the new edges
  have hcost : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 2 * gapD n p → δ * (n * v3ACut n p) / tL n ≤ 1 / Real.log (v3L n) := by
    intro δ hδ0 hδ
    rw [div_le_div_iff₀ (by exact_mod_cast ht1) (by linarith), one_mul]
    have e1 : δ * (n * v3ACut n p) ≤ 8 * Real.log (v3L n) * v3L n ^ 3 := by
      calc _ ≤ 2 * (4 * Real.log (v3L n) / n) * (n * v3L n ^ 3) := by gcongr; linarith
        _ = _ := by field_simp; ring
    calc _ ≤ 8 * Real.log (v3L n) * v3L n ^ 3 * Real.log (v3L n) := by gcongr
      _ = 8 * (Real.log (v3L n) * Real.log (v3L n)) * v3L n ^ 3 := by ring
      _ ≤ 8 * (v3L n / 10 ^ 29 * (v3L n / 10 ^ 29)) * v3L n ^ 3 := by gcongr
      _ ≤ v3L n ^ 5 := by have := pow_pos hL 5; nlinarith
      _ ≤ _ := ht0
  have hmu := S.mu_succ_lt
  have hmu0 := v3Mu_nonneg n (v3ACut n p + 1) S.hp1.le
  have hmulo : v3Mu n (v3PLo n p) (v3ACut n p + 1) ≤ 2 / Real.log (v3L n) := by
    have hB : (((v3ACut n p + 1).choose 2 : ℕ) : ℝ) ≤ v3L n ^ 7 := by
      have e1 : (((v3ACut n p + 1).choose 2 : ℕ) : ℝ) ≤ ((v3ACut n p : ℝ) + 1) ^ 2 := by
        have := Nat.choose_le_pow (v3ACut n p + 1) 2
        exact_mod_cast this
      refine e1.trans ?_
      have hL3 : 1 ≤ v3L n ^ 3 := one_le_pow₀ (by linarith)
      calc ((v3ACut n p : ℝ) + 1) ^ 2 ≤ (2 * v3L n ^ 3) ^ 2 := by gcongr; linarith
        _ = 4 * v3L n ^ 6 := by ring
        _ ≤ v3L n * v3L n ^ 6 := by gcongr; linarith
        _ = _ := by ring
    obtain ⟨g1, g2⟩ := S.gap_small (Nat.cast_nonneg _) hB
    have g3 : Real.exp (2 * gapD n p * (((v3ACut n p + 1).choose 2 : ℕ) : ℝ)) ≤ 2 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ (1 / 2 : ℝ) by linarith)).trans ?_
      have := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have g4 := S.pow_lo ((v3ACut n p + 1).choose 2)
    unfold v3Mu at hmu hmu0 ⊢
    calc _ ≤ (n.choose (v3ACut n p + 1) : ℝ) * ((1 - p) ^ ((v3ACut n p + 1).choose 2) * 2) := by
          refine mul_le_mul_of_nonneg_left (g4.trans ?_) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left g3 (pow_nonneg (by linarith) _)
      _ = 2 * ((n.choose (v3ACut n p + 1) : ℝ) * (1 - p) ^ ((v3ACut n p + 1).choose 2)) := by ring
      _ ≤ 2 * (1 / Real.log (v3L n)) := by gcongr
      _ = _ := by ring
  have e7 : 7 / Real.log (v3L n) = 3 / Real.log (v3L n) + 2 / Real.log (v3L n) + 1 / Real.log (v3L n)
      + 1 / Real.log (v3L n) := by ring
  have hl0 : 0 < 1 / Real.log (v3L n) := by positivity
  have e2 : 2 / Real.log (v3L n) = 1 / Real.log (v3L n) + 1 / Real.log (v3L n) := by ring
  constructor
  · obtain ⟨d1, d2, d3, d4⟩ := split_dens (r := v3PLo n p) (r' := p) (by rw [h3]; linarith)
      (by rw [h3]; linarith) S.hp1.le
    have h8 := chi_two_densities (n := n) (a := v3ACut n p) d1 h5 (by rw [h3]; linarith) d2 d3 j ht1
    have h9 := hcost _ d2 (by refine d4.trans (le_of_eq ?_); rw [h3]; ring)
    have h10 := (hsw j).1
    linarith
  · obtain ⟨d1, d2, d3, d4⟩ := split_dens (r := p) (r' := v3PHi n p) (by rw [h4]; linarith) hp2 h6
    have h8 := chi_two_densities (n := n) (a := v3ACut n p) d1 S.hp0.le S.hp1.le d2 d3 j ht1
    have h9 := hcost _ d2 (by refine d4.trans (le_of_eq ?_); rw [h4]; ring)
    have h10 := (hsw (j + tL n)).2
    linarith

theorem chiR_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ chiR G := Nat.cast_nonneg _

/-- **Lemma 16.7 for the chromatic number**, at every real threshold. -/
theorem chiR_gnm (S : SZ n k p) (x : ℝ) :
    gnmProb n (v3EdgeCount n p) (fun G => chiR G ≤ x)
        ≤ gnpProb n p (fun G => chiR G ≤ x + tL n) + 7 / Real.log (v3L n) ∧
      gnpProb n p (fun G => chiR G ≤ x - tL n)
        ≤ gnmProb n (v3EdgeCount n p) (fun G => chiR G ≤ x) + 7 / Real.log (v3L n) := by
  have hl0 : 0 < 7 / Real.log (v3L n) := by have := S.logL_ge; positivity
  have key : ∀ y : ℝ, 0 ≤ y → ∀ G : SimpleGraph (Fin n),
      G.chromaticNumber ≤ ((⌊y⌋₊ + tL n : ℕ) : ℕ∞) → chiR G ≤ y + tL n := by
    intro y hy G hG
    have h1 : chiR G ≤ ((⌊y⌋₊ + tL n : ℕ) : ℝ) := (chiR_le G (Nat.cast_nonneg _)).mpr (by rwa [Nat.floor_natCast])
    refine h1.trans ?_
    push_cast
    linarith [Nat.floor_le hy]
  constructor
  · by_cases hx : 0 ≤ x
    · have h := (S.chi_gnm ⌊x⌋₊).1
      simp only [← chiR_le _ hx] at h
      refine h.trans ?_
      gcongr
      exact gnpProb_mono S.hp0.le S.hp1.le fun G hG => key x hx G hG
    · have e : gnmProb n (v3EdgeCount n p) (fun G => chiR G ≤ x) = 0 := by
        unfold gnmProb
        rw [Finset.filter_false_of_mem fun G _ => by have := chiR_nonneg G; linarith]; simp
      rw [e]
      have : 0 ≤ gnpProb n p (fun G => chiR G ≤ x + tL n) := gnpProb_nonneg S.hp0.le S.hp1.le _
      linarith
  · by_cases hx : 0 ≤ x - tL n
    · have h := (S.chi_gnm ⌊x - tL n⌋₊).2
      simp only [← chiR_le _ hx] at h
      refine h.trans ?_
      gcongr
      refine gnmProb_mono _ _ fun G hG => ?_
      have := key _ hx G hG; linarith
    · have e : gnpProb n p (fun G => chiR G ≤ x - tL n) = 0 := by
        unfold gnpProb
        rw [Finset.filter_false_of_mem fun G _ => by have := chiR_nonneg G; linarith]; simp
      rw [e]
      have : 0 ≤ gnmProb n (v3EdgeCount n p) (fun G => chiR G ≤ x) := gnmProb_nonneg _ _ _
      linarith

end SZ

/-! ### Part 2: Limit laws in both models -/

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

theorem tL_sig (Q : RSeq N P) : Tendsto (fun j => (tL (N j) : ℝ) / RG.sig (N j) (P j)) atTop (𝓝 0) := by
  have h := Q.base.div_AA (f := fun j => v3L (N j) ^ 12) (fun j => by
      have := (Q.R j).sz_k0.L_pos; positivity) fun j => by
    have S := (Q.R j).sz_k0
    refine (S.Lpow (i := 12) (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
    have := S.L_pos; linarith
  refine squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (Q.R j).sig_facts.2.2.1.le) (fun j => ?_) h
  have S := (Q.R j).sz_k0
  have hD := S.D_bounds
  have hL := S.hL
  have hA := S.AA_pos
  unfold RG.sig
  rw [div_div_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hA.le
  have h1 : (tL (N j) : ℝ) ≤ v3L (N j) ^ 6 := by
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ v3L (N j) ^ 5 by have := S.L_pos; positivity)).le
    have h3 : 1 ≤ v3L (N j) ^ 5 := one_le_pow₀ (by linarith)
    calc (tL (N j) : ℝ) ≤ v3L (N j) ^ 5 + 1 := h2
      _ ≤ 2 * v3L (N j) ^ 5 := by linarith
      _ ≤ v3L (N j) * v3L (N j) ^ 5 := by gcongr; linarith
      _ = _ := by ring
  calc (tL (N j) : ℝ) * v3D (N j) (P j) ≤ v3L (N j) ^ 6 * v3L (N j) ^ 6 := by
        gcongr
        · linarith
        · exact hD.2
    _ = _ := by ring

theorem inv_logL (Q : RSeq N P) (c : ℝ) : Tendsto (fun j => c / Real.log (v3L (N j))) atTop (𝓝 0) :=
  (Real.tendsto_log_atTop.comp Q.hL).const_div_atTop c

/-- **Limit laws in both models.** If `P_p(χ ≤ z_n + d_n) → c` for all shifts `d` with `d_n / σ_n → x`, then the
same holds in `G(n, ⌊pN⌋)`, with the same centre. -/
theorem both_laws (Q : RSeq N P) {x c : ℝ}
    (h : ∀ d : ℕ → ℝ, Tendsto (fun j => d j / RG.sig (N j) (P j)) atTop (𝓝 x) →
      Tendsto (fun j => gnpProb (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + d j)) atTop (𝓝 c))
    (M : V3Model) {d : ℕ → ℝ} (hd : Tendsto (fun j => d j / RG.sig (N j) (P j)) atTop (𝓝 x)) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + d j)) atTop (𝓝 c) := by
  cases M with
  | gnp => exact h d hd
  | gnm =>
    have h1 := h (fun j => d j + tL (N j)) (by
      have := hd.add Q.tL_sig
      rw [add_zero] at this
      exact this.congr fun j => by ring)
    have h2 := h (fun j => d j - tL (N j)) (by
      have := hd.sub Q.tL_sig
      rw [sub_zero] at this
      exact this.congr fun j => by ring)
    have e := Q.inv_logL 7
    have h1' := h1.add e
    have h2' := h2.sub e
    rw [add_zero] at h1'
    rw [sub_zero] at h2'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2' h1' (fun j => ?_) (fun j => ?_)
    · have := ((Q.R j).sz_k0.chiR_gnm (center 3000 (N j) (P j) + d j)).2
      change _ ≤ gnmProb _ _ _
      rw [show center 3000 (N j) (P j) + (d j - tL (N j)) = center 3000 (N j) (P j) + d j - tL (N j) by ring]
      linarith
    · have := ((Q.R j).sz_k0.chiR_gnm (center 3000 (N j) (P j) + d j)).1
      change gnmProb _ _ _ ≤ _
      rw [show center 3000 (N j) (P j) + (d j + tL (N j)) = center 3000 (N j) (P j) + d j + tL (N j) by ring]
      exact this

end RSeq

end ChiGnpE2E.Corr
