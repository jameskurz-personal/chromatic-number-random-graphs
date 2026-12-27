module

public import ChiGnpE2E.Theorem15ExtendedEngine1
import Mathlib.Tactic

/-!
# Theorem 1.5 Extended `k`-Window Region III Closure (Unified Engine 1 and Engine 2)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Unified Region III closure for Paper 13 v3 Proposition 7.1 across the extended colour window
`k ∈ [K(n, M) + 1, c_n K(n, M)]` (and `[K_eq(n, M) + 1, c_n K_eq(n, M)]`) for both
Engine 2 (`ρ = 3`) and Engine 1 (`ρ = extendedCutoff n s_max c_val`):
- `extended_regionIII_giant_bracket_le`, `extended_regionIII_giant_weight_le`
- `extended_regionIII_profile_avg_of_bounds`, `extended_regionIII_profile_avg_engine2`
- `extended_regionIII_residual_half_bound_engine1`, `extended_regionIII_residual_large_bound_engine1`,
  `extended_regionIII_profile_avg_engine1`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical BigOperators

/-! ### Part 1: Local Combinatorial & Entropy Helpers -/

private lemma exists_coloring_of_profile_ext {m k : ℕ} (d : Fin k → ℕ) (hd : ∑ c : Fin k, d c = m) :
    ∃ ρ : Fin m → Fin k, ∀ c : Fin k, (colorClassFinset ρ c).card = d c := by
  have hmul := card_maps_with_profile_mul_prod_factorial d hd
  have hpos : 0 < ((Finset.univ : Finset (Fin m → Fin k)).filter
      (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card := by
    by_contra h0
    have heq : ((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun ρ => ∀ c : Fin k, (colorClassFinset ρ c).card = d c)).card = 0 := by omega
    rw [heq, zero_mul] at hmul
    exact (Nat.factorial_pos m).ne hmul
  rcases Finset.card_pos.mp hpos with ⟨ρ, hρ⟩
  exact ⟨ρ, (Finset.mem_filter.mp hρ).2⟩

private lemma giant_entropy_le_ext {a h M : ℝ} (ha : 0 < a) (hh0 : 0 < h) (hha : h ≤ a)
    (hM0 : 0 < M) (hMa : M ≤ a) (hdiff : a - h ≤ M) :
    h * Real.log (a / h) - (a - h) * Real.log ((a - h) / a)
      ≤ M * (Real.log (a / M) + 2) := by
  set ξ : ℝ := a - h
  have hξ_nn : 0 ≤ ξ := by dsimp only [ξ]; linarith only [hha]
  have hA : h * Real.log (a / h) ≤ ξ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hh0)
    have hmul := mul_le_mul_of_nonneg_left h1 hh0.le
    have hrew : h * (a / h - 1) = ξ := by dsimp only [ξ]; field_simp [ne_of_gt hh0]
    linarith only [hmul, hrew]
  have hB : -(ξ * Real.log (ξ / a)) ≤ M * (Real.log (a / M) + 1) := by
    rcases eq_or_lt_of_le hξ_nn with hξ0 | hξ_pos
    · rw [← hξ0]; simp only [zero_mul, neg_zero]
      have hlog_nn : 0 ≤ Real.log (a / M) := Real.log_nonneg ((one_le_div hM0).mpr hMa)
      nlinarith only [hM0, hlog_nn]
    · have hrew : -(ξ * Real.log (ξ / a)) = ξ * Real.log (a / M) + ξ * Real.log (M / ξ) := by
        rw [Real.log_div (ne_of_gt hξ_pos) (ne_of_gt ha),
            Real.log_div (ne_of_gt ha) (ne_of_gt hM0),
            Real.log_div (ne_of_gt hM0) (ne_of_gt hξ_pos)]
        ring
      rw [hrew]
      have hlog_nn : 0 ≤ Real.log (a / M) := Real.log_nonneg ((one_le_div hM0).mpr hMa)
      have h1 : ξ * Real.log (a / M) ≤ M * Real.log (a / M) :=
        mul_le_mul_of_nonneg_right hdiff hlog_nn
      have h2 : ξ * Real.log (M / ξ) ≤ M := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hM0 hξ_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog hξ_pos.le
        have hcancel : ξ * (M / ξ - 1) = M - ξ := by field_simp [ne_of_gt hξ_pos]
        linarith only [hmul, hcancel, hξ_pos]
      linarith only [h1, h2]
  dsimp only [ξ] at hA hB
  linarith only [hA, hB, hdiff]

private lemma choose_two_add_le_ext (x y : ℕ) : x.choose 2 + y.choose 2 ≤ (x + y).choose 2 := by
  have h1 : 2 * x.choose 2 = x * (x - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
  have h2 : 2 * y.choose 2 = y * (y - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self y).two_dvd
  have h3 : 2 * (x + y).choose 2 = (x + y) * (x + y - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (x + y)).two_dvd
  have h4 : x * (x - 1) + y * (y - 1) ≤ (x + y) * (x + y - 1) := by
    rcases x with _ | x
    · simp
    · rcases y with _ | y
      · simp
      · have hxy : (x + 1 + (y + 1) - 1) = x + y + 1 := by omega
        rw [hxy, Nat.add_sub_cancel, Nat.add_sub_cancel]; nlinarith
  omega

private lemma sum_choose_two_le_ext {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ) :
    ∑ j ∈ S, (g j).choose 2 ≤ (∑ j ∈ S, g j).choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) (choose_two_add_le_ext _ _)


/-! ### Part 5: Unified Extended-Window Region III Closure (Both Engine 1 and Engine 2) -/

/-- **Unified Extended-Window Giant-Cell Bracket Bound (`≤ -(9 / 10) * h`):**
Works across BOTH Engine 1 and Engine 2 for ALL `p ≪ 1 / log n` and ALL `k ∈ [K + 1, c_n K]`:
only needs `200 ≤ q_M * s`, `q_M * s / 2 - log k ≤ 1 / 200`, `q_M * t_cap / 2 ≤ 1 / 100`,
and `t_cap ≤ s / 10^5`! Splits undersized giant cells cleanly at `δ = 10^{-5}`! -/
theorem extended_regionIII_giant_bracket_le {n k a b h : ℕ} {q_M t_cap ε_tot : ℝ}
    (_hn : 10000 ≤ n) (hk : 1 ≤ k)
    (hqM_pos : 0 < q_M) (_htcap_nn : 0 ≤ t_cap) (hεtot_le : ε_tot ≤ 1 / 40)
    (hqs_lo : 200 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 200)
    (hqtcap_le : q_M * t_cap / 2 ≤ 1 / 100)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 100000)
    (ha_tame : |(a : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hb_tame : |(b : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hh_lo : (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (h : ℝ))
    (hha : h ≤ a) (hhb : h ≤ b) :
    (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) - Real.log (h.factorial : ℝ)
      + q_M * (h.choose 2 : ℝ) + ε_tot * (h : ℝ)
      - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      ≤ -(9 / 10 : ℝ) * (h : ℝ) := by
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith only [hh_lo, hs_pos]
  have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le hh_pos (by exact_mod_cast hhb)
  have hhaR : (h : ℝ) ≤ (a : ℝ) := by exact_mod_cast hha
  have hhbR : (h : ℝ) ≤ (b : ℝ) := by exact_mod_cast hhb
  have ha_lo : (9 / 10 : ℝ) * s ≤ (a : ℝ) := by linarith only [(abs_le.mp ha_tame).1, htcap_s, hs_pos]
  have hb_lo : (9 / 10 : ℝ) * s ≤ (b : ℝ) := by linarith only [(abs_le.mp hb_tame).1, htcap_s, hs_pos]
  -- Elementary bound `log 110000 ≤ 12` (since `110000 < e^12`):
  have hlog_110k : Real.log 110000 ≤ 12 := by
    have he12 : (110000 : ℝ) ≤ Real.exp 12 := by
      have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h12 := pow_le_pow_left₀ (by norm_num) h27 12
      rw [← Real.exp_natCast_mul] at h12; norm_num at h12; linarith only [h12]
    have h := Real.log_le_log (by norm_num) he12; rwa [Real.log_exp] at h
  -- Step 1: `-log(h!) ≤ h - h log h`, algebraic expansion, and `q_M C(h, 2) - h log k`!
  have hneg_log_fac : -Real.log (h.factorial : ℝ) ≤ (h : ℝ) - (h : ℝ) * Real.log (h : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg h) (h + 1)
    have hterm := le_trans (Finset.single_le_sum
      (f := fun j => (h : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self h))) hsum
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos h))).mp hterm
    have hlog := Real.log_le_log (pow_pos hh_pos h) h1
    rw [Real.log_pow, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos h))),
        Real.log_exp] at hlog
    linarith only [hlog]
  have hexpand :
      (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) + ((h : ℝ) - (h : ℝ) * Real.log (h : ℝ))
        - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      = -(h : ℝ) - (h : ℝ) * Real.log (k : ℝ) + (h : ℝ) * Real.log ((h : ℝ) / s)
        + ((h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ)))
        + ((h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))) := by
    unfold gFun
    have h1a : 1 - (h : ℝ) / (a : ℝ) = ((a : ℝ) - (h : ℝ)) / (a : ℝ) := by field_simp [ha_pos.ne']
    have h1b : 1 - (h : ℝ) / (b : ℝ) = ((b : ℝ) - (h : ℝ)) / (b : ℝ) := by field_simp [hb_pos.ne']
    rw [h1a, h1b,
        Real.log_div (mul_pos ha_pos hb_pos).ne' hn_pos.ne',
        Real.log_mul ha_pos.ne' hb_pos.ne',
        Real.log_div hh_pos.ne' hs_pos.ne',
        Real.log_div ha_pos.ne' hh_pos.ne',
        Real.log_div hb_pos.ne' hh_pos.ne',
        show Real.log s = Real.log (n : ℝ) - Real.log (k : ℝ) from Real.log_div hn_pos.ne' hk_pos.ne']
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  set t : ℝ := (h : ℝ) - s
  have hqt_step : q_M * (h.choose 2 : ℝ) - (h : ℝ) * Real.log (k : ℝ)
      ≤ (q_M * t / 2) * (h : ℝ) + (1 / 200 : ℝ) * (h : ℝ) := by
    rw [choose_two_cast]
    have h1 : q_M * ((h : ℝ) * ((h : ℝ) - 1) / 2) ≤ q_M * ((h : ℝ) * (h : ℝ) / 2) := by nlinarith only [hqM_pos, hh_pos]
    have h2 : q_M * ((h : ℝ) * (h : ℝ) / 2) - (h : ℝ) * Real.log (k : ℝ)
        = (q_M * t / 2) * (h : ℝ) + (q_M * s / 2 - Real.log (k : ℝ)) * (h : ℝ) := by dsimp only [t]; ring
    have h3 := mul_le_mul_of_nonneg_right hqs_hi hh_pos.le
    linarith only [h1, h2, h3]
  set Ea : ℝ := (h : ℝ) * Real.log ((a : ℝ) / (h : ℝ)) - ((a : ℝ) - (h : ℝ)) * Real.log (((a : ℝ) - (h : ℝ)) / (a : ℝ))
  set Eb : ℝ := (h : ℝ) * Real.log ((b : ℝ) / (h : ℝ)) - ((b : ℝ) - (h : ℝ)) * Real.log (((b : ℝ) - (h : ℝ)) / (b : ℝ))
  have hmaster : (h : ℝ) * Real.log ((a : ℝ) * (b : ℝ) / (n : ℝ)) - Real.log (h.factorial : ℝ)
        + q_M * (h.choose 2 : ℝ) + ε_tot * (h : ℝ)
        - (a : ℝ) * gFun ((h : ℝ) / (a : ℝ)) - (b : ℝ) * gFun ((h : ℝ) / (b : ℝ))
      ≤ -(h : ℝ) + (1 / 200 + ε_tot) * (h : ℝ) + (q_M * t / 2) * (h : ℝ) + (h : ℝ) * Real.log ((h : ℝ) / s) + Ea + Eb := by
    linarith only [hneg_log_fac, hexpand, hqt_step]
  -- Case split on oversized (`s ≤ h`) vs undersized (`0.85 * s ≤ h < s`)!
  by_cases hge_s : s ≤ (h : ℝ)
  · have ht_le : t ≤ t_cap := by dsimp only [t]; linarith only [hhaR, (abs_le.mp ha_tame).2]
    have hqt_h : (q_M * t / 2) * (h : ℝ) ≤ (1 / 100 : ℝ) * (h : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [ht_le, hqM_pos, hqtcap_le]) hh_pos.le
    have hlog_hs : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ (1 / 100 : ℝ) * (h : ℝ) := by
      have h1 : Real.log ((h : ℝ) / s) ≤ (h : ℝ) / s - 1 := Real.log_le_sub_one_of_pos (div_pos hh_pos hs_pos)
      have h2 : (h : ℝ) / s - 1 = t / s := by dsimp only [t]; field_simp [hs_pos.ne']
      have h3 : t / s ≤ 1 / 100 := by rw [div_le_iff₀ hs_pos]; linarith only [ht_le, htcap_s, hs_pos]
      have h4 := mul_le_mul_of_nonneg_left (show Real.log ((h : ℝ) / s) ≤ 1 / 100 by linarith only [h1, h2, h3]) hh_pos.le
      linarith only [h4]
    have hE_side : ∀ x : ℕ, (h : ℝ) ≤ (x : ℝ) → (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ s + t_cap →
        (h : ℝ) * Real.log ((x : ℝ) / (h : ℝ)) - ((x : ℝ) - (h : ℝ)) * Real.log (((x : ℝ) - (h : ℝ)) / (x : ℝ))
          ≤ (1 / 100 : ℝ) * (h : ℝ) := fun x hxh hxlo hxhi => by
      have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hh_pos hxh
      let M_u : ℝ := s / 100000
      have hMu_pos : 0 < M_u := by dsimp only [M_u]; positivity
      have hge := giant_entropy_le_ext hx_pos hh_pos hxh hMu_pos (by dsimp only [M_u]; linarith only [hxlo, hs_pos])
        (by dsimp only [M_u]; linarith only [hxhi, hge_s, htcap_s])
      have harg_le : (x : ℝ) / M_u ≤ 110000 := by
        dsimp only [M_u]; rw [div_le_iff₀ (by positivity)]
        linarith only [hxhi, htcap_s, hs_pos]
      have hlog_arg : Real.log ((x : ℝ) / M_u) ≤ 12 := le_trans (Real.log_le_log (div_pos hx_pos hMu_pos) harg_le) hlog_110k
      have h1 := mul_le_mul_of_nonneg_left (show Real.log ((x : ℝ) / M_u) + 2 ≤ 14 by linarith only [hlog_arg]) hMu_pos.le
      dsimp only [M_u] at h1 hge
      linarith only [hge, h1, hh_lo, hs_pos]
    have hEa := hE_side a hhaR ha_lo (by linarith only [(abs_le.mp ha_tame).2])
    have hEb := hE_side b hhbR hb_lo (by linarith only [(abs_le.mp hb_tame).2])
    nlinarith only [hmaster, hεtot_le, hqt_h, hlog_hs, hEa, hEb, hh_pos]
  · push Not at hge_s
    have hlog_hs : (h : ℝ) * Real.log ((h : ℝ) / s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh_pos.le (Real.log_nonpos (div_pos hh_pos hs_pos).le ((div_le_one hs_pos).mpr hge_s.le))
    set δ : ℝ := (s - (h : ℝ)) / s
    have hδ_pos : 0 < δ := div_pos (by linarith only [hge_s]) hs_pos
    have hδ_le : δ ≤ 15 / 100 := by dsimp only [δ]; rw [div_le_iff₀ hs_pos]; linarith only [hh_lo]
    have hδs : δ * s = s - (h : ℝ) := div_mul_cancel₀ _ hs_pos.ne'
    by_cases hδ_sm : δ ≤ 1 / 100000
    · have hqt_le0 : (q_M * t / 2) * (h : ℝ) ≤ 0 := by
        have ht_neg : t ≤ 0 := by dsimp only [t]; linarith only [hge_s]
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [ht_neg, hqM_pos]) hh_pos.le
      set M_u : ℝ := 2 * s / 100000
      have hMu_pos : 0 < M_u := by dsimp only [M_u]; positivity
      have hE_side : ∀ x : ℕ, (h : ℝ) ≤ (x : ℝ) → (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ s + t_cap →
          (h : ℝ) * Real.log ((x : ℝ) / (h : ℝ)) - ((x : ℝ) - (h : ℝ)) * Real.log (((x : ℝ) - (h : ℝ)) / (x : ℝ))
            ≤ (1 / 100 : ℝ) * (h : ℝ) := fun x hxh hxlo hxhi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hh_pos hxh
        have hdiff_le : (x : ℝ) - (h : ℝ) ≤ M_u := by
          have hsh : s - (h : ℝ) ≤ s / 100000 := by rw [← hδs]; nlinarith only [hδ_sm, hs_pos]
          dsimp only [M_u]; linarith only [hxhi, hsh, htcap_s]
        have hge := giant_entropy_le_ext hx_pos hh_pos hxh hMu_pos (by dsimp only [M_u]; linarith only [hxlo, hs_pos]) hdiff_le
        have harg_le : (x : ℝ) / M_u ≤ 110000 := by
          dsimp only [M_u]; rw [div_le_iff₀ (by positivity)]
          linarith only [hxhi, htcap_s, hs_pos]
        have hlog_arg : Real.log ((x : ℝ) / M_u) ≤ 12 := le_trans (Real.log_le_log (div_pos hx_pos hMu_pos) harg_le) hlog_110k
        have h1 := mul_le_mul_of_nonneg_left (show Real.log ((x : ℝ) / M_u) + 2 ≤ 14 by linarith only [hlog_arg]) hMu_pos.le
        dsimp only [M_u] at h1 hge
        linarith only [hge, h1, hh_lo, hs_pos]
      have hEa := hE_side a hhaR ha_lo (by linarith only [(abs_le.mp ha_tame).2])
      have hEb := hE_side b hhbR hb_lo (by linarith only [(abs_le.mp hb_tame).2])
      nlinarith only [hmaster, hεtot_le, hqt_le0, hlog_hs, hEa, hEb, hh_pos]
    · push Not at hδ_sm
      -- Large undersized `10^{-5} < δ ≤ 0.15`: `(q_M t / 2) h ≤ -85 * δ * s` crushes `Ea + Eb ≤ 56 * δ * s`!
      have hqt_neg : (q_M * t / 2) * (h : ℝ) ≤ -85 * δ * s := by
        have ht_eq : t = -(δ * s) := by dsimp only [t]; linarith only [hδs]
        have h1 : (q_M * t / 2) * (h : ℝ) = -(q_M * s / 2) * δ * (h : ℝ) := by rw [ht_eq]; ring
        rw [h1]
        have h2 : 100 * δ * ((85 / 100 : ℝ) * s) ≤ (q_M * s / 2) * δ * (h : ℝ) :=
          mul_le_mul (by nlinarith only [hqs_lo, hδ_pos]) hh_lo (by positivity) (by positivity)
        linarith only [h2, show 100 * δ * ((85 / 100 : ℝ) * s) = 85 * δ * s by ring]
      set M_u : ℝ := 2 * δ * s
      have hMu_pos : 0 < M_u := by dsimp only [M_u]; positivity
      have hE_side : ∀ x : ℕ, (h : ℝ) ≤ (x : ℝ) → (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ s + t_cap →
          (h : ℝ) * Real.log ((x : ℝ) / (h : ℝ)) - ((x : ℝ) - (h : ℝ)) * Real.log (((x : ℝ) - (h : ℝ)) / (x : ℝ))
            ≤ 28 * δ * s := fun x hxh hxlo hxhi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hh_pos hxh
        have hM_le_x : M_u ≤ (x : ℝ) := by dsimp only [M_u]; nlinarith only [hδ_le, hxlo, hs_pos]
        have hdiff_le : (x : ℝ) - (h : ℝ) ≤ M_u := by
          have ht_δs : t_cap ≤ δ * s := by nlinarith only [htcap_s, hδ_sm, hs_pos]
          dsimp only [M_u]; linarith only [hxhi, hδs, ht_δs]
        have hge := giant_entropy_le_ext hx_pos hh_pos hxh hMu_pos hM_le_x hdiff_le
        have harg_le : (x : ℝ) / M_u ≤ 110000 := by
          dsimp only [M_u]; rw [div_le_iff₀ (by positivity)]
          nlinarith only [hxhi, htcap_s, hδ_sm, hs_pos]
        have hlog_arg : Real.log ((x : ℝ) / M_u) ≤ 12 := le_trans (Real.log_le_log (div_pos hx_pos hMu_pos) harg_le) hlog_110k
        have h1 := mul_le_mul_of_nonneg_left (show Real.log ((x : ℝ) / M_u) + 2 ≤ 14 by linarith only [hlog_arg]) hMu_pos.le
        dsimp only [M_u] at h1
        linarith only [hge, h1, show 2 * δ * s * 14 = 28 * δ * s by ring]
      have hEa := hE_side a hhaR ha_lo (by linarith only [(abs_le.mp ha_tame).2])
      have hEb := hE_side b hhbR hb_lo (by linarith only [(abs_le.mp hb_tame).2])
      have hcrush : (q_M * t / 2) * (h : ℝ) + Ea + Eb ≤ 0 := by nlinarith only [hqt_neg, hEa, hEb, hδ_pos, hs_pos]
      nlinarith only [hmaster, hεtot_le, hlog_hs, hcrush, hh_pos]

/-- **Unified Extended-Window Multi-Giant Total Weight Bound:**
Summing `extended_regionIII_giant_bracket_le` over all `r` giant cells gives:
1. `logWG ≤ -(1 / 4) * r * s`, and
2. `0.49 * n ≤ h_G → logWG ≤ -(1 / 6) * n`. -/
theorem extended_regionIII_giant_weight_le {n k : ℕ} {q_M t_cap ε_tot : ℝ}
    (hn : 10000 ≤ n) (hk : 1 ≤ k)
    (hqM_pos : 0 < q_M) (htcap_nn : 0 ≤ t_cap) (hεtot_le : ε_tot ≤ 1 / 40)
    (hqs_lo : 200 ≤ q_M * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : q_M * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 200)
    (hqtcap_le : q_M * t_cap / 2 ≤ 1 / 100)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 100000)
    (a b : Fin k → ℕ)
    (ha_tame : ∀ i : Fin k, |(a i : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hb_tame : ∀ j : Fin k, |(b j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (G : Fin k → Fin k → ℕ)
    (hG_giant : ∀ i j : Fin k, 0 < G i j →
      (85 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j)
    (hαG_le : ((∑ i : Fin k, ∑ j : Fin k, G i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
    let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    let logWG : ℝ := (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
      + ∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
              - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
              - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0
    logWG ≤ -(1 / 4 : ℝ) * (r : ℝ) * s ∧
      ((49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) → logWG ≤ -(1 / 6 : ℝ) * (n : ℝ)) := by
  intro s h_G r logWG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  set E : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
  have hhG_E : (h_G : ℝ) = ∑ p ∈ E, (G p.1 p.2 : ℝ) := by
    dsimp only [h_G]; push_cast; rw [← Fintype.sum_prod_type']
    symm; refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp => ?_
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
    simp [hp]
  have hsum_giants :
      (∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
              - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
              - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0)
        ≤ -(9 / 10 : ℝ) * (h_G : ℝ) := by
    have hcell : ∀ i j : Fin k,
        (if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
              - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ))
              - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0) ≤ -(9 / 10 : ℝ) * (G i j : ℝ) := fun i j => by
      split_ifs with hpos
      · obtain ⟨hlo, hha, hhb⟩ := hG_giant i j hpos
        exact extended_regionIII_giant_bracket_le hn hk hqM_pos htcap_nn hεtot_le
          hqs_lo hqs_hi hqtcap_le htcap_s (ha_tame i) (hb_tame j) hlo hha hhb
      · have h0 : G i j = 0 := by omega
        simp [h0]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcell i j
    have hrhs : (∑ i : Fin k, ∑ j : Fin k, -(9 / 10 : ℝ) * (G i j : ℝ)) = -(9 / 10 : ℝ) * (h_G : ℝ) := by
      dsimp only [h_G]; push_cast
      simp_rw [← Finset.mul_sum]
    linarith only [hsum, hrhs]
  -- Convexity of `gFun` on `[0, 3 / 4]`: `gFun (3 / 4) ≤ (55 / 100) * (3 / 4)` ⇒ `n * gFun (h_G / n) ≤ (55 / 100) * h_G`!
  have hg_secant : (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ)) ≤ (55 / 100 : ℝ) * (h_G : ℝ) := by
    set α : ℝ := (h_G : ℝ) / (n : ℝ)
    have hα0 : 0 ≤ α := by dsimp only [α]; positivity
    have hα34 : α ≤ 3 / 4 := hαG_le
    have hsec := gFun_convexOn.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
      (show (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
      (show 0 ≤ 1 - (4 / 3 : ℝ) * α by linarith only [hα34])
      (show 0 ≤ (4 / 3 : ℝ) * α by linarith only [hα0])
      (by ring : (1 - (4 / 3 : ℝ) * α) + (4 / 3 : ℝ) * α = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, gFun_zero] at hsec
    have harg : (4 / 3 : ℝ) * α * (3 / 4 : ℝ) = α := by ring
    rw [harg] at hsec
    have hg34 : gFun (3 / 4 : ℝ) ≤ (55 / 100 : ℝ) * (3 / 4 : ℝ) := by
      unfold gFun
      have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, hlog4]
      linarith only [hlog2]
    have hgα : gFun α ≤ (55 / 100 : ℝ) * α := by
      have h1 := mul_le_mul_of_nonneg_left hg34 (show 0 ≤ (4 / 3 : ℝ) * α by linarith only [hα0])
      linarith only [hsec, h1, show (4 / 3 : ℝ) * α * ((55 / 100 : ℝ) * (3 / 4 : ℝ)) = (55 / 100 : ℝ) * α by ring]
    have hmul := mul_le_mul_of_nonneg_left hgα hn_pos.le
    have hcan : (n : ℝ) * ((55 / 100 : ℝ) * α) = (55 / 100 : ℝ) * (h_G : ℝ) := by
      dsimp only [α]; field_simp [hn_pos.ne']
    linarith only [hmul, hcan]
  have hlogWG_le : logWG ≤ -(35 / 100 : ℝ) * (h_G : ℝ) := by
    dsimp only [logWG]; linarith only [hsum_giants, hg_secant]
  have hhG_ge_rs : (85 / 100 : ℝ) * (r : ℝ) * s ≤ (h_G : ℝ) := by
    rw [hhG_E]
    calc (85 / 100 : ℝ) * (r : ℝ) * s = ∑ _p ∈ E, ((85 / 100 : ℝ) * s) := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [r, E]; ring
      _ ≤ ∑ p ∈ E, (G p.1 p.2 : ℝ) := Finset.sum_le_sum fun p hp => (hG_giant p.1 p.2 (Finset.mem_filter.mp hp).2).1
  refine ⟨?_, ?_⟩
  · nlinarith only [hlogWG_le, hhG_ge_rs, show (0 : ℝ) ≤ (r : ℝ) * s by positivity]
  · intro hh49; nlinarith only [hlogWG_le, hh49, hn_pos]

set_option maxHeartbeats 1200000 in
/-- **Unified Region-III Profile-Average Assembly (`≤ n^{-1/20}`):**
Takes ANY heavy-cell threshold `ρ ≥ 3`, ANY residual-half bound (`ε_h`), residual-large bound
(`ε_h`, `1/10000`), and medium-cell generating sum bound (`≤ 2 n^{-1/4}` with `ε_h + 1/200 ≤ ε_tot ≤ 1/40`),
and closes BOTH Engine 1 and Engine 2 Region III in one single proof! -/
theorem extended_regionIII_profile_avg_of_bounds {n M k s_max ρ : ℕ} {t_cap ε_h ε_tot : ℝ}
    (hn : 10000 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (_hM_lt : M < n.choose 2) (hρ : 3 ≤ ρ)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_pos : 0 < (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_sm : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 10000)
    (hqs_lo : 200 ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 200)
    (hqtcap_le : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap / 2 ≤ 1 / 100)
    (htcap_nn : 0 ≤ t_cap) (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 100000)
    (hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hεh_tot : ε_h + 1 / 200 ≤ ε_tot) (hεtot_le : ε_tot ≤ 1 / 40)
    (hk1000 : 1000 ≤ k)
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (hres_half : ∀ (H : Fin k → Fin k → ℕ) (h : ℕ),
      h = ∑ i : Fin k, ∑ j : Fin k, H i j → 2 * h ≤ n →
      (∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card) →
      (∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card) →
      ∀ (σ' τ' : Fin (n - h) → Fin k),
        (∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j) →
        (∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) →
        (∑ π' : Equiv.Perm (Fin (n - h)),
            if isRegionI ρ σ' (fun w => τ' (π' w)) then
              hypergeomOverlapRatio (n.choose 2) M (monoEdges σ).card (monoEdges τ₀).card
                (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
            else 0) / ((n - h).factorial : ℝ)
          ≤ 3 * Real.exp ((-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ)))
    (hres_large : ∀ (H : Fin k → Fin k → ℕ) (h : ℕ),
      h = ∑ i : Fin k, ∑ j : Fin k, H i j → h ≤ n →
      (∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card) →
      (∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card) →
      ∀ (σ' τ' : Fin (n - h) → Fin k),
        (∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j) →
        (∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) →
        (∑ π' : Equiv.Perm (Fin (n - h)),
            if isRegionI ρ σ' (fun w => τ' (π' w)) then
              hypergeomOverlapRatio (n.choose 2) M (monoEdges σ).card (monoEdges τ₀).card
                (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
            else 0) / ((n - h).factorial : ℝ)
          ≤ 3 * Real.exp ((-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * (skeletonBadEdges H : ℝ)
              + ε_h * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))
    (hmed_sum :
      let s : ℝ := (n : ℝ) / (k : ℝ)
      let m₂ : ℕ := Nat.floor ((85 / 100 : ℝ) * s)
      let q_M : ℝ := -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))
      ∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc ρ m₂,
        Real.exp ((25 / 10 : ℝ) * (m : ℝ))
          * ((((colorClassFinset σ i).card : ℝ) * ((colorClassFinset τ₀ j).card : ℝ) / (n : ℝ) * Real.exp ε_tot) ^ m
              / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ)))
        ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) :
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionIII ρ (1 / 4 : ℝ) σ τ then
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G τ))
        else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  intro b
  set N : ℕ := n.choose 2
  set F₁ : ℕ := (monoEdges σ).card
  set F₂ : ℕ := (monoEdges τ₀).card
  set p_M : ℝ := (M : ℝ) / (N : ℝ)
  set q_M : ℝ := -Real.log (1 - p_M)
  set s : ℝ := (n : ℝ) / (k : ℝ)
  set a : Fin k → ℕ := fun i => (colorClassFinset σ i).card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hqM_pos : 0 < q_M := by
    dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm]), hpM_pos]
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by linarith only [htcap_s, hs_pos]
  have hs_ge1000 : 1000 ≤ s := by nlinarith only [hs_ge_log2, hlogn]
  have ha_pos : ∀ i : Fin k, 1 ≤ a i := fun i => by
    have h1 : (9 / 10 : ℝ) * s ≤ (a i : ℝ) := by linarith only [(abs_le.mp (hσ_tame i)).1, ht_s10]
    exact_mod_cast (show (1 : ℝ) ≤ (a i : ℝ) by linarith only [h1, hs_ge1000])
  have hb_pos : ∀ j : Fin k, 1 ≤ b j := fun j => by
    have h1 : (9 / 10 : ℝ) * s ≤ (b j : ℝ) := by linarith only [(abs_le.mp (hτ_tame j)).1, ht_s10]
    exact_mod_cast (show (1 : ℝ) ≤ (b j : ℝ) by linarith only [h1, hs_ge1000])
  have hρ_pos : 1 ≤ ρ := by omega
  have hF_le_N8 : ∀ ρ₀ : Fin n → Fin k, (∀ c, (colorClassFinset ρ₀ c).card ≤ s_max) →
      ((monoEdges ρ₀).card : ℝ) ≤ (N : ℝ) / 8 := fun ρ₀ hρ₀ => by
    rw [card_monoEdges ρ₀]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := by
      have ha : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
          ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s_max : ℝ) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [choose_two_cast]
        have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ₀ c
        nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
      have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
      rw [← Finset.sum_div, ← Finset.sum_mul, htot] at ha; exact ha
    have hsmax_n : (s_max : ℝ) ≤ (n : ℝ) / 100 := by
      have hk1000R : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
      have hs_le : s ≤ (n : ℝ) / 1000 := by dsimp only [s]; exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk1000R
      linarith only [hs_max_hi, hs_le, hn_pos]
    nlinarith only [h1, hsmax_n, hN_ge, hn_pos]
  have hτ₀_mem : τ₀ ∈ mapsWithProfile (n := n) b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  rw [avg_mapsWithProfile_eq_avg_perm b τ₀ hτ₀_mem]
  have hrew_perm :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G (fun v => τ₀ (π v)))
              / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G (fun v => τ₀ (π v))))
          else 0)
        = ∑ π : Equiv.Perm (Fin n),
            if isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
              hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
            else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs
    · have hprof_π : ∀ j : Fin k, (colorClassFinset (fun v => τ₀ (π v)) j).card = b j := fun j => by
        dsimp only [b]; unfold colorClassFinset
        refine Finset.card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro w hw; exact ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩
      have hFτ_eq : (monoEdges (fun v => τ₀ (π v))).card = F₂ := by
        dsimp only [F₂]; rw [card_monoEdges, card_monoEdges]
        exact Finset.sum_congr rfl fun j _ => by rw [hprof_π j]
      have hF1_N8 := hF_le_N8 σ hσ_max
      have hF2_N8 := hF_le_N8 τ₀ hτ_max
      have hM_N8 : (M : ℝ) ≤ (N : ℝ) / 8 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
      have hF_sum : F₁ + F₂ ≤ N := by exact_mod_cast (show ((F₁ + F₂ : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N8, hF2_N8, hN_pos])
      have hm1 : M ≤ N - F₁ := by
        have hnat : F₁ + M ≤ N := by exact_mod_cast (show ((F₁ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N8, hM_N8, hN_pos])
        omega
      have hm2 : M ≤ N - F₂ := by
        have hnat : F₂ + M ≤ N := by exact_mod_cast (show ((F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF2_N8, hM_N8, hN_pos])
        omega
      rw [gnmProb_isProperMap_and_div_eq_hypergeomOverlapRatio σ (fun v => τ₀ (π v))
        (by dsimp only [F₁, F₂] at hF_sum; rw [hFτ_eq]; exact hF_sum)
        (by dsimp only [F₁] at hm1; exact hm1)
        (by dsimp only [F₂] at hm2; rw [hFτ_eq]; exact hm2), hFτ_eq]
    · rfl
  rw [hrew_perm]
  let R3Perms : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v))
  let ValidSkel : Finset (Fin k → Fin k → ℕ) :=
    R3Perms.image fun π => heavySkeletonAt ρ σ (fun v => τ₀ (π v))
  have hstrat :
      (∑ π : Equiv.Perm (Fin n),
          if isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ ∑ H ∈ ValidSkel,
            (∑ π : Equiv.Perm (Fin n),
                if heavySkeletonAt ρ σ (fun v => τ₀ (π v)) = H then
                  hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
                else 0) / (n.factorial : ℝ) := by
    rw [← Finset.sum_div, ← Finset.sum_filter]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π => heavySkeletonAt ρ σ (fun v => τ₀ (π v)))
      (t := ValidSkel) (fun π hπ => Finset.mem_image.mpr ⟨π, hπ, rfl⟩)]
    refine Finset.sum_le_sum fun H _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun π _ _ => by unfold hypergeomOverlapRatio; positivity
    intro π hπ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
  refine le_trans hstrat ?_
  let giantOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) :=
    fun H i j => if (85 / 100 : ℝ) * s ≤ (H i j : ℝ) then H i j else 0
  let medOf : (Fin k → Fin k → ℕ) → (Fin k → Fin k → ℕ) :=
    fun H i j => if (H i j : ℝ) < (85 / 100 : ℝ) * s then H i j else 0
  set m₂ : ℕ := Nat.floor ((85 / 100 : ℝ) * s)
  let w_cell : Fin k → Fin k → ℕ → ℝ := fun i j m =>
    (((a i : ℝ) * (b j : ℝ) / (n : ℝ)) * Real.exp ε_tot) ^ m / (m.factorial : ℝ) * Real.exp (q_M * (m.choose 2 : ℝ))
  let M_wt : (Fin k → Fin k → ℕ) → ℝ := fun Hm =>
    ∏ i : Fin k, ∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (Hm i j : ℝ)) * w_cell i j (Hm i j)
  have hH_props : ∀ H ∈ ValidSkel,
      (∀ i j : Fin k, H i j = 0 ∨ ρ ≤ H i j) ∧
      (∃ i j : Fin k, ρ ≤ H i j) ∧
      (∀ i : Fin k, ∑ j : Fin k, H i j ≤ a i) ∧
      (∀ j : Fin k, ∑ i : Fin k, H i j ≤ b j) ∧
      (∀ i j : Fin k, H i j = giantOf H i j + medOf H i j) ∧
      (∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (∀ j : Fin k, (Finset.univ.filter (fun i : Fin k => 0 < giantOf H i j)).card ≤ 1) ∧
      (((∑ i : Fin k, ∑ j : Fin k, giantOf H i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4) ∧
      (∀ i j : Fin k, medOf H i j = 0 ∨ medOf H i j ∈ Finset.Icc ρ m₂) := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨π, hπ, rfl⟩
    have hR3 : isRegionIII ρ (1 / 4 : ℝ) σ (fun v => τ₀ (π v)) := (Finset.mem_filter.mp hπ).2
    have htrich : ∀ i j, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j = 0 ∨ ρ ≤ heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := by
      intro i j; unfold heavySkeletonAt; split_ifs with hge; right; exact hge; left; rfl
    have hne : ∃ i j, ρ ≤ heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := by
      have hnotI := hR3.1; unfold isRegionI at hnotI; push Not at hnotI
      rcases hnotI with ⟨i, j, hij⟩
      exact ⟨i, j, by unfold heavySkeletonAt; simp only [hij, ↓reduceIte]⟩
    have hrow : ∀ i, ∑ j : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j ≤ a i := fun i => by
      calc ∑ j : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j
          ≤ ∑ j : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i j :=
            Finset.sum_le_sum fun j _ => by unfold heavySkeletonAt; split_ifs <;> omega
        _ = a i := sum_overlapMatrix_col σ (fun v => τ₀ (π v)) i
    have hcol : ∀ j, ∑ i : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j ≤ b j := fun j => by
      calc ∑ i : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j
          ≤ ∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i j :=
            Finset.sum_le_sum fun i _ => by unfold heavySkeletonAt; split_ifs <;> omega
        _ = b j := by
            rw [sum_overlapMatrix_row]; dsimp only [b]; unfold colorClassFinset
            refine Finset.card_bij (fun v _ => π v) ?_ (fun _ _ _ _ h => π.injective h) ?_
            · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
            · intro w hw; exact ⟨π.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, π.apply_symm_apply w⟩
    have hadd : ∀ i j, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j
        = giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j + medOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j := by
      intro i j; dsimp only [giantOf, medOf]
      by_cases hge : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j : ℝ)
      · simp only [hge, not_lt.mpr hge, ↓reduceIte, add_zero]
      · simp only [hge, not_le.mp hge, ↓reduceIte, zero_add]
    have hmrow : ∀ i, (Finset.univ.filter (fun j : Fin k => 0 < giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := by
      intro i; refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_; by_contra hne_j
      have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₁ : ℝ) := by
        have hp := (Finset.mem_filter.mp hj₁).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₂ : ℝ) := by
        have hp := (Finset.mem_filter.mp hj₂).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have hsum2 : heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₁ + heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₂ ≤ a i :=
        le_trans (by rw [← Finset.sum_pair hne_j]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) (hrow i)
      have ha_ub : (a i : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hσ_tame i)).2, ht_s10]
      have hsum2R : (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₁ : ℝ) + (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j₂ : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hsum2
      linarith only [h1, h2, hsum2R, ha_ub, hs_pos]
    have hmcol : ∀ j, (Finset.univ.filter (fun i : Fin k => 0 < giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j)).card ≤ 1 := by
      intro j; refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_; by_contra hne_i
      have h1 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₁ j : ℝ) := by
        have hp := (Finset.mem_filter.mp hi₁).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have h2 : (85 / 100 : ℝ) * s ≤ (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₂ j : ℝ) := by
        have hp := (Finset.mem_filter.mp hi₂).2; dsimp only [giantOf] at hp; split_ifs at hp with hge; exact hge; omega
      have hsum2 : heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₁ j + heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₂ j ≤ b j := by
        calc _ = ∑ i ∈ ({i₁, i₂} : Finset (Fin k)), heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := (Finset.sum_pair hne_i).symm
          _ ≤ ∑ i : Fin k, heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ b j := hcol j
      have hb_ub : (b j : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [(abs_le.mp (hτ_tame j)).2, ht_s10]
      have hsum2R : (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₁ j : ℝ) + (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i₂ j : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hsum2
      linarith only [h1, h2, hsum2R, hb_ub, hs_pos]
    have hαG : ((∑ i : Fin k, ∑ j : Fin k, giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4 := by
      let G0 := giantOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v)))
      let U_m : Finset (Fin k) := Finset.univ.filter fun i => ∃ j, 0 < G0 i j
      let V_m : Finset (Fin k) := Finset.univ.filter fun j => ∃ i, 0 < G0 i j
      have hmatch_ex : ∀ i ∈ U_m, ∃ j, 0 < G0 i j := fun i hi => (Finset.mem_filter.mp hi).2
      choose f_m hf_m using hmatch_ex
      have hf_mem : ∀ i (hi : i ∈ U_m), f_m i hi ∈ V_m := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hf_m i hi⟩⟩
      have hf_inj : ∀ i₁ (h₁ : i₁ ∈ U_m) i₂ (h₂ : i₂ ∈ U_m), f_m i₁ h₁ = f_m i₂ h₂ → i₁ = i₂ := by
        intro i₁ h₁ i₂ h₂ heq
        exact Finset.card_le_one.mp (hmcol (f_m i₁ h₁))
          i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i₁ h₁⟩)
          i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hf_m i₂ h₂⟩)
      have hbij_UV : U_m.card = V_m.card := by
        refine Finset.card_bij (fun i hi => f_m i hi) hf_mem hf_inj ?_
        intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨i, hij⟩
        have hi : i ∈ U_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hij⟩⟩
        exact ⟨i, hi, Finset.card_le_one.mp (hmrow i) (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩)
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
      let e_rest : {i : Fin k // i ∈ U_mᶜ} ≃ {j : Fin k // j ∈ V_mᶜ} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hbij_UV])
      let ρ_fun : Fin k → Fin k := fun i =>
        if hi : i ∈ U_m then f_m i hi else (e_rest ⟨i, Finset.mem_compl.mpr hi⟩).1
      have hρ_inj : Function.Injective ρ_fun := by
        intro i₁ i₂ heq; dsimp only [ρ_fun] at heq
        by_cases h1 : i₁ ∈ U_m <;> by_cases h2 : i₂ ∈ U_m
        · simp only [h1, h2, ↓reduceDIte] at heq; exact hf_inj i₁ h1 i₂ h2 heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact (Finset.mem_compl.mp (e_rest ⟨i₂, Finset.mem_compl.mpr h2⟩).2 (heq ▸ hf_mem i₁ h1)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact (Finset.mem_compl.mp (e_rest ⟨i₁, Finset.mem_compl.mpr h1⟩).2 (heq.symm ▸ hf_mem i₂ h2)).elim
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (e_rest.injective (Subtype.ext heq))
      let ρp : Equiv.Perm (Fin k) := Equiv.ofBijective ρ_fun ((Finite.injective_iff_bijective).mp hρ_inj)
      have hdiag_ge : ∑ i : Fin k, ∑ j : Fin k, G0 i j ≤ ∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρp i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ U_m
        · have hsing : ∑ j : Fin k, G0 i j = G0 i (f_m i hi) := by
            rw [Finset.sum_eq_single (f_m i hi)]
            · intro j _ hne; by_contra hpos
              exact hne (Finset.card_le_one.mp (hmrow i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hpos⟩)
                (f_m i hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_m i hi⟩))
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsing, show ρp i = f_m i hi from by change ρ_fun i = _; simp [ρ_fun, hi]]
          dsimp only [G0, giantOf, heavySkeletonAt]; split_ifs <;> omega
        · have hzero : ∑ j : Fin k, G0 i j = 0 := Finset.sum_eq_zero fun j _ => by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Nat.pos_of_ne_zero hne⟩⟩)
          rw [hzero]; exact Nat.zero_le _
      have hnotII := hR3.2; unfold isRegionII at hnotII; push Not at hnotII
      have hmov_gt := hnotII ρp; unfold movedVertices at hmov_gt
      rw [Nat.cast_sub (sum_overlapMatrix_perm_le_n σ (fun v => τ₀ (π v)) ρp)] at hmov_gt
      have hdiagR : ((∑ i : Fin k, ∑ j : Fin k, G0 i j : ℕ) : ℝ)
          ≤ ((∑ i : Fin k, overlapMatrix σ (fun v => τ₀ (π v)) i (ρp i) : ℕ) : ℝ) := by exact_mod_cast hdiag_ge
      rw [div_le_iff₀ hn_pos]; linarith only [hmov_gt, hdiagR]
    have hmed_Icc : ∀ i j, medOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j = 0 ∨
        medOf (heavySkeletonAt ρ σ (fun v => τ₀ (π v))) i j ∈ Finset.Icc ρ m₂ := by
      intro i j; dsimp only [medOf]
      by_cases hlt : (heavySkeletonAt ρ σ (fun v => τ₀ (π v)) i j : ℝ) < (85 / 100 : ℝ) * s
      · simp only [hlt, ↓reduceIte]
        rcases htrich i j with h0 | hge
        · left; exact h0
        · right; exact Finset.mem_Icc.mpr ⟨hge, Nat.le_floor hlt.le⟩
      · simp only [hlt, ↓reduceIte, true_or]
    exact ⟨htrich, hne, hrow, hcol, hadd, hmrow, hmcol, hαG, hmed_Icc⟩
  have hskel_bound : ∀ H ∈ ValidSkel,
      let G := giantOf H
      let Hm := medOf H
      let h_G : ℕ := ∑ i : Fin k, ∑ j : Fin k, G i j
      let h_med : ℕ := ∑ i : Fin k, ∑ j : Fin k, Hm i j
      let r : ℕ := ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
      (∑ π : Equiv.Perm (Fin n),
          if heavySkeletonAt ρ σ (fun v => τ₀ (π v)) = H then
            hypergeomOverlapRatio N M F₁ F₂ (overlapBadEdges σ (fun v => τ₀ (π v)))
          else 0) / (n.factorial : ℝ)
        ≤ (if r = 0 then
              if 2 * (h_G + h_med) ≤ n then 3 * M_wt Hm
              else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt Hm
            else
              3 * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s) * M_wt Hm) := by
    intro H hH G Hm h_G h_med r
    obtain ⟨_, _, hrow, hcol, hadd, hmrow, hmcol, hαG, _⟩ := hH_props H hH
    set h : ℕ := ∑ i : Fin k, ∑ j : Fin k, H i j
    have hh_eq : h = h_G + h_med := by
      dsimp only [h, h_G, h_med]
      calc ∑ i : Fin k, ∑ j : Fin k, H i j
          = ∑ i : Fin k, ∑ j : Fin k, (G i j + Hm i j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hadd i j
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    have hh_le_n : h ≤ n := by
      calc h = ∑ i : Fin k, ∑ j : Fin k, H i j := rfl
        _ ≤ ∑ i : Fin k, a i := Finset.sum_le_sum fun i _ => hrow i
        _ = n := sum_card_colorClassFinset σ
    have hsum_a' : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) = n - h := by
      have h1 : ∑ i : Fin k, (a i - ∑ j : Fin k, H i j) + ∑ i : Fin k, ∑ j : Fin k, H i j = ∑ i : Fin k, a i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hrow i)
      have h2 : ∑ i : Fin k, a i = n := sum_card_colorClassFinset σ
      omega
    have hsum_b' : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) = n - h := by
      have h1 : ∑ j : Fin k, (b j - ∑ i : Fin k, H i j) + ∑ j : Fin k, ∑ i : Fin k, H i j = ∑ j : Fin k, b j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hcol j)
      have h2 : ∑ j : Fin k, b j = n := sum_card_colorClassFinset τ₀
      have h3 : ∑ j : Fin k, ∑ i : Fin k, H i j = h := by rw [Finset.sum_comm]
      omega
    obtain ⟨σ', hσ'⟩ := exists_coloring_of_profile_ext (fun i => a i - ∑ j : Fin k, H i j) hsum_a'
    obtain ⟨τ', hτ'⟩ := exists_coloring_of_profile_ext (fun j => b j - ∑ i : Fin k, H i j) hsum_b'
    have hdec := perm_heavy_skeleton_decomp_r0 (r₀ := ρ) hρ_pos σ τ₀ H hrow hcol σ' τ' hσ' hτ'
      (fun c => hypergeomOverlapRatio N M F₁ F₂ c) (fun _ => by unfold hypergeomOverlapRatio; positivity)
    dsimp only at hdec
    set P_ex : ℝ := (((n - h).factorial : ℝ) / (n.factorial : ℝ))
      * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ)))
      * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ)))
      * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ))
    have hPex_pos : 0 < P_ex := by
      dsimp only [P_ex]
      exact mul_pos (mul_pos (mul_pos
        (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
        (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hlog_Pex : Real.log P_ex
        ≤ (∑ i : Fin k, ∑ j : Fin k,
              ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + (n : ℝ) * gFun ((h : ℝ) / (n : ℝ))
          - ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))
          - ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))
          + (1 / 200 : ℝ) * (h : ℝ) := by
      have hPex_rew : P_ex
          = (1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)))
            * (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
            * (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
            * (∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)) := by
        have hpow_a : ∏ i : Fin k, ∏ j : Fin k, (a i : ℝ) ^ (H i j) = ∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j) :=
          Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (a i : ℝ)
        have hpow_b : ∏ i : Fin k, ∏ j : Fin k, (b j : ℝ) ^ (H i j) = ∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j) := by
          rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun i => H i j) (b j : ℝ)
        have hpow_n : ∏ i : Fin k, ∏ j : Fin k, (n : ℝ) ^ (H i j) = (n : ℝ) ^ h := by
          dsimp only [h]
          calc ∏ i : Fin k, ∏ j : Fin k, (n : ℝ) ^ (H i j)
              = ∏ i : Fin k, (n : ℝ) ^ (∑ j : Fin k, H i j) := Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum Finset.univ (fun j => H i j) (n : ℝ)
            _ = (n : ℝ) ^ (∑ i : Fin k, ∑ j : Fin k, H i j) := Finset.prod_pow_eq_pow_sum Finset.univ (fun i => ∑ j : Fin k, H i j) (n : ℝ)
        have hprod4 : ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ)
            = ((∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) * (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) / (n : ℝ) ^ h)
                * (∏ i : Fin k, ∏ j : Fin k, 1 / ((H i j).factorial : ℝ)) := by
          simp_rw [div_pow, mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          rw [hpow_a, hpow_b, hpow_n]; simp only [Finset.prod_const_one]; ring
        have hprod2 : ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j))
            = (∏ i : Fin k, ((a i).factorial : ℝ) / ((a i - ∑ j : Fin k, H i j).factorial : ℝ)) / (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        have hprod3 : ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j))
            = (∏ j : Fin k, ((b j).factorial : ℝ) / ((b j - ∑ i : Fin k, H i j).factorial : ℝ)) / (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) := by
          simp_rw [← div_div, Finset.prod_div_distrib]
        rw [hprod2, hprod3, hprod4]
        have hpa : (∏ i : Fin k, (a i : ℝ) ^ (∑ j : Fin k, H i j)) ≠ 0 := ne_of_gt (Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (ha_pos i)) _)
        have hpb : (∏ j : Fin k, (b j : ℝ) ^ (∑ i : Fin k, H i j)) ≠ 0 := ne_of_gt (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.mpr (hb_pos j)) _)
        have hpn : (n : ℝ) ^ h ≠ 0 := ne_of_gt (pow_pos hn_pos h)
        have hnf : (n.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
        have hnhf : ((n - h).factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
        dsimp only [P_ex]; field_simp [hpa, hpb, hpn, hnf, hnhf]
      have hp1_pos : (0 : ℝ) < 1 / ((n.factorial : ℝ) / (((n - h).factorial : ℝ) * (n : ℝ) ^ h)) :=
        one_div_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hn_pos h)))
      have hp2_pos : (0 : ℝ) < ∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)) :=
        Finset.prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _))
      have hp3_pos : (0 : ℝ) < ∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)) :=
        Finset.prod_pos fun j _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _))
      have hp4_pos : (0 : ℝ) < ∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ) :=
        Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
          div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [hPex_rew,
          Real.log_mul (ne_of_gt (mul_pos (mul_pos hp1_pos hp2_pos) hp3_pos)) (ne_of_gt hp4_pos),
          Real.log_mul (ne_of_gt (mul_pos hp1_pos hp2_pos)) (ne_of_gt hp3_pos),
          Real.log_mul (ne_of_gt hp1_pos) (ne_of_gt hp2_pos), one_div, Real.log_inv]
      have hlog_p2 : Real.log (∏ i : Fin k, ((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
          = ∑ i : Fin k, Real.log (((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j))) :=
        Real.log_prod fun i _ => ne_of_gt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (ha_pos i)) _)))
      have hlog_p3 : Real.log (∏ j : Fin k, ((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
          = ∑ j : Fin k, Real.log (((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j))) :=
        Real.log_prod fun j _ => ne_of_gt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (Nat.cast_pos.mpr (hb_pos j)) _)))
      have hlog_p4 : Real.log (∏ i : Fin k, ∏ j : Fin k, ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) ^ (H i j) / ((H i j).factorial : ℝ))
          = ∑ i : Fin k, ∑ j : Fin k, ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)) := by
        rw [Real.log_prod fun i _ => ne_of_gt (Finset.prod_pos fun j _ => div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_prod fun j _ => ne_of_gt (div_pos (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.log_div (ne_of_gt (pow_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) _)) (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))), Real.log_pow]
      rw [hlog_p2, hlog_p3, hlog_p4]
      have hden_ge := log_falling_div_pow_ge_neg_g (by omega : 1 ≤ n) hh_le_n
      have herr_coef : ∀ x : ℕ, (9 / 10 : ℝ) * s ≤ (x : ℝ) → (x : ℝ) ≤ (n : ℝ) →
          4 * Real.log (Real.exp 1 * (x : ℝ)) / (x : ℝ) ≤ 1 / 400 := fun x hx_lo hx_hi => by
        have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith only [hx_lo, hs_pos]
        have hlogx : Real.log (Real.exp 1 * (x : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) hx_pos.ne', Real.log_exp]
          have := Real.log_le_log hx_pos hx_hi; linarith only [this, hlogn]
        rw [div_le_div_iff₀ hx_pos (by norm_num)]
        have hx_ge : (9 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (x : ℝ) := by nlinarith only [hx_lo, hs_ge_log2]
        nlinarith only [hlogx, hx_ge, hlogn]
      have hsum_row : ∑ i : Fin k, Real.log (((a i).factorial : ℝ) / (((a i - ∑ j : Fin k, H i j).factorial : ℝ) * (a i : ℝ) ^ (∑ j : Fin k, H i j)))
          ≤ -(∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ))) + (1 / 400 : ℝ) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => log_falling_div_pow_le_neg_g_err (ha_pos i) (hrow i)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) * ((∑ j : Fin k, H i j : ℕ) : ℝ)
            ≤ (1 / 400 : ℝ) * (h : ℝ) := by
          have ha_err : ∀ i : Fin k, 4 * Real.log (Real.exp 1 * (a i : ℝ)) / (a i : ℝ) ≤ 1 / 400 := fun i =>
            herr_coef (a i) (by linarith only [(abs_le.mp (hσ_tame i)).1, ht_s10])
              (by exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (le_of_eq (sum_card_colorClassFinset σ)))
          calc _ ≤ ∑ i : Fin k, (1 / 400 : ℝ) * ((∑ j : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_err i) (Nat.cast_nonneg _)
            _ = (1 / 400 : ℝ) * (h : ℝ) := by rw [← Finset.mul_sum]; congr 1; dsimp only [h]; push_cast; rfl
        linarith only [h1, h2]
      have hsum_col : ∑ j : Fin k, Real.log (((b j).factorial : ℝ) / (((b j - ∑ i : Fin k, H i j).factorial : ℝ) * (b j : ℝ) ^ (∑ i : Fin k, H i j)))
          ≤ -(∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ))) + (1 / 400 : ℝ) * (h : ℝ) := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => log_falling_div_pow_le_neg_g_err (hb_pos j) (hcol j)
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
        have h2 : ∑ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) * ((∑ i : Fin k, H i j : ℕ) : ℝ)
            ≤ (1 / 400 : ℝ) * (h : ℝ) := by
          have hb_err : ∀ j : Fin k, 4 * Real.log (Real.exp 1 * (b j : ℝ)) / (b j : ℝ) ≤ 1 / 400 := fun j =>
            herr_coef (b j) (by linarith only [(abs_le.mp (hτ_tame j)).1, ht_s10])
              (by exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_of_eq (sum_card_colorClassFinset τ₀)))
          calc _ ≤ ∑ j : Fin k, (1 / 400 : ℝ) * ((∑ i : Fin k, H i j : ℕ) : ℝ) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb_err j) (Nat.cast_nonneg _)
            _ = (1 / 400 : ℝ) * (h : ℝ) := by rw [← Finset.mul_sum]; congr 1; dsimp only [h]; rw [Finset.sum_comm]; push_cast; rfl
        linarith only [h1, h2]
      linarith only [hden_ge, hsum_row, hsum_col]
    have hsec := regionIII_secant_decoupling (by omega : 1 ≤ n) a b G Hm ha_pos hb_pos
      (fun i => by have := hrow i; exact le_of_eq_of_le (Finset.sum_congr rfl fun j _ => (hadd i j).symm) this)
      (fun j => by have := hcol j; exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ => (hadd i j).symm) this)
      hmrow hmcol (by rw [show ∑ i, ∑ j, (G i j + Hm i j) = h from by dsimp only [h]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hadd i j).symm]; exact hh_le_n)
      hαG
    dsimp only at hsec
    have hMwt_pos : 0 < M_wt Hm := by
      dsimp only [M_wt]; refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      split_ifs; exact one_pos
      dsimp only [w_cell]
      exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _))
    have hlog_Mwt : Real.log (M_wt Hm)
        = (25 / 10 : ℝ) * (h_med : ℝ)
          + ∑ i : Fin k, ∑ j : Fin k,
              if 0 < Hm i j then
                (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ))
                  - Real.log ((Hm i j).factorial : ℝ)
                  + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
              else 0 := by
      dsimp only [M_wt]
      rw [Real.log_prod fun i _ => ne_of_gt (Finset.prod_pos fun j _ => by
            split_ifs; exact one_pos
            dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)))]
      have hterm : ∀ i : Fin k, Real.log (∏ j : Fin k, if Hm i j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (Hm i j : ℝ)) * w_cell i j (Hm i j))
          = ∑ j : Fin k, ((25 / 10 : ℝ) * (Hm i j : ℝ) + if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ) else 0) := fun i => by
        rw [Real.log_prod fun j _ => ne_of_gt (by
              split_ifs; exact one_pos
              dsimp only [w_cell]; exact mul_pos (Real.exp_pos _) (mul_pos (div_pos (pow_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos) (Real.exp_pos _)) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : Hm i j = 0
        · simp only [h0, ↓reduceIte]; simp
        · have hpos : 0 < Hm i j := Nat.pos_of_ne_zero h0
          simp only [h0, hpos, ↓reduceIte]; dsimp only [w_cell]
          have hμ_ij : (0 : ℝ) < (a i : ℝ) * (b j : ℝ) / (n : ℝ) := div_pos (mul_pos (Nat.cast_pos.mpr (ha_pos i)) (Nat.cast_pos.mpr (hb_pos j))) hn_pos
          have hpow_pos : (0 : ℝ) < ((a i : ℝ) * (b j : ℝ) / (n : ℝ) * Real.exp ε_tot) ^ (Hm i j) := pow_pos (mul_pos hμ_ij (Real.exp_pos _)) _
          have hfac_p : (0 : ℝ) < ((Hm i j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (mul_pos (div_pos hpow_pos hfac_p) (Real.exp_pos _))),
              Real.log_exp, Real.log_mul (ne_of_gt (div_pos hpow_pos hfac_p)) (ne_of_gt (Real.exp_pos _)),
              Real.log_div (ne_of_gt hpow_pos) (ne_of_gt hfac_p), Real.log_pow,
              Real.log_mul (ne_of_gt hμ_ij) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_exp]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; dsimp only [h_med]; push_cast; rfl
    have hsplit_cell :
        (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
              + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)))
        = (∑ i : Fin k, ∑ j : Fin k,
            if 0 < G i j then
              (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
            else 0)
          + (∑ i : Fin k, ∑ j : Fin k,
            if 0 < Hm i j then
              (Hm i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((Hm i j).factorial : ℝ)
                + q_M * ((Hm i j).choose 2 : ℝ) + ε_tot * (Hm i j : ℝ)
            else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [G, Hm, giantOf, medOf]
      by_cases h0 : H i j = 0
      · have h0lt : ¬((85 / 100 : ℝ) * s ≤ (0 : ℝ)) := by linarith only [hs_pos]
        have h0lt' : (0 : ℝ) < (85 / 100 : ℝ) * s := by linarith only [hs_pos]
        have hch0 : (0 : ℕ).choose 2 = 0 := by decide
        simp only [h0, hch0, Nat.cast_zero, h0lt, h0lt', lt_irrefl, ↓reduceIte, zero_mul, Nat.factorial_zero,
          Nat.cast_one, Real.log_one, sub_zero, mul_zero, add_zero]
      · have hpos : 0 < H i j := Nat.pos_of_ne_zero h0
        by_cases hge : (85 / 100 : ℝ) * s ≤ (H i j : ℝ)
        · simp only [hge, not_lt.mpr hge, hpos, lt_irrefl 0, ↓reduceIte, add_zero]
        · simp only [hge, not_le.mp hge, hpos, lt_irrefl 0, ↓reduceIte, zero_add]
    have hG_giants : ∀ i j : Fin k, 0 < G i j → (85 / 100 : ℝ) * s ≤ (G i j : ℝ) ∧ G i j ≤ a i ∧ G i j ≤ b j := by
      intro i j hpos; dsimp only [G, giantOf] at hpos ⊢
      split_ifs at hpos with hge
      · simp only [hge, ↓reduceIte]
        exact ⟨trivial, le_trans (Finset.single_le_sum (f := fun j => H i j) (fun j _ => Nat.zero_le (H i j)) (Finset.mem_univ j)) (hrow i),
          le_trans (Finset.single_le_sum (f := fun i => H i j) (fun i _ => Nat.zero_le (H i j)) (Finset.mem_univ i)) (hcol j)⟩
      · omega
    have hWG := extended_regionIII_giant_weight_le hn hk hqM_pos htcap_nn hεtot_le
      hqs_lo hqs_hi hqtcap_le htcap_s a b hσ_tame hτ_tame G hG_giants hαG
    dsimp only at hWG
    set logWG : ℝ := (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ))
      + ∑ i : Fin k, ∑ j : Fin k,
          if 0 < G i j then
            (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
              + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              - (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) - (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
          else 0
    have hmaster_log :
        Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ)
          ≤ logWG + Real.log (M_wt Hm) - (113 / 1000 : ℝ) * (h_med : ℝ) := by
      have htot_sum : (∑ i : Fin k, ∑ j : Fin k,
            ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)))
          + q_M * (skeletonBadEdges H : ℝ) + ε_tot * (h : ℝ)
          = ∑ i : Fin k, ∑ j : Fin k,
              ((H i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((H i j).factorial : ℝ)
                + q_M * ((H i j).choose 2 : ℝ) + ε_tot * (H i j : ℝ)) := by
        dsimp only [skeletonBadEdges, h]; push_cast
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hrow_eq : ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (a i : ℝ))
          = ∑ i : Fin k, (a i : ℝ) * gFun (((∑ j : Fin k, H i j : ℕ) : ℝ) / (a i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [show ∑ j : Fin k, (G i j + Hm i j) = ∑ j : Fin k, H i j from Finset.sum_congr rfl fun j _ => (hadd i j).symm]
      have hcol_eq : ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, (G i j + Hm i j) : ℕ) : ℝ) / (b j : ℝ))
          = ∑ j : Fin k, (b j : ℝ) * gFun (((∑ i : Fin k, H i j : ℕ) : ℝ) / (b j : ℝ)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show ∑ i : Fin k, (G i j + Hm i j) = ∑ i : Fin k, H i j from Finset.sum_congr rfl fun i _ => (hadd i j).symm]
      rw [hrow_eq, hcol_eq, ← hh_eq] at hsec
      have hG_comb :
          (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (G i j : ℝ) * Real.log ((a i : ℝ) * (b j : ℝ) / (n : ℝ)) - Real.log ((G i j).factorial : ℝ)
                  + q_M * ((G i j).choose 2 : ℝ) + ε_tot * (G i j : ℝ)
              else 0)
            - (∑ i : Fin k, ∑ j : Fin k,
              if 0 < G i j then
                (a i : ℝ) * gFun ((G i j : ℝ) / (a i : ℝ)) + (b j : ℝ) * gFun ((G i j : ℝ) / (b j : ℝ))
              else 0)
            = logWG - (n : ℝ) * gFun ((h_G : ℝ) / (n : ℝ)) := by
        dsimp only [logWG]
        have hsub : ∀ f₁ f₂ : Fin k → Fin k → ℝ,
            (∑ i : Fin k, ∑ j : Fin k, f₁ i j) - (∑ i : Fin k, ∑ j : Fin k, f₂ i j)
              = ∑ i : Fin k, ∑ j : Fin k, (f₁ i j - f₂ i j) := fun f₁ f₂ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
        rw [hsub]; symm; rw [add_sub_cancel_left]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hε_le : (1 / 200 : ℝ) * (h : ℝ) + ε_h * (h : ℝ) ≤ ε_tot * (h : ℝ) := by
        nlinarith only [hεh_tot, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      linarith only [hlog_Pex, hsec, htot_sum, hsplit_cell, hlog_Mwt, hG_comb, hε_le]
    by_cases hhalf : 2 * h ≤ n
    · have hres := hres_half H h rfl hhalf hrow hcol σ' τ' hσ' hτ'
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ)))
          ≤ 3 * Real.exp (logWG + Real.log (M_wt Hm)) := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ))) by
                rw [Real.exp_log hPex_pos]; ring, ← Real.exp_add]; congr 2; ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      rw [Real.exp_add, Real.exp_log hMwt_pos]
      split_ifs with hr0 h2h
      · have hlogWG_0 : logWG ≤ 0 := by have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp1 : Real.exp logWG ≤ 1 := by simpa using Real.exp_le_exp.mpr hlogWG_0
        nlinarith only [hexp1, hMwt_pos]
      · omega
      · have hexp : Real.exp logWG ≤ Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s) :=
          Real.exp_le_exp.mpr (by nlinarith only [hWG.1, show 0 ≤ (r : ℝ) * s by positivity])
        nlinarith only [mul_le_mul_of_nonneg_right hexp hMwt_pos.le]
    · push Not at hhalf
      have hres := hres_large H h rfl hh_le_n hrow hcol σ' τ' hσ' hτ'
      have h1 := le_trans hdec (mul_le_mul_of_nonneg_left hres hPex_pos.le)
      have hprod_le : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))
          ≤ 3 * Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm := by
        have heq1 : P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))
            = 3 * Real.exp (Real.log P_ex + q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) := by
          rw [show P_ex * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))
              = 3 * (Real.exp (Real.log P_ex) * Real.exp (q_M * (skeletonBadEdges H : ℝ) + ε_h * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) by
                rw [Real.exp_log hPex_pos]; ring, ← Real.exp_add]; congr 2; ring
        have heq2 : 3 * Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ)) * M_wt Hm
            = 3 * Real.exp (logWG + Real.log (M_wt Hm) - (113 / 1000 : ℝ) * (h_med : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) := by
          conv_lhs => rhs; rw [← Real.exp_log hMwt_pos]
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmaster_log])) (by norm_num)
      refine le_trans (le_trans h1 hprod_le) ?_
      split_ifs with hr0 h2h
      · omega
      · have hhG0 : h_G = 0 := by
          have hE0 := Finset.card_eq_zero.mp hr0
          dsimp only [h_G]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_contra hne
          have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
          rw [hE0] at hmem; exact Finset.notMem_empty _ hmem
        have hhmed_half : (n : ℝ) / 2 ≤ (h_med : ℝ) := by
          have hR : (n : ℝ) ≤ 2 * (h_med : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * h_med)
          linarith only [hR]
        have hlogWG0 : logWG ≤ 0 := by have h := hWG.1; dsimp only [r] at hr0; rw [hr0] at h; simp at h; exact h
        have hexp_le : Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hlogWG0, hhmed_half, hn_pos])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
      · have hexp_le : Real.exp (logWG + (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ))
            ≤ Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s) := by
          refine Real.exp_le_exp.mpr ?_
          by_cases hmed_big : (1 / 100 : ℝ) * (n : ℝ) ≤ (h_med : ℝ)
          · have hcrush : (1 / 10000 : ℝ) * (n : ℝ) - (113 / 1000 : ℝ) * (h_med : ℝ) ≤ 0 := by nlinarith only [hmed_big, hn_pos]
            nlinarith only [hWG.1, hcrush, show 0 ≤ (r : ℝ) * s by positivity]
          · push Not at hmed_big
            have hhG_49 : (49 / 100 : ℝ) * (n : ℝ) ≤ (h_G : ℝ) := by
              have hR : (n : ℝ) < 2 * ((h_G : ℝ) + (h_med : ℝ)) := by exact_mod_cast (by omega : n < 2 * (h_G + h_med))
              linarith only [hR, hmed_big]
            have hWG_n := hWG.2 hhG_49
            have hrs_le_n : (r : ℝ) * s ≤ (n : ℝ) := by
              have hr_le_k : r ≤ k := by
                set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < G p.1 p.2)
                have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
                  intro p₁ hp₁ p₂ hp₂ heq
                  have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
                  have h2 : 0 < G p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
                  exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1) p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                    p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
                calc r = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
                  _ = k := Fintype.card_fin k
              have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
              have h1 : (r : ℝ) * s ≤ (k : ℝ) * s := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le_k) hs_pos.le
              linarith only [h1, hks]
            nlinarith only [hWG_n, hrs_le_n, hn_pos, (Nat.cast_nonneg h_med : (0 : ℝ) ≤ _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 3)) hMwt_pos.le
  -- Medium-cell generating sum!
  let MedVal : Finset ℕ := insert 0 (Finset.Icc ρ m₂)
  let AllMed : Finset (Fin k → Fin k → ℕ) := Fintype.piFinset fun _i => Fintype.piFinset fun _j => MedVal
  have hMed_prod : ∑ Hm ∈ AllMed, M_wt Hm
      = ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
    dsimp only [AllMed, M_wt]; symm
    calc
      ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m)
          = ∏ i : Fin k, ∏ j : Fin k, ∑ m ∈ MedVal,
              (if m = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            dsimp only [MedVal]
            rw [Finset.sum_insert (by simp only [Finset.mem_Icc, not_and_or, not_le]; left; omega)]
            simp only [↓reduceIte]; congr 1
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm1 := (Finset.mem_Icc.mp hm).1
            simp only [show m ≠ 0 by omega, ↓reduceIte]
      _ = ∏ i : Fin k, ∑ row ∈ Fintype.piFinset (fun _j : Fin k => MedVal),
            ∏ j : Fin k, (if row j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (row j : ℝ)) * w_cell i j (row j)) :=
            Finset.prod_congr rfl fun i _ => prod_sum_eq_sum_piFinset _ _
      _ = ∑ Hm ∈ Fintype.piFinset (fun _i : Fin k => Fintype.piFinset (fun _j : Fin k => MedVal)),
            ∏ i : Fin k, ∏ j : Fin k, (if Hm i j = 0 then (1 : ℝ) else Real.exp ((25 / 10 : ℝ) * (Hm i j : ℝ)) * w_cell i j (Hm i j)) :=
            prod_sum_eq_sum_piFinset _ _
  have hAllMed_le : ∑ Hm ∈ AllMed, M_wt Hm ≤ Real.exp (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [hMed_prod]
    calc
      ∏ i : Fin k, ∏ j : Fin k, (1 + ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m)
          ≤ ∏ i : Fin k, ∏ j : Fin k, Real.exp (∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
            refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by dsimp only [w_cell]; positivity))
              fun i _ => Finset.prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => by dsimp only [w_cell]; positivity))
                fun j _ => by linarith [Real.add_one_le_exp (∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m)]
      _ = Real.exp (∑ i : Fin k, ∑ j : Fin k, ∑ m ∈ Finset.Icc ρ m₂, Real.exp ((25 / 10 : ℝ) * (m : ℝ)) * w_cell i j m) := by
            simp_rw [← Real.exp_sum]
      _ ≤ Real.exp (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := Real.exp_le_exp.mpr hmed_sum
  have hn14_sm : 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10 := by
    have h1 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 20 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
    linarith only [h1]
  have hAllMed_le2 : ∑ Hm ∈ AllMed, M_wt Hm ≤ 2 := by
    refine le_trans hAllMed_le ?_
    have hq := exp_quad_upper_on_interval (u := 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    have hu_nn : 0 ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hq, hn14_sm, hu_nn]
  have hAllMed_ne0 : ∑ Hm ∈ AllMed.erase 0, M_wt Hm ≤ 4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h0_mem : (0 : Fin k → Fin k → ℕ) ∈ AllMed :=
      Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mpr fun _ => Finset.mem_insert_self 0 _
    have hM0 : M_wt 0 = 1 := by dsimp only [M_wt]; simp
    have hsum_eq : ∑ Hm ∈ AllMed, M_wt Hm = M_wt 0 + ∑ Hm ∈ AllMed.erase 0, M_wt Hm := (Finset.add_sum_erase AllMed M_wt h0_mem).symm
    have hq := exp_quad_upper_on_interval (u := 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) (by linarith only [hn14_sm])
    have hu_nn : 0 ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith only [hAllMed_le, hsum_eq, hM0, hq, hn14_sm, hu_nn]
  -- Split `ValidSkel` into `S1A`, `S1B`, and `S2`!
  refine le_trans (Finset.sum_le_sum hskel_bound) ?_
  let isR0 : (Fin k → Fin k → ℕ) → Prop :=
    fun H => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card = 0
  let isHalf : (Fin k → Fin k → ℕ) → Prop :=
    fun H => 2 * ((∑ i, ∑ j, giantOf H i j) + (∑ i, ∑ j, medOf H i j)) ≤ n
  rw [← Finset.sum_filter_add_sum_filter_not ValidSkel isR0]
  have hS1_split :
      ∑ H ∈ ValidSkel.filter isR0,
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      = (∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H))
        + (∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H),
            3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (ValidSkel.filter isR0) isHalf]
    congr 1
    · refine Finset.sum_congr rfl fun H hH => ?_
      obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH; simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
    · refine Finset.sum_congr rfl fun H hH => ?_
      obtain ⟨hH1, hH2⟩ := Finset.mem_filter.mp hH; simp only [(Finset.mem_filter.mp hH1).2, hH2, ↓reduceIte]
  have hmed_inj_r0 : Set.InjOn medOf ((ValidSkel.filter isR0 : Finset _) : Set _) := by
    intro H₁ h₁ H₂ h₂ heq
    have h1V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
    have h2V := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
    have hr1 : isR0 H₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have hr2 : isR0 H₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    have hG0 : ∀ H, isR0 H → ∀ i j, giantOf H i j = 0 := fun H hr i j => by
      by_contra hne
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [Finset.card_eq_zero.mp hr] at hmem; exact Finset.notMem_empty _ hmem
    funext i j
    rw [(hH_props H₁ h1V).2.2.2.2.1 i j, (hH_props H₂ h2V).2.2.2.2.1 i j,
        hG0 H₁ hr1 i j, hG0 H₂ hr2 i j, zero_add, zero_add]
    exact congrFun (congrFun heq i) j
  have hmed_in_AllMed : ∀ H ∈ ValidSkel, medOf H ∈ AllMed := fun H hH =>
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => by
      rcases (hH_props H hH).2.2.2.2.2.2.2.2 i j with h0 | hI
      · exact h0 ▸ Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem hI
  have hCase1A : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, 3 * M_wt (medOf H) ≤ 12 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter isHalf).image medOf ⊆ AllMed.erase 0 := by
      intro Hm hHm; rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      have hHV := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
      have hr0 : isR0 H := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      refine Finset.mem_erase.mpr ⟨?_, hmed_in_AllMed H hHV⟩
      intro hzero; rcases (hH_props H hHV).2.1 with ⟨i, j, hij⟩
      have hG0 : giantOf H i j = 0 := by
        by_contra hne
        have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [Finset.card_eq_zero.mp hr0] at hmem; exact Finset.notMem_empty _ hmem
      have hadd := (hH_props H hHV).2.2.2.2.1 i j
      have hm0 : medOf H i j = 0 := congrFun (congrFun hzero i) j
      omega
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter isHalf, M_wt (medOf H) ≤ ∑ Hm ∈ AllMed.erase 0, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => by
        dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    linarith only [hsum_le, hAllMed_ne0]
  have hCase1B : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H),
        3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
      ≤ 6 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsub : ((ValidSkel.filter isR0).filter (fun H => ¬ isHalf H)).image medOf ⊆ AllMed := by
      intro Hm hHm; rcases Finset.mem_image.mp hHm with ⟨H, hH, rfl⟩
      exact hmed_in_AllMed H (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).1
    have hsum_le : ∑ H ∈ (ValidSkel.filter isR0).filter (fun H => ¬ isHalf H), M_wt (medOf H) ≤ ∑ Hm ∈ AllMed, M_wt Hm := by
      rw [← Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hmed_inj_r0 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun Hm _ _ => by
        dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le hAllMed_le2) (show 0 ≤ 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) by positivity)
    linarith only [hmul]
  have hCase2 :
      ∑ H ∈ ValidSkel.filter (fun H => ¬ isR0 H),
        (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
          else 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
      ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    let S2 := ValidSkel.filter (fun H => ¬ isR0 H)
    have hrew : ∑ H ∈ S2,
          (if isR0 H then if isHalf H then 3 * M_wt (medOf H) else 3 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) * M_wt (medOf H)
            else 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H))
        = ∑ H ∈ S2,
            3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
      Finset.sum_congr rfl fun H hH => by simp only [(Finset.mem_filter.mp hH).2, ↓reduceIte]
    rw [hrew]
    let ValidGiants := S2.image giantOf
    have hpair_inj : Set.InjOn (fun H => (giantOf H, medOf H)) (S2 : Set _) := by
      intro H₁ h₁ H₂ h₂ heq; funext i j
      rw [(hH_props H₁ (Finset.mem_filter.mp h₁).1).2.2.2.2.1 i j, (hH_props H₂ (Finset.mem_filter.mp h₂).1).2.2.2.2.1 i j]
      have hG := congrFun (congrFun (congrArg Prod.fst heq) i) j
      have hM := congrFun (congrFun (congrArg Prod.snd heq) i) j
      dsimp only at hG hM; rw [hG, hM]
    have hsum_prod :
        ∑ H ∈ S2, 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H)
        ≤ (∑ G ∈ ValidGiants, 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card : ℝ) * s))
            * (∑ Hm ∈ AllMed, M_wt Hm) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hsub : S2.image (fun H => (giantOf H, medOf H)) ⊆ ValidGiants ×ˢ AllMed := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨H, hH, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨H, hH, rfl⟩, hmed_in_AllMed H (Finset.mem_filter.mp hH).1⟩
      have himg : ∑ q ∈ S2.image (fun H => (giantOf H, medOf H)),
          3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < q.1 p.1 p.2)).card : ℝ) * s) * M_wt q.2
          = ∑ H ∈ S2, 3 * Real.exp (-(1 / 20 : ℝ) * (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < giantOf H p.1 p.2)).card : ℝ) * s) * M_wt (medOf H) :=
        Finset.sum_image (fun H₁ h₁ H₂ h₂ heq => hpair_inj h₁ h₂ heq)
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (by positivity) ?_
      dsimp only [M_wt]; exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity
    refine le_trans hsum_prod ?_
    let rOf : (Fin k → Fin k → ℕ) → ℕ := fun G => ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => 0 < G p.1 p.2)).card
    have hr_in : ∀ G ∈ ValidGiants, rOf G ∈ Finset.Icc 1 k := by
      intro G hG; rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
      have hr_ne0 : rOf (giantOf H) ≠ 0 := (Finset.mem_filter.mp hH).2
      have hmrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.2.2.2.1
      have hr_le_k : rOf (giantOf H) ≤ k := by
        set E_G : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => 0 < giantOf H p.1 p.2)
        have hinj : Set.InjOn Prod.fst (E_G : Set (Fin k × Fin k)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have h2 : 0 < giantOf H p₁.1 p₂.2 := heq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          exact Prod.ext heq (Finset.card_le_one.mp (hmrow p₁.1) p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        calc rOf (giantOf H) = (E_G.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
          _ = k := Fintype.card_fin k
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr_ne0, hr_le_k⟩
    have hcard_Gr : ∀ r ∈ Finset.Icc 1 k,
        ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) ≤ ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r := by
      intro r _
      let Supp : (Fin k → Fin k → ℕ) → Finset (Fin k × Fin k) := fun G => Finset.univ.filter (fun p => 0 < G p.1 p.2)
      have hS_maps : ∀ G ∈ ValidGiants.filter (fun G => rOf G = r),
          Supp G ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r := fun G hG =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hG).2⟩
      have hfib_S : ∀ S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r,
          ((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)).card ≤ (s_max + 1) ^ r := by
        intro S hS; have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
        let toFun : (Fin k → Fin k → ℕ) → ({p // p ∈ S} → Fin (s_max + 1)) := fun G p =>
          ⟨min (G p.1.1 p.1.2) s_max, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        have hinj : Set.InjOn toFun (((ValidGiants.filter (fun G => rOf G = r)).filter (fun G => Supp G = S)) : Set _) := by
          intro G₁ h₁ G₂ h₂ heq
          have hS1 : Supp G₁ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
          have hS2 : Supp G₂ = S := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
          have hle_smax : ∀ G ∈ ValidGiants, ∀ i j, G i j ≤ s_max := fun G hG i j => by
            rcases Finset.mem_image.mp hG with ⟨H, hH, rfl⟩
            have hrow := (hH_props H (Finset.mem_filter.mp hH).1).2.2.1 i
            have h1 : giantOf H i j ≤ H i j := by dsimp only [giantOf]; split_ifs <;> omega
            exact le_trans h1 (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans hrow (hσ_max i)))
          have hG1V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).1
          have hG2V := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).1
          funext i j
          by_cases hp : (i, j) ∈ S
          · have hval := congrArg Fin.val (congrFun heq ⟨(i, j), hp⟩); dsimp only [toFun] at hval
            rwa [Nat.min_eq_left (hle_smax G₁ hG1V i j), Nat.min_eq_left (hle_smax G₂ hG2V i j)] at hval
          · have h01 : G₁ i j = 0 := by by_contra hne; apply hp; rw [← hS1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            have h02 : G₂ i j = 0 := by by_contra hne; apply hp; rw [← hS2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
            rw [h01, h02]
        have hcard_le := Finset.card_le_card_of_injOn toFun (fun _ _ => Finset.mem_univ _) hinj
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hScard] at hcard_le; exact hcard_le
      have htot_nat : (ValidGiants.filter (fun G => rOf G = r)).card ≤ (k * k).choose r * (s_max + 1) ^ r := by
        rw [Finset.card_eq_sum_card_fiberwise hS_maps]
        calc _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k × Fin k)).powersetCard r, (s_max + 1) ^ r := Finset.sum_le_sum hfib_S
          _ = (k * k).choose r * (s_max + 1) ^ r := by simp [Finset.card_powersetCard, Fintype.card_prod]
      have hchoose_le : ((k * k).choose r : ℝ) ≤ ((k : ℝ) ^ 2) ^ r := by
        have h1 : ((k * k).choose r : ℝ) ≤ ((k * k : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := choose_le_pow_div_factorial (k * k) r
        have h3 := le_trans h1 (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
        rwa [show ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 by push_cast; ring] at h3
      have htotR : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ)
          ≤ ((k * k).choose r : ℝ) * ((s_max : ℝ) + 1) ^ r := by exact_mod_cast htot_nat
      refine le_trans htotR ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    have hbase_tiny : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(1 / 20 : ℝ) * s) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
      have hks_le : (k : ℝ) ^ 2 * ((s_max : ℝ) + 1) ≤ (n : ℝ) ^ (4 : ℝ) := by
        have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        have hs_n : (s_max : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
          have hs_le_n : s ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast hk)
          nlinarith only [hs_max_hi, hs_le_n, hnR]
        have h4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [h4]; exact mul_le_mul (pow_le_pow_left₀ hk_pos.le hk_n 2) hs_n (by positivity) (by positivity)
      have h1 : ((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(1 / 20 : ℝ) * s) ≤ Real.exp (4 * Real.log (n : ℝ) - (1 / 20 : ℝ) * s) := by
        have hrew : (n : ℝ) ^ (4 : ℝ) * Real.exp (-(1 / 20 : ℝ) * s) = Real.exp (4 * Real.log (n : ℝ) - (1 / 20 : ℝ) * s) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
        rw [← hrew]; exact mul_le_mul_of_nonneg_right hks_le (Real.exp_pos _).le
      refine le_trans h1 ?_
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      nlinarith only [hs_ge_log2, hlogn]
    have hGsum : ∑ G ∈ ValidGiants, 3 * Real.exp (-(1 / 20 : ℝ) * (rOf G : ℝ) * s) ≤ 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hr_in]
      calc
        ∑ r ∈ Finset.Icc 1 k, ∑ G ∈ ValidGiants.filter (fun G => rOf G = r),
            3 * Real.exp (-(1 / 20 : ℝ) * (rOf G : ℝ) * s)
            ≤ ∑ _r ∈ Finset.Icc 1 k, 3 * (n : ℝ) ^ (-(10 : ℝ)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hconst : ∑ G ∈ ValidGiants.filter (fun G => rOf G = r), 3 * Real.exp (-(1 / 20 : ℝ) * (rOf G : ℝ) * s)
                  = ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) * (3 * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s)) := by
                rw [Finset.sum_congr rfl fun G hG => by rw [(Finset.mem_filter.mp hG).2], Finset.sum_const, nsmul_eq_mul]
              rw [hconst]
              have hpow : (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) ^ r) * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s)
                  = (((k : ℝ) ^ 2 * ((s_max : ℝ) + 1)) * Real.exp (-(1 / 20 : ℝ) * s)) ^ r := by
                conv_rhs => rw [mul_pow, ← Real.exp_natCast_mul]
                congr 2; ring
              have hle1 : ((ValidGiants.filter (fun G => rOf G = r)).card : ℝ) * Real.exp (-(1 / 20 : ℝ) * (r : ℝ) * s)
                  ≤ ((n : ℝ) ^ (-(10 : ℝ))) ^ r := by
                refine le_trans (mul_le_mul_of_nonneg_right (hcard_Gr r hr) (Real.exp_pos _).le) ?_
                rw [hpow]; exact pow_le_pow_left₀ (by positivity) hbase_tiny r
              have hpow_le : ((n : ℝ) ^ (-(10 : ℝ))) ^ r ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
                have hle_one : (n : ℝ) ^ (-(10 : ℝ)) ≤ 1 := by
                  rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
                  exact (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr (Real.one_le_rpow hn_ge1 (by norm_num))
                exact pow_le_of_le_one (by positivity) hle_one (by omega)
              nlinarith only [hle1, hpow_le]
        _ = ((Finset.Icc 1 k).card : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := by simp
        _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) := by
              have hcard : ((Finset.Icc 1 k).card : ℝ) ≤ (n : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show k + 1 - 1 ≤ n by omega)
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 3 * (n : ℝ) ^ (-(9 : ℝ)) := by
              have hmul : (n : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) = (n : ℝ) ^ (-(9 : ℝ)) := by
                conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; norm_num
              linarith only [hmul, show (n : ℝ) * (3 * (n : ℝ) ^ (-(10 : ℝ))) = 3 * ((n : ℝ) * (n : ℝ) ^ (-(10 : ℝ))) by ring]
    have hmul := mul_le_mul hGsum hAllMed_le2 (Finset.sum_nonneg fun _ _ => by dsimp only [M_wt]; exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs; exact zero_le_one; dsimp only [w_cell]; positivity) (by positivity)
    have h6 : 6 * (n : ℝ) ^ (-(9 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(9 : ℝ)) = (n : ℝ) ^ (-(35 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(35 / 4 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
      nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 4 : ℝ))]
    linarith only [hmul, h6]
  rw [hS1_split]
  have h1B_tiny : 6 * Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hexp_le : Real.exp (-(1 / 20 : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
      have hlog_n : Real.log (n : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
        have hsp : (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have h999 : (20 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
          le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [h1, hsp, h999, Real.rpow_pos_of_pos hn_pos (1 / 1000 : ℝ)]
      linarith only [hlog_n]
    have h6 : 6 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hsp : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ) ^ (-(3 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hinv : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 6 := by
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
      nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 4 : ℝ))]
    linarith only [hexp_le, h6]
  have h14_le : 14 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hsp : (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hinv : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 14 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
    nlinarith only [hsp, hinv, Real.rpow_pos_of_pos hn_pos (-(1 / 20 : ℝ))]
  linarith only [hCase1A, hCase1B, hCase2, h1B_tiny, h14_le]

/-- **Extended-Window Engine 2 Region-III Profile-Average Bound (`≤ n^{-1/20}`):**
Instant instantiation of `extended_regionIII_profile_avg_of_bounds` using the existing
`regionIII_residual_half_bound`, `regionIII_residual_large_bound`, and `regionIII_medium_sum_le`! -/
theorem extended_regionIII_profile_avg_engine2 {n M k s_max : ℕ} {t_cap : ℝ}
    (hn : 10000 ≤ n) (hk : 10 ^ 94 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (htcap_nn : 0 ≤ t_cap)
    (hk_rpow : (n : ℝ) ^ (84 / 100 : ℝ) ≤ (k : ℝ))
    (hs_rpow : (s_max : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ))
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ))
    (hpM_s2 : ((M : ℝ) / (n.choose 2 : ℝ)) * (s_max : ℝ) ^ 2 ≤ (n : ℝ) ^ (16 / 100 : ℝ) / 4000)
    (hqs_lo : 200 ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) / 2 - Real.log (k : ℝ) ≤ 1 / 200)
    (hqtcap_le : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap / 2 ≤ 1 / 100)
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 100000)
    (hsmax_le : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ))
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max) :
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionIII 3 (1 / 4 : ℝ) σ τ then
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G τ))
        else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_pos : 0 < (M : ℝ) / (n.choose 2 : ℝ) := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hpM_sm : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 10000 :=
    le_trans hpM_hi (by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn])
  have hqM_pos : 0 < -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) := by
    linarith only [log_one_sub_le (show (M : ℝ) / (n.choose 2 : ℝ) < 1 by linarith only [hpM_sm]), hpM_pos]
  have hn04 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans hn001 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (4 / 100 : ℝ) :=
    le_trans (by nlinarith only [hlog2_rpow, hlogn]) (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have htcap_le_smax : t_cap ≤ (s_max : ℝ) := by
    -- Pick any color class `0` of `σ`: `s - t_cap ≤ a 0 ≤ s_max` and `t_cap ≤ s / 100000` ⇒ `t_cap ≤ s_max`!
    have h0 := (abs_le.mp (hσ_tame ⟨0, by omega⟩)).1
    have h1 : ((colorClassFinset σ ⟨0, by omega⟩).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hσ_max ⟨0, by omega⟩
    have hs_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_pos (Nat.cast_pos.mpr (by omega))
    linarith only [h0, h1, htcap_s, hs_pos]
  refine extended_regionIII_profile_avg_of_bounds (ρ := 3) (ε_h := 1 / 200) (ε_tot := 1 / 100)
    hn (by omega) hkn hM_lt le_rfl hlogn hn001 hlog2_rpow hpM_pos hpM_sm hqs_lo hqs_hi hqtcap_le
    htcap_nn htcap_s hs_ge_log2 hsmax_le (by norm_num) (by norm_num) (by omega)
    σ τ₀ hσ_tame hτ_tame hσ_max hτ_max ?_ ?_ ?_
  · intro H h hh_eq hhalf hrow hcol σ' τ' hσ' hτ'
    have hres := regionIII_residual_half_bound hn (by omega) hM1 hM_lt hs_max hhalf htcap_nn htcap_le_smax
      hs_rpow (by linarith only [hlogn]) hn04 hlog_rpow hpM_hi hpM_s2 σ τ₀ hσ_tame hτ_tame hσ_max hτ_max
      H hh_eq hrow hcol σ' τ' hσ' hτ'
    dsimp only at hres
    refine le_trans (le_of_eq ?_) (le_trans hres (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
    · congr 1; refine Finset.sum_congr rfl fun π' _ => ?_
      have hiff : isRegionI 3 σ' (fun w => τ' (π' w)) ↔ ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 := by
        unfold isRegionI; constructor <;> intro ha i j <;> have := ha i j <;> omega
      simp only [hiff]
    · have hinv : 1 / Real.log (n : ℝ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hlogn])
      nlinarith only [hinv, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
  · intro H h hh_eq hh_le hrow hcol σ' τ' hσ' hτ'
    have hres := regionIII_residual_large_bound hn hM_lt hs_max hh_le hs_rpow (by linarith only [hlogn]) hn04 hpM_hi
      σ τ₀ hσ_max hτ_max H hh_eq hrow hcol σ' τ' hσ' hτ'
    dsimp only at hres
    refine le_trans (le_of_eq ?_) (le_trans hres (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
    · congr 1; refine Finset.sum_congr rfl fun π' _ => ?_
      have hiff : isRegionI 3 σ' (fun w => τ' (π' w)) ↔ ∀ i j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j ≤ 2 := by
        unfold isRegionI; constructor <;> intro ha i j <;> have := ha i j <;> omega
      simp only [hiff]
    · have hinv1 : 1 / Real.log (n : ℝ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hlogn])
      have hinv2 : 2 / Real.log (n : ℝ) ≤ 1 / 10000 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn]
      nlinarith only [hinv1, hinv2, (Nat.cast_nonneg h : (0 : ℝ) ≤ _), hn_pos]
  · dsimp only
    have hmed := regionIII_medium_sum_le hn hk hkn hs_max hqM_pos (by norm_num : (0 : ℝ) ≤ 1 / 100) le_rfl
      hk_rpow hs_rpow hsmax_le (by linarith only [hqs_hi]) (by linarith only [hlogn]) hn001
      (by nlinarith only [hs_ge_log2, hlogn])
      (fun i => (colorClassFinset σ i).card) (fun j => (colorClassFinset τ₀ j).card) hσ_max hτ_max
    dsimp only at hmed
    refine le_trans ?_ hmed
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ _)])) ?_
    positivity

set_option maxHeartbeats 1000000 in
/-- **Extended Engine 1 Residual-Half Bound (`2 * h ≤ n`, raised cutoff `ρ_D`):**
Generalizes `regionIII_residual_half_bound_engine1` to `ρ_D = extendedCutoff n s_max c_val`
by calling `extended_engine1_dp_single`! -/
theorem extended_regionIII_residual_half_bound_engine1 {n M k s_max h : ℕ} {t_cap c_val : ℝ}
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max) (hh_half : 2 * h ≤ n)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_lo : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (htcap_nn : 0 ≤ t_cap) (htcap_sq : t_cap ^ 2 ≤ 3 * Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (10 * Real.log (n : ℝ)))
    (hs_max_lo : (n : ℝ) / (k : ℝ) ≤ (s_max : ℝ))
    (hs_max_add : (s_max : ℝ) ≤ (n : ℝ) / (k : ℝ) + t_cap)
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (_hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ)
    (hh_eq : h = ∑ i : Fin k, ∑ j : Fin k, H i j)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let ρ := extendedCutoff n s_max c_val
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)) := by
  intro N F₁ F₂ p_M q_M ρ
  let n' : ℕ := n - h
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < s := div_pos hn_pos hk_pos
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 14 / 100 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have ht_s10 : t_cap ≤ (1 / 10 : ℝ) * s := by
    have h1 := (le_div_iff₀ (show 0 < 10 * Real.log (n : ℝ) by positivity)).mp htcap_s
    nlinarith only [h1, hlogn, htcap_nn]
  have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * s := by linarith only [hs_max_add, ht_s10]
  have hs_max_le_n23 : (s_max : ℝ) ≤ 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [hqs_hi, hlogk_le, hlogn])
    have h2 : 3 * Real.log (n : ℝ) / q_M ≤ 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hpM_lo hqM_ge_p)
    have h3 : 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).ne']; ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hs_max_hi, h1, h2, h3, hpos,
      show 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 6 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 10 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h1 := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
    linarith only [h1, hqs_hi, hlogk_le, hlogn]
  have hs_div_n : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
        = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
    exact hs_max_le_n23
  have hn13_inv : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hps_sn : p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) ≤ 40 / (10 : ℝ) ^ 12 := by
    have h1 := mul_le_mul hps_le hs_div_n (by positivity) (by positivity)
    have h2 : 4 * Real.log (n : ℝ) * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
        = 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by field_simp [hlogn_pos.ne']; ring
    linarith only [h1, h2, hn13_inv]
  have hp_s2 : p_M * (s_max : ℝ) ^ 2 ≤ (1 / (10 : ℝ) ^ 10) * (n : ℝ) := by
    have h1 : p_M * (s_max : ℝ) ^ 2 = (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (n : ℝ) := by field_simp [hn_pos.ne']
    rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith only [hps_sn]) hn_pos.le
  -- Bound `F₁`, `F₂`, `M`, `c₀ := skeletonBadEdges H`!
  have hF_bound : ∀ ρ₀ : Fin n → Fin k, (∀ c, (colorClassFinset ρ₀ c).card ≤ s_max) →
      ((monoEdges ρ₀).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ₀ hρ₀ => by
    rw [card_monoEdges ρ₀]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]
      have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ₀ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n32 : (s_max : ℝ) ≤ (n : ℝ) / 32 := by
    have h1 : (s_max : ℝ) / (n : ℝ) ≤ 1 / 32 := by
      have h10 : 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) ≤ 10 * (1 / (10 : ℝ) ^ 12) / 1 :=
        div_le_div₀ (by positivity) (by linarith only [hn13_inv]) zero_lt_one (by linarith only [hlogn])
      linarith only [hs_div_n, h10]
    exact (div_le_iff₀ hn_pos).mp h1 |> fun h => by linarith only [h]
  have hF1_N16 : (F₁ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF1_le, hsmax_n32, hN_ge, hn_pos]
  have hF2_N16 : (F₂ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF2_le, hsmax_n32, hN_ge, hn_pos]
  have hM_N16 : (M : ℝ) ≤ (N : ℝ) / 16 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hsumF_le : F₁ + F₂ + M ≤ N := by
    exact_mod_cast (show ((F₁ + F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N16, hF2_N16, hM_N16, hN_pos])
  set c₀ : ℕ := skeletonBadEdges H
  have hc₀_le_F1 : c₀ ≤ F₁ := by
    dsimp only [c₀, skeletonBadEdges, F₁]; rw [card_monoEdges σ]
    exact Finset.sum_le_sum fun i _ => le_trans (sum_choose_two_le_ext Finset.univ (fun j => H i j)) (Nat.choose_le_choose 2 (hH_row i))
  have hc₀_le_F2 : c₀ ≤ F₂ := by
    dsimp only [c₀, skeletonBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => le_trans (sum_choose_two_le_ext Finset.univ (fun i => H i j)) (Nat.choose_le_choose 2 (hH_col j))
  have hc₀_le_hs : (c₀ : ℝ) ≤ (h : ℝ) * (s_max : ℝ) / 2 := by
    dsimp only [c₀, skeletonBadEdges]; push_cast
    have h1 : ∑ i : Fin k, ∑ j : Fin k, ((H i j).choose 2 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [choose_two_cast]
      have hH_le : H i j ≤ s_max := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (le_trans (hH_row i) (hσ_max i))
      have hHR : (H i j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hH_le
      nlinarith only [hHR, (Nat.cast_nonneg (H i j) : (0 : ℝ) ≤ _)]
    have htot : ∑ i : Fin k, ∑ j : Fin k, (H i j : ℝ) * (s_max : ℝ) / 2 = (h : ℝ) * (s_max : ℝ) / 2 := by
      rw [hh_eq]; push_cast; simp_rw [← Finset.sum_div, ← Finset.sum_mul]
    linarith only [h1, htot]
  set M_tan : ℕ := N - F₁ - F₂ + c₀ + 1
  set θ : ℝ := Real.log ((M_tan : ℝ) / ((M_tan - M : ℕ) : ℝ))
  have hMtan_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M_tan : ℝ) := by
    have hR : 3 * (N : ℝ) ≤ 4 * (M_tan : ℝ) := by
      have hF4 : 4 * (F₁ + F₂) ≤ N := by exact_mod_cast (show (4 * ((F₁ : ℝ) + (F₂ : ℝ))) ≤ (N : ℝ) by linarith only [hF1_N16, hF2_N16, hN_pos])
      exact_mod_cast (show 3 * N ≤ 4 * M_tan by dsimp only [M_tan]; omega)
    linarith only [hR]
  have hMtan_le : (M_tan : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show M_tan ≤ N + 1 by dsimp only [M_tan]; omega)
  have hMtan_pos : (0 : ℝ) < (M_tan : ℝ) := by linarith only [hMtan_ge, hN_pos]
  have hMtanm_pos : (0 : ℝ) < ((M_tan - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < M_tan - M by dsimp only [M_tan]; omega)
  have hθ_eq : θ = -Real.log (1 - (M : ℝ) / (M_tan : ℝ)) := by
    dsimp only [θ]
    have hrew : 1 - (M : ℝ) / (M_tan : ℝ) = ((M_tan - M : ℕ) : ℝ) / (M_tan : ℝ) := by
      rw [Nat.cast_sub (by dsimp only [M_tan]; omega)]; field_simp [hMtan_pos.ne']
    rw [hrew, Real.log_div hMtanm_pos.ne' hMtan_pos.ne', Real.log_div hMtan_pos.ne' hMtanm_pos.ne']; ring
  have hMMtan_le : (M : ℝ) / (M_tan : ℝ) ≤ (4 / 3 : ℝ) * p_M := by
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (3 / 4 : ℝ) * (N : ℝ)) hMtan_ge
    linarith only [h1, show (M : ℝ) / ((3 / 4 : ℝ) * (N : ℝ)) = (4 / 3 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hMMtan_ge : (1 / 2 : ℝ) * p_M ≤ (M : ℝ) / (M_tan : ℝ) := by
    have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by nlinarith only [hnR]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) hMtan_pos (show (M_tan : ℝ) ≤ 2 * (N : ℝ) by linarith only [hMtan_le, hN_ge, h1n2])
    linarith only [h1, show (M : ℝ) / (2 * (N : ℝ)) = (1 / 2 : ℝ) * p_M by dsimp only [p_M]; ring]
  have hθ_lo : (1 / 2 : ℝ) * p_M ≤ θ := by
    rw [hθ_eq]; linarith only [log_one_sub_le (show (M : ℝ) / (M_tan : ℝ) < 1 by linarith only [hMMtan_le, hpM_sm]), hMMtan_ge]
  have hθ_hi : θ ≤ 2 * p_M := by
    rw [hθ_eq]
    have h1 := le_log_one_sub_quad (show 0 ≤ (M : ℝ) / (M_tan : ℝ) by positivity) (by linarith only [hMMtan_le, hpM_sm])
    have hx : (M : ℝ) / (M_tan : ℝ) ≤ 1 / 2 := by linarith only [hMMtan_le, hpM_sm]
    nlinarith only [h1, hMMtan_le, hx, show 0 ≤ (M : ℝ) / (M_tan : ℝ) by positivity]
  have havg_le :
      (∑ π' : Equiv.Perm (Fin n'),
          if isRegionI ρ σ' (fun w => τ' (π' w)) then
            hypergeomOverlapRatio N M F₁ F₂ (c₀ + overlapBadEdges σ' (fun w => τ' (π' w)))
          else 0) / (n'.factorial : ℝ)
        ≤ hypergeomOverlapRatio N M F₁ F₂ c₀
            * ((∑ π' : Equiv.Perm (Fin n'),
                  if isRegionI ρ σ' (fun w => τ' (π' w)) then
                    Real.exp (θ * (overlapBadEdges σ' (fun w => τ' (π' w)) : ℝ))
                  else 0) / (n'.factorial : ℝ)) := by
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun π' _ => ?_) (Nat.cast_nonneg _)
    split_ifs
    · have henv := (hypergeom_overlap_global_tangent_envelope (N := N) (m := M) (F₁ := F₁) (F₂ := F₂)
        (by omega) (by omega) c₀ (c₀ + overlapBadEdges σ' (fun w => τ' (π' w)))).2
      refine le_trans henv (le_of_eq ?_)
      dsimp only [θ, M_tan]; congr 2; push_cast; ring
    · simp only [mul_zero, le_rfl]
  have hσ'_hi : ∀ i : Fin k, (colorClassFinset σ' i).card ≤ s_max := fun i => by rw [hσ' i]; exact le_trans (Nat.sub_le _ _) (hσ_max i)
  have hτ'_hi : ∀ j : Fin k, (colorClassFinset τ' j).card ≤ s_max := fun j => by rw [hτ' j]; exact le_trans (Nat.sub_le _ _) (hτ_max j)
  have hdef_sum : ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ' i).card : ℝ))
      ≤ ((n - n' : ℕ) : ℝ) := by
    have hnn' : n - n' = h := by dsimp only [n']; omega
    rw [hnn']
    calc
      ∑ i : Fin k, max (0 : ℝ) ((s_max : ℝ) - 2 * t_cap - ((colorClassFinset σ' i).card : ℝ))
          ≤ ∑ i : Fin k, ((∑ j : Fin k, H i j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hσ' i, Nat.cast_sub (hH_row i)]
            refine max_le (Nat.cast_nonneg _) ?_
            linarith only [hs_max_add, (abs_le.mp (hσ_tame i)).1]
      _ = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
  have hktop_le : (((Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ' i).card < s_max)).card : ℝ)
      * ((s_max : ℝ) / 2) ≤ ((n - n' : ℕ) : ℝ) := by
    have hnn' : n - n' = h := by dsimp only [n']; omega
    rw [hnn']
    set Top := (Finset.univ : Finset (Fin k)).filter (fun i => 4 * (colorClassFinset σ' i).card < s_max)
    calc
      (Top.card : ℝ) * ((s_max : ℝ) / 2)
          = ∑ _i ∈ Top, ((s_max : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Top, ((∑ j : Fin k, H i j : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt : 4 * ((colorClassFinset σ' i).card : ℝ) < (s_max : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hi).2
            rw [hσ' i, Nat.cast_sub (hH_row i)] at hlt
            have ha_lo : (9 / 10 : ℝ) * s ≤ ((colorClassFinset σ i).card : ℝ) := by
              linarith only [(abs_le.mp (hσ_tame i)).1, ht_s10]
            have ha_ge : (3 / 4 : ℝ) * (s_max : ℝ) ≤ ((colorClassFinset σ i).card : ℝ) := by
              nlinarith only [ha_lo, hs_max_hi, hs_pos]
            linarith only [hlt, ha_ge]
      _ ≤ ∑ i : Fin k, ((∑ j : Fin k, H i j : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = (h : ℝ) := by rw [hh_eq]; push_cast; rfl
  have hdp := extended_engine1_dp_single (n := n) (n' := n') (k := k) (s_max := s_max)
    (t := θ) (t_cap := t_cap) (c_val := c_val)
    hn (by dsimp only [n']; omega) (Nat.sub_le n h) hk94 hkn hlogn hn001 hlog2_rpow hc1 hc_hi hk_lo hk_hi
    (by linarith only [hθ_lo, hpM_lo]) (by linarith only [hθ_hi, hpM_hi, Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))])
    (by
      have hq_101 : q_M ≤ (101 / 100 : ℝ) * p_M := by
        dsimp only [q_M]; have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h1, hpM_pos, hpM_sm]
      have h1 : (49 / 100 : ℝ) * q_M ≤ θ := by nlinarith only [hθ_lo, hq_101, hpM_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      have hc_pos : 0 < c_val := by linarith only [hc1]
      have hpos_div : 0 ≤ Real.log (n : ℝ) / c_val := div_nonneg hlogn_pos.le hc_pos.le
      nlinarith only [h2, hqs_lo, hpos_div,
        show (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val = (55 / 100 : ℝ) * (Real.log (n : ℝ) / c_val) by ring,
        show (1 / 4 : ℝ) * Real.log (n : ℝ) / c_val = (1 / 4 : ℝ) * (Real.log (n : ℝ) / c_val) by ring])
    (by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hθ_hi (show 2 * p_M ≤ 2 * q_M by linarith only [hqM_ge_p])) hs_pos.le
      linarith only [h1, hqs_hi, hlogk_le, hlogn])
    hs_max_lo hs_max_hi htcap_nn htcap_sq σ' τ' hσ'_hi hτ'_hi hdef_sum hktop_le
  dsimp only at hdp
  have hnn_eq : n - n' = h := by dsimp only [n']; omega
  rw [hnn_eq] at hdp
  have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
    unfold hypergeomOverlapRatio
    have h1 : 0 < ((N - F₁ - F₂ + c₀).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : 0 < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h3 : 0 < ((N - F₁).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4 : 0 < ((N - F₂).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  -- Combine `hypergeomOverlapRatio N M F₁ F₂ c₀` with `exp((exp θ - 1) * λ')`!
  set lam : ℝ := (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
  set lam' : ℝ := ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) / (n'.choose 2 : ℝ)
  have hF4_N : 4 * (F₁ + F₂) ≤ N := by
    exact_mod_cast (show (4 * ((F₁ : ℝ) + (F₂ : ℝ))) ≤ (N : ℝ) by linarith only [hF1_N16, hF2_N16, hN_pos])
  have hM2_N : 2 * M ≤ N := by
    exact_mod_cast (show (2 * (M : ℝ)) ≤ (N : ℝ) by linarith only [hM_N16, hN_pos])
  have hN_ge1 : 1 ≤ N := by dsimp only [N]; exact Nat.choose_pos (by omega)
  have hlam_le : lam ≤ (s_max : ℝ) ^ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  have hM_div_Nm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
    have hNM : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16, hN_pos]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hNM
    linarith only [h1, show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
  have hMtanm_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M_tan - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by dsimp only [M_tan]; omega)]; linarith only [hMtan_ge, hM_N16]
  -- Error 1: `log R(c₀) - θ * c₀ + lam * (exp θ - 1) ≤ 1 / 10 + (1 / 500) * h` (2-case split on `c₀ ≤ lam` vs `lam < c₀`)!
  have hcancel_le : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀) - θ * (c₀ : ℝ) + lam * (Real.exp θ - 1)
      ≤ 1 / 10 + (1 / 500 : ℝ) * (h : ℝ) := by
    by_cases hclam : (c₀ : ℝ) ≤ lam
    · have hsh := hypergeom_poisson_mgf_cancellation_sharp (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
        hN_ge1 hF4_N hM2_N hc₀_le_F1 hc₀_le_F2 hclam
      dsimp only at hsh
      have hF12_div : ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hF1_le, hF2_le, hN_ge, hsmax_pos, hn_pos]
      have hsum_div : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) + p_M := by
        have : ((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ) = ((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ) + p_M := by dsimp only [p_M]; ring
        linarith only [this, hF12_div]
      have hs3 : (s_max : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 1000 / (Real.log (n : ℝ)) ^ 3 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_max_le_n23 3
        have h2 : (10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) ^ 3 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 := by
          rw [div_pow, mul_pow, show (10 : ℝ) ^ 3 = 1000 by norm_num,
            show ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num]
        rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
        linarith only [h1, h2, show 1000 / (Real.log (n : ℝ)) ^ 3 * (n : ℝ) ^ 2 = 1000 * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 3 by ring]
      have hterm1 : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
            * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ)) ≤ 1 / 20 := by
        have hcomb : 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * (((F₁ : ℝ) + (F₂ : ℝ)) / (N : ℝ))
              * (((F₁ : ℝ) + (F₂ : ℝ) + (M : ℝ)) / (N : ℝ))
            ≤ 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M) := by
          have ha := mul_le_mul (show 40 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 80 * p_M by linarith only [hM_div_Nm])
            hlam_le (by dsimp only [lam]; positivity) (by positivity)
          exact mul_le_mul (mul_le_mul ha hF12_div (by positivity) (by positivity)) hsum_div (by positivity) (by positivity)
        have hA : 1280 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2) ≤ 1 / 40 := by
          have hm := mul_le_mul (show 1280 * (p_M * (s_max : ℝ)) ≤ 5120 * Real.log (n : ℝ) by linarith only [hps_le])
            hs3 (by positivity) (by positivity)
          have hcan : 5120 * Real.log (n : ℝ) * (1000 / (Real.log (n : ℝ)) ^ 3) = 5120000 / (Real.log (n : ℝ)) ^ 2 := by
            field_simp [hlogn_pos.ne']; ring
          have hdiv : 5120000 / (Real.log (n : ℝ)) ^ 2 ≤ 1 / 40 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (by norm_num)]; nlinarith only [hlogn]
          linarith only [hm, hcan, hdiv]
        have hB : 320 * (p_M * (s_max : ℝ)) * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) ≤ 1 / 40 := by
          have h1 : 320 * (p_M * (s_max : ℝ)) * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)))
              ≤ 320 * (4 * Real.log (n : ℝ)) * (40 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
            have ha := mul_le_mul hps_le hs_div_n (by positivity) (by positivity)
            have h2 : 4 * Real.log (n : ℝ) * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
                = 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by field_simp [hlogn_pos.ne']; ring
            have hb : p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) ≤ 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith only [ha, h2]
            exact mul_le_mul (by linarith only [hps_le]) hb (by positivity) (by positivity)
          have hlog_r : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hlog2_rpow, hlogn]
          have hprod : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
            have ha := mul_le_mul_of_nonneg_right hlog_r (Real.rpow_pos_of_pos hn_pos (-(1 / 3 : ℝ))).le
            have hsp : (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
            have hinv : (n : ℝ) ^ (-(1 / 3 - 1 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
              rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
              refine one_div_le_one_div_of_le (by positivity) ?_
              have h2 := pow_le_pow_left₀ (by positivity) hn001 2
              have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
              linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 - 1 / 1000 by norm_num),
                show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
            linarith only [ha, hsp, hinv]
          linarith only [h1, hprod,
            show 320 * (4 * Real.log (n : ℝ)) * (40 * (n : ℝ) ^ (-(1 / 3 : ℝ)))
              = 51200 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) by ring]
        linarith only [hcomb, hA, hB,
          show 80 * p_M * (s_max : ℝ) ^ 2 * (4 * (s_max : ℝ) / (n : ℝ)) * (4 * (s_max : ℝ) / (n : ℝ) + p_M)
            = 1280 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) ^ 3 / (n : ℝ) ^ 2)
              + 320 * (p_M * (s_max : ℝ)) * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
      have hterm2 : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam * ((c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ))
          ≤ 1 / 20 + (1 / 500 : ℝ) * (h : ℝ) := by
        have ha : 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) * lam ≤ 8 * p_M * (s_max : ℝ) ^ 2 := by
          have := mul_le_mul (show 4 * ((M : ℝ) / ((N - M : ℕ) : ℝ)) ≤ 8 * p_M by linarith only [hM_div_Nm])
            hlam_le (by dsimp only [lam]; positivity) (by positivity)
          linarith only [this]
        have hb : (c₀ : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ 2 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 := by
          have h1 : (c₀ : ℝ) / (N : ℝ) ≤ (h : ℝ) * (s_max : ℝ) / 2 / ((n : ℝ) ^ 2 / 4) :=
            div_le_div₀ (by positivity) hc₀_le_hs (by positivity) hN_ge
          have h2 : 1 / (N : ℝ) ≤ 1 / ((n : ℝ) ^ 2 / 4) := one_div_le_one_div_of_le (by positivity) hN_ge
          linarith only [h1, h2, show (h : ℝ) * (s_max : ℝ) / 2 / ((n : ℝ) ^ 2 / 4) = 2 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) ^ 2 by ring,
            show (1 : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 / (n : ℝ) ^ 2 by ring]
        have hmul := mul_le_mul ha hb (by positivity) (by positivity)
        have hC1 : 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * ((s_max : ℝ) / (n : ℝ)) * (h : ℝ) ≤ (1 / 500 : ℝ) * (h : ℝ) := by
          have hsn1 : (s_max : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hsmax_n32, hn_pos]
          have h1 : 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * ((s_max : ℝ) / (n : ℝ)) ≤ 1 / 500 := by
            have ha : 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) ≤ 1 / 500 := by linarith only [hps_sn]
            nlinarith only [ha, hsn1, show 0 ≤ p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) by positivity]
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg h)
        have hC2 : 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) / (n : ℝ) ≤ 1 / 20 := by
          have h1 : 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) ≤ 32 * (40 / (10 : ℝ) ^ 12) := by
            linarith only [hps_sn, show 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ))
              = 32 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
          have h2 : 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) / (n : ℝ) ≤ 32 * (40 / (10 : ℝ) ^ 12) / 1 :=
            div_le_div₀ (by positivity) h1 zero_lt_one hn_ge1
          linarith only [h2]
        linarith only [hmul, hC1, hC2,
          show 8 * p_M * (s_max : ℝ) ^ 2 * (2 * (s_max : ℝ) * (h : ℝ) / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2)
            = 16 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * ((s_max : ℝ) / (n : ℝ)) * (h : ℝ)
              + 32 * (p_M * (s_max : ℝ)) * ((s_max : ℝ) / (n : ℝ)) / (n : ℝ) by ring]
      linarith only [hsh, hterm1, hterm2]
    · push Not at hclam
      have hcb := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
        hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
      dsimp only at hcb
      have hlam_sh : lam ≤ (h : ℝ) * (s_max : ℝ) / 2 := le_trans hclam.le hc₀_le_hs
      have hM_F12 : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M_tan - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
          ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        have hNM : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16]
        have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M_tan - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by
          have := mul_le_mul hMtanm_ge hNM (by positivity) (by positivity); linarith only [this]
        have h1 : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M_tan - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
            ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (Nat.cast_nonneg M))
            (by positivity) hden
        have h2 : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2)
            = 4 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
        have h3 : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * p_M by positivity)
        linarith only [h1, h2, h4, show 4 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 16 * p_M * (s_max : ℝ) / (n : ℝ) by ring]
      have hT1 : lam * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M_tan - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
          ≤ (1 / 1000 : ℝ) * (h : ℝ) := by
        have h1 := mul_le_mul hlam_sh hM_F12 (by positivity) (by positivity)
        have h2 : (h : ℝ) * (s_max : ℝ) / 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ))
            = 8 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (h : ℝ) := by ring
        nlinarith only [h1, h2, hps_sn, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      have hT2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ))
          ≤ (1 / 1000 : ℝ) * (h : ℝ) := by
        have hF1_N : (F₁ : ℝ) / (N : ℝ) ≤ 2 * (s_max : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hF1_le, hN_ge, hsmax_pos, hn_pos]
        have h1 : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ (2 * (s_max : ℝ) / (n : ℝ)) * ((h : ℝ) * (s_max : ℝ) / 2) := by
          rw [mul_div_right_comm]; exact mul_le_mul hF1_N hc₀_le_hs (Nat.cast_nonneg c₀) (by positivity)
        have h2 := mul_le_mul hM_div_Nm h1 (by positivity) (by positivity)
        have h3 : 2 * p_M * (2 * (s_max : ℝ) / (n : ℝ) * ((h : ℝ) * (s_max : ℝ) / 2))
            = 2 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (h : ℝ) := by ring
        nlinarith only [h2, h3, hps_sn, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      linarith only [hcb, hT1, hT2]
  -- Error 2: `(θ - q_M) * c₀ ≤ (1 / 500) * h`!
  have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
    by_cases hM0_N : M_tan ≤ N
    · have h1m_pos : 0 < 1 - p_M := by linarith only [hpM_sm]
      have hrew : θ - q_M = Real.log (((M_tan : ℝ) / ((M_tan - M : ℕ) : ℝ)) * (1 - p_M)) := by
        dsimp only [θ, q_M]
        rw [Real.log_mul (ne_of_gt (div_pos hMtan_pos hMtanm_pos)) h1m_pos.ne']; ring
      rw [hrew]
      have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hMtan_pos hMtanm_pos) h1m_pos)
      have hdiff_id : ((M_tan : ℝ) / ((M_tan - M : ℕ) : ℝ)) * (1 - p_M) - 1
          = (M : ℝ) * ((N : ℝ) - (M_tan : ℝ)) / (((M_tan - M : ℕ) : ℝ) * (N : ℝ)) := by
        have hc : ((M_tan - M : ℕ) : ℝ) = (M_tan : ℝ) - (M : ℝ) := Nat.cast_sub (by dsimp only [M_tan]; omega)
        dsimp only [p_M]; rw [hc]; field_simp [show (M_tan : ℝ) - (M : ℝ) ≠ 0 by linarith only [hMtanm_pos, hc], hN_pos.ne']; ring
      have hNM0 : (N : ℝ) - (M_tan : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
        have hc : (M_tan : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M_tan]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hc, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have h1 : (M : ℝ) * ((N : ℝ) - (M_tan : ℝ)) / (((M_tan - M : ℕ) : ℝ) * (N : ℝ))
          ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (Nat.cast_nonneg M))
          (by positivity) (mul_le_mul_of_nonneg_right hMtanm_ge hN_pos.le)
      have h2 : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ))
          = 2 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
      have h3 : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * p_M by positivity)
      have h5 : 0 ≤ p_M * (s_max : ℝ) / (n : ℝ) := by positivity
      linarith only [hlog, hdiff_id, h1, h2, h4, h5,
        show 2 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 8 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring,
        show 16 * p_M * (s_max : ℝ) / (n : ℝ) = 16 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring]
    · push Not at hM0_N
      have hle : θ ≤ q_M := by
        rw [hθ_eq]; dsimp only [q_M]
        have h1 : (M : ℝ) / (M_tan : ℝ) ≤ p_M := by
          dsimp only [p_M]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hN_pos (by exact_mod_cast hM0_N.le)
        have h2 := Real.log_le_log (show 0 < 1 - p_M by linarith only [hpM_sm]) (show 1 - p_M ≤ 1 - (M : ℝ) / (M_tan : ℝ) by linarith only [h1])
        linarith only [h2]
      have : 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by positivity
      linarith only [hle, this]
  have hθq_c₀ : (θ - q_M) * (c₀ : ℝ) ≤ (1 / 500 : ℝ) * (h : ℝ) := by
    by_cases hpos : 0 ≤ θ - q_M
    · have h1 := mul_le_mul hθ_sub_q hc₀_le_hs (Nat.cast_nonneg c₀) (by positivity)
      have h2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((h : ℝ) * (s_max : ℝ) / 2)
          = 8 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (h : ℝ) := by ring
      nlinarith only [h1, h2, hps_sn, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
    · push Not at hpos
      have h1 : (θ - q_M) * (c₀ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpos.le (Nat.cast_nonneg c₀)
      have : (0 : ℝ) ≤ (1 / 500 : ℝ) * (h : ℝ) := by positivity
      linarith only [h1, this]
  -- Error 3: `(lam' - lam) * (exp θ - 1) ≤ (1 / 500) * h` (clean 15-line proof via `F₁' F₂' ≤ F₁ F₂`)!
  have hlam_diff_le : (lam' - lam) * (Real.exp θ - 1) ≤ (1 / 500 : ℝ) * (h : ℝ) := by
    have hF1'_le : ((monoEdges σ').card : ℝ) ≤ (F₁ : ℝ) := by
      dsimp only [F₁]; rw [card_monoEdges σ', card_monoEdges σ]; push_cast
      exact Finset.sum_le_sum fun i _ => by rw [hσ' i]; exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le _ _)
    have hF2'_le : ((monoEdges τ').card : ℝ) ≤ (F₂ : ℝ) := by
      dsimp only [F₂]; rw [card_monoEdges τ', card_monoEdges τ₀]; push_cast
      exact Finset.sum_le_sum fun j _ => by rw [hτ' j]; exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le _ _)
    have hn'_ge : (n : ℝ) / 2 ≤ (n' : ℝ) := by
      have hR : 2 * (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh_half
      have hsub : (n' : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
      linarith only [hR, hsub]
    have hN'_ge : (n : ℝ) ^ 2 / 16 ≤ (n'.choose 2 : ℝ) := by
      rw [choose_two_cast]; have hn'R : (5000 : ℝ) ≤ (n' : ℝ) := by linarith only [hn'_ge, hnR]
      nlinarith only [hn'_ge, hn'R, hn_pos]
    have hN'_pos : (0 : ℝ) < (n'.choose 2 : ℝ) := by linarith only [hN'_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 16 by positivity]
    have hlam'_sub : lam' - lam ≤ 16 * ((h : ℝ) / (n : ℝ)) * (s_max : ℝ) ^ 2 := by
      have hFprod : ((monoEdges σ').card : ℝ) * ((monoEdges τ').card : ℝ) ≤ (F₁ : ℝ) * (F₂ : ℝ) :=
        mul_le_mul hF1'_le hF2'_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h1 : lam' - lam ≤ (F₁ : ℝ) * (F₂ : ℝ) * (1 / (n'.choose 2 : ℝ) - 1 / (N : ℝ)) := by
        dsimp only [lam', lam]
        have hstep := div_le_div_of_nonneg_right hFprod hN'_pos.le
        linarith only [hstep, show (F₁ : ℝ) * (F₂ : ℝ) / (n'.choose 2 : ℝ) - (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)
            = (F₁ : ℝ) * (F₂ : ℝ) * (1 / (n'.choose 2 : ℝ) - 1 / (N : ℝ)) by ring]
      have hN_sub : (N : ℝ) - (n'.choose 2 : ℝ) ≤ (n : ℝ) * (h : ℝ) := by
        dsimp only [N]; rw [choose_two_cast, choose_two_cast]
        have hsub : (n' : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
        rw [hsub]; nlinarith only [hn_pos, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
      have hinv : 1 / (n'.choose 2 : ℝ) - 1 / (N : ℝ) ≤ 64 * (h : ℝ) / (n : ℝ) ^ 3 := by
        have hrw : 1 / (n'.choose 2 : ℝ) - 1 / (N : ℝ) = ((N : ℝ) - (n'.choose 2 : ℝ)) / ((n'.choose 2 : ℝ) * (N : ℝ)) := by
          field_simp [hN'_pos.ne', hN_pos.ne']
        rw [hrw]
        have hden : (n : ℝ) ^ 4 / 64 ≤ (n'.choose 2 : ℝ) * (N : ℝ) := by
          have hm := mul_le_mul hN'_ge hN_ge (by positivity) (by positivity)
          linarith only [hm, show (n : ℝ) ^ 2 / 16 * ((n : ℝ) ^ 2 / 4) = (n : ℝ) ^ 4 / 64 by ring]
        have hN_sub_nn : 0 ≤ (N : ℝ) - (n'.choose 2 : ℝ) := by
          have : n'.choose 2 ≤ N := Nat.choose_le_choose 2 (Nat.sub_le n h)
          have hR : (n'.choose 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          linarith only [hR]
        have hd := div_le_div₀ (by positivity) hN_sub (by positivity : 0 < (n : ℝ) ^ 4 / 64) hden
        have hcan : (n : ℝ) * (h : ℝ) / ((n : ℝ) ^ 4 / 64) = 64 * (h : ℝ) / (n : ℝ) ^ 3 := by
          field_simp [hn_pos.ne']
        linarith only [hd, hcan]
      have hF12 : (F₁ : ℝ) * (F₂ : ℝ) ≤ (n : ℝ) ^ 2 * (s_max : ℝ) ^ 2 / 4 := by
        have hm := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
        linarith only [hm, show (n : ℝ) * (s_max : ℝ) / 2 * ((n : ℝ) * (s_max : ℝ) / 2) = (n : ℝ) ^ 2 * (s_max : ℝ) ^ 2 / 4 by ring]
      have hinv_nn : 0 ≤ 1 / (n'.choose 2 : ℝ) - 1 / (N : ℝ) := by
        have hle : (n'.choose 2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le n h)
        linarith only [one_div_le_one_div_of_le hN'_pos hle]
      have hm := mul_le_mul hF12 hinv hinv_nn (by positivity)
      have hcan : (n : ℝ) ^ 2 * (s_max : ℝ) ^ 2 / 4 * (64 * (h : ℝ) / (n : ℝ) ^ 3) = 16 * ((h : ℝ) / (n : ℝ)) * (s_max : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      linarith only [h1, hm, hcan]
    have hθ_nn : 0 ≤ θ := by linarith only [hθ_lo, hpM_pos]
    have hθ_sm : θ ≤ 1 / 10000 := by linarith only [hθ_hi, hpM_sm]
    have hexp_sub : Real.exp θ - 1 ≤ 4 * p_M := by
      have hq := exp_quad_upper_on_interval (u := θ) (by linarith only [hθ_sm])
      nlinarith only [hq, hθ_nn, hθ_sm, hθ_hi]
    have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith only [Real.add_one_le_exp θ, hθ_nn]
    have h1 := mul_le_mul_of_nonneg_right hlam'_sub hexp_nn
    have h2 := mul_le_mul_of_nonneg_left hexp_sub (show 0 ≤ 16 * ((h : ℝ) / (n : ℝ)) * (s_max : ℝ) ^ 2 by positivity)
    have hrew : 16 * ((h : ℝ) / (n : ℝ)) * (s_max : ℝ) ^ 2 * (4 * p_M)
        = 64 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (h : ℝ) := by ring
    nlinarith only [h1, h2, hrew, hps_sn, (Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
  -- Final assembly: `R(c₀) * exp ((exp θ - 1) * lam' + (1/100)*h + (1/8)*n^{-1/20}) ≤ 3 * exp (q_M * c₀ + (1/50)*h)`!
  have hn20_le : (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 8 := by
    have hle1 : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
      exact Real.one_le_rpow hn_ge1 (by norm_num)
    linarith only [hle1]
  have hprod_le : hypergeomOverlapRatio N M F₁ F₂ c₀
      * Real.exp ((Real.exp θ - 1) * lam' + (1 / 100 : ℝ) * (h : ℝ) + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ)))
      ≤ 3 * Real.exp (q_M * (c₀ : ℝ) + (1 / 50 : ℝ) * (h : ℝ)) := by
    rw [← Real.exp_log hR_pos, ← Real.exp_add]
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hexp_le : Real.exp (Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀)
          + ((Real.exp θ - 1) * lam' + (1 / 100 : ℝ) * (h : ℝ) + (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 20 : ℝ))))
        ≤ Real.exp (1 + (q_M * (c₀ : ℝ) + (1 / 50 : ℝ) * (h : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdecomp : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀) + (Real.exp θ - 1) * lam'
          = q_M * (c₀ : ℝ)
            + (Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀) - θ * (c₀ : ℝ) + lam * (Real.exp θ - 1))
            + (θ - q_M) * (c₀ : ℝ) + (lam' - lam) * (Real.exp θ - 1) := by ring
      linarith only [hdecomp, hcancel_le, hθq_c₀, hlam_diff_le, hn20_le]
    refine le_trans hexp_le ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  exact le_trans havg_le (le_trans (mul_le_mul_of_nonneg_left hdp hR_pos.le) hprod_le)

set_option maxHeartbeats 800000 in
/-- **Extended Engine 1 Residual Light-Table Bound (`2 * h > n`, raised cutoff `ρ_D`):**
Generalizes `regionIII_residual_large_bound_engine1` to `ρ_D = extendedCutoff n s_max c_val`
under `q_M * s ≤ 2 * log k + 1 / 100` and `c_val ≤ log n / 1000` (where `q_M * ρ_D ≤ 1 / 20000`). -/
theorem extended_regionIII_residual_large_bound_engine1 {n M k s_max h : ℕ} {c_val : ℝ}
    (hn : 10000 ≤ n) (hkn : k ≤ n) (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (_hh_le_n : h ≤ n)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_hi : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)))
    (σ τ₀ : Fin n → Fin k)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max)
    (H : Fin k → Fin k → ℕ)
    (hH_row : ∀ i : Fin k, ∑ j : Fin k, H i j ≤ (colorClassFinset σ i).card)
    (hH_col : ∀ j : Fin k, ∑ i : Fin k, H i j ≤ (colorClassFinset τ₀ j).card)
    (σ' τ' : Fin (n - h) → Fin k)
    (hσ' : ∀ i : Fin k, (colorClassFinset σ' i).card = (colorClassFinset σ i).card - ∑ j : Fin k, H i j)
    (hτ' : ∀ j : Fin k, (colorClassFinset τ' j).card = (colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j) :
    let N := n.choose 2
    let F₁ := (monoEdges σ).card
    let F₂ := (monoEdges τ₀).card
    let p_M : ℝ := (M : ℝ) / (N : ℝ)
    let q_M : ℝ := -Real.log (1 - p_M)
    let ρ := extendedCutoff n s_max c_val
    (∑ π' : Equiv.Perm (Fin (n - h)),
        if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0) / ((n - h).factorial : ℝ)
      ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ)
          + (1 / 10000 : ℝ) * (n : ℝ)) := by
  intro N F₁ F₂ p_M q_M ρ
  let n' : ℕ := n - h
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    by_contra hk0
    have hkeq : k = 0 := by
      have : (k : ℝ) ≤ 0 := le_of_not_gt hk0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg k)
    subst hkeq; have : (0 : ℝ) < (s_max : ℝ) := by positivity
    dsimp only [s] at hs_max_hi
    simp only [Nat.cast_zero, div_zero, mul_zero] at hs_max_hi; linarith only [this, hs_max_hi]
  have hsmax_pos : (0 : ℝ) < (s_max : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by dsimp only [N]; rw [choose_two_cast]; nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge, show (0 : ℝ) < (n : ℝ) ^ 2 / 4 by positivity]
  have hpM_pos : 0 < p_M := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 14 / 100 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hpM_sm : p_M ≤ 1 / 50000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_ge_p : p_M ≤ q_M := by dsimp only [q_M]; linarith only [log_one_sub_le (show p_M < 1 by linarith only [hpM_sm])]
  have hqM_le_2p : q_M ≤ 2 * p_M := by
    dsimp only [q_M]; have h1 := le_log_one_sub_quad hpM_pos.le (by linarith only [hpM_sm]); nlinarith only [h1, hpM_pos, hpM_sm]
  have hqM_pos : 0 < q_M := lt_of_lt_of_le hpM_pos hqM_ge_p
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn)
  have hs_max_le_n23 : (s_max : ℝ) ≤ 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
    have h1 : s ≤ 3 * Real.log (n : ℝ) / q_M := (le_div_iff₀ hqM_pos).mpr (by linarith only [hqs_hi, hlogk_le, hlogn])
    have h2 : 3 * Real.log (n : ℝ) / q_M ≤ 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hpM_lo hqM_ge_p)
    have h3 : 3 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2)
        = 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
      field_simp [hlogn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 / 3 : ℝ)).ne']; ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) := by positivity
    linarith only [hs_max_hi, h1, h2, h3, hpos,
      show 6 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 6 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring,
      show 10 * (n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ) = 10 * ((n : ℝ) ^ (2 / 3 : ℝ) / Real.log (n : ℝ)) by ring]
  have hps_le : p_M * (s_max : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h1 := mul_le_mul hqM_ge_p hs_max_hi hsmax_pos.le hqM_pos.le
    linarith only [h1, hqs_hi, hlogk_le, hlogn]
  have hs_div_n : (s_max : ℝ) / (n : ℝ) ≤ 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hsp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [show 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) * (n : ℝ)
        = 10 * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) / Real.log (n : ℝ) by ring, hsp]
    exact hs_max_le_n23
  have hn13_inv : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 1 / 3 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hps_sn : p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ)) ≤ 40 / (10 : ℝ) ^ 12 := by
    have h1 := mul_le_mul hps_le hs_div_n (by positivity) (by positivity)
    have h2 : 4 * Real.log (n : ℝ) * (10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ))
        = 40 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by field_simp [hlogn_pos.ne']; ring
    linarith only [h1, h2, hn13_inv]
  have hp_s2 : p_M * (s_max : ℝ) ^ 2 ≤ (1 / (10 : ℝ) ^ 10) * (n : ℝ) := by
    have h1 : p_M * (s_max : ℝ) ^ 2 = (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) * (n : ℝ) := by field_simp [hn_pos.ne']
    rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith only [hps_sn]) hn_pos.le
  have hF_bound : ∀ ρ₀ : Fin n → Fin k, (∀ c, (colorClassFinset ρ₀ c).card ≤ s_max) →
      ((monoEdges ρ₀).card : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := fun ρ₀ hρ₀ => by
    rw [card_monoEdges ρ₀]; push_cast
    have h1 : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card.choose 2 : ℝ)
        ≤ ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) * (s_max : ℝ) / 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [choose_two_cast]; have hc : ((colorClassFinset ρ₀ c).card : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast hρ₀ c
      nlinarith only [hc, (Nat.cast_nonneg (colorClassFinset ρ₀ c).card : (0 : ℝ) ≤ _)]
    have htot : ∑ c : Fin k, ((colorClassFinset ρ₀ c).card : ℝ) = (n : ℝ) := by exact_mod_cast sum_card_colorClassFinset ρ₀
    rw [← Finset.sum_div, ← Finset.sum_mul, htot] at h1; exact h1
  have hF1_le : (F₁ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound σ hσ_max
  have hF2_le : (F₂ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := hF_bound τ₀ hτ_max
  have hsmax_n32 : (s_max : ℝ) ≤ (n : ℝ) / 32 := by
    have h1 : (s_max : ℝ) / (n : ℝ) ≤ 1 / 32 := by
      have h10 : 10 * (n : ℝ) ^ (-(1 / 3 : ℝ)) / Real.log (n : ℝ) ≤ 10 * (1 / (10 : ℝ) ^ 12) / 1 :=
        div_le_div₀ (by positivity) (by linarith only [hn13_inv]) zero_lt_one (by linarith only [hlogn])
      linarith only [hs_div_n, h10]
    exact (div_le_iff₀ hn_pos).mp h1 |> fun h => by linarith only [h]
  have hF1_N16 : (F₁ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF1_le, hsmax_n32, hN_ge, hn_pos]
  have hF2_N16 : (F₂ : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hF2_le, hsmax_n32, hN_ge, hn_pos]
  have hM_N16 : (M : ℝ) ≤ (N : ℝ) / 16 := by have := (div_le_iff₀ hN_pos).mp hpM_sm; linarith only [this, hN_pos]
  have hsumF_le : F₁ + F₂ + M ≤ N := by
    exact_mod_cast (show ((F₁ + F₂ + M : ℕ) : ℝ) ≤ (N : ℝ) by push_cast; linarith only [hF1_N16, hF2_N16, hM_N16, hN_pos])
  have hlam_le : (F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ) ≤ (s_max : ℝ) ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by positivity)
    nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
  -- Bound `ρ = extendedCutoff n s_max c_val ≤ 301 * s_max^2 / n + 12 * (log n)^2` ⇒ `q_M * ρ ≤ 1 / 20000`!
  have hρ_le_sum : (ρ : ℝ) ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) + 12 * (Real.log (n : ℝ)) ^ 2 := by
    dsimp only [ρ, extendedCutoff, engine1Cutoff]
    have h1 : (Nat.ceil (300 * (s_max : ℝ) ^ 2 / (n : ℝ)) : ℝ) ≤ 300 * (s_max : ℝ) ^ 2 / (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) ≤ 4 * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : (Nat.ceil (10000 * c_val * Real.sqrt (Real.log (n : ℝ))) : ℝ)
        ≤ 10000 * c_val * Real.sqrt (Real.log (n : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsr : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      rw [Real.sqrt_le_left hlogn_pos.le]; nlinarith only [hlogn]
    have h4 : 10000 * c_val * Real.sqrt (Real.log (n : ℝ)) + 1 ≤ 12 * (Real.log (n : ℝ)) ^ 2 := by
      have ha : 10000 * c_val ≤ 10 * Real.log (n : ℝ) := by linarith only [hc_hi]
      have hb := mul_le_mul ha hsr (Real.sqrt_nonneg _) (by positivity)
      nlinarith only [hb, hlogn]
    rw [Nat.cast_max, Nat.cast_max]
    conv_rhs at h1 => rw [mul_div_assoc]
    rw [mul_div_assoc (301 : ℝ)]
    refine max_le (max_le ?_ ?_) ?_
    · nlinarith only [h1, hlogn, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
    · nlinarith only [h2, hlogn, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
    · nlinarith only [h3, h4, show (0 : ℝ) ≤ (s_max : ℝ) ^ 2 / (n : ℝ) by positivity]
  have hqρ_sm : q_M * (ρ : ℝ) ≤ 1 / 20000 := by
    have h1 := mul_le_mul_of_nonneg_left hρ_le_sum hqM_pos.le
    have hA : q_M * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 40000 := by
      have ha : q_M * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) ≤ 602 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hqM_le_2p (show 0 ≤ 301 * (s_max : ℝ) ^ 2 / (n : ℝ) by positivity)
        linarith only [this, show 2 * p_M * (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) = 602 * (p_M * (s_max : ℝ) * ((s_max : ℝ) / (n : ℝ))) by ring]
      linarith only [ha, hps_sn]
    have hB : q_M * (12 * (Real.log (n : ℝ)) ^ 2) ≤ 1 / 40000 := by
      have ha : q_M * (12 * (Real.log (n : ℝ)) ^ 2) ≤ 48 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * (Real.log (n : ℝ)) ^ 2) := by
        have hq4 : q_M ≤ 4 * (n : ℝ) ^ (-(14 / 100 : ℝ)) := by linarith only [hqM_le_2p, hpM_hi]
        have := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ 12 * (Real.log (n : ℝ)) ^ 2 by positivity)
        linarith only [this, show 4 * (n : ℝ) ^ (-(14 / 100 : ℝ)) * (12 * (Real.log (n : ℝ)) ^ 2)
          = 48 * ((n : ℝ) ^ (-(14 / 100 : ℝ)) * (Real.log (n : ℝ)) ^ 2) by ring]
      have hb : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ 1 / (10 : ℝ) ^ 12 := by
        have hm := mul_le_mul_of_nonneg_left hlog2_rpow (Real.rpow_pos_of_pos hn_pos (-(14 / 100 : ℝ))).le
        have hsp : (n : ℝ) ^ (-(14 / 100 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ (-(139 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hinv : (n : ℝ) ^ (-(139 / 1000 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
          rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h2 := pow_le_pow_left₀ (by positivity) hn001 2
          have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 139 / 1000 by norm_num),
            show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
        linarith only [hm, hsp, hinv]
      linarith only [ha, hb]
    linarith only [h1, hA, hB, mul_add q_M (301 * (s_max : ℝ) ^ 2 / (n : ℝ)) (12 * (Real.log (n : ℝ)) ^ 2)]
  -- Pointwise bound on every `π'` with `isRegionI ρ σ' (τ' ∘ π')`!
  have hpt : ∀ π' : Equiv.Perm (Fin n'),
      (if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0)
        ≤ 3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) := by
    intro π'
    split_ifs with hreg
    · set cL : ℕ := overlapBadEdges σ' (fun w => τ' (π' w))
      set c₀ : ℕ := skeletonBadEdges H + cL
      have hc₀_le_F1 : c₀ ≤ F₁ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₁]; rw [card_monoEdges σ, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := sum_choose_two_le_ext Finset.univ (fun j => H i j)
        have h2 := sum_choose_two_le_ext Finset.univ (fun j => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        rw [sum_overlapMatrix_col, hσ' i] at h2
        have h3 := choose_two_add_le_ext (∑ j : Fin k, H i j) ((colorClassFinset σ i).card - ∑ j : Fin k, H i j)
        rw [Nat.add_sub_of_le (hH_row i)] at h3
        exact le_trans (Nat.add_le_add h1 h2) h3
      have hc₀_le_F2 : c₀ ≤ F₂ := by
        dsimp only [c₀, skeletonBadEdges, cL, overlapBadEdges, F₂]; rw [card_monoEdges τ₀, Finset.sum_comm]
        have hsw : ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2
            = ∑ j : Fin k, ∑ i : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2 := Finset.sum_comm
        rw [hsw, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := sum_choose_two_le_ext Finset.univ (fun i => H i j)
        have h2 := sum_choose_two_le_ext Finset.univ (fun i => overlapMatrix σ' (fun w => τ' (π' w)) i j)
        have hcol_π' : ∑ i : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j = (colorClassFinset τ' j).card := by
          rw [sum_overlapMatrix_row]; unfold colorClassFinset
          refine Finset.card_bij (fun w _ => π' w) ?_ (fun _ _ _ _ h => π'.injective h) ?_
          · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          · intro u hu; exact ⟨π'.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hu).2⟩, π'.apply_symm_apply u⟩
        rw [hcol_π', hτ' j] at h2
        have h3 := choose_two_add_le_ext (∑ i : Fin k, H i j) ((colorClassFinset τ₀ j).card - ∑ i : Fin k, H i j)
        rw [Nat.add_sub_of_le (hH_col j)] at h3
        exact le_trans (Nat.add_le_add h1 h2) h3
      have hcL_le : (cL : ℝ) ≤ ((ρ : ℝ) / 2) * (n : ℝ) := by
        dsimp only [cL, overlapBadEdges]; push_cast
        calc
          ∑ i : Fin k, ∑ j : Fin k, ((overlapMatrix σ' (fun w => τ' (π' w)) i j).choose 2 : ℝ)
              ≤ ∑ i : Fin k, ∑ j : Fin k, (overlapMatrix σ' (fun w => τ' (π' w)) i j : ℝ) * ((ρ : ℝ) / 2) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                rw [choose_two_cast]
                have hlt : (overlapMatrix σ' (fun w => τ' (π' w)) i j : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (hreg i j).le
                nlinarith only [hlt, (Nat.cast_nonneg (overlapMatrix σ' (fun w => τ' (π' w)) i j) : (0 : ℝ) ≤ _)]
          _ = ((∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j : ℕ) : ℝ) * ((ρ : ℝ) / 2) := by
                simp_rw [← Finset.sum_mul]; push_cast; rfl
          _ = (n' : ℝ) * ((ρ : ℝ) / 2) := by
                congr 1; exact_mod_cast (by
                  calc ∑ i : Fin k, ∑ j : Fin k, overlapMatrix σ' (fun w => τ' (π' w)) i j
                      = ∑ i : Fin k, (colorClassFinset σ' i).card := Finset.sum_congr rfl fun i _ => sum_overlapMatrix_col _ _ i
                    _ = n' := sum_card_colorClassFinset σ')
          _ ≤ ((ρ : ℝ) / 2) * (n : ℝ) := by
                have hn'le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n h
                nlinarith only [hn'le, (Nat.cast_nonneg ρ : (0 : ℝ) ≤ _)]
      have hcb := hypergeom_poisson_mgf_cancellation_bound (N := N) (m := M) (F₁ := F₁) (F₂ := F₂) (c₀ := c₀)
        hsumF_le hc₀_le_F1 hc₀_le_F2 hM_lt
      dsimp only at hcb
      set M0 : ℕ := N - F₁ - F₂ + c₀ + 1
      set θ : ℝ := Real.log ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ))
      have hM0_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ (M0 : ℝ) := by
        have hc : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
          dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith only [hc, hF1_N16, hF2_N16, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
      have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by linarith only [hM0_ge, hN_pos]
      have hM0m_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ ((M0 - M : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; linarith only [hM0_ge, hM_N16]
      have hM0m_pos : (0 : ℝ) < ((M0 - M : ℕ) : ℝ) := by linarith only [hM0m_ge, hN_pos]
      have hθ_nn : 0 ≤ θ := Real.log_nonneg ((one_le_div hM0m_pos).mpr (by exact_mod_cast Nat.sub_le M0 M))
      have hlam_exp_nn : 0 ≤ ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) * (Real.exp θ - 1) :=
        mul_nonneg (by positivity) (by linarith only [Real.add_one_le_exp θ, hθ_nn])
      have hθ_sub_q : θ - q_M ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
        by_cases hM0_N : M0 ≤ N
        · have h1m_pos : 0 < 1 - p_M := by linarith only [hpM_sm]
          have hrew : θ - q_M = Real.log (((M0 : ℝ) / ((M0 - M : ℕ) : ℝ)) * (1 - p_M)) := by
            dsimp only [θ, q_M]; rw [Real.log_mul (ne_of_gt (div_pos hM0_pos hM0m_pos)) h1m_pos.ne']; ring
          rw [hrew]
          have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hM0_pos hM0m_pos) h1m_pos)
          have hdiff_id : ((M0 : ℝ) / ((M0 - M : ℕ) : ℝ)) * (1 - p_M) - 1
              = (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ)) := by
            have hc : ((M0 - M : ℕ) : ℝ) = (M0 : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
            dsimp only [p_M]; rw [hc]; field_simp [show (M0 : ℝ) - (M : ℝ) ≠ 0 by linarith only [hM0m_pos, hc], hN_pos.ne']; ring
          have hNM0 : (N : ℝ) - (M0 : ℝ) ≤ (F₁ : ℝ) + (F₂ : ℝ) := by
            have hc : (M0 : ℝ) = (N : ℝ) - (F₁ : ℝ) - (F₂ : ℝ) + (c₀ : ℝ) + 1 := by
              dsimp only [M0]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            linarith only [hc, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ _)]
          have h1 : (M : ℝ) * ((N : ℝ) - (M0 : ℝ)) / (((M0 - M : ℕ) : ℝ) * (N : ℝ))
              ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hNM0, hF1_le, hF2_le]) (Nat.cast_nonneg M))
              (by positivity) (mul_le_mul_of_nonneg_right hM0m_ge hN_pos.le)
          have h2 : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / (((1 / 2 : ℝ) * (N : ℝ)) * (N : ℝ))
              = 2 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
          have h3 : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * p_M by positivity)
          have h5 : 0 ≤ p_M * (s_max : ℝ) / (n : ℝ) := by positivity
          linarith only [hlog, hdiff_id, h1, h2, h4, h5,
            show 2 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 8 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring,
            show 16 * p_M * (s_max : ℝ) / (n : ℝ) = 16 * (p_M * (s_max : ℝ) / (n : ℝ)) by ring]
        · push Not at hM0_N
          have hle : θ ≤ q_M := by
            have hθ_eq : θ = -Real.log (1 - (M : ℝ) / (M0 : ℝ)) := by
              dsimp only [θ]
              have hrw : 1 - (M : ℝ) / (M0 : ℝ) = ((M0 - M : ℕ) : ℝ) / (M0 : ℝ) := by
                rw [Nat.cast_sub (by omega)]; field_simp [hM0_pos.ne']
              rw [hrw, Real.log_div hM0m_pos.ne' hM0_pos.ne', Real.log_div hM0_pos.ne' hM0m_pos.ne']; ring
            rw [hθ_eq]; dsimp only [q_M]
            have h1 : (M : ℝ) / (M0 : ℝ) ≤ p_M := by
              dsimp only [p_M]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hN_pos (by exact_mod_cast hM0_N.le)
            have h2 := Real.log_le_log (show 0 < 1 - p_M by linarith only [hpM_sm]) (show 1 - p_M ≤ 1 - (M : ℝ) / (M0 : ℝ) by linarith only [h1])
            linarith only [h2]
          have : 0 ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by positivity
          linarith only [hle, this]
      have hT1 : ((F₁ : ℝ) * (F₂ : ℝ) / (N : ℝ)) * ((M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ)))
          ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        have hNM : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16]
        have hden : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ) := by
          have := mul_le_mul hM0m_ge hNM (by positivity) (by positivity); linarith only [this]
        have h1 : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
            ≤ 16 * p_M * (s_max : ℝ) / (n : ℝ) := by
          have ha : (M : ℝ) * ((F₁ : ℝ) + (F₂ : ℝ)) / (((M0 - M : ℕ) : ℝ) * ((N - M : ℕ) : ℝ))
              ≤ (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hF1_le, hF2_le]) (Nat.cast_nonneg M))
              (by positivity) hden
          have hb : (M : ℝ) * ((n : ℝ) * (s_max : ℝ)) / ((1 / 4 : ℝ) * (N : ℝ) ^ 2)
              = 4 * p_M * ((n : ℝ) * (s_max : ℝ) / (N : ℝ)) := by dsimp only [p_M]; field_simp [hN_pos.ne']
          have hc : (n : ℝ) * (s_max : ℝ) / (N : ℝ) ≤ 4 * (s_max : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith only [hN_ge, hsmax_pos, hn_pos]
          have hd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * p_M by positivity)
          linarith only [ha, hb, hd, show 4 * p_M * (4 * (s_max : ℝ) / (n : ℝ)) = 16 * p_M * (s_max : ℝ) / (n : ℝ) by ring]
        have h2 := mul_le_mul hlam_le h1 (by positivity) (by positivity)
        have h3 : (s_max : ℝ) ^ 2 * (16 * p_M * (s_max : ℝ) / (n : ℝ))
            = 16 * (p_M * (s_max : ℝ) ^ 2) * ((s_max : ℝ) / (n : ℝ)) := by ring
        have h4 : (s_max : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hsmax_n32, hn_pos]
        have h5 : 16 * (p_M * (s_max : ℝ) ^ 2) * ((s_max : ℝ) / (n : ℝ)) ≤ 16 * (p_M * (s_max : ℝ) ^ 2) := by
          nlinarith only [h4, show 0 ≤ p_M * (s_max : ℝ) ^ 2 by positivity]
        linarith only [h2, h3, h5, hp_s2, hn_pos]
      have hT2 : ((M : ℝ) / ((N - M : ℕ) : ℝ)) * ((F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ)) ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        have hM_Nm : (M : ℝ) / ((N - M : ℕ) : ℝ) ≤ 2 * p_M := by
          have hNM : (N : ℝ) / 2 ≤ ((N - M : ℕ) : ℝ) := by rw [Nat.cast_sub hM_lt.le]; linarith only [hM_N16, hN_pos]
          have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity : 0 < (N : ℝ) / 2) hNM
          linarith only [h1, show (M : ℝ) / ((N : ℝ) / 2) = 2 * p_M by dsimp only [p_M]; ring]
        have hc₀_F1 : (c₀ : ℝ) ≤ (F₁ : ℝ) := by exact_mod_cast hc₀_le_F1
        have hF1c : (F₁ : ℝ) * (c₀ : ℝ) / (N : ℝ) ≤ (s_max : ℝ) ^ 2 := by
          rw [div_le_iff₀ hN_pos]
          have hmul := mul_le_mul hF1_le (le_trans hc₀_F1 hF1_le) (Nat.cast_nonneg c₀) (by positivity)
          nlinarith only [hmul, hN_ge, sq_nonneg (s_max : ℝ)]
        have h2 := mul_le_mul hM_Nm hF1c (by positivity) (by positivity)
        linarith only [h2, hp_s2, hn_pos]
      have hT3 : (θ - q_M) * (c₀ : ℝ) ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        by_cases hp : 0 ≤ θ - q_M
        · have hc₀_le : (c₀ : ℝ) ≤ (n : ℝ) * (s_max : ℝ) / 2 := le_trans (by exact_mod_cast hc₀_le_F1) hF1_le
          have h1 := mul_le_mul hθ_sub_q hc₀_le (Nat.cast_nonneg c₀) (by positivity)
          have h2 : 16 * p_M * (s_max : ℝ) / (n : ℝ) * ((n : ℝ) * (s_max : ℝ) / 2) = 8 * (p_M * (s_max : ℝ) ^ 2) := by
            field_simp [hn_pos.ne']; ring
          linarith only [h1, h2, hp_s2, hn_pos]
        · push Not at hp
          have h1 : (θ - q_M) * (c₀ : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp.le (Nat.cast_nonneg c₀)
          linarith only [h1, hn_pos]
      have hT4 : q_M * (cL : ℝ) ≤ (1 / 40000 : ℝ) * (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hcL_le hqM_pos.le
        have h2 : q_M * ((ρ : ℝ) / 2 * (n : ℝ)) = (1 / 2 : ℝ) * (q_M * (ρ : ℝ)) * (n : ℝ) := by ring
        nlinarith only [h1, h2, hqρ_sm, hn_pos]
      have hR_pos : 0 < hypergeomOverlapRatio N M F₁ F₂ c₀ := by
        unfold hypergeomOverlapRatio
        have h1 : (0 : ℝ) < (((N - F₁ - F₂ + c₀).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h2 : (0 : ℝ) < ((N.choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h3 : (0 : ℝ) < (((N - F₁).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have h4 : (0 : ℝ) < (((N - F₂).choose M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        positivity
      have hlog_bound : Real.log (hypergeomOverlapRatio N M F₁ F₂ c₀)
          ≤ q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ) := by
        have hc₀_cast : (c₀ : ℝ) = (skeletonBadEdges H : ℝ) + (cL : ℝ) := by dsimp only [c₀]; push_cast; rfl
        have hsplit : θ * (c₀ : ℝ) = q_M * (skeletonBadEdges H : ℝ) + q_M * (cL : ℝ) + (θ - q_M) * (c₀ : ℝ) := by
          rw [hc₀_cast]; ring
        have hh_nn : (0 : ℝ) ≤ (1 / 50 : ℝ) * (h : ℝ) := by positivity
        linarith only [hcb, hlam_exp_nn, hT1, hT2, hT3, hT4, hsplit, hh_nn]
      rw [← Real.exp_log hR_pos]
      have hexp := Real.exp_le_exp.mpr hlog_bound
      linarith only [hexp, Real.exp_pos (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))]
    · positivity
  have hsum_le : (∑ π' : Equiv.Perm (Fin n'),
        if isRegionI ρ σ' (fun w => τ' (π' w)) then
          hypergeomOverlapRatio N M F₁ F₂ (skeletonBadEdges H + overlapBadEdges σ' (fun w => τ' (π' w)))
        else 0)
      ≤ ((n'.factorial : ℕ) : ℝ) * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) := by
    calc
      _ ≤ ∑ _π' : Equiv.Perm (Fin n'),
            3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum fun π' _ => hpt π'
      _ = ((Fintype.card (Equiv.Perm (Fin n')) : ℕ) : ℝ)
            * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((n'.factorial : ℕ) : ℝ)
            * (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ))) := by
            rw [Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℝ) < (n'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n')
  rw [div_le_iff₀ hfac_pos]
  linarith only [hsum_le, mul_comm ((n'.factorial : ℕ) : ℝ)
    (3 * Real.exp (q_M * (skeletonBadEdges H : ℝ) + (1 / 50 : ℝ) * (h : ℝ) + (1 / 10000 : ℝ) * (n : ℝ)))]

set_option maxHeartbeats 600000 in
/-- **Extended Engine 1 Region III Profile Average (`≤ n^{-1/20}`):**
Instantiates `extended_regionIII_profile_avg_of_bounds` at `ρ = extendedCutoff n s_max c_val`
using `extended_regionIII_residual_half_bound_engine1`, `extended_regionIII_residual_large_bound_engine1`,
and `regionIII_medium_sum_le_engine1` (via `engine1Cutoff n s_max ≤ extendedCutoff n s_max c_val`)! -/
theorem extended_regionIII_profile_avg_engine1 {n M k s_max : ℕ} {t_cap c_val : ℝ}
    (hn : 10000 ≤ n) (hk94 : (10 : ℕ) ^ 94 + 1 ≤ k) (hkn : k ≤ n)
    (hM1 : 1 ≤ M) (hM_lt : M < n.choose 2) (hs_max : 1 ≤ s_max)
    (hlogn : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2_rpow : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hc1 : 1 ≤ c_val) (hc_hi : c_val ≤ Real.log (n : ℝ) / 1000)
    (hk_lo : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hpM_lo : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (M : ℝ) / (n.choose 2 : ℝ))
    (hpM_hi : (M : ℝ) / (n.choose 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(14 / 100 : ℝ)))
    (hqs_lo : (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)))
    (hqs_hi : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (k : ℝ) + 1 / 100)
    (hqtcap_le : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * t_cap / 2 ≤ 1 / 100)
    (htcap_nn : 0 ≤ t_cap) (htcap_sq : t_cap ^ 2 ≤ 3 * Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ)))
    (htcap_s : t_cap ≤ ((n : ℝ) / (k : ℝ)) / (10 * Real.log (n : ℝ)))
    (hs_max_lo : (n : ℝ) / (k : ℝ) ≤ (s_max : ℝ))
    (hs_max_add : (s_max : ℝ) ≤ (n : ℝ) / (k : ℝ) + t_cap)
    (σ τ₀ : Fin n → Fin k)
    (hσ_tame : ∀ i : Fin k, |((colorClassFinset σ i).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hτ_tame : ∀ j : Fin k, |((colorClassFinset τ₀ j).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap)
    (hσ_max : ∀ i : Fin k, (colorClassFinset σ i).card ≤ s_max)
    (hτ_max : ∀ j : Fin k, (colorClassFinset τ₀ j).card ≤ s_max) :
    let b : Fin k → ℕ := fun j => (colorClassFinset τ₀ j).card
    (∑ τ ∈ mapsWithProfile (n := n) b,
        if isRegionIII (extendedCutoff n s_max c_val) (1 / 4 : ℝ) σ τ then
          gnmProb n M (fun G => isProperMap G σ ∧ isProperMap G τ)
            / (gnmProb n M (fun G => isProperMap G σ) * gnmProb n M (fun G => isProperMap G τ))
        else 0) / ((mapsWithProfile (n := n) b).card : ℝ)
      ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpM_pos : 0 < (M : ℝ) / (n.choose 2 : ℝ) := div_pos (Nat.cast_pos.mpr hM1) hN_pos
  have hn14_sm : (n : ℝ) ^ (-(14 / 100 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    rw [Real.rpow_neg hn_pos.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 := pow_le_pow_left₀ (by positivity) hn001 2
    have hrw : ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    linarith only [h2, hrw, Real.rpow_le_rpow_of_exponent_le hn_ge1 (show (2 / 1000 : ℝ) ≤ 14 / 100 by norm_num),
      show ((10 : ℝ) ^ 6) ^ 2 = (10 : ℝ) ^ 12 by norm_num]
  have hpM_sm : (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 10000 := by linarith only [hpM_hi, hn14_sm]
  have hqM_pos : 0 < -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) := by
    linarith only [log_one_sub_le (show (M : ℝ) / (n.choose 2 : ℝ) < 1 by linarith only [hpM_sm]), hpM_pos]
  have hqs_ge200 : 200 ≤ (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) := by
    have h1 : 200 ≤ (55 / 100 : ℝ) * Real.log (n : ℝ) / c_val := by
      rw [le_div_iff₀ (show 0 < c_val by linarith only [hc1])]; linarith only [hc_hi, hlogn]
    linarith only [h1, hqs_lo]
  have htcap_100k : t_cap ≤ ((n : ℝ) / (k : ℝ)) / 100000 := by
    have h1 := div_le_div_of_nonneg_left hs_pos.le (by positivity : (0 : ℝ) < 100000) (show (100000 : ℝ) ≤ 10 * Real.log (n : ℝ) by linarith only [hlogn])
    linarith only [htcap_s, h1]
  have hs_ge_log2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := by
    have h1 : (n : ℝ) ^ (12 / 100 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hm := mul_le_mul_of_nonneg_left hk_hi (Real.rpow_pos_of_pos hn_pos (12 / 100 : ℝ)).le
      have hsp : (n : ℝ) ^ (12 / 100 : ℝ) * (n : ℝ) ^ (88 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith only [hm, hsp]
    exact le_trans hlog2_rpow (le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) h1)
  have hs_max_hi : (s_max : ℝ) ≤ (11 / 10 : ℝ) * ((n : ℝ) / (k : ℝ)) := by
    linarith only [hs_max_add, htcap_100k, hs_pos]
  have hρ_ge3 : 3 ≤ extendedCutoff n s_max c_val := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    exact_mod_cast (show (3 : ℝ) ≤ (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) from
      le_trans (by linarith only [hlogn]) (Nat.le_ceil _))
  refine extended_regionIII_profile_avg_of_bounds (ρ := extendedCutoff n s_max c_val) (ε_h := 1 / 50) (ε_tot := 1 / 40)
    hn (by omega) hkn hM_lt hρ_ge3 hlogn hn001 hlog2_rpow hpM_pos hpM_sm hqs_ge200 (by linarith only [hqs_hi]) hqtcap_le
    htcap_nn htcap_100k hs_ge_log2 hs_max_hi (by norm_num) le_rfl (by omega)
    σ τ₀ hσ_tame hτ_tame hσ_max hτ_max ?_ ?_ ?_
  · intro H h hh_eq hhalf hrow hcol σ' τ' hσ' hτ'
    exact extended_regionIII_residual_half_bound_engine1 hn hk94 hkn hM1 hM_lt hs_max hhalf
      hlogn hn001 hlog2_rpow hc1 hc_hi hk_lo hk_hi hpM_lo hpM_hi hqs_lo hqs_hi
      htcap_nn htcap_sq htcap_s hs_max_lo hs_max_add σ τ₀ hσ_tame hτ_tame hσ_max hτ_max
      H hh_eq hrow hcol σ' τ' hσ' hτ'
  · intro H h _hh_eq hh_le hrow hcol σ' τ' hσ' hτ'
    exact extended_regionIII_residual_large_bound_engine1 hn hkn hM1 hM_lt hs_max hh_le
      hlogn hn001 hlog2_rpow hc1 hc_hi hpM_lo hpM_hi hqs_hi hs_max_hi
      σ τ₀ hσ_max hτ_max H hrow hcol σ' τ' hσ' hτ'
  · dsimp only
    have hmed := regionIII_medium_sum_le_engine1 hn (by omega) hkn hs_max hqM_pos (le_refl (1 / 40 : ℝ))
      hk_lo hs_max_hi hqs_hi hlogn hn001 hlog2_rpow
      (fun i => (colorClassFinset σ i).card) (fun j => (colorClassFinset τ₀ j).card) hσ_max hτ_max
    dsimp only at hmed
    refine le_trans ?_ (le_trans hmed (le_mul_of_one_le_left (by positivity) (by norm_num)))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    exact ⟨le_trans (le_max_left _ _) hm.1, hm.2⟩

end ChiGnpE2E

