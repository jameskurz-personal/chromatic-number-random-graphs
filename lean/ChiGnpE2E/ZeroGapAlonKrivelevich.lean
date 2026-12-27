module

public import ChiGnpE2E.ZeroGapAKDet
import Mathlib.Tactic

/-!
# Zero-Gap Alon–Krivelevich Two-Point Concentration (`ZeroGapAlonKrivelevich`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves unconditional two-point concentration of the chromatic number `SimpleGraph.chromaticNumber`
over native Mathlib `SimpleGraph (Fin n)` across the **entire sparse regime**
`0 ≤ p(n) ≤ n^{-0.55}` (with ZERO lower bound on `p(n)`!) in BOTH `G(n, p)` and `G(n, m)`:

- **Regime 1 (`0 ≤ p ≤ n^{-7/8}`):** Łuczak (1991) deterministic two-rule peeling (`t ≥ 2`) +
  matching lemma (`t = 1`) (in `ZeroGapAKDet.lean`).
- **Regime 2 (`n^{-7/8} ≤ p ≤ n^{-0.72}`):** Alon–Krivelevich (1997) degeneracy ordering +
  sequential random color-class freeing.
- **Regime 3 (`n^{-0.72} ≤ p ≤ n^{-0.55}`):** Alon–Krivelevich (1997) symmetric Lovász Local
  Lemma color-class freeing.
- **Unified Exported Endpoints:**
  - `ak_two_point_uniform`: uniform `P(χ(G(n, p)) ∈ {t, t + 1}) ≥ 1 - 10 / log n` for all
    `n ≥ N₀` and all `0 ≤ p ≤ n^{-11/20}`.
  - `alon_krivelevich_two_point_gnp_explicit` & `alon_krivelevich_two_point_gnp`.
  - `alon_krivelevich_two_point_gnm_general` & `alon_krivelevich_two_point_gnm`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 5: Shared Pseudorandom Bounds & Unified Uniform Theorem (`0 ≤ p ≤ n^{-11/20}`) -/

/-- Shared pseudorandom bounds on `n^{-7/8} ≤ p ≤ n^{-11/20}`:
1. Small subsets (`|S| ≤ ⌊n^{0.51}⌋`) have `e(S) < 20 |S|`,
2. Max degree `≤ ⌊3 n p⌋`,
3. No independent set of size `⌈3 n log n / (n p)⌉` (so `χ(G) ≥ n p / (4 log n)`),
4. Every `(u, v)` has `|P3 G u v| ≤ 107 * ℓ₀` where `ℓ₀ = max (⌈4 log n⌉) (⌈4 e n^2 p^3⌉)`. -/
private theorem ak_upper_pseudorandom_uniform :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ,
      (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ p → p ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) →
      let ε : ℝ := 1 / Real.log (n : ℝ)
      let T₁ : ℕ := Nat.floor ((n : ℝ) ^ (51 / 100 : ℝ))
      let D_max : ℕ := Nat.floor (3 * (n : ℝ) * p)
      let a_ind : ℕ := Nat.ceil (3 * Real.log (n : ℝ) / p)
      let ℓ₀ : ℕ := max (Nat.ceil (4 * Real.log (n : ℝ))) (Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3))
      gnpProb n p (fun G => ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T₁ ∧ 20 * S.card ≤ inducedEdgeCount G S) ≤ ε ∧
      gnpProb n p (fun G => ∃ v : Fin n, D_max + 1 ≤ (Finset.univ.filter (G.Adj v)).card) ≤ ε ∧
      gnpProb n p (fun G => ∃ S : Finset (Fin n), S.card = a_ind ∧ isIndepSet G S) ≤ ε / 2 ∧
      gnpProb n p (fun G => ∃ u v : Fin n, 107 * ℓ₀ ≤ (P3 G u v).card) ≤ 2 * ε := by
  have hlog_big : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop 100
  have h1 : ∀ᶠ n : ℕ in atTop,
      Real.exp 1 * (n : ℝ) ^ (-(31 / 100 : ℝ)) ≤ 1 / 2 ∧
      2 * (Real.exp 1 * (n : ℝ) ^ (-(31 / 100 : ℝ))) ≤ 1 / Real.log (n : ℝ) := by
    have ha : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (31 / 100 : ℝ) ≤ 1 / 20 :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 31 / 100)).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 100, hlog_big, ha] with n hn hlog han
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (31 / 100 : ℝ) / 20 := by
      have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp han
      linarith [pow_one (Real.log (n : ℝ))]
    have hr : Real.exp 1 * (n : ℝ) ^ (-(31 / 100 : ℝ)) ≤ 3 / (20 * Real.log (n : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by linarith)]
      nlinarith
    have h320 : 3 / (20 * Real.log (n : ℝ)) ≤ 1 / (2 * Real.log (n : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h12 : 1 / (2 * Real.log (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2eq : 2 * (1 / (2 * Real.log (n : ℝ))) = 1 / Real.log (n : ℝ) := by
      field_simp [show Real.log (n : ℝ) ≠ 0 by linarith]
    refine ⟨by linarith, by linarith⟩
  have h2 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (Real.exp 1 / 3) ^ (Nat.floor (3 * (n : ℝ) ^ (1 / 8 : ℝ))) ≤ 1 / Real.log (n : ℝ) := by
    -- Note `e / 3 < 0.91 < exp (-1/12)`, so `(e/3)^{3 n^{1/8}} ≤ exp (-n^{1/8} / 4) ≪ 1 / (n log n)`!
    have ha : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (1 / 8 : ℝ) ≤ 1 / 100 :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1 / 8)).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 1000, hlog_big, ha] with n hn hlog han
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have he3 : Real.exp 1 / 3 ≤ Real.exp (-(1 / 12 : ℝ)) := by
      have h1 : Real.exp (1 / 12 : ℝ) ≤ 1 + 1 / 10 := by
        -- `exp(1/12) ≤ 1 + 1/10` since `(1 + 1/10)^12 = 1.1^12 > 3.13 > e`!
        have hpow : Real.exp (1 / 12 : ℝ) ^ 12 ≤ (11 / 10 : ℝ) ^ 12 := by
          rw [← Real.exp_natCast_mul]; norm_num
          linarith [Real.exp_one_lt_d9]
        have hpos1 : 0 ≤ Real.exp (1 / 12 : ℝ) := (Real.exp_pos _).le
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 12 ≠ 0)
        linarith
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
      have he_le : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp 1 * Real.exp (1 / 12 : ℝ) ≤ (272 / 100 : ℝ) * (1 + 1 / 10) :=
          mul_le_mul he_le h1 (Real.exp_pos _).le (by norm_num)
        _ ≤ 1 * 3 := by norm_num
    set M := Nat.floor (3 * (n : ℝ) ^ (1 / 8 : ℝ))
    have hM_ge : 2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ (M : ℝ) := by
      have hfl : 3 * (n : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (3 * (n : ℝ) ^ (1 / 8 : ℝ))]
      have h18 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
      linarith
    have hlog_le : 100 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp han
      linarith [pow_one (Real.log (n : ℝ))]
    have hpow_le : (Real.exp 1 / 3) ^ M ≤ Real.exp (-(2 * Real.log (n : ℝ))) := by
      calc
        (Real.exp 1 / 3) ^ M ≤ Real.exp (-(1 / 12 : ℝ)) ^ M := pow_le_pow_left₀ (by positivity) he3 M
        _ = Real.exp (-(1 / 12 : ℝ) * (M : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-(2 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 2 := by
      rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (pow_pos hn_pos 2), inv_eq_one_div]
    calc
      (n : ℝ) * (Real.exp 1 / 3) ^ M ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
        rw [← hexp2]; exact mul_le_mul_of_nonneg_left hpow_le hn_pos.le
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le (by linarith) (by linarith [Real.log_le_sub_one_of_pos hn_pos])
  have h3 : ∀ᶠ n : ℕ in atTop,
      (3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) ≤ (1 / Real.log (n : ℝ)) / 2 ∧
      (Real.exp 1 * (n : ℝ) ^ (-(1 / 10 : ℝ))) ^ 26 * (n : ℝ) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
    have ha : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (1 / 20 : ℝ) ≤ 1 / 10 :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1 / 20)).eventually (Iic_mem_nhds (by norm_num))
    have hb : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / (3 ^ 26 : ℝ) :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 100, hlog_big, ha, hb] with n hn hlog han hbn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog1 : 10 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
      have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp han
      linarith [pow_one (Real.log (n : ℝ))]
    have hlog2 : (3 : ℝ) ^ 26 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hbn
      linarith [pow_one (Real.log (n : ℝ))]
    constructor
    · rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by linarith)]
      linarith
    · have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1 * (n : ℝ) ^ (-(1 / 10 : ℝ))) ^ 26 * (n : ℝ) ^ 2
          ≤ (3 : ℝ) ^ 26 * (n : ℝ) ^ (-(6 / 10 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le, mul_assoc,
          show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hn_pos]
        have he26 : Real.exp 1 ^ 26 ≤ (3 : ℝ) ^ 26 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 26
        have hexp : -(1 / 10 : ℝ) * (26 : ℕ) + 2 = -(6 / 10 : ℝ) := by norm_num
        rw [hexp]
        exact mul_le_mul_of_nonneg_right he26 (Real.rpow_pos_of_pos hn_pos _).le
      have h6_5 : (n : ℝ) ^ (-(6 / 10 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hfin : (3 : ℝ) ^ 26 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.log (n : ℝ) := by
        rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by linarith)]
        linarith
      nlinarith
  have hall := (eventually_ge_atTop 1000).and (hlog_big.and (h1.and (h2.and h3)))
  rcases Filter.eventually_atTop.mp hall with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn p hp_lo hp_hi => ?_⟩
  rcases hN₀ n hn with ⟨hn1000, hlog100, ⟨h1a, h1b⟩, h2n, ⟨h3a, h3b⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hp_lo
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := by
    refine le_trans hp_hi ?_
    rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
    exact Real.one_le_rpow hn_ge1 (by norm_num)
  set ε : ℝ := 1 / Real.log (n : ℝ)
  set T₁ : ℕ := Nat.floor ((n : ℝ) ^ (51 / 100 : ℝ))
  set D_max : ℕ := Nat.floor (3 * (n : ℝ) * p)
  set a_ind : ℕ := Nat.ceil (3 * Real.log (n : ℝ) / p)
  set ℓ₀ : ℕ := max (Nat.ceil (4 * Real.log (n : ℝ))) (Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Small-set sparsity: `e(S) < 20 |S|` for `1 ≤ |S| ≤ T₁`
    refine le_trans (gnpProb_exists_dense_subset_le hp0 hp1 T₁ (fun s => 20 * s)) ?_
    set r : ℝ := Real.exp 1 * (n : ℝ) ^ (-(31 / 100 : ℝ))
    have hterm : ∀ s ∈ Finset.Icc 1 T₁,
        (n.choose s : ℝ) * ((s.choose 2).choose (20 * s) : ℝ) * p ^ (20 * s) ≤ r ^ s := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hm1 : 1 ≤ 20 * s := by omega
      have hd := dense_subset_term_le (n := n) (s := s) (m := 20 * s) hs.1 hm1 hp0
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs.1
      have hs_le : (s : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) :=
        le_trans (by exact_mod_cast hs.2) (Nat.floor_le (Real.rpow_pos_of_pos hn_pos _).le)
      have hbase : Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * ((20 * s : ℕ) : ℝ)) ≤ (s : ℝ) * p := by
        rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
        have he40 : Real.exp 1 ≤ 40 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 1 * ((s : ℝ) ^ 2 * p) ≤ 40 * ((s : ℝ) ^ 2 * p) :=
          mul_le_mul_of_nonneg_right he40 (by positivity)
        linarith
      have hpow20 : (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * ((20 * s : ℕ) : ℝ))) ^ (20 * s)
          ≤ (((s : ℝ) * p) ^ 20) ^ s := by
        rw [← pow_mul]
        exact pow_le_pow_left₀ (by positivity) hbase (20 * s)
      refine le_trans hd (le_trans (mul_le_mul_of_nonneg_left hpow20 (by positivity)) ?_)
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ s
      have heq : (Real.exp 1 * (n : ℝ) / (s : ℝ)) * ((s : ℝ) * p) ^ 20
          = Real.exp 1 * ((n : ℝ) * (s : ℝ) ^ 19 * p ^ 20) := by
        field_simp [hs_pos.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
      have hs19 : (s : ℝ) ^ 19 ≤ ((n : ℝ) ^ (51 / 100 : ℝ)) ^ 19 := pow_le_pow_left₀ hs_pos.le hs_le 19
      have hp20 : p ^ 20 ≤ ((n : ℝ) ^ (-(11 / 20 : ℝ))) ^ 20 := pow_le_pow_left₀ hp0 hp_hi 20
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at hs19 hp20
      calc
        (n : ℝ) * (s : ℝ) ^ 19 * p ^ 20
          ≤ (n : ℝ) * (n : ℝ) ^ ((51 / 100 : ℝ) * (19 : ℕ)) * (n : ℝ) ^ (-(11 / 20 : ℝ) * (20 : ℕ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs19 hn_pos.le) hp20 (pow_nonneg hp0 20) (by positivity)
        _ = (n : ℝ) ^ (-(31 / 100 : ℝ)) := by
            conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have hgeom : ∑ s ∈ Finset.Icc 1 T₁, r ^ s ≤ 2 * r := by
      have hr0 : 0 ≤ r := by positivity
      have hdir : ∀ k : ℕ, (1 - r) * ∑ j ∈ Finset.range k, r ^ (1 + j) = r - r ^ (1 + k) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add, ihk]
          have : 1 + (k + 1) = (1 + k) + 1 := by omega
          rw [this, pow_succ]; ring
      have hbij : ∑ s ∈ Finset.Icc 1 T₁, r ^ s = ∑ j ∈ Finset.range T₁, r ^ (1 + j) := by
        refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Icc] at hs₁ hs₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; rw [Finset.mem_Icc] at hs; congr 1; omega
      have hsub := hdir T₁
      rw [← hbij] at hsub
      have hnn : 0 ≤ r ^ (1 + T₁) := pow_nonneg hr0 _
      nlinarith
    exact le_trans (Finset.sum_le_sum hterm) (le_trans hgeom h1b)
  · -- (2) Max degree `≤ D_max`
    refine le_trans (gnpProb_exists_deg_ge_le hp0 hp1) ?_
    have hD1 : 1 ≤ D_max + 1 := by omega
    have hch := choose_le_e_div_pow n hD1
    have hD_ge : 3 * (n : ℝ) * p ≤ ((D_max + 1 : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (3 * (n : ℝ) * p)
      dsimp only [D_max]; push_cast; linarith
    have hbase : Real.exp 1 * (n : ℝ) / ((D_max + 1 : ℕ) : ℝ) * p ≤ Real.exp 1 / 3 := by
      have h1 : Real.exp 1 * (n : ℝ) / ((D_max + 1 : ℕ) : ℝ) * p
          = Real.exp 1 * ((n : ℝ) * p) / ((D_max + 1 : ℕ) : ℝ) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
      have he_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    have hM_le : Nat.floor (3 * (n : ℝ) ^ (1 / 8 : ℝ)) ≤ D_max + 1 := by
      have hnp_ge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) * p := by
        calc
          (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
            conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
          _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hp_lo hn_pos.le
      have hle : Nat.floor (3 * (n : ℝ) ^ (1 / 8 : ℝ)) ≤ D_max :=
        Nat.floor_mono (by linarith)
      omega
    have he3_le1 : Real.exp 1 / 3 ≤ 1 := by linarith [Real.exp_one_lt_d9]
    calc
      (n : ℝ) * (n.choose (D_max + 1) : ℝ) * p ^ (D_max + 1)
        ≤ (n : ℝ) * ((Real.exp 1 * (n : ℝ) / ((D_max + 1 : ℕ) : ℝ)) ^ (D_max + 1) * p ^ (D_max + 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 _)) hn_pos.le
      _ = (n : ℝ) * (Real.exp 1 * (n : ℝ) / ((D_max + 1 : ℕ) : ℝ) * p) ^ (D_max + 1) := by rw [← mul_pow]
      _ ≤ (n : ℝ) * (Real.exp 1 / 3) ^ (D_max + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) hn_pos.le
      _ ≤ (n : ℝ) * (Real.exp 1 / 3) ^ (Nat.floor (3 * (n : ℝ) ^ (1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he3_le1 hM_le) hn_pos.le
      _ ≤ ε := h2n
  · -- (3) Independence number `< a_ind`
    refine le_trans (gnpProb_exists_indepSet_le hp0 hp1) ?_
    have ha_ge : 3 * Real.log (n : ℝ) / p ≤ (a_ind : ℝ) := Nat.le_ceil _
    have ha_ge2 : 2 ≤ a_ind := by
      have hp_le12 : p ≤ 1 / 2 := by
        refine le_trans hp_hi ?_
        rw [Real.rpow_neg hn_pos.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
        have h1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        have h2pow : (2 : ℝ) ^ 20 ≤ (n : ℝ) ^ 11 := by
          have : (2 : ℝ) ^ 20 ≤ (1000 : ℝ) ^ 11 := by norm_num
          exact le_trans this (pow_le_pow_left₀ (by norm_num) h1000 11)
        have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (11 / 20 : ℝ) := by
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (Real.rpow_pos_of_pos hn_pos _).le (by norm_num : 20 ≠ 0)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at this
          have h11 : (11 / 20 : ℝ) * (20 : ℕ) = (11 : ℕ) := by norm_num
          rw [h11, Real.rpow_natCast] at this
          linarith
        linarith
      have hgt : (2 : ℝ) < 3 * Real.log (n : ℝ) / p := by
        rw [lt_div_iff₀ hp_pos]; nlinarith
      exact_mod_cast (lt_of_lt_of_le hgt ha_ge).le
    have ha1 : 1 ≤ a_ind := by omega
    have hch := choose_le_e_div_pow n ha1
    have h1mp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h1mp_nn : 0 ≤ 1 - p := by linarith
    have hpow_ind : (1 - p) ^ (a_ind.choose 2) ≤ (Real.exp (-p * ((a_ind : ℝ) - 1) / 2)) ^ a_ind := by
      calc
        (1 - p) ^ (a_ind.choose 2) ≤ Real.exp (-p) ^ (a_ind.choose 2) := pow_le_pow_left₀ h1mp_nn h1mp _
        _ = Real.exp (-(p * (a_ind.choose 2 : ℝ))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ = Real.exp ((a_ind : ℝ) * (-p * ((a_ind : ℝ) - 1) / 2)) := by
            rw [choose_two_cast]; congr 1; ring
        _ = (Real.exp (-p * ((a_ind : ℝ) - 1) / 2)) ^ a_ind := by rw [← Real.exp_natCast_mul]
    have hbase_le : Real.exp 1 * (n : ℝ) / (a_ind : ℝ) * Real.exp (-p * ((a_ind : ℝ) - 1) / 2)
        ≤ 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have ha_pos : (0 : ℝ) < (a_ind : ℝ) := by positivity
      have hpa : 3 * Real.log (n : ℝ) ≤ (a_ind : ℝ) * p := (div_le_iff₀ hp_pos).mp ha_ge
      have hexp_le : Real.exp (-p * ((a_ind : ℝ) - 1) / 2) ≤ Real.exp (1 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have harg : -p * ((a_ind : ℝ) - 1) / 2 ≤ 1 / 2 - (3 / 2 : ℝ) * Real.log (n : ℝ) := by linarith
        calc
          Real.exp (-p * ((a_ind : ℝ) - 1) / 2) ≤ Real.exp (1 / 2 - (3 / 2 : ℝ) * Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr harg
          _ = Real.exp (1 / 2) * Real.exp (-(3 / 2 : ℝ) * Real.log (n : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring
          _ = Real.exp (1 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos]; congr 2; ring
      have hna : (n : ℝ) / (a_ind : ℝ) ≤ (n : ℝ) * p / (3 * Real.log (n : ℝ)) := by
        rw [div_le_div_iff₀ ha_pos (by linarith)]
        have : (n : ℝ) * (3 * Real.log (n : ℝ)) ≤ (n : ℝ) * ((a_ind : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hpa hn_pos.le
        linarith
      have hnp_le : (n : ℝ) * p ≤ (n : ℝ) ^ (9 / 20 : ℝ) := by
        calc
          (n : ℝ) * p ≤ (n : ℝ) * (n : ℝ) ^ (-(11 / 20 : ℝ)) := mul_le_mul_of_nonneg_left hp_hi hn_pos.le
          _ = (n : ℝ) ^ (9 / 20 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
      have he32 : Real.exp 1 * Real.exp (1 / 2) / (3 * Real.log (n : ℝ)) ≤ 3 := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have he12 : Real.exp (1 / 2) ≤ 2 := by
          have : Real.exp (1 / 2) ^ 2 ≤ 4 := by rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
        have hprod : Real.exp 1 * Real.exp (1 / 2) ≤ 3 * 2 :=
          mul_le_mul he3 he12 (Real.exp_pos _).le (by norm_num)
        rw [div_le_iff₀ (by linarith)]; linarith
      calc
        Real.exp 1 * (n : ℝ) / (a_ind : ℝ) * Real.exp (-p * ((a_ind : ℝ) - 1) / 2)
          = Real.exp 1 * ((n : ℝ) / (a_ind : ℝ)) * Real.exp (-p * ((a_ind : ℝ) - 1) / 2) := by ring
        _ ≤ Real.exp 1 * ((n : ℝ) * p / (3 * Real.log (n : ℝ))) * (Real.exp (1 / 2) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hna (Real.exp_pos 1).le) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = (Real.exp 1 * Real.exp (1 / 2) / (3 * Real.log (n : ℝ))) * ((n : ℝ) * p * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ 3 * ((n : ℝ) ^ (9 / 20 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul he32 (mul_le_mul_of_nonneg_right hnp_le (Real.rpow_pos_of_pos hn_pos _).le)
              (by positivity) (by norm_num)
        _ ≤ 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (by norm_num)
    have hpow_a : (3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) ^ a_ind ≤ 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have hle1 : 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 := by
        have hε_le1 : ε ≤ 1 := (div_le_one hlog_pos).mpr (by linarith)
        linarith
      calc
        (3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) ^ a_ind ≤ (3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hle1 ha1
        _ = 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := pow_one _
    calc
      (n.choose a_ind : ℝ) * (1 - p) ^ (a_ind.choose 2)
        ≤ (Real.exp 1 * (n : ℝ) / (a_ind : ℝ)) ^ a_ind * (Real.exp (-p * ((a_ind : ℝ) - 1) / 2)) ^ a_ind :=
          mul_le_mul hch hpow_ind (pow_nonneg h1mp_nn _) (by positivity)
      _ = (Real.exp 1 * (n : ℝ) / (a_ind : ℝ) * Real.exp (-p * ((a_ind : ℝ) - 1) / 2)) ^ a_ind := by rw [← mul_pow]
      _ ≤ (3 * (n : ℝ) ^ (-(1 / 20 : ℝ))) ^ a_ind := pow_le_pow_left₀ (by positivity) hbase_le a_ind
      _ ≤ 3 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := hpow_a
      _ ≤ ε / 2 := h3a
  · -- (4) Length-3 paths: `|P3 G u v| ≤ 107 * ℓ₀` (using `c₀ = 25`, `4 * 25 + 7 = 107`!)
    have hP3_ub := gnpProb_exists_P3_ge_le (n := n) (c₀ := 25) (ℓ₀ := ℓ₀) hp0 hp1
    have h107 : 4 * 25 + 7 = 107 := by norm_num
    rw [h107] at hP3_ub
    refine le_trans hP3_ub ?_
    have hcodeg_le : (n : ℝ) ^ 2 * (n.choose 26 : ℝ) * p ^ (2 * 26) ≤ ε := by
      have hch := choose_le_e_div_pow n (by norm_num : 1 ≤ 26)
      have hnp2 : (n : ℝ) * p ^ 2 ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
        have hp2 : p ^ 2 ≤ ((n : ℝ) ^ (-(11 / 20 : ℝ))) ^ 2 := pow_le_pow_left₀ hp0 hp_hi 2
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at hp2
        calc
          (n : ℝ) * p ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ (-(11 / 20 : ℝ) * (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left hp2 hn_pos.le
          _ = (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num
      have hbase : Real.exp 1 * (n : ℝ) / (26 : ℝ) * p ^ 2 ≤ Real.exp 1 * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
        have h1 : Real.exp 1 * (n : ℝ) / (26 : ℝ) * p ^ 2 ≤ Real.exp 1 * ((n : ℝ) * p ^ 2) := by
          have : 0 ≤ Real.exp 1 * (n : ℝ) * p ^ 2 := by positivity
          linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left hnp2 (Real.exp_pos 1).le)
      calc
        (n : ℝ) ^ 2 * (n.choose 26 : ℝ) * p ^ (2 * 26)
          = ((n.choose 26 : ℝ) * (p ^ 2) ^ 26) * (n : ℝ) ^ 2 := by rw [← pow_mul, mul_comm 2 26]; ring
        _ ≤ ((Real.exp 1 * (n : ℝ) / (26 : ℝ)) ^ 26 * (p ^ 2) ^ 26) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (by positivity)) (sq_nonneg _)
        _ = (Real.exp 1 * (n : ℝ) / (26 : ℝ) * p ^ 2) ^ 26 * (n : ℝ) ^ 2 := by rw [← mul_pow]
        _ ≤ (Real.exp 1 * (n : ℝ) ^ (-(1 / 10 : ℝ))) ^ 26 * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 26) (sq_nonneg _)
        _ ≤ ε := h3b
    have hdisj_le : (n : ℝ) ^ 2 * ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀) ≤ ε := by
      have hℓ1 : 4 * Real.log (n : ℝ) ≤ (ℓ₀ : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _))
      have hℓ2 : 4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3 ≤ (ℓ₀ : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
      have hℓ_pos_nat : 1 ≤ ℓ₀ := by
        have : (1 : ℝ) < (ℓ₀ : ℝ) := by linarith
        exact_mod_cast this.le
      have hch := choose_le_e_div_pow (n * n) hℓ_pos_nat
      have hbase : Real.exp 1 * ((n * n : ℕ) : ℝ) / (ℓ₀ : ℝ) * p ^ 3 ≤ Real.exp (-1) := by
        have h14 : Real.exp 1 * ((n * n : ℕ) : ℝ) / (ℓ₀ : ℝ) * p ^ 3 ≤ 1 / 4 := by
          rw [Nat.cast_mul, ← sq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have he14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        linarith
      have hpow_le : Real.exp (-1) ^ ℓ₀ ≤ 1 / (n : ℝ) ^ 4 := by
        rw [← Real.exp_natCast_mul]
        have harg : (ℓ₀ : ℝ) * (-1) ≤ -(4 * Real.log (n : ℝ)) := by linarith
        calc
          Real.exp ((ℓ₀ : ℝ) * (-1)) ≤ Real.exp (-(4 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr harg
          _ = 1 / (n : ℝ) ^ 4 := by
              rw [Real.exp_neg, show 4 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 4) by rw [Real.log_pow]; ring,
                Real.exp_log (pow_pos hn_pos 4), inv_eq_one_div]
      calc
        (n : ℝ) ^ 2 * ((n * n).choose ℓ₀ : ℝ) * p ^ (3 * ℓ₀)
          = (n : ℝ) ^ 2 * (((n * n).choose ℓ₀ : ℝ) * (p ^ 3) ^ ℓ₀) := by rw [← pow_mul, mul_comm 3 ℓ₀]; ring
        _ ≤ (n : ℝ) ^ 2 * ((Real.exp 1 * ((n * n : ℕ) : ℝ) / (ℓ₀ : ℝ)) ^ ℓ₀ * (p ^ 3) ^ ℓ₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch (by positivity)) (sq_nonneg _)
        _ = (n : ℝ) ^ 2 * (Real.exp 1 * ((n * n : ℕ) : ℝ) / (ℓ₀ : ℝ) * p ^ 3) ^ ℓ₀ := by rw [← mul_pow]
        _ ≤ (n : ℝ) ^ 2 * Real.exp (-1) ^ ℓ₀ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase ℓ₀) (sq_nonneg _)
        _ ≤ (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
        _ = 1 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
        _ ≤ ε := by
            dsimp only [ε]
            have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
            have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hn_ge1 hn_pos.le
              linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
            exact one_div_le_one_div_of_le hlog_pos (le_trans h1 h2)
    linarith

/-- Lower bound on `akThreshold n p (1 / log n)` from the independence-number tail bound. -/
private theorem akThreshold_ge_div_four_log {n : ℕ} {p : ℝ}
    (hlog : (100 : ℝ) ≤ Real.log (n : ℝ)) (hp_pos : 0 < p) (hp1 : p ≤ 1)
    (hind : gnpProb n p (fun G => ∃ S : Finset (Fin n),
        S.card = Nat.ceil (3 * Real.log (n : ℝ) / p) ∧ isIndepSet G S)
      ≤ (1 / Real.log (n : ℝ)) / 2) :
    (n : ℝ) * p / (4 * Real.log (n : ℝ)) ≤ (akThreshold n p (1 / Real.log (n : ℝ)) : ℝ) := by
  set ε : ℝ := 1 / Real.log (n : ℝ)
  set a_ind : ℕ := Nat.ceil (3 * Real.log (n : ℝ) / p)
  set t : ℕ := akThreshold n p ε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hta : n ≤ t * a_ind := by
    by_contra hlt; push Not at hlt
    have himp : gnpProb n p (fun G => G.chromaticNumber ≤ (t : ℕ∞))
        ≤ gnpProb n p (fun G => ∃ S : Finset (Fin n), S.card = a_ind ∧ isIndepSet G S) := by
      refine gnpProb_mono hp_pos.le hp1 fun G hG => ?_
      rw [chromaticNumber_le_iff_colorable_bridge] at hG
      by_contra hno; push Not at hno
      have hall : ∀ S : Finset (Fin n), isIndepSet G S → S.card ≤ a_ind := by
        intro S hS
        by_contra hgt; push Not at hgt
        obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq (le_of_lt hgt)
        exact hno S' hS'card (fun u hu v hv => hS u (hS'sub hu) v (hS'sub hv))
      have := colorable_imp_card_le_mul_indep hG hall
      omega
    have hge := akThreshold_ge_prob (n := n) (p := p) hε1
    linarith
  have ha_le : (a_ind : ℝ) ≤ 4 * Real.log (n : ℝ) / p := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.log (n : ℝ) / p by positivity)
    have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) / p := (one_le_div hp_pos).mpr (by linarith)
    linarith [show 4 * Real.log (n : ℝ) / p = 3 * Real.log (n : ℝ) / p + Real.log (n : ℝ) / p by ring]
  have htaR : (n : ℝ) ≤ (t : ℝ) * (a_ind : ℝ) := by exact_mod_cast hta
  have hn_le : (n : ℝ) ≤ (t : ℝ) * (4 * Real.log (n : ℝ) / p) :=
    le_trans htaR (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg t))
  rw [div_le_iff₀ (by linarith)]
  have := (mul_le_mul_of_nonneg_right hn_le hp_pos.le)
  have hr : (t : ℝ) * (4 * Real.log (n : ℝ) / p) * p = (t : ℝ) * (4 * Real.log (n : ℝ)) := by
    field_simp [hp_pos.ne']
  linarith

/-- Medium-set sparsity helper for Regime 2 (`p ≤ n^{-72/100}`). -/
private theorem ak_regime2_med_sparse {n : ℕ} {p : ℝ}
    (hn10000 : 10000 ≤ n) (hlog100 : (100 : ℝ) ≤ Real.log (n : ℝ))
    (h100 : (100 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ))
    (hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (2 / 100 : ℝ) / (10 ^ 5 : ℝ))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_hi : p ≤ (n : ℝ) ^ (-(72 / 100 : ℝ))) :
    let T₂ : ℕ := Nat.floor (3 * (n : ℝ) ^ (79 / 100 : ℝ))
    let Δ : ℕ := Nat.floor ((n : ℝ) ^ (8 / 100 : ℝ))
    gnpProb n p (fun G => ∃ S : Finset (Fin n),
      1 ≤ S.card ∧ S.card ≤ T₂ ∧ Δ * S.card ≤ inducedEdgeCount G S) ≤ 1 / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set ε : ℝ := 1 / Real.log (n : ℝ)
  set T₂ : ℕ := Nat.floor (3 * (n : ℝ) ^ (79 / 100 : ℝ))
  set Δ : ℕ := Nat.floor ((n : ℝ) ^ (8 / 100 : ℝ))
  refine le_trans (gnpProb_exists_dense_subset_le hp0 hp1 T₂ (fun s => Δ * s)) ?_
  have hΔ_ge : (n : ℝ) ^ (8 / 100 : ℝ) / 2 ≤ (Δ : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ (8 / 100 : ℝ))
    have h8 : (100 : ℝ) ≤ (n : ℝ) ^ (8 / 100 : ℝ) :=
      le_trans h100 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    dsimp only [Δ]; linarith
  have hΔ_pos : 1 ≤ Δ := by
    have h8 : (100 : ℝ) ≤ (n : ℝ) ^ (8 / 100 : ℝ) :=
      le_trans h100 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
    have : (1 : ℝ) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast this
  have hlog_le_n02 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (2 / 100 : ℝ) := by
    have h1 : Real.log (n : ℝ) * 1 ≤ Real.log (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hlog_pos.le
    linarith [show Real.log (n : ℝ) * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 2 by ring]
  have h2Δ : Real.exp 1 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ Δ := by
    have hΔ_ge_log : 6 * Real.log (n : ℝ) ≤ (Δ : ℝ) := by
      have h2_8 : 12 * (n : ℝ) ^ (2 / 100 : ℝ) ≤ (n : ℝ) ^ (8 / 100 : ℝ) := by
        have h6 : (100 : ℝ) ≤ (n : ℝ) ^ (6 / 100 : ℝ) :=
          le_trans h100 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        calc
          12 * (n : ℝ) ^ (2 / 100 : ℝ) ≤ (n : ℝ) ^ (6 / 100 : ℝ) * (n : ℝ) ^ (2 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hn_pos _).le
          _ = (n : ℝ) ^ (8 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    have hlog2_pos : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_lhs : Real.log (Real.exp 1 * (n : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ Δ) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (pow_pos hn_pos 2).ne', Real.log_exp, Real.log_pow, Real.log_pow]
      push_cast
      have h1 : (Δ : ℝ) * (1 / 2 : ℝ) ≤ (Δ : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_pos (Nat.cast_nonneg Δ)
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_lhs
  have hterm : ∀ s ∈ Finset.Icc 1 T₂,
      (n.choose s : ℝ) * ((s.choose 2).choose (Δ * s) : ℝ) * p ^ (Δ * s) ≤ (1 / (n : ℝ)) ^ s := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hm1 : 1 ≤ Δ * s := Nat.mul_pos hΔ_pos hs.1
    have hd := dense_subset_term_le (n := n) (s := s) (m := Δ * s) hs.1 hm1 hp0
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs.1
    have hs_le : (s : ℝ) ≤ 3 * (n : ℝ) ^ (79 / 100 : ℝ) :=
      le_trans (by exact_mod_cast hs.2) (Nat.floor_le (by positivity))
    have hbase : Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * ((Δ * s : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [Nat.cast_mul, div_le_iff₀ (by positivity)]
      have hsp : (s : ℝ) * p ≤ 3 * (n : ℝ) ^ (7 / 100 : ℝ) := by
        calc
          (s : ℝ) * p ≤ (3 * (n : ℝ) ^ (79 / 100 : ℝ)) * (n : ℝ) ^ (-(72 / 100 : ℝ)) :=
            mul_le_mul hs_le hp_hi hp0 (by positivity)
          _ = 3 * ((n : ℝ) ^ (79 / 100 : ℝ) * (n : ℝ) ^ (-(72 / 100 : ℝ))) := by ring
          _ = 3 * (n : ℝ) ^ (7 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h100_8 : 100 * (n : ℝ) ^ (7 / 100 : ℝ) ≤ (n : ℝ) ^ (8 / 100 : ℝ) := by
        calc
          100 * (n : ℝ) ^ (7 / 100 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (7 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right h100 (Real.rpow_pos_of_pos hn_pos _).le
          _ = (n : ℝ) ^ (8 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h9 : Real.exp 1 * ((s : ℝ) * p) ≤ 9 * (n : ℝ) ^ (7 / 100 : ℝ) := by
        have := mul_le_mul he3 hsp (by positivity) (by norm_num); linarith
      have hlhs : Real.exp 1 * (s : ℝ) ^ 2 * p ≤ (s : ℝ) * (9 * (n : ℝ) ^ (7 / 100 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h9 hs_pos.le
        linarith [show Real.exp 1 * (s : ℝ) ^ 2 * p = (s : ℝ) * (Real.exp 1 * ((s : ℝ) * p)) by ring]
      have hrhs : (s : ℝ) * (9 * (n : ℝ) ^ (7 / 100 : ℝ)) ≤ (s : ℝ) * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      linarith
    have hpow_Δ : (Real.exp 1 * (s : ℝ) ^ 2 * p / (2 * ((Δ * s : ℕ) : ℝ))) ^ (Δ * s)
        ≤ ((1 / 2 : ℝ) ^ Δ) ^ s := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) hbase (Δ * s)
    refine le_trans hd (le_trans (mul_le_mul_of_nonneg_left hpow_Δ (by positivity)) ?_)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ s
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
    have hdiv_le : Real.exp 1 * (n : ℝ) / (s : ℝ) ≤ Real.exp 1 * (n : ℝ) :=
      div_le_self (by positivity) hs1
    calc
      Real.exp 1 * (n : ℝ) / (s : ℝ) * (1 / 2 : ℝ) ^ Δ
        ≤ (Real.exp 1 * (n : ℝ)) * (1 / 2 : ℝ) ^ Δ := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (Real.exp 1 * (n : ℝ)) / (2 : ℝ) ^ Δ := by rw [one_div_pow, mul_one_div]
      _ ≤ 1 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos, one_mul]
          linarith [show Real.exp 1 * (n : ℝ) * (n : ℝ) = Real.exp 1 * (n : ℝ) ^ 2 by ring]
  have hgeom : ∑ s ∈ Finset.Icc 1 T₂, (1 / (n : ℝ)) ^ s ≤ 2 / (n : ℝ) := by
    set r : ℝ := 1 / (n : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr12 : r ≤ 1 / 2 := by
      dsimp only [r]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
    have hdir : ∀ k : ℕ, (1 - r) * ∑ j ∈ Finset.range k, r ^ (1 + j) = r - r ^ (1 + k) := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, mul_add, ihk]
        have : 1 + (k + 1) = (1 + k) + 1 := by omega
        rw [this, pow_succ]; ring
    have hbij : ∑ s ∈ Finset.Icc 1 T₂, r ^ s = ∑ j ∈ Finset.range T₂, r ^ (1 + j) := by
      refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Icc] at hs; congr 1; omega
    have hsub := hdir T₂
    rw [← hbij] at hsub
    have hnn : 0 ≤ r ^ (1 + T₂) := pow_nonneg hr0 _
    have h2r : 2 * r = 2 / (n : ℝ) := by dsimp only [r]; ring
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 1 T₂, r ^ s := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
    have hhalf_mul : (1 / 2 : ℝ) * ∑ s ∈ Finset.Icc 1 T₂, r ^ s ≤ (1 - r) * ∑ s ∈ Finset.Icc 1 T₂, r ^ s :=
      mul_le_mul_of_nonneg_right (by linarith) hsum_nn
    linarith
  have h2n_le : 2 / (n : ℝ) ≤ ε := by
    dsimp only [ε]
    rw [div_le_div_iff₀ hn_pos hlog_pos, one_mul]
    have h200 : (n : ℝ) ^ (2 / 100 : ℝ) ≤ (n : ℝ) / 2 := by
      have h98 : (2 : ℝ) ≤ (n : ℝ) ^ (98 / 100 : ℝ) :=
        le_trans (by norm_num) (le_trans h100 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_left h98 (Real.rpow_pos_of_pos hn_pos (2 / 100 : ℝ)).le
      rw [← Real.rpow_add hn_pos] at hmul
      norm_num at hmul
      linarith
    linarith
  exact le_trans (Finset.sum_le_sum hterm) (le_trans hgeom h2n_le)

/-- Sequential-selection numerical bound helper for Regime 2. -/
private theorem ak_regime2_seq_cond {n t D_max Δ L u0 : ℕ} {p : ℝ}
    (hn_ge1 : (1 : ℝ) ≤ (n : ℝ)) (hlog100 : (100 : ℝ) ≤ Real.log (n : ℝ))
    (hlog4 : (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (45 / 1000 : ℝ) / (10 ^ 13 : ℝ))
    (hp0 : 0 ≤ p) (hnp_ge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) * p)
    (ht_lower : (n : ℝ) * p / (4 * Real.log (n : ℝ)) ≤ (t : ℝ))
    (hL_ge1 : 1 ≤ L) (hL_le : (L : ℝ) ≤ 500 * Real.log (n : ℝ))
    (hD_le : (D_max : ℝ) ≤ 3 * (n : ℝ) * p) (hΔ_le : (Δ : ℝ) ≤ (n : ℝ) ^ (8 / 100 : ℝ))
    (h2u_lt_51 : ((2 * u0 : ℕ) : ℝ) < (n : ℝ) ^ (51 / 100 : ℝ)) :
    let q := L + 40; let E_max := 3200 * D_max * Δ; let m := t / (2 * L) + 1
    ((2 * u0 : ℕ) : ℝ) * (((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ)) < 1 := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set q := L + 40
  set E_max := 3200 * D_max * Δ
  set m := t / (2 * L) + 1
  have hq_le : (q : ℝ) ≤ 600 * Real.log (n : ℝ) := by dsimp only [q]; push_cast; linarith
  have ht_ge_n10 : (n : ℝ) ^ (1 / 8 : ℝ) / (4 * Real.log (n : ℝ)) ≤ (t : ℝ) :=
    le_trans (div_le_div_of_nonneg_right hnp_ge (by linarith)) ht_lower
  have ht_posR : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_ge_n10
  have hm_ge : (t : ℝ) / (2 * (L : ℝ)) ≤ (m : ℝ) := by
    have hnat : t < 2 * L * m := by
      dsimp only [m]
      have := Nat.lt_div_mul_add (a := t) (b := 2 * L) (by omega)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hR : (t : ℝ) < (2 * L * m : ℕ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hm_ge_log : 2 * Real.log (n : ℝ) ≤ (m : ℝ) := by
    have h1 : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / (4 * Real.log (n : ℝ)) / (1000 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by linarith), le_div_iff₀ (by linarith)]
      have h10 : (n : ℝ) ^ (45 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 4 := by
        have : (Real.log (n : ℝ)) ^ 3 * 1 ≤ (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [show (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 4 by ring]
      have h8k : 8000 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (45 / 1000 : ℝ) := by
        have h4 : (10 ^ 13 : ℝ) * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (45 / 1000 : ℝ) := by linarith
        have hc : (8000 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ (10 ^ 13 : ℝ) * (Real.log (n : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hlog_pos.le 3)
        have h34 : (10 ^ 13 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ (10 ^ 13 : ℝ) * (Real.log (n : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hlog3 (by norm_num)
        linarith
      linarith [show 2 * Real.log (n : ℝ) * (1000 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ))
        = 8000 * (Real.log (n : ℝ)) ^ 3 by ring]
    have h2 : (n : ℝ) ^ (1 / 8 : ℝ) / (4 * Real.log (n : ℝ)) / (1000 * Real.log (n : ℝ))
        ≤ (t : ℝ) / (2 * (L : ℝ)) := by
      calc
        _ ≤ (t : ℝ) / (1000 * Real.log (n : ℝ)) := div_le_div_of_nonneg_right ht_ge_n10 (by linarith)
        _ ≤ (t : ℝ) / (2 * (L : ℝ)) := div_le_div_of_nonneg_left ht_posR.le (by positivity) (by linarith)
    linarith
  have hfac_lb : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
    have hexp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
    have hterm_le : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := le_trans hterm_le hexp
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp h1
    linarith
  have hratio : Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ) / (t : ℝ)) / (m : ℝ) ≤ Real.exp (-1) := by
    have hE_le : (E_max : ℝ) ≤ 9600 * ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) := by
      have hEc : (E_max : ℝ) = 3200 * (D_max : ℝ) * (Δ : ℝ) := by dsimp only [E_max]; push_cast; ring
      rw [hEc]
      have h1 : 3200 * (D_max : ℝ) ≤ 9600 * ((n : ℝ) * p) := by linarith
      have := mul_le_mul h1 hΔ_le (Nat.cast_nonneg Δ) (by positivity)
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmt : (t : ℝ) ^ 2 / (2 * (L : ℝ)) ≤ (t : ℝ) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_ge ht_posR.le
      linarith [show (t : ℝ) * ((t : ℝ) / (2 * (L : ℝ))) = (t : ℝ) ^ 2 / (2 * (L : ℝ)) by ring]
    have hnum : Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ)) * (2 * (L : ℝ))
        ≤ Real.exp (-1) * (t : ℝ) ^ 2 := by
      have ht2_lb : ((n : ℝ) * p) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2) ≤ (t : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) ht_lower 2
        rw [div_pow] at this; convert this using 2; ring
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have h1 : Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ)) * (2 * (L : ℝ))
          ≤ 51840000000 * ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        have hqE : 3 * (q : ℝ) * (E_max : ℝ)
            ≤ 3 * (600 * Real.log (n : ℝ)) * (9600 * ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) hE_le (Nat.cast_nonneg _) (by positivity)
        have h2L : 2 * (L : ℝ) ≤ 1000 * Real.log (n : ℝ) := by linarith
        have heq : 3 * (3 * (600 * Real.log (n : ℝ)) * (9600 * ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ)))
            * (1000 * Real.log (n : ℝ))
            = 51840000000 * ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
        rw [← heq]
        exact mul_le_mul (mul_le_mul he3 hqE (by positivity) (by norm_num)) h2L (by positivity) (by positivity)
      have h2 : 51840000000 * ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2
          ≤ (1 / 4 : ℝ) * (((n : ℝ) * p) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2)) := by
        have hden : 0 < 64 * (Real.log (n : ℝ)) ^ 2 := by positivity
        rw [show (1 / 4 : ℝ) * (((n : ℝ) * p) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2))
          = ((n : ℝ) * p) ^ 2 / (64 * (Real.log (n : ℝ)) ^ 2) by ring, le_div_iff₀ hden]
        have h4 : (10 ^ 13 : ℝ) * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (45 / 1000 : ℝ) := by linarith
        have hpow125 : (n : ℝ) ^ (8 / 100 : ℝ) * (n : ℝ) ^ (45 / 1000 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hprod_le : (10 ^ 13 : ℝ) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) * p := by
          calc
            (10 ^ 13 : ℝ) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 4
              = (n : ℝ) ^ (8 / 100 : ℝ) * ((10 ^ 13 : ℝ) * (Real.log (n : ℝ)) ^ 4) := by ring
            _ ≤ (n : ℝ) ^ (8 / 100 : ℝ) * (n : ℝ) ^ (45 / 1000 : ℝ) :=
                mul_le_mul_of_nonneg_left h4 (Real.rpow_pos_of_pos hn_pos _).le
            _ = (n : ℝ) ^ (1 / 8 : ℝ) := hpow125
            _ ≤ (n : ℝ) * p := hnp_ge
        have hconst : (51840000000 : ℝ) * 64 ≤ (10 ^ 13 : ℝ) := by norm_num
        have hnn : 0 ≤ ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by positivity
        calc
          51840000000 * ((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 2 * (64 * (Real.log (n : ℝ)) ^ 2)
            = (51840000000 * 64) * (((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 4) := by ring
          _ ≤ (10 ^ 13 : ℝ) * (((n : ℝ) * p) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_right hconst hnn
          _ = ((n : ℝ) * p) * ((10 ^ 13 : ℝ) * (n : ℝ) ^ (8 / 100 : ℝ) * (Real.log (n : ℝ)) ^ 4) := by ring
          _ ≤ ((n : ℝ) * p) * ((n : ℝ) * p) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = ((n : ℝ) * p) ^ 2 := by ring
      exact le_trans h1 (le_trans h2 (mul_le_mul he14 ht2_lb (by positivity) (Real.exp_pos _).le))
    rw [div_le_iff₀ hm_pos, ← mul_div_assoc, div_le_iff₀ ht_posR]
    calc
      Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ))
        = (Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ)) * (2 * (L : ℝ))) / (2 * (L : ℝ)) := by
          field_simp [show (2 : ℝ) * (L : ℝ) ≠ 0 by positivity]
      _ ≤ (Real.exp (-1) * (t : ℝ) ^ 2) / (2 * (L : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = Real.exp (-1) * ((t : ℝ) ^ 2 / (2 * (L : ℝ))) := by ring
      _ ≤ Real.exp (-1) * ((t : ℝ) * (m : ℝ)) := mul_le_mul_of_nonneg_left hmt (Real.exp_pos _).le
      _ = Real.exp (-1) * (m : ℝ) * (t : ℝ) := by ring
  have hpow_m : ((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1 : ((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ)
        ≤ (Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ) / (t : ℝ)) / (m : ℝ)) ^ m := by
      have heq : (Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ) / (t : ℝ)) / (m : ℝ)) ^ m
          = ((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / ((m : ℝ) / Real.exp 1) ^ m := by
        rw [← div_pow]; congr 1; field_simp [(Real.exp_pos 1).ne', hm_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_lb
    have h2 : (Real.exp 1 * (3 * (q : ℝ) * (E_max : ℝ) / (t : ℝ)) / (m : ℝ)) ^ m ≤ Real.exp (-1) ^ m :=
      pow_le_pow_left₀ (by positivity) hratio m
    have h3 : Real.exp (-1) ^ m ≤ 1 / (n : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      calc
        Real.exp ((m : ℝ) * (-1)) ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (n : ℝ) ^ 2 := by
          rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (pow_pos hn_pos 2), inv_eq_one_div]
    exact le_trans h1 (le_trans h2 h3)
  have h2u_lt : ((2 * u0 : ℕ) : ℝ) < (n : ℝ) ^ 2 := by
    have h2 : (n : ℝ) ^ (51 / 100 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    linarith
  calc
    ((2 * u0 : ℕ) : ℝ) * (((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ))
      ≤ ((2 * u0 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_m (Nat.cast_nonneg _)
    _ < (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := mul_lt_mul_of_pos_right h2u_lt (by positivity)
    _ = 1 := by field_simp [hn_pos.ne']

/-- **Uniform Regime 2 Theorem (`n^{-7/8} ≤ p ≤ n^{-72/100}`):**
For all sufficiently large `n` and ALL `p ∈ [n^{-7/8}, n^{-72/100}]`,
`P(χ(G(n, p)) ∈ {t, t + 1}) ≥ 1 - 10 / Real.log n`. -/
theorem ak_regime2_uniform :
    ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ p : ℝ,
      (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ p → p ≤ (n : ℝ) ^ (-(72 / 100 : ℝ)) →
      let t := akThreshold n p (1 / Real.log (n : ℝ))
      1 - 10 / Real.log (n : ℝ)
        ≤ gnpProb n p (fun G => G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞)) := by
  obtain ⟨N₀, hN₀⟩ := ak_upper_pseudorandom_uniform
  have hlog_big : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop 100
  have hdel_cap : ∀ᶠ n : ℕ in atTop,
      2 * (2 * Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) * Real.sqrt (n : ℝ))
        ≤ (n : ℝ) ^ (51 / 100 : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 100 :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1 / 100)).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 100, hlog_big, h1] with n hn hlog h1n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hsq1 : Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) ≤ Real.log (n : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) / 100 := by
      have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h1n; linarith [pow_one (Real.log (n : ℝ))]
    have hsqn : Real.sqrt (n : ℝ) = (n : ℝ) ^ (50 / 100 : ℝ) := by rw [Real.sqrt_eq_rpow]; norm_num
    have hprod : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ) = (n : ℝ) ^ (51 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsqn]
    have hnn : 0 ≤ (n : ℝ) ^ (50 / 100 : ℝ) := (Real.rpow_pos_of_pos hn_pos _).le
    have h1' : 4 * Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) * (n : ℝ) ^ (50 / 100 : ℝ)
        ≤ 4 * ((n : ℝ) ^ (1 / 100 : ℝ) / 100) * (n : ℝ) ^ (50 / 100 : ℝ) := by nlinarith
    have h2' : 4 * ((n : ℝ) ^ (1 / 100 : ℝ) / 100) * (n : ℝ) ^ (50 / 100 : ℝ)
        = (4 / 100 : ℝ) * ((n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ)) := by ring
    rw [hprod] at h2'
    have : 0 ≤ (n : ℝ) ^ (51 / 100 : ℝ) := (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith
  have hmed_asymp : ∀ᶠ n : ℕ in atTop,
      -- Medium sparsity `|S'| ≤ ⌊3 n^{0.79}⌋`, `Δ = ⌊n^{0.08}⌋`:
      -- `(e * n) * (e * (3 n^{0.79}) * n^{-0.72} / (2 n^{0.08}))^{n^{0.08}} ≤ 1 / (2 log n)`
      (100 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) ∧
      (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ) ^ (45 / 1000 : ℝ) / (10 ^ 13 : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (2 / 100 : ℝ) / (10 ^ 5 : ℝ) ∧
      (4 * Real.exp 1 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
    have h2 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ (45 / 1000 : ℝ) ≤ 1 / (10 ^ 13 : ℝ) :=
      (tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 45 / 1000)).eventually (Iic_mem_nhds (by norm_num))
    have h3 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (2 / 100 : ℝ) ≤ 1 / (10 ^ 5 : ℝ) :=
      (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 2 / 100)).eventually (Iic_mem_nhds (by norm_num))
    have h4 : ∀ᶠ n : ℕ in atTop, (4 * Real.exp 1 : ℝ) ≤ (n : ℝ) ^ (16 / 100 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 16 / 100)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 100, h1, h2, h3, h4] with n hn h1n h2n h3n h4n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨h1n, ?_, ?_, h4n⟩
    · have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h2n; linarith
    · have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h3n; linarith
  have hall := (eventually_ge_atTop (max N₀ 10000)).and (hlog_big.and (hdel_cap.and hmed_asymp))
  rcases Filter.eventually_atTop.mp hall with ⟨N₂, hN₂⟩
  refine ⟨N₂, fun n hn p hp_lo hp_hi => ?_⟩
  rcases hN₂ n hn with ⟨hn_big, hlog100, hdelcap, h100, hlog4, hlog2, h4e⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_hi55 : p ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) :=
    le_trans hp_hi (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  have hp_pos : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hp_lo
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := by
    refine le_trans hp_hi55 ?_
    rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
    exact Real.one_le_rpow hn_ge1 (by norm_num)
  set ε : ℝ := 1 / Real.log (n : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one hlog_pos).mpr (by linarith)
  set t := akThreshold n p ε
  have ht_pos : 1 ≤ t := akThreshold_pos (by omega) hε0 hε1
  have hlow_tail : gnpProb n p (fun G => G.chromaticNumber ≤ ((t - 1 : ℕ) : ℕ∞)) < ε :=
    akThreshold_lt_prob hε1 (by omega)
  have htwo := gnpProb_two_point_of_tails (n := n) ht_pos hp0 hp1
  -- Extract the 4 shared pseudorandom bounds
  obtain ⟨hpr_small, hpr_deg, hpr_ind, hpr_P3⟩ := hN₀ n (le_trans (le_max_left _ _) hn_big) p hp_lo hp_hi55
  set T₁ : ℕ := Nat.floor ((n : ℝ) ^ (51 / 100 : ℝ))
  set D_max : ℕ := Nat.floor (3 * (n : ℝ) * p)
  set a_ind : ℕ := Nat.ceil (3 * Real.log (n : ℝ) / p)
  set ℓ₀ : ℕ := max (Nat.ceil (4 * Real.log (n : ℝ))) (Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3))
  set L : ℕ := 107 * ℓ₀
  -- Lower bound `t ≥ (n * p) / (4 * log n)` directly from `hpr_ind`!
  have hnp_ge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) * p := by
    calc
      (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hp_lo hn_pos.le
  have hnp_le : (n : ℝ) * p ≤ (n : ℝ) ^ (28 / 100 : ℝ) := by
    calc
      (n : ℝ) * p ≤ (n : ℝ) * (n : ℝ) ^ (-(72 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hp_hi hn_pos.le
      _ = (n : ℝ) ^ (28 / 100 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
  have ht_lower : (n : ℝ) * p / (4 * Real.log (n : ℝ)) ≤ (t : ℝ) :=
    akThreshold_ge_div_four_log hlog100 hp_pos hp1 hpr_ind
  -- Now medium-set sparsity bound for `|S'| ≤ T₂ := ⌊3 n^{0.79}⌋`, `Δ := ⌊n^{0.08}⌋`:
  set T₂ : ℕ := Nat.floor (3 * (n : ℝ) ^ (79 / 100 : ℝ))
  set Δ : ℕ := Nat.floor ((n : ℝ) ^ (8 / 100 : ℝ))
  have hpr_med : gnpProb n p (fun G => ∃ S : Finset (Fin n),
      1 ≤ S.card ∧ S.card ≤ T₂ ∧ Δ * S.card ≤ inducedEdgeCount G S) ≤ ε :=
    ak_regime2_med_sparse (le_trans (le_max_right N₀ 10000) hn_big) hlog100 h100 hlog2 hp0 hp1 hp_hi
  -- Vertex-deletion bound (Lemma 2.3)
  set lam : ℝ := Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
  have hlam_sq : lam ^ 2 = 2 * Real.log (Real.log (n : ℝ)) + 1 := Real.sq_sqrt (by linarith)
  have hexp_lt : Real.exp (-(lam ^ 2 / 2)) < ε := by
    rw [hlam_sq]
    have harg : -((2 * Real.log (Real.log (n : ℝ)) + 1) / 2)
        = -Real.log (Real.log (n : ℝ)) - 1 / 2 := by ring
    rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_log hlog_pos]
    have he1 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    dsimp only [ε]; rw [inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    nlinarith [div_pos one_pos hlog_pos]
  have hdel_prob := gnpProb_minDelToColorable_lt (n := n) (t := t) (by omega) hp0 hp1 hlam_pos
    (akThreshold_ge_prob hε1) hexp_lt
  -- Verify numeric parameters of `ak_regime2_deterministic`:
  have hℓ₀_eq : ℓ₀ = Nat.ceil (4 * Real.log (n : ℝ)) := by
    dsimp only [ℓ₀]
    refine max_eq_left (Nat.ceil_mono ?_)
    have hp3 : p ^ 3 ≤ ((n : ℝ) ^ (-(72 / 100 : ℝ))) ^ 3 := pow_le_pow_left₀ hp0 hp_hi 3
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at hp3
    have h1 : (n : ℝ) ^ 2 * p ^ 3 ≤ (n : ℝ) ^ (-(16 / 100 : ℝ)) := by
      calc
        (n : ℝ) ^ 2 * p ^ 3 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-(72 / 100 : ℝ) * (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hp3 (sq_nonneg _)
        _ = (n : ℝ) ^ (-(16 / 100 : ℝ)) := by
          rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hn_pos]; norm_num
    have h2 : 4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3 ≤ 1 := by
      calc
        4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3 = (4 * Real.exp 1) * ((n : ℝ) ^ 2 * p ^ 3) := by ring
        _ ≤ (n : ℝ) ^ (16 / 100 : ℝ) * (n : ℝ) ^ (-(16 / 100 : ℝ)) :=
            mul_le_mul h4e h1 (by positivity) (Real.rpow_pos_of_pos hn_pos _).le
        _ = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
    linarith
  have hL_le : (L : ℝ) ≤ 500 * Real.log (n : ℝ) := by
    have hℓ_lt : (ℓ₀ : ℝ) < 4 * Real.log (n : ℝ) + 1 := by rw [hℓ₀_eq]; exact Nat.ceil_lt_add_one (by linarith)
    have : (L : ℝ) = 107 * (ℓ₀ : ℝ) := by dsimp only [L]; norm_cast
    linarith
  have hL_ge1 : 1 ≤ L := by
    have : (1 : ℝ) < (ℓ₀ : ℝ) := by rw [hℓ₀_eq]; exact lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    have hℓ1 : 1 ≤ ℓ₀ := by exact_mod_cast this.le
    dsimp only [L]; omega
  have hq_le : ((L + 40 : ℕ) : ℝ) ≤ 600 * Real.log (n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  have ht_ge_n10 : (n : ℝ) ^ (1 / 8 : ℝ) / (4 * Real.log (n : ℝ)) ≤ (t : ℝ) :=
    le_trans (div_le_div_of_nonneg_right hnp_ge (by linarith)) ht_lower
  have ht_ge_big : 4 * ((L : ℝ) + 40) ≤ (t : ℝ) := by
    have h1 : 2400 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / (4 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]
      have h2100 : (n : ℝ) ^ (2 / 100 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have h105 : 100000 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (2 / 100 : ℝ) := by
        have hpow : (10 ^ 5 : ℝ) = 100000 := by norm_num
        rw [hpow] at hlog2; linarith
      have hnn : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      linarith [show 2400 * Real.log (n : ℝ) * (4 * Real.log (n : ℝ)) = 9600 * (Real.log (n : ℝ)) ^ 2 by ring]
    push_cast at hq_le; linarith
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have hqt : L + 40 ≤ t / 2 := by
    have : (2 * ((L : ℝ) + 40) + 1) ≤ (t : ℝ) := by linarith
    have hnat : 2 * (L + 40) + 1 ≤ t := by exact_mod_cast this
    omega
  -- Check the sequential probability condition `2 * |U₀| * ((3 * q * E_max / t)^m / m!) < 1`!
  have hseq_cond : ∀ u0 : ℕ, (u0 : ℝ) < 2 * lam * Real.sqrt (n : ℝ) →
      let q := L + 40; let E_max := 3200 * D_max * Δ; let m := t / (2 * L) + 1
      ((2 * u0 : ℕ) : ℝ) * (((3 * (q : ℝ) * (E_max : ℝ)) / (t : ℝ)) ^ m / (m.factorial : ℝ)) < 1 :=
    fun u0 hu0 => ak_regime2_seq_cond hn_ge1 hlog100 hlog4 hp0 hnp_ge ht_lower hL_ge1 hL_le
      (Nat.floor_le (by positivity)) (Nat.floor_le (Real.rpow_pos_of_pos hn_pos _).le)
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
  -- Combine all 5 failure events (`del`, `small`, `deg`, `med`, `P3`) via `ak_regime2_deterministic`!
  set Bad1 : SimpleGraph (Fin n) → Prop := fun G => 2 * lam * Real.sqrt (n : ℝ) ≤ (minDelToColorable G t : ℝ)
  set Bad2 : SimpleGraph (Fin n) → Prop := fun G => ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T₁ ∧ 20 * S.card ≤ inducedEdgeCount G S
  set Bad3 : SimpleGraph (Fin n) → Prop := fun G => ∃ v : Fin n, D_max + 1 ≤ (Finset.univ.filter (G.Adj v)).card
  set Bad4 : SimpleGraph (Fin n) → Prop := fun G => ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T₂ ∧ Δ * S.card ≤ inducedEdgeCount G S
  set Bad5 : SimpleGraph (Fin n) → Prop := fun G => ∃ u v : Fin n, L ≤ (P3 G u v).card
  have hup_sub : gnpProb n p (fun G => ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞))
      ≤ gnpProb n p (fun G => Bad1 G ∨ (Bad2 G ∨ (Bad3 G ∨ (Bad4 G ∨ Bad5 G)))) := by
    refine gnpProb_mono hp0 hp1 fun G hnot => ?_
    by_contra hgood; dsimp only [Bad1, Bad2, Bad3, Bad4, Bad5] at hgood; push Not at hgood
    rcases hgood with ⟨hg1, hg2, hg3, hg4, hg5⟩
    rcases minDelToColorable_spec G t with ⟨U₀, hU₀_card, hcol₀⟩
    have hU₀_lt : (U₀.card : ℝ) < 2 * lam * Real.sqrt (n : ℝ) := by rwa [hU₀_card]
    have h2U_le_T₁ : 2 * U₀.card ≤ T₁ := Nat.le_floor (by
      have : ((2 * U₀.card : ℕ) : ℝ) < (n : ℝ) ^ (51 / 100 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact this.le)
    have h2UD_le_T₂ : 2 * U₀.card * D_max ≤ T₂ := Nat.le_floor (by
      have hU_le : ((2 * U₀.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) :=
        le_trans (by exact_mod_cast h2U_le_T₁) (Nat.floor_le (Real.rpow_pos_of_pos hn_pos _).le)
      have hD_le : (D_max : ℝ) ≤ 3 * (n : ℝ) ^ (28 / 100 : ℝ) :=
        le_trans (Nat.floor_le (by positivity)) (by linarith)
      rw [Nat.cast_mul]
      calc
        ((2 * U₀.card : ℕ) : ℝ) * (D_max : ℝ)
          ≤ (n : ℝ) ^ (51 / 100 : ℝ) * (3 * (n : ℝ) ^ (28 / 100 : ℝ)) :=
            mul_le_mul hU_le hD_le (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hn_pos _).le
        _ = 3 * ((n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ (28 / 100 : ℝ)) := by ring
        _ = 3 * (n : ℝ) ^ (79 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num)
    apply hnot
    rw [chromaticNumber_le_iff_colorable_bridge]
    refine ak_regime2_deterministic ht2 hL_ge1 hqt G U₀ hcol₀
      (fun S hSne hSle => hg2 S (Finset.card_pos.mpr hSne) (le_trans hSle h2U_le_T₁))
      (fun v => Nat.lt_succ_iff.mp (hg3 v))
      (fun S' hS'le => by
        by_cases hS'e : S' = ∅
        · subst hS'e
          unfold inducedEdgeCount
          have hem : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ (∅ : Finset (Fin n))) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e _ h
            refine Sym2.ind (fun u v => ?_) e h
            intro huv; exact Finset.notMem_empty u (huv u (Sym2.mem_mk_left u v))
          rw [hem, Finset.card_empty]; exact Nat.zero_le _
        · exact (hg4 S' (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS'e)) (le_trans hS'le h2UD_le_T₂)).le)
      (fun u v => (hg5 u v).le)
      (hseq_cond U₀.card hU₀_lt)
  have hu1 := gnpProb_union_le hp0 hp1 Bad1 (fun G => Bad2 G ∨ (Bad3 G ∨ (Bad4 G ∨ Bad5 G)))
  have hu2 := gnpProb_union_le hp0 hp1 Bad2 (fun G => Bad3 G ∨ (Bad4 G ∨ Bad5 G))
  have hu3 := gnpProb_union_le hp0 hp1 Bad3 (fun G => Bad4 G ∨ Bad5 G)
  have hu4 := gnpProb_union_le hp0 hp1 Bad4 Bad5
  have h10 : 10 / Real.log (n : ℝ) = 10 * ε := by dsimp only [ε]; ring
  linarith

/-- LLL numerical condition helper for Regime 3 (`n^{-72/100} ≤ p ≤ n^{-11/20}`). -/
private theorem ak_regime3_lll_cond {n t u0 : ℕ} {p : ℝ}
    (hn_ge1 : (1 : ℝ) ≤ (n : ℝ)) (hlog100 : (100 : ℝ) ≤ Real.log (n : ℝ))
    (hlog3n : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (4 / 100 : ℝ) / (10 ^ 10 : ℝ))
    (hp0 : 0 ≤ p) (hp_hi : p ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)))
    (hnp_ge : (n : ℝ) ^ (28 / 100 : ℝ) ≤ (n : ℝ) * p)
    (ht_lower : (n : ℝ) * p / (4 * Real.log (n : ℝ)) ≤ (t : ℝ))
    (ht40 : 40 ≤ t)
    (h2u_le : ((2 * u0 : ℕ) : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ)) :
    let ℓ₀ : ℕ := max (Nat.ceil (4 * Real.log (n : ℝ))) (Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3))
    let L₃ : ℕ := 107 * ℓ₀
    4 * (40 / (t : ℝ)) ^ 2 * ((4 * (2 * u0) * L₃ + 1 : ℕ) : ℝ) ≤ 1 := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set ℓ₀ : ℕ := max (Nat.ceil (4 * Real.log (n : ℝ))) (Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3))
  set L₃ : ℕ := 107 * ℓ₀
  have hL3_ge1 : 1 ≤ L₃ := by
    have : (1 : ℝ) < (ℓ₀ : ℝ) := lt_of_lt_of_le (by linarith : (1 : ℝ) < 4 * Real.log (n : ℝ))
      (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left _ _)))
    have hℓ1 : 1 ≤ ℓ₀ := by exact_mod_cast this.le
    dsimp only [L₃]; omega
  have ht_posR : (0 : ℝ) < (t : ℝ) := by positivity
  have ht2_lb : ((n : ℝ) * p) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2) ≤ (t : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) ht_lower 2
    rw [div_pow] at this; convert this using 2; ring
  have hdeg_le : ((4 * (2 * u0) * L₃ + 1 : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn_ge1 (by norm_num)) (by exact_mod_cast hL3_ge1)
    push_cast
    have h2u' : 2 * (u0 : ℝ) ≤ (n : ℝ) ^ (51 / 100 : ℝ) := by
      have := h2u_le; push_cast at this; linarith
    have hmul : 4 * (2 * (u0 : ℝ)) * (L₃ : ℝ) ≤ 4 * (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2u' (Nat.cast_nonneg L₃); linarith
    linarith
  have hmain : 512000 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ)
      ≤ ((n : ℝ) * p) ^ 2 := by
    have hlog3_le : (10 ^ 10 : ℝ) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by linarith
    by_cases hcase : Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3) ≤ Nat.ceil (4 * Real.log (n : ℝ))
    · have hℓ_eq : ℓ₀ = Nat.ceil (4 * Real.log (n : ℝ)) := max_eq_left hcase
      have hL_le : (L₃ : ℝ) ≤ 500 * Real.log (n : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log (n : ℝ) by linarith)
        have : (L₃ : ℝ) = 107 * (ℓ₀ : ℝ) := by dsimp only [L₃]; norm_cast
        rw [hℓ_eq] at this; linarith
      have hnp2_ge : (n : ℝ) ^ (56 / 100 : ℝ) ≤ ((n : ℝ) * p) ^ 2 := by
        have := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hnp_ge 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at this
        have h56 : (28 / 100 : ℝ) * (2 : ℕ) = (56 / 100 : ℝ) := by norm_num
        rw [h56] at this; exact this
      have h55 : (n : ℝ) ^ (55 / 100 : ℝ) ≤ (n : ℝ) ^ (56 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hsum55 : (n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ (4 / 100 : ℝ) = (n : ℝ) ^ (55 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc
        512000 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ)
          ≤ 512000 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (51 / 100 : ℝ) * (500 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ = (n : ℝ) ^ (51 / 100 : ℝ) * (256000000 * (Real.log (n : ℝ)) ^ 3) := by ring
        _ ≤ (n : ℝ) ^ (51 / 100 : ℝ) * ((10 ^ 10 : ℝ) * (Real.log (n : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hlog_pos.le 3))
              (Real.rpow_pos_of_pos hn_pos _).le
        _ ≤ (n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ (4 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog3_le (Real.rpow_pos_of_pos hn_pos _).le
        _ = (n : ℝ) ^ (55 / 100 : ℝ) := hsum55
        _ ≤ ((n : ℝ) * p) ^ 2 := le_trans h55 hnp2_ge
    · push Not at hcase
      have hℓ_eq : ℓ₀ = Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3) := max_eq_right hcase.le
      have hge400 : (400 : ℝ) ≤ (ℓ₀ : ℝ) := by
        have : (400 : ℝ) ≤ (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
        have hltR : (Nat.ceil (4 * Real.log (n : ℝ)) : ℝ) < (ℓ₀ : ℝ) := by rw [hℓ_eq]; exact_mod_cast hcase
        linarith
      have h1_le_term : (1 : ℝ) ≤ 4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3 := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3 by positivity)
        rw [← hℓ_eq] at hlt; linarith
      have hL_le : (L₃ : ℝ) ≤ 2600 * (n : ℝ) ^ 2 * p ^ 3 := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3 by positivity)
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hnn_np : 0 ≤ (n : ℝ) ^ 2 * p ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg hp0 3)
        have hℓ_le : (ℓ₀ : ℝ) ≤ 24 * (n : ℝ) ^ 2 * p ^ 3 := by
          rw [hℓ_eq]
          have h8 : 8 * Real.exp 1 * ((n : ℝ) ^ 2 * p ^ 3) ≤ 24 * ((n : ℝ) ^ 2 * p ^ 3) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn_np
          linarith
        have hLc : (L₃ : ℝ) = 107 * (ℓ₀ : ℝ) := by dsimp only [L₃]; norm_cast
        have h2568 : (107 * 24 : ℝ) * ((n : ℝ) ^ 2 * p ^ 3) ≤ 2600 * ((n : ℝ) ^ 2 * p ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn_np
        linarith
      have h51p : (n : ℝ) ^ (51 / 100 : ℝ) * p ≤ (n : ℝ) ^ (-(4 / 100 : ℝ)) := by
        calc
          (n : ℝ) ^ (51 / 100 : ℝ) * p ≤ (n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ (-(11 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left hp_hi (Real.rpow_pos_of_pos hn_pos _).le
          _ = (n : ℝ) ^ (-(4 / 100 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hlog2_le : (10 ^ 12 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
        have h100_le : (10 ^ 12 : ℝ) ≤ (10 ^ 10 : ℝ) * Real.log (n : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hlog100 (by norm_num : (0 : ℝ) ≤ (10 ^ 10 : ℝ))
          have h12 : (10 ^ 12 : ℝ) = (10 ^ 10 : ℝ) * 100 := by norm_num
          linarith
        have h1 : (10 ^ 12 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ ((10 ^ 10 : ℝ) * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h100_le (sq_nonneg _)
        linarith [show ((10 ^ 10 : ℝ) * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2
          = (10 ^ 10 : ℝ) * (Real.log (n : ℝ)) ^ 3 by ring]
      have hprod1 : (10 ^ 12 : ℝ) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (51 / 100 : ℝ) * p) ≤ 1 := by
        calc
          (10 ^ 12 : ℝ) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (51 / 100 : ℝ) * p)
            ≤ (n : ℝ) ^ (4 / 100 : ℝ) * (n : ℝ) ^ (-(4 / 100 : ℝ)) :=
              mul_le_mul hlog2_le h51p (by positivity) (Real.rpow_pos_of_pos hn_pos _).le
          _ = 1 := by rw [← Real.rpow_add hn_pos]; norm_num
      calc
        512000 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ)
          ≤ 512000 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (51 / 100 : ℝ) * (2600 * (n : ℝ) ^ 2 * p ^ 3) :=
            mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ = ((512000 * 2600 : ℝ) * ((Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (51 / 100 : ℝ) * p))) * ((n : ℝ) * p) ^ 2 := by ring
        _ ≤ ((10 ^ 12 : ℝ) * ((Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (51 / 100 : ℝ) * p))) * ((n : ℝ) * p) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg _)
        _ = ((10 ^ 12 : ℝ) * (Real.log (n : ℝ)) ^ 2 * ((n : ℝ) ^ (51 / 100 : ℝ) * p)) * ((n : ℝ) * p) ^ 2 := by ring
        _ ≤ 1 * ((n : ℝ) * p) ^ 2 := mul_le_mul_of_nonneg_right hprod1 (sq_nonneg _)
        _ = ((n : ℝ) * p) ^ 2 := one_mul _
  have hnum_le_t2 : 6400 * ((4 * (2 * u0) * L₃ + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
    have h1 : 6400 * ((4 * (2 * u0) * L₃ + 1 : ℕ) : ℝ) ≤ 32000 * (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ) := by linarith
    have h2 : 32000 * (n : ℝ) ^ (51 / 100 : ℝ) * (L₃ : ℝ) ≤ ((n : ℝ) * p) ^ 2 / (16 * (Real.log (n : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  rw [div_pow, show 4 * ((40 : ℝ) ^ 2 / (t : ℝ) ^ 2) * ((4 * (2 * u0) * L₃ + 1 : ℕ) : ℝ)
    = (6400 * ((4 * (2 * u0) * L₃ + 1 : ℕ) : ℝ)) / (t : ℝ) ^ 2 by ring]
  exact (div_le_one (pow_pos ht_posR 2)).mpr hnum_le_t2

/-- **Uniform Regime 3 Theorem (`n^{-72/100} ≤ p ≤ n^{-11/20}`):**
For all sufficiently large `n` and ALL `p ∈ [n^{-72/100}, n^{-11/20}]`,
`P(χ(G(n, p)) ∈ {t, t + 1}) ≥ 1 - 10 / Real.log n`. -/
theorem ak_regime3_uniform :
    ∃ N₃ : ℕ, ∀ n ≥ N₃, ∀ p : ℝ,
      (n : ℝ) ^ (-(72 / 100 : ℝ)) ≤ p → p ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) →
      let t := akThreshold n p (1 / Real.log (n : ℝ))
      1 - 10 / Real.log (n : ℝ)
        ≤ gnpProb n p (fun G => G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞)) := by
  obtain ⟨N₀, hN₀⟩ := ak_upper_pseudorandom_uniform
  have hlog_big : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop 100
  have hdel_cap : ∀ᶠ n : ℕ in atTop,
      2 * (2 * Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) * Real.sqrt (n : ℝ))
        ≤ (n : ℝ) ^ (51 / 100 : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 1 / (n : ℝ) ^ (1 / 100 : ℝ) ≤ 1 / 100 :=
      (tendsto_log_pow_div_rpow_zero 1 (by norm_num : (0 : ℝ) < 1 / 100)).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 100, hlog_big, h1] with n hn hlog h1n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hsq1 : Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) ≤ Real.log (n : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) / 100 := by
      have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h1n; linarith [pow_one (Real.log (n : ℝ))]
    have hsqn : Real.sqrt (n : ℝ) = (n : ℝ) ^ (50 / 100 : ℝ) := by rw [Real.sqrt_eq_rpow]; norm_num
    have hprod : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ) = (n : ℝ) ^ (51 / 100 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsqn]
    have hnn : 0 ≤ (n : ℝ) ^ (50 / 100 : ℝ) := (Real.rpow_pos_of_pos hn_pos _).le
    have h1' : 4 * Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1) * (n : ℝ) ^ (50 / 100 : ℝ)
        ≤ 4 * ((n : ℝ) ^ (1 / 100 : ℝ) / 100) * (n : ℝ) ^ (50 / 100 : ℝ) := by nlinarith
    have h2' : 4 * ((n : ℝ) ^ (1 / 100 : ℝ) / 100) * (n : ℝ) ^ (50 / 100 : ℝ)
        = (4 / 100 : ℝ) * ((n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (50 / 100 : ℝ)) := by ring
    rw [hprod] at h2'
    have : 0 ≤ (n : ℝ) ^ (51 / 100 : ℝ) := (Real.rpow_pos_of_pos hn_pos _).le
    nlinarith
  have hlog3 : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (4 / 100 : ℝ) / (10 ^ 10 : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ (4 / 100 : ℝ) ≤ 1 / (10 ^ 10 : ℝ) :=
      (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 4 / 100)).eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 100, h1] with n hn h1n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h1n; linarith
  have hall := (eventually_ge_atTop (max N₀ 10000)).and (hlog_big.and (hdel_cap.and hlog3))
  rcases Filter.eventually_atTop.mp hall with ⟨N₃, hN₃⟩
  refine ⟨N₃, fun n hn p hp_lo hp_hi => ?_⟩
  rcases hN₃ n hn with ⟨hn_big, hlog100, hdelcap, hlog3n⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_lo78 : (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ p :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hp_lo
  have hp_pos : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hp_lo
  have hp0 : 0 ≤ p := hp_pos.le
  have hp1 : p ≤ 1 := by
    refine le_trans hp_hi ?_
    rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
    exact Real.one_le_rpow hn_ge1 (by norm_num)
  set ε : ℝ := 1 / Real.log (n : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one hlog_pos).mpr (by linarith)
  set t := akThreshold n p ε
  have ht_pos : 1 ≤ t := akThreshold_pos (by omega) hε0 hε1
  have hlow_tail : gnpProb n p (fun G => G.chromaticNumber ≤ ((t - 1 : ℕ) : ℕ∞)) < ε :=
    akThreshold_lt_prob hε1 (by omega)
  have htwo := gnpProb_two_point_of_tails (n := n) ht_pos hp0 hp1
  obtain ⟨hpr_small, _, hpr_ind, hpr_P3⟩ := hN₀ n (le_trans (le_max_left _ _) hn_big) p hp_lo78 hp_hi
  set T₁ : ℕ := Nat.floor ((n : ℝ) ^ (51 / 100 : ℝ))
  set ℓ₀ : ℕ := max (Nat.ceil (4 * Real.log (n : ℝ))) (Nat.ceil (4 * Real.exp 1 * (n : ℝ) ^ 2 * p ^ 3))
  set L₃ : ℕ := 107 * ℓ₀
  have hnp_ge : (n : ℝ) ^ (28 / 100 : ℝ) ≤ (n : ℝ) * p := by
    calc
      (n : ℝ) ^ (28 / 100 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(72 / 100 : ℝ)) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hp_lo hn_pos.le
  have ht_lower : (n : ℝ) * p / (4 * Real.log (n : ℝ)) ≤ (t : ℝ) :=
    akThreshold_ge_div_four_log hlog100 hp_pos hp1 hpr_ind
  have ht40 : 40 ≤ t := by
    have h4 : (n : ℝ) ^ (4 / 100 : ℝ) ≤ (n : ℝ) ^ (28 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    have h40R : (40 : ℝ) ≤ (t : ℝ) := by
      have h1 : 160 * Real.log (n : ℝ) ≤ (n : ℝ) * p := by
        have hlog_sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        have hlog_lt3 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hlog_sq hlog_pos.le
          linarith [show Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 3 by ring]
        linarith
      have h2 : (40 : ℝ) ≤ (n : ℝ) * p / (4 * Real.log (n : ℝ)) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    exact_mod_cast h40R
  -- Vertex-deletion bound (Lemma 2.3)
  set lam : ℝ := Real.sqrt (2 * Real.log (Real.log (n : ℝ)) + 1)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
  have hlam_sq : lam ^ 2 = 2 * Real.log (Real.log (n : ℝ)) + 1 := Real.sq_sqrt (by linarith)
  have hexp_lt : Real.exp (-(lam ^ 2 / 2)) < ε := by
    rw [hlam_sq]
    have harg : -((2 * Real.log (Real.log (n : ℝ)) + 1) / 2)
        = -Real.log (Real.log (n : ℝ)) - 1 / 2 := by ring
    rw [harg, Real.exp_sub, Real.exp_neg, Real.exp_log hlog_pos]
    have he1 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    dsimp only [ε]; rw [inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    nlinarith [div_pos one_pos hlog_pos]
  have hdel_prob := gnpProb_minDelToColorable_lt (n := n) (t := t) (by omega) hp0 hp1 hlam_pos
    (akThreshold_ge_prob hε1) hexp_lt
  -- Verify the LLL numerical condition for any `u0 < 2 * lam * √n`!
  have hlll_cond : ∀ u0 : ℕ, (u0 : ℝ) < 2 * lam * Real.sqrt (n : ℝ) →
      4 * (40 / (t : ℝ)) ^ 2 * ((4 * (2 * u0) * L₃ + 1 : ℕ) : ℝ) ≤ 1 :=
    fun u0 hu0 => ak_regime3_lll_cond hn_ge1 hlog100 hlog3n hp0 hp_hi hnp_ge ht_lower ht40
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
  -- Combine the 3 failure events (`del`, `small`, `P3`) via `ak_regime3_deterministic`!
  set Bad1 : SimpleGraph (Fin n) → Prop := fun G => 2 * lam * Real.sqrt (n : ℝ) ≤ (minDelToColorable G t : ℝ)
  set Bad2 : SimpleGraph (Fin n) → Prop := fun G => ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ T₁ ∧ 20 * S.card ≤ inducedEdgeCount G S
  set Bad5 : SimpleGraph (Fin n) → Prop := fun G => ∃ u v : Fin n, L₃ ≤ (P3 G u v).card
  have hup_sub : gnpProb n p (fun G => ¬ G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞))
      ≤ gnpProb n p (fun G => Bad1 G ∨ (Bad2 G ∨ Bad5 G)) := by
    refine gnpProb_mono hp0 hp1 fun G hnot => ?_
    by_contra hgood; dsimp only [Bad1, Bad2, Bad5] at hgood; push Not at hgood
    rcases hgood with ⟨hg1, hg2, hg5⟩
    rcases minDelToColorable_spec G t with ⟨U₀, hU₀_card, hcol₀⟩
    have hU₀_lt : (U₀.card : ℝ) < 2 * lam * Real.sqrt (n : ℝ) := by rwa [hU₀_card]
    have h2U_le_T₁ : 2 * U₀.card ≤ T₁ := Nat.le_floor (by
      have : ((2 * U₀.card : ℕ) : ℝ) < (n : ℝ) ^ (51 / 100 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact this.le)
    apply hnot
    rw [chromaticNumber_le_iff_colorable_bridge]
    exact ak_regime3_deterministic ht40 G U₀ hcol₀
      (fun S hSne hSle => hg2 S (Finset.card_pos.mpr hSne) (le_trans hSle h2U_le_T₁))
      (fun u v => (hg5 u v).le)
      (hlll_cond U₀.card hU₀_lt)
  have hu1 := gnpProb_union_le hp0 hp1 Bad1 (fun G => Bad2 G ∨ Bad5 G)
  have hu2 := gnpProb_union_le hp0 hp1 Bad2 Bad5
  have h10 : 10 / Real.log (n : ℝ) = 10 * ε := by dsimp only [ε]; ring
  linarith

/-! ### Part 6: Unified Zero-Gap Alon–Krivelevich Endpoints for `G(n, p)` and `G(n, m)` -/

/-- **Unified Uniform Two-Point Concentration (`0 ≤ p ≤ n^{-11/20}`):**
Stitches Regimes 1 (`0 ≤ p ≤ n^{-7/8}`), 2 (`n^{-7/8} ≤ p ≤ n^{-72/100}`), and
3 (`n^{-72/100} ≤ p ≤ n^{-11/20}`) pointwise with an explicit `O(1 / log n)` error rate. -/
theorem ak_two_point_uniform :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ,
      0 ≤ p → p ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) →
      let t := akThreshold n p (1 / Real.log (n : ℝ))
      1 - 10 / Real.log (n : ℝ)
        ≤ gnpProb n p (fun G => G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞)) := by
  obtain ⟨N₁, hN₁⟩ := ak_regime1_uniform
  obtain ⟨N₂, hN₂⟩ := ak_regime2_uniform
  obtain ⟨N₃, hN₃⟩ := ak_regime3_uniform
  refine ⟨max 3 (max N₁ (max N₂ N₃)), fun n hn p hp0 hp_hi => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  by_cases h1 : p ≤ (n : ℝ) ^ (-(7 / 8 : ℝ))
  · have h := hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) p hp0 h1
    have h4_10 : 4 / Real.log (n : ℝ) ≤ 10 / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
    linarith
  · push Not at h1
    by_cases h2 : p ≤ (n : ℝ) ^ (-(72 / 100 : ℝ))
    · exact hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))) p h1.le h2
    · push Not at h2
      exact hN₃ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))) p h2.le hp_hi

/-- **Alon–Krivelevich Two-Point Concentration in `G(n, p)` (Explicit Threshold):**
For every sequence `0 ≤ p(n) ≤ n^{-0.55}` eventually, `χ(G(n, p(n)))` is concentrated on
`{k(n), k(n) + 1}` with `k(n) = akThreshold n (p n) (1 / Real.log n)`. -/
theorem alon_krivelevich_two_point_gnp_explicit
    (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n in atTop, 0 ≤ p n)
    (hp_hi : ∀ᶠ n in atTop, p n ≤ (n : ℝ) ^ (-(11 / 20 : ℝ))) :
    Tendsto
      (fun n =>
        let k := akThreshold n (p n) (1 / Real.log (n : ℝ))
        gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k : ℕ∞) ∨ G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1) := by
  obtain ⟨N₀, hN₀⟩ := ak_two_point_uniform
  have hlo : Tendsto (fun n : ℕ => 1 - 10 / Real.log (n : ℝ)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ => 10 / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀, hp0, hp_hi] with n hn h0 hhi
    exact hN₀ n hn (p n) h0 hhi
  · filter_upwards [eventually_ge_atTop 1, hp0, hp_hi] with n hn h0 hhi
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : p n ≤ 1 := le_trans hhi (by
      rw [Real.rpow_neg (by positivity), inv_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.one_le_rpow hn_ge1 (by norm_num))
    exact gnpProb_le_one h0 h1 _

/-- **Alon–Krivelevich Two-Point Concentration in `G(n, p)`:**
For every sequence `0 ≤ p(n) ≤ n^{-0.55}` eventually, there exists `k : ℕ → ℕ` such that
`χ(G(n, p(n))) ∈ {k(n), k(n) + 1}` with high probability. -/
theorem alon_krivelevich_two_point_gnp
    (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n in atTop, 0 ≤ p n)
    (hp_hi : ∀ᶠ n in atTop, p n ≤ (n : ℝ) ^ (-(11 / 20 : ℝ))) :
    ∃ k : ℕ → ℕ,
      Tendsto
        (fun n => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) :=
  ⟨fun n => akThreshold n (p n) (1 / Real.log (n : ℝ)),
    alon_krivelevich_two_point_gnp_explicit p hp0 hp_hi⟩

/-- Helper: `G ↦ G.chromaticNumber ≤ r` is a decreasing graph property. -/
private theorem chromaticNumber_le_decreasing {n r : ℕ} :
    ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ →
      G₂.chromaticNumber ≤ (r : ℕ∞) → G₁.chromaticNumber ≤ (r : ℕ∞) := by
  intro G₁ G₂ hle h2
  rw [chromaticNumber_le_iff_colorable_bridge] at h2 ⊢
  exact h2.mono_left hle

/-- **Alon–Krivelevich Two-Point Concentration in `G(n, m)` (General Edge-Count Sequence):**
For every sequence `m : ℕ → ℕ` with `m(n) ≤ n^{-0.55} * C(n, 2)` eventually, there exists
`k : ℕ → ℕ` such that `χ(G(n, m(n))) ∈ {k(n), k(n) + 1}` with high probability. -/
theorem alon_krivelevich_two_point_gnm_general
    (m : ℕ → ℕ)
    (hm_hi : ∀ᶠ n in atTop, (m n : ℝ) ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) * (n.choose 2 : ℝ)) :
    ∃ k : ℕ → ℕ,
      Tendsto
        (fun n => gnmProb n (m n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) := by
  obtain ⟨N₀, hN₀⟩ := ak_two_point_uniform
  let k : ℕ → ℕ := fun n =>
    if m n = 0 then 1
    else akThreshold n ((m n : ℝ) / (n.choose 2 : ℝ)) (1 / Real.log (n : ℝ))
  refine ⟨k, ?_⟩
  have hlo : Tendsto (fun n : ℕ => 1 - (20 + Real.exp 32) / Real.log (n : ℝ)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ => (20 + Real.exp 32) / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (max N₀ 1000), hm_hi] with n hn hmhi
    have hn1000 : 1000 ≤ n := le_trans (le_max_right _ _) hn
    have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hN_pos : 0 < n.choose 2 := by
      have : 2 ≤ n := by omega
      exact Nat.choose_pos this
    have hN_posR : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr hN_pos
    have hhalf : (n : ℝ) ^ (-(11 / 20 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
      have h20 : (2 : ℝ) ^ 20 ≤ (n : ℝ) ^ 11 := by
        have h1 : (2 : ℝ) ^ 20 ≤ (1000 : ℝ) ^ 11 := by norm_num
        exact le_trans h1 (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn1000) 11)
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ (show (n : ℝ) ^ (11 / 20 : ℝ) < 2 by linarith)
        (Real.rpow_pos_of_pos hn_pos _).le (by norm_num : 20 ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at this
      have h11 : (11 / 20 : ℝ) * (20 : ℕ) = (11 : ℕ) := by norm_num
      rw [h11, Real.rpow_natCast] at this
      linarith
    have h2m : 2 * m n ≤ n.choose 2 := by
      have h1 : (m n : ℝ) ≤ (1 / 2 : ℝ) * (n.choose 2 : ℝ) :=
        le_trans hmhi (mul_le_mul_of_nonneg_right hhalf hN_posR.le)
      have h2 : ((2 * m n : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    by_cases hm0 : m n = 0
    · -- `m n = 0`: the unique empty graph has `χ = 1 = k n`, so `gnmProb = 1`!
      have hk1 : k n = 1 := by dsimp only [k]; simp [hm0]
      rw [hm0, hk1]
      have hall1 : gnmProb n 0 (fun G => G.chromaticNumber = ((1 : ℕ) : ℕ∞) ∨ G.chromaticNumber = ((1 + 1 : ℕ) : ℕ∞)) = 1 := by
        have heq : gnmProb n 0 (fun G => G.chromaticNumber = ((1 : ℕ) : ℕ∞) ∨ G.chromaticNumber = ((1 + 1 : ℕ) : ℕ∞))
            = gnmProb n 0 (fun _ => True) := by
          unfold gnmProb
          congr 1
          refine congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_)
          ext G
          simp only [graphsWithEdges, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          constructor
          · exact fun h => h.1
          · intro hcard
            refine ⟨hcard, Or.inl ?_⟩
            have hle1 : G.chromaticNumber ≤ ((1 : ℕ) : ℕ∞) := by
              rw [chromaticNumber_le_iff_colorable_bridge]
              refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {v w} hadj => ?_⟩
              have hmem : s(v, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
              rw [Finset.card_eq_zero.mp hcard] at hmem
              exact (Finset.notMem_empty _ hmem).elim
            have hne0 : G.chromaticNumber ≠ ((0 : ℕ) : ℕ∞) := by
              intro h0
              have hcol0 : G.Colorable 0 :=
                (chromaticNumber_le_iff_colorable_bridge (k := 0) G).mp (by rw [h0])
              rcases hcol0 with ⟨C⟩
              exact Fin.elim0 (C ⟨0, by omega⟩)
            cases hc : G.chromaticNumber with
            | top => rw [hc] at hle1; exact (not_le_of_gt (WithTop.coe_lt_top 1) hle1).elim
            | coe c =>
              rw [hc] at hle1 hne0
              have hc1 : c ≤ 1 := by exact_mod_cast hle1
              have hc0 : c ≠ 0 := fun h => hne0 (by simp [h])
              exact_mod_cast (show c = 1 by omega)
        rw [heq, gnmProb_univ (Nat.zero_le _)]
      rw [hall1]
      have hpos : 0 ≤ (20 + Real.exp 32) / Real.log (n : ℝ) := by positivity
      linarith
    · -- `1 ≤ m n`: monotone transfer from `G(n, q)` with `q = m n / C(n, 2)`!
      have hm1 : 1 ≤ m n := Nat.pos_of_ne_zero hm0
      set q : ℝ := (m n : ℝ) / (n.choose 2 : ℝ)
      have hq0 : 0 ≤ q := by positivity
      have hq_hi : q ≤ (n : ℝ) ^ (-(11 / 20 : ℝ)) := (div_le_iff₀ hN_posR).mpr hmhi
      have hq1 : q ≤ 1 := le_trans hq_hi (by linarith)
      set ε : ℝ := 1 / Real.log (n : ℝ)
      have hε0 : 0 < ε := by positivity
      have hε1 : ε ≤ 1 := (div_le_one hlog_pos).mpr (by
        have h3 : Real.exp 1 ≤ (n : ℝ) := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
          linarith [Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le hn_pos).mpr h3)
      have hkt : k n = akThreshold n q ε := by dsimp only [k]; simp [hm0, q, ε]
      rw [hkt]
      set t := akThreshold n q ε
      have ht_pos : 1 ≤ t := akThreshold_pos (by omega) hε0 hε1
      set E₁ : SimpleGraph (Fin n) → Prop := fun G => G.chromaticNumber ≤ ((t - 1 : ℕ) : ℕ∞)
      set E₂ : SimpleGraph (Fin n) → Prop := fun G => G.chromaticNumber ≤ ((t + 1 : ℕ) : ℕ∞)
      set E_mid : SimpleGraph (Fin n) → Prop := fun G =>
        G.chromaticNumber = (t : ℕ∞) ∨ G.chromaticNumber = ((t + 1 : ℕ) : ℕ∞)
      have htr1 := (gnmProb_transfer_of_decreasing hm1 h2m E₁ chromaticNumber_le_decreasing).1
      have htr2 := (gnmProb_transfer_of_decreasing hm1 h2m E₂ chromaticNumber_le_decreasing).2
      have hlow_gnp : gnpProb n q E₁ < ε := akThreshold_lt_prob hε1 (by omega)
      have hmid_gnp : 1 - 10 / Real.log (n : ℝ) ≤ gnpProb n q E_mid := hN₀ n hnN0 q hq0 hq_hi
      have hE2_gnp : gnpProb n q E_mid ≤ gnpProb n q E₂ := by
        refine gnpProb_mono hq0 hq1 fun G hG => ?_
        dsimp only [E_mid, E₂] at hG ⊢
        rcases hG with hG | hG
        · rw [hG]; exact Nat.cast_le.mpr (Nat.le_succ t)
        · rw [hG]
      have h1_gnm : gnmProb n (m n) E₁ ≤ Real.exp 32 / Real.log (n : ℝ) := by
        change gnmProb n (m n) E₁ ≤ Real.exp 32 * gnpProb n q E₁ at htr1
        calc
          gnmProb n (m n) E₁ ≤ Real.exp 32 * gnpProb n q E₁ := htr1
          _ ≤ Real.exp 32 * ε := mul_le_mul_of_nonneg_left hlow_gnp.le (Real.exp_pos _).le
          _ = Real.exp 32 / Real.log (n : ℝ) := by dsimp only [ε]; ring
      have h2_gnm : 1 - gnmProb n (m n) E₂ ≤ 20 / Real.log (n : ℝ) := by
        change 1 - gnmProb n (m n) E₂ ≤ 2 * (1 - gnpProb n q E₂) at htr2
        have h1 : 1 - gnpProb n q E₂ ≤ 10 / Real.log (n : ℝ) := by linarith
        have h2 : 2 * (10 / Real.log (n : ℝ)) = 20 / Real.log (n : ℝ) := by ring
        linarith
      have hcov : gnmProb n (m n) E₂ ≤ gnmProb n (m n) E₁ + gnmProb n (m n) E_mid := by
        refine le_trans (gnmProb_mono n (m n) fun G hG => ?_) (gnmProb_union_le n (m n) E₁ E_mid)
        dsimp only [E₁, E₂, E_mid] at hG ⊢
        cases hc : G.chromaticNumber with
        | top => rw [hc] at hG; exact (not_le_of_gt (WithTop.coe_lt_top (t + 1)) hG).elim
        | coe c =>
          rw [hc] at hG
          have hc_le : c ≤ t + 1 := by exact_mod_cast hG
          by_cases h1 : c ≤ t - 1
          · exact Or.inl (Nat.cast_le.mpr h1)
          · right
            have : c = t ∨ c = t + 1 := by omega
            rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hdiv_add : (20 + Real.exp 32) / Real.log (n : ℝ)
          = 20 / Real.log (n : ℝ) + Real.exp 32 / Real.log (n : ℝ) := by ring
      linarith
  · filter_upwards [eventually_ge_atTop 1000, hm_hi] with n hn hmhi
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle1 : (n : ℝ) ^ (-(11 / 20 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
      exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    have hmN : m n ≤ n.choose 2 := by
      have : (m n : ℝ) ≤ (n.choose 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg (n.choose 2))
        linarith
      exact_mod_cast this
    exact gnmProb_le_one hmN _

/-- **Alon–Krivelevich Two-Point Concentration in `G(n, m)` (`m(n) = ⌊p(n) * C(n, 2)⌋`):**
For every sequence `0 ≤ p(n) ≤ n^{-0.55}` eventually, there exists `k : ℕ → ℕ` such that
`χ(G(n, ⌊p(n) * C(n, 2)⌋)) ∈ {k(n), k(n) + 1}` with high probability. -/
theorem alon_krivelevich_two_point_gnm
    (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n in atTop, 0 ≤ p n)
    (hp_hi : ∀ᶠ n in atTop, p n ≤ (n : ℝ) ^ (-(11 / 20 : ℝ))) :
    ∃ k : ℕ → ℕ,
      Tendsto
        (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1) := by
  refine alon_krivelevich_two_point_gnm_general (fun n => Nat.floor (p n * (n.choose 2 : ℝ))) ?_
  filter_upwards [hp0, hp_hi] with n h0 hhi
  exact le_trans (Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _))

end ChiGnpE2E
