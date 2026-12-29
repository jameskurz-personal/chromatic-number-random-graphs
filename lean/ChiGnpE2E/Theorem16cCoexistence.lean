module

public import ChiGnpE2E.Theorem16aFull
public import ChiGnpE2E.Theorem17bDensityOne
public import ChiGnpE2E.FejerEquidistribution
import Mathlib.Tactic

/-!
# Theorem 1.6(c): Coexistence of Gaussian Law and Two-Point Concentration for `2 < c ≤ 4`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes Theorem 1.6(c) of Paper 13 v4 for `p(n) = c / ln n` with fixed `2 < c ≤ 4`, in BOTH
`G(n, p)` and `G(n, ⌊p N⌋)` with one common deterministic centre `z_n = v3FullCenter p n`:

1. There exists a set `S_G : Set ℕ` of exact natural density `2 - 4 / c` along which
   `σ_n → ∞` and `(χ(G) - z_n) / σ_n ⇒ N(0, 1)` in both models.
2. When `c < 4`, there exists a set `S_2 : Set ℕ` of exact natural density `4 / c - 1` along
   which `σ_n → 0` and `χ(G) ∈ {k_n, k_n + 1}` whp in both models with a common `k_n`.
3. Along any subsequence with phase `log μ / log n → x ∈ (0, 1)`, the width satisfies
   `log σ_n / log n → min x (2 - 4 / c - x) / 2`, which has maximum `1 / 2 - 1 / c` at
   `x = 1 - 2 / c ∈ (0, 1)` (attained along infinitely many `n`).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Exact-Density Diagonalization and `range` / `Icc` Equivalence -/

/-- Natural density measured over `Finset.Icc 1 N` equals natural density measured over `Finset.range N`. -/
lemma tendsto_density_range_of_Icc {S : Set ℕ} {d : ℝ}
    (h : Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ))
      atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ))
      atTop (𝓝 d) := by
  have h1N : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) - 1 / (N : ℝ))
      atTop (𝓝 d) := by simpa using h.sub h1N
  have hhi : Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) + 1 / (N : ℝ))
      atTop (𝓝 d) := by simpa using h.add h1N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsub : (Finset.Icc 1 N).filter (fun n => n ∈ S) ⊆
        (Finset.range N).filter (fun n => n ∈ S) ∪ {N} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_range,
        Finset.mem_singleton] at hn ⊢
      by_cases hEq : n = N
      · exact Or.inr hEq
      · exact Or.inl ⟨by omega, hn.2⟩
    have hcard : ((Finset.Icc 1 N).filter (fun n => n ∈ S)).card
        ≤ ((Finset.range N).filter (fun n => n ∈ S)).card + 1 := by
      calc ((Finset.Icc 1 N).filter (fun n => n ∈ S)).card
          ≤ ((Finset.range N).filter (fun n => n ∈ S) ∪ {N}).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range N).filter (fun n => n ∈ S)).card + ({N} : Finset ℕ).card := Finset.card_union_le _ _
        _ = ((Finset.range N).filter (fun n => n ∈ S)).card + 1 := by simp
    have hcardR : (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ)
        ≤ (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ) + 1 := by exact_mod_cast hcard
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsub : (Finset.range N).filter (fun n => n ∈ S) ⊆
        (Finset.Icc 1 N).filter (fun n => n ∈ S) ∪ {0} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_range,
        Finset.mem_singleton] at hn ⊢
      by_cases h0 : n = 0
      · exact Or.inr h0
      · exact Or.inl ⟨⟨by omega, by omega⟩, hn.2⟩
    have hcard : ((Finset.range N).filter (fun n => n ∈ S)).card
        ≤ ((Finset.Icc 1 N).filter (fun n => n ∈ S)).card + 1 := by
      calc ((Finset.range N).filter (fun n => n ∈ S)).card
          ≤ ((Finset.Icc 1 N).filter (fun n => n ∈ S) ∪ {0}).card := Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 1 N).filter (fun n => n ∈ S)).card + ({0} : Finset ℕ).card := Finset.card_union_le _ _
        _ = ((Finset.Icc 1 N).filter (fun n => n ∈ S)).card + 1 := by simp
    have hcardR : (((Finset.range N).filter (fun n => n ∈ S)).card : ℝ)
        ≤ (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) + 1 := by exact_mod_cast hcard
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcardR hNpos.le

private def diagCut (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0 + 1
  | k + 1 => max (diagCut M k + 1) (M (k + 1))

/-- **Monotone-Nest Diagonalization with Exact Natural Density:**
Given monotone sets `S 0 ⊆ S 1 ⊆ ⋯ ⊆ S_top` whose exact natural densities `d k` increase to the
exact natural density `d_top` of `S_top`, and arbitrary cutoffs `M : ℕ → ℕ`, there exists a single
set `S_diag ⊆ S_top` of **exact natural density `d_top`** such that for every `k`, eventually every
`n ∈ S_diag` lies in `S j` for some `j ≥ k` with `M j ≤ n`. -/
lemma exists_diagonal_exact_density
    (S : ℕ → Set ℕ) (S_top : Set ℕ) (d : ℕ → ℝ) (d_top : ℝ) (M : ℕ → ℕ)
    (hmono : ∀ k, S k ⊆ S (k + 1))
    (hsub : ∀ k, S k ⊆ S_top)
    (hd_lim : Tendsto d atTop (𝓝 d_top))
    (hd_k : ∀ k, Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S k)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (d k)))
    (hd_top : Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S_top)).card : ℝ) / (N : ℝ))
      atTop (𝓝 d_top)) :
    ∃ S_diag : Set ℕ,
      S_diag ⊆ S_top ∧
      Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S_diag)).card : ℝ) / (N : ℝ))
        atTop (𝓝 d_top) ∧
      (∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ S_diag → ∃ j : ℕ, k ≤ j ∧ M j ≤ n ∧ n ∈ S j) := by
  have hS_le : ∀ {k j : ℕ}, k ≤ j → S k ⊆ S j := by
    intro k j hkj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
    induction m with
    | zero => exact Set.Subset.rfl
    | succ m ih => exact Set.Subset.trans (ih (Nat.le_add_right k m)) (hmono (k + m))
  have hcut_mono : StrictMono (diagCut M) := strictMono_nat_of_lt_succ fun k => by
    change diagCut M k < max (diagCut M k + 1) (M (k + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hcut_ge : ∀ k, M k ≤ diagCut M k := by
    intro k; cases k with
    | zero => change M 0 ≤ M 0 + 1; omega
    | succ k => exact le_max_right _ _
  let S_diag : Set ℕ := {n | ∃ j : ℕ, diagCut M j ≤ n ∧ n < diagCut M (j + 1) ∧ n ∈ S j}
  have hmain : ∀ T : Set ℕ, (∀ n, n ∈ T ↔ ∃ j : ℕ, diagCut M j ≤ n ∧ n < diagCut M (j + 1) ∧ n ∈ S j) →
      T ⊆ S_top ∧
      Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ T)).card : ℝ) / (N : ℝ))
        atTop (𝓝 d_top) ∧
      (∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ T → ∃ j : ℕ, k ≤ j ∧ M j ≤ n ∧ n ∈ S j) := by
    intro T hT
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      rcases (hT n).mp hn with ⟨j, _, _, hj⟩
      exact hsub j hj
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hd_lim (ε / 2) (by positivity)).exists
      have hdk_lo : d_top - ε / 2 < d k := by
        rw [Real.dist_eq, abs_lt] at hk; linarith
      have htop_ev := (Metric.tendsto_nhds.mp hd_top ε hε)
      have hSk_ev := (Metric.tendsto_nhds.mp (hd_k k) (ε / 4) (by positivity))
      set c_k : ℕ := diagCut M k
      have hcut_ev : ∀ᶠ N : ℕ in atTop, (Nat.cast c_k : ℝ) / (N : ℝ) < ε / 4 := by
        have hlim : Tendsto (fun N : ℕ => (Nat.cast c_k : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        exact hlim.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [htop_ev, hSk_ev, hcut_ev, eventually_ge_atTop (max 1 c_k)]
        with N htopN hSkN hcutN hNge
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := le_trans (le_max_left _ _) hNge; positivity
      -- Upper bound: `T ⊆ S_top`
      have hub : (((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card : ℝ) / (N : ℝ) < d_top + ε := by
        have hle : ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card
            ≤ ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ S_top)).card :=
          Finset.card_le_card fun n hn => by
            simp only [Finset.mem_filter] at hn ⊢
            rcases (hT n).mp hn.2 with ⟨j, _, _, hj⟩
            exact ⟨hn.1, hsub j hj⟩
        have hleR : (((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card : ℝ) / (N : ℝ)
            ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ S_top)).card : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) hNpos.le
        rw [Real.dist_eq, abs_lt] at htopN
        linarith
      -- Lower bound: every `n ∈ S k` with `c_k ≤ n` lies in `T`
      have hlb : d_top - ε < (((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card : ℝ) / (N : ℝ) := by
        have hsub_fin : (Finset.Icc 1 N).filter (fun n : ℕ => n ∈ S k)
            ⊆ (Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T) ∪ Finset.range c_k := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hn ⊢
          by_cases hlt : n < c_k
          · exact Or.inr hlt
          · left
            refine ⟨hn.1, (hT n).mpr ?_⟩
            have hge : diagCut M k ≤ n := not_lt.mp hlt
            have hex : ∃ j : ℕ, n < diagCut M (j + 1) :=
              ⟨n, lt_of_le_of_lt (hcut_mono.id_le n) (hcut_mono (Nat.lt_succ_self n))⟩
            set j := Nat.find hex
            have hj_lt : n < diagCut M (j + 1) := Nat.find_spec hex
            have hj_ge : diagCut M j ≤ n := by
              cases hj : j with
              | zero => exact (hcut_mono.monotone (Nat.zero_le k)).trans hge
              | succ j' =>
                have hmin := Nat.find_min hex (show j' < j by rw [hj]; exact Nat.lt_succ_self j')
                exact not_lt.mp hmin
            have hkj : k ≤ j := by
              by_contra hnot
              have hj1 : j + 1 ≤ k := by omega
              have := (hcut_mono.monotone hj1).trans hge
              omega
            exact ⟨j, hj_ge, hj_lt, hS_le hkj hn.2⟩
        have hcard : ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ S k)).card
            ≤ ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card + c_k := by
          calc ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ S k)).card
              ≤ ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T) ∪ Finset.range c_k).card :=
                Finset.card_le_card hsub_fin
            _ ≤ ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card + (Finset.range c_k).card :=
                Finset.card_union_le _ _
            _ = ((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card + c_k := by simp
        have hcardR : (((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ S k)).card : ℝ)
            ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => n ∈ T)).card : ℝ) + (Nat.cast c_k : ℝ) := by exact_mod_cast hcard
        have hdiv := div_le_div_of_nonneg_right hcardR hNpos.le
        rw [add_div] at hdiv
        rw [Real.dist_eq, abs_lt] at hSkN
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · intro k
      filter_upwards [eventually_ge_atTop (diagCut M k)] with n hn hdiag
      rcases (hT n).mp hdiag with ⟨j, hj_lo, hj_hi, hjS⟩
      have hkj : k ≤ j := by
        by_contra hnot
        have hj1 : j + 1 ≤ k := by omega
        have := (hcut_mono.monotone hj1).trans hn
        omega
      exact ⟨j, hkj, (hcut_ge j).trans hj_lo, hjS⟩
  exact ⟨S_diag, hmain S_diag (fun _ => Iff.rfl)⟩

/-! ### Part 2: Connecting `log μ_{α_+} / log n` to `Int.fract (alpha0Seq c n)` -/

/-- Elementary Stirling bounds for `Real.log (n.choose b)` when `10 ≤ b` and `b ≤ n / 2` and `b^2 ≤ n / 4`. -/
private lemma log_choose_stirling_bounds {n b : ℕ}
    (hb10 : 10 ≤ b) (hb2 : (b : ℝ) ≤ (n : ℝ) / 2) (hb_sq : (b : ℝ) ^ 2 ≤ (n : ℝ) / 4) :
    (b : ℝ) * (Real.log (n : ℝ) - Real.log (b : ℝ) + 1) - Real.log (b : ℝ) - 2
      ≤ Real.log (n.choose b : ℝ) ∧
    Real.log (n.choose b : ℝ) ≤ (b : ℝ) * (Real.log (n : ℝ) - Real.log (b : ℝ) + 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hbn : b ≤ n := by exact_mod_cast (by linarith : (b : ℝ) ≤ (n : ℝ))
  have hch_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  -- `((m / e)^m ≤ m! ≤ e * m * (m / e)^m)` for `m ≥ 1`
  have hfac_lb : ((b : ℝ) / Real.exp 1) ^ b ≤ (b.factorial : ℝ) := by
    have hind : ∀ m : ℕ, 1 ≤ m → ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp only [Nat.zero_add, Nat.cast_one, pow_one, one_div, Nat.factorial_one]
          exact inv_le_one_of_one_le₀ (by linarith [Real.exp_one_gt_d9])
        · have hm1 : 1 ≤ m := by omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hpow : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
            have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by push_cast; field_simp [hm_pos.ne']; ring
            have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 / (m : ℝ)) hm_pos.le
            rw [mul_one_div_cancel hm_pos.ne'] at hmul
            have hexp := Real.exp_le_exp.mpr hmul
            rwa [← Real.log_pow, Real.exp_log (pow_pos (div_pos hm1_pos hm_pos) _)] at hexp
          rw [Nat.factorial_succ, Nat.cast_mul]
          calc (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
              = ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ m * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m / Real.exp 1)) := by
                rw [pow_succ]; field_simp [hm_pos.ne', (Real.exp_pos 1).ne']
                rw [← mul_pow]; congr 1; field_simp [hm_pos.ne', (Real.exp_pos 1).ne']
            _ ≤ ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ m * 1) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hm1_pos.le
                exact (div_le_one (Real.exp_pos 1)).mpr hpow
            _ ≤ ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left (ih hm1) hm1_pos.le
    exact hind b (by omega)
  have hfac_ub : (b.factorial : ℝ) ≤ Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b := by
    have hind : ∀ m : ℕ, 1 ≤ m → (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := by omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have he_pow : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
            rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
            have h2 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
              push_cast; field_simp [hm1_pos.ne']; ring
            have hlog : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
              rw [Real.log_div hm1_pos.ne' hm_pos.ne']; linarith
            have hmul := mul_le_mul_of_nonneg_left hlog hm1_pos.le
            rw [mul_one_div_cancel hm1_pos.ne'] at hmul
            have hexp := Real.exp_le_exp.mpr hmul
            rwa [← Real.log_pow, Real.exp_log (pow_pos (div_pos hm1_pos hm_pos) _)] at hexp
          rw [Nat.factorial_succ, Nat.cast_mul]
          calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
              ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
                mul_le_mul_of_nonneg_left (ih hm1) hm1_pos.le
            _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ (m + 1) * Real.exp 1) := by
                rw [pow_succ]; field_simp [(Real.exp_pos 1).ne']
            _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_pow (by positivity)) (by positivity)
            _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
                congr 1; rw [← mul_pow]; congr 1; field_simp [hm_pos.ne', (Real.exp_pos 1).ne']
    exact hind b (by omega)
  constructor
  · have hch_lb : ((n - b : ℕ) : ℝ) ^ b / (b.factorial : ℝ) ≤ (n.choose b : ℝ) := by
      have h1 : (n - b) ^ b ≤ n.descFactorial b := by
        have hind : ∀ r : ℕ, r ≤ n → (n - r) ^ r ≤ n.descFactorial r := by
          intro r hr; induction r with
          | zero => simp
          | succ r ih =>
            rw [Nat.descFactorial_succ, pow_succ]
            calc (n - (r + 1)) ^ r * (n - (r + 1))
                ≤ (n - r) ^ r * (n - r) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) r) (by omega)
              _ ≤ n.descFactorial r * (n - r) := Nat.mul_le_mul_right _ (ih (by omega))
              _ = (n - r) * n.descFactorial r := mul_comm _ _
        exact hind b hbn
      have h2 : n.descFactorial b = n.choose b * b.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have h3 : ((n - b : ℕ) : ℝ) ^ b ≤ (n.choose b : ℝ) * (b.factorial : ℝ) := by exact_mod_cast h1.trans_eq h2
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos b))).mpr h3
    have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by rw [Nat.cast_sub hbn]; linarith
    have hlog_nb : (b : ℝ) * Real.log (n : ℝ) - 1 ≤ (b : ℝ) * Real.log ((n - b : ℕ) : ℝ) := by
      rw [Nat.cast_sub hbn]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (show 0 < (n : ℝ) - (b : ℝ) by linarith))
      rw [Real.log_div hn_pos.ne' (show (n : ℝ) - (b : ℝ) ≠ 0 by linarith)] at h1
      have h2 : (n : ℝ) / ((n : ℝ) - (b : ℝ)) - 1 = (b : ℝ) / ((n : ℝ) - (b : ℝ)) := by
        field_simp [show (n : ℝ) - (b : ℝ) ≠ 0 by linarith]; ring
      have h3 : (b : ℝ) / ((n : ℝ) - (b : ℝ)) ≤ 2 * (b : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hn_pos]; nlinarith
      have h4 : (b : ℝ) * (2 * (b : ℝ) / (n : ℝ)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hn_pos]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left (show Real.log (n : ℝ) - Real.log ((n : ℝ) - (b : ℝ)) ≤ 2 * (b : ℝ) / (n : ℝ) by linarith) hb_pos.le
      rw [mul_sub] at hmul; linarith
    have hlog_ch := Real.log_le_log (div_pos (pow_pos hnb_pos b) (Nat.cast_pos.mpr (Nat.factorial_pos b))) hch_lb
    rw [Real.log_div (pow_pos hnb_pos b).ne' (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne', Real.log_pow] at hlog_ch
    have hlog_fac := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos b)) hfac_ub
    rw [Real.log_mul (mul_pos (Real.exp_pos 1) hb_pos).ne' (pow_pos (div_pos hb_pos (Real.exp_pos 1)) b).ne',
      Real.log_mul (Real.exp_pos 1).ne' hb_pos.ne', Real.log_exp, Real.log_pow,
      Real.log_div hb_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_fac
    linarith
  · have hch_ub : (n.choose b : ℝ) ≤ (n : ℝ) ^ b / (b.factorial : ℝ) := by
      have h1 : n.choose b * b.factorial ≤ n ^ b := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n b
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos b))).mpr (by exact_mod_cast h1)
    have h1 : (n.choose b : ℝ) ≤ (n : ℝ) ^ b / ((b : ℝ) / Real.exp 1) ^ b :=
      hch_ub.trans (div_le_div_of_nonneg_left (pow_nonneg hn_pos.le b) (pow_pos (div_pos hb_pos (Real.exp_pos 1)) b) hfac_lb)
    have hlog := Real.log_le_log hch_pos h1
    rw [Real.log_div (pow_pos hn_pos b).ne' (pow_pos (div_pos hb_pos (Real.exp_pos 1)) b).ne',
      Real.log_pow, Real.log_pow, Real.log_div hb_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith

set_option maxHeartbeats 800000 in
/-- Helper: tight Taylor + `alpha0Seq` remainder bounds for `p = c / log n`. -/
private lemma alpha0_q_log_err {c ε : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) (hε : 0 < ε) (hε4 : ε < 1 / 4)
    {n : ℕ} (hL1000 : 1000 ≤ v3L n) (hL_1000c : 1000 * c ≤ v3L n)
    (hL_ε : 40000 * (|Real.log (2 / c) - 1 + c / 2| + |Real.log (2 / c)| + c + 20) / ε ≤ v3L n)
    (hL_Csq : 2000 * (|Real.log (2 / c) - 1 + c / 2| + 1) ^ 2 / ε ≤ v3L n)
    (hll2n : (Real.log (v3L n)) ^ 2 / v3L n < ε / 10000) :
    let L := v3L n
    let p := c / L
    let q := -Real.log (1 - p)
    let a0 := alpha0Seq c n
    let A1 := (2 / c) * L ^ 2
    (p + p ^ 2 / 2 ≤ q ∧ q ≤ p + p ^ 2 / 2 + p ^ 3) ∧
    (3 / 4 : ℝ) * A1 ≤ a0 ∧ a0 ≤ (5 / 4 : ℝ) * A1 ∧ 10 ≤ a0 ∧
    |L - Real.log a0 + 1 - q * (a0 - 1) / 2| ≤ ε * c / (10 * L) := by
  intro L p q a0 A1
  have hc0 : 0 < c := by linarith
  set C₀ : ℝ := Real.log (2 / c) - 1 + c / 2
  have hL_pos : 0 < L := by linarith
  have hp_pos : 0 < p := div_pos hc0 hL_pos
  have hp_sm : p ≤ 1 / 1000 := (div_le_iff₀ hL_pos).mpr (by linarith)
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [Real.log_le_sub_one_of_pos h1p_pos]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hq_tight : p + p ^ 2 / 2 ≤ q ∧ q ≤ p + p ^ 2 / 2 + p ^ 3 := by
    constructor
    · set y := p + p ^ 2 / 2
      have hy_nn : 0 ≤ y := by positivity
      have hy_le : y ≤ 1 / 4 := by dsimp only [y]; nlinarith
      have hexp : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 3 := by
        have hb := Real.exp_bound (x := y) (n := 3) (by rw [abs_of_nonneg hy_nn]; linarith) (by norm_num)
        rw [abs_le] at hb
        have hsum : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        rw [hsum] at hb
        have hrem : |y| ^ 3 * ((3 : ℝ) + 1) / ((Nat.factorial 3 : ℝ) * 3) = 2 / 9 * y ^ 3 := by
          rw [abs_of_nonneg hy_nn]; norm_num [Nat.factorial]; ring
        linarith [hb.2, hrem, pow_nonneg hy_nn 3]
      have hpoly : (1 + y + y ^ 2 / 2 + y ^ 3 / 3) * (1 - p) ≤ 1 := by
        dsimp only [y]; nlinarith [sq_nonneg p]
      have h1 := le_trans (mul_le_mul_of_nonneg_right hexp h1p_pos.le) hpoly
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) h1p_pos) h1
      rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' h1p_pos.ne', Real.log_exp] at hlog
      dsimp only [q]; linarith
    · set y := p + p ^ 2 / 2 + p ^ 3
      have hy_nn : 0 ≤ y := by positivity
      have hexp : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
        have hs := Real.sum_le_exp_of_nonneg hy_nn 4
        simp [Finset.sum_range_succ, Nat.factorial] at hs; linarith
      have hpoly : 1 ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
        dsimp only [y]
        have h1 : (1 - p) * (1 + (p + p ^ 2 / 2 + p ^ 3) + (p + p ^ 2 / 2 + p ^ 3) ^ 2 / 2
            + (p + p ^ 2 / 2 + p ^ 3) ^ 3 / 6) - 1
            = p ^ 3 * (2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3
              - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7) := by ring
        have h2 : p ^ 2 ≤ p := by nlinarith
        have h3 : p ^ 3 ≤ p := by nlinarith
        have h4 : p ^ 4 ≤ p := by nlinarith
        have h5 : p ^ 5 ≤ p := by nlinarith
        have h6 : p ^ 6 ≤ p := by nlinarith
        have h7 : p ^ 7 ≤ p := by nlinarith
        have hbr : 0 ≤ 2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3
            - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7 := by linarith
        linarith [h1, mul_nonneg (pow_nonneg hp_pos.le 3) hbr]
      have h1 := le_trans hpoly (mul_le_mul_of_nonneg_left hexp h1p_pos.le)
      have hlog := Real.log_le_log one_pos h1
      rw [Real.log_one, Real.log_mul h1p_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      dsimp only [q, y] at hlog ⊢; linarith
  have h2q_err : |2 / q - ((2 / c) * L - 1)| ≤ 4 * c / L := by
    set r := q - (p + p ^ 2 / 2)
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith [hq_tight.1]
    have hr_le : r ≤ p ^ 3 := by dsimp only [r]; linarith [hq_tight.2]
    have hid : 2 - q * ((2 / c) * L - 1) = p ^ 2 / 2 - r * ((2 / c) * L - 1) := by
      have hq_eq : q = p + p ^ 2 / 2 + r := by dsimp only [r]; ring
      rw [hq_eq]; dsimp only [p]; field_simp [hc0.ne', hL_pos.ne']; ring
    have hnum : |2 - q * ((2 / c) * L - 1)| ≤ 3 * c ^ 2 / L ^ 2 := by
      rw [hid]
      have hpos_f : 0 ≤ (2 / c) * L - 1 := by
        have : 1 ≤ (2 / c) * L := by rw [show (2 / c) * L = 2 * L / c by ring, le_div_iff₀ hc0]; linarith
        linarith
      have h1 : r * ((2 / c) * L - 1) ≤ 2 * p ^ 2 := by
        calc r * ((2 / c) * L - 1) ≤ p ^ 3 * ((2 / c) * L) := mul_le_mul hr_le (by linarith) hpos_f (by positivity)
          _ = 2 * p ^ 2 := by dsimp only [p]; field_simp [hc0.ne', hL_pos.ne']
      have h2 := abs_sub (p ^ 2 / 2) (r * ((2 / c) * L - 1))
      rw [abs_of_nonneg (by positivity : 0 ≤ p ^ 2 / 2), abs_of_nonneg (mul_nonneg hr0 hpos_f)] at h2
      have h3 : p ^ 2 / 2 + 2 * p ^ 2 = (5 / 2 : ℝ) * (c ^ 2 / L ^ 2) := by dsimp only [p]; rw [div_pow]; ring
      have hnn : 0 ≤ c ^ 2 / L ^ 2 := by positivity
      linarith [h1, h2, h3, hnn, show 3 * c ^ 2 / L ^ 2 = 3 * (c ^ 2 / L ^ 2) by ring]
    have hrew : 2 / q - ((2 / c) * L - 1) = (2 - q * ((2 / c) * L - 1)) / q := by field_simp [hq_pos.ne']
    rw [hrew, abs_div, abs_of_pos hq_pos]
    calc |2 - q * ((2 / c) * L - 1)| / q
        ≤ (3 * c ^ 2 / L ^ 2) / p := div_le_div₀ (by positivity) hnum hp_pos hq_lo
      _ = 3 * c / L := by dsimp only [p]; field_simp [hc0.ne', hL_pos.ne']
      _ ≤ 4 * c / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
  have hA1_pos : 0 < A1 := by positivity
  set δ_a : ℝ := (2 * Real.log L + C₀) / L
  have hlogL1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL_pos]; linarith [Real.exp_one_lt_d9]
  have h2logL_nn : 0 ≤ 2 * Real.log L := by linarith
  have hlogL_div : Real.log L / L ≤ ε / 1000 := by
    have h2 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right h2 hL_pos.le).trans (by linarith)
  have hC0_L_mul : 40000 * (|C₀| + |Real.log (2 / c)| + c + 20) ≤ ε * L := by
    have h1 := (div_le_iff₀ hε).mp hL_ε
    linarith [show L * ε = ε * L by ring]
  have hC0_L : (|C₀| + |Real.log (2 / c)| + c + 20) / L ≤ ε / 1000 := by
    rw [div_le_iff₀ hL_pos]
    have hnn : 0 ≤ |C₀| + |Real.log (2 / c)| + c + 20 := by positivity
    linarith [show (ε / 1000) * L = (ε * L) / 1000 by ring, hC0_L_mul, hnn]
  have hδa_abs : |δ_a| ≤ ε / 20 := by
    dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
    have h1 := abs_add_le (2 * Real.log L) C₀
    rw [abs_of_nonneg h2logL_nn] at h1
    have h2 := div_le_div_of_nonneg_right h1 hL_pos.le
    rw [add_div, mul_div_assoc] at h2
    have h3 : |C₀| / L ≤ ε / 1000 :=
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg (Real.log (2 / c))]) hL_pos.le).trans hC0_L
    linarith
  have hratio_a0 : |a0 / A1 - (1 - δ_a)| ≤ ε / 100 / L := by
    set e1 := 2 / q - ((2 / c) * L - 1)
    have hlogA1 : Real.log ((2 / c) * L ^ 2) = Real.log (2 / c) + 2 * Real.log L := by
      rw [Real.log_mul (by positivity) (pow_pos hL_pos 2).ne', Real.log_pow]; push_cast; ring
    have ha0_eq : a0 - A1 * (1 - δ_a)
        = (2 * Real.log L + Real.log (2 / c) - 1)
          + ((2 / c) * L - 1) * δ_a
          + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1 := by
      have ha0_u : a0 = (2 / q) * (L - Real.log ((2 / c) * L ^ 2) + 1 + δ_a) + 1 := by
        dsimp only [a0, alpha0Seq, alpha0OfLog, q, p, δ_a, C₀, L, v3L]; ring
      rw [ha0_u, hlogA1, show 2 / q = ((2 / c) * L - 1) + e1 by dsimp only [e1]; ring]
      dsimp only [A1]
      have hzero : (2 / c) * L * (L * δ_a - (Real.log (2 / c) + 2 * Real.log L) + 1) - L = 0 := by
        have hLδ : L * δ_a = 2 * Real.log L + C₀ := by dsimp only [δ_a]; field_simp [hL_pos.ne']
        rw [hLδ]; dsimp only [C₀]; field_simp [hc0.ne']; ring
      linarith [hzero,
        show (((2 / c) * L - 1) + e1) * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1 - (2 / c) * L ^ 2 * (1 - δ_a)
          = (2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a
            + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1
            + ((2 / c) * L * (L * δ_a - (Real.log (2 / c) + 2 * Real.log L) + 1) - L) by ring]
    rw [show a0 / A1 - (1 - δ_a) = (a0 - A1 * (1 - δ_a)) / A1 by field_simp [hA1_pos.ne'],
      abs_div, abs_of_pos hA1_pos, ha0_eq]
    have ht1 : |2 * Real.log L + Real.log (2 / c) - 1| ≤ 2 * Real.log L + |Real.log (2 / c)| + 1 := by
      have h1 := abs_sub (2 * Real.log L + Real.log (2 / c)) 1
      have h2 := abs_add_le (2 * Real.log L) (Real.log (2 / c))
      rw [abs_of_pos one_pos] at h1; rw [abs_of_nonneg h2logL_nn] at h2; linarith
    have ht2 : |((2 / c) * L - 1) * δ_a| ≤ (2 / c) * (2 * Real.log L + |C₀|) := by
      have hpos_f : 0 ≤ (2 / c) * L - 1 := by
        have : 1 ≤ (2 / c) * L := by rw [show (2 / c) * L = 2 * L / c by ring, le_div_iff₀ hc0]; linarith
        linarith
      rw [abs_mul, abs_of_nonneg hpos_f]
      have hδ_le : |δ_a| ≤ (2 * Real.log L + |C₀|) / L := by
        dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
        refine div_le_div_of_nonneg_right ?_ hL_pos.le
        have h1 := abs_add_le (2 * Real.log L) C₀; rw [abs_of_nonneg h2logL_nn] at h1; exact h1
      calc ((2 / c) * L - 1) * |δ_a| ≤ ((2 / c) * L) * ((2 * Real.log L + |C₀|) / L) :=
            mul_le_mul (by linarith) hδ_le (abs_nonneg _) (by positivity)
        _ = (2 / c) * (2 * Real.log L + |C₀|) := by field_simp [hL_pos.ne']
    have ht3 : |e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a)| ≤ 8 * c := by
      rw [abs_mul]
      have hg_le : |L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a| ≤ 2 * L := by
        have h1 := abs_add_le (L - (Real.log (2 / c) + 2 * Real.log L) + 1) δ_a
        have h2 := abs_add_le (L - (Real.log (2 / c) + 2 * Real.log L)) 1
        have h3 := abs_sub L (Real.log (2 / c) + 2 * Real.log L)
        have h4 := abs_add_le (Real.log (2 / c)) (2 * Real.log L)
        rw [abs_of_pos hL_pos] at h3; rw [abs_of_pos one_pos] at h2; rw [abs_of_nonneg h2logL_nn] at h4
        have hA : |Real.log (2 / c)| + 1 ≤ L / 4 := by
          have := (div_le_iff₀ hL_pos).mp hC0_L; nlinarith [abs_nonneg C₀]
        have hB : 2 * Real.log L ≤ L / 4 := by have := (div_le_iff₀ hL_pos).mp hlogL_div; nlinarith
        linarith
      calc |e1| * |L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a|
          ≤ (4 * c / L) * (2 * L) := mul_le_mul h2q_err hg_le (abs_nonneg _) (by positivity)
        _ = 8 * c := by field_simp [hL_pos.ne']; ring
    have htr : |(2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a
          + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1|
        ≤ (2 / c) * ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) := by
      have h1 := abs_add_le ((2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a
          + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a)) 1
      have h2 := abs_add_le ((2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a)
          (e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a))
      have h3 := abs_add_le (2 * Real.log L + Real.log (2 / c) - 1) (((2 / c) * L - 1) * δ_a)
      rw [abs_of_pos one_pos] at h1
      have hcan : (2 / c) * ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c)
          = (4 / c + 2) * Real.log L + (2 / c) * |C₀| + |Real.log (2 / c)| + 8 * c + 2 := by
        field_simp [hc0.ne']; ring
      rw [hcan]; linarith [h1, h2, h3, ht1, ht2, ht3,
        show (2 / c) * (2 * Real.log L + |C₀|) = (4 / c) * Real.log L + (2 / c) * |C₀| by ring]
    have hdiv := div_le_div_of_nonneg_right htr hA1_pos.le
    rw [show (2 / c) * ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / A1
        = ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2 by
          dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']] at hdiv
    have hnum_le : (2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c ≤ (ε / 100) * L := by
      have h1 : (2 + c) * Real.log L ≤ (6 * ε / 1000) * L := by
        have := (div_le_iff₀ hL_pos).mp hlogL_div; nlinarith
      have h2 : |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c ≤ (ε / 1000) * L := by
        have h4c : 4 * c ^ 2 ≤ 16 * c := by nlinarith
        have hc2' : (c / 2) * |Real.log (2 / c)| ≤ 2 * |Real.log (2 / c)| := by nlinarith [abs_nonneg (Real.log (2 / c))]
        have htot : |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c
            ≤ 20 * (|C₀| + |Real.log (2 / c)| + c + 20) := by linarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
        have hnn : 0 ≤ |C₀| + |Real.log (2 / c)| + c + 20 := by positivity
        linarith only [hC0_L_mul, htot, hnn, show (ε / 1000) * L = (ε * L) / 1000 by ring]
      linarith [show (6 * ε / 1000) * L + (ε / 1000) * L = (7 * ε / 1000) * L by ring,
        show (ε / 100) * L - (7 * ε / 1000) * L = (3 * ε / 1000) * L by ring,
        mul_nonneg (show 0 ≤ 3 * ε / 1000 by positivity) hL_pos.le]
    have hdiv2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg L)
    rw [show (ε / 100) * L / L ^ 2 = ε / 100 / L by field_simp [hL_pos.ne']] at hdiv2
    exact hdiv.trans hdiv2
  have ha0_ratio_close : |a0 / A1 - 1| ≤ 1 / 4 := by
    have h1 := abs_sub_le (a0 / A1) (1 - δ_a) 1
    rw [show (1 - δ_a) - 1 = -δ_a by ring, abs_neg] at h1
    have h2 : ε / 100 / L ≤ 1 / 8 := by rw [div_le_iff₀ hL_pos]; nlinarith
    linarith
  have ha0_lo : (3 / 4 : ℝ) * A1 ≤ a0 := (le_div_iff₀ hA1_pos).mp (by linarith [(abs_le.mp ha0_ratio_close).1])
  have ha0_hi : a0 ≤ (5 / 4 : ℝ) * A1 := (div_le_iff₀ hA1_pos).mp (by linarith [(abs_le.mp ha0_ratio_close).2])
  have ha0_pos : 0 < a0 := by linarith [show (0 : ℝ) < (3 / 4 : ℝ) * A1 by positivity]
  have ha0_ge10 : 10 ≤ a0 := by
    have hlc : 1000 ≤ L / c := (le_div_iff₀ hc0).mpr hL_1000c
    have hrew : (2 / c) * L ^ 2 = 2 * (L / c) * L := by ring
    dsimp only [A1] at ha0_lo; nlinarith
  refine ⟨hq_tight, ha0_lo, ha0_hi, ha0_ge10, ?_⟩
  have hbr_eq : L - Real.log a0 + 1 - q * (a0 - 1) / 2 = -(Real.log (a0 / A1) + δ_a) := by
    have hq_a0 : q * (a0 - 1) / 2 = L - Real.log A1 + 1 + δ_a := by
      have ha0_u : a0 = (2 / q) * (L - Real.log A1 + 1 + δ_a) + 1 := by
        dsimp only [a0, alpha0Seq, alpha0OfLog, A1, δ_a, C₀, q, p, L, v3L]; ring
      rw [ha0_u]; field_simp [hq_pos.ne']; ring
    rw [hq_a0, Real.log_div ha0_pos.ne' hA1_pos.ne']; ring
  rw [hbr_eq, abs_neg]
  set z := a0 / A1 - 1
  have h1z_pos : 0 < 1 + z := by linarith [(abs_le.mp ha0_ratio_close).1]
  have hlog_z : |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
    rw [abs_le]; constructor
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 + z)⁻¹ - 1 ≤ -z + 2 * z ^ 2 := by
        rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1z_pos]
        have hpoly : (-z + 2 * z ^ 2 + 1) * (1 + z) - 1 = z ^ 2 * (1 + 2 * z) := by ring
        have hnn : 0 ≤ z ^ 2 * (1 + 2 * z) := mul_nonneg (sq_nonneg z) (by linarith [(abs_le.mp ha0_ratio_close).1])
        linarith
      linarith
    · linarith [Real.log_le_sub_one_of_pos h1z_pos, sq_nonneg z]
  have htri : |Real.log (a0 / A1) + δ_a| ≤ |Real.log (1 + z) - z| + |a0 / A1 - (1 - δ_a)| := by
    have heq : Real.log (a0 / A1) + δ_a = (Real.log (1 + z) - z) + (a0 / A1 - (1 - δ_a)) := by
      dsimp only [z]; ring_nf
    rw [heq]; exact abs_add_le _ _
  have hz_abs : |z| ≤ (2 * Real.log L + |C₀| + 1) / L := by
    have h1 : |z| ≤ |a0 / A1 - (1 - δ_a)| + |δ_a| := by
      have heq : z = (a0 / A1 - (1 - δ_a)) + (-δ_a) := by dsimp only [z]; ring
      rw [heq]; simpa only [abs_neg] using abs_add_le (a0 / A1 - (1 - δ_a)) (-δ_a)
    have hδ_le : |δ_a| ≤ (2 * Real.log L + |C₀|) / L := by
      dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
      refine div_le_div_of_nonneg_right ?_ hL_pos.le
      have := abs_add_le (2 * Real.log L) C₀; rw [abs_of_nonneg h2logL_nn] at this; exact this
    have h100 : ε / 100 / L ≤ 1 / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
    have h3 : (2 * Real.log L + |C₀|) / L + 1 / L = (2 * Real.log L + |C₀| + 1) / L := by ring
    linarith
  have hz2_ub : 2 * z ^ 2 ≤ ε / (100 * L) := by
    have hsq : z ^ 2 ≤ ((2 * Real.log L + |C₀| + 1) / L) ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz_abs 2
    have hsq_exp : ((2 * Real.log L + |C₀| + 1) / L) ^ 2
        ≤ (8 * (Real.log L) ^ 2 + 2 * (|C₀| + 1) ^ 2) / L ^ 2 := by
      rw [div_pow]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg L)
      nlinarith only [sq_nonneg (2 * Real.log L - (|C₀| + 1))]
    have ht1 : 8 * (Real.log L) ^ 2 / L ^ 2 ≤ ε / (1000 * L) := by
      have h1 : (Real.log L) ^ 2 ≤ (ε / 10000) * L := ((div_lt_iff₀ hL_pos).mp hll2n).le
      calc 8 * (Real.log L) ^ 2 / L ^ 2
          ≤ 8 * ((ε / 10000) * L) / L ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (sq_nonneg L)
        _ = (8 / 10000 : ℝ) * (ε / L) := by field_simp [hL_pos.ne']
        _ ≤ (1 / 1000 : ℝ) * (ε / L) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ε / (1000 * L) := by ring
    have ht2 : 2 * (|C₀| + 1) ^ 2 / L ^ 2 ≤ ε / (1000 * L) := by
      have hCsq : 2000 * (|C₀| + 1) ^ 2 ≤ ε * L := by
        have := (div_le_iff₀ hε).mp hL_Csq
        linarith [show L * ε = ε * L by ring]
      calc 2 * (|C₀| + 1) ^ 2 / L ^ 2
          ≤ (ε * L / 1000) / L ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
        _ = ε / (1000 * L) := by field_simp [hL_pos.ne']
    have hsum : (8 * (Real.log L) ^ 2 + 2 * (|C₀| + 1) ^ 2) / L ^ 2
        = 8 * (Real.log L) ^ 2 / L ^ 2 + 2 * (|C₀| + 1) ^ 2 / L ^ 2 := add_div _ _ _
    have htot : 2 * z ^ 2 ≤ 4 * (ε / (1000 * L)) := by linarith
    calc 2 * z ^ 2 ≤ 4 * (ε / (1000 * L)) := htot
      _ ≤ 10 * (ε / (1000 * L)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ε / (100 * L) := by ring
  have h2 : ε / 100 / L = ε / (100 * L) := by ring
  have h3 : 2 * (ε / (100 * L)) ≤ ε * c / (10 * L) := by
    calc 2 * (ε / (100 * L)) = (2 / 100 : ℝ) * (ε / L) := by ring
      _ ≤ (c / 10) * (ε / L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε * c / (10 * L) := by ring
  linarith

set_option maxHeartbeats 600000 in
/-- **Phase Identification on `p(n) = c / ln n` (`2 < c ≤ 4`):**
For every `0 < ε < 1 / 4`, eventually for all `n` with `ε ≤ Int.fract (alpha0Seq c n) ≤ 1 - ε`,
we have `v3ACut n (c / ln n) = Nat.floor (alpha0Seq c n)` and
`|log (v3Mu n (c / ln n) (v3ACut n (c / ln n))) / log n - Int.fract (alpha0Seq c n)| ≤ ε`. -/
lemma v3_phase_eq_fract_alpha0 {c : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      ε ≤ Int.fract (alpha0Seq c n) → Int.fract (alpha0Seq c n) ≤ 1 - ε →
      |Real.log (v3Mu n (c / Real.log (n : ℝ)) (v3ACut n (c / Real.log (n : ℝ)))) / v3L n
        - Int.fract (alpha0Seq c n)| ≤ ε := by
  have hc0 : 0 < c := by linarith
  set C₀ : ℝ := Real.log (2 / c) - 1 + c / 2
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll2 : Tendsto (fun n : ℕ => (Real.log (v3L n)) ^ 2 / v3L n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 2 one_ne_zero
    exact h1.comp hLtop
  have hlog6 : ∀ᶠ n : ℕ in atTop, (v3L n) ^ 6 ≤ (n : ℝ) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 6 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 6 one_ne_zero
    filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds one_pos),
      eventually_ge_atTop 2] with n hlt hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact ((div_lt_one hn_pos).mp hlt).le
  filter_upwards [
    hLtop.eventually_ge_atTop (max (max (max (1000 * c) 1000)
      (40000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε))
      (2000 * (|C₀| + 1) ^ 2 / ε)),
    hll2.eventually (Iio_mem_nhds (show 0 < ε / 10000 by positivity)),
    hlog6, eventually_ge_atTop 100] with n hLbig hll2n hlog6n hn100 hf_lo hf_hi
  set L := v3L n
  set p := c / L
  set q := -Real.log (1 - p)
  set a0 := alpha0Seq c n
  set a := Nat.floor a0
  set f := Int.fract a0
  set A1 := (2 / c) * L ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hLbig' : max (max (1000 * c) 1000) (40000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε) ≤ L :=
    le_trans (le_max_left _ _) hLbig
  have hL_Csq : 2000 * (|C₀| + 1) ^ 2 / ε ≤ L := le_trans (le_max_right _ _) hLbig
  have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLbig')
  have hL_1000c : 1000 * c ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLbig')
  have hL_ε : 40000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε ≤ L := le_trans (le_max_right _ _) hLbig'
  have hL_pos : 0 < L := by linarith
  have hp_pos : 0 < p := div_pos hc0 hL_pos
  have hp_sm : p ≤ 1 / 1000 := (div_le_iff₀ hL_pos).mpr (by linarith)
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_lo : p ≤ q := by dsimp only [q]; linarith [Real.log_le_sub_one_of_pos h1p_pos]
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
  have hA1_pos : 0 < A1 := by positivity
  have hlogL1 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL_pos]; linarith [Real.exp_one_lt_d9]
  have hlogL_div : Real.log L / L ≤ ε / 1000 := by
    have h2 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right h2 hL_pos.le).trans (by linarith)
  have hC0_L : (|C₀| + |Real.log (2 / c)| + c + 20) / L ≤ ε / 1000 := by
    rw [div_le_iff₀ hL_pos]
    have h1 := (div_le_iff₀ hε).mp hL_ε
    have hnn : 0 ≤ |C₀| + |Real.log (2 / c)| + c + 20 := by positivity
    linarith [show (ε / 1000) * L = (L * ε) / 1000 by ring, h1, hnn]
  obtain ⟨hq_tight, ha0_lo, ha0_hi, ha0_ge10, hlog_err⟩ :=
    alpha0_q_log_err hc2 hc4 hε hε4 hL1000 hL_1000c hL_ε hL_Csq hll2n
  have ha0_pos : 0 < a0 := by linarith [show (0 : ℝ) < (3 / 4 : ℝ) * A1 by positivity]
  -- Now relate `v3Mu n p b` to `b * (L - log b + 1 - q*(b-1)/2)` for `b ∈ {a, a+1}`
  have hfl_eq : (a : ℝ) + f = a0 := by
    dsimp only [a, f]
    have hfl : ⌊a0⌋ = (Nat.floor a0 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ha0_pos.le, by exact_mod_cast Nat.lt_floor_add_one a0⟩
    rw [Int.fract, hfl]; push_cast; ring
  have ha_ge10 : 10 ≤ a := Nat.le_floor ha0_ge10
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hA1_le_L2 : A1 ≤ L ^ 2 := by
    dsimp only [A1]; have : 2 / c ≤ 1 := (div_le_one hc0).mpr (by linarith)
    nlinarith [sq_nonneg L]
  have hb_log : ∀ b : ℕ, 10 ≤ b → (b : ℝ) ≤ 2 * A1 →
      (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) - Real.log (b : ℝ) - 2
        ≤ Real.log (v3Mu n p b) ∧
      Real.log (v3Mu n p b) ≤ (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) := by
    intro b hb10 hbhi
    have hb_le_2L2 : (b : ℝ) ≤ 2 * L ^ 2 := by linarith
    have hb_sq : (b : ℝ) ^ 2 ≤ (n : ℝ) / 4 := by
      have h1 : (b : ℝ) ^ 2 ≤ 4 * L ^ 4 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le_2L2 2
        linarith [show (2 * L ^ 2) ^ 2 = 4 * L ^ 4 by ring]
      have h2 : 16 * L ^ 4 ≤ L ^ 6 := by
        have hL2 : 16 ≤ L ^ 2 := by nlinarith
        nlinarith [pow_pos hL_pos 4]
      linarith
    have hb_le_n2 : (b : ℝ) ≤ (n : ℝ) / 2 := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
      nlinarith
    have hbn : b ≤ n := by exact_mod_cast (by linarith : (b : ℝ) ≤ (n : ℝ))
    have hst := log_choose_stirling_bounds hb10 hb_le_n2 hb_sq
    have hmu_eq : Real.log (v3Mu n p b) = Real.log (n.choose b : ℝ) - (b : ℝ) * (q * ((b : ℝ) - 1) / 2) := by
      unfold v3Mu
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos hbn)).ne' (pow_pos h1p_pos _).ne',
        Real.log_pow, choose_two_cast]
      dsimp only [q]; ring
    rw [hmu_eq]
    exact ⟨by change (b : ℝ) * (Real.log (n : ℝ) - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) - Real.log (b : ℝ) - 2 ≤ _; linarith [hst.1],
           by change _ ≤ (b : ℝ) * (Real.log (n : ℝ) - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2); linarith [hst.2]⟩
  -- Key relation `|q * a / 2 - L| ≤ (ε / 10) * L`
  have hqa_close : |q * (a : ℝ) / 2 - L| ≤ (ε / 10) * L := by
    have h1 : q * (a : ℝ) / 2 = q * (a0 - 1) / 2 - q * (f - 1) / 2 := by rw [← hfl_eq]; ring
    have hlog_a0 : 0 ≤ Real.log a0 ∧ Real.log a0 ≤ (ε / 100) * L := by
      refine ⟨Real.log_nonneg (by linarith), ?_⟩
      have ha0_le : a0 ≤ 2 * L ^ 2 := by linarith
      have hl := Real.log_le_log ha0_pos ha0_le
      rw [Real.log_mul (by norm_num) (pow_pos hL_pos 2).ne', Real.log_pow] at hl; push_cast at hl
      have h1' : 2 * Real.log L ≤ (2 * ε / 1000) * L := by linarith [(div_le_iff₀ hL_pos).mp hlogL_div]
      have h2' : Real.log 2 ≤ (ε / 1000) * L := by
        have := (div_le_iff₀ hL_pos).mp hC0_L
        linarith [Real.log_two_lt_d9, abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
      linarith
    have hq_le1 : q ≤ 1 := by
      have hp2 : p ^ 2 ≤ p := by nlinarith only [hp_pos, hp_sm]
      have hp3 : p ^ 3 ≤ p := by nlinarith only [hp_pos, hp_sm, hp2]
      linarith only [hq_tight.2, hp_sm, hp2, hp3]
    have hqf : |q * (f - 1) / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [Int.fract_nonneg a0, Int.fract_lt_one a0]
    have herr_le : ε * c / (10 * L) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 2 ≤ (ε / 100) * L := by
      have := (div_le_iff₀ hL_pos).mp hC0_L; nlinarith [abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
    rw [h1, abs_le]
    have hle := abs_le.mp hlog_err
    have hqfb := abs_le.mp hqf
    constructor <;> linarith
  have ha_le_2A1 : (a : ℝ) ≤ 2 * A1 := by linarith [Int.fract_nonneg a0]
  have ha1_le_2A1 : ((a + 1 : ℕ) : ℝ) ≤ 2 * A1 := by push_cast; linarith [Int.fract_nonneg a0]
  have hlog_a_ub : Real.log (a : ℝ) + 2 ≤ (ε / 100) * L := by
    have ha_le : (a : ℝ) ≤ 2 * L ^ 2 := by linarith
    have hl := Real.log_le_log ha_pos ha_le
    rw [Real.log_mul (by norm_num) (pow_pos hL_pos 2).ne', Real.log_pow] at hl; push_cast at hl
    have h1' : 2 * Real.log L ≤ (2 * ε / 1000) * L := by linarith [(div_le_iff₀ hL_pos).mp hlogL_div]
    have h2' : Real.log 2 + 2 ≤ (ε / 200) * L := by
      have := (div_le_iff₀ hL_pos).mp hC0_L
      linarith [Real.log_two_lt_d9, abs_nonneg C₀, abs_nonneg (Real.log (2 / c))]
    linarith
  have ha_err_ub : (a : ℝ) * (ε * c / (10 * L)) ≤ (ε / 4) * L := by
    have h1 : (a : ℝ) ≤ (5 / 4 : ℝ) * A1 := by linarith [Int.fract_nonneg a0]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε * c / (10 * L))
    rw [show (5 / 4 : ℝ) * A1 * (ε * c / (10 * L)) = (1 / 4 : ℝ) * (ε * L) by
      dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']; ring] at h2
    linarith
  -- Bound `log (v3Mu n p a)` around `f * L`
  have hlog_mu_a : |Real.log (v3Mu n p a) - f * L| ≤ ε * L := by
    have hb := hb_log a ha_ge10 ha_le_2A1
    have hlog_diff : 0 ≤ Real.log a0 - Real.log (a : ℝ) ∧ Real.log a0 - Real.log (a : ℝ) ≤ 1 / (a : ℝ) := by
      constructor
      · exact sub_nonneg.mpr (Real.log_le_log ha_pos (by linarith [Int.fract_nonneg a0]))
      · rw [← Real.log_div ha0_pos.ne' ha_pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos ha0_pos ha_pos)).trans ?_
        rw [show a0 / (a : ℝ) - 1 = f / (a : ℝ) by field_simp [ha_pos.ne']; linarith]
        exact div_le_div_of_nonneg_right (Int.fract_lt_one a0).le ha_pos.le
    have hq_diff : q * (a0 - 1) / 2 - q * ((a : ℝ) - 1) / 2 = q * f / 2 := by rw [← hfl_eq]; ring
    have hbr_lo : q * f / 2 - ε * c / (10 * L) ≤ L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 := by
      linarith [(abs_le.mp hlog_err).1, hlog_diff.1, hq_diff]
    have hbr_hi : L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 ≤ q * f / 2 + 1 / (a : ℝ) + ε * c / (10 * L) := by
      linarith [(abs_le.mp hlog_err).2, hlog_diff.2, hq_diff]
    have hmul_lo := mul_le_mul_of_nonneg_left hbr_lo ha_pos.le
    have hmul_hi := mul_le_mul_of_nonneg_left hbr_hi ha_pos.le
    have ha_inv : (a : ℝ) * (1 / (a : ℝ)) = 1 := by field_simp [ha_pos.ne']
    have ha_qf : (a : ℝ) * (q * f / 2) = f * (q * (a : ℝ) / 2) := by ring
    have hf_close : |f * (q * (a : ℝ) / 2) - f * L| ≤ (ε / 10) * L := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Int.fract_nonneg a0)]
      calc f * |q * (a : ℝ) / 2 - L| ≤ 1 * ((ε / 10) * L) :=
            mul_le_mul (Int.fract_lt_one a0).le hqa_close (abs_nonneg _) zero_le_one
        _ = (ε / 10) * L := one_mul _
    have h1_le : 1 ≤ (ε / 100) * L := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (a : ℝ) by linarith)]
    rw [mul_sub] at hmul_lo
    rw [mul_add, mul_add] at hmul_hi
    have hεL_pos : 0 < ε * L := mul_pos hε hL_pos
    rw [abs_le]
    have hfc := abs_le.mp hf_close
    constructor
    · linarith only [hb.1, hmul_lo, ha_qf, ha_err_ub, hlog_a_ub, hfc.1, hεL_pos,
        show (ε / 4) * L = (1 / 4) * (ε * L) by ring,
        show (ε / 10) * L = (1 / 10) * (ε * L) by ring,
        show (ε / 100) * L = (1 / 100) * (ε * L) by ring]
    · linarith only [hb.2, hmul_hi, ha_inv, ha_qf, ha_err_ub, h1_le, hfc.2, hεL_pos,
        show (ε / 4) * L = (1 / 4) * (ε * L) by ring,
        show (ε / 10) * L = (1 / 10) * (ε * L) by ring,
        show (ε / 100) * L = (1 / 100) * (ε * L) by ring]
  -- Show `v3Mu n p a ≥ 1 / log L` and `v3Mu n p (a + 1) < 1 / log L`
  have hlog_mu_a_ge0 : 0 ≤ Real.log (v3Mu n p a) := by
    have h1 := (abs_le.mp hlog_mu_a).1
    -- Wait: `f ≥ ε`, so `f * L - ε * L ≥ 0`!
    nlinarith
  have h16L4 : 16 * L ^ 4 ≤ L ^ 6 := by
    have hL2 : 16 ≤ L ^ 2 := by nlinarith only [hL1000]
    calc 16 * L ^ 4 ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ = L ^ 6 := by ring
  have hmu_a_ge : 1 / Real.log L ≤ v3Mu n p a := by
    have ha_le_n : a ≤ n := by
      have h1 : (a : ℝ) ^ 2 ≤ (n : ℝ) / 4 := by
        have : (a : ℝ) ≤ 2 * L ^ 2 := by linarith only [ha_le_2A1, hA1_le_L2]
        have h2 := pow_le_pow_left₀ ha_pos.le this 2
        linarith only [h2, h16L4, hlog6n, show (2 * L ^ 2) ^ 2 = 4 * L ^ 4 by ring]
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
      exact_mod_cast (by nlinarith only [h1, ha1, hn_pos] : (a : ℝ) ≤ (n : ℝ))
    have hpos : 0 < v3Mu n p a := by unfold v3Mu; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ha_le_n)) (pow_pos h1p_pos _)
    have hge1 : 1 ≤ v3Mu n p a := by
      have := Real.exp_le_exp.mpr hlog_mu_a_ge0; rwa [Real.exp_zero, Real.exp_log hpos] at this
    exact (div_le_one (by linarith only [hlogL1])).mpr hlogL1 |>.trans hge1
  have hmu_a1_lt : v3Mu n p (a + 1) < 1 / Real.log L := by
    have hb := (hb_log (a + 1) (by omega) ha1_le_2A1).2
    have hlog_a1 : Real.log a0 ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log ha0_pos (by push_cast; linarith [Int.fract_lt_one a0])
    have hq_diff : q * (a0 - 1) / 2 - q * (((a + 1 : ℕ) : ℝ) - 1) / 2 = -q * (1 - f) / 2 := by
      push_cast; rw [← hfl_eq]; ring
    have hbr_hi : L - Real.log ((a + 1 : ℕ) : ℝ) + 1 - q * (((a + 1 : ℕ) : ℝ) - 1) / 2
        ≤ -q * (1 - f) / 2 + ε * c / (10 * L) := by linarith only [(abs_le.mp hlog_err).2, hlog_a1, hq_diff]
    have hmul := mul_le_mul_of_nonneg_left hbr_hi (by positivity : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ))
    have hqa1 : (1 / 2 : ℝ) * L ≤ ((a + 1 : ℕ) : ℝ) * q / 2 := by
      have h1 := (abs_le.mp hqa_close).1
      have h2 : (ε / 10) * L ≤ (1 / 40) * L := mul_le_mul_of_nonneg_right (by linarith only [hε4]) hL_pos.le
      push_cast
      linarith only [h1, h2, hq_pos, hL_pos, show ((a : ℝ) + 1) * q / 2 = q * (a : ℝ) / 2 + q / 2 by ring]
    have hneg : ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2) ≤ -(ε / 2) * L := by
      have h1 := mul_le_mul hqa1 (show ε ≤ 1 - f by linarith only [hf_hi]) hε.le (by positivity)
      linarith only [h1,
        show ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2) = -(((a + 1 : ℕ) : ℝ) * q / 2 * (1 - f)) by ring,
        show (1 / 2 : ℝ) * L * ε = (ε / 2) * L by ring]
    have ha1_err : ((a + 1 : ℕ) : ℝ) * (ε * c / (10 * L)) ≤ (3 / 10 : ℝ) * (ε * L) := by
      have h1 : ((a + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A1 := by
        have hA1_ge : 4 ≤ A1 := by linarith only [ha0_ge10, ha0_hi]
        push_cast; linarith only [ha0_hi, hfl_eq, Int.fract_nonneg a0, hA1_ge]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε * c / (10 * L))
      rw [show (3 / 2 : ℝ) * A1 * (ε * c / (10 * L)) = (3 / 10 : ℝ) * (ε * L) by
        dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']] at h2
      exact h2
    have hlog_ub : Real.log (v3Mu n p (a + 1)) ≤ -(ε / 5) * L := by
      have hrew : ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2 + ε * c / (10 * L))
          = ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2) + ((a + 1 : ℕ) : ℝ) * (ε * c / (10 * L)) := by ring
      linarith only [hb, hmul, hrew, hneg, ha1_err,
        show -(ε / 2) * L + (3 / 10 : ℝ) * (ε * L) = -(ε / 5) * L by ring]
    have hloglog_lt : Real.log (Real.log L) < (ε / 5) * L := by
      have h1 : Real.log (Real.log L) ≤ Real.log L := Real.log_le_self (by linarith only [hlogL1])
      have h2 := (div_le_iff₀ hL_pos).mp hlogL_div
      have hεL : 0 < ε * L := mul_pos hε hL_pos
      linarith only [h1, h2, hεL,
        show (ε / 1000) * L = (1 / 1000) * (ε * L) by ring,
        show (ε / 5) * L = (1 / 5) * (ε * L) by ring]
    have ha1_le_n : a + 1 ≤ n := by
      have h1 : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) / 4 := by
        have : ((a + 1 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by linarith only [ha1_le_2A1, hA1_le_L2]
        have h2 := pow_le_pow_left₀ (by positivity) this 2
        linarith only [h2, h16L4, hlog6n, show (2 * L ^ 2) ^ 2 = 4 * L ^ 4 by ring]
      have ha1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
      exact_mod_cast (by nlinarith only [h1, ha1, hn_pos] : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    have hpos1 : 0 < v3Mu n p (a + 1) := by
      unfold v3Mu; exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ha1_le_n)) (pow_pos h1p_pos _)
    have hlt : Real.log (v3Mu n p (a + 1)) < Real.log (1 / Real.log L) := by
      rw [one_div, Real.log_inv]; linarith only [hlog_ub, hloglog_lt]
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_log hpos1, Real.exp_log (one_div_pos.mpr (by linarith only [hlogL1]))] at hexp
  -- Monotonicity of `v3Mu n p b` for `q * b ≥ 1.5 * L` forces `v3ACut n p = a`
  have hdec : ∀ b : ℕ, (15 / 10 : ℝ) * L ≤ q * (b : ℝ) → b + 1 ≤ n →
      v3Mu n p (b + 1) ≤ v3Mu n p b := by
    intro b hqb hbn
    unfold v3Mu
    have hch_step : (n.choose (b + 1) : ℝ) = ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n b
      have hR : ((n.choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) = ((n.choose b : ℕ) : ℝ) * ((n - b : ℕ) : ℝ) := by
        exact_mod_cast (by linarith : n.choose (b + 1) * (b + 1) = n.choose b * (n - b))
      field_simp [show ((b + 1 : ℕ) : ℝ) ≠ 0 by positivity]; linarith only [hR]
    have hpow_step : (1 - p) ^ ((b + 1).choose 2) = (1 - p) ^ b * (1 - p) ^ (b.choose 2) := by
      have hch : (b + 1).choose 2 = b + b.choose 2 := by simpa [Nat.choose_one_right] using Nat.choose_succ_succ b 1
      rw [hch, pow_add]
    rw [hch_step, hpow_step]
    have hfac_le1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b ≤ 1 := by
      have h1 : ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos b
        have hnb : ((n - b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n b
        nlinarith only [hb1, hnb, hn_pos]
      have h2 : (1 - p) ^ b ≤ 1 / (n : ℝ) := by
        have h1p_e : (1 - p) ^ b = Real.exp (-q * (b : ℝ)) := by
          rw [← Real.exp_log (pow_pos h1p_pos b), Real.log_pow]; congr 1; dsimp only [q]; ring
        rw [h1p_e]
        calc Real.exp (-q * (b : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith only [hqb, hL_pos])
          _ = 1 / (n : ℝ) := by rw [Real.exp_neg, show L = Real.log (n : ℝ) from rfl, Real.exp_log hn_pos, one_div]
      calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b
          ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul h1 h2 (pow_nonneg h1p_pos.le _) hn_pos.le
        _ = 1 := by field_simp [hn_pos.ne']
    have hnn : 0 ≤ (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1p_pos.le _)
    calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) * ((1 - p) ^ b * (1 - p) ^ (b.choose 2))
        = (((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b) * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := by ring
      _ ≤ 1 * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := mul_le_mul_of_nonneg_right hfac_le1 hnn
      _ = (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := one_mul _
  have hdec_chain : ∀ b₁ b₂ : ℕ, (15 / 10 : ℝ) * L ≤ q * (b₁ : ℝ) → b₁ ≤ b₂ → b₂ ≤ n →
      v3Mu n p b₂ ≤ v3Mu n p b₁ := by
    intro b₁ b₂ hqb h12 hb2n
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    induction d with
    | zero => simp
    | succ d ih =>
      have hqb' : (15 / 10 : ℝ) * L ≤ q * ((b₁ + d : ℕ) : ℝ) := by
        have hle : (b₁ : ℝ) ≤ ((b₁ + d : ℕ) : ℝ) := by exact_mod_cast (show b₁ ≤ b₁ + d by omega)
        exact hqb.trans (mul_le_mul_of_nonneg_left hle hq_pos.le)
      exact (hdec (b₁ + d) hqb' (by omega)).trans (ih (by omega) (by omega))
  have ha_le_n : a ≤ n := by
    have h1 : (a : ℝ) ^ 2 ≤ (n : ℝ) / 4 := by
      have : (a : ℝ) ≤ 2 * L ^ 2 := by linarith only [ha_le_2A1, hA1_le_L2]
      have h2 := pow_le_pow_left₀ ha_pos.le this 2
      linarith only [h2, h16L4, hlog6n, show (2 * L ^ 2) ^ 2 = 4 * L ^ 4 by ring]
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    exact_mod_cast (by nlinarith only [h1, ha1, hn_pos] : (a : ℝ) ≤ (n : ℝ))
  have ha_cut_eq : v3ACut n p = a := by
    apply le_antisymm
    · unfold v3ACut
      refine Finset.sup_le fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      by_contra hgt; push Not at hgt; dsimp only [id] at hgt
      have hqa1 : (15 / 10 : ℝ) * L ≤ q * ((a + 1 : ℕ) : ℝ) := by
        have h1 := (abs_le.mp hqa_close).1
        have h2 : (ε / 10) * L ≤ (1 / 40) * L := mul_le_mul_of_nonneg_right (by linarith only [hε4]) hL_pos.le
        push_cast
        linarith only [h1, h2, hq_pos, hL_pos, show q * ((a : ℝ) + 1) = 2 * (q * (a : ℝ) / 2) + q by ring]
      have hle := hdec_chain (a + 1) j hqa1 (by omega) (by omega)
      have hj_ge : 1 / Real.log L ≤ v3Mu n p j := hj.2
      linarith only [hle, hj_ge, hmu_a1_lt]
    · unfold v3ACut
      exact Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le_n), hmu_a_ge⟩)
  change |Real.log (v3Mu n p (v3ACut n p)) / L - f| ≤ ε
  rw [ha_cut_eq]
  have hdiv : |Real.log (v3Mu n p a) / L - f| = |Real.log (v3Mu n p a) - f * L| / L := by
    rw [show Real.log (v3Mu n p a) / L - f = (Real.log (v3Mu n p a) - f * L) / L by field_simp [hL_pos.ne'],
      abs_div, abs_of_pos hL_pos]
  rw [hdiv, div_le_iff₀ hL_pos]
  exact hlog_mu_a

/-! ### Part 3: `V3NormHyp` and Width Bounds on Phase Intervals for `2 < c ≤ 4` -/

private lemma v3L_step_le_local {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ v3L (n + 1) - v3L n ∧ v3L (n + 1) - v3L n ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold v3L
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hn_pos (by push_cast; linarith))
  · rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)).trans_eq ?_
    push_cast; field_simp [hn_pos.ne']; ring

private lemma eventually_100_L4_le_n_local : ∀ᶠ n : ℕ in atTop, 100 * (v3L n) ^ 4 ≤ (n : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 4 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 4 one_ne_zero
  filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    eventually_ge_atTop 2] with n hlt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2 := (div_lt_iff₀ hn_pos).mp hlt
  change 100 * (Real.log (n : ℝ)) ^ 4 ≤ (n : ℝ); linarith

/-- For fixed `2 < c ≤ 4`, `p(n) = c / log n` satisfies `V3NormHyp`, monotonicity, small step,
and `2 H / L → 2 / c`. -/
lemma log_ratio_facts_two_to_four {c : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    V3NormHyp p atTop ∧
    (∀ᶠ n : ℕ in atTop, p (n + 1) ≤ p n) ∧
    (∀ᶠ n : ℕ in atTop, p n - p (n + 1) ≤ 2 * p n / ((n : ℝ) * v3L n)) ∧
    Tendsto (fun n => 2 * v3H (p n) / v3L n) atTop (𝓝 (2 / c)) := by
  intro p
  have hc0 : 0 < c := by linarith
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH_lim : Tendsto (fun n => 2 * v3H (p n) / v3L n) atTop (𝓝 (2 / c)) := by
    have hp0_lim : Tendsto p atTop (𝓝 0) := tendsto_const_nhds.div_atTop hLtop
    have hlo : Tendsto (fun n => (2 / c) / (1 + p n)) atTop (𝓝 (2 / c)) := by
      have h1 := (tendsto_const_nhds (x := (2 / c : ℝ))).div (hp0_lim.const_add 1) (by norm_num)
      simpa [Pi.div_def] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hLtop.eventually_ge_atTop (max 10 (2 * c))] with n hL
      have hLpos : 0 < v3L n := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL)
      have hp_pos : 0 < p n := div_pos hc0 hLpos
      have hp_le : p n ≤ 1 / 2 := by
        dsimp only [p]; change c / v3L n ≤ 1 / 2; rw [div_le_iff₀ hLpos]
        linarith [le_trans (le_max_right _ _) hL]
      have hq_pos := v3q_pos hp_pos (by linarith)
      have hq_ub := v3q_le_p_add_sq hp_pos.le hp_le
      have h1 : 1 / (p n * (1 + p n)) ≤ v3H (p n) := by
        unfold v3H; exact one_div_le_one_div_of_le hq_pos (by nlinarith)
      have h2 : (2 / c) / (1 + p n) = 2 * (1 / (p n * (1 + p n))) / v3L n := by
        have hLne : Real.log (n : ℝ) ≠ 0 := hLpos.ne'
        dsimp only [p]; unfold v3L
        field_simp [hc0.ne', hLne, (show (1 : ℝ) + c / Real.log (n : ℝ) ≠ 0 by positivity)]
      rw [h2]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hLpos.le
    · filter_upwards [hLtop.eventually_ge_atTop (max 10 (2 * c))] with n hL
      have hLpos : 0 < v3L n := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL)
      have hp_pos : 0 < p n := div_pos hc0 hLpos
      have hp_le : p n ≤ 1 / 2 := by
        dsimp only [p]; change c / v3L n ≤ 1 / 2; rw [div_le_iff₀ hLpos]
        linarith [le_trans (le_max_right _ _) hL]
      have hq_lb := v3q_ge_p (p := p n) (by linarith)
      have h1 : v3H (p n) ≤ 1 / p n := by unfold v3H; exact one_div_le_one_div_of_le hp_pos hq_lb
      have h2 : 2 * (1 / p n) / v3L n = 2 / c := by
        have hLne : Real.log (n : ℝ) ≠ 0 := hLpos.ne'
        dsimp only [p]; unfold v3L; field_simp [hc0.ne', hLne]
      calc 2 * v3H (p n) / v3L n ≤ 2 * (1 / p n) / v3L n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hLpos.le
        _ = 2 / c := h2
  refine ⟨?_, ?_, ?_, hH_lim⟩
  · filter_upwards [hLtop.eventually_ge_atTop (max (10 ^ 4) (2 * c)), eventually_100_L4_le_n_local,
      tendsto_logL_div_L_atTop.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (400 * c) by positivity)),
      hH_lim.eventually (Ioo_mem_nhds (show 1 / c < 2 / c by exact div_lt_div_of_pos_right (by norm_num) hc0)
        (show 2 / c < 3 by rw [div_lt_iff₀ hc0]; linarith))] with n hL hLn hll hH
    have hL4 : (10 ^ 4 : ℝ) ≤ v3L n := le_trans (le_max_left _ _) hL
    have hLpos : 0 < v3L n := by linarith
    have hp_pos : 0 < p n := div_pos hc0 hLpos
    have hp_le : p n ≤ 1 / 2 := by
      dsimp only [p]; change c / v3L n ≤ 1 / 2; rw [div_le_iff₀ hLpos]
      linarith [le_trans (le_max_right _ _) hL]
    refine ⟨hL4, hp_pos, hp_le, ?_, ?_, hLn⟩
    · have h1 := (div_lt_iff₀ hLpos).mp hll
      have h2 := (lt_div_iff₀ hLpos).mp hH.1
      have h3 : 100 * Real.log (v3L n) < (1 / (4 * c)) * v3L n := by
        have := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 100)
        linarith [show (100 : ℝ) * (1 / (400 * c) * v3L n) = (1 / (4 * c)) * v3L n by ring]
      have h4 : (1 / (2 * c)) * v3L n < v3H (p n) := by
        linarith [show (1 / c) * v3L n = 2 * ((1 / (2 * c)) * v3L n) by ring]
      have h5 : (1 / (4 * c)) * v3L n ≤ (1 / (2 * c)) * v3L n := by
        have : 1 / (4 * c) ≤ 1 / (2 * c) := one_div_le_one_div_of_le (by positivity) (by linarith)
        nlinarith
      linarith
    · have h2 := (div_lt_iff₀ hLpos).mp hH.2; linarith
  · filter_upwards [hLtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hL hn
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      have := (v3L_step_le_local hn).1; unfold v3L at this; linarith
    exact div_le_div_of_nonneg_left hc0.le hL hle
  · filter_upwards [hLtop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hL hn
    have hst := v3L_step_le_local hn
    have hL' : 0 < v3L (n + 1) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have heq : p n - p (n + 1) = c * (v3L (n + 1) - v3L n) / (v3L n * v3L (n + 1)) := by
      have hLne : Real.log (n : ℝ) ≠ 0 := hL.ne'
      have hL'ne : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := hL'.ne'
      dsimp only [p]; unfold v3L; field_simp [hLne, hL'ne]
    rw [heq]
    have h1 : c * (v3L (n + 1) - v3L n) / (v3L n * v3L (n + 1))
        ≤ c * (1 / (n : ℝ)) / (v3L n * v3L n) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hst.2 hc0.le) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hL.le)
    have h2 : c * (1 / (n : ℝ)) / (v3L n * v3L n) = p n / ((n : ℝ) * v3L n) := by
      dsimp only [p]; unfold v3L; field_simp [hL.ne', hn_pos.ne']
    have h3 : p n / ((n : ℝ) * v3L n) ≤ 2 * p n / ((n : ℝ) * v3L n) := by
      have : 0 ≤ p n := div_nonneg hc0.le hL.le
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- On any compact interior Gaussian phase interval `[δ, 2 - 4/c - δ]`, `v3Sigma n (c / log n)`
exceeds any threshold `K` eventually! -/
private lemma v3_sigma_large_on_gaussian_phase {c δ : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4)
    (hδ0 : 0 < δ) (hδ_hi : 4 * δ < 2 - 4 / c) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      δ < Int.fract (alpha0Seq c n) → Int.fract (alpha0Seq c n) < 2 - 4 / c - δ →
      K ≤ v3Sigma n (c / Real.log (n : ℝ)) := by
  let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
  obtain ⟨hN, _, _, hHlim⟩ := log_ratio_facts_two_to_four hc2 hc4
  have hc0 : 0 < c := by linarith
  have h4c_ge1 : 1 ≤ 4 / c := (one_le_div hc0).mpr hc4
  have hδ4 : δ / 4 < 1 / 4 := by linarith
  have hph := v3_phase_eq_fract_alpha0 hc2 hc4 (ε := δ / 4) (by positivity) hδ4
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hK_ev : ∀ᶠ n : ℕ in atTop,
      max 1 K ≤ Real.exp (-15) * Real.exp ((δ / 16) * v3L n) := by
    have htop : Tendsto (fun n => Real.exp (-15) * Real.exp ((δ / 16) * v3L n)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (Real.exp_pos _)
        (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (by positivity) hLtop))
    exact htop.eventually_ge_atTop (max 1 K)
  filter_upwards [hN, hph,
    hHlim.eventually (Ioo_mem_nhds (show 2 / c - δ / 16 < 2 / c by linarith)
      (show 2 / c < 2 / c + δ / 16 by linarith)),
    tendsto_logL_div_L_atTop.eventually (Iio_mem_nhds (show 0 < δ / 200 by positivity)),
    hK_ev] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩ hphn hHε hll hKn hf_lo hf_hi
  have hLpos : 0 < v3L n := by linarith
  have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
  have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
  have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
  have hDpos : 0 < v3D n (p n) := by linarith [hpos.2.2.1]
  have hμpos : 0 < v3Mu n (p n) (v3ACut n (p n)) :=
    lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc.2.1.1
  have hTpos : 0 < v3TwoLayerT n (p n) := by
    unfold v3TwoLayerT
    exact div_pos (mul_pos hn_pos (Real.exp_pos _)) (mul_pos hLpos (Real.rpow_pos_of_pos hHpos _))
  have hTa_mem : v3ACut n (p n) ∈ ({v3ACut n (p n) - 2, v3ACut n (p n) - 1, v3ACut n (p n)} : Finset ℕ) := by simp
  have hTa_bds := hloc.2.2.2.2.1 (v3ACut n (p n)) hTa_mem
  have hTapos : 0 < v3TProxy n (p n) (v3ACut n (p n)) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hTpos) hTa_bds.1
  have hph_abs := hphn (by linarith) (by linarith)
  have hph_lo : (3 * δ / 4) * v3L n ≤ Real.log (v3Mu n (p n) (v3ACut n (p n))) := by
    have h1 := (abs_le.mp hph_abs).1
    have h2 : 3 * δ / 4 ≤ Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n := by linarith
    exact (le_div_iff₀ hLpos).mp h2
  have hph_hi : Real.log (v3Mu n (p n) (v3ACut n (p n))) ≤ (2 - 4 / c - 3 * δ / 4) * v3L n := by
    have h1 := (abs_le.mp hph_abs).2
    have h2 : Real.log (v3Mu n (p n) (v3ACut n (p n))) / v3L n ≤ 2 - 4 / c - 3 * δ / 4 := by linarith
    exact (div_le_iff₀ hLpos).mp h2
  have h2H_hi : 2 * v3H (p n) ≤ (2 / c + δ / 16) * v3L n := ((div_lt_iff₀ hLpos).mp hHε.2).le
  have hlogL_sm : Real.log (v3L n) ≤ (δ / 200) * v3L n := ((div_lt_iff₀ hLpos).mp hll).le
  have hD_le_exp : v3D n (p n) ≤ Real.exp (4 * Real.log (v3L n)) := by
    refine hpos.2.2.2.2.trans_eq ?_
    simpa using (exp_nat_mul_log hLpos 4).symm
  have hT_ge : Real.exp ((1 - 2 / c - δ / 8) * v3L n) ≤ v3TwoLayerT n (p n) := by
    unfold v3TwoLayerT
    have hden_le : v3L n * (v3H (p n)) ^ (3 / 2 : ℝ) ≤ (v3L n) ^ 4 := by
      have hH_le : v3H (p n) ≤ 2 * v3L n := by linarith
      have h1 : (v3H (p n)) ^ (3 / 2 : ℝ) ≤ (2 * v3L n) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hHpos.le hH_le (by norm_num)
      have h2 : (2 * v3L n) ^ (3 / 2 : ℝ) ≤ (2 * v3L n) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3 : (2 * v3L n) ^ (2 : ℝ) = 4 * (v3L n) ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have h4 : v3L n * (4 * (v3L n) ^ 2) ≤ (v3L n) ^ 4 := by
        have hL4 : (v3L n) ^ 4 = v3L n * (v3L n) ^ 3 := by ring
        nlinarith [pow_pos hLpos 3]
      exact (mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) hLpos.le).trans h4
    have hL4_eq : (v3L n) ^ 4 = Real.exp (4 * Real.log (v3L n)) := by simpa using (exp_nat_mul_log hLpos 4).symm
    have hnum_eq : (n : ℝ) * Real.exp (-2 * v3H (p n)) = Real.exp (v3L n - 2 * v3H (p n)) := by
      rw [show (n : ℝ) = Real.exp (v3L n) from (Real.exp_log hn_pos).symm, ← Real.exp_add]; ring_nf
    rw [hnum_eq]
    calc Real.exp ((1 - 2 / c - δ / 8) * v3L n)
        ≤ Real.exp (v3L n - 2 * v3H (p n) - 4 * Real.log (v3L n)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (v3L n - 2 * v3H (p n)) / Real.exp (4 * Real.log (v3L n)) := Real.exp_sub _ _
      _ ≤ Real.exp (v3L n - 2 * v3H (p n)) / (v3L n * (v3H (p n)) ^ (3 / 2 : ℝ)) := by
          rw [← hL4_eq]; exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hLpos (Real.rpow_pos_of_pos hHpos _)) hden_le
  -- Lower bound `v3Sigma n (p n)` in both cases `Ta / μ ≥ 1` and `Ta / μ < 1`
  refine le_trans (le_max_right 1 K) (hKn.trans ?_)
  unfold v3Sigma v3RhoProxy
  by_cases hrat : 1 ≤ v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))
  · have hlog_ge : Real.exp (-1) ≤ Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) := by
      have h1 : Real.exp (-1) ≤ Real.log 2 := by
        have he1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
        linarith [Real.log_two_gt_d9]
      exact h1.trans (Real.log_le_log (by norm_num) (by linarith))
    have hsqrt_ge : Real.exp ((3 * δ / 8) * v3L n) ≤ Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) := by
      rw [← Real.exp_log hμpos, ← Real.exp_half]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-15) * Real.exp ((δ / 16) * v3L n)
        ≤ Real.exp (-1) * Real.exp ((3 * δ / 8) * v3L n) / Real.exp (4 * Real.log (v3L n)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]; nlinarith
      _ ≤ Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) *
            Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) / v3D n (p n) := by
          refine div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))) ?_ hDpos hD_le_exp
          rw [mul_comm (Real.exp (-1))]
          exact mul_le_mul hsqrt_ge hlog_ge (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · push Not at hrat
    have hlog_ge := log_one_add_ge_half (div_pos hTapos hμpos).le hrat.le
    have hTa_ge : Real.exp (-12) * Real.exp ((1 - 2 / c - δ / 8) * v3L n)
        ≤ v3TProxy n (p n) (v3ACut n (p n)) :=
      (mul_le_mul_of_nonneg_left hT_ge (Real.exp_pos _).le).trans hTa_bds.1
    have hsqrt_le : Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) ≤ Real.exp ((1 - 2 / c - 3 * δ / 8) * v3L n) := by
      rw [← Real.exp_log hμpos, ← Real.exp_half]
      refine Real.exp_le_exp.mpr ?_
      have hr : (1 - 2 / c - 3 * δ / 8) * v3L n = ((2 - 4 / c - 3 * δ / 4) * v3L n) / 2 := by ring
      linarith only [hph_hi, hr]
    have hstep1 : v3TProxy n (p n) (v3ACut n (p n)) / (2 * Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) * v3D n (p n))
        ≤ Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) *
          Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) / v3D n (p n) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (Real.sqrt_nonneg (v3Mu n (p n) (v3ACut n (p n))))
      have heq : Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) * (v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)) / 2)
          = v3TProxy n (p n) (v3ACut n (p n)) / (2 * Real.sqrt (v3Mu n (p n) (v3ACut n (p n)))) := by
        have hs0 : Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) ≠ 0 := (Real.sqrt_pos.mpr hμpos).ne'
        have hsq : Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) * Real.sqrt (v3Mu n (p n) (v3ACut n (p n)))
            = v3Mu n (p n) (v3ACut n (p n)) := Real.mul_self_sqrt hμpos.le
        field_simp [hs0, hμpos.ne']; linarith
      rw [heq] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul hDpos.le
      rwa [div_div] at hdiv
    refine le_trans ?_ hstep1
    have h2e : (2 : ℝ) ≤ Real.exp 3 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact this.trans (Real.exp_le_exp.mpr (by norm_num))
    calc Real.exp (-15) * Real.exp ((δ / 16) * v3L n)
        ≤ Real.exp (-12) * Real.exp ((1 - 2 / c - δ / 8) * v3L n)
            / (Real.exp 3 * Real.exp ((1 - 2 / c - 3 * δ / 8) * v3L n) * Real.exp (4 * Real.log (v3L n))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
          have hr : (-12 + (1 - 2 / c - δ / 8) * v3L n) - (3 + (1 - 2 / c - 3 * δ / 8) * v3L n + 4 * Real.log (v3L n))
              = -15 + (δ / 4) * v3L n - 4 * Real.log (v3L n) := by ring
          have hδL : 0 < δ * v3L n := mul_pos hδ0 hLpos
          linarith only [hr, hlogL_sm, hδL,
            show (δ / 16) * v3L n = (1 / 16) * (δ * v3L n) by ring,
            show (δ / 4) * v3L n = (1 / 4) * (δ * v3L n) by ring,
            show (δ / 200) * v3L n = (1 / 200) * (δ * v3L n) by ring]
      _ ≤ v3TProxy n (p n) (v3ACut n (p n)) / (2 * Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) * v3D n (p n)) := by
          refine div_le_div₀ (by positivity) hTa_ge (by positivity) ?_
          have h1 : 2 * Real.sqrt (v3Mu n (p n) (v3ACut n (p n)))
              ≤ Real.exp 3 * Real.exp ((1 - 2 / c - 3 * δ / 8) * v3L n) :=
            mul_le_mul h2e hsqrt_le (Real.sqrt_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul h1 hD_le_exp hDpos.le (by positivity)

/-- On any compact interior two-point phase interval `[2 - 4/c + δ, 1 - δ]` (for `2 < c < 4`),
`v3Sigma n (c / log n)` is below any `η > 0` eventually! -/
private lemma v3_sigma_small_on_twopoint_phase {c δ : ℝ} (hc2 : 2 < c) (hc4 : c < 4)
    (hδ0 : 0 < δ) (hδ_hi : 4 * δ < 4 / c - 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      2 - 4 / c + δ < Int.fract (alpha0Seq c n) → Int.fract (alpha0Seq c n) < 1 - δ →
      v3Sigma n (c / Real.log (n : ℝ)) ≤ η := by
  let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
  obtain ⟨hN, _, _, hHlim⟩ := log_ratio_facts_two_to_four hc2 hc4.le
  have hc0 : 0 < c := by linarith
  have h4c_gt1 : 1 < 4 / c := (one_lt_div hc0).mpr hc4
  have h4c_lt2 : 4 / c < 2 := (div_lt_iff₀ hc0).mpr (by linarith)
  have hδ4 : δ / 4 < 1 / 4 := by linarith
  have hph := v3_phase_eq_fract_alpha0 hc2 hc4.le (ε := δ / 4) (by positivity) hδ4
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hη_ev : ∀ᶠ n : ℕ in atTop, Real.exp 12 * Real.exp (-(δ / 8) * v3L n) ≤ η := by
    have h0 : Tendsto (fun n => Real.exp 12 * Real.exp (-(δ / 8) * v3L n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => Real.exp (-((δ / 8) * v3L n))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop (by positivity) hLtop)
      simpa [neg_mul] using h1.const_mul (Real.exp 12)
    exact h0.eventually (Iic_mem_nhds hη)
  filter_upwards [hN, hph,
    hHlim.eventually (Ioo_mem_nhds (show 2 / c - δ / 8 < 2 / c by linarith)
      (show 2 / c < 2 / c + δ / 8 by linarith)), hη_ev] with n ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩ hphn hHε hηn hf_lo hf_hi
  have hLpos : 0 < v3L n := by linarith
  have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
  have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
  have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
  have hμpos : 0 < v3Mu n (p n) (v3ACut n (p n)) :=
    lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc.2.1.1
  have hTpos : 0 < v3TwoLayerT n (p n) := by
    unfold v3TwoLayerT
    exact div_pos (mul_pos hn_pos (Real.exp_pos _)) (mul_pos hLpos (Real.rpow_pos_of_pos hHpos _))
  have hTa_mem : v3ACut n (p n) ∈ ({v3ACut n (p n) - 2, v3ACut n (p n) - 1, v3ACut n (p n)} : Finset ℕ) := by simp
  have hTa_bds := hloc.2.2.2.2.1 (v3ACut n (p n)) hTa_mem
  have hTapos : 0 < v3TProxy n (p n) (v3ACut n (p n)) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hTpos) hTa_bds.1
  have hph_abs := hphn (by linarith) (by linarith)
  have hph_lo : (2 - 4 / c + 3 * δ / 4) * v3L n ≤ Real.log (v3Mu n (p n) (v3ACut n (p n))) := by
    have h1 := (abs_le.mp hph_abs).1
    exact (le_div_iff₀ hLpos).mp (by linarith)
  have h2H_lo : (2 / c - δ / 8) * v3L n ≤ 2 * v3H (p n) := ((lt_div_iff₀ hLpos).mp hHε.1).le
  have hT_le : v3TwoLayerT n (p n) ≤ Real.exp ((1 - 2 / c + δ / 8) * v3L n) := by
    unfold v3TwoLayerT
    have hden1 : 1 ≤ v3L n * (v3H (p n)) ^ (3 / 2 : ℝ) := by
      have : 1 ≤ (v3H (p n)) ^ (3 / 2 : ℝ) := Real.one_le_rpow hpos.1 (by norm_num)
      nlinarith
    have hnum_eq : (n : ℝ) * Real.exp (-2 * v3H (p n)) = Real.exp (v3L n - 2 * v3H (p n)) := by
      rw [show (n : ℝ) = Real.exp (v3L n) from (Real.exp_log hn_pos).symm, ← Real.exp_add]; ring_nf
    rw [hnum_eq]
    exact (div_le_self (Real.exp_pos _).le hden1).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hTa_le : v3TProxy n (p n) (v3ACut n (p n)) ≤ Real.exp 12 * Real.exp ((1 - 2 / c + δ / 8) * v3L n) :=
    hTa_bds.2.trans (mul_le_mul_of_nonneg_left hT_le (Real.exp_pos _).le)
  have hsqrt_ge : Real.exp ((1 - 2 / c + 3 * δ / 8) * v3L n) ≤ Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) := by
    rw [← Real.exp_log hμpos, ← Real.exp_half]
    refine Real.exp_le_exp.mpr ?_
    have hr : (1 - 2 / c + 3 * δ / 8) * v3L n = ((2 - 4 / c + 3 * δ / 4) * v3L n) / 2 := by ring
    linarith only [hph_lo, hr]
  have hsig_le : v3Sigma n (p n) ≤ v3TProxy n (p n) (v3ACut n (p n)) / Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) := by
    unfold v3Sigma v3RhoProxy
    have hlog_le : Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)))
        ≤ v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n)) by positivity)]
    have hlog_nn : 0 ≤ Real.log (1 + v3TProxy n (p n) (v3ACut n (p n)) / v3Mu n (p n) (v3ACut n (p n))) :=
      Real.log_nonneg (by linarith [div_pos hTapos hμpos])
    have h1 := div_le_self (mul_nonneg (Real.sqrt_nonneg (v3Mu n (p n) (v3ACut n (p n)))) hlog_nn) hpos.2.2.1
    refine h1.trans ((mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)).trans_eq ?_)
    have hs0 : Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) ≠ 0 := (Real.sqrt_pos.mpr hμpos).ne'
    have hsq : Real.sqrt (v3Mu n (p n) (v3ACut n (p n))) * Real.sqrt (v3Mu n (p n) (v3ACut n (p n)))
        = v3Mu n (p n) (v3ACut n (p n)) := Real.mul_self_sqrt hμpos.le
    field_simp [hs0, hμpos.ne']; linarith
  refine hsig_le.trans ((div_le_div₀ (by positivity) hTa_le (Real.exp_pos _) hsqrt_ge).trans ?_)
  rw [mul_div_assoc, ← Real.exp_sub]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le).trans hηn

/-! ### Part 4: Flagship Export — Theorem 1.6(c) -/

/-- **Theorem 1.6(c) (Coexistence for fixed `2 < c ≤ 4`):**
Let `p(n) = c / ln n` with `2 < c ≤ 4` fixed. With one common deterministic centre `z : ℕ → ℝ` for
both `G(n, p)` and `G(n, ⌊p N⌋)`:
1. There exists a set `S_G : Set ℕ` of exact natural density `2 - 4 / c` along which `σ_n → ∞` and
   `(χ(G) - z_n) / σ_n ⇒ N(0, 1)` in both models.
2. If `c < 4`, there exists a set `S_2 : Set ℕ` of exact natural density `4 / c - 1` and a common
   sequence `k : ℕ → ℕ` along which `σ_n → 0` and `χ(G) ∈ {k_n, k_n + 1}` whp in both models.
3. Along any subsequence with phase `log μ / log n → x ∈ (0, 1)`, we have
   `log σ_n / log n → min x (2 - 4 / c - x) / 2`.
4. The exponent `min x (2 - 4 / c - x) / 2` is at most `1 / 2 - 1 / c`, attained at
   `x = 1 - 2 / c ∈ (0, 1)` along a strictly increasing subsequence of integers `n`. -/
theorem main_thm_1_6c_coexistence {c : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    ∃ z : ℕ → ℝ,
      (∃ S_G : Set ℕ,
        Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_G)).card : ℝ) / (N : ℝ))
          atTop (𝓝 (2 - 4 / c)) ∧
        Tendsto (fun n => v3Sigma n (p n)) (atTop ⊓ 𝓟 S_G) atTop ∧
        ∀ x : ℝ,
          Tendsto (fun n => gnpProb n (p n) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - z n) / v3Sigma n (p n) ≤ x))
            (atTop ⊓ 𝓟 S_G) (𝓝 (stdNormalCDF x)) ∧
          Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - z n) / v3Sigma n (p n) ≤ x))
            (atTop ⊓ 𝓟 S_G) (𝓝 (stdNormalCDF x))) ∧
      (c < 4 → ∃ S_2 : Set ℕ, ∃ k : ℕ → ℕ,
        Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_2)).card : ℝ) / (N : ℝ))
          atTop (𝓝 (4 / c - 1)) ∧
        Tendsto (fun n => v3Sigma n (p n)) (atTop ⊓ 𝓟 S_2) (𝓝 0) ∧
        Tendsto (fun n => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          (atTop ⊓ 𝓟 S_2) (𝓝 1) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          (atTop ⊓ 𝓟 S_2) (𝓝 1)) ∧
      (∀ x : ℝ, 0 < x → x < 1 → ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
        Tendsto (fun j => Real.log (v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))) / Real.log (φ j : ℝ))
          atTop (𝓝 x) →
        Tendsto (fun j => Real.log (v3Sigma (φ j) (p (φ j))) / Real.log (φ j : ℝ))
          atTop (𝓝 (min x (2 - 4 / c - x) / 2))) ∧
      ((∀ x : ℝ, min x (2 - 4 / c - x) / 2 ≤ 1 / 2 - 1 / c) ∧
        0 < 1 - 2 / c ∧ 1 - 2 / c < 1 ∧
        min (1 - 2 / c) (2 - 4 / c - (1 - 2 / c)) / 2 = 1 / 2 - 1 / c ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun j => Real.log (v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))) / Real.log (φ j : ℝ))
            atTop (𝓝 (1 - 2 / c)) ∧
          Tendsto (fun j => Real.log (v3Sigma (φ j) (p (φ j))) / Real.log (φ j : ℝ))
            atTop (𝓝 (1 / 2 - 1 / c))) := by
  intro p
  have hc0 : 0 < c := by linarith
  have h4c_ge1 : 1 ≤ 4 / c := (one_le_div hc0).mpr hc4
  have h4c_lt2 : 4 / c < 2 := (div_lt_iff₀ hc0).mpr (by linarith)
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ) := by
    filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
    have hL' : Real.log (n : ℝ) ≠ 0 := hL.ne'
    dsimp only [p]; rw [div_mul_cancel₀ _ hL']; linarith
  have hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4 := by
    filter_upwards [hLtop.eventually_gt_atTop 0] with n hL
    have hL' : Real.log (n : ℝ) ≠ 0 := hL.ne'
    dsimp only [p]; rw [div_mul_cancel₀ _ hL']; linarith
  obtain ⟨z, hz_tri⟩ := main_thm_1_6a_full_trichotomy p hp_lo hp_hi
  obtain ⟨hN, hdec, hstep, hHlim⟩ := log_ratio_facts_two_to_four hc2 hc4
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact density `2 - 4 / c` Gaussian set
    set L_G : ℝ := 2 - 4 / c
    have hLG_pos : 0 < L_G := by dsimp only [L_G]; linarith
    have hLG_le1 : L_G ≤ 1 := by dsimp only [L_G]; linarith
    let δ : ℕ → ℝ := fun k => L_G / (8 * ((k : ℝ) + 1))
    let S_k : ℕ → Set ℕ := fun k =>
      {n | δ k < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < L_G - δ k}
    let S_top : Set ℕ := {n | 0 < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < L_G}
    let d_k : ℕ → ℝ := fun k => L_G - 2 * δ k
    have hM_ex : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, n ∈ S_k k → (k : ℝ) ≤ v3Sigma n (p n) := by
      intro k
      have hδ0 : 0 < δ k := by dsimp only [δ]; positivity
      have hδ_hi : 4 * δ k < L_G := by
        dsimp only [δ]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : 4 * (L_G / (8 * ((k : ℝ) + 1))) = L_G / (2 * ((k : ℝ) + 1)) := by field_simp; ring
        rw [this, div_lt_iff₀ (by positivity)]; nlinarith
      obtain ⟨M, hM⟩ := eventually_atTop.mp (v3_sigma_large_on_gaussian_phase hc2 hc4 hδ0 hδ_hi (k : ℝ))
      exact ⟨M, fun n hn hS => hM n hn hS.1 hS.2⟩
    let M : ℕ → ℕ := fun k => (hM_ex k).choose
    have hM_spec : ∀ k n, M k ≤ n → n ∈ S_k k → (k : ℝ) ≤ v3Sigma n (p n) :=
      fun k => (hM_ex k).choose_spec
    obtain ⟨S_G, _, hSG_dens, hSG_ev⟩ := exists_diagonal_exact_density S_k S_top d_k L_G M
      (fun k n ⟨h1, h2⟩ => by
        have hδ_le : δ (k + 1) ≤ δ k := by
          dsimp only [δ]; exact div_le_div_of_nonneg_left hLG_pos.le (by positivity) (by push_cast; linarith)
        exact ⟨lt_of_le_of_lt hδ_le h1, lt_of_lt_of_le h2 (by linarith)⟩)
      (fun k n ⟨h1, h2⟩ => by
        have hδ0 : 0 < δ k := by dsimp only [δ]; positivity
        exact ⟨lt_trans hδ0 h1, lt_trans h2 (by linarith)⟩)
      (by
        have h1 : Tendsto (fun k : ℕ => 2 * (L_G / (8 * ((k : ℝ) + 1)))) atTop (𝓝 0) := by
          have h2 : Tendsto (fun k : ℕ => (2 * L_G / 8) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact h2.congr fun k => by field_simp
        simpa [d_k, δ] using h1.const_sub L_G)
      (fun k => by
        have hδ0 : 0 < δ k := by dsimp only [δ]; positivity
        have hδ_lt : δ k < L_G - δ k := by
          dsimp only [δ]
          have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h1 : L_G / (8 * ((k : ℝ) + 1)) ≤ L_G / 8 :=
            div_le_div_of_nonneg_left hLG_pos.le (by norm_num) (by linarith)
          linarith
        have h := (alpha0Seq_fract_exact_density hc0 (u := δ k) (v := L_G - δ k) hδ0.le hδ_lt (by linarith)).1
        rw [show (L_G - δ k) - δ k = d_k k by dsimp only [d_k]; ring] at h
        simpa only [S_k, Set.mem_ofPred_eq] using h)
      (by
        have h := (alpha0Seq_fract_exact_density hc0 (u := 0) (v := L_G) le_rfl hLG_pos hLG_le1).1
        rw [sub_zero] at h
        simpa only [S_top, Set.mem_ofPred_eq] using h)
    have hσ_top : Tendsto (fun n => v3Sigma n (p n)) (atTop ⊓ 𝓟 S_G) atTop := by
      rw [tendsto_atTop]
      intro B
      set k := Nat.ceil (max 0 B)
      rw [eventually_inf_principal]
      filter_upwards [hSG_ev k] with n hn hSG
      obtain ⟨j, hkj, hMj, hjS⟩ := hn hSG
      have h1 : (j : ℝ) ≤ v3Sigma n (p n) := hM_spec j n hMj hjS
      have h2 : B ≤ (k : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
      have h3 : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
      linarith
    refine ⟨S_G, tendsto_density_range_of_Icc hSG_dens, hσ_top, fun x => ⟨?_, ?_⟩⟩
    · refine tendsto_inf_principal_of_strictMono fun φ hφ hφS => ?_
      have hσ_φ : Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop atTop :=
        hσ_top.comp (tendsto_inf.mpr ⟨hφ.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hφS)⟩)
      exact ((hz_tri φ hφ.tendsto_atTop).2.2 hσ_φ x).1
    · refine tendsto_inf_principal_of_strictMono fun φ hφ hφS => ?_
      have hσ_φ : Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop atTop :=
        hσ_top.comp (tendsto_inf.mpr ⟨hφ.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hφS)⟩)
      exact ((hz_tri φ hφ.tendsto_atTop).2.2 hσ_φ x).2
  · -- Part 2: Exact density `4 / c - 1` two-point set when `c < 4`
    intro hc4_lt
    have h4c_gt1 : 1 < 4 / c := (one_lt_div hc0).mpr hc4_lt
    set L_2 : ℝ := 4 / c - 1
    have hL2_pos : 0 < L_2 := by dsimp only [L_2]; linarith
    have hL2_lt1 : L_2 < 1 := by dsimp only [L_2]; linarith
    let δ : ℕ → ℝ := fun k => L_2 / (8 * ((k : ℝ) + 1))
    let S_k : ℕ → Set ℕ := fun k =>
      {n | 2 - 4 / c + δ k < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < 1 - δ k}
    let S_top : Set ℕ := {n | 2 - 4 / c < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < 1}
    let d_k : ℕ → ℝ := fun k => L_2 - 2 * δ k
    have hM_ex : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, n ∈ S_k k → v3Sigma n (p n) ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hδ0 : 0 < δ k := by dsimp only [δ]; positivity
      have hδ_hi : 4 * δ k < L_2 := by
        dsimp only [δ]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : 4 * (L_2 / (8 * ((k : ℝ) + 1))) = L_2 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
        rw [this, div_lt_iff₀ (by positivity)]; nlinarith
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (v3_sigma_small_on_twopoint_phase hc2 hc4_lt hδ0 hδ_hi (η := 1 / ((k : ℝ) + 1)) (by positivity))
      exact ⟨M, fun n hn hS => hM n hn hS.1 hS.2⟩
    let M : ℕ → ℕ := fun k => (hM_ex k).choose
    have hM_spec : ∀ k n, M k ≤ n → n ∈ S_k k → v3Sigma n (p n) ≤ 1 / ((k : ℝ) + 1) :=
      fun k => (hM_ex k).choose_spec
    obtain ⟨S_2, _, hS2_dens, hS2_ev⟩ := exists_diagonal_exact_density S_k S_top d_k L_2 M
      (fun k n ⟨h1, h2⟩ => by
        have hδ_le : δ (k + 1) ≤ δ k := by
          dsimp only [δ]; exact div_le_div_of_nonneg_left hL2_pos.le (by positivity) (by push_cast; linarith)
        exact ⟨lt_of_le_of_lt (by linarith) h1, lt_of_lt_of_le h2 (by linarith)⟩)
      (fun k n ⟨h1, h2⟩ => by
        have hδ0 : 0 < δ k := by dsimp only [δ]; positivity
        exact ⟨lt_trans (by linarith) h1, lt_trans h2 (by linarith)⟩)
      (by
        have h1 : Tendsto (fun k : ℕ => 2 * (L_2 / (8 * ((k : ℝ) + 1)))) atTop (𝓝 0) := by
          have h2 : Tendsto (fun k : ℕ => (2 * L_2 / 8) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact h2.congr fun k => by field_simp
        simpa [d_k, δ] using h1.const_sub L_2)
      (fun k => by
        have hδ0 : 0 < δ k := by dsimp only [δ]; positivity
        have hδ_lt : 2 - 4 / c + δ k < 1 - δ k := by
          dsimp only [δ]
          have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h1 : L_2 / (8 * ((k : ℝ) + 1)) ≤ L_2 / 8 :=
            div_le_div_of_nonneg_left hL2_pos.le (by norm_num) (by linarith)
          dsimp only [L_2] at h1 ⊢; linarith
        have h := (alpha0Seq_fract_exact_density hc0 (u := 2 - 4 / c + δ k) (v := 1 - δ k)
          (by linarith) hδ_lt (by linarith)).1
        rw [show (1 - δ k) - (2 - 4 / c + δ k) = d_k k by dsimp only [d_k, L_2]; ring] at h
        simpa only [S_k, Set.mem_ofPred_eq] using h)
      (by
        have h := (alpha0Seq_fract_exact_density hc0 (u := 2 - 4 / c) (v := 1) (by linarith) (by linarith) le_rfl).1
        rw [show 1 - (2 - 4 / c) = L_2 by dsimp only [L_2]; ring] at h
        simpa only [S_top, Set.mem_ofPred_eq] using h)
    have hσ_zero : Tendsto (fun n => v3Sigma n (p n)) (atTop ⊓ 𝓟 S_2) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set k := Nat.ceil (1 / ε) + 1
      rw [eventually_inf_principal]
      filter_upwards [hS2_ev k, hN] with n hn ⟨hL, hp0, hp1, hHlo, hHhi, hLn⟩ hS2
      obtain ⟨j, hkj, hMj, hjS⟩ := hn hS2
      have h1 : v3Sigma n (p n) ≤ 1 / ((j : ℝ) + 1) := hM_spec j n hMj hjS
      have h2 : 0 ≤ v3Sigma n (p n) := by
        have hloc := v3ACut_location_bounds hL hp0 hp1 hHlo hHhi hLn
        have hpos := v3_s0_D_pos_of_norm hL hp0 hp1 hHlo hHhi
        have hLpos : 0 < v3L n := by linarith
        have hHpos : 0 < v3H (p n) := v3H_pos hp0 (by linarith)
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
        have hμp : 0 < v3Mu n (p n) (v3ACut n (p n)) :=
          lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos (by linarith))) hloc.2.1.1
        have hTpos : 0 < v3TwoLayerT n (p n) := by
          unfold v3TwoLayerT
          exact div_pos (mul_pos hn_pos (Real.exp_pos _)) (mul_pos hLpos (Real.rpow_pos_of_pos hHpos _))
        have hTa_mem : v3ACut n (p n) ∈ ({v3ACut n (p n) - 2, v3ACut n (p n) - 1, v3ACut n (p n)} : Finset ℕ) := by simp
        have hTap : 0 ≤ v3TProxy n (p n) (v3ACut n (p n)) :=
          le_trans (mul_pos (Real.exp_pos _) hTpos).le (hloc.2.2.2.2.1 (v3ACut n (p n)) hTa_mem).1
        unfold v3Sigma v3RhoProxy
        exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.log_nonneg (by linarith [div_nonneg hTap hμp.le]))) (by linarith [hpos.2.2.1])
      have h3 : 1 / ((j : ℝ) + 1) < ε := by
        have hjk : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
        have hk_gt : 1 / ε < (k : ℝ) := by
          dsimp only [k]; push_cast; linarith [Nat.le_ceil (1 / ε)]
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < ε * (k : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hk_gt
        nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith
    -- Common two-point colour `v3FullColor p n` works directly!
    have hR := v3Range_of_narrow hp_lo hp_hi
    have hdiff := v3_narrow_sigmaTot_sub_sigmaOne_zero hp_lo hp_hi
    refine ⟨S_2, v3FullColor p, tendsto_density_range_of_Icc hS2_dens, hσ_zero, ?_, ?_⟩
    · refine tendsto_inf_principal_of_strictMono fun φ hφ hφS => ?_
      have hσ_φ : Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (𝓝 0) :=
        hσ_zero.comp (tendsto_inf.mpr ⟨hφ.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hφS)⟩)
      -- On `c / log n` with `c > 2`, `2 H / L → 2 / c < 1`, so eventually `H ≤ L / 2`!
      have hHle : ∀ᶠ j in atTop, v3H (p (φ j)) ≤ v3L (φ j) / 2 := by
        filter_upwards [(hHlim.comp hφ.tendsto_atTop).eventually (Iio_mem_nhds (show 2 / c < 1 by rw [div_lt_one hc0]; linarith)),
          (hLtop.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with j hH hL
        dsimp only [Function.comp_apply] at hH hL
        have := (div_lt_one hL).mp hH; linarith
      have Q := hR.seq hφ.tendsto_atTop hHle
      have hσtot : Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j))) atTop (𝓝 0) := by
        simpa using hσ_φ.add (hdiff.2.comp hφ.tendsto_atTop)
      refine (v3_two_point_law Q hσtot V3Model.gnp).congr' ?_
      filter_upwards [hHle] with j hj
      have hcol : v3FullColor p (φ j) = Nat.floor (v3TLCenter (φ j) (p (φ j)) + 1 / 2) := by
        unfold v3FullColor; exact ite_eq_left hj
      simp only [v3Prob, hcol]
    · refine tendsto_inf_principal_of_strictMono fun φ hφ hφS => ?_
      have hσ_φ : Tendsto (fun j => v3Sigma (φ j) (p (φ j))) atTop (𝓝 0) :=
        hσ_zero.comp (tendsto_inf.mpr ⟨hφ.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hφS)⟩)
      have hHle : ∀ᶠ j in atTop, v3H (p (φ j)) ≤ v3L (φ j) / 2 := by
        filter_upwards [(hHlim.comp hφ.tendsto_atTop).eventually (Iio_mem_nhds (show 2 / c < 1 by rw [div_lt_one hc0]; linarith)),
          (hLtop.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with j hH hL
        dsimp only [Function.comp_apply] at hH hL
        have := (div_lt_one hL).mp hH; linarith
      have Q := hR.seq hφ.tendsto_atTop hHle
      have hσtot : Tendsto (fun j => v3TwoLayerSigma (φ j) (p (φ j))) atTop (𝓝 0) := by
        simpa using hσ_φ.add (hdiff.2.comp hφ.tendsto_atTop)
      refine (v3_two_point_law Q hσtot V3Model.gnm).congr' ?_
      filter_upwards [hHle] with j hj
      have hcol : v3FullColor p (φ j) = Nat.floor (v3TLCenter (φ j) (p (φ j)) + 1 / 2) := by
        unfold v3FullColor; exact ite_eq_left hj
      simp only [v3Prob, v3EdgeCount, hcol]
  · -- Part 3: Width exponent at fixed phase `0 < x < 1`
    intro x _ _ φ hφ hx
    have h1 := v3_log_sigmaOne_div_L_tendsto (p := p) (l := Filter.map φ atTop) hφ
      (hN.filter_mono hφ) (tendsto_map'_iff.mpr hx) (hHlim.mono_left hφ)
    have hrew : 2 - 2 * (2 / c) - x = 2 - 4 / c - x := by ring
    rw [hrew] at h1
    exact tendsto_map'_iff.mp h1
  · -- Part 4: Maximum exponent `1 / 2 - 1 / c` at `x = 1 - 2 / c` and attainment
    have h2c_lt1 : 2 / c < 1 := (div_lt_one hc0).mpr hc2
    have h2c_pos : 0 < 2 / c := by positivity
    have h1c_eq : 1 / c = (2 / c) / 2 := by ring
    have h4c_eq : 4 / c = 2 * (2 / c) := by ring
    refine ⟨fun x => by
        by_cases h : x ≤ 1 - 2 / c
        · exact (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans (by linarith)
        · exact (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans (by linarith),
      by linarith, by linarith, by rw [show 2 - 4 / c - (1 - 2 / c) = 1 - 2 / c by ring, min_self]; ring, ?_⟩
    obtain ⟨φ, hφ, hph⟩ := exists_phase_hitting_subseq hN hdec hstep
      (x := fun _ => 1 - 2 / c) (x₀ := 1 - 2 / c) (fun _ => ⟨by linarith, by linarith⟩) tendsto_const_nhds
    refine ⟨φ, hφ, hph, ?_⟩
    have h1 := v3_log_sigmaOne_div_L_tendsto (p := p) (l := Filter.map φ atTop) hφ.tendsto_atTop
      (hN.filter_mono hφ.tendsto_atTop) (tendsto_map'_iff.mpr hph) (hHlim.mono_left hφ.tendsto_atTop)
    have hrew : min (1 - 2 / c) (2 - 2 * (2 / c) - (1 - 2 / c)) / 2 = 1 / 2 - 1 / c := by
      rw [show 2 - 2 * (2 / c) - (1 - 2 / c) = 1 - 2 / c by ring, min_self]; ring
    rw [hrew] at h1
    exact tendsto_map'_iff.mp h1

end ChiGnpE2E
