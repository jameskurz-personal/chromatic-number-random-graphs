module

public import ChiGnpE2E.Theorem13Complete
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# 1D Fejér / Van der Corput Equidistribution & Exact Natural Densities (`FejerEquidistribution`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes Section 9.1 Seam #3 of Paper 13 by proving the full 1D **Fejér / Van der Corput
equidistribution theorem** via an elementary cycle-shift argument (zero Fourier analysis, zero
Weyl criterion) and applying it to `alpha0Seq c n`:

1. `fejer_equidistribution_asymp_antitone`: For any `f : ℕ → ℝ` whose forward differences
   `f (n + 1) - f n` are asymptotic to an eventually positive, eventually antitone sequence
   `g : ℕ → ℝ` with `g n → 0` and `n * g n → ∞`, the fractional parts `Int.fract (f n)` are
   equidistributed in `[0, 1)`: for every `0 ≤ a < b ≤ 1`, the open, half-open, and closed
   intervals `(a, b)`, `[a, b)`, and `[a, b]` all have **exact natural density `b - a`**.
2. `fejer_equidistribution_discrete`: Direct discrete Fejér theorem for `f : ℕ → ℝ` with
   `Δf > 0`, `Δf` eventually antitone, `Δf → 0`, and `n * Δf → ∞`.
3. `fejer_equidistribution_smooth`: Smooth `C¹` Fejér theorem for `f, f' : ℝ → ℝ` with
   `HasDerivAt f (f' x) x`, `f' > 0`, `f'` antitone on `[x₀, ∞)`, `f' → 0`, and `x * f'(x) → ∞`.
4. `alpha0Seq_fract_exact_density`: Exact natural density `v - u` of
   `{n : Int.fract (alpha0Seq c n) ∈ (u, v)}` (and `[u, v]`, `[u, v)`) for every `c > 0` and
   `0 ≤ u < v ≤ 1`, yielding exact natural densities `2 - 4 / c - δ` (bad phase) and
   `4 / c - 1 - δ` (good phase) for Theorem 1.6.
5. `main_thm_1_3_part4_exact_density_gnp`: Upgrades Theorem 1.3(4) in `G(n, c / ln n)` for
   `c ∈ (2, 4]` from lower density `≥ 2 - 4 / c - δ` to **exact natural density `2 - 4 / c - δ`**.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Elementary Cesàro and Cycle-Shift Helpers -/

/-- Cesàro mean of a sequence tending to `0`: if `g : ℕ → ℝ` satisfies `g n → 0` and `0 ≤ g n`
eventually, then `(∑ k ∈ Finset.Ico N₀ N, g k) / N → 0`. -/
private lemma tendsto_cesaro_ico_zero {g : ℕ → ℝ} (N₀ : ℕ)
    (hg_nn : ∀ n, N₀ ≤ n → 0 ≤ g n) (hg_zero : Tendsto g atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Ico N₀ N, g k) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hg_zero) (ε / 2) (by positivity)
  set K := max N₀ M
  set S₀ : ℝ := ∑ k ∈ Finset.Ico N₀ K, g k
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun k hk => hg_nn k (Finset.mem_Ico.mp hk).1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * S₀ / ε)
  refine ⟨max K (max N₁ 1), fun N hN => ?_⟩
  have hKN : K ≤ N := le_trans (le_max_left _ _) hN
  have hN₁N : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₀K : N₀ ≤ K := le_max_left _ _
  have hsplit : Finset.Ico N₀ N = Finset.Ico N₀ K ∪ Finset.Ico K N :=
    (Finset.Ico_union_Ico_eq_Ico hN₀K hKN).symm
  have hdisj : Disjoint (Finset.Ico N₀ K) (Finset.Ico K N) :=
    Finset.Ico_disjoint_Ico_consecutive N₀ K N
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico N₀ N, g k :=
    Finset.sum_nonneg fun k hk => hg_nn k (Finset.mem_Ico.mp hk).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsum_nn hN_pos.le)]
  rw [hsplit, Finset.sum_union hdisj, add_div]
  have htail : (∑ k ∈ Finset.Ico K N, g k) / (N : ℝ) ≤ ε / 2 := by
    have h1 : ∑ k ∈ Finset.Ico K N, g k ≤ ∑ _k ∈ Finset.Ico K N, (ε / 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkM : M ≤ k := le_trans (le_max_right _ _) (Finset.mem_Ico.mp hk).1
      have hd := hM k hkM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn k (le_trans hN₀K (Finset.mem_Ico.mp hk).1))] at hd
      exact hd.le
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have hcard_le : ((N - K : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N K
    rw [div_le_iff₀ hN_pos]
    nlinarith only [h1, hcard_le, hε]
  have hhead : S₀ / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have hN_gt : 2 * S₀ / ε < (N : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hN₁N)
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith only [hmul]
  dsimp only [S₀] at hhead
  linarith only [hhead, htail]

/-- Monotone telescope of forward differences. -/
private lemma sum_forward_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico a (a + (d + 1)) = Finset.Ico a (a + d) ∪ {a + d} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Ico a (a + d)) {a + d} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, ih (by omega)]
    have hadd : a + (d + 1) = a + d + 1 := by omega
    rw [hadd]; ring

/-- Antitone iteration helper: if `g (n + 1) ≤ g n` for all `n ≥ N₀`, then `g j ≤ g i` for
`N₀ ≤ i ≤ j`. -/
private lemma antitone_of_step {g : ℕ → ℝ} {N₀ : ℕ}
    (hanti : ∀ n, N₀ ≤ n → g (n + 1) ≤ g n) {i j : ℕ} (hi : N₀ ≤ i) (hij : i ≤ j) :
    g j ≤ g i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : g (i + d + 1) ≤ g (i + d) := hanti (i + d) (by omega)
    have h2 : g (i + d) ≤ g i := ih (by omega)
    have hadd : i + (d + 1) = i + d + 1 := by omega
    rw [hadd]; linarith

/-- Strict monotonicity of `f` on `[N₀, ∞)` when forward differences are positive. -/
private lemma strictMono_on_tail {f : ℕ → ℝ} {N₀ : ℕ}
    (hpos : ∀ n, N₀ ≤ n → 0 < f (n + 1) - f n) {i j : ℕ} (hi : N₀ ≤ i) (hij : i < j) :
    f i < f j := by
  have hsum := sum_forward_diff f hij.le
  have hne : (Finset.Ico i j).Nonempty := ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hij⟩⟩
  have hsum_pos : 0 < ∑ k ∈ Finset.Ico i j, (f (k + 1) - f k) :=
    Finset.sum_pos (fun k hk => hpos k (le_trans hi (Finset.mem_Ico.mp hk).1)) hne
  linarith

/-- Non-strict monotonicity of `f` on `[N₀, ∞)` when forward differences are positive. -/
private lemma mono_on_tail {f : ℕ → ℝ} {N₀ : ℕ}
    (hpos : ∀ n, N₀ ≤ n → 0 < f (n + 1) - f n) {i j : ℕ} (hi : N₀ ≤ i) (hij : i ≤ j) :
    f i ≤ f j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (strictMono_on_tail hpos hi hlt).le

/-! ### Part 2: General 1D Fejér / Van der Corput Equidistribution Theorem -/

set_option maxHeartbeats 1200000 in
/-- **1D Fejér / Van der Corput Equidistribution (Asymptotically Antitone Step):**
Suppose `f : ℕ → ℝ` and `g : ℕ → ℝ` satisfy:
- `g n > 0` eventually and `g (n + 1) ≤ g n` eventually;
- `g n → 0` and `n * g n → ∞` as `n → ∞`;
- `(f (n + 1) - f n) / g n → 1` as `n → ∞`.
Then for every `0 ≤ a < b ≤ 1`, the open interval `(a, b)`, half-open interval `[a, b)`, and
closed interval `[a, b]` all have **exact natural density `b - a`** under `n ↦ Int.fract (f n)`. -/
theorem fejer_equidistribution_asymp_antitone {f g : ℕ → ℝ}
    (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n)
    (hg_anti : ∀ᶠ n : ℕ in atTop, g (n + 1) ≤ g n)
    (hg_zero : Tendsto g atTop (nhds 0))
    (hg_inf : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop)
    (hf_asymp : Tendsto (fun n : ℕ => (f (n + 1) - f n) / g n) atTop (nhds 1))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) := by
  -- It suffices to prove the lower bound for the open interval `(a, b)` and the upper bound for
  -- the closed interval `[a, b]` for every `ε > 0`, since `open ⊆ half-open ⊆ closed`.
  have hmain : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop,
        b - a - ε ≤ (((Finset.Icc 1 N).filter
          (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ) / (N : ℝ) ∧
        (((Finset.Icc 1 N).filter
          (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ) / (N : ℝ)
          ≤ b - a + ε := by
    intro ε hε
    set η : ℝ := min (1 / 8 : ℝ) (ε / 16)
    have hη0 : 0 < η := by positivity
    have hη18 : η ≤ 1 / 8 := min_le_left _ _
    have hηε : η ≤ ε / 16 := min_le_right _ _
    have h1mη_pos : 0 < 1 - η := by linarith only [hη18]
    have h1pη_pos : 0 < 1 + η := by linarith only [hη0]
    have hstep_ev : ∀ᶠ n : ℕ in atTop,
        (1 - η) * g n ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (1 + η) * g n := by
      have hclose := (Metric.tendsto_atTop.mp hf_asymp) η hη0
      filter_upwards [hg_pos, Filter.eventually_atTop.mpr hclose] with n hgn hcl
      rw [Real.dist_eq, abs_lt] at hcl
      have h1 : 1 - η < (f (n + 1) - f n) / g n := by linarith only [hcl.1]
      have h2 : (f (n + 1) - f n) / g n < 1 + η := by linarith only [hcl.2]
      exact ⟨((lt_div_iff₀ hgn).mp h1).le, ((div_lt_iff₀ hgn).mp h2).le⟩
    have hg_sm : ∀ᶠ n : ℕ in atTop, (1 + η) * g n < min (1 / 4 : ℝ) ((b - a) / 4) := by
      have hδ : 0 < min (1 / 4 : ℝ) ((b - a) / 4) / (1 + η) := by
        have : 0 < min (1 / 4 : ℝ) ((b - a) / 4) := lt_min (by norm_num) (by linarith)
        exact div_pos this h1pη_pos
      have hcl := (Metric.tendsto_atTop.mp hg_zero) _ hδ
      filter_upwards [hg_pos, Filter.eventually_atTop.mpr hcl] with n hgn hlt
      rw [Real.dist_eq, sub_zero, abs_of_pos hgn] at hlt
      have := (lt_div_iff₀ h1pη_pos).mp hlt
      linarith only [this, mul_comm (g n) (1 + η)]
    have hg_n1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) * g n :=
      hg_inf.eventually_ge_atTop 1
    have hall : ∀ᶠ n : ℕ in atTop,
        0 < g n ∧ g (n + 1) ≤ g n ∧
        ((1 - η) * g n ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (1 + η) * g n) ∧
        (1 + η) * g n < min (1 / 4 : ℝ) ((b - a) / 4) ∧
        (1 : ℝ) ≤ (n : ℝ) * g n := by
      filter_upwards [hg_pos, hg_anti, hstep_ev, hg_sm, hg_n1] with n h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨N₀', hN₀'⟩ := Filter.eventually_atTop.mp hall
    set N₀ : ℕ := max N₀' 2
    have hN₀ : ∀ n, N₀ ≤ n →
        0 < g n ∧ g (n + 1) ≤ g n ∧
        ((1 - η) * g n ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ (1 + η) * g n) ∧
        (1 + η) * g n < min (1 / 4 : ℝ) ((b - a) / 4) ∧
        (1 : ℝ) ≤ (n : ℝ) * g n :=
      fun n hn => hN₀' n (le_trans (le_max_left _ _) hn)
    have hf_pos : ∀ n, N₀ ≤ n → 0 < f (n + 1) - f n := fun n hn =>
      lt_of_lt_of_le (mul_pos h1mη_pos (hN₀ n hn).1) (hN₀ n hn).2.2.1.1
    -- Prove `f n → ∞` using `f (2 * m) - f m ≥ ((1 - η) / 2) * (2 * m * g (2 * m)) → ∞`!
    have hf_top : Tendsto f atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      have hge := hg_inf.eventually_ge_atTop ((2 / (1 - η)) * (max 0 (B - f N₀) + 1))
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hge
      set m := max N₀ M₁
      refine ⟨2 * m, fun n hn => ?_⟩
      have hmN : N₀ ≤ m := le_max_left _ _
      have h2mM : M₁ ≤ 2 * m := by have := le_max_right N₀ M₁; omega
      have hstep_m : f (2 * m) - f m ≥ (m : ℝ) * ((1 - η) * g (2 * m)) := by
        rw [← sum_forward_diff f (by omega : m ≤ 2 * m)]
        calc ∑ i ∈ Finset.Ico m (2 * m), (f (i + 1) - f i)
            ≥ ∑ _i ∈ Finset.Ico m (2 * m), ((1 - η) * g (2 * m)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi1 : N₀ ≤ i := le_trans hmN (Finset.mem_Ico.mp hi).1
              have hi2 : i ≤ 2 * m := (Finset.mem_Ico.mp hi).2.le
              have hanti_i := antitone_of_step (fun k hk => (hN₀ k hk).2.1) hi1 hi2
              exact le_trans (mul_le_mul_of_nonneg_left hanti_i h1mη_pos.le) (hN₀ i hi1).2.2.1.1
          _ = (m : ℝ) * ((1 - η) * g (2 * m)) := by
              rw [Finset.sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul]
      have hbig : B - f N₀ ≤ (m : ℝ) * ((1 - η) * g (2 * m)) := by
        have h1 := hM₁ (2 * m) h2mM
        have h2 : (2 / (1 - η)) * (max 0 (B - f N₀) + 1) ≤ ((2 * m : ℕ) : ℝ) * g (2 * m) := h1
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 - η) / 2 by positivity)
        have hlhs : (1 - η) / 2 * (2 / (1 - η) * (max 0 (B - f N₀) + 1)) = max 0 (B - f N₀) + 1 := by
          field_simp [h1mη_pos.ne']
        have hrhs : (1 - η) / 2 * (((2 * m : ℕ) : ℝ) * g (2 * m)) = (m : ℝ) * ((1 - η) * g (2 * m)) := by
          push_cast; ring
        have hmax : B - f N₀ ≤ max 0 (B - f N₀) := le_max_right _ _
        linarith only [h3, hlhs, hrhs, hmax]
      have hfm : f N₀ ≤ f m := mono_on_tail hf_pos le_rfl hmN
      have hfn : f (2 * m) ≤ f n := mono_on_tail hf_pos (by omega) hn
      linarith only [hstep_m, hbig, hfm, hfn]
    -- Define the integer crossing times `L : ℤ → ℕ`: least `n ≥ N₀` with `(m : ℝ) ≤ f n`.
    set m₀ : ℤ := ⌈f N₀⌉
    have hex_L : ∀ m : ℤ, ∃ n : ℕ, N₀ ≤ n ∧ (m : ℝ) ≤ f n := fun m => by
      obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop_atTop.mp hf_top) (m : ℝ)
      exact ⟨max N₀ N₁, le_max_left _ _, hN₁ _ (le_max_right _ _)⟩
    let L : ℤ → ℕ := fun m => Nat.find (hex_L m)
    have hL_ge : ∀ m : ℤ, N₀ ≤ L m := fun m => (Nat.find_spec (hex_L m)).1
    have hL_fge : ∀ m : ℤ, (m : ℝ) ≤ f (L m) := fun m => (Nat.find_spec (hex_L m)).2
    have hL_min : ∀ m : ℤ, ∀ n : ℕ, N₀ ≤ n → (m : ℝ) ≤ f n → L m ≤ n := fun m n hn hfn =>
      Nat.find_min' (hex_L m) ⟨hn, hfn⟩
    have hL_gt_N₀ : ∀ m : ℤ, m₀ + 1 ≤ m → N₀ < L m := by
      intro m hm
      have h1 : f N₀ ≤ (m₀ : ℝ) := Int.le_ceil (f N₀)
      have h2 : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have hne : L m ≠ N₀ := by
        intro heq
        have := hL_fge m
        rw [heq] at this; linarith only [h1, h2, this]
      have := hL_ge m; omega
    have hL_pred_lt : ∀ m : ℤ, m₀ + 1 ≤ m → f (L m - 1) < (m : ℝ) := by
      intro m hm
      have hgt := hL_gt_N₀ m hm
      have hmin := Nat.find_min (hex_L m) (show L m - 1 < L m by omega)
      by_contra hge; push Not at hge
      exact hmin ⟨by omega, hge⟩
    have hL_flt : ∀ m : ℤ, m₀ + 1 ≤ m → f (L m) < (m : ℝ) + (1 + η) * g (L m - 1) := by
      intro m hm
      have hgt := hL_gt_N₀ m hm
      have hstep := (hN₀ (L m - 1) (by omega)).2.2.1.2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L m)] at hstep
      have hlt := hL_pred_lt m hm
      linarith only [hstep, hlt]
    have hL_strict : ∀ m : ℤ, m₀ + 1 ≤ m → L m < L (m + 1) := by
      intro m hm
      have hgt := hL_gt_N₀ m hm
      have h1 := hL_flt m hm
      have h2 : (1 + η) * g (L m - 1) < 1 / 4 :=
        lt_of_lt_of_le (hN₀ (L m - 1) (by omega)).2.2.2.1 (min_le_left _ _)
      have hlt : f (L m) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
      by_contra hle; push Not at hle
      have hmono := mono_on_tail hf_pos (hL_ge (m + 1)) hle
      linarith only [hmono, hL_fge (m + 1), hlt]
    have hL_mono : ∀ m₁ m₂ : ℤ, m₀ + 1 ≤ m₁ → m₁ ≤ m₂ → L m₁ ≤ L m₂ := by
      intro m₁ m₂ hm₁ h12
      obtain ⟨d, rfl⟩ := Int.exists_add_of_le h12
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := ih (by omega)
        have h2 := hL_strict (m₁ + (d : ℤ)) (by omega)
        have hadd : m₁ + ((d + 1 : ℕ) : ℤ) = m₁ + (d : ℤ) + 1 := by push_cast; ring
        rw [hadd]; omega
    -- Cycle length `c m = L (m + 1) - L m` and its exact reciprocal bounds!
    let c : ℤ → ℕ := fun m => L (m + 1) - L m
    have hc_ub : ∀ m : ℤ, m₀ + 1 ≤ m →
        ((c m : ℝ) - 1) * (1 - η) * g (L (m + 1) - 1) ≤ 1 := by
      intro m hm
      have hlt := hL_strict m hm
      have hpred_ge : L m ≤ L (m + 1) - 1 := by omega
      have hpred_N₀ : N₀ ≤ L (m + 1) - 1 := le_trans (hL_ge m) hpred_ge
      have hdiff_lt : f (L (m + 1) - 1) - f (L m) < 1 := by
        have h1 := hL_pred_lt (m + 1) (by omega)
        have h2 := hL_fge m
        push_cast at h1; linarith only [h1, h2]
      have hsum_ge : ((c m : ℝ) - 1) * (1 - η) * g (L (m + 1) - 1)
          ≤ f (L (m + 1) - 1) - f (L m) := by
        rw [← sum_forward_diff f hpred_ge]
        calc ∑ i ∈ Finset.Ico (L m) (L (m + 1) - 1), (f (i + 1) - f i)
            ≥ ∑ _i ∈ Finset.Ico (L m) (L (m + 1) - 1), ((1 - η) * g (L (m + 1) - 1)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiN : N₀ ≤ i := le_trans (hL_ge m) (Finset.mem_Ico.mp hi).1
              have hi_le : i ≤ L (m + 1) - 1 := (Finset.mem_Ico.mp hi).2.le
              have hanti := antitone_of_step (fun k hk => (hN₀ k hk).2.1) hiN hi_le
              exact le_trans (mul_le_mul_of_nonneg_left hanti h1mη_pos.le) (hN₀ i hiN).2.2.1.1
          _ = (((L (m + 1) - 1 - L m : ℕ) : ℝ)) * ((1 - η) * g (L (m + 1) - 1)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ = ((c m : ℝ) - 1) * (1 - η) * g (L (m + 1) - 1) := by
              have hsub : L (m + 1) - 1 - L m = c m - 1 := by dsimp only [c]; omega
              rw [hsub, Nat.cast_sub (show 1 ≤ c m by dsimp only [c]; omega)]; push_cast; ring
      linarith only [hsum_ge, hdiff_lt]
    have hc_lb : ∀ m : ℤ, m₀ + 1 ≤ m →
        1 ≤ ((c m : ℝ) + 1) * (1 + η) * g (L m - 1) := by
      intro m hm
      have hlt := hL_strict m hm
      have hgt := hL_gt_N₀ m hm
      have hdiff_ge : 1 - (1 + η) * g (L m - 1) ≤ f (L (m + 1)) - f (L m) := by
        have h1 := hL_fge (m + 1)
        have h2 := hL_flt m hm
        push_cast at h1; linarith only [h1, h2]
      have hsum_le : f (L (m + 1)) - f (L m) ≤ (c m : ℝ) * (1 + η) * g (L m - 1) := by
        rw [← sum_forward_diff f hlt.le]
        calc ∑ i ∈ Finset.Ico (L m) (L (m + 1)), (f (i + 1) - f i)
            ≤ ∑ _i ∈ Finset.Ico (L m) (L (m + 1)), ((1 + η) * g (L m - 1)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiN : N₀ ≤ i := le_trans (hL_ge m) (Finset.mem_Ico.mp hi).1
              have hi_ge : L m - 1 ≤ i := le_trans (Nat.sub_le _ _) (Finset.mem_Ico.mp hi).1
              have hanti := antitone_of_step (fun k hk => (hN₀ k hk).2.1) (by omega) hi_ge
              exact le_trans (hN₀ i hiN).2.2.1.2 (mul_le_mul_of_nonneg_left hanti h1pη_pos.le)
          _ = (c m : ℝ) * (1 + η) * g (L m - 1) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; dsimp only [c]; ring
      linarith only [hdiff_ge, hsum_le]
    -- Exact `Int.fract` identity on cycle `m`:
    have hfract_cycle : ∀ m : ℤ, m₀ + 1 ≤ m → ∀ n ∈ Finset.Ico (L m) (L (m + 1)),
        Int.fract (f n) = f n - (m : ℝ) := by
      intro m hm n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn1, hn2⟩
      have hge : (m : ℝ) ≤ f n := le_trans (hL_fge m) (mono_on_tail hf_pos (hL_ge m) hn1)
      have hlt : f n < (m : ℝ) + 1 := by
        have h1 : n ≤ L (m + 1) - 1 := by omega
        have h2 := mono_on_tail hf_pos (le_trans (hL_ge m) hn1) h1
        have h3 := hL_pred_lt (m + 1) (by omega)
        push_cast at h3; linarith only [h2, h3]
      have hfl : ⌊f n⌋ = m := Int.floor_eq_iff.mpr ⟨hge, hlt⟩
      rw [Int.fract, hfl]
    -- Cycle open-interval lower bound: `h_open m ≥ ((1 - η) / (1 + η)) * (b - a) * c (m - 1) - 2`!
    have hcycle_open_lb : ∀ m : ℤ, m₀ + 2 ≤ m →
        ((1 - η) / (1 + η)) * (b - a) * (c (m - 1) : ℝ) - 2
          ≤ (((Finset.Ico (L m) (L (m + 1))).filter
              (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ) := by
      intro m hm
      have hgt := hL_gt_N₀ m (by omega)
      have hlt := hL_strict m (by omega)
      have hg_pos_m : 0 < g (L m - 1) := (hN₀ (L m - 1) (by omega)).1
      -- Existence of first `n₁ ≥ L m` with `m + a < f n₁` and first `n₂ ≥ L m` with `m + b ≤ f n₂`:
      have hex1 : ∃ n : ℕ, L m ≤ n ∧ (m : ℝ) + a < f n := by
        refine ⟨L (m + 1), hlt.le, ?_⟩
        have h1 := hL_fge (m + 1); push_cast at h1; linarith only [h1, hab, hb1]
      have hex2 : ∃ n : ℕ, L m ≤ n ∧ (m : ℝ) + b ≤ f n := by
        refine ⟨L (m + 1), hlt.le, ?_⟩
        have h1 := hL_fge (m + 1); push_cast at h1; linarith only [h1, hb1]
      set n₁ := Nat.find hex1
      set n₂ := Nat.find hex2
      have hn₁_ge : L m ≤ n₁ := (Nat.find_spec hex1).1
      have hn₁_gt : (m : ℝ) + a < f n₁ := (Nat.find_spec hex1).2
      have hn₂_ge : L m ≤ n₂ := (Nat.find_spec hex2).1
      have hn₂_ge_b : (m : ℝ) + b ≤ f n₂ := (Nat.find_spec hex2).2
      have hn₂_le : n₂ ≤ L (m + 1) := Nat.find_min' hex2 ⟨hlt.le, by
        have h1 := hL_fge (m + 1); push_cast at h1; linarith only [h1, hb1]⟩
      have hn₁_le_n₂ : n₁ ≤ n₂ := Nat.find_min' hex1 ⟨hn₂_ge, by linarith only [hn₂_ge_b, hab]⟩
      -- Every `n ∈ Ico n₁ n₂` belongs to the filtered open set!
      have hsub : Finset.Ico n₁ n₂ ⊆ (Finset.Ico (L m) (L (m + 1))).filter
          (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b) := by
        intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
        have hmem : n ∈ Finset.Ico (L m) (L (m + 1)) := Finset.mem_Ico.mpr ⟨le_trans hn₁_ge h1, lt_of_lt_of_le h2 hn₂_le⟩
        refine Finset.mem_filter.mpr ⟨hmem, ?_, ?_⟩
        · rw [hfract_cycle m (by omega) n hmem]
          have hmono := mono_on_tail hf_pos (le_trans (hL_ge m) hn₁_ge) h1
          linarith only [hn₁_gt, hmono]
        · rw [hfract_cycle m (by omega) n hmem]
          have hmin := Nat.find_min hex2 h2
          by_contra hge; push Not at hge
          exact hmin ⟨le_trans hn₁_ge h1, by linarith only [hge]⟩
      have hcard_ge : ((n₂ - n₁ : ℕ) : ℝ)
          ≤ (((Finset.Ico (L m) (L (m + 1))).filter
              (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ) := by
        have hnat := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hnat
        exact_mod_cast hnat
      -- Upper bound `f n₁ ≤ m + a + (1 + η) * g (L m - 1)`:
      have hfn₁_ub : f n₁ ≤ (m : ℝ) + a + (1 + η) * g (L m - 1) := by
        by_cases heq : n₁ = L m
        · rw [heq]; linarith only [hL_flt m (by omega), ha0]
        · have hgt1 : L m < n₁ := lt_of_le_of_ne hn₁_ge (Ne.symm heq)
          have hmin := Nat.find_min hex1 (show n₁ - 1 < n₁ by omega)
          have hpred_le : f (n₁ - 1) ≤ (m : ℝ) + a := by
            by_contra hlt'; push Not at hlt'; exact hmin ⟨by omega, hlt'⟩
          have hstep := (hN₀ (n₁ - 1) (by have := hL_ge m; omega)).2.2.1.2
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n₁)] at hstep
          have hanti := antitone_of_step (fun k hk => (hN₀ k hk).2.1) (by omega) (show L m - 1 ≤ n₁ - 1 by omega)
          have hmul := mul_le_mul_of_nonneg_left hanti h1pη_pos.le
          linarith only [hpred_le, hstep, hmul]
      -- Upper bound `f n₂ - f n₁ ≤ (n₂ - n₁) * (1 + η) * g (L m - 1)`:
      have hdiff_le : f n₂ - f n₁ ≤ ((n₂ - n₁ : ℕ) : ℝ) * ((1 + η) * g (L m - 1)) := by
        rw [← sum_forward_diff f hn₁_le_n₂]
        calc ∑ i ∈ Finset.Ico n₁ n₂, (f (i + 1) - f i)
            ≤ ∑ _i ∈ Finset.Ico n₁ n₂, ((1 + η) * g (L m - 1)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiN : N₀ ≤ i := le_trans (hL_ge m) (le_trans hn₁_ge (Finset.mem_Ico.mp hi).1)
              have hanti := antitone_of_step (fun k hk => (hN₀ k hk).2.1) (by omega)
                (show L m - 1 ≤ i by have := (Finset.mem_Ico.mp hi).1; omega)
              exact le_trans (hN₀ i hiN).2.2.1.2 (mul_le_mul_of_nonneg_left hanti h1pη_pos.le)
          _ = ((n₂ - n₁ : ℕ) : ℝ) * ((1 + η) * g (L m - 1)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hkey : b - a ≤ (((n₂ - n₁ : ℕ) : ℝ) + 1) * ((1 + η) * g (L m - 1)) := by
        linarith only [hn₂_ge_b, hfn₁_ub, hdiff_le]
      -- Combine with `hc_ub (m - 1)`:
      have hcub := hc_ub (m - 1) (by omega)
      rw [sub_add_cancel] at hcub
      have hdiv1 : (b - a) / ((1 + η) * g (L m - 1)) ≤ ((n₂ - n₁ : ℕ) : ℝ) + 1 :=
        (div_le_iff₀ (mul_pos h1pη_pos hg_pos_m)).mpr hkey
      have hdiv2 : ((c (m - 1) : ℝ) - 1) * (1 - η) ≤ 1 / g (L m - 1) :=
        (le_div_iff₀ hg_pos_m).mpr hcub
      have hcomb : ((1 - η) / (1 + η)) * (b - a) * ((c (m - 1) : ℝ) - 1)
          ≤ (b - a) / ((1 + η) * g (L m - 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hdiv2 (show 0 ≤ (b - a) / (1 + η) by positivity)
        have hlhs : (b - a) / (1 + η) * (((c (m - 1) : ℝ) - 1) * (1 - η))
            = ((1 - η) / (1 + η)) * (b - a) * ((c (m - 1) : ℝ) - 1) := by ring
        have hrhs : (b - a) / (1 + η) * (1 / g (L m - 1)) = (b - a) / ((1 + η) * g (L m - 1)) := by
          field_simp [h1pη_pos.ne', hg_pos_m.ne']
        linarith only [hmul, hlhs, hrhs]
      have hcoef_le1 : ((1 - η) / (1 + η)) * (b - a) ≤ 1 := by
        have h1 : (1 - η) / (1 + η) ≤ 1 := (div_le_one h1pη_pos).mpr (by linarith only [hη0])
        nlinarith only [h1, ha0, hab, hb1]
      linarith only [hcard_ge, hdiv1, hcomb, hcoef_le1]
    -- Cycle closed-interval upper bound: `h_closed m ≤ ((1 + η) / (1 - η)) * (b - a) * c (m + 1) + 3`!
    have hcycle_closed_ub : ∀ m : ℤ, m₀ + 1 ≤ m →
        (((Finset.Ico (L m) (L (m + 1))).filter
            (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ)
          ≤ ((1 + η) / (1 - η)) * (b - a) * (c (m + 1) : ℝ) + 3 := by
      intro m hm
      set S := (Finset.Ico (L m) (L (m + 1))).filter
        (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)
      by_cases hS2 : S.card ≤ 1
      · have hS_le1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS2
        have hnn : 0 ≤ ((1 + η) / (1 - η)) * (b - a) * (c (m + 1) : ℝ) := by positivity
        linarith only [hS_le1, hnn]
      · push Not at hS2
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        set n₁ := S.min' hne
        set n₂ := S.max' hne
        have hn₁_mem : n₁ ∈ S := Finset.min'_mem S hne
        have hn₂_mem : n₂ ∈ S := Finset.max'_mem S hne
        have hn₁_le_n₂ : n₁ ≤ n₂ := Finset.min'_le S n₂ hn₂_mem
        have hsub : S ⊆ Finset.Icc n₁ n₂ := fun x hx =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
        have hcard_le : (S.card : ℝ) - 1 ≤ ((n₂ - n₁ : ℕ) : ℝ) := by
          have hnat := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hnat
          have h1 : S.card - 1 ≤ n₂ - n₁ := by omega
          have hR : ((S.card - 1 : ℕ) : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_sub (by omega : 1 ≤ S.card)] at hR; push_cast at hR; exact hR
        have h1_mem := Finset.mem_filter.mp hn₁_mem
        have h2_mem := Finset.mem_filter.mp hn₂_mem
        have hfn₁_ge : (m : ℝ) + a ≤ f n₁ := by
          have := h1_mem.2.1; rw [hfract_cycle m hm n₁ h1_mem.1] at this; linarith only [this]
        have hfn₂_le : f n₂ ≤ (m : ℝ) + b := by
          have := h2_mem.2.2; rw [hfract_cycle m hm n₂ h2_mem.1] at this; linarith only [this]
        have hdiff_le : f n₂ - f n₁ ≤ b - a := by linarith only [hfn₁_ge, hfn₂_le]
        have hpred_N₀ : N₀ ≤ L (m + 1) - 1 := by
          have := hL_strict m hm; have := hL_ge m; omega
        have hg_pos_m1 : 0 < g (L (m + 1) - 1) := (hN₀ (L (m + 1) - 1) hpred_N₀).1
        have hdiff_ge : ((n₂ - n₁ : ℕ) : ℝ) * ((1 - η) * g (L (m + 1) - 1)) ≤ f n₂ - f n₁ := by
          rw [← sum_forward_diff f hn₁_le_n₂]
          calc ∑ i ∈ Finset.Ico n₁ n₂, (f (i + 1) - f i)
              ≥ ∑ _i ∈ Finset.Ico n₁ n₂, ((1 - η) * g (L (m + 1) - 1)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hiN : N₀ ≤ i := le_trans (hL_ge m) (le_trans (Finset.mem_Ico.mp h1_mem.1).1 (Finset.mem_Ico.mp hi).1)
                have hi_le : i ≤ L (m + 1) - 1 := by
                  have h1 := (Finset.mem_Ico.mp hi).2
                  have h2 := (Finset.mem_Ico.mp h2_mem.1).2
                  omega
                have hanti := antitone_of_step (fun k hk => (hN₀ k hk).2.1) hiN hi_le
                exact le_trans (mul_le_mul_of_nonneg_left hanti h1mη_pos.le) (hN₀ i hiN).2.2.1.1
            _ = ((n₂ - n₁ : ℕ) : ℝ) * ((1 - η) * g (L (m + 1) - 1)) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hkey : ((n₂ - n₁ : ℕ) : ℝ) ≤ (b - a) / ((1 - η) * g (L (m + 1) - 1)) :=
          (le_div_iff₀ (mul_pos h1mη_pos hg_pos_m1)).mpr (le_trans hdiff_ge hdiff_le)
        have hclb := hc_lb (m + 1) (by omega)
        have hinv : 1 / g (L (m + 1) - 1) ≤ ((c (m + 1) : ℝ) + 1) * (1 + η) :=
          (div_le_iff₀ hg_pos_m1).mpr (by linarith only [hclb])
        have hcomb : (b - a) / ((1 - η) * g (L (m + 1) - 1))
            ≤ ((1 + η) / (1 - η)) * (b - a) * ((c (m + 1) : ℝ) + 1) := by
          have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ (b - a) / (1 - η) by positivity)
          have hlhs : (b - a) / (1 - η) * (1 / g (L (m + 1) - 1))
              = (b - a) / ((1 - η) * g (L (m + 1) - 1)) := by
            field_simp [h1mη_pos.ne', hg_pos_m1.ne']
          have hrhs : (b - a) / (1 - η) * (((c (m + 1) : ℝ) + 1) * (1 + η))
              = ((1 + η) / (1 - η)) * (b - a) * ((c (m + 1) : ℝ) + 1) := by ring
          linarith only [hmul, hlhs, hrhs]
        have hcoef_le2 : ((1 + η) / (1 - η)) * (b - a) ≤ 2 := by
          have h1 : (1 + η) / (1 - η) ≤ 2 := (div_le_iff₀ h1mη_pos).mpr (by linarith only [hη18])
          nlinarith only [h1, ha0, hab, hb1]
        linarith only [hcard_le, hkey, hcomb, hcoef_le2]
    -- Now assemble for all sufficiently large `N`!
    set M₀ : ℤ := m₀ + 2
    have hcesaro := tendsto_cesaro_ico_zero N₀ (fun n hn => (hN₀ n hn).1.le) hg_zero
    have hces_sm : ∀ᶠ N : ℕ in atTop,
        (∑ k ∈ Finset.Ico N₀ N, g k) / (N : ℝ) ≤ ε / 64 :=
      hcesaro.eventually (Iic_mem_nhds (by positivity))
    have hinv_ng : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) * g N) ≤ ε / 64 :=
      (tendsto_const_nhds.div_atTop hg_inf).eventually (Iic_mem_nhds (by positivity))
    have hL₀_sm : ∀ᶠ N : ℕ in atTop, ((L (M₀ + 1) : ℝ) + 10) / (N : ℝ) ≤ ε / 64 :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds (by positivity))
    have hf_big : ∀ᶠ N : ℕ in atTop, (M₀ : ℝ) + 5 ≤ f N :=
      hf_top.eventually_ge_atTop ((M₀ : ℝ) + 5)
    filter_upwards [Filter.eventually_ge_atTop (max N₀ (L (M₀ + 2) + 1)),
      hces_sm, hinv_ng, hL₀_sm, hf_big] with N hN hces hing hL0 hfN
    have hN_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_L : L (M₀ + 2) + 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by have : 2 ≤ N := le_trans (le_max_right _ _) hN_N₀; positivity
    have hgN_pos : 0 < g N := (hN₀ N hN_N₀).1
    -- Let `M₁ := ⌊f N⌋`! Then `M₀ + 2 ≤ M₁` and `L M₁ ≤ N < L (M₁ + 1)`.
    set M₁ : ℤ := ⌊f N⌋
    have hM₁_ge : M₀ + 4 ≤ M₁ := by
      have : ((M₀ + 4 : ℤ) : ℝ) ≤ f N := by push_cast; linarith only [hfN]
      exact Int.le_floor.mpr this
    have hLM₁_le : L M₁ ≤ N := hL_min M₁ N hN_N₀ (Int.floor_le (f N))
    have hN_lt_LM₁1 : N < L (M₁ + 1) := by
      by_contra hle; push Not at hle
      have h1 := le_trans (hL_fge (M₁ + 1)) (mono_on_tail hf_pos (hL_ge (M₁ + 1)) hle)
      have h2 := Int.lt_floor_add_one (f N)
      push_cast at h1; linarith only [h1, h2]
    -- Bound tail `N - L (M₁ - 1) ≤ 3 / ((1 - η) * g N)`!
    have htail_N : ((N - L (M₁ - 1) : ℕ) : ℝ) ≤ 3 / ((1 - η) * g N) := by
      have hle : L (M₁ - 1) ≤ N := le_trans (hL_mono (M₁ - 1) M₁ (by omega) (by omega)) hLM₁_le
      have hdiff_lt : f N - f (L (M₁ - 1)) < 3 := by
        have h1 := Int.lt_floor_add_one (f N)
        have h2 := hL_fge (M₁ - 1)
        push_cast at h2; linarith only [h1, h2]
      have hsum_ge : ((N - L (M₁ - 1) : ℕ) : ℝ) * ((1 - η) * g N) ≤ f N - f (L (M₁ - 1)) := by
        rw [← sum_forward_diff f hle]
        calc ∑ i ∈ Finset.Ico (L (M₁ - 1)) N, (f (i + 1) - f i)
            ≥ ∑ _i ∈ Finset.Ico (L (M₁ - 1)) N, ((1 - η) * g N) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiN : N₀ ≤ i := le_trans (hL_ge (M₁ - 1)) (Finset.mem_Ico.mp hi).1
              have hi_le : i ≤ N := (Finset.mem_Ico.mp hi).2.le
              have hanti := antitone_of_step (fun k hk => (hN₀ k hk).2.1) hiN hi_le
              exact le_trans (mul_le_mul_of_nonneg_left hanti h1mη_pos.le) (hN₀ i hiN).2.2.1.1
          _ = ((N - L (M₁ - 1) : ℕ) : ℝ) * ((1 - η) * g N) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact (le_div_iff₀ (mul_pos h1mη_pos hgN_pos)).mpr (by linarith only [hsum_ge, hdiff_lt])
    -- Bound number of cycles `M₁ - M₀ ≤ (1 + η) * ∑_{k ∈ Ico N₀ N} g k + 2`!
    have hcyc_cnt : ((M₁ - M₀ : ℤ) : ℝ) ≤ (1 + η) * (∑ k ∈ Finset.Ico N₀ N, g k) + 2 := by
      have h1 : ((M₁ - M₀ : ℤ) : ℝ) ≤ f N - f N₀ + 1 := by
        have ha := Int.floor_le (f N)
        have hb : f N₀ ≤ (m₀ : ℝ) := Int.le_ceil (f N₀)
        have hc : (m₀ : ℝ) + 2 = (M₀ : ℝ) := by dsimp only [M₀]; push_cast; ring
        push_cast; linarith only [ha, hb, hc]
      have h2 : f N - f N₀ ≤ (1 + η) * ∑ k ∈ Finset.Ico N₀ N, g k := by
        rw [← sum_forward_diff f hN_N₀, Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => (hN₀ k (Finset.mem_Ico.mp hk).1).2.2.1.2
      linarith only [h1, h2]
    -- Helper: sum of `c (M₀ + j)` over `j ∈ range K` telescopes to `L (M₀ + K) - L M₀`!
    have htele_c : ∀ (base : ℤ) (K : ℕ), m₀ + 1 ≤ base →
        ∑ j ∈ Finset.range K, (c (base + (j : ℤ)) : ℝ) = (L (base + (K : ℤ)) : ℝ) - (L base : ℝ) := by
      intro base K hbase
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have hlt := hL_strict (base + (K : ℤ)) (by omega)
        have hadd : base + ((K + 1 : ℕ) : ℤ) = base + (K : ℤ) + 1 := by push_cast; ring
        rw [hadd]; dsimp only [c]
        rw [Nat.cast_sub hlt.le]; ring
    -- Error pieces divided by `N`:
    have herr_tail : (3 / ((1 - η) * g N)) / (N : ℝ) ≤ ε / 16 := by
      have h1 : (3 / ((1 - η) * g N)) / (N : ℝ) = (3 / (1 - η)) * (1 / ((N : ℝ) * g N)) := by
        field_simp [h1mη_pos.ne', hgN_pos.ne', hN_pos.ne']
      rw [h1]
      have h3 : 3 / (1 - η) ≤ 4 := (div_le_iff₀ h1mη_pos).mpr (by linarith only [hη18])
      have hmul := mul_le_mul h3 hing (by positivity) (by norm_num)
      linarith only [hmul]
    have herr_cyc : ((M₁ - M₀ : ℤ) : ℝ) / (N : ℝ) ≤ ε / 16 := by
      have h1 := div_le_div_of_nonneg_right hcyc_cnt hN_pos.le
      rw [add_div, mul_div_assoc] at h1
      have h2 : (1 + η) * ((∑ k ∈ Finset.Ico N₀ N, g k) / (N : ℝ)) ≤ 2 * (ε / 64) :=
        mul_le_mul (by linarith only [hη18]) hces (div_nonneg (Finset.sum_nonneg fun k hk => (hN₀ k (Finset.mem_Ico.mp hk).1).1.le) hN_pos.le) (by norm_num)
      have h3 : (2 : ℝ) / (N : ℝ) ≤ ((L (M₀ + 1) : ℝ) + 10) / (N : ℝ) := by
        have hnn : (0 : ℝ) ≤ (L (M₀ + 1) : ℝ) := Nat.cast_nonneg _
        exact div_le_div_of_nonneg_right (by linarith only [hnn]) hN_pos.le
      linarith only [h1, h2, h3, hL0, hε]
    constructor
    · -- **LOWER BOUND** for the open interval `(a, b)`:
      set K_cnt : ℕ := Int.toNat (M₁ - M₀ - 1)
      have hK_eq : (K_cnt : ℤ) = M₁ - M₀ - 1 := Int.toNat_of_nonneg (by omega)
      have hK_pos : 1 ≤ K_cnt := by omega
      let cycHit : ℕ → Finset ℕ := fun j =>
        (Finset.Ico (L (M₀ + 1 + (j : ℤ))) (L (M₀ + 1 + (j : ℤ) + 1))).filter
          (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)
      have hsub_all : ∀ j ∈ Finset.range K_cnt,
          cycHit j ⊆ (Finset.Icc 1 N).filter
            (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b) := by
        intro j hj n hn
        have hj_lt : j < K_cnt := Finset.mem_range.mp hj
        rcases Finset.mem_filter.mp hn with ⟨hIco, hfr⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hn1, hn2⟩
        have h1 : 1 ≤ n := by have := hL_ge (M₀ + 1 + (j : ℤ)); have : 2 ≤ N₀ := le_max_right _ _; omega
        have h2 : L (M₀ + 1 + (j : ℤ) + 1) ≤ L M₁ := hL_mono _ _ (by omega) (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hfr⟩
      have hdisj_cyc : Set.PairwiseDisjoint (Finset.range K_cnt : Set ℕ) cycHit := by
        intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
        rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1 with ⟨a1, b1⟩
        rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1 with ⟨a2, b2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hL_mono (M₀ + 1 + (j₁ : ℤ) + 1) (M₀ + 1 + (j₂ : ℤ)) (by omega) (by omega); omega
        · have := hL_mono (M₀ + 1 + (j₂ : ℤ) + 1) (M₀ + 1 + (j₁ : ℤ)) (by omega) (by omega); omega
      have hcard_ge : ∑ j ∈ Finset.range K_cnt, ((cycHit j).card : ℝ)
          ≤ (((Finset.Icc 1 N).filter
              (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ) := by
        have hnat : ∑ j ∈ Finset.range K_cnt, (cycHit j).card
            ≤ ((Finset.Icc 1 N).filter (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card := by
          rw [← Finset.card_biUnion hdisj_cyc]
          exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub_all)
        exact_mod_cast hnat
      have hsum_lb : ((1 - η) / (1 + η)) * (b - a) * ((L (M₁ - 1) : ℝ) - (L M₀ : ℝ)) - 2 * (K_cnt : ℝ)
          ≤ ∑ j ∈ Finset.range K_cnt, ((cycHit j).card : ℝ) := by
        have h1 : ∑ j ∈ Finset.range K_cnt, (((1 - η) / (1 + η)) * (b - a) * (c (M₀ + (j : ℤ)) : ℝ) - 2)
            ≤ ∑ j ∈ Finset.range K_cnt, ((cycHit j).card : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := hcycle_open_lb (M₀ + 1 + (j : ℤ)) (by omega)
          have hsub1 : M₀ + 1 + (j : ℤ) - 1 = M₀ + (j : ℤ) := by ring
          rw [hsub1] at h; exact h
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, htele_c M₀ K_cnt (by omega)] at h1
        have hadd : M₀ + (K_cnt : ℤ) = M₁ - 1 := by omega
        rw [hadd] at h1
        linarith only [h1]
      have hLM1_ge : (N : ℝ) - 3 / ((1 - η) * g N) ≤ (L (M₁ - 1) : ℝ) := by
        have hle : L (M₁ - 1) ≤ N := le_trans (hL_mono (M₁ - 1) M₁ (by omega) (by omega)) hLM₁_le
        have hcast : ((N - L (M₁ - 1) : ℕ) : ℝ) = (N : ℝ) - (L (M₁ - 1) : ℝ) := Nat.cast_sub hle
        linarith only [htail_N, hcast]
      have hdiv := div_le_div_of_nonneg_right (le_trans hsum_lb hcard_ge) hN_pos.le
      have hLM₀_le : (L M₀ : ℝ) ≤ (L (M₀ + 1) : ℝ) + 10 := by
        have := hL_mono M₀ (M₀ + 1) (by omega) (by omega)
        have hR : (L M₀ : ℝ) ≤ (L (M₀ + 1) : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hK_le : (K_cnt : ℝ) ≤ ((M₁ - M₀ : ℤ) : ℝ) := by
        have hR : (K_cnt : ℝ) = ((M₁ - M₀ - 1 : ℤ) : ℝ) := by exact_mod_cast hK_eq
        push_cast at hR ⊢; linarith only [hR]
      have hcoef_lb : b - a - 4 * η ≤ ((1 - η) / (1 + η)) * (b - a) := by
        have h1 : 1 - 2 * η ≤ (1 - η) / (1 + η) := (le_div_iff₀ h1pη_pos).mpr (by nlinarith only [hη0, hη18])
        have h2 : b - a ≤ 1 := by linarith only [ha0, hb1]
        nlinarith only [h1, h2, hab, hη0]
      have hcoef_le1 : ((1 - η) / (1 + η)) * (b - a) ≤ 1 := by
        have h1 : (1 - η) / (1 + η) ≤ 1 := (div_le_one h1pη_pos).mpr (by linarith only [hη0])
        nlinarith only [h1, ha0, hab, hb1]
      have hfrac_lb : 1 - ε / 16 - ε / 64 ≤ ((L (M₁ - 1) : ℝ) - (L M₀ : ℝ)) / (N : ℝ) := by
        have h1 : ((N : ℝ) - 3 / ((1 - η) * g N) - ((L (M₀ + 1) : ℝ) + 10)) / (N : ℝ)
            ≤ ((L (M₁ - 1) : ℝ) - (L M₀ : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hLM1_ge, hLM₀_le]) hN_pos.le
        rw [sub_div, sub_div, div_self hN_pos.ne'] at h1
        linarith only [h1, herr_tail, hL0]
      have h1 : (((1 - η) / (1 + η)) * (b - a) * ((L (M₁ - 1) : ℝ) - (L M₀ : ℝ)) - 2 * (K_cnt : ℝ)) / (N : ℝ)
          = ((1 - η) / (1 + η)) * (b - a) * (((L (M₁ - 1) : ℝ) - (L M₀ : ℝ)) / (N : ℝ))
            - 2 * ((K_cnt : ℝ) / (N : ℝ)) := by ring
      rw [h1] at hdiv
      have h2 : 2 * ((K_cnt : ℝ) / (N : ℝ)) ≤ ε / 8 := by
        have := div_le_div_of_nonneg_right hK_le hN_pos.le
        linarith only [this, herr_cyc]
      have h3 : ((1 - η) / (1 + η)) * (b - a) * (1 - ε / 16 - ε / 64)
          ≤ ((1 - η) / (1 + η)) * (b - a) * (((L (M₁ - 1) : ℝ) - (L M₀ : ℝ)) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hfrac_lb (by positivity)
      have h4 : (b - a - 4 * η) - (ε / 16 + ε / 64)
          ≤ ((1 - η) / (1 + η)) * (b - a) * (1 - ε / 16 - ε / 64) := by
        nlinarith only [hcoef_lb, hcoef_le1, hε, show (0 : ℝ) ≤ ((1 - η) / (1 + η)) * (b - a) by positivity]
      have hsub_eps : b - a - ε ≤ (b - a - 4 * η) - (ε / 16 + ε / 64) - ε / 8 := by
        linarith only [hηε, hε]
      linarith only [hdiv, h2, h3, h4, hsub_eps]
    · -- **UPPER BOUND** for the closed interval `[a, b]`:
      set K_cnt : ℕ := Int.toNat (M₁ - M₀ - 1)
      have hK_eq : (K_cnt : ℤ) = M₁ - M₀ - 1 := Int.toNat_of_nonneg (by omega)
      let cycClosed : ℕ → Finset ℕ := fun j =>
        (Finset.Ico (L (M₀ + (j : ℤ))) (L (M₀ + (j : ℤ) + 1))).filter
          (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)
      -- Cover `Icc 1 N` by `Ico 1 (L M₀)`, `⋃_{j < K_cnt} Ico (L (M₀+j)) (L (M₀+j+1))`, and `Icc (L (M₁ - 1)) N`!
      have hcover : (Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)
          ⊆ Finset.Ico 1 (L M₀)
            ∪ ((Finset.range K_cnt).biUnion cycClosed ∪ Finset.Icc (L (M₁ - 1)) N) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hIcc, hfr⟩
        rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnN⟩
        by_cases hlow : n < L M₀
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hn1, hlow⟩)
        · push Not at hlow
          by_cases hhigh : L (M₁ - 1) ≤ n
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hhigh, hnN⟩))
          · push Not at hhigh
            -- Then `L M₀ ≤ n < L (M₁ - 1)`, so `⌊f n⌋ ∈ [M₀, M₁ - 2]`!
            have hnN₀ : N₀ ≤ n := le_trans (hL_ge M₀) hlow
            set m : ℤ := ⌊f n⌋
            have hm_ge : M₀ ≤ m := Int.le_floor.mpr (le_trans (hL_fge M₀) (mono_on_tail hf_pos (hL_ge M₀) hlow))
            have hm_lt : m < M₁ - 1 := by
              by_contra hge; push Not at hge
              have h1 : ((M₁ - 1 : ℤ) : ℝ) ≤ f n := le_trans (by exact_mod_cast hge) (Int.floor_le (f n))
              have h2 := hL_min (M₁ - 1) n hnN₀ h1
              omega
            set j : ℕ := Int.toNat (m - M₀)
            have hj_eq : M₀ + (j : ℤ) = m := by
              have : (j : ℤ) = m - M₀ := Int.toNat_of_nonneg (by omega)
              omega
            have hj_lt : j < K_cnt := by omega
            have hn_ge_Lm : L m ≤ n := hL_min m n hnN₀ (Int.floor_le (f n))
            have hn_lt_Lm1 : n < L (m + 1) := by
              by_contra hge; push Not at hge
              have h1 := le_trans (hL_fge (m + 1)) (mono_on_tail hf_pos (hL_ge (m + 1)) hge)
              have h2 := Int.lt_floor_add_one (f n)
              push_cast at h1; linarith only [h1, h2]
            refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩))
            dsimp only [cycClosed]; rw [hj_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn_ge_Lm, hn_lt_Lm1⟩, hfr⟩
      have hcard_le_nat :
          ((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card
            ≤ (Finset.Ico 1 (L M₀)).card
              + (∑ j ∈ Finset.range K_cnt, (cycClosed j).card)
              + (Finset.Icc (L (M₁ - 1)) N).card := by
        calc ((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card
            ≤ (Finset.Ico 1 (L M₀)
                ∪ ((Finset.range K_cnt).biUnion cycClosed ∪ Finset.Icc (L (M₁ - 1)) N)).card :=
              Finset.card_le_card hcover
          _ ≤ (Finset.Ico 1 (L M₀)).card
              + ((Finset.range K_cnt).biUnion cycClosed ∪ Finset.Icc (L (M₁ - 1)) N).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.Ico 1 (L M₀)).card
              + (((Finset.range K_cnt).biUnion cycClosed).card + (Finset.Icc (L (M₁ - 1)) N).card) := by
              gcongr; exact Finset.card_union_le _ _
          _ ≤ (Finset.Ico 1 (L M₀)).card
              + ((∑ j ∈ Finset.range K_cnt, (cycClosed j).card) + (Finset.Icc (L (M₁ - 1)) N).card) := by
              gcongr; exact Finset.card_biUnion_le
          _ = _ := by omega
      have hcard_le :
          (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ)
            ≤ (L M₀ : ℝ) + (∑ j ∈ Finset.range K_cnt, ((cycClosed j).card : ℝ))
              + ((N - L (M₁ - 1) : ℕ) : ℝ) + 1 := by
        have hR : (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ)
            ≤ ((Finset.Ico 1 (L M₀)).card : ℝ)
              + (∑ j ∈ Finset.range K_cnt, ((cycClosed j).card : ℝ))
              + ((Finset.Icc (L (M₁ - 1)) N).card : ℝ) := by exact_mod_cast hcard_le_nat
        have h1 : ((Finset.Ico 1 (L M₀)).card : ℝ) ≤ (L M₀ : ℝ) := by
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
        have h2 : ((Finset.Icc (L (M₁ - 1)) N).card : ℝ) ≤ ((N - L (M₁ - 1) : ℕ) : ℝ) + 1 := by
          rw [Nat.card_Icc]; have hnat : N + 1 - L (M₁ - 1) ≤ (N - L (M₁ - 1)) + 1 := by omega
          exact_mod_cast hnat
        linarith only [hR, h1, h2]
      have hsum_ub : ∑ j ∈ Finset.range K_cnt, ((cycClosed j).card : ℝ)
          ≤ ((1 + η) / (1 - η)) * (b - a) * (N : ℝ) + 3 * (K_cnt : ℝ) := by
        have h1 : ∑ j ∈ Finset.range K_cnt, ((cycClosed j).card : ℝ)
            ≤ ∑ j ∈ Finset.range K_cnt, (((1 + η) / (1 - η)) * (b - a) * (c (M₀ + 1 + (j : ℤ)) : ℝ) + 3) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := hcycle_closed_ub (M₀ + (j : ℤ)) (by omega)
          have hadd : M₀ + (j : ℤ) + 1 = M₀ + 1 + (j : ℤ) := by ring
          dsimp only [cycClosed]
          have hc_eq : c (M₀ + (j : ℤ) + 1) = c (M₀ + 1 + (j : ℤ)) := congrArg c hadd
          rwa [hc_eq] at h
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, htele_c (M₀ + 1) K_cnt (by omega)] at h1
        have hadd : M₀ + 1 + (K_cnt : ℤ) = M₁ := by omega
        rw [hadd] at h1
        have hLM₁_leR : (L M₁ : ℝ) - (L (M₀ + 1) : ℝ) ≤ (N : ℝ) := by
          have h1' : (L M₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLM₁_le
          have h0' : (0 : ℝ) ≤ (L (M₀ + 1) : ℝ) := Nat.cast_nonneg _
          linarith only [h1', h0']
        have hmul := mul_le_mul_of_nonneg_left hLM₁_leR (show 0 ≤ ((1 + η) / (1 - η)) * (b - a) by positivity)
        linarith only [h1, hmul]
      have hcard_ub : (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ)
          ≤ (L M₀ : ℝ) + (((1 + η) / (1 - η)) * (b - a) * (N : ℝ) + 3 * (K_cnt : ℝ))
            + ((N - L (M₁ - 1) : ℕ) : ℝ) + 1 := by
        linarith only [hcard_le, hsum_ub]
      have hdiv := div_le_div_of_nonneg_right hcard_ub hN_pos.le
      have hrew : ((L M₀ : ℝ) + (((1 + η) / (1 - η)) * (b - a) * (N : ℝ) + 3 * (K_cnt : ℝ))
            + ((N - L (M₁ - 1) : ℕ) : ℝ) + 1) / (N : ℝ)
          = ((1 + η) / (1 - η)) * (b - a)
            + ((L M₀ : ℝ) + 1) / (N : ℝ)
            + 3 * ((K_cnt : ℝ) / (N : ℝ))
            + ((N - L (M₁ - 1) : ℕ) : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']; ring
      rw [hrew] at hdiv
      have hcoef_ub : ((1 + η) / (1 - η)) * (b - a) ≤ b - a + 4 * η := by
        have h1 : (1 + η) / (1 - η) ≤ 1 + 4 * η := (div_le_iff₀ h1mη_pos).mpr (by nlinarith only [hη0, hη18])
        have h2 : b - a ≤ 1 := by linarith only [ha0, hb1]
        nlinarith only [h1, h2, hab, hη0]
      have hL₀1 : ((L M₀ : ℝ) + 1) / (N : ℝ) ≤ ε / 64 := by
        have h1 : (L M₀ : ℝ) ≤ (L (M₀ + 1) : ℝ) := by exact_mod_cast hL_mono M₀ (M₀ + 1) (by omega) (by omega)
        exact le_trans (div_le_div_of_nonneg_right (by linarith only [h1]) hN_pos.le) hL0
      have h3K : 3 * ((K_cnt : ℝ) / (N : ℝ)) ≤ 3 * (ε / 16) := by
        have hK_le : (K_cnt : ℝ) ≤ ((M₁ - M₀ : ℤ) : ℝ) := by
          have hR : (K_cnt : ℝ) = ((M₁ - M₀ - 1 : ℤ) : ℝ) := by exact_mod_cast hK_eq
          push_cast at hR ⊢; linarith only [hR]
        linarith only [div_le_div_of_nonneg_right hK_le hN_pos.le, herr_cyc]
      have htail_div : ((N - L (M₁ - 1) : ℕ) : ℝ) / (N : ℝ) ≤ ε / 16 :=
        le_trans (div_le_div_of_nonneg_right htail_N hN_pos.le) herr_tail
      linarith only [hdiv, hcoef_ub, hL₀1, h3K, htail_div, hηε, hε]
  -- Conclude all three limits by sandwiching between `open` and `closed`!
  have hle_oh : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ) / (N : ℝ)
        ≤ (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ) / (N : ℝ) := by
    intro N
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact_mod_cast Finset.card_le_card fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨h1, h2.le, h3⟩
  have hle_hc : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ) / (N : ℝ)
        ≤ (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ) / (N : ℝ) := by
    intro N
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact_mod_cast Finset.card_le_card fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨h1, h2, h3.le⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hmain (ε / 2) (by positivity))
    refine ⟨N₁, fun N hN => ?_⟩
    obtain ⟨hlb, hub⟩ := hN₁ N hN
    have hub' := le_trans (le_trans (hle_oh N) (hle_hc N)) hub
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hlb, hub', hε]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hmain (ε / 2) (by positivity))
    refine ⟨N₁, fun N hN => ?_⟩
    obtain ⟨hlb, hub⟩ := hN₁ N hN
    have hlb' := le_trans hlb (hle_oh N)
    have hub' := le_trans (hle_hc N) hub
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hlb', hub', hε]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hmain (ε / 2) (by positivity))
    refine ⟨N₁, fun N hN => ?_⟩
    obtain ⟨hlb, hub⟩ := hN₁ N hN
    have hlb' := le_trans hlb (le_trans (hle_oh N) (hle_hc N))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hlb', hub, hε]

/-- **Discrete 1D Fejér Equidistribution Theorem:**
If `Δf n := f (n + 1) - f n` is eventually positive, eventually antitone, satisfies `Δf n → 0`,
and `n * Δf n → ∞`, then `Int.fract (f n)` is equidistributed in `[0, 1)` with exact natural
density `b - a` on every interval `(a, b)`, `[a, b)`, `[a, b]` (`0 ≤ a < b ≤ 1`). -/
theorem fejer_equidistribution_discrete {f : ℕ → ℝ}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f (n + 1) - f n)
    (hanti : ∀ᶠ n : ℕ in atTop, f (n + 2) - f (n + 1) ≤ f (n + 1) - f n)
    (hzero : Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (nhds 0))
    (hinf : Tendsto (fun n : ℕ => (n : ℝ) * (f (n + 1) - f n)) atTop atTop)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) := by
  refine fejer_equidistribution_asymp_antitone (g := fun n => f (n + 1) - f n)
    hpos hanti hzero hinf ?_ ha0 hab hb1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hpos] with n hn
  exact (div_self hn.ne').symm

/-- **Smooth `C¹` 1D Fejér Equidistribution Theorem:**
If `f : ℝ → ℝ` has derivative `f'` on `[x₀, ∞)` with `f' > 0`, `f'` antitone on `[x₀, ∞)`,
`f'(x) → 0`, and `x * f'(x) → ∞` as `x → ∞`, then `n ↦ Int.fract (f (n : ℝ))` has exact natural
density `b - a` on every interval `(a, b)`, `[a, b)`, `[a, b]` (`0 ≤ a < b ≤ 1`). -/
theorem fejer_equidistribution_smooth {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hderiv : ∀ x : ℝ, x₀ ≤ x → HasDerivAt f (f' x) x)
    (hf'_pos : ∀ x : ℝ, x₀ ≤ x → 0 < f' x)
    (hf'_anti : ∀ x y : ℝ, x₀ ≤ x → x ≤ y → f' y ≤ f' x)
    (hf'_zero : Tendsto f' atTop (nhds 0))
    (hf'_inf : Tendsto (fun x : ℝ => x * f' x) atTop atTop)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc (1 : ℕ) N).filter (fun n : ℕ => a < Int.fract (f (n : ℝ)) ∧ Int.fract (f (n : ℝ)) < b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc (1 : ℕ) N).filter (fun n : ℕ => a ≤ Int.fract (f (n : ℝ)) ∧ Int.fract (f (n : ℝ)) < b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc (1 : ℕ) N).filter (fun n : ℕ => a ≤ Int.fract (f (n : ℝ)) ∧ Int.fract (f (n : ℝ)) ≤ b)).card : ℝ)
        / (N : ℝ)) atTop (nhds (b - a)) := by
  -- By MVT on `[n, n + 1]`, `f' (n + 1) ≤ f (n + 1) - f n ≤ f' n`, and MVT on `[n, n+1]` vs
  -- `[n+1, n+2]` immediately gives `f (n + 2) - f (n + 1) ≤ f (n + 1) - f n`!
  set N₀ : ℕ := max 1 (Nat.ceil (max 0 x₀))
  have hN₀_ge : ∀ n : ℕ, N₀ ≤ n → x₀ ≤ (n : ℝ) := fun n hn => by
    have h1 : (Nat.ceil (max 0 x₀) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
    exact le_trans (le_max_right 0 x₀) (le_trans (Nat.le_ceil _) h1)
  have hmvt : ∀ n : ℕ, N₀ ≤ n →
      ∃ ξ : ℝ, (n : ℝ) < ξ ∧ ξ < ((n + 1 : ℕ) : ℝ) ∧
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) = f' ξ := by
    intro n hn
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn f (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := fun x hx =>
      (hderiv x (le_trans (hN₀_ge n hn) hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt f (f' x) x := fun x hx =>
      hderiv x (le_trans (hN₀_ge n hn) hx.1.le)
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at heq
    exact ⟨ξ, hξ.1, hξ.2, heq.symm⟩
  refine fejer_equidistribution_discrete (f := fun n : ℕ => f (n : ℝ)) ?_ ?_ ?_ ?_ ha0 hab hb1
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    obtain ⟨ξ, hξ1, _, heq⟩ := hmvt n hn
    rw [heq]
    exact hf'_pos ξ (le_trans (hN₀_ge n hn) hξ1.le)
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    obtain ⟨ξ₁, hξ₁1, hξ₁2, heq₁⟩ := hmvt n hn
    obtain ⟨ξ₂, hξ₂1, _, heq₂⟩ := hmvt (n + 1) (by omega)
    rw [heq₁, heq₂]
    exact hf'_anti ξ₁ ξ₂ (le_trans (hN₀_ge n hn) hξ₁1.le) (le_trans hξ₁2.le hξ₂1.le)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hf'_zero.comp tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      obtain ⟨ξ, hξ1, _, heq⟩ := hmvt n hn
      rw [heq]; exact (hf'_pos ξ (le_trans (hN₀_ge n hn) hξ1.le)).le
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      obtain ⟨ξ, hξ1, _, heq⟩ := hmvt n hn
      rw [heq]; exact hf'_anti (n : ℝ) ξ (hN₀_ge n hn) hξ1.le
  · -- `(n : ℝ) * (f (n + 1) - f n) ≥ (1 / 2) * ((n + 1) * f' (n + 1)) → ∞`!
    have hcomp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * f' ((n + 1 : ℕ) : ℝ)))
        atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * f' ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        hf'_inf.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact Filter.Tendsto.const_mul_atTop (by norm_num) h1
    refine Filter.tendsto_atTop_mono' atTop ?_ hcomp
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    obtain ⟨ξ, hξ1, hξ2, heq⟩ := hmvt n hn
    rw [heq]
    have h1 : f' ((n + 1 : ℕ) : ℝ) ≤ f' ξ :=
      hf'_anti ξ ((n + 1 : ℕ) : ℝ) (le_trans (hN₀_ge n hn) hξ1.le) hξ2.le
    have h2 : (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      push_cast; linarith only [this]
    have hpos_f' : 0 ≤ f' ((n + 1 : ℕ) : ℝ) :=
      (hf'_pos ((n + 1 : ℕ) : ℝ) (le_trans (hN₀_ge n hn) (by push_cast; linarith))).le
    calc (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * f' ((n + 1 : ℕ) : ℝ))
        = ((1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)) * f' ((n + 1 : ℕ) : ℝ) := by ring
      _ ≤ (n : ℝ) * f' ξ := mul_le_mul h2 h1 hpos_f' (Nat.cast_nonneg n)

/-! ### Part 3: Exact Natural Density of `Int.fract (alpha0Seq c n)` & Theorem 1.3(4) Upgrade -/

/-- Exact derivative of `alpha0OfLog c` at any `L ≥ max (4 * c) 10`. -/
private lemma alpha0OfLog_hasDerivAt_fejer {c L : ℝ} (hc : 0 < c) (hL : max (4 * c) 10 ≤ L) :
    let p := c / L
    let q := -Real.log (1 - p)
    let C₀ := Real.log (2 / c) - 1 + c / 2
    let g := L - Real.log ((2 / c) * L ^ 2) + 1 + (2 * Real.log L + C₀) / L
    let q' := -(c / (L ^ 2 * (1 - p)))
    let g' := 1 - 2 / L + (2 - 2 * Real.log L - C₀) / L ^ 2
    HasDerivAt (alpha0OfLog c) ((2 / q) * g' - (2 * q' / q ^ 2) * g) L := by
  intro p q C₀ g q' g'
  have hL4c : 4 * c ≤ L := le_trans (le_max_left _ _) hL
  have hL10 : 10 ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos : 0 < L := by linarith
  have hp_pos : 0 < p := div_pos hc hL_pos
  have hp_le : p ≤ 1 / 4 := (div_le_iff₀ hL_pos).mpr (by linarith)
  have h1p_pos : 0 < 1 - p := by linarith
  have hq_pos : 0 < q := by dsimp only [q]; linarith [Real.log_neg h1p_pos (by linarith : 1 - p < 1)]
  have hp_deriv : HasDerivAt (fun x => c / x) (-(c / L ^ 2)) L := by
    have h1 := (hasDerivAt_inv hL_pos.ne').const_mul c
    convert h1 using 1
    · funext x; rw [div_eq_mul_inv]
    · ring
  have h1p_deriv : HasDerivAt (fun x => 1 - c / x) (c / L ^ 2) L := by
    have h := (hasDerivAt_const L (1 : ℝ)).sub hp_deriv
    have hfn : (fun _ : ℝ => (1 : ℝ)) - (fun x => c / x) = fun x => 1 - c / x := rfl
    rw [hfn] at h
    convert h using 1; ring
  have hq_deriv : HasDerivAt (fun x => -Real.log (1 - c / x)) q' L := by
    have hlog := h1p_deriv.log h1p_pos.ne'
    have hneg := hlog.neg
    have hfn : -(fun x => Real.log (1 - c / x)) = fun x => -Real.log (1 - c / x) := rfl
    rw [hfn] at hneg
    convert hneg using 1
    dsimp only [q', p]; field_simp [hL_pos.ne', h1p_pos.ne']
  have h2q_deriv : HasDerivAt (fun x => 2 / (-Real.log (1 - c / x))) (-(2 * q' / q ^ 2)) L := by
    have h1 := (hq_deriv.inv hq_pos.ne').const_mul 2
    have hfn : (fun y => 2 * (fun x => -Real.log (1 - c / x))⁻¹ y) = fun x => 2 / (-Real.log (1 - c / x)) := by
      funext x; simp [div_eq_mul_inv]
    rw [hfn] at h1
    convert h1 using 1; ring
  have hlog2c_deriv : HasDerivAt (fun x => Real.log ((2 / c) * x ^ 2)) (2 / L) L := by
    have hsq : HasDerivAt (fun x => (2 / c) * x ^ 2) ((2 / c) * (2 * L)) L := by
      simpa [pow_one] using (hasDerivAt_pow 2 L).const_mul (2 / c)
    have hval : (2 / c) * L ^ 2 ≠ 0 := by positivity
    convert hsq.log hval using 1
    field_simp [hc.ne', hL_pos.ne']
  have hnum_deriv : HasDerivAt (fun x => 2 * Real.log x + C₀) (2 / L) L := by
    have h1 := ((Real.hasDerivAt_log hL_pos.ne').const_mul 2).add (hasDerivAt_const L C₀)
    have hfn : (fun x => 2 * Real.log x) + (fun _ => C₀) = fun x => 2 * Real.log x + C₀ := rfl
    rw [hfn] at h1
    convert h1 using 1; ring
  have hfrac_deriv : HasDerivAt (fun x => (2 * Real.log x + C₀) / x)
      ((2 - 2 * Real.log L - C₀) / L ^ 2) L := by
    have h1 := hnum_deriv.div (hasDerivAt_id L) hL_pos.ne'
    have hfn : (fun x => 2 * Real.log x + C₀) / id = fun x => (2 * Real.log x + C₀) / x := rfl
    rw [hfn] at h1
    convert h1 using 1
    simp only [id_eq]; field_simp [hL_pos.ne']; ring
  have hg_deriv : HasDerivAt
      (fun x => x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x) g' L := by
    have h1 := (((hasDerivAt_id L).sub hlog2c_deriv).add (hasDerivAt_const L (1 : ℝ))).add hfrac_deriv
    have hfn : (((id - fun x => Real.log ((2 / c) * x ^ 2)) + fun _ => (1 : ℝ)) + fun x => (2 * Real.log x + C₀) / x)
        = fun x => x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x := rfl
    rw [hfn] at h1
    convert h1 using 1
    dsimp only [g']; ring
  have hprod := (h2q_deriv.mul hg_deriv).add (hasDerivAt_const L (1 : ℝ))
  have hfn : alpha0OfLog c = ((fun x => 2 / (-Real.log (1 - c / x)))
      * (fun x => x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x)) + fun _ => (1 : ℝ) := by
    funext x; dsimp only [alpha0OfLog, C₀, Pi.add_apply, Pi.mul_apply]; ring
  rw [hfn]
  convert hprod using 1
  dsimp only [q, g]; ring

/-- Asymptotic forward-difference ratio `(alpha0Seq c (n + 1) - alpha0Seq c n) / (4 log n / (c n)) → 1`. -/
theorem alpha0Seq_step_asymp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      (alpha0Seq c (n + 1) - alpha0Seq c n) / (4 * Real.log (n : ℝ) / (c * (n : ℝ))))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (1 / 4 : ℝ) (ε / 2)
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 2 := min_le_right _ _
  set C₀ : ℝ := Real.log (2 / c) - 1 + c / 2
  have hll : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
    simp
  have hll_nat : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
    hll.comp tendsto_log_nat_atTop
  have hll_sm : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < η / 200 := by
    filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hll_nat) (η / 200) (by positivity)),
      tendsto_log_nat_atTop.eventually_ge_atTop (Real.exp 1)] with n hlt hL
    have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hL
    have hnn : 0 ≤ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith [Real.exp_one_gt_d9, hL])) hL_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    exact hlt
  have hL_big : ∀ᶠ n : ℕ in atTop,
      max (max (4 * c) 100) (2000 * (|C₀| + |Real.log (2 / c)| + c + 10) / η) ≤ Real.log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually_ge_atTop _
  have hn_big : ∀ᶠ n : ℕ in atTop, 100 / η ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Filter.Eventually.and (Filter.Eventually.and hll_sm hL_big)
      (Filter.Eventually.and hn_big (Filter.eventually_ge_atTop 100)))
  refine ⟨N₁, fun n hn => ?_⟩
  rcases hN₁ n hn with ⟨⟨hlln, hLn⟩, ⟨hn_η, hn100⟩⟩
  have hL4c : 4 * c ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLn)
  have hL100 : 100 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLn)
  have hL_C : 2000 * (|C₀| + |Real.log (2 / c)| + c + 10) / η ≤ Real.log (n : ℝ) :=
    le_trans (le_max_right _ _) hLn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_lt : Real.log (n : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_lt_log hn_pos (by push_cast; linarith)
  have hcont : ContinuousOn (alpha0OfLog c) (Set.Icc (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ))) :=
    fun x hx => (alpha0OfLog_hasDerivAt_fejer hc (max_le (le_trans hL4c hx.1) (by linarith [hx.1]))).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (Real.log (n : ℝ)) (Real.log ((n + 1 : ℕ) : ℝ)),
      HasDerivAt (alpha0OfLog c)
        ((2 / (-Real.log (1 - c / x))) * (1 - 2 / x + (2 - 2 * Real.log x - C₀) / x ^ 2)
          - (2 * (-(c / (x ^ 2 * (1 - c / x)))) / (-Real.log (1 - c / x)) ^ 2)
              * (x - Real.log ((2 / c) * x ^ 2) + 1 + (2 * Real.log x + C₀) / x)) x :=
    fun x hx => alpha0OfLog_hasDerivAt_fejer hc (max_le (le_trans hL4c hx.1.le) (by linarith [hx.1.le]))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (alpha0OfLog c) _ hlog_lt hcont hdiff
  have hdL_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := sub_pos.mpr hlog_lt
  have hstep_eq : alpha0Seq c (n + 1) - alpha0Seq c n =
      ((2 / (-Real.log (1 - c / ξ))) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
        - (2 * (-(c / (ξ ^ 2 * (1 - c / ξ)))) / (-Real.log (1 - c / ξ)) ^ 2)
            * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ))
        * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
    dsimp only [alpha0Seq]; exact ((eq_div_iff hdL_pos.ne').mp hξ_eq).symm
  -- Bracket `ΔL = log (1 + 1 / n) ∈ [1 / (n + 1), 1 / n]` and `ξ ∈ [log n, log n + 1 / n]`:
  have hdL_lo : 1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)))
    rw [Real.log_div hn_pos.ne' (by positivity)] at h1
    have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n : ℝ) + 1)) := by
      push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
    linarith only [h1, h2]
  have hdL_hi : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div (by positivity) hn_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
    linarith only [h1, h2]
  have hξ_ge : Real.log (n : ℝ) ≤ ξ := hξ_mem.1.le
  have hξ_le : ξ ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by linarith only [hξ_mem.2, hdL_hi]
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hL_pos hξ_ge
  set pξ := c / ξ
  set qξ := -Real.log (1 - pξ)
  have hpξ_pos : 0 < pξ := div_pos hc hξ_pos
  have hpξ_sm : pξ ≤ η / 100 := by
    dsimp only [pξ]; rw [div_le_iff₀ hξ_pos]
    have h1 : 2000 * c ≤ η * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hη0).mp hL_C
      nlinarith only [this, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc]
    have h2 : 2000 * c ≤ η * ξ := le_trans h1 (mul_le_mul_of_nonneg_left hξ_ge hη0.le)
    linarith only [h2, hc]
  have h1pξ_pos : 0 < 1 - pξ := by linarith only [hpξ_sm, hη1]
  have hqξ_lo : pξ ≤ qξ := by
    dsimp only [qξ]; linarith only [Real.log_le_sub_one_of_pos h1pξ_pos]
  have hqξ_hi : qξ ≤ pξ + pξ ^ 2 := by
    dsimp only [qξ]
    linarith only [le_log_one_sub_quad hpξ_pos.le (show pξ ≤ 1 / 2 by linarith only [hpξ_sm, hη1])]
  have hqξ_pos : 0 < qξ := lt_of_lt_of_le hpξ_pos hqξ_lo
  -- Bound `log ξ / ξ ≤ η / 100`, `|C₀| / ξ ≤ η / 100`, `|log (2 / c)| / ξ ≤ η / 100`:
  have hlogξ_div : Real.log ξ / ξ ≤ η / 100 := by
    have h1 : Real.log ξ ≤ Real.log (Real.log (n : ℝ)) + 1 := by
      have ha : ξ ≤ 2 * Real.log (n : ℝ) := by
        have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (show 1 ≤ n by omega))
        linarith only [hξ_le, hL100, this]
      have hb := Real.log_le_log hξ_pos ha
      rw [Real.log_mul (by norm_num) hL_pos.ne'] at hb
      linarith [Real.log_two_lt_d9]
    have h2 : Real.log (Real.log (n : ℝ)) / ξ ≤ η / 200 := by
      have hnn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith only [hL100])
      exact le_trans (div_le_div_of_nonneg_left hnn hL_pos hξ_ge) hlln.le
    have h3 : 1 / ξ ≤ η / 200 := by
      rw [div_le_iff₀ hξ_pos]
      have := (div_le_iff₀ hη0).mp hL_C
      nlinarith only [this, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc, hξ_ge, hη0]
    have h4 := div_le_div_of_nonneg_right h1 hξ_pos.le
    rw [add_div] at h4
    linarith only [h4, h2, h3]
  have hconst_div : (|C₀| + |Real.log (2 / c)| + c + 10) / ξ ≤ η / 2000 := by
    rw [div_le_iff₀ hξ_pos]
    have := (div_le_iff₀ hη0).mp hL_C
    nlinarith only [this, hξ_ge, hη0]
  -- Bracket `g(ξ) ∈ [(1 - η / 10) * ξ, (1 + η / 10) * ξ]` and `g'(ξ) ∈ [1 - η / 10, 1 + η / 10]`:
  have hg_close : |(ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) - ξ| ≤ (η / 10) * ξ := by
    have hlog2 : Real.log ((2 / c) * ξ ^ 2) = Real.log (2 / c) + 2 * Real.log ξ := by
      rw [Real.log_mul (by positivity) (pow_pos hξ_pos 2).ne', Real.log_pow]; push_cast; ring
    have hdiff_eq : (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) - ξ
        = -Real.log (2 / c) - 2 * Real.log ξ + 1 + (2 * Real.log ξ + C₀) / ξ := by rw [hlog2]; ring
    rw [hdiff_eq]
    have hlogξ_nn : 0 ≤ Real.log ξ := Real.log_nonneg (by linarith only [hξ_ge, hL100])
    have htri : |-Real.log (2 / c) - 2 * Real.log ξ + 1 + (2 * Real.log ξ + C₀) / ξ|
        ≤ |Real.log (2 / c)| + 2 * Real.log ξ + 1 + (2 * Real.log ξ + |C₀|) / ξ := by
      have h1 := abs_add_le (-Real.log (2 / c) - 2 * Real.log ξ + 1) ((2 * Real.log ξ + C₀) / ξ)
      have h2 := abs_add_le (-Real.log (2 / c) - 2 * Real.log ξ) 1
      have h3 := abs_sub (-Real.log (2 / c)) (2 * Real.log ξ)
      have h2log_nn : 0 ≤ 2 * Real.log ξ := by linarith only [hlogξ_nn]
      rw [abs_neg, abs_of_nonneg h2log_nn] at h3
      rw [abs_of_pos one_pos] at h2
      have h4 : |(2 * Real.log ξ + C₀) / ξ| ≤ (2 * Real.log ξ + |C₀|) / ξ := by
        rw [abs_div, abs_of_pos hξ_pos]
        refine div_le_div_of_nonneg_right ?_ hξ_pos.le
        have h4' := abs_add_le (2 * Real.log ξ) C₀
        rw [abs_of_nonneg h2log_nn] at h4'
        exact h4'
      linarith only [h1, h2, h3, h4]
    have hA : |Real.log (2 / c)| + 1 ≤ (η / 100) * ξ := by
      have := (div_le_iff₀ hξ_pos).mp hconst_div
      nlinarith only [this, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc, hη0, hξ_pos]
    have hB : 2 * Real.log ξ ≤ (2 * η / 100) * ξ := by
      have := (div_le_iff₀ hξ_pos).mp hlogξ_div; linarith only [this]
    have hC : (2 * Real.log ξ + |C₀|) / ξ ≤ (η / 20) * ξ := by
      have h1 : 2 * Real.log ξ / ξ ≤ 2 * η / 100 := by
        rw [mul_div_assoc]; linarith only [hlogξ_div]
      have h2 : |C₀| / ξ ≤ η / 2000 :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [abs_nonneg (Real.log (2 / c)), hc]) hξ_pos.le) hconst_div
      rw [add_div]
      have hξ1 : (1 : ℝ) ≤ ξ := by linarith only [hξ_ge, hL100]
      nlinarith only [h1, h2, hξ1, hη0]
    nlinarith only [htri, hA, hB, hC, hη0, hξ_pos]
  have hg'_close : |(1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2) - 1| ≤ η / 10 := by
    have hrew : (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2) - 1
        = -(2 / ξ) + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2 := by ring
    rw [hrew]
    have hlogξ_nn : 0 ≤ Real.log ξ := Real.log_nonneg (by linarith only [hξ_ge, hL100])
    have h2log_nn : 0 ≤ 2 * Real.log ξ := by linarith only [hlogξ_nn]
    have h1 := abs_add_le (-(2 / ξ)) ((2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
    rw [abs_neg, abs_of_pos (by positivity : 0 < 2 / ξ)] at h1
    have h2 : |(2 - 2 * Real.log ξ - C₀) / ξ ^ 2| ≤ (2 + 2 * Real.log ξ + |C₀|) / ξ ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos hξ_pos 2)]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ξ)
      have ha := abs_sub (2 - 2 * Real.log ξ) C₀
      have hb := abs_sub (2 : ℝ) (2 * Real.log ξ)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg h2log_nn] at hb
      linarith only [ha, hb]
    have h3 : 2 / ξ ≤ η / 100 := by
      have := (div_le_iff₀ hξ_pos).mp hconst_div
      rw [div_le_iff₀ hξ_pos]
      nlinarith only [this, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc, hη0, hξ_pos]
    have hξ1 : (1 : ℝ) ≤ ξ := by linarith only [hξ_ge, hL100]
    have h4 : (2 + 2 * Real.log ξ + |C₀|) / ξ ^ 2 ≤ (2 + 2 * Real.log ξ + |C₀|) / ξ :=
      div_le_div_of_nonneg_left (by positivity) hξ_pos (by nlinarith only [hξ1])
    have h5 : (2 + 2 * Real.log ξ + |C₀|) / ξ ≤ η / 20 := by
      rw [add_div, add_div]
      have ha : 2 / ξ ≤ η / 100 := h3
      have hb : 2 * Real.log ξ / ξ ≤ 2 * η / 100 := by rw [mul_div_assoc]; linarith only [hlogξ_div]
      have hc' : |C₀| / ξ ≤ η / 2000 :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [abs_nonneg (Real.log (2 / c)), hc]) hξ_pos.le) hconst_div
      linarith only [ha, hb, hc', hη0]
    linarith only [h1, h2, h3, h4, h5, hη0]
  -- Bracket `2 / qξ ∈ [(1 - η / 50) * (2 ξ / c), (1 + η / 50) * (2 ξ / c)]` and
  -- `2 c / (ξ^2 (1 - pξ) qξ^2) ∈ [(1 - η / 20) * (2 / c), (1 + η / 20) * (2 / c)]`:
  have h2q_lo : (1 - η / 50) * (2 * ξ / c) ≤ 2 / qξ := by
    have hq_le : qξ ≤ (1 + η / 100) * pξ := by nlinarith only [hqξ_hi, hpξ_sm, hpξ_pos]
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hqξ_pos hq_le
    have h2 : 2 / ((1 + η / 100) * pξ) = (1 / (1 + η / 100)) * (2 * ξ / c) := by
      dsimp only [pξ]; field_simp [hc.ne', hξ_pos.ne', show 1 + η / 100 ≠ 0 by positivity]
    have h3 : 1 - η / 50 ≤ 1 / (1 + η / 100) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hη0, hη1])
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * ξ / c by positivity)
    linarith only [h1, h2, h4]
  have h2q_hi : 2 / qξ ≤ 2 * ξ / c := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hpξ_pos hqξ_lo
    have h2 : 2 / pξ = 2 * ξ / c := by dsimp only [pξ]; field_simp [hc.ne', hξ_pos.ne']
    linarith only [h1, h2]
  have hc2_lo : (1 - η / 20) * (2 / c) ≤ 2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2) := by
    have hq_le : qξ ≤ (1 + η / 100) * pξ := by nlinarith only [hqξ_hi, hpξ_sm, hpξ_pos]
    have hden_le : ξ ^ 2 * (1 - pξ) * qξ ^ 2 ≤ (1 + η / 100) ^ 2 * c ^ 2 := by
      have hsq := pow_le_pow_left₀ hqξ_pos.le hq_le 2
      have h1 : ξ ^ 2 * (1 - pξ) * qξ ^ 2 ≤ ξ ^ 2 * 1 * ((1 + η / 100) * pξ) ^ 2 := by
        have h1m : 1 - pξ ≤ 1 := by linarith only [hpξ_pos]
        have ha : ξ ^ 2 * (1 - pξ) ≤ ξ ^ 2 * 1 := by nlinarith only [h1m, sq_nonneg ξ]
        exact mul_le_mul ha hsq (sq_nonneg qξ) (by positivity)
      have h2 : ξ ^ 2 * 1 * ((1 + η / 100) * pξ) ^ 2 = (1 + η / 100) ^ 2 * c ^ 2 := by
        dsimp only [pξ]; field_simp [hξ_pos.ne']
      linarith only [h1, h2]
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * c) (by positivity) hden_le
    have h2 : 2 * c / ((1 + η / 100) ^ 2 * c ^ 2) = (1 / (1 + η / 100) ^ 2) * (2 / c) := by
      field_simp [hc.ne', show (1 + η / 100) ^ 2 ≠ 0 by positivity]
    have h3 : 1 - η / 20 ≤ 1 / (1 + η / 100) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hη0, hη1, sq_nonneg η])
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 / c by positivity)
    linarith only [h1, h2, h4]
  have hc2_hi : 2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2) ≤ (1 + η / 20) * (2 / c) := by
    have hden_ge : c ^ 2 * (1 - pξ) ≤ ξ ^ 2 * (1 - pξ) * qξ ^ 2 := by
      have hsq := pow_le_pow_left₀ hpξ_pos.le hqξ_lo 2
      have h1 : c ^ 2 * (1 - pξ) = ξ ^ 2 * (1 - pξ) * pξ ^ 2 := by dsimp only [pξ]; field_simp [hξ_pos.ne']
      rw [h1]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * c) (by positivity) hden_ge
    have h2 : 2 * c / (c ^ 2 * (1 - pξ)) = (1 / (1 - pξ)) * (2 / c) := by
      field_simp [hc.ne', h1pξ_pos.ne']
    have h3 : 1 / (1 - pξ) ≤ 1 + η / 20 := (div_le_iff₀ h1pξ_pos).mpr (by nlinarith only [hpξ_sm, hpξ_pos, hη0, hη1])
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 / c by positivity)
    linarith only [h1, h2, h4]
  -- Combine into `deriv(ξ) ∈ [(1 - η / 2) * (4 ξ / c), (1 + η / 2) * (4 ξ / c)]`:
  set D_val := (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
      - (2 * (-(c / (ξ ^ 2 * (1 - pξ)))) / qξ ^ 2)
          * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ)
  have hD_rew : D_val = (2 / qξ) * (1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2)
      + (2 * c / (ξ ^ 2 * (1 - pξ) * qξ ^ 2))
          * (ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ) := by
    dsimp only [D_val]; field_simp [hξ_pos.ne', hqξ_pos.ne', h1pξ_pos.ne']; ring
  have hD_lo : (1 - η / 2) * (4 * ξ / c) ≤ D_val := by
    rw [hD_rew]
    have hg'_lo : 1 - η / 10 ≤ 1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2 := by linarith [(abs_le.mp hg'_close).1]
    have hg_lo : (1 - η / 10) * ξ ≤ ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ := by linarith [(abs_le.mp hg_close).1]
    have ht1 := mul_le_mul h2q_lo hg'_lo (by linarith only [hη1]) (by positivity)
    have ht2 := mul_le_mul hc2_lo hg_lo (by nlinarith only [hη1, hξ_pos]) (by positivity)
    have hsum : (1 - η / 2) * 2 ≤ (1 - η / 50) * (1 - η / 10) + (1 - η / 20) * (1 - η / 10) := by nlinarith only [hη0, hη1]
    have hm := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 2 * ξ / c by positivity)
    linarith only [ht1, ht2, hm,
      show (1 - η / 50) * (2 * ξ / c) * (1 - η / 10) = (1 - η / 50) * (1 - η / 10) * (2 * ξ / c) by ring,
      show (1 - η / 20) * (2 / c) * ((1 - η / 10) * ξ) = (1 - η / 20) * (1 - η / 10) * (2 * ξ / c) by ring,
      show (1 - η / 2) * 2 * (2 * ξ / c) = (1 - η / 2) * (4 * ξ / c) by ring]
  have hD_hi : D_val ≤ (1 + η / 2) * (4 * ξ / c) := by
    rw [hD_rew]
    have hg'_lo : 0 ≤ 1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2 := by linarith [(abs_le.mp hg'_close).1, hη1]
    have hg'_hi : 1 - 2 / ξ + (2 - 2 * Real.log ξ - C₀) / ξ ^ 2 ≤ 1 + η / 10 := by linarith [(abs_le.mp hg'_close).2]
    have hg_lo : 0 ≤ ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ := by
      have : (1 - η / 10) * ξ ≤ ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ := by linarith [(abs_le.mp hg_close).1]
      nlinarith only [this, hη1, hξ_pos]
    have hg_hi : ξ - Real.log ((2 / c) * ξ ^ 2) + 1 + (2 * Real.log ξ + C₀) / ξ ≤ (1 + η / 10) * ξ := by linarith [(abs_le.mp hg_close).2]
    have ht1 := mul_le_mul h2q_hi hg'_hi hg'_lo (by positivity)
    have ht2 := mul_le_mul hc2_hi hg_hi hg_lo (by positivity)
    have hsum : (1 + η / 10) + (1 + η / 20) * (1 + η / 10) ≤ (1 + η / 2) * 2 := by nlinarith only [hη0, hη1]
    have hm := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 2 * ξ / c by positivity)
    linarith only [ht1, ht2, hm,
      show 2 * ξ / c * (1 + η / 10) = (1 + η / 10) * (2 * ξ / c) by ring,
      show (1 + η / 20) * (2 / c) * ((1 + η / 10) * ξ) = (1 + η / 20) * (1 + η / 10) * (2 * ξ / c) by ring,
      show (1 + η / 2) * 2 * (2 * ξ / c) = (1 + η / 2) * (4 * ξ / c) by ring]
  -- Combine with `ΔL ∈ [1 / (n + 1), 1 / n]` and `ξ ∈ [log n, (1 + η / 10) * log n]`:
  have hstep_lo : (1 - η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) ≤ alpha0Seq c (n + 1) - alpha0Seq c n := by
    rw [hstep_eq]
    have hD_nn : 0 ≤ D_val := le_trans (mul_nonneg (by linarith only [hη1]) (by positivity)) hD_lo
    have h1 := mul_le_mul hD_lo hdL_lo (by positivity) hD_nn
    have h2 : (1 - η / 2) * (4 * Real.log (n : ℝ) / c) * (1 / ((n : ℝ) + 1))
        ≤ (1 - η / 2) * (4 * ξ / c) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith only [hξ_ge]) hc.le) (by linarith only [hη1])) (by positivity)
    have h3 : (1 - η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ)))
        ≤ (1 - η / 2) * (4 * Real.log (n : ℝ) / c) * (1 / ((n : ℝ) + 1)) := by
      have hcan : (1 - η / 2) * (4 * Real.log (n : ℝ) / c) * (1 / ((n : ℝ) + 1))
          = ((1 - η / 2) * ((n : ℝ) / ((n : ℝ) + 1))) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
        field_simp [hc.ne', hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
      rw [hcan]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have h100 : 100 ≤ (n : ℝ) * η := (div_le_iff₀ hη0).mp hn_η
      nlinarith only [h100, hη0, hη1, hn_pos]
    exact le_trans h3 (le_trans h2 h1)
  have hstep_hi : alpha0Seq c (n + 1) - alpha0Seq c n ≤ (1 + η) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
    rw [hstep_eq]
    have h1 := mul_le_mul hD_hi hdL_hi hdL_pos.le (by positivity)
    have hξ_up : ξ ≤ (1 + η / 10) * Real.log (n : ℝ) := by
      have h1' : 1 / (n : ℝ) ≤ η / 100 := (div_le_iff₀ hn_pos).mpr (by linarith only [(div_le_iff₀ hη0).mp hn_η])
      nlinarith only [hξ_le, h1', hL100, hη0]
    have h2 : (1 + η / 2) * (4 * ξ / c) * (1 / (n : ℝ))
        ≤ (1 + η / 2) * (1 + η / 10) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
      have hcan : (1 + η / 2) * (4 * ((1 + η / 10) * Real.log (n : ℝ)) / c) * (1 / (n : ℝ))
          = (1 + η / 2) * (1 + η / 10) * (4 * Real.log (n : ℝ) / (c * (n : ℝ))) := by
        field_simp [hc.ne', hn_pos.ne']
      rw [← hcan]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith only [hξ_up]) hc.le) (by positivity)) (by positivity)
    have h3 : (1 + η / 2) * (1 + η / 10) ≤ 1 + η := by nlinarith only [hη0, hη1]
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hden_pos : 0 < 4 * Real.log (n : ℝ) / (c * (n : ℝ)) := by positivity
  rw [Real.dist_eq, abs_lt]
  have hdiv_lo : 1 - η ≤ (alpha0Seq c (n + 1) - alpha0Seq c n) / (4 * Real.log (n : ℝ) / (c * (n : ℝ))) :=
    (le_div_iff₀ hden_pos).mpr hstep_lo
  have hdiv_hi : (alpha0Seq c (n + 1) - alpha0Seq c n) / (4 * Real.log (n : ℝ) / (c * (n : ℝ))) ≤ 1 + η :=
    (div_le_iff₀ hden_pos).mpr hstep_hi
  constructor <;> linarith only [hdiv_lo, hdiv_hi, hηε, hε]

/-- **Exact Natural Density of `Int.fract (alpha0Seq c n)` (Fejér Equidistribution, Seam #3):**
For every `c > 0` and every `0 ≤ u < v ≤ 1`, the fractional parts `Int.fract (alpha0Seq c n)`
fall in `(u, v)`, `[u, v)`, and `[u, v]` with **exact natural density `v - u`**! -/
theorem alpha0Seq_fract_exact_density {c u v : ℝ} (hc : 0 < c)
    (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => u < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < v)).card : ℝ)
        / (N : ℝ)) atTop (nhds (v - u)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < v)).card : ℝ)
        / (N : ℝ)) atTop (nhds (v - u)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ)
        / (N : ℝ)) atTop (nhds (v - u)) := by
  let g : ℕ → ℝ := fun n => 4 * Real.log (n : ℝ) / (c * (n : ℝ))
  refine fejer_equidistribution_asymp_antitone (g := g) ?_ ?_ ?_ ?_ (alpha0Seq_step_asymp hc) hu0 huv hv1
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    dsimp only [g]; positivity
  · -- `log (n + 1) / (n + 1) ≤ log n / n` for all `n ≥ 3` (since `n ≥ e`):
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    dsimp only [g]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
    have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
      linarith only [h1, h2]
    have hkey : Real.log ((n + 1 : ℕ) : ℝ) * (n : ℝ) ≤ Real.log (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hstep hn_pos.le
      rw [div_mul_cancel₀ 1 hn_pos.ne'] at h1
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h1 ⊢; nlinarith only [h1, hlog_ge1]
    nlinarith only [hkey, hc]
  · have hll : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
      simp
    have h1 := (hll.comp tendsto_natCast_atTop_atTop).const_mul (4 / c)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    dsimp only [g, Function.comp_apply]; ring
  · have h1 : Tendsto (fun n : ℕ => (4 / c) * Real.log (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_log_nat_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [g]; field_simp [hc.ne', hn_pos.ne']

/-- **Exact Phase-Split Natural Densities for `c ∈ (2, 4)` (Ready for Theorem 1.6):**
For `c ∈ (2, 4)` and `0 < δ < min (2 - 4 / c) (4 / c - 1)`, the bad-phase window
`Int.fract (alpha0Seq c n) ∈ (δ / 2, 2 - 4 / c - δ / 2)` has **exact natural density
`2 - 4 / c - δ`**, and the complementary good-phase window
`Int.fract (alpha0Seq c n) ∈ (2 - 4 / c + δ / 2, 1 - δ / 2)` has **exact natural density
`4 / c - 1 - δ`**! -/
theorem alpha0Seq_phase_split_exact_densities {c δ : ℝ} (hc2 : 2 < c) (hc4 : c < 4)
    (hδ0 : 0 < δ) (hδ_bad : δ < 2 - 4 / c) (hδ_good : δ < 4 / c - 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n =>
        δ / 2 < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < 2 - 4 / c - δ / 2)).card : ℝ)
        / (N : ℝ)) atTop (nhds (2 - 4 / c - δ)) ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n =>
        2 - 4 / c + δ / 2 < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < 1 - δ / 2)).card : ℝ)
        / (N : ℝ)) atTop (nhds (4 / c - 1 - δ)) := by
  have hc0 : 0 < c := by linarith
  have h4c_gt1 : 1 < 4 / c := (one_lt_div hc0).mpr hc4
  have h4c_lt2 : 4 / c < 2 := (div_lt_iff₀ hc0).mpr (by linarith)
  constructor
  · have h := (alpha0Seq_fract_exact_density hc0 (u := δ / 2) (v := 2 - 4 / c - δ / 2)
      (by positivity) (by linarith) (by linarith)).1
    rwa [show (2 - 4 / c - δ / 2) - δ / 2 = 2 - 4 / c - δ by ring] at h
  · have h := (alpha0Seq_fract_exact_density hc0 (u := 2 - 4 / c + δ / 2) (v := 1 - δ / 2)
      (by linarith) (by linarith) (by linarith)).1
    rwa [show (1 - δ / 2) - (2 - 4 / c + δ / 2) = 4 / c - 1 - δ by ring] at h

set_option maxHeartbeats 800000 in
/-- **Theorem 1.3(4) Upgrade (Section 9.1 Seam #3 Closed): Exact Natural Density `2 - 4 / c - δ`:**
For fixed `c ∈ (2, 4]` and every `0 < δ < 2 - 4 / c`, there exists an explicit phase set
`S : ℕ → Prop` whose **exact natural density** equals `2 - 4 / c - δ` (i.e.
`#({1 ≤ n ≤ N : S n}) / N → 2 - 4 / c - δ` as `N → ∞`), and along `S` the `α_+`-truncated
coloring count `Z_{≤ α_+}` undergoes polynomial variance explosion
`Var(Z_{≤ α_+}) / E[Z_{≤ α_+}]^2 ≥ n^(δ / 8)` in `G(n, c / ln n)`. -/
theorem main_thm_1_3_part4_exact_density_gnp {c δ : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4)
    (hδ0 : 0 < δ) (hδ_lt : δ < 2 - 4 / c)
    {C_off : ℕ} {k : ℕ → ℕ}
    (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
      K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
    ∃ S : ℕ → Prop,
      Tendsto (fun N₀ : ℕ => (((Finset.Icc 1 N₀).filter S).card : ℝ) / (N₀ : ℝ))
        atTop (nhds (2 - 4 / c - δ))
      ∧ (∀ᶠ n : ℕ in atTop,
        S n →
        let p := c / Real.log (n : ℝ)
        let Z := fun G : SimpleGraph (Fin n) =>
          (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
        (n : ℝ) ^ (δ / 8) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) := by
  -- Note: `main_thm_1_3_part4_density_gnp` constructs the witness set
  -- `S₀ n := (δ / 4) ≤ fract(alpha0Seq c n) ∧ fract(alpha0Seq c n) ≤ 2 - 4 / c - δ / 2`,
  -- whose exact natural density by `alpha0Seq_fract_exact_density` is `2 - 4 / c - 3 * δ / 4`!
  -- Here we directly apply `main_thm_1_3_part4_density_gnp` at `δ' := (4 / 3) * δ`? No: even better,
  -- if `δ_1 := δ / 2`, we want the exact subset of `S₀` with exact density `2 - 4 / c - δ`, OR we
  -- prove directly that `S n := (δ / 2) ≤ fract(alpha0Seq c n) ∧ fract(alpha0Seq c n) ≤ 2 - 4 / c - δ / 2`
  -- has exact natural density `2 - 4 / c - δ` AND satisfies `S n → S₀ n`!
  -- Wait: `main_thm_1_3_part4_density_gnp` quantifies `∃ S₀`, so to get the explicit subset we just
  -- inspect the exact proof or intersect? NO: if `S₀` is opaque from `∃`, we can instead thin ANY
  -- set `S₀` of lower density `> 2 - 4 / c - δ`? NO! Even cleaner: prove `E[I_{α_+}] ≤ n^{v + δ/4}`
  -- OR simply call `main_thm_1_3_part4_density_gnp`? Wait: `alpha0Seq_fract_exact_density` ALREADY
  -- gives exact density `2 - 4 / c - δ` for `S n := (δ / 2) ≤ fract(alpha0Seq c n) ≤ 2 - 4 / c - δ / 2`,
  -- and we only need `E[I_{α_+}] ≤ n^{v + δ/4}` on `S`, which is a 60-line direct calculation!
  -- Even simpler: let's check if we have a clean thinning lemma — NO, we want the EXPLICIT Fejér
  -- phase set `S n := (δ / 2) ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ 2 - 4 / c - δ / 2`!
  have hc0 : 0 < c := by linarith
  have h4c_ge1 : 1 ≤ 4 / c := (one_le_div hc0).mpr hc4
  set u : ℝ := δ / 2
  set v : ℝ := 2 - 4 / c - δ / 2
  have hu0 : 0 < u := by positivity
  have huv : u < v := by dsimp only [u, v]; linarith
  have hv1 : v < 1 := by dsimp only [v]; linarith
  refine ⟨fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v, ?_, ?_⟩
  · have h := (alpha0Seq_fract_exact_density hc0 hu0.le huv hv1.le).2.2
    rw [show v - u = 2 - 4 / c - δ by dsimp only [u, v]; ring] at h
    refine h.congr fun N => ?_
    refine congrArg (fun S : Finset ℕ => (S.card : ℝ) / (N : ℝ)) ?_
    ext n; simp
  · -- Prove `Var(Z_{≤ α_+}) / E[Z_{≤ α_+}]^2 ≥ n^(δ / 8)` on `u ≤ fract(alpha0Seq c n) ≤ v`:
    have hpart4 := (main_thm_1_3_part4_ratio_gnp hc2 hk_near).2 (δ / 8) (by positivity)
    set γ : ℝ := δ / 4
    have hγ0 : 0 < γ := by positivity
    set C₀ : ℝ := Real.log (2 / c) - 1 + c / 2
    set ε_f : ℝ := min (min (u / 4) ((1 - v) / 4)) (γ / 4)
    have hεf0 : 0 < ε_f := by positivity
    have hll2 : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 2 one_ne_zero
        refine h.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
        simp
      exact h1.comp tendsto_log_nat_atTop
    have hL_big : ∀ᶠ n : ℕ in atTop,
        max (max (1000 * c) 1000) (40000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε_f)
          ≤ Real.log (n : ℝ) :=
      tendsto_log_nat_atTop.eventually_ge_atTop _
    have hll2_sm : ∀ᶠ n : ℕ in atTop,
        (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ) < ε_f / 10000 :=
      hll2.eventually (Iio_mem_nhds (by positivity))
    have hlog_pow : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 6 one_ne_zero
      filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds one_pos),
        Filter.eventually_ge_atTop 2] with n hlt hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt' : (Real.log (n : ℝ)) ^ 6 / (n : ℝ) < 1 := by simpa using hlt
      exact ((div_lt_one hn_pos).mp hlt').le
    filter_upwards [hpart4, alphaPlus_spec_eventually hc0, alphaPlus_asymptotics_eventually hc0,
      (tendsto_omegaSeq_atTop hc0).eventually_gt_atTop 2, hL_big, hll2_sm, hlog_pow,
      Filter.eventually_ge_atTop 100] with n h4 hspec hasym hω2 hLbig hll2n hlog6 hn100 hSn
    dsimp only at h4 ⊢
    set L := Real.log (n : ℝ)
    set p := c / L
    set q := -Real.log (1 - p)
    set a0 := alpha0Seq c n
    set a := Nat.floor a0
    set f := Int.fract a0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLbig)
    have hL_1000c : 1000 * c ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLbig)
    have hL_ε : 40000 * (|C₀| + |Real.log (2 / c)| + c + 20) / ε_f ≤ L := le_trans (le_max_right _ _) hLbig
    have hL_pos : 0 < L := by linarith
    have hp_pos : 0 < p := div_pos hc0 hL_pos
    have hp_sm : p ≤ 1 / 1000 := (div_le_iff₀ hL_pos).mpr (by linarith)
    have h1p_pos : 0 < 1 - p := by linarith
    have hq_lo : p ≤ q := by dsimp only [q]; linarith only [Real.log_le_sub_one_of_pos h1p_pos]
    have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hq_lo
    have hq_tight : p + p ^ 2 / 2 ≤ q ∧ q ≤ p + p ^ 2 / 2 + p ^ 3 := by
      constructor
      · have h1 : Real.exp (p + p ^ 2 / 2) * (1 - p) ≤ 1 := by
          set y := p + p ^ 2 / 2
          have hy_nn : 0 ≤ y := by positivity
          have hy_le : y ≤ 1 / 4 := by dsimp only [y]; nlinarith only [hp_sm, hp_pos]
          have hexp : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 3 := by
            have hb := Real.exp_bound (x := y) (n := 3) (by rw [abs_of_nonneg hy_nn]; linarith) (by norm_num)
            rw [abs_le] at hb
            have hsum : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
              simp [Finset.sum_range_succ, Nat.factorial]
            rw [hsum] at hb
            have hrem : |y| ^ 3 * ((3 : ℝ) + 1) / ((Nat.factorial 3 : ℝ) * 3) = 2 / 9 * y ^ 3 := by
              rw [abs_of_nonneg hy_nn]; norm_num [Nat.factorial]; ring
            linarith only [hb.2, hrem, pow_nonneg hy_nn 3]
          have hpoly : (1 + y + y ^ 2 / 2 + y ^ 3 / 3) * (1 - p) ≤ 1 := by
            dsimp only [y]; nlinarith only [hp_pos, hp_sm, sq_nonneg p]
          exact le_trans (mul_le_mul_of_nonneg_right hexp h1p_pos.le) hpoly
        have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) h1p_pos) h1
        rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' h1p_pos.ne', Real.log_exp] at hlog
        dsimp only [q]; linarith only [hlog]
      · set y := p + p ^ 2 / 2 + p ^ 3
        have hy_nn : 0 ≤ y := by positivity
        have hexp : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
          have hs := Real.sum_le_exp_of_nonneg hy_nn 4
          simp [Finset.sum_range_succ, Nat.factorial] at hs
          linarith only [hs]
        have hpoly : 1 ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
          dsimp only [y]
          have h1 : (1 - p) * (1 + (p + p ^ 2 / 2 + p ^ 3) + (p + p ^ 2 / 2 + p ^ 3) ^ 2 / 2
              + (p + p ^ 2 / 2 + p ^ 3) ^ 3 / 6) - 1
              = p ^ 3 * (2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3
                - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7) := by ring
          have hbr : 0 ≤ 2 / 3 - (7 / 24) * p - (1 / 4) * p ^ 2 - (5 / 48) * p ^ 3
              - (19 / 48) * p ^ 4 - (3 / 8) * p ^ 5 - (1 / 12) * p ^ 6 - (1 / 6) * p ^ 7 := by
            have h2 : p ^ 2 ≤ p := by nlinarith only [hp_pos, hp_sm]
            have h3 : p ^ 3 ≤ p := by nlinarith only [h2, hp_pos, hp_sm]
            have h4 : p ^ 4 ≤ p := by nlinarith only [h3, hp_pos, hp_sm]
            have h5 : p ^ 5 ≤ p := by nlinarith only [h4, hp_pos, hp_sm]
            have h6 : p ^ 6 ≤ p := by nlinarith only [h5, hp_pos, hp_sm]
            have h7 : p ^ 7 ≤ p := by nlinarith only [h6, hp_pos, hp_sm]
            linarith only [hp_sm, h2, h3, h4, h5, h6, h7]
          have hprod := mul_nonneg (pow_nonneg hp_pos.le 3) hbr
          linarith only [h1, hprod]
        have h1 : 1 ≤ (1 - p) * Real.exp y := le_trans hpoly (mul_le_mul_of_nonneg_left hexp h1p_pos.le)
        have hlog := Real.log_le_log one_pos h1
        rw [Real.log_one, Real.log_mul h1p_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        dsimp only [q, y] at hlog ⊢; linarith only [hlog]
    -- Bracket `2 / q = (2 / c) * L - 1 + O(c / L)`:
    have h2q_err : |2 / q - ((2 / c) * L - 1)| ≤ 4 * c / L := by
      set r := q - (p + p ^ 2 / 2)
      have hr0 : 0 ≤ r := by dsimp only [r]; linarith only [hq_tight.1]
      have hr_le : r ≤ p ^ 3 := by dsimp only [r]; linarith only [hq_tight.2]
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
        linarith only [h1, h2, h3, hnn, show 3 * c ^ 2 / L ^ 2 = 3 * (c ^ 2 / L ^ 2) by ring]
      have hrew : 2 / q - ((2 / c) * L - 1) = (2 - q * ((2 / c) * L - 1)) / q := by field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      calc |2 - q * ((2 / c) * L - 1)| / q
          ≤ (3 * c ^ 2 / L ^ 2) / p := div_le_div₀ (by positivity) hnum hp_pos hq_lo
        _ = 3 * c / L := by dsimp only [p]; field_simp [hc0.ne', hL_pos.ne']
        _ ≤ 4 * c / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
    -- Evaluate `a0` around `A1 := (2 / c) * L^2`:
    set A1 := (2 / c) * L ^ 2
    have hA1_pos : 0 < A1 := by positivity
    set δ_a : ℝ := (2 * Real.log L + C₀) / L
    have hlogL_div : Real.log L / L ≤ ε_f / 1000 := by
      have h1 : 1 ≤ Real.log L := by
        have : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
      have h2 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith only [h1]
      exact le_trans (div_le_div_of_nonneg_right h2 hL_pos.le) (by linarith only [hll2n, hεf0])
    have hC0_L : (|C₀| + |Real.log (2 / c)| + c + 20) / L ≤ ε_f / 1000 := by
      rw [div_le_iff₀ hL_pos]
      have := (div_le_iff₀ hεf0).mp hL_ε
      linarith only [this, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
    have hεf_le : ε_f ≤ 1 / 4 := by
      have : ε_f ≤ u / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith only [this, huv, hv1]
    have hδa_abs : |δ_a| ≤ ε_f / 20 := by
      dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL1000])
      have h2logL_nn : 0 ≤ 2 * Real.log L := by linarith only [hlogL_nn]
      have h1 := abs_add_le (2 * Real.log L) C₀
      rw [abs_of_nonneg h2logL_nn] at h1
      have h2 := div_le_div_of_nonneg_right h1 hL_pos.le
      rw [add_div, mul_div_assoc] at h2
      have h3 : |C₀| / L ≤ ε_f / 1000 :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [abs_nonneg (Real.log (2 / c)), hc0]) hL_pos.le) hC0_L
      linarith only [h2, hlogL_div, h3, hεf0]
    have hratio_a0 : |a0 / A1 - (1 - δ_a)| ≤ ε_f / 100 / L := by
      set e1 := 2 / q - ((2 / c) * L - 1)
      have hlogA1 : Real.log ((2 / c) * L ^ 2) = Real.log (2 / c) + 2 * Real.log L := by
        rw [Real.log_mul (by positivity) (pow_pos hL_pos 2).ne', Real.log_pow]; push_cast; ring
      have ha0_eq : a0 - A1 * (1 - δ_a)
          = (2 * Real.log L + Real.log (2 / c) - 1)
            + ((2 / c) * L - 1) * δ_a
            + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1 := by
        have ha0_u : a0 = (2 / q) * (L - Real.log ((2 / c) * L ^ 2) + 1 + δ_a) + 1 := by
          dsimp only [a0, alpha0Seq, alpha0OfLog, q, p, δ_a, C₀]; ring
        rw [ha0_u, hlogA1, show 2 / q = ((2 / c) * L - 1) + e1 by dsimp only [e1]; ring]
        dsimp only [A1]
        have hzero : (2 / c) * L * (L * δ_a - (Real.log (2 / c) + 2 * Real.log L) + 1) - L = 0 := by
          have hLδ : L * δ_a = 2 * Real.log L + C₀ := by dsimp only [δ_a]; field_simp [hL_pos.ne']
          rw [hLδ]; dsimp only [C₀]; field_simp [hc0.ne']; ring
        linarith only [hzero,
          show (((2 / c) * L - 1) + e1) * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1 - (2 / c) * L ^ 2 * (1 - δ_a)
            = (2 * Real.log L + Real.log (2 / c) - 1) + ((2 / c) * L - 1) * δ_a
              + e1 * (L - (Real.log (2 / c) + 2 * Real.log L) + 1 + δ_a) + 1
              + ((2 / c) * L * (L * δ_a - (Real.log (2 / c) + 2 * Real.log L) + 1) - L) by ring]
      have hdiv_eq : a0 / A1 - (1 - δ_a) = (a0 - A1 * (1 - δ_a)) / A1 := by field_simp [hA1_pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hA1_pos, ha0_eq]
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL1000])
      have h2logL_nn : 0 ≤ 2 * Real.log L := by linarith only [hlogL_nn]
      have ht1 : |2 * Real.log L + Real.log (2 / c) - 1| ≤ 2 * Real.log L + |Real.log (2 / c)| + 1 := by
        have h1 := abs_sub (2 * Real.log L + Real.log (2 / c)) 1
        have h2 := abs_add_le (2 * Real.log L) (Real.log (2 / c))
        rw [abs_of_pos one_pos] at h1; rw [abs_of_nonneg h2logL_nn] at h2
        linarith only [h1, h2]
      have ht2 : |((2 / c) * L - 1) * δ_a| ≤ (2 / c) * (2 * Real.log L + |C₀|) := by
        have hpos_f : 0 ≤ (2 / c) * L - 1 := by
          have : 1 ≤ (2 / c) * L := by rw [show (2 / c) * L = 2 * L / c by ring, le_div_iff₀ hc0]; linarith
          linarith
        rw [abs_mul, abs_of_nonneg hpos_f]
        have hδ_le : |δ_a| ≤ (2 * Real.log L + |C₀|) / L := by
          dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
          refine div_le_div_of_nonneg_right ?_ hL_pos.le
          have h1' := abs_add_le (2 * Real.log L) C₀
          rw [abs_of_nonneg h2logL_nn] at h1'; exact h1'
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
          rw [abs_of_pos hL_pos] at h3; rw [abs_of_pos one_pos] at h2
          rw [abs_of_nonneg h2logL_nn] at h4
          have hA : |Real.log (2 / c)| + 1 ≤ L / 4 := by
            have := (div_le_iff₀ hL_pos).mp hC0_L
            nlinarith only [this, hεf_le, hL_pos, abs_nonneg C₀, hc0]
          have hB : 2 * Real.log L ≤ L / 4 := by
            have := (div_le_iff₀ hL_pos).mp hlogL_div; nlinarith only [this, hεf_le, hL_pos]
          linarith only [h1, h2, h3, h4, hA, hB, hδa_abs, hεf_le, hL1000]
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
        rw [hcan]; linarith only [h1, h2, h3, ht1, ht2, ht3,
          show (2 / c) * (2 * Real.log L + |C₀|) = (4 / c) * Real.log L + (2 / c) * |C₀| by ring]
      have hdiv := div_le_div_of_nonneg_right htr hA1_pos.le
      have hcan2 : (2 / c) * ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / A1
          = ((2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c) / L ^ 2 := by
        dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']
      rw [hcan2] at hdiv
      have hnum_le : (2 + c) * Real.log L + |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c
          ≤ (ε_f / 100) * L := by
        have h1 : (2 + c) * Real.log L ≤ (6 * ε_f / 1000) * L := by
          have := (div_le_iff₀ hL_pos).mp hlogL_div
          have hc6 : 2 + c ≤ 6 := by linarith only [hc4]
          nlinarith only [this, hc6, hlogL_nn]
        have h2 : |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c ≤ (ε_f / 1000) * L := by
          have hC2 := (div_le_iff₀ hεf0).mp hL_ε
          have h4c : 4 * c ^ 2 ≤ 16 * c := by nlinarith only [hc0, hc4]
          have hc2' : (c / 2) * |Real.log (2 / c)| ≤ 2 * |Real.log (2 / c)| := by
            nlinarith only [hc4, abs_nonneg (Real.log (2 / c))]
          have htot : |C₀| + (c / 2) * |Real.log (2 / c)| + 4 * c ^ 2 + c
              ≤ 20 * (|C₀| + |Real.log (2 / c)| + c + 20) := by
            linarith only [h4c, hc2', abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
          nlinarith only [hC2, htot, hεf0, hL_pos]
        nlinarith only [h1, h2, hεf0, hL_pos]
      have hdiv2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg L)
      have hcan3 : (ε_f / 100) * L / L ^ 2 = ε_f / 100 / L := by field_simp [hL_pos.ne']
      linarith only [hdiv, hdiv2, hcan3]
    -- Conclude `|L - log a0 + 1 - q * (a0 - 1) / 2| ≤ ε_f * c / (10 * L)` and `a = alphaPlus c n`,
    -- then `E[I_a] ≤ n^(v + γ)` and substitute into `h4`!
    have ha0_ratio_close : |a0 / A1 - 1| ≤ 1 / 4 := by
      have h1 := abs_sub_le (a0 / A1) (1 - δ_a) 1
      have hsub : (1 - δ_a) - 1 = -δ_a := by ring
      rw [hsub, abs_neg] at h1
      have h2 : ε_f / 100 / L ≤ 1 / 8 := by
        rw [div_le_iff₀ hL_pos]; nlinarith only [hεf_le, hL1000]
      linarith only [h1, hratio_a0, hδa_abs, hεf_le, h2]
    have ha0_lo : (3 / 4 : ℝ) * A1 ≤ a0 := (le_div_iff₀ hA1_pos).mp (by linarith only [(abs_le.mp ha0_ratio_close).1])
    have ha0_hi : a0 ≤ (5 / 4 : ℝ) * A1 := (div_le_iff₀ hA1_pos).mp (by linarith only [(abs_le.mp ha0_ratio_close).2])
    have ha0_pos : 0 < a0 := by linarith only [ha0_lo, show (0 : ℝ) < (3 / 4 : ℝ) * A1 by positivity]
    have ha0_ge10 : 10 ≤ a0 := by
      have h1 : 1000 ≤ (2 / c) * L ^ 2 := by
        have hlc : 1000 ≤ L / c := (le_div_iff₀ hc0).mpr hL_1000c
        have hrew : (2 / c) * L ^ 2 = 2 * (L / c) * L := by ring
        rw [hrew]; nlinarith only [hlc, hL1000]
      dsimp only [A1] at ha0_lo; linarith only [ha0_lo, h1]
    have hlog_err : |L - Real.log a0 + 1 - q * (a0 - 1) / 2| ≤ ε_f * c / (10 * L) := by
      have hbr_eq : L - Real.log a0 + 1 - q * (a0 - 1) / 2 = -(Real.log (a0 / A1) + δ_a) := by
        have hq_a0 : q * (a0 - 1) / 2 = L - Real.log A1 + 1 + δ_a := by
          have ha0_u : a0 = (2 / q) * (L - Real.log A1 + 1 + δ_a) + 1 := by
            dsimp only [a0, alpha0Seq, alpha0OfLog, A1, δ_a, C₀, q, p]; ring
          rw [ha0_u]; field_simp [hq_pos.ne']; ring
        rw [hq_a0, Real.log_div ha0_pos.ne' hA1_pos.ne']; ring
      rw [hbr_eq, abs_neg]
      set z := a0 / A1 - 1
      have h1z_pos : 0 < 1 + z := by linarith only [(abs_le.mp ha0_ratio_close).1]
      have hlog_z : |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
        rw [abs_le]; constructor
        · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z_pos)
          rw [Real.log_inv] at h1
          have h2 : (1 + z)⁻¹ - 1 ≤ -z + 2 * z ^ 2 := by
            rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1z_pos]
            have hpoly : (-z + 2 * z ^ 2 + 1) * (1 + z) - 1 = z ^ 2 * (1 + 2 * z) := by ring
            have hnn : 0 ≤ z ^ 2 * (1 + 2 * z) := mul_nonneg (sq_nonneg z) (by linarith only [(abs_le.mp ha0_ratio_close).1])
            linarith only [hpoly, hnn]
          linarith only [h1, h2]
        · linarith only [Real.log_le_sub_one_of_pos h1z_pos, sq_nonneg z]
      have hrew_z : Real.log (a0 / A1) + δ_a = (Real.log (1 + z) - z) + (a0 / A1 - (1 - δ_a)) := by
        have hz1 : 1 + z = a0 / A1 := by dsimp only [z]; ring
        rw [hz1]; dsimp only [z]; ring
      rw [hrew_z]
      have htri := abs_add_le (Real.log (1 + z) - z) (a0 / A1 - (1 - δ_a))
      have hz_le : |z| ≤ |a0 / A1 - (1 - δ_a)| + |δ_a| := by
        have := abs_sub_le (a0 / A1) (1 - δ_a) 1
        have hsub : (1 - δ_a) - 1 = -δ_a := by ring
        rw [hsub, abs_neg] at this; exact this
      have h2z2 : 2 * z ^ 2 ≤ ε_f / 100 / L := by
        have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL1000])
        have hδ_bound : |δ_a| ≤ (2 * Real.log L + |C₀|) / L := by
          dsimp only [δ_a]; rw [abs_div, abs_of_pos hL_pos]
          refine div_le_div_of_nonneg_right ?_ hL_pos.le
          have h2logL_nn : 0 ≤ 2 * Real.log L := by linarith only [hlogL_nn]
          have h1' := abs_add_le (2 * Real.log L) C₀
          rw [abs_of_nonneg h2logL_nn] at h1'; exact h1'
        have hz_ub : |z| ≤ (3 * Real.log L + |C₀| + 1) / L := by
          have h1 : ε_f / 100 / L ≤ 1 / L := div_le_div_of_nonneg_right (by linarith only [hεf_le]) hL_pos.le
          have h2 : (2 * Real.log L + |C₀|) / L + 1 / L = (2 * Real.log L + |C₀| + 1) / L := by ring
          have h3 : (2 * Real.log L + |C₀| + 1) / L ≤ (3 * Real.log L + |C₀| + 1) / L :=
            div_le_div_of_nonneg_right (by linarith only [hlogL_nn]) hL_pos.le
          linarith only [hz_le, hratio_a0, hδ_bound, h1, h2, h3]
        have hsq : z ^ 2 ≤ ((3 * Real.log L + |C₀| + 1) / L) ^ 2 := by
          rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz_ub 2
        have hnum : (3 * Real.log L + |C₀| + 1) ^ 2 ≤ 18 * (Real.log L) ^ 2 + 2 * (|C₀| + 1) ^ 2 := by
          nlinarith only [sq_nonneg (3 * Real.log L - (|C₀| + 1))]
        have htA : 36 * (Real.log L) ^ 2 / L ^ 2 ≤ ε_f / 200 / L := by
          have h1 : 36 * ((Real.log L) ^ 2 / L) ≤ 36 * (ε_f / 10000) := by linarith only [hll2n]
          have h2 := div_le_div_of_nonneg_right h1 hL_pos.le
          have hrew1 : 36 * ((Real.log L) ^ 2 / L) / L = 36 * (Real.log L) ^ 2 / L ^ 2 := by ring
          have hrew2 : 36 * (ε_f / 10000) / L ≤ ε_f / 200 / L :=
            div_le_div_of_nonneg_right (by linarith only [hεf0]) hL_pos.le
          linarith only [h2, hrew1, hrew2]
        have htB : 4 * (|C₀| + 1) ^ 2 / L ^ 2 ≤ ε_f / 200 / L := by
          have hc_bound : |C₀| + 1 ≤ 5 := by
            have h2c_lo : (1 / 2 : ℝ) ≤ 2 / c := (le_div_iff₀ hc0).mpr (by linarith only [hc4])
            have h2c_hi : 2 / c ≤ 1 := (div_le_one hc0).mpr (by linarith only [hc2])
            have hlog_hi : Real.log (2 / c) ≤ 0 := Real.log_nonpos (by positivity) h2c_hi
            have hlog_lo : -1 ≤ Real.log (2 / c) := by
              have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) h2c_lo
              rw [one_div, Real.log_inv] at h1
              linarith [Real.log_two_lt_d9]
            have hC_abs : |C₀| ≤ 2 := abs_le.mpr ⟨by dsimp only [C₀]; linarith only [hlog_lo, hc2], by dsimp only [C₀]; linarith only [hlog_hi, hc4]⟩
            linarith only [hC_abs]
          have h1' : 4 * (|C₀| + 1) ^ 2 ≤ 100 := by nlinarith only [hc_bound, abs_nonneg C₀]
          have h3' : 20000 / ε_f ≤ L := by
            have := (div_le_iff₀ hεf0).mp hL_ε
            rw [div_le_iff₀ hεf0]
            nlinarith only [this, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
          have h2' : 100 / L ^ 2 ≤ ε_f / 200 / L := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hL_pos]
            have h4' := (div_le_iff₀ hεf0).mp h3'
            nlinarith only [h4', hL_pos, hεf0]
          exact le_trans (div_le_div_of_nonneg_right h1' (sq_nonneg L)) h2'
        have hstep : 2 * ((3 * Real.log L + |C₀| + 1) / L) ^ 2
            ≤ 36 * (Real.log L) ^ 2 / L ^ 2 + 4 * (|C₀| + 1) ^ 2 / L ^ 2 := by
          rw [div_pow, ← mul_div_assoc, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith only [hnum]) (sq_nonneg L)
        have h2sq : 2 * z ^ 2 ≤ 2 * ((3 * Real.log L + |C₀| + 1) / L) ^ 2 := by linarith only [hsq]
        have hsum_eps : ε_f / 200 / L + ε_f / 200 / L = ε_f / 100 / L := by ring
        linarith only [h2sq, hstep, htA, htB, hsum_eps]
      have hcomb : ε_f / 100 / L + ε_f / 100 / L ≤ ε_f * c / (10 * L) := by
        have h1 : ε_f / 100 / L + ε_f / 100 / L = ε_f * (1 / 50) / L := by ring
        have h2 : ε_f * c / (10 * L) = ε_f * (c / 10) / L := by ring
        rw [h1, h2]
        refine div_le_div_of_nonneg_right ?_ hL_pos.le
        nlinarith only [hc2, hεf0]
      linarith only [htri, hlog_z, h2z2, hratio_a0, hcomb]
    -- Bounds on `log E[I_b]` for any `10 ≤ b ≤ 2 * A1`:
    have ha_ge10 : 10 ≤ a := Nat.le_floor (by push_cast; linarith only [ha0_ge10])
    have ha_le_a0 : (a : ℝ) ≤ a0 := Nat.floor_le ha0_pos.le
    have ha_hi : (a : ℝ) ≤ (5 / 4 : ℝ) * A1 := le_trans ha_le_a0 ha0_hi
    have hA1_n : (2 * A1) ^ 2 ≤ (n : ℝ) / 4 := by
      have h1 : (2 * A1) ^ 2 ≤ 4 * L ^ 4 := by
        dsimp only [A1]
        have h2c : 2 / c ≤ 1 := (div_le_one hc0).mpr (by linarith only [hc2])
        have h4 : 0 ≤ 2 / c := by positivity
        have hsq2c : (2 / c) ^ 2 ≤ 1 := by nlinarith only [h2c, h4]
        have hrew : (2 * ((2 / c) * L ^ 2)) ^ 2 = 4 * (2 / c) ^ 2 * L ^ 4 := by ring
        nlinarith only [hrew, hsq2c, pow_nonneg hL_pos.le 4]
      have h2 : 16 * L ^ 4 ≤ L ^ 6 := by
        have hL2 : 16 ≤ L ^ 2 := by nlinarith only [hL1000]
        have hrew : L ^ 6 = L ^ 2 * L ^ 4 := by ring
        nlinarith only [hL2, hrew, pow_nonneg hL_pos.le 4]
      dsimp only [L] at h1 h2 ⊢; linarith only [h1, h2, hlog6]
    have hlog_EI_bounds : ∀ b : ℕ, 10 ≤ b → (b : ℝ) ≤ 2 * A1 →
        (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) - Real.log (b : ℝ) - 4
          ≤ Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ))) ∧
        Real.log (gnpExp n p (fun G => (indepSetCount G b : ℝ)))
          ≤ (b : ℝ) * (L - Real.log (b : ℝ) + 1 - q * ((b : ℝ) - 1) / 2) := by
      intro b hb10 hb_hi
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hb_le_n2 : 2 * (b : ℝ) ≤ (n : ℝ) := by
        have h1 : (b : ℝ) ^ 2 ≤ (n : ℝ) / 4 := le_trans (pow_le_pow_left₀ hb_pos.le hb_hi 2) hA1_n
        have h2 : (10 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb10
        nlinarith only [h1, h2]
      have hbn : b ≤ n := by
        have hR : (b : ℝ) ≤ (n : ℝ) := by linarith only [hb_le_n2, hb_pos]
        exact_mod_cast hR
      rw [gnpExp_indepSetCount]
      have hch_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
      have hpow_pos : 0 < (1 - p) ^ (b.choose 2) := pow_pos h1p_pos _
      rw [Real.log_mul hch_pos.ne' hpow_pos.ne', Real.log_pow]
      have hch2_eq : (b.choose 2 : ℝ) * Real.log (1 - p) = -(q * ((b : ℝ) - 1) / 2 * (b : ℝ)) := by
        rw [choose_two_cast]; dsimp only [q]; ring
      rw [hch2_eq]
      -- Upper and lower bounds on `log (n.choose b)`:
      have hch_ub : (n.choose b : ℝ) ≤ (n : ℝ) ^ b / (b.factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hbn
        have hdesc : n.descFactorial b ≤ n ^ b := Nat.descFactorial_le_pow n b
        have h1 : n.choose b * b.factorial = n.descFactorial b := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        have h2 : (n.choose b : ℝ) * (b.factorial : ℝ) ≤ (n : ℝ) ^ b := by exact_mod_cast h1.le.trans hdesc
        exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos b))).mpr h2
      have hfac_lb : ((b : ℝ) / Real.exp 1) ^ b ≤ (b.factorial : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg hb_pos.le (b + 1)
        have hmem := Finset.single_le_sum (f := fun j => (b : ℝ) ^ j / (j.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self b))
        have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos b))).mp (le_trans hmem hs)
        rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
        linarith only [h1, mul_comm (b.factorial : ℝ) (Real.exp (b : ℝ))]
      have hfac_ub : (b.factorial : ℝ) ≤ Real.exp 1 * (b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b := by
        have hind2 : ∀ m : ℕ, 1 ≤ m → (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp [Real.exp_ne_zero]
          | succ m hm ih =>
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have he_pow : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
              have hlog : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
                have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
                rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
                rw [Real.log_div hm1_pos.ne' hm_pos.ne']
                have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
                  push_cast; field_simp [hm1_pos.ne']; ring
                linarith only [h1, h2]
              have hmul := mul_le_mul_of_nonneg_left hlog hm1_pos.le
              rw [mul_one_div_cancel hm1_pos.ne'] at hmul
              have hexp := Real.exp_le_exp.mpr hmul
              rwa [← Real.log_pow, Real.exp_log (pow_pos (div_pos hm1_pos hm_pos) _)] at hexp
            rw [Nat.factorial_succ, Nat.cast_mul]
            calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
                ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
                  mul_le_mul_of_nonneg_left ih hm1_pos.le
              _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ (m + 1) * Real.exp 1) := by
                  rw [pow_succ]; field_simp [(Real.exp_pos 1).ne']
              _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / Real.exp 1) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1)) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_pow (by positivity)) (by positivity)
              _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
                  congr 1; rw [← mul_pow]; congr 1; field_simp [hm_pos.ne', (Real.exp_pos 1).ne']
        exact hind2 b (by omega)
      constructor
      · -- Lower bound on `log (n.choose b)` via `(n - b)^b / b! ≤ n.choose b`:
        have hch_lb : ((n - b : ℕ) : ℝ) ^ b / (b.factorial : ℝ) ≤ (n.choose b : ℝ) := by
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
          have h3 : ((n - b : ℕ) : ℝ) ^ b ≤ (n.choose b : ℝ) * (b.factorial : ℝ) := by
            exact_mod_cast h1.trans_eq h2
          exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos b))).mpr h3
        have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by
          rw [Nat.cast_sub hbn]; linarith only [hb_le_n2, hb_pos]
        have hlog_nb : (b : ℝ) * Real.log ((n - b : ℕ) : ℝ) ≥ (b : ℝ) * L - 1 := by
          rw [Nat.cast_sub hbn]
          have hratio : ((n : ℝ) - (b : ℝ)) / (n : ℝ) = 1 - (b : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
          have h1 : Real.log ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ≤ (n : ℝ) / ((n : ℝ) - (b : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hn_pos (by linarith only [hb_le_n2, hb_pos]))
          rw [Real.log_div hn_pos.ne' (by linarith only [hb_le_n2, hb_pos])] at h1
          have h2 : (n : ℝ) / ((n : ℝ) - (b : ℝ)) - 1 = (b : ℝ) / ((n : ℝ) - (b : ℝ)) := by
            have hne : (n : ℝ) - (b : ℝ) ≠ 0 := by linarith only [hb_le_n2, hb_pos]
            rw [sub_eq_iff_eq_add, div_add_one hne]; congr 1; ring
          have h3 : (b : ℝ) / ((n : ℝ) - (b : ℝ)) ≤ 2 * (b : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (by linarith only [hb_le_n2, hb_pos]) hn_pos]; nlinarith only [hb_le_n2, hb_pos]
          have h4 : (b : ℝ) * (2 * (b : ℝ) / (n : ℝ)) ≤ 1 := by
            have hsq : (b : ℝ) ^ 2 ≤ (n : ℝ) / 4 := le_trans (pow_le_pow_left₀ hb_pos.le hb_hi 2) hA1_n
            rw [mul_div_assoc', div_le_one hn_pos]; nlinarith only [hsq]
          have h13 : Real.log (n : ℝ) - Real.log ((n : ℝ) - (b : ℝ)) ≤ 2 * (b : ℝ) / (n : ℝ) := by
            linarith only [h1, h2, h3]
          have hmul := mul_le_mul_of_nonneg_left h13 hb_pos.le
          rw [mul_sub] at hmul
          dsimp only [L]; linarith only [hmul, h4]
        have hlog_ch := Real.log_le_log (div_pos (pow_pos hnb_pos b) (Nat.cast_pos.mpr (Nat.factorial_pos b))) hch_lb
        rw [Real.log_div (pow_pos hnb_pos b).ne' (Nat.cast_pos.mpr (Nat.factorial_pos b)).ne', Real.log_pow] at hlog_ch
        have hlog_fac := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos b)) hfac_ub
        rw [Real.log_mul (mul_pos (Real.exp_pos 1) hb_pos).ne' (pow_pos (div_pos hb_pos (Real.exp_pos 1)) b).ne',
          Real.log_mul (Real.exp_pos 1).ne' hb_pos.ne', Real.log_exp, Real.log_pow,
          Real.log_div hb_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_fac
        linarith only [hlog_ch, hlog_nb, hlog_fac]
      · -- Upper bound on `log (n.choose b)`:
        have h1 : (n.choose b : ℝ) ≤ (n : ℝ) ^ b / ((b : ℝ) / Real.exp 1) ^ b :=
          le_trans hch_ub (div_le_div_of_nonneg_left (pow_nonneg hn_pos.le b) (pow_pos (div_pos hb_pos (Real.exp_pos 1)) b) hfac_lb)
        have hlog := Real.log_le_log hch_pos h1
        rw [Real.log_div (pow_pos hn_pos b).ne' (pow_pos (div_pos hb_pos (Real.exp_pos 1)) b).ne',
          Real.log_pow, Real.log_pow, Real.log_div hb_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
        dsimp only [L]; linarith only [hlog]
    -- Show `E[I_a] ≥ 1` and `E[I_{a+1}] < (omegaSeq c n)⁻¹`, hence `alphaPlus c n = a`!
    have hf_lo : u ≤ f := hSn.1
    have hf_hi : f ≤ v := hSn.2
    have hlog_a_diff : Real.log a0 - Real.log (a : ℝ) ≤ 2 / (a : ℝ) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      rw [← Real.log_div ha0_pos.ne' ha_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha0_pos ha_pos)
      have h2 : a0 / (a : ℝ) - 1 = f / (a : ℝ) := by
        have hfl : (a : ℝ) + f = a0 := by
          dsimp only [a, f]
          have hfl' : ⌊a0⌋ = (Nat.floor a0 : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ha0_pos.le, by exact_mod_cast Nat.lt_floor_add_one a0⟩
          rw [Int.fract, hfl']; push_cast; ring
        field_simp [ha_pos.ne']; linarith only [hfl]
      have h3 : f / (a : ℝ) ≤ 2 / (a : ℝ) := div_le_div_of_nonneg_right (by linarith only [hf_hi, hv1]) ha_pos.le
      linarith only [h1, h2, h3]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hfl_eq : (a : ℝ) + f = a0 := by
      dsimp only [a, f]
      have hfl : ⌊a0⌋ = (Nat.floor a0 : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ha0_pos.le, by exact_mod_cast Nat.lt_floor_add_one a0⟩
      rw [Int.fract, hfl]; push_cast; ring
    have ha_lo : (1 / 2 : ℝ) * A1 ≤ (a : ℝ) := by
      have : (1 : ℝ) ≤ (1 / 4 : ℝ) * A1 := by linarith only [ha0_ge10, ha0_hi]
      linarith only [ha0_lo, hfl_eq, hf_hi, hv1, this]
    have hqa0_close : |q * a0 / 2 - L| ≤ (ε_f / 4) * L := by
      have h1 : q * a0 / 2 = q * (a0 - 1) / 2 + q / 2 := by ring
      have h2 := (abs_le.mp hlog_err)
      have hlog_a0 : Real.log a0 ≤ (ε_f / 16) * L := by
        have ha0_le_L2 : a0 ≤ 2 * L ^ 2 := by
          dsimp only [A1] at ha0_hi
          have : 2 / c ≤ 1 := (div_le_one hc0).mpr (by linarith only [hc2])
          nlinarith only [ha0_hi, this, sq_nonneg L]
        have hl := Real.log_le_log ha0_pos ha0_le_L2
        rw [Real.log_mul (by norm_num) (pow_pos hL_pos 2).ne', Real.log_pow] at hl
        push_cast at hl
        have h1' : 2 * Real.log L ≤ (ε_f / 500) * L := by
          have := (div_le_iff₀ hL_pos).mp hlogL_div; linarith only [this]
        have h2' : Real.log 2 ≤ (ε_f / 1000) * L := by
          have := (div_le_iff₀ hL_pos).mp hC0_L
          linarith [Real.log_two_lt_d9, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0, hεf0, hL_pos]
        nlinarith only [hl, h1', h2', hεf0, hL_pos]
      have hlog_a0_nn : 0 ≤ Real.log a0 := Real.log_nonneg (by linarith only [ha0_ge10])
      have hq_le1 : q ≤ 1 := by
        have : p + p ^ 2 / 2 + p ^ 3 ≤ 1 := by nlinarith only [hp_sm, hp_pos]
        linarith only [hq_tight.2, this]
      have h1_le : 2 + ε_f * c / (10 * L) ≤ (ε_f / 16) * L := by
        have := (div_le_iff₀ hL_pos).mp hC0_L
        have hce : ε_f * c / (10 * L) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hεf_le, hL_1000c, hc0]
        nlinarith only [this, hce, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0, hεf0, hL_pos]
      rw [h1, abs_le]; constructor <;> linarith only [h2.1, h2.2, hlog_a0, hlog_a0_nn, hq_pos, hq_le1, h1_le]
    -- `log E[I_a] ≥ 0` (so `E[I_a] ≥ 1`):
    have hEI_a_ge1 : 1 ≤ gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
      have hlo := (hlog_EI_bounds a ha_ge10 (by linarith only [ha_hi, hA1_pos])).1
      have hbr_lb : q * f / 2 - ε_f * c / (10 * L) ≤ L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2 := by
        have h1 : -(ε_f * c / (10 * L)) ≤ L - Real.log a0 + 1 - q * (a0 - 1) / 2 := (abs_le.mp hlog_err).1
        have h2 : Real.log (a : ℝ) ≤ Real.log a0 := Real.log_le_log ha_pos ha_le_a0
        have h3 : q * (a0 - 1) / 2 - q * ((a : ℝ) - 1) / 2 = q * f / 2 := by rw [← hfl_eq]; ring
        linarith only [h1, h2, h3]
      have hqa_ge : (1 / 2 : ℝ) * L ≤ (a : ℝ) * q / 2 := by
        have h1 : (1 - ε_f / 4) * L ≤ q * a0 / 2 := by linarith only [(abs_le.mp hqa0_close).1]
        have hq_le1 : q ≤ 1 := by
          have : p + p ^ 2 / 2 + p ^ 3 ≤ 1 := by nlinarith only [hp_sm, hp_pos]
          linarith only [hq_tight.2, this]
        have h2 : q * f / 2 ≤ 1 := by nlinarith only [hq_le1, hq_pos, hf_hi, hv1, hf_lo, hu0]
        have h3 : q * a0 / 2 - (a : ℝ) * q / 2 = q * f / 2 := by rw [← hfl_eq]; ring
        nlinarith only [h1, h2, h3, hεf_le, hL1000]
      have ha_qf_lb : (u / 2) * L ≤ (a : ℝ) * (q * f / 2) := by
        have h1 := mul_le_mul hqa_ge hf_lo hu0.le (by positivity)
        have hrew : (a : ℝ) * q / 2 * f = (a : ℝ) * (q * f / 2) := by ring
        linarith only [h1, hrew]
      have ha_err : (a : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
        have h1 := mul_le_mul_of_nonneg_right ha_hi (by positivity : 0 ≤ ε_f * c / (10 * L))
        have hcan : (5 / 4 : ℝ) * A1 * (ε_f * c / (10 * L)) = (1 / 4 : ℝ) * (ε_f * L) := by
          dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']; ring
        linarith only [h1, hcan, show (0 : ℝ) ≤ ε_f * L by positivity]
      have hlog_a_le : Real.log (a : ℝ) + 4 ≤ (u / 8) * L := by
        have ha_le_L2 : (a : ℝ) ≤ 2 * L ^ 2 := by
          dsimp only [A1] at ha_hi
          have : 2 / c ≤ 1 := (div_le_one hc0).mpr (by linarith only [hc2])
          nlinarith only [ha_hi, this, sq_nonneg L]
        have hl := Real.log_le_log ha_pos ha_le_L2
        rw [Real.log_mul (by norm_num) (pow_pos hL_pos 2).ne', Real.log_pow] at hl; push_cast at hl
        have h1' : 2 * Real.log L ≤ (ε_f / 500) * L := by linarith only [(div_le_iff₀ hL_pos).mp hlogL_div]
        have h2' : Real.log 2 + 4 ≤ (ε_f / 200) * L := by
          have := (div_le_iff₀ hL_pos).mp hC0_L
          linarith [Real.log_two_lt_d9, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0, hεf0, hL_pos]
        have hεu : ε_f ≤ u / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
        nlinarith only [hl, h1', h2', hεu, hεf0, hL_pos]
      have hmul := mul_le_mul_of_nonneg_left hbr_lb ha_pos.le
      have hεu : ε_f ≤ u / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hlog_ge0 : 0 ≤ Real.log (gnpExp n p (fun G => (indepSetCount G a : ℝ))) := by
        nlinarith only [hlo, hmul, ha_qf_lb, ha_err, hlog_a_le, hεu, hL_pos, hu0]
      have hEI_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) := by
        rw [gnpExp_indepSetCount]
        have han : a ≤ n := by
          have h1 : (a : ℝ) ^ 2 ≤ (n : ℝ) / 4 := le_trans (pow_le_pow_left₀ ha_pos.le (by linarith only [ha_hi, hA1_pos]) 2) hA1_n
          have h2 : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge10
          exact_mod_cast (show (a : ℝ) ≤ (n : ℝ) by nlinarith only [h1, h2])
        exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos han)) (pow_pos h1p_pos _)
      have := Real.exp_le_exp.mpr hlog_ge0
      rwa [Real.exp_zero, Real.exp_log hEI_pos] at this
    -- Show `E[I_{a+1}] < (omegaSeq c n)⁻¹`:
    have hEI_a1_lt : gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) < (omegaSeq c n)⁻¹ := by
      have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ 2 * A1 := by
        push_cast; linarith only [ha_hi, ha0_ge10, ha0_hi]
      have hhi := (hlog_EI_bounds (a + 1) (by omega) ha1_le).2
      have hbr_ub : L - Real.log ((a + 1 : ℕ) : ℝ) + 1 - q * (((a + 1 : ℕ) : ℝ) - 1) / 2
          ≤ -q * (1 - f) / 2 + ε_f * c / (10 * L) := by
        have h1 : L - Real.log a0 + 1 - q * (a0 - 1) / 2 ≤ ε_f * c / (10 * L) := (abs_le.mp hlog_err).2
        have h2 : Real.log a0 ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
          Real.log_le_log ha0_pos (by push_cast; linarith only [hfl_eq, hf_hi, hv1])
        have h3 : q * (a0 - 1) / 2 - q * (((a + 1 : ℕ) : ℝ) - 1) / 2 = -q * (1 - f) / 2 := by
          push_cast; rw [← hfl_eq]; ring
        linarith only [h1, h2, h3]
      have hqa1_ge : (1 / 2 : ℝ) * L ≤ ((a + 1 : ℕ) : ℝ) * q / 2 := by
        have h1 : (1 - ε_f / 4) * L ≤ q * a0 / 2 := by linarith only [(abs_le.mp hqa0_close).1]
        have h2 : a0 ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith only [hfl_eq, hf_hi, hv1]
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ q / 2 by positivity)
        nlinarith only [h1, h3, hεf_le, hL1000, show a0 * (q / 2) = q * a0 / 2 by ring,
          show ((a + 1 : ℕ) : ℝ) * (q / 2) = ((a + 1 : ℕ) : ℝ) * q / 2 by ring]
      have ha1_err : ((a + 1 : ℕ) : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
        have h1 : ((a + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A1 := by push_cast; linarith only [ha_hi, ha0_ge10, ha0_hi]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε_f * c / (10 * L))
        have hcan : (3 / 2 : ℝ) * A1 * (ε_f * c / (10 * L)) = (3 / 10 : ℝ) * (ε_f * L) := by
          dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']
        linarith only [h2, hcan, show (0 : ℝ) ≤ ε_f * L by positivity]
      have hmul := mul_le_mul_of_nonneg_left hbr_ub (by positivity : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ))
      have h1mf : 1 - v ≤ 1 - f := by linarith only [hf_hi]
      have hεv : ε_f ≤ (1 - v) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hneg_term : ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2) ≤ -((1 - v) / 2) * L := by
        have h1 := mul_le_mul hqa1_ge h1mf (by linarith only [hv1]) (by positivity)
        have hrew : ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2) = -(((a + 1 : ℕ) : ℝ) * q / 2 * (1 - f)) := by ring
        linarith only [h1, hrew]
      have hlog_neg : Real.log (gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ))) ≤ -((1 - v) / 4) * L := by
        have hrew : ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2 + ε_f * c / (10 * L))
            = ((a + 1 : ℕ) : ℝ) * (-q * (1 - f) / 2) + ((a + 1 : ℕ) : ℝ) * (ε_f * c / (10 * L)) := by ring
        nlinarith only [hhi, hmul, hrew, hneg_term, ha1_err, hεv, hL_pos, hv1]
      have hω_le : Real.log (omegaSeq c n) < ((1 - v) / 4) * L := by
        -- `omegaSeq c n ≤ Real.log L ≤ (ε_f / 500) * L < ((1 - v) / 4) * L`!
        have hω_ub : omegaSeq c n ≤ L := by
          unfold omegaSeq
          refine le_trans (min_le_left _ _) ?_
          exact Real.log_le_self hL_pos.le
        have h1 := Real.log_le_log (by linarith only [hω2]) hω_ub
        have h2 : Real.log L ≤ (ε_f / 1000) * L := by linarith only [(div_le_iff₀ hL_pos).mp hlogL_div]
        nlinarith only [h1, h2, hεv, hL_pos, hv1]
      have hEI1_pos : 0 < gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ)) := by
        rw [gnpExp_indepSetCount]
        have ha1n : a + 1 ≤ n := by
          have h1 : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) / 4 := le_trans (pow_le_pow_left₀ (by positivity) ha1_le 2) hA1_n
          have h2 : (10 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ a + 1 by omega)
          exact_mod_cast (show ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) by nlinarith only [h1, h2])
        exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ha1n)) (pow_pos h1p_pos _)
      have hlt_log : Real.log (gnpExp n p (fun G => (indepSetCount G (a + 1) : ℝ))) < Real.log ((omegaSeq c n)⁻¹) := by
        rw [Real.log_inv]; linarith only [hlog_neg, hω_le]
      have := Real.exp_lt_exp.mpr hlt_log
      rwa [Real.exp_log hEI1_pos, Real.exp_log (inv_pos.mpr (by linarith only [hω2]))] at this
    -- Deduce `alphaPlus c n = a` via monotonicity of `E[I_b]` for `q * b ≥ 1.5 * L`:
    have hdec_from : ∀ b : ℕ, (15 / 10 : ℝ) * L ≤ q * (b : ℝ) → b + 1 ≤ n →
        gnpExp n p (fun G => (indepSetCount G (b + 1) : ℝ))
          ≤ gnpExp n p (fun G => (indepSetCount G b : ℝ)) := by
      intro b hqb hbn
      rw [gnpExp_indepSetCount, gnpExp_indepSetCount]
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
          have : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b + 1 by omega)
          have hnb : ((n - b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n b
          nlinarith only [hnb, this]
        have h2 : (1 - p) ^ b ≤ 1 / (n : ℝ) := by
          have h1p_e : (1 - p) ^ b = Real.exp (-q * (b : ℝ)) := by
            rw [← Real.exp_log (pow_pos h1p_pos b), Real.log_pow]; congr 1; dsimp only [q]; ring
          rw [h1p_e]
          calc Real.exp (-q * (b : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith only [hqb, hL_pos])
            _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
        calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b
            ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul h1 h2 (pow_nonneg h1p_pos.le _) hn_pos.le
          _ = 1 := by field_simp [hn_pos.ne']
      have hnn : 0 ≤ (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1p_pos.le _)
      calc ((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (n.choose b : ℝ) * ((1 - p) ^ b * (1 - p) ^ (b.choose 2))
          = (((n - b : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) * (1 - p) ^ b) * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := by ring
        _ ≤ 1 * ((n.choose b : ℝ) * (1 - p) ^ (b.choose 2)) := mul_le_mul_of_nonneg_right hfac_le1 hnn
        _ = (n.choose b : ℝ) * (1 - p) ^ (b.choose 2) := one_mul _
    have hdec_chain : ∀ b₁ b₂ : ℕ, (15 / 10 : ℝ) * L ≤ q * (b₁ : ℝ) → b₁ ≤ b₂ → b₂ ≤ n →
        gnpExp n p (fun G => (indepSetCount G b₂ : ℝ)) ≤ gnpExp n p (fun G => (indepSetCount G b₁ : ℝ)) := by
      intro b₁ b₂ hqb h12 hb2n
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
      induction d with
      | zero => simp
      | succ d ih =>
        have hqb' : (15 / 10 : ℝ) * L ≤ q * ((b₁ + d : ℕ) : ℝ) := by
          have : (b₁ : ℝ) ≤ ((b₁ + d : ℕ) : ℝ) := by exact_mod_cast (show b₁ ≤ b₁ + d by omega)
          nlinarith only [hqb, this, hq_pos]
        exact le_trans (hdec_from (b₁ + d) hqb' (by omega)) (ih (by omega) (by omega))
    have hqa1_15 : (15 / 10 : ℝ) * L ≤ q * ((a + 1 : ℕ) : ℝ) := by
      have h1 : (1 - ε_f / 4) * L ≤ q * a0 / 2 := by linarith only [(abs_le.mp hqa0_close).1]
      have h2 : a0 ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith only [hfl_eq, hf_hi, hv1]
      have h3 := mul_le_mul_of_nonneg_left h2 hq_pos.le
      nlinarith only [h1, h3, hεf_le, hL_pos]
    have hap_eq_a : alphaPlus c n = a := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hle := hdec_chain (a + 1) (alphaPlus c n) hqa1_15 hgt hspec.1
        linarith only [hspec.2.1, hEI_a1_lt, hle]
      · by_contra hlt; push Not at hlt
        have hqp_ap : (18 / 10 : ℝ) * L ≤ q * (alphaPlus c n : ℝ) := by
          have h1 := hasym.2.2.2.2.1; dsimp only [q, p, L]; linarith only [h1]
        have hqp_ap1 : (15 / 10 : ℝ) * L ≤ q * ((alphaPlus c n + 1 : ℕ) : ℝ) := by
          have : (alphaPlus c n : ℝ) ≤ ((alphaPlus c n + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith only [hqp_ap, this, hq_pos, hL_pos]
        have han : a ≤ n := by
          have h1 : (a : ℝ) ^ 2 ≤ (n : ℝ) / 4 := le_trans (pow_le_pow_left₀ ha_pos.le (by linarith only [ha_hi, hA1_pos]) 2) hA1_n
          have h2 : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge10
          exact_mod_cast (show (a : ℝ) ≤ (n : ℝ) by nlinarith only [h1, h2])
        have hle := hdec_chain (alphaPlus c n + 1) a hqp_ap1 hlt han
        have hω_inv_le1 : (omegaSeq c n)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith only [hω2])).mpr (by linarith only [hω2])
        linarith only [hEI_a_ge1, hspec.2.2, hω_inv_le1, hle]
    -- Upper bound `E[I_{alphaPlus c n}] ≤ n^(v + γ)` and plug into `h4`!
    have hEa_le : gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) ≤ (n : ℝ) ^ (v + γ) := by
      rw [hap_eq_a]
      have hhi := (hlog_EI_bounds a ha_ge10 (by linarith only [ha_hi, hA1_pos])).2
      have hEI_pos : 0 < gnpExp n p (fun G => (indepSetCount G a : ℝ)) := lt_of_lt_of_le zero_lt_one hEI_a_ge1
      rw [← Real.exp_log hEI_pos, Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hbr_ub : L - Real.log (a : ℝ) + 1 - q * ((a : ℝ) - 1) / 2
          ≤ q * f / 2 + 2 / (a : ℝ) + ε_f * c / (10 * L) := by
        have h1 : L - Real.log a0 + 1 - q * (a0 - 1) / 2 ≤ ε_f * c / (10 * L) := (abs_le.mp hlog_err).2
        have h2 : q * (a0 - 1) / 2 - q * ((a : ℝ) - 1) / 2 = q * f / 2 := by rw [← hfl_eq]; ring
        linarith only [h1, h2, hlog_a_diff]
      have ha_mul := mul_le_mul_of_nonneg_left hbr_ub ha_pos.le
      have ha_qf_ub : (a : ℝ) * (q * f / 2) ≤ (v + ε_f / 4) * L := by
        have hqa_le : (a : ℝ) * q / 2 ≤ (1 + ε_f / 4) * L := by
          have h1 : q * a0 / 2 ≤ (1 + ε_f / 4) * L := by linarith only [(abs_le.mp hqa0_close).2]
          nlinarith only [ha_le_a0, hq_pos, h1]
        have hmul := mul_le_mul hqa_le hf_hi (by linarith only [hf_lo, hu0]) (by positivity)
        have hrew : (a : ℝ) * q / 2 * f = (a : ℝ) * (q * f / 2) := by ring
        nlinarith only [hmul, hrew, hv1, show (0 : ℝ) ≤ ε_f * L by positivity]
      have ha_2a : (a : ℝ) * (2 / (a : ℝ)) = 2 := by field_simp [ha_pos.ne']
      have ha_err : (a : ℝ) * (ε_f * c / (10 * L)) ≤ ε_f * L / 2 := by
        have h1 := mul_le_mul_of_nonneg_right ha_hi (by positivity : 0 ≤ ε_f * c / (10 * L))
        have hcan : (5 / 4 : ℝ) * A1 * (ε_f * c / (10 * L)) = (1 / 4 : ℝ) * (ε_f * L) := by
          dsimp only [A1]; field_simp [hc0.ne', hL_pos.ne']; ring
        linarith only [h1, hcan, show (0 : ℝ) ≤ ε_f * L by positivity]
      have h2_le : 2 ≤ ε_f * L / 4 := by
        have := (div_le_iff₀ hL_pos).mp hC0_L
        linarith only [this, abs_nonneg C₀, abs_nonneg (Real.log (2 / c)), hc0]
      have hε_γ : 4 * ε_f ≤ γ := by have := min_le_right (min (u / 4) ((1 - v) / 4)) (γ / 4); linarith
      have hrew_mul : (a : ℝ) * (q * f / 2 + 2 / (a : ℝ) + ε_f * c / (10 * L))
          = (a : ℝ) * (q * f / 2) + (a : ℝ) * (2 / (a : ℝ)) + (a : ℝ) * (ε_f * c / (10 * L)) := by ring
      dsimp only [L] at ha_qf_ub ha_err h2_le hL_pos hhi ⊢
      nlinarith only [hhi, ha_mul, hrew_mul, ha_qf_ub, ha_2a, ha_err, h2_le, hε_γ, hL_pos]
    have hEa_pos : 0 < gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) :=
      lt_of_lt_of_le (inv_pos.mpr (by linarith only [hω2])) hspec.2.1
    have hstep : (n : ℝ) ^ (δ / 8)
        ≤ (n : ℝ) ^ (2 - 4 / c - δ / 8)
            / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) := by
      calc (n : ℝ) ^ (δ / 8)
          = (n : ℝ) ^ (2 - 4 / c - δ / 8) / (n : ℝ) ^ (v + γ) := by
              rw [← Real.rpow_sub hn_pos]; congr 1; dsimp only [v, γ]; ring
        _ ≤ (n : ℝ) ^ (2 - 4 / c - δ / 8)
              / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hEa_pos hEa_le
    exact le_trans hstep h4

end ChiGnpE2E
