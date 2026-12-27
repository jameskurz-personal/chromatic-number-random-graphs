module

public import ChiGnpE2E.Theorem11cAnd14bGnpExt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Paper 13 v3 — Resolution of Open Problem 3: Regime C Quantitative Equidistribution (`Theorem14RegimeCEquidist`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Upgrades Theorem 1.4(b) in `G(n, p)` for logarithmic densities `p(n) = c / (log n)^α`
(`α > 1, c > 0` or `α = 1, 0 < c < 2`) from the v2 Regime C exceptional proportion
`O(1 / log s₀(N₀))` to the sharp bound **`O(1 / log N₀)`**, completely resolving Open Problem 3
of Paper 13 v2:

1. **`monotone_step_fract_bad_upper`**: Explicit quantitative upper bound on the number of
   integers `k ∈ [L, R)` whose fractional part `Int.fract (a k)` falls within `δ` of an integer,
   for any sequence `a : ℕ → ℝ` with uniform positive step bounds `d_min ≤ a(k + 1) - a(k) ≤ d_max`.
2. **`equitableSmoothPhi` & `equitableSmoothRoot`**: Exact smooth proxy
   `Φ(t, s) = (s - 1) * log t - (1 / 2) * log s - (s * (s - 1) / 2) * q(t * s)` for
   `(log Z_eq(n, m₀(n), k) - log C(k, n % k)) / k`, whose unique root `s*(k)` satisfies the explicit
   step bounds `(log k)^α / (12 * c * k) ≤ s*(k + 1) - s*(k) ≤ 12 * (α + 1) * (log k)^α / (c * k)`.
3. **`log_Z_eq_gnm_sub_log_choose_approx`**: Exact `O(k)` Stirling + hypergeometric approximation
   showing `|n / k - s*(k)| = O(1 / log a)` for every bad `n` in fiber `k`.
4. **`main_thm_1_4b_equitable_gnp_ae_one_point_log_sharp`**: On the `1 - O(1 / log a)` fraction of
   good `k`'s where `Int.fract (s*(k)) ∈ [δ, 1 - δ]`, every bad `n` in fiber `k` stays strictly away
   from multiples of `k` (`n % k + 1 ≥ k / log a` and `n % k + 1 < k`), forcing a strict drop of
   `(1 / 6) * log a` at every step and giving `|S_k| ≤ 20 * s_max / log a`. The `O(1 / log a)`
   exceptional `k`'s each satisfy `|S_k| ≤ s_max`, yielding total bad proportion **`O(1 / log N₀)`**!
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology

/-! ### Part 1: Quantitative Monotone-Step Fractional-Part Bad-Set Bound -/

/-- Explicit quantitative upper bound on how often a monotone-step sequence `a : ℕ → ℝ`
lands within distance `δ ∈ (0, 1/2)` of an integer on `[L, R)`:
`#{k ∈ [L, R) : fract(a k) < δ ∨ 1 - δ < fract(a k)} ≤ ((R - L) * d_max + 3) * (2 * δ / d_min + 1)`. -/
lemma monotone_step_fract_bad_upper {a : ℕ → ℝ} {L R : ℕ} {d_min d_max δ : ℝ}
    (hLR : L ≤ R) (hd_pos : 0 < d_min) (hd_le : d_min ≤ d_max)
    (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hstep : ∀ k, L ≤ k → k < R → d_min ≤ a (k + 1) - a k ∧ a (k + 1) - a k ≤ d_max) :
    (((Finset.Ico L R).filter (fun k => Int.fract (a k) < δ ∨ 1 - δ < Int.fract (a k))).card : ℝ)
      ≤ (((R - L : ℕ) : ℝ) * d_max + 3) * (2 * δ / d_min + 1) := by
  have hdmax_pos : 0 < d_max := lt_of_lt_of_le hd_pos hd_le
  have ha_ge_step : ∀ i j, L ≤ i → i ≤ j → j ≤ R →
      ((j - i : ℕ) : ℝ) * d_min ≤ a j - a i := by
    intro i j hi hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := (hstep (i + d) (by omega) (by omega)).1
      have hsub1 : i + (d + 1) - i = d + 1 := by omega
      have hsub2 : i + d - i = d := by omega
      rw [hsub1]; rw [hsub2] at h1
      have heq : i + (d + 1) = (i + d) + 1 := by omega
      rw [heq]; push_cast; linarith
  have ha_le_step : ∀ i j, L ≤ i → i ≤ j → j ≤ R →
      a j - a i ≤ ((j - i : ℕ) : ℝ) * d_max := by
    intro i j hi hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := (hstep (i + d) (by omega) (by omega)).2
      have hsub1 : i + (d + 1) - i = d + 1 := by omega
      have hsub2 : i + d - i = d := by omega
      rw [hsub1]; rw [hsub2] at h1
      have heq : i + (d + 1) = (i + d) + 1 := by omega
      rw [heq]; push_cast; linarith
  have ha_mono : ∀ i j, L ≤ i → i ≤ j → j ≤ R → a i ≤ a j := fun i j hi hij hj => by
    have h := ha_ge_step i j hi hij hj
    have hnn : 0 ≤ ((j - i : ℕ) : ℝ) * d_min := mul_nonneg (Nat.cast_nonneg _) hd_pos.le
    linarith
  set m_lo : ℤ := ⌊a L⌋
  set m_hi : ℤ := ⌈a R⌉
  set M_set : Finset ℤ := Finset.Icc m_lo m_hi
  set Bad := (Finset.Ico L R).filter (fun k => Int.fract (a k) < δ ∨ 1 - δ < Int.fract (a k))
  set Fiber : ℤ → Finset ℕ := fun m => (Finset.Ico L R).filter (fun k => |a k - (m : ℝ)| ≤ δ)
  have hsub : Bad ⊆ M_set.biUnion Fiber := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hIco, hfr⟩
    rcases Finset.mem_Ico.mp hIco with ⟨hLk, hkR⟩
    have haL : a L ≤ a k := ha_mono L k le_rfl hLk hkR.le
    have haR : a k ≤ a R := ha_mono k R hLk hkR.le le_rfl
    rcases hfr with hlt | hgt
    · refine Finset.mem_biUnion.mpr ⟨⌊a k⌋, Finset.mem_Icc.mpr ⟨Int.floor_mono haL, ?_⟩,
        Finset.mem_filter.mpr ⟨hIco, ?_⟩⟩
      · exact le_trans (Int.floor_mono haR) (Int.floor_le_ceil (a R))
      · have hfr_nn : 0 ≤ Int.fract (a k) := Int.fract_nonneg (a k)
        have hdef : a k - (⌊a k⌋ : ℝ) = Int.fract (a k) := rfl
        rw [hdef, abs_of_nonneg hfr_nn]; exact hlt.le
    · refine Finset.mem_biUnion.mpr ⟨⌊a k⌋ + 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_filter.mpr ⟨hIco, ?_⟩⟩
      · have hfl := Int.floor_mono haL; omega
      · have hfr_pos : 0 < Int.fract (a k) := by linarith
        have hlt_ak : (⌊a k⌋ : ℝ) < a k := by
          have : a k - (⌊a k⌋ : ℝ) = Int.fract (a k) := rfl; linarith
        have hlt_ceil : (⌊a k⌋ : ℝ) < (m_hi : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le hlt_ak haR) (Int.le_ceil (a R))
        have hlt_int : ⌊a k⌋ < m_hi := by exact_mod_cast hlt_ceil
        omega
      · have hfr_lt1 : Int.fract (a k) < 1 := Int.fract_lt_one (a k)
        have hdef : a k - ((⌊a k⌋ + 1 : ℤ) : ℝ) = Int.fract (a k) - 1 := by
          push_cast; unfold Int.fract; ring
        rw [hdef, abs_of_nonpos (by linarith)]; linarith
  have hfib_card : ∀ m ∈ M_set, ((Fiber m).card : ℝ) ≤ 2 * δ / d_min + 1 := by
    intro m _
    by_cases hne : (Fiber m).Nonempty
    · set k₁ := (Fiber m).min' hne
      set k₂ := (Fiber m).max' hne
      have hk1_mem := Finset.min'_mem (Fiber m) hne
      have hk2_mem := Finset.max'_mem (Fiber m) hne
      have hk1_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk1_mem).1
      have hk2_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hk2_mem).1
      have hk12 : k₁ ≤ k₂ := Finset.min'_le (Fiber m) k₂ hk2_mem
      have ha1 := abs_le.mp (Finset.mem_filter.mp hk1_mem).2
      have ha2 := abs_le.mp (Finset.mem_filter.mp hk2_mem).2
      have hstep12 := ha_ge_step k₁ k₂ hk1_Ico.1 hk12 hk2_Ico.2.le
      have hdiff_le : ((k₂ - k₁ : ℕ) : ℝ) * d_min ≤ 2 * δ := by linarith
      have hk21_le : ((k₂ - k₁ : ℕ) : ℝ) ≤ 2 * δ / d_min := (le_div_iff₀ hd_pos).mpr hdiff_le
      have hsub_Icc : Fiber m ⊆ Finset.Icc k₁ k₂ := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le (Fiber m) k hk, Finset.le_max' (Fiber m) k hk⟩
      have hcard_nat : (Fiber m).card ≤ k₂ - k₁ + 1 := by
        have h1 := Finset.card_le_card hsub_Icc
        rw [Nat.card_Icc] at h1; omega
      have hcard_R : ((Fiber m).card : ℝ) ≤ ((k₂ - k₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hM_card : (M_set.card : ℝ) ≤ ((R - L : ℕ) : ℝ) * d_max + 3 := by
    have hle_m : m_lo ≤ m_hi := le_trans (Int.floor_mono (ha_mono L R le_rfl hLR le_rfl)) (Int.floor_le_ceil (a R))
    have hcard_eq : (M_set.card : ℝ) = ((m_hi - m_lo + 1 : ℤ) : ℝ) := by
      have h1 : M_set.card = (m_hi + 1 - m_lo).toNat := Int.card_Icc m_lo m_hi
      rw [h1]
      have hnn : 0 ≤ m_hi + 1 - m_lo := by omega
      have hcast : ((m_hi + 1 - m_lo).toNat : ℤ) = m_hi + 1 - m_lo := Int.toNat_of_nonneg hnn
      have hR : (((m_hi + 1 - m_lo).toNat : ℕ) : ℝ) = ((m_hi + 1 - m_lo : ℤ) : ℝ) := by exact_mod_cast hcast
      rw [hR]; push_cast; ring
    rw [hcard_eq]; push_cast
    have h1 : (m_hi : ℝ) < a R + 1 := Int.ceil_lt_add_one (a R)
    have h2 : a L - 1 < (m_lo : ℝ) := Int.sub_one_lt_floor (a L)
    have h3 := ha_le_step L R le_rfl hLR le_rfl
    linarith
  have hcard_nat : Bad.card ≤ ∑ m ∈ M_set, (Fiber m).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard_R : (Bad.card : ℝ) ≤ ∑ m ∈ M_set, ((Fiber m).card : ℝ) := by exact_mod_cast hcard_nat
  have hsum_le : ∑ m ∈ M_set, ((Fiber m).card : ℝ) ≤ (M_set.card : ℝ) * (2 * δ / d_min + 1) := by
    calc ∑ m ∈ M_set, ((Fiber m).card : ℝ)
        ≤ ∑ _m ∈ M_set, (2 * δ / d_min + 1) := Finset.sum_le_sum hfib_card
      _ = (M_set.card : ℝ) * (2 * δ / d_min + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans hcard_R (le_trans hsum_le (mul_le_mul_of_nonneg_right hM_card (by positivity)))

/-- If `sStar ≥ 0` has fractional part in `[δ, 1 - δ]` and `|n / k - sStar| ≤ δ / 2` with
`2 ≤ (δ / 2) * k`, then `n % k` stays strictly away from both `0` and `k - 1`:
`n % k + 1 < k` and `(δ / 2) * k ≤ n % k + 1`. -/
lemma fract_away_from_int_imp_mod_bounds {n k : ℕ} {sStar δ : ℝ}
    (hk1 : 1 ≤ k) (_hδ0 : 0 < δ) (_hδ_half : δ < 1 / 2) (hs_nn : 0 ≤ sStar)
    (hfract_lo : δ ≤ Int.fract sStar) (hfract_hi : Int.fract sStar ≤ 1 - δ)
    (hclose : |(n : ℝ) / (k : ℝ) - sStar| ≤ δ / 2)
    (hδk : 2 ≤ (δ / 2) * (k : ℝ)) :
    n % k + 1 < k ∧ (δ / 2) * (k : ℝ) ≤ ((n % k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set m : ℕ := Nat.floor sStar
  have hm_eq : (⌊sStar⌋ : ℝ) = (m : ℝ) := by
    have h1 : ⌊sStar⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨Nat.floor_le hs_nn, by exact_mod_cast Nat.lt_floor_add_one sStar⟩
    exact_mod_cast h1
  have hs_lo : (m : ℝ) + δ ≤ sStar := by
    have : sStar - (⌊sStar⌋ : ℝ) = Int.fract sStar := rfl
    linarith [hm_eq, hfract_lo]
  have hs_hi : sStar ≤ (m : ℝ) + 1 - δ := by
    have : sStar - (⌊sStar⌋ : ℝ) = Int.fract sStar := rfl
    linarith [hm_eq, hfract_hi]
  have hcl := abs_le.mp hclose
  have hn_lo_div : (m : ℝ) + δ / 2 ≤ (n : ℝ) / (k : ℝ) := by linarith
  have hn_hi_div : (n : ℝ) / (k : ℝ) ≤ (m : ℝ) + 1 - δ / 2 := by linarith
  have hn_lo : (k : ℝ) * (m : ℝ) + (δ / 2) * (k : ℝ) ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hn_lo_div hk_pos.le
    rw [div_mul_cancel₀ _ hk_pos.ne'] at h1; linarith
  have hn_hi : (n : ℝ) ≤ (k : ℝ) * (m : ℝ) + (k : ℝ) - (δ / 2) * (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hn_hi_div hk_pos.le
    rw [div_mul_cancel₀ _ hk_pos.ne'] at h1; linarith
  have hkm_le : k * m ≤ n := by exact_mod_cast (show ((k * m : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)
  have hn_lt_km1 : n < k * (m + 1) := by
    exact_mod_cast (show (n : ℝ) < ((k * (m + 1) : ℕ) : ℝ) by push_cast; linarith)
  have hdiv_eq : n / k = m := by
    have h1 := Nat.div_add_mod n k
    have hmod_lt : n % k < k := Nat.mod_lt n hk1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n / k + 1 ≤ m := hlt; nlinarith only [h1, hmod_lt, hkm_le, this]
    · have : m + 1 ≤ n / k := hgt
      have hm := Nat.mul_le_mul_left k this
      omega
  have hmod_eq : ((n % k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) * (m : ℝ) := by
    have h1 : k * m + n % k = n := by rw [← hdiv_eq]; exact Nat.div_add_mod n k
    have h1R : (k : ℝ) * (m : ℝ) + ((n % k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith
  constructor
  · have hltR : ((n % k + 1 : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith
    exact_mod_cast hltR
  · push_cast; linarith

/-! ### Part 2: Smooth Equitable Proxy `equitableSmoothPhi` & Unique Root `equitableSmoothRoot` -/

/-- Smooth logarithmic density `p(x) = c / (log x)^α`. -/
noncomputable def pReal (α c x : ℝ) : ℝ := c / (Real.log x) ^ α

/-- Smooth edge-weight exponent `q(x) = -log(1 - p(x))`. -/
noncomputable def qReal (α c x : ℝ) : ℝ := -Real.log (1 - pReal α c x)

/-- Smooth per-color log-expectation proxy:
`Φ(t, s) = (s - 1) * log t - (1 / 2) * log s - (s * (s - 1) / 2) * q(t * s)`. -/
noncomputable def equitableSmoothPhi (α c t s : ℝ) : ℝ :=
  (s - 1) * Real.log t - (1 / 2 : ℝ) * Real.log s - (s * (s - 1) / 2) * qReal α c (t * s)

/-- Explicit lower bracket `s_lo(t) = 1.9 * log t / q(t)` for the root of `Φ(t, ·) = 0`. -/
noncomputable def sLoSmooth (α c t : ℝ) : ℝ := (19 / 10 : ℝ) * Real.log t / qReal α c t

/-- Explicit upper bracket `s_hi(t) = 2.2 * log t / q(t)` for the root of `Φ(t, ·) = 0`. -/
noncomputable def sHiSmooth (α c t : ℝ) : ℝ := (11 / 5 : ℝ) * Real.log t / qReal α c t

/-- Regularity condition on `t` ensuring `Φ(t, ·)` is strictly decreasing on `[s_lo(t), s_hi(t)]`
with a unique root `s*(t)` and explicit step derivative bounds. -/
def SmoothRootCond (α c t : ℝ) : Prop :=
  10000 ≤ t ∧
  max ((10 : ℝ) ^ 12) (1000 * (α + 1) ^ 2) ≤ Real.log t ∧
  pReal α c t ≤ 1 / 100 ∧
  Real.log (4 / c) + (α + 1) * Real.log (Real.log t) ≤ Real.log t / (100 * α)

/-- Explicit threshold `L_smooth(α, c)` above which `SmoothRootCond α c t` holds for all `t`. -/
noncomputable def L_smooth (α c : ℝ) : ℝ :=
  max (max ((10 : ℝ) ^ 12) ((400 * α * (α + 1)) ^ 2))
    (max (200 * α * max 0 (Real.log (4 / c)) + 1000 * (α + 1) ^ 2)
      ((100 * c) ^ (1 / α) + 100))

lemma smoothRootCond_of_log_ge {α c t : ℝ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (ht : 10000 ≤ t) (hlog : L_smooth α c ≤ Real.log t) :
    SmoothRootCond α c t := by
  have hlog12 : (10 : ℝ) ^ 12 ≤ Real.log t :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog
  have hlog_sq : (400 * α * (α + 1)) ^ 2 ≤ Real.log t :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog
  have hlog_c1 : 200 * α * max 0 (Real.log (4 / c)) + 1000 * (α + 1) ^ 2 ≤ Real.log t :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog
  have hlog_p : (100 * c) ^ (1 / α) + 100 ≤ Real.log t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog
  have hlog_pos : 0 < Real.log t := by linarith only [hlog12]
  have hα_pos : 0 < α := by linarith only [hα1]
  refine ⟨ht, max_le hlog12 ?_, ?_, ?_⟩
  · have hnn : 0 ≤ 200 * α * max 0 (Real.log (4 / c)) := by positivity
    linarith only [hlog_c1, hnn]
  · dsimp only [pReal]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos α) (by norm_num : (0 : ℝ) < 100)]
    have hbase : (100 * c) ^ (1 / α) ≤ Real.log t := by linarith only [hlog_p]
    have hpow := Real.rpow_le_rpow (by positivity) hbase hα_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
    linarith only [hpow]
  · have hsqrt_ge : 400 * α * (α + 1) ≤ Real.sqrt (Real.log t) := by
      rw [Real.le_sqrt (by positivity) hlog_pos.le]; exact hlog_sq
    have hlog_le_2sqrt : Real.log (Real.log t) ≤ 2 * Real.sqrt (Real.log t) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlog_pos)
      rw [Real.log_sqrt hlog_pos.le] at h1; linarith only [h1]
    have hterm2 : (α + 1) * Real.log (Real.log t) ≤ Real.log t / (200 * α) := by
      have h1 : (α + 1) * Real.log (Real.log t) ≤ 2 * (α + 1) * Real.sqrt (Real.log t) := by
        nlinarith only [hlog_le_2sqrt, hα1]
      have h2 : 2 * (α + 1) * Real.sqrt (Real.log t) * (200 * α) ≤ Real.log t := by
        have hsq := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg (Real.log t))
        rw [Real.mul_self_sqrt hlog_pos.le] at hsq
        linarith only [hsq, show 2 * (α + 1) * Real.sqrt (Real.log t) * (200 * α)
          = 400 * α * (α + 1) * Real.sqrt (Real.log t) by ring]
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 200 * α)).mpr h2
      linarith only [h1, h3]
    have hterm1 : Real.log (4 / c) ≤ Real.log t / (200 * α) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 200 * α)]
      have h1 : Real.log (4 / c) ≤ max 0 (Real.log (4 / c)) := le_max_right _ _
      have h2 : Real.log (4 / c) * (200 * α) ≤ 200 * α * max 0 (Real.log (4 / c)) := by
        nlinarith only [h1, hα_pos]
      have hnn : 0 ≤ 1000 * (α + 1) ^ 2 := by positivity
      linarith only [h2, hlog_c1, hnn]
    linarith only [hterm1, hterm2,
      show Real.log t / (200 * α) + Real.log t / (200 * α) = Real.log t / (100 * α) by ring]

/-- Comparison of `pReal` and `qReal` at `t * s` vs `t` under `SmoothRootCond α c t`. -/
lemma qReal_mul_bounds {α c t s : ℝ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (hcond : SmoothRootCond α c t) (hs1 : 1 ≤ s)
    (hs_ub : s ≤ 4 * (Real.log t) ^ (α + 1) / c) :
    pReal α c (t * s) ≤ 1 / 100 ∧
    0 < qReal α c (t * s) ∧
    (95 / 100 : ℝ) * qReal α c t ≤ qReal α c (t * s) ∧
    qReal α c (t * s) ≤ qReal α c t := by
  obtain ⟨ht10, hlog_req, hpt, hlog4c⟩ := hcond
  have ht_pos : 0 < t := by linarith only [ht10]
  have hs_pos : 0 < s := by linarith only [hs1]
  have hlogt12 : (10 : ℝ) ^ 12 ≤ Real.log t := le_trans (le_max_left _ _) hlog_req
  have hlogt_pos : 0 < Real.log t := by linarith only [hlogt12]
  have hα_pos : 0 < α := by linarith only [hα1]
  have hlogts_ge : Real.log t ≤ Real.log (t * s) :=
    Real.log_le_log ht_pos (by nlinarith only [ht_pos, hs1])
  have hlogts_pos : 0 < Real.log (t * s) := lt_of_lt_of_le hlogt_pos hlogts_ge
  have hpt_pos : 0 < pReal α c t := div_pos hc0 (Real.rpow_pos_of_pos hlogt_pos α)
  have hpts_pos : 0 < pReal α c (t * s) := div_pos hc0 (Real.rpow_pos_of_pos hlogts_pos α)
  have hpts_le_pt : pReal α c (t * s) ≤ pReal α c t := by
    dsimp only [pReal]
    exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlogt_pos α)
      (Real.rpow_le_rpow hlogt_pos.le hlogts_ge hα_pos.le)
  have hpts_100 : pReal α c (t * s) ≤ 1 / 100 := le_trans hpts_le_pt hpt
  have hqts_pos : 0 < qReal α c (t * s) := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (t * s) < 1 by linarith only [hpts_100]), hpts_pos]
  have hqts_le_qt : qReal α c (t * s) ≤ qReal α c t := by
    dsimp only [qReal]
    have := Real.log_le_log (show 0 < 1 - pReal α c t by linarith only [hpt])
      (by linarith only [hpts_le_pt] : 1 - pReal α c t ≤ 1 - pReal α c (t * s))
    linarith only [this]
  have hlogs_le : Real.log s ≤ Real.log t / (100 * α) := by
    have h1 := Real.log_le_log hs_pos hs_ub
    have hrw : 4 * (Real.log t) ^ (α + 1) / c = (4 / c) * (Real.log t) ^ (α + 1) := by ring
    rw [hrw, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlogt_pos _).ne',
      Real.log_rpow hlogt_pos] at h1
    linarith only [h1, hlog4c]
  have hrat_log : Real.log (t * s) / Real.log t ≤ 1 + 1 / (100 * α) := by
    rw [Real.log_mul ht_pos.ne' hs_pos.ne', add_div, div_self hlogt_pos.ne']
    have h1 := div_le_div_of_nonneg_right hlogs_le hlogt_pos.le
    have h2 : Real.log t / (100 * α) / Real.log t = 1 / (100 * α) := by field_simp [hlogt_pos.ne', hα_pos.ne']
    linarith only [h1, h2]
  have hrat_pow : (Real.log (t * s) / Real.log t) ^ α ≤ 102 / 100 := by
    have h1 : Real.log (t * s) / Real.log t ≤ Real.exp (1 / (100 * α)) :=
      le_trans hrat_log (by linarith [Real.add_one_le_exp (1 / (100 * α))])
    have h2 := Real.rpow_le_rpow (by positivity) h1 hα_pos.le
    rw [← Real.exp_mul, show 1 / (100 * α) * α = 1 / 100 by field_simp [hα_pos.ne']] at h2
    have hexp : Real.exp (1 / 100 : ℝ) ≤ 102 / 100 := by
      have h3 := Real.add_one_le_exp (-(1 / 100 : ℝ))
      rw [Real.exp_neg] at h3
      have h4 : (99 / 100 : ℝ) * Real.exp (1 / 100 : ℝ) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (1 / 100 : ℝ)).le
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith only [hm]
      linarith only [h4]
    exact le_trans h2 hexp
  have hpts_lo : pReal α c t / (102 / 100 : ℝ) ≤ pReal α c (t * s) := by
    have heq : pReal α c t / pReal α c (t * s) = (Real.log (t * s) / Real.log t) ^ α := by
      dsimp only [pReal]
      rw [Real.div_rpow hlogts_pos.le hlogt_pos.le]
      field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogt_pos α).ne', (Real.rpow_pos_of_pos hlogts_pos α).ne']
    have h1 : pReal α c t ≤ (102 / 100 : ℝ) * pReal α c (t * s) := by
      have := (div_le_iff₀ hpts_pos).mp (heq ▸ hrat_pow); linarith only [this]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 102 / 100)]; linarith only [h1]
  have hqt_le : qReal α c t ≤ (101 / 100 : ℝ) * pReal α c t := by
    have hq := le_log_one_sub_quad hpt_pos.le (by linarith only [hpt])
    have hp2 : (pReal α c t) ^ 2 ≤ (1 / 100 : ℝ) * pReal α c t := by nlinarith only [hpt_pos, hpt]
    dsimp only [qReal]; linarith only [hq, hp2]
  have hqts_ge_pts : pReal α c (t * s) ≤ qReal α c (t * s) := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (t * s) < 1 by linarith only [hpts_100])]
  have hqts_lo : (95 / 100 : ℝ) * qReal α c t ≤ qReal α c (t * s) := by
    nlinarith only [hqts_ge_pts, hpts_lo, hqt_le, hpt_pos]
  exact ⟨hpts_100, hqts_pos, hqts_lo, hqts_le_qt⟩

/-- Exact derivative of `qReal α c x = -log(1 - c / (log x)^α)`. -/
lemma hasDerivAt_qReal {α c x : ℝ} (hα1 : 1 ≤ α) (_hc0 : 0 < c)
    (hx1 : 1 < x) (hpx1 : pReal α c x < 1) :
    HasDerivAt (qReal α c) (-(α * pReal α c x) / ((1 - pReal α c x) * x * Real.log x)) x := by
  have hx_pos : 0 < x := by linarith only [hx1]
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hpow_pos : 0 < (Real.log x) ^ α := Real.rpow_pos_of_pos hlog_pos α
  have h1p_pos : 0 < 1 - pReal α c x := by linarith only [hpx1]
  have hlog_d : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
  have hpow_d : HasDerivAt (fun y => (Real.log y) ^ α) (α * (Real.log x) ^ (α - 1) * x⁻¹) x :=
    (hlog_d.rpow_const (Or.inl hlog_pos.ne')).congr_deriv (by ring)
  have hp_d : HasDerivAt (pReal α c) (-(c * (α * (Real.log x) ^ (α - 1) * x⁻¹)) / ((Real.log x) ^ α) ^ 2) x := by
    have hinv : HasDerivAt (fun y => ((Real.log y) ^ α)⁻¹)
        (-(α * (Real.log x) ^ (α - 1) * x⁻¹) / ((Real.log x) ^ α) ^ 2) x :=
      hpow_d.inv hpow_pos.ne'
    have hmul := hinv.const_mul c
    have hfun : (fun y => c * ((Real.log y) ^ α)⁻¹) = pReal α c := by
      ext y; dsimp only [pReal]; rw [div_eq_mul_inv]
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_; ring
  have h1p_d : HasDerivAt (fun y => 1 - pReal α c y)
      (-(-(c * (α * (Real.log x) ^ (α - 1) * x⁻¹)) / ((Real.log x) ^ α) ^ 2)) x :=
    hp_d.const_sub 1
  have hq_d := (h1p_d.log h1p_pos.ne').neg
  refine hq_d.congr_deriv ?_
  have hsp : (Real.log x) ^ (α - 1) * Real.log x = (Real.log x) ^ α := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  dsimp only [pReal]
  have h1p_ne : 1 - c / (Real.log x) ^ α ≠ 0 := h1p_pos.ne'
  field_simp [h1p_ne, hx_pos.ne', hlog_pos.ne', hpow_pos.ne']
  rw [show (Real.log x) ^ (α - 1) * Real.log x = (Real.log x) ^ α from hsp]

/-- Derivative of `s ↦ equitableSmoothPhi α c t s` and its uniform negative bounds on `[s_lo, s_hi]`. -/
lemma equitableSmoothPhi_deriv_s_bounds {α c t s : ℝ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (hcond : SmoothRootCond α c t)
    (hs_lo : sLoSmooth α c t ≤ s) (hs_hi : s ≤ sHiSmooth α c t) :
    ∃ d : ℝ, HasDerivAt (equitableSmoothPhi α c t) d s ∧
      -(3 / 2 : ℝ) * Real.log t ≤ d ∧ d ≤ -(1 / 2 : ℝ) * Real.log t := by
  have ⟨ht10, hlog_req, hpt, _⟩ := hcond
  have ht_pos : 0 < t := by linarith only [ht10]
  have hlogt12 : (10 : ℝ) ^ 12 ≤ Real.log t := le_trans (le_max_left _ _) hlog_req
  have hlogt_α : 1000 * (α + 1) ^ 2 ≤ Real.log t := le_trans (le_max_right _ _) hlog_req
  have hlogt_pos : 0 < Real.log t := by linarith only [hlogt12]
  have hpt_pos : 0 < pReal α c t := div_pos hc0 (Real.rpow_pos_of_pos hlogt_pos α)
  have hqt_pos : 0 < qReal α c t := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c t < 1 by linarith only [hpt]), hpt_pos]
  have hqt_ge_pt : pReal α c t ≤ qReal α c t := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c t < 1 by linarith only [hpt])]
  have hqt_le_2pt : qReal α c t ≤ 2 * pReal α c t := by
    have hq := le_log_one_sub_quad hpt_pos.le (by linarith only [hpt])
    have hp2 : (pReal α c t) ^ 2 ≤ pReal α c t := by nlinarith only [hpt_pos, hpt]
    dsimp only [qReal]; linarith only [hq, hp2]
  have hs_ge10 : 10 ≤ s := by
    have h1 : (19 / 10 : ℝ) * Real.log t / (1 / 50 : ℝ) ≤ sLoSmooth α c t :=
      div_le_div_of_nonneg_left (by positivity) hqt_pos (by linarith only [hqt_le_2pt, hpt])
    linarith only [hs_lo, h1, hlogt12]
  have hs_pos : 0 < s := by linarith only [hs_ge10]
  have hs_ub : s ≤ 4 * (Real.log t) ^ (α + 1) / c := by
    have h1 : sHiSmooth α c t ≤ (11 / 5 : ℝ) * Real.log t / pReal α c t :=
      div_le_div_of_nonneg_left (by positivity) hpt_pos hqt_ge_pt
    have h2 : (11 / 5 : ℝ) * Real.log t / pReal α c t = (11 / 5 : ℝ) * (Real.log t) ^ (α + 1) / c := by
      dsimp only [pReal]
      have hsp : Real.log t * (Real.log t) ^ α = (Real.log t) ^ (α + 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log t)]
        rw [← Real.rpow_add hlogt_pos]; congr 1; ring
      field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogt_pos α).ne']
      linarith only [hsp, show 11 * (Real.log t * (Real.log t) ^ α) = 11 * (Real.log t) ^ (α + 1) by rw [hsp]]
    have hnn : 0 ≤ (Real.log t) ^ (α + 1) / c := by positivity
    linarith only [hs_hi, h1, h2, hnn,
      show (11 / 5 : ℝ) * (Real.log t) ^ (α + 1) / c = (11 / 5 : ℝ) * ((Real.log t) ^ (α + 1) / c) by ring,
      show 4 * (Real.log t) ^ (α + 1) / c = 4 * ((Real.log t) ^ (α + 1) / c) by ring]
  obtain ⟨hpts_100, hqts_pos, hqts_lo, hqts_le⟩ := qReal_mul_bounds hα1 hc0 hcond (by linarith only [hs_ge10]) hs_ub
  have hts_gt1 : 1 < t * s := by nlinarith only [ht10, hs_ge10]
  have hlogts_ge : Real.log t ≤ Real.log (t * s) :=
    Real.log_le_log ht_pos (by nlinarith only [ht_pos, hs_ge10])
  have hlogts_pos : 0 < Real.log (t * s) := lt_of_lt_of_le hlogt_pos hlogts_ge
  have hq_d := hasDerivAt_qReal hα1 hc0 hts_gt1 (by linarith only [hpts_100])
  have hmul_d : HasDerivAt (fun x => t * x) t s := by
    simpa using (hasDerivAt_id s).const_mul t
  have hq_comp : HasDerivAt (fun x => qReal α c (t * x))
      ((-(α * pReal α c (t * s)) / ((1 - pReal α c (t * s)) * (t * s) * Real.log (t * s))) * t) s :=
    hq_d.comp s hmul_d
  have hpoly_d : HasDerivAt (fun x => x * (x - 1) / 2) (s - 1 / 2) s := by
    have h1 := ((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).div_const (2 : ℝ)
    refine h1.congr_deriv ?_; dsimp only [id]; ring
  have hlin_d : HasDerivAt (fun x => (x - 1) * Real.log t) (Real.log t) s := by
    have h1 := ((hasDerivAt_id s).sub_const 1).mul_const (Real.log t)
    simpa using h1
  have hlog_d : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log x) ((1 / 2 : ℝ) * s⁻¹) s :=
    (Real.hasDerivAt_log hs_pos.ne').const_mul (1 / 2 : ℝ)
  have hphi_d := (hlin_d.sub hlog_d).sub (hpoly_d.mul hq_comp)
  set d := Real.log t - (1 / 2 : ℝ) * s⁻¹
    - ((s - 1 / 2) * qReal α c (t * s)
      + s * (s - 1) / 2 * (-(α * pReal α c (t * s)) / ((1 - pReal α c (t * s)) * (t * s) * Real.log (t * s)) * t))
  refine ⟨d, hphi_d, ?_, ?_⟩
  · -- Lower bound `d ≥ -(3 / 2) * log t`:
    have hsq_hi : s * qReal α c (t * s) ≤ (11 / 5 : ℝ) * Real.log t := by
      have h1 := mul_le_mul hs_hi hqts_le hqts_pos.le (by linarith only [hs_ge10, hs_hi])
      dsimp only [sHiSmooth] at h1
      rwa [div_mul_cancel₀ _ hqt_pos.ne'] at h1
    have hpts_pos : 0 < pReal α c (t * s) := div_pos hc0 (Real.rpow_pos_of_pos hlogts_pos α)
    have h1p_pos : 0 < 1 - pReal α c (t * s) := by linarith only [hpts_100]
    have hs1_nn : 0 ≤ s - 1 := by linarith only [hs_ge10]
    have hextra_nn : 0 ≤ -(s * (s - 1) / 2 * (-(α * pReal α c (t * s)) / ((1 - pReal α c (t * s)) * (t * s) * Real.log (t * s)) * t)) := by
      have h1 : -(s * (s - 1) / 2 * (-(α * pReal α c (t * s)) / ((1 - pReal α c (t * s)) * (t * s) * Real.log (t * s)) * t))
          = s * (s - 1) / 2 * (α * pReal α c (t * s) / ((1 - pReal α c (t * s)) * (t * s) * Real.log (t * s)) * t) := by ring
      rw [h1]; positivity
    have hinv_le : (1 / 2 : ℝ) * s⁻¹ ≤ 1 := by
      have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hs_ge10])
      linarith only [this]
    have hq_half_nn : 0 ≤ (1 / 2 : ℝ) * qReal α c (t * s) := by positivity
    dsimp only [d]; linarith only [hsq_hi, hextra_nn, hinv_le, hq_half_nn, hlogt12]
  · -- Upper bound `d ≤ -(1 / 2) * log t`:
    have hsq_lo : (1805 / 1000 : ℝ) * Real.log t ≤ s * qReal α c (t * s) := by
      have h1 := mul_le_mul hs_lo hqts_lo (by positivity) (by positivity)
      dsimp only [sLoSmooth] at h1
      have hrw : (19 / 10 : ℝ) * Real.log t / qReal α c t * ((95 / 100 : ℝ) * qReal α c t)
          = (1805 / 1000 : ℝ) * Real.log t := by field_simp [hqt_pos.ne']; ring
      linarith only [h1, hrw]
    have hsq_hi : s * qReal α c (t * s) ≤ (11 / 5 : ℝ) * Real.log t := by
      have h1 := mul_le_mul hs_hi hqts_le hqts_pos.le (by linarith only [hs_ge10, hs_hi])
      dsimp only [sHiSmooth] at h1
      rwa [div_mul_cancel₀ _ hqt_pos.ne'] at h1
    have hpts_le_qts : pReal α c (t * s) ≤ qReal α c (t * s) := by
      dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (t * s) < 1 by linarith only [hpts_100])]
    have hpts_pos : 0 < pReal α c (t * s) := div_pos hc0 (Real.rpow_pos_of_pos hlogts_pos α)
    have h1p_ge : (99 / 100 : ℝ) ≤ 1 - pReal α c (t * s) := by linarith only [hpts_100]
    have hs1_nn : 0 ≤ s - 1 := by linarith only [hs_ge10]
    have hextra_le : -(s * (s - 1) / 2 * (-(α * pReal α c (t * s)) / ((1 - pReal α c (t * s)) * (t * s) * Real.log (t * s)) * t))
        ≤ 3 * α := by
      have hrew : -(s * (s - 1) / 2 * (-(α * pReal α c (t * s)) / ((1 - pReal α c (t * s)) * (t * s) * Real.log (t * s)) * t))
          = (α / (2 * (1 - pReal α c (t * s)))) * (((s - 1) * pReal α c (t * s)) / Real.log (t * s)) := by
        field_simp [ht_pos.ne', hs_pos.ne', hlogts_pos.ne', (show 1 - pReal α c (t * s) ≠ 0 by linarith only [h1p_ge])]
      rw [hrew]
      have h1 : α / (2 * (1 - pReal α c (t * s))) ≤ α := by
        rw [div_le_iff₀ (by linarith only [h1p_ge])]; nlinarith only [h1p_ge, hα1]
      have h2 : ((s - 1) * pReal α c (t * s)) / Real.log (t * s) ≤ 3 := by
        rw [div_le_iff₀ hlogts_pos]
        have ha : (s - 1) * pReal α c (t * s) ≤ s * qReal α c (t * s) := by nlinarith only [hpts_le_qts, hpts_pos, hs_pos]
        linarith only [ha, hsq_hi, hlogts_ge, hlogt12]
      have h3 := mul_le_mul h1 h2 (by positivity) (by linarith only [hα1])
      linarith only [h3]
    have hq_half_le : (1 / 2 : ℝ) * qReal α c (t * s) ≤ 1 := by
      have hqts_le2 : qReal α c (t * s) ≤ 2 * pReal α c (t * s) := by
        have hq := le_log_one_sub_quad hpts_pos.le (by linarith only [hpts_100])
        have hp2 : (pReal α c (t * s)) ^ 2 ≤ pReal α c (t * s) := by nlinarith only [hpts_pos, hpts_100]
        dsimp only [qReal]; linarith only [hq, hp2]
      linarith only [hqts_le2, hpts_100]
    have hinv_nn : 0 ≤ (1 / 2 : ℝ) * s⁻¹ := by positivity
    have hα_sm : 3 * α ≤ (1 / 10 : ℝ) * Real.log t := by nlinarith only [hlogt_α, hα1]
    dsimp only [d]; linarith only [hsq_lo, hextra_le, hq_half_le, hinv_nn, hα_sm, hlogt12]

/-- Opposite signs of `equitableSmoothPhi α c t` at the bracket endpoints `sLoSmooth` and `sHiSmooth`. -/
lemma equitableSmoothPhi_endpoint_signs {α c t : ℝ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (hcond : SmoothRootCond α c t) :
    sLoSmooth α c t < sHiSmooth α c t ∧
    0 < equitableSmoothPhi α c t (sLoSmooth α c t) ∧
    equitableSmoothPhi α c t (sHiSmooth α c t) < 0 := by
  have ⟨ht10, hlog_req, hpt, _⟩ := hcond
  have hlogt12 : (10 : ℝ) ^ 12 ≤ Real.log t := le_trans (le_max_left _ _) hlog_req
  have hlogt_pos : 0 < Real.log t := by linarith only [hlogt12]
  have hpt_pos : 0 < pReal α c t := div_pos hc0 (Real.rpow_pos_of_pos hlogt_pos α)
  have hqt_pos : 0 < qReal α c t := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c t < 1 by linarith only [hpt]), hpt_pos]
  have hqt_ge_pt : pReal α c t ≤ qReal α c t := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c t < 1 by linarith only [hpt])]
  have hqt_le_2pt : qReal α c t ≤ 2 * pReal α c t := by
    have hq := le_log_one_sub_quad hpt_pos.le (by linarith only [hpt])
    have hp2 : (pReal α c t) ^ 2 ≤ pReal α c t := by nlinarith only [hpt_pos, hpt]
    dsimp only [qReal]; linarith only [hq, hp2]
  have hsl_lt : sLoSmooth α c t < sHiSmooth α c t := by
    dsimp only [sLoSmooth, sHiSmooth]
    exact div_lt_div_of_pos_right (by linarith only [hlogt_pos]) hqt_pos
  have hsl_ge10 : 10 ≤ sLoSmooth α c t := by
    have h1 : (19 / 10 : ℝ) * Real.log t / (1 / 50 : ℝ) ≤ sLoSmooth α c t :=
      div_le_div_of_nonneg_left (by positivity) hqt_pos (by linarith only [hqt_le_2pt, hpt])
    linarith only [h1, hlogt12]
  have hsh_ub : sHiSmooth α c t ≤ 4 * (Real.log t) ^ (α + 1) / c := by
    have h1 : sHiSmooth α c t ≤ (11 / 5 : ℝ) * Real.log t / pReal α c t :=
      div_le_div_of_nonneg_left (by positivity) hpt_pos hqt_ge_pt
    have h2 : (11 / 5 : ℝ) * Real.log t / pReal α c t = (11 / 5 : ℝ) * (Real.log t) ^ (α + 1) / c := by
      dsimp only [pReal]
      have hsp : Real.log t * (Real.log t) ^ α = (Real.log t) ^ (α + 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log t)]
        rw [← Real.rpow_add hlogt_pos]; congr 1; ring
      field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogt_pos α).ne']
      linarith only [hsp, show 11 * (Real.log t * (Real.log t) ^ α) = 11 * (Real.log t) ^ (α + 1) by rw [hsp]]
    have hnn : 0 ≤ (Real.log t) ^ (α + 1) / c := by positivity
    linarith only [h1, h2, hnn,
      show (11 / 5 : ℝ) * (Real.log t) ^ (α + 1) / c = (11 / 5 : ℝ) * ((Real.log t) ^ (α + 1) / c) by ring,
      show 4 * (Real.log t) ^ (α + 1) / c = 4 * ((Real.log t) ^ (α + 1) / c) by ring]
  have hq_lo := qReal_mul_bounds hα1 hc0 hcond (by linarith only [hsl_ge10]) (le_trans hsl_lt.le hsh_ub)
  have hq_hi := qReal_mul_bounds hα1 hc0 hcond (by linarith only [hsl_ge10, hsl_lt]) hsh_ub
  refine ⟨hsl_lt, ?_, ?_⟩
  · -- `Φ(t, sLoSmooth) > 0`:
    dsimp only [equitableSmoothPhi]
    have hsq_le : sLoSmooth α c t * qReal α c (t * sLoSmooth α c t) ≤ (19 / 10 : ℝ) * Real.log t := by
      have h1 := mul_le_mul_of_nonneg_left hq_lo.2.2.2 (by linarith only [hsl_ge10])
      dsimp only [sLoSmooth] at h1
      rwa [div_mul_cancel₀ _ hqt_pos.ne'] at h1
    have hlog_le : Real.log (sLoSmooth α c t) ≤ sLoSmooth α c t - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hsl_ge10])
    have hfac : (sLoSmooth α c t - 1) * (Real.log t - sLoSmooth α c t * qReal α c (t * sLoSmooth α c t) / 2)
        = (sLoSmooth α c t - 1) * Real.log t - (sLoSmooth α c t * (sLoSmooth α c t - 1) / 2) * qReal α c (t * sLoSmooth α c t) := by ring
    have hdiff_ge : (1 / 20 : ℝ) * Real.log t ≤ Real.log t - sLoSmooth α c t * qReal α c (t * sLoSmooth α c t) / 2 := by
      linarith only [hsq_le]
    have hm := mul_le_mul_of_nonneg_left hdiff_ge (by linarith only [hsl_ge10] : 0 ≤ sLoSmooth α c t - 1)
    nlinarith only [hfac, hm, hlog_le, hsl_ge10, hlogt12]
  · -- `Φ(t, sHiSmooth) < 0`:
    dsimp only [equitableSmoothPhi]
    have hsq_ge : (209 / 100 : ℝ) * Real.log t ≤ sHiSmooth α c t * qReal α c (t * sHiSmooth α c t) := by
      have h1 := mul_le_mul_of_nonneg_left hq_hi.2.2.1 (show 0 ≤ sHiSmooth α c t by linarith only [hsl_ge10, hsl_lt])
      have hrw : sHiSmooth α c t * ((95 / 100 : ℝ) * qReal α c t)
          = (209 / 100 : ℝ) * Real.log t := by dsimp only [sHiSmooth]; field_simp [hqt_pos.ne']; ring
      linarith only [h1, hrw]
    have hlog_nn : 0 ≤ Real.log (sHiSmooth α c t) := Real.log_nonneg (by linarith only [hsl_ge10, hsl_lt])
    have hfac : (sHiSmooth α c t - 1) * (Real.log t - sHiSmooth α c t * qReal α c (t * sHiSmooth α c t) / 2)
        = (sHiSmooth α c t - 1) * Real.log t - (sHiSmooth α c t * (sHiSmooth α c t - 1) / 2) * qReal α c (t * sHiSmooth α c t) := by ring
    have hdiff_le : Real.log t - sHiSmooth α c t * qReal α c (t * sHiSmooth α c t) / 2 ≤ -(1 / 25 : ℝ) * Real.log t := by
      linarith only [hsq_ge, hlogt_pos]
    have hm := mul_le_mul_of_nonneg_left hdiff_le (by linarith only [hsl_ge10, hsl_lt] : 0 ≤ sHiSmooth α c t - 1)
    nlinarith only [hfac, hm, hlog_nn, hsl_ge10, hsl_lt, hlogt12]

/-- Existence of a root of `equitableSmoothPhi α c t` in `[sLoSmooth α c t, sHiSmooth α c t]`. -/
lemma exists_equitableSmoothRoot {α c t : ℝ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (hcond : SmoothRootCond α c t) :
    ∃ s : ℝ, sLoSmooth α c t ≤ s ∧ s ≤ sHiSmooth α c t ∧ equitableSmoothPhi α c t s = 0 := by
  obtain ⟨hsl_lt, hpos, hneg⟩ := equitableSmoothPhi_endpoint_signs hα1 hc0 hcond
  have hcont : ContinuousOn (equitableSmoothPhi α c t) (Set.Icc (sLoSmooth α c t) (sHiSmooth α c t)) :=
    fun s hs => ((equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond hs.1 hs.2).choose_spec.1.continuousAt).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (equitableSmoothPhi α c t (sHiSmooth α c t))
      (equitableSmoothPhi α c t (sLoSmooth α c t)) := ⟨hneg.le, hpos.le⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hsl_lt.le hcont hmem
  exact ⟨s, hs_mem.1, hs_mem.2, hs_eq⟩

/-- The canonical smooth root `s*(k)` of `equitableSmoothPhi α c k s = 0`. -/
noncomputable def equitableSmoothRoot (α c : ℝ) (k : ℕ) : ℝ :=
  Classical.epsilon (fun s => sLoSmooth α c (k : ℝ) ≤ s ∧ s ≤ sHiSmooth α c (k : ℝ) ∧
    equitableSmoothPhi α c (k : ℝ) s = 0)

lemma equitableSmoothRoot_spec {α c : ℝ} {k : ℕ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (hcond : SmoothRootCond α c (k : ℝ)) :
    sLoSmooth α c (k : ℝ) ≤ equitableSmoothRoot α c k ∧
    equitableSmoothRoot α c k ≤ sHiSmooth α c (k : ℝ) ∧
    equitableSmoothPhi α c (k : ℝ) (equitableSmoothRoot α c k) = 0 :=
  Classical.epsilon_spec (exists_equitableSmoothRoot hα1 hc0 hcond)

/-- Stability of `equitableSmoothRoot`: any `s ∈ [s_lo(k), s_hi(k)]` lies within
`2 * |Φ(k, s)| / log k` of `equitableSmoothRoot α c k`. -/
lemma abs_sub_equitableSmoothRoot_le {α c s : ℝ} {k : ℕ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (hcond : SmoothRootCond α c (k : ℝ))
    (hs_lo : sLoSmooth α c (k : ℝ) ≤ s) (hs_hi : s ≤ sHiSmooth α c (k : ℝ)) :
    |s - equitableSmoothRoot α c k| ≤ 2 * |equitableSmoothPhi α c (k : ℝ) s| / Real.log (k : ℝ) := by
  obtain ⟨hr_lo, hr_hi, hr_eq⟩ := equitableSmoothRoot_spec hα1 hc0 hcond
  set s₀ := equitableSmoothRoot α c k
  have hlogk_pos : 0 < Real.log (k : ℝ) := by
    have := le_trans (le_max_left _ _) hcond.2.1; linarith
  by_cases heq : s = s₀
  · rw [heq, sub_self, abs_zero]; positivity
  · have haux : ∀ u v : ℝ, sLoSmooth α c (k : ℝ) ≤ u → u < v → v ≤ sHiSmooth α c (k : ℝ) →
        (1 / 2 : ℝ) * Real.log (k : ℝ) * (v - u)
          ≤ equitableSmoothPhi α c (k : ℝ) u - equitableSmoothPhi α c (k : ℝ) v := by
      intro u v hu huv hv
      have hderiv : ∀ x ∈ Set.Icc u v, ∃ d, HasDerivAt (equitableSmoothPhi α c (k : ℝ)) d x ∧
          d ≤ -(1 / 2 : ℝ) * Real.log (k : ℝ) := fun x hx => by
        obtain ⟨d, hd, _, hd_hi⟩ := equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond (le_trans hu hx.1) (le_trans hx.2 hv)
        exact ⟨d, hd, hd_hi⟩
      have hcont : ContinuousOn (equitableSmoothPhi α c (k : ℝ)) (Set.Icc u v) := fun x hx =>
        ((hderiv x hx).choose_spec.1.continuousAt).continuousWithinAt
      have hdiff : DifferentiableOn ℝ (equitableSmoothPhi α c (k : ℝ)) (Set.Ioo u v) := fun x hx =>
        ((hderiv x ⟨hx.1.le, hx.2.le⟩).choose_spec.1.differentiableAt).differentiableWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (equitableSmoothPhi α c (k : ℝ)) huv hcont hdiff
      obtain ⟨d, hd, hd_hi⟩ := hderiv ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
      rw [hd.deriv] at hξ_eq
      have hvu_pos : 0 < v - u := sub_pos.mpr huv
      have hslope : (equitableSmoothPhi α c (k : ℝ) v - equitableSmoothPhi α c (k : ℝ) u) / (v - u)
          ≤ -(1 / 2 : ℝ) * Real.log (k : ℝ) := by linarith only [hξ_eq, hd_hi]
      have hmul := (div_le_iff₀ hvu_pos).mp hslope
      linarith only [hmul]
    rw [le_div_iff₀ hlogk_pos]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · have h1 := haux s s₀ hs_lo hlt hr_hi
      rw [hr_eq, sub_zero] at h1
      rw [abs_of_neg (sub_neg.mpr hlt)]
      have habs : equitableSmoothPhi α c (k : ℝ) s ≤ |equitableSmoothPhi α c (k : ℝ) s| := le_abs_self _
      linarith only [h1, habs]
    · have h1 := haux s₀ s hr_lo hgt hs_hi
      rw [hr_eq, zero_sub] at h1
      rw [abs_of_pos (sub_pos.mpr hgt)]
      have habs : -equitableSmoothPhi α c (k : ℝ) s ≤ |equitableSmoothPhi α c (k : ℝ) s| := neg_le_abs _
      linarith only [h1, habs]

/-- Exact two-sided step bounds for `k ↦ equitableSmoothRoot α c k` via two applications of MVT
(no implicit function theorem needed!). -/
lemma equitableSmoothRoot_step_bounds {α c : ℝ} {k : ℕ} (hα1 : 1 ≤ α) (hc0 : 0 < c)
    (hcond_k : SmoothRootCond α c (k : ℝ))
    (hcond_k1 : SmoothRootCond α c ((k + 1 : ℕ) : ℝ))
    (hcond_Icc : ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ ((k + 1 : ℕ) : ℝ) → SmoothRootCond α c t) :
    (Real.log (k : ℝ)) ^ α / (12 * c * (k : ℝ))
      ≤ equitableSmoothRoot α c (k + 1) - equitableSmoothRoot α c k ∧
    equitableSmoothRoot α c (k + 1) - equitableSmoothRoot α c k
      ≤ 12 * (α + 1) * (Real.log (k : ℝ)) ^ α / (c * (k : ℝ)) := by
  set s₀ := equitableSmoothRoot α c k
  set s₁ := equitableSmoothRoot α c (k + 1)
  obtain ⟨hs0_lo, hs0_hi, hphi0⟩ := equitableSmoothRoot_spec hα1 hc0 hcond_k
  obtain ⟨hs1_lo, hs1_hi, hphi1⟩ := equitableSmoothRoot_spec hα1 hc0 hcond_k1
  have hk10 : (10000 : ℝ) ≤ (k : ℝ) := hcond_k.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk10]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlogk12 : (10 : ℝ) ^ 12 ≤ Real.log (k : ℝ) := le_trans (le_max_left _ _) hcond_k.2.1
  have hlogk_α : 1000 * (α + 1) ^ 2 ≤ Real.log (k : ℝ) := le_trans (le_max_right _ _) hcond_k.2.1
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk12]
  have hlogk1_ge : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogk_pos hlogk1_ge
  have hlogk1_le : Real.log ((k + 1 : ℕ) : ℝ) ≤ (1001 / 1000 : ℝ) * Real.log (k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
    have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
    have h3 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith only [hk10]
    linarith only [h1, h2, h3, hlogk12]
  have hpk_pos : 0 < pReal α c (k : ℝ) := div_pos hc0 (Real.rpow_pos_of_pos hlogk_pos α)
  have hqk_pos : 0 < qReal α c (k : ℝ) := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (k : ℝ) < 1 by linarith only [hcond_k.2.2.1]), hpk_pos]
  have hqk_ge_pk : pReal α c (k : ℝ) ≤ qReal α c (k : ℝ) := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (k : ℝ) < 1 by linarith only [hcond_k.2.2.1])]
  have hqk_le_2pk : qReal α c (k : ℝ) ≤ 2 * pReal α c (k : ℝ) := by
    have hq := le_log_one_sub_quad hpk_pos.le (by linarith only [hcond_k.2.2.1])
    have hp2 : (pReal α c (k : ℝ)) ^ 2 ≤ pReal α c (k : ℝ) := by nlinarith only [hpk_pos, hcond_k.2.2.1]
    dsimp only [qReal]; linarith only [hq, hp2]
  have hs0_ge10 : 10 ≤ s₀ := by
    have h1 : (19 / 10 : ℝ) * Real.log (k : ℝ) / (1 / 50 : ℝ) ≤ sLoSmooth α c (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hqk_pos (by linarith only [hqk_le_2pk, hcond_k.2.2.1])
    linarith only [hs0_lo, h1, hlogk12]
  have hs0_pos : 0 < s₀ := by linarith only [hs0_ge10]
  have hs0_ub : s₀ ≤ 4 * (Real.log (k : ℝ)) ^ (α + 1) / c := by
    have h1 : sHiSmooth α c (k : ℝ) ≤ (11 / 5 : ℝ) * Real.log (k : ℝ) / pReal α c (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hpk_pos hqk_ge_pk
    have h2 : (11 / 5 : ℝ) * Real.log (k : ℝ) / pReal α c (k : ℝ) = (11 / 5 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c := by
      dsimp only [pReal]
      have hsp : Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α = (Real.log (k : ℝ)) ^ (α + 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (k : ℝ))]
        rw [← Real.rpow_add hlogk_pos]; congr 1; ring
      field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogk_pos α).ne']
      linarith only [hsp, show 11 * (Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α) = 11 * (Real.log (k : ℝ)) ^ (α + 1) by rw [hsp]]
    have hnn : 0 ≤ (Real.log (k : ℝ)) ^ (α + 1) / c := by positivity
    linarith only [hs0_hi, h1, h2, hnn,
      show (11 / 5 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c = (11 / 5 : ℝ) * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring,
      show 4 * (Real.log (k : ℝ)) ^ (α + 1) / c = 4 * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring]
  -- Step 1: Verify `s₀ ∈ [sLoSmooth (k + 1), sHiSmooth (k + 1)]`!
  have hqk1_pos : 0 < qReal α c ((k + 1 : ℕ) : ℝ) := by
    have hpk1_pos : 0 < pReal α c ((k + 1 : ℕ) : ℝ) := div_pos hc0 (Real.rpow_pos_of_pos hlogk1_pos α)
    dsimp only [qReal]
    linarith only [log_one_sub_le (show pReal α c ((k + 1 : ℕ) : ℝ) < 1 by linarith only [hcond_k1.2.2.1]), hpk1_pos]
  have hqk1_le : qReal α c ((k + 1 : ℕ) : ℝ) ≤ qReal α c (k : ℝ) := by
    have hpk1_le : pReal α c ((k + 1 : ℕ) : ℝ) ≤ pReal α c (k : ℝ) := by
      dsimp only [pReal]
      exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlogk_pos α)
        (Real.rpow_le_rpow hlogk_pos.le hlogk1_ge (by linarith only [hα1]))
    dsimp only [qReal]
    have := Real.log_le_log (show 0 < 1 - pReal α c (k : ℝ) by linarith only [hcond_k.2.2.1])
      (by linarith only [hpk1_le] : 1 - pReal α c (k : ℝ) ≤ 1 - pReal α c ((k + 1 : ℕ) : ℝ))
    linarith only [this]
  have hqks0 := qReal_mul_bounds hα1 hc0 hcond_k (by linarith only [hs0_ge10]) hs0_ub
  have hsq0_bounds : 2 * Real.log (k : ℝ) - 2 ≤ s₀ * qReal α c ((k : ℝ) * s₀) ∧
      s₀ * qReal α c ((k : ℝ) * s₀) ≤ 2 * Real.log (k : ℝ) := by
    have hfac : (s₀ - 1) * (Real.log (k : ℝ) - s₀ * qReal α c ((k : ℝ) * s₀) / 2) = (1 / 2 : ℝ) * Real.log s₀ := by
      dsimp only [equitableSmoothPhi] at hphi0; linarith only [hphi0]
    have hlog_nn : 0 ≤ Real.log s₀ := Real.log_nonneg (by linarith only [hs0_ge10])
    have hlog_le : Real.log s₀ ≤ s₀ - 1 := Real.log_le_sub_one_of_pos hs0_pos
    have hdiff_nn : 0 ≤ Real.log (k : ℝ) - s₀ * qReal α c ((k : ℝ) * s₀) / 2 := by
      nlinarith only [hfac, hlog_nn, hs0_ge10]
    have hdiff_le1 : Real.log (k : ℝ) - s₀ * qReal α c ((k : ℝ) * s₀) / 2 ≤ 1 := by
      nlinarith only [hfac, hlog_le, hs0_ge10]
    constructor <;> linarith only [hdiff_nn, hdiff_le1]
  have hs0_in_k1 : sLoSmooth α c ((k + 1 : ℕ) : ℝ) ≤ s₀ ∧ s₀ ≤ sHiSmooth α c ((k + 1 : ℕ) : ℝ) := by
    constructor
    · have h1 : (2 * Real.log (k : ℝ) - 2) / qReal α c (k : ℝ) ≤ s₀ := by
        rw [div_le_iff₀ hqk_pos]
        have hm := mul_le_mul_of_nonneg_left hqks0.2.2.2 hs0_pos.le
        linarith only [hsq0_bounds.1, hm]
      have hqk1_sharp : (98 / 100 : ℝ) * qReal α c (k : ℝ) ≤ qReal α c ((k + 1 : ℕ) : ℝ) := by
        have hrat_log : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) ≤ 1 + 1 / (1000 * α) := by
          have h1' := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
          rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1'
          have h2' : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
          have h3' : 1 / (k : ℝ) ≤ Real.log (k : ℝ) / (1000 * α) := by
            rw [div_le_div_iff₀ hk_pos (by positivity : (0 : ℝ) < 1000 * α)]
            nlinarith only [hk10, hlogk_α, hα1]
          rw [div_le_iff₀ hlogk_pos]; linarith only [h1', h2', h3',
            show (1 + 1 / (1000 * α)) * Real.log (k : ℝ) = Real.log (k : ℝ) + Real.log (k : ℝ) / (1000 * α) by ring]
        have hrat_pow : (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) ^ α ≤ 1002 / 1000 := by
          have h1' : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) ≤ Real.exp (1 / (1000 * α)) :=
            le_trans hrat_log (by linarith [Real.add_one_le_exp (1 / (1000 * α))])
          have h2' := Real.rpow_le_rpow (by positivity) h1' (by linarith only [hα1])
          rw [← Real.exp_mul, show 1 / (1000 * α) * α = 1 / 1000 by field_simp [(show 0 < α by linarith only [hα1]).ne']] at h2'
          have hexp : Real.exp (1 / 1000 : ℝ) ≤ 1002 / 1000 := by
            have h3' := Real.add_one_le_exp (-(1 / 1000 : ℝ))
            rw [Real.exp_neg] at h3'
            have h4' : (999 / 1000 : ℝ) * Real.exp (1 / 1000 : ℝ) ≤ 1 := by
              have hm := mul_le_mul_of_nonneg_right h3' (Real.exp_pos (1 / 1000 : ℝ)).le
              rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith only [hm]
            linarith only [h4']
          exact le_trans h2' hexp
        have hpk1_pos : 0 < pReal α c ((k + 1 : ℕ) : ℝ) := div_pos hc0 (Real.rpow_pos_of_pos hlogk1_pos α)
        have hpk1_ge : pReal α c (k : ℝ) / (1002 / 1000 : ℝ) ≤ pReal α c ((k + 1 : ℕ) : ℝ) := by
          have heq : pReal α c (k : ℝ) / pReal α c ((k + 1 : ℕ) : ℝ)
              = (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) ^ α := by
            dsimp only [pReal]
            rw [Real.div_rpow hlogk1_pos.le hlogk_pos.le]
            field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogk_pos α).ne', (Real.rpow_pos_of_pos hlogk1_pos α).ne']
          have ha := (div_le_iff₀ hpk1_pos).mp (heq ▸ hrat_pow)
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1002 / 1000)]; linarith only [ha]
        have hqk_le101 : qReal α c (k : ℝ) ≤ (101 / 100 : ℝ) * pReal α c (k : ℝ) := by
          have hq := le_log_one_sub_quad hpk_pos.le (by linarith only [hcond_k.2.2.1])
          have hp2 : (pReal α c (k : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) * pReal α c (k : ℝ) := by
            nlinarith only [hpk_pos, hcond_k.2.2.1]
          dsimp only [qReal]; linarith only [hq, hp2]
        have hqk1_ge_pk1 : pReal α c ((k + 1 : ℕ) : ℝ) ≤ qReal α c ((k + 1 : ℕ) : ℝ) := by
          dsimp only [qReal]
          linarith only [log_one_sub_le (show pReal α c ((k + 1 : ℕ) : ℝ) < 1 by linarith only [hcond_k1.2.2.1])]
        nlinarith only [hqk1_ge_pk1, hpk1_ge, hqk_le101, hpk_pos]
      have h2' : sLoSmooth α c ((k + 1 : ℕ) : ℝ)
          ≤ (19 / 10 : ℝ) * ((1001 / 1000 : ℝ) * Real.log (k : ℝ)) / ((98 / 100 : ℝ) * qReal α c (k : ℝ)) := by
        dsimp only [sLoSmooth]
        exact div_le_div₀ (by positivity) (by linarith only [hlogk1_le]) (by positivity) hqk1_sharp
      have h4 : (19 / 10 : ℝ) * ((1001 / 1000 : ℝ) * Real.log (k : ℝ)) / ((98 / 100 : ℝ) * qReal α c (k : ℝ))
          ≤ (2 * Real.log (k : ℝ) - 2) / qReal α c (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hqk_pos]
        nlinarith only [hqk_pos, hlogk12]
      exact le_trans h2' (le_trans h4 h1)
    · -- `s₀ ≤ 2 log k / (0.95 q(k)) ≤ (11 / 5) log (k + 1) / q(k + 1)`:
      have h1 : s₀ ≤ 2 * Real.log (k : ℝ) / ((95 / 100 : ℝ) * qReal α c (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hqks0.2.2.1 hs0_pos.le
        linarith only [hsq0_bounds.2, hm]
      have h2 : 2 * Real.log (k : ℝ) / ((95 / 100 : ℝ) * qReal α c (k : ℝ))
          ≤ (11 / 5 : ℝ) * Real.log (k : ℝ) / qReal α c (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hqk_pos]; nlinarith only [hqk_pos, hlogk_pos]
      have h3 : (11 / 5 : ℝ) * Real.log (k : ℝ) / qReal α c (k : ℝ) ≤ sHiSmooth α c ((k + 1 : ℕ) : ℝ) := by
        dsimp only [sHiSmooth]
        exact div_le_div₀ (by positivity) (by linarith only [hlogk1_ge]) hqk1_pos hqk1_le
      exact le_trans h1 (le_trans h2 h3)
  -- Step 2: First MVT in `t ∈ [k, k + 1]` at fixed `s = s₀` to bound `Φ(k + 1, s₀)`:
  have hdt_bounds : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ∃ dt : ℝ, HasDerivAt (fun x => equitableSmoothPhi α c x s₀) dt t ∧
        s₀ / (4 * (k : ℝ)) ≤ dt ∧ dt ≤ 2 * (α + 1) * s₀ / (k : ℝ) := by
    intro t ht
    have hct := hcond_Icc t ht.1 ht.2
    have ht_pos : 0 < t := by linarith only [hct.1]
    have ht_le2k : t ≤ 2 * (k : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith only [hk10]
      linarith only [ht.2, this]
    have hlogt_ge : Real.log (k : ℝ) ≤ Real.log t := Real.log_le_log hk_pos ht.1
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogk_pos hlogt_ge
    have hs0_ub_t : s₀ ≤ 4 * (Real.log t) ^ (α + 1) / c :=
      le_trans hs0_ub (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlogk_pos.le hlogt_ge (by linarith only [hα1])) (by norm_num)) hc0.le)
    obtain ⟨hpts_100, hqts_pos, _, hqts_le_qt⟩ := qReal_mul_bounds hα1 hc0 hct (by linarith only [hs0_ge10]) hs0_ub_t
    have hts_gt1 : 1 < t * s₀ := by nlinarith only [hct.1, hs0_ge10]
    have hlogts_ge : Real.log t ≤ Real.log (t * s₀) :=
      Real.log_le_log ht_pos (by nlinarith only [ht_pos, hs0_ge10])
    have hlogts_pos : 0 < Real.log (t * s₀) := lt_of_lt_of_le hlogt_pos hlogts_ge
    have hq_d := hasDerivAt_qReal hα1 hc0 hts_gt1 (by linarith only [hpts_100])
    have hmul_d : HasDerivAt (fun x => x * s₀) s₀ t := by
      simpa using (hasDerivAt_id t).mul_const s₀
    have hq_comp : HasDerivAt (fun x => qReal α c (x * s₀))
        ((-(α * pReal α c (t * s₀)) / ((1 - pReal α c (t * s₀)) * (t * s₀) * Real.log (t * s₀))) * s₀) t := by
      change HasDerivAt ((qReal α c) ∘ (fun x => x * s₀)) _ t
      exact HasDerivAt.comp t hq_d hmul_d
    have hlin_d : HasDerivAt (fun x => (s₀ - 1) * Real.log x) ((s₀ - 1) * t⁻¹) t :=
      (Real.hasDerivAt_log ht_pos.ne').const_mul (s₀ - 1)
    have hphi_t := (hlin_d.sub (hasDerivAt_const t ((1 / 2 : ℝ) * Real.log s₀))).sub
      (hq_comp.const_mul (s₀ * (s₀ - 1) / 2))
    set dt := (s₀ - 1) * t⁻¹ - 0 - s₀ * (s₀ - 1) / 2
      * (-(α * pReal α c (t * s₀)) / ((1 - pReal α c (t * s₀)) * (t * s₀) * Real.log (t * s₀)) * s₀)
    have hpts_pos : 0 < pReal α c (t * s₀) := div_pos hc0 (Real.rpow_pos_of_pos hlogts_pos α)
    have h1p_ge : (99 / 100 : ℝ) ≤ 1 - pReal α c (t * s₀) := by linarith only [hpts_100]
    have hdt_eq : dt = ((s₀ - 1) / t) * (1 + α / (2 * (1 - pReal α c (t * s₀))) * (s₀ * pReal α c (t * s₀) / Real.log (t * s₀))) := by
      dsimp only [dt]
      field_simp [ht_pos.ne', hs0_pos.ne', hlogts_pos.ne', (show 1 - pReal α c (t * s₀) ≠ 0 by linarith only [h1p_ge])]
      ring
    refine ⟨dt, hphi_t, ?_, ?_⟩
    · rw [hdt_eq]
      have hterm_nn : 0 ≤ α / (2 * (1 - pReal α c (t * s₀))) * (s₀ * pReal α c (t * s₀) / Real.log (t * s₀)) := by
        have h1p_pos : 0 < 1 - pReal α c (t * s₀) := by linarith only [h1p_ge]
        positivity
      have h1 : (s₀ - 1) / t ≤ ((s₀ - 1) / t) * (1 + α / (2 * (1 - pReal α c (t * s₀))) * (s₀ * pReal α c (t * s₀) / Real.log (t * s₀))) := by
        nlinarith only [hterm_nn, div_nonneg (show 0 ≤ s₀ - 1 by linarith only [hs0_ge10]) ht_pos.le]
      have h2 : s₀ / (4 * (k : ℝ)) ≤ (s₀ - 1) / t := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]
        nlinarith only [hs0_ge10, ht_le2k, hk_pos]
      exact le_trans h2 h1
    · rw [hdt_eq]
      have hpts_le_qks0 : pReal α c (t * s₀) ≤ qReal α c ((k : ℝ) * s₀) := by
        have h1 : pReal α c (t * s₀) ≤ pReal α c ((k : ℝ) * s₀) := by
          dsimp only [pReal]
          have hlog_ks0 : 0 < Real.log ((k : ℝ) * s₀) := Real.log_pos (by nlinarith only [hk10, hs0_ge10])
          exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlog_ks0 α)
            (Real.rpow_le_rpow hlog_ks0.le (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right ht.1 hs0_pos.le)) (by linarith only [hα1]))
        have h2 : pReal α c ((k : ℝ) * s₀) ≤ qReal α c ((k : ℝ) * s₀) := by
          dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c ((k : ℝ) * s₀) < 1 by linarith only [hqks0.1])]
        exact le_trans h1 h2
      have hfac_le : s₀ * pReal α c (t * s₀) / Real.log (t * s₀) ≤ 2 := by
        rw [div_le_iff₀ hlogts_pos]
        have ha := mul_le_mul_of_nonneg_left hpts_le_qks0 hs0_pos.le
        linarith only [ha, hsq0_bounds.2, hlogt_ge, hlogts_ge]
      have hα_fac : α / (2 * (1 - pReal α c (t * s₀))) * (s₀ * pReal α c (t * s₀) / Real.log (t * s₀)) ≤ 2 * α := by
        have h1 : α / (2 * (1 - pReal α c (t * s₀))) ≤ α := by
          rw [div_le_iff₀ (by linarith only [h1p_ge])]; nlinarith only [h1p_ge, hα1]
        have h2 := mul_le_mul h1 hfac_le (by positivity) (by linarith only [hα1])
        linarith only [h2]
      have hdiv_le : (s₀ - 1) / t ≤ s₀ / (k : ℝ) :=
        div_le_div₀ hs0_pos.le (by linarith only [hs0_ge10]) hk_pos ht.1
      have hmul := mul_le_mul hdiv_le (show 1 + α / (2 * (1 - pReal α c (t * s₀))) * (s₀ * pReal α c (t * s₀) / Real.log (t * s₀)) ≤ 2 * (α + 1) by linarith only [hα_fac, hα1])
        (by
          have h1p_pos : 0 < 1 - pReal α c (t * s₀) := by linarith only [h1p_ge]
          positivity)
        (by positivity)
      linarith only [hmul, show s₀ / (k : ℝ) * (2 * (α + 1)) = 2 * (α + 1) * s₀ / (k : ℝ) by ring]
  have hk_lt_k1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  have hcont_t : ContinuousOn (fun x => equitableSmoothPhi α c x s₀) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun t ht => ((hdt_bounds t ht).choose_spec.1.continuousAt).continuousWithinAt
  have hdiff_t : DifferentiableOn ℝ (fun x => equitableSmoothPhi α c x s₀) (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun t ht => ((hdt_bounds t ⟨ht.1.le, ht.2.le⟩).choose_spec.1.differentiableAt).differentiableWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun x => equitableSmoothPhi α c x s₀) hk_lt_k1 hcont_t hdiff_t
  obtain ⟨dt, hdt_d, hdt_lo, hdt_hi⟩ := hdt_bounds ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  rw [hdt_d.deriv] at hξ_eq
  have hk1_sub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [hk1_sub, div_one, hphi0, sub_zero] at hξ_eq
  have hphi_k1_s0_lo : s₀ / (4 * (k : ℝ)) ≤ equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ) s₀ := by linarith only [hξ_eq, hdt_lo]
  have hphi_k1_s0_hi : equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ) s₀ ≤ 2 * (α + 1) * s₀ / (k : ℝ) := by linarith only [hξ_eq, hdt_hi]
  -- Step 3: Second MVT in `s` between `s₀` and `s₁` for `equitableSmoothPhi α c (k + 1)`:
  have hs0_lt_s1 : s₀ < s₁ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have h0 : equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ) s₀ = 0 := by rw [← heq]; exact hphi1
      linarith only [hphi_k1_s0_lo, h0, div_pos hs0_pos (by positivity : (0 : ℝ) < 4 * (k : ℝ))]
    · have hcont_s : ContinuousOn (equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ)) (Set.Icc s₁ s₀) := fun s hs =>
        ((equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond_k1 (le_trans hs1_lo hs.1) (le_trans hs.2 hs0_in_k1.2)).choose_spec.1.continuousAt).continuousWithinAt
      have hdiff_s : DifferentiableOn ℝ (equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ)) (Set.Ioo s₁ s₀) := fun s hs =>
        ((equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond_k1 (le_trans hs1_lo hs.1.le) (le_trans hs.2.le hs0_in_k1.2)).choose_spec.1.differentiableAt).differentiableWithinAt
      obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope (equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ)) hlt hcont_s hdiff_s
      obtain ⟨ds, hds, _, hds_hi⟩ := equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond_k1 (le_trans hs1_lo hη_mem.1.le) (le_trans hη_mem.2.le hs0_in_k1.2)
      rw [hds.deriv, hphi1, sub_zero] at hη_eq
      have hpos_slope : 0 < equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ) s₀ / (s₀ - s₁) :=
        div_pos (lt_of_lt_of_le (div_pos hs0_pos (by positivity)) hphi_k1_s0_lo) (sub_pos.mpr hlt)
      linarith only [hη_eq, hds_hi, hpos_slope, hlogk1_pos]
  have hcont_s : ContinuousOn (equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ)) (Set.Icc s₀ s₁) := fun s hs =>
    ((equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond_k1 (le_trans hs0_in_k1.1 hs.1) (le_trans hs.2 hs1_hi)).choose_spec.1.continuousAt).continuousWithinAt
  have hdiff_s : DifferentiableOn ℝ (equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ)) (Set.Ioo s₀ s₁) := fun s hs =>
    ((equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond_k1 (le_trans hs0_in_k1.1 hs.1.le) (le_trans hs.2.le hs1_hi)).choose_spec.1.differentiableAt).differentiableWithinAt
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope (equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ)) hs0_lt_s1 hcont_s hdiff_s
  obtain ⟨ds, hds, hds_lo, hds_hi⟩ := equitableSmoothPhi_deriv_s_bounds hα1 hc0 hcond_k1 (le_trans hs0_in_k1.1 hη_mem.1.le) (le_trans hη_mem.2.le hs1_hi)
  rw [hds.deriv, hphi1, zero_sub] at hη_eq
  have hs10_pos : 0 < s₁ - s₀ := sub_pos.mpr hs0_lt_s1
  have heq_mul : equitableSmoothPhi α c ((k + 1 : ℕ) : ℝ) s₀ = (-ds) * (s₁ - s₀) := by
    have h1 := (eq_div_iff hs10_pos.ne').mp hη_eq; linarith only [h1]
  have hsp : (Real.log (k : ℝ)) ^ (α + 1) / Real.log (k : ℝ) = (Real.log (k : ℝ)) ^ α := by
    rw [Real.rpow_add hlogk_pos, Real.rpow_one, mul_div_cancel_right₀ _ hlogk_pos.ne']
  constructor
  · have h1 : s₀ / (4 * (k : ℝ)) ≤ (3 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) * (s₁ - s₀) := by
      have hm := mul_le_mul_of_nonneg_right (show -ds ≤ (3 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) by linarith only [hds_lo]) hs10_pos.le
      linarith only [hphi_k1_s0_lo, heq_mul, hm]
    have h2 : (3 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by linarith only [hlogk1_le, hlogk_pos]
    have h3 : s₀ / (4 * (k : ℝ)) ≤ 2 * Real.log (k : ℝ) * (s₁ - s₀) := by nlinarith only [h1, h2, hs10_pos]
    have h4 : s₀ / (8 * (k : ℝ) * Real.log (k : ℝ)) ≤ s₁ - s₀ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (k : ℝ) * Real.log (k : ℝ))]
      have h5 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))).mp h3
      linarith only [h5, show (s₁ - s₀) * (8 * (k : ℝ) * Real.log (k : ℝ)) = 2 * Real.log (k : ℝ) * (s₁ - s₀) * (4 * (k : ℝ)) by ring]
    have h5 : (Real.log (k : ℝ)) ^ α / (12 * c * (k : ℝ)) ≤ s₀ / (8 * (k : ℝ) * Real.log (k : ℝ)) := by
      have hs0_lb_sharp : (3 / 4 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c ≤ s₀ := by
        have h1' : (19 / 10 : ℝ) * Real.log (k : ℝ) / ((101 / 100 : ℝ) * pReal α c (k : ℝ)) ≤ sLoSmooth α c (k : ℝ) := by
          have hqk_le101 : qReal α c (k : ℝ) ≤ (101 / 100 : ℝ) * pReal α c (k : ℝ) := by
            have hq := le_log_one_sub_quad hpk_pos.le (by linarith only [hcond_k.2.2.1])
            have hp2 : (pReal α c (k : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) * pReal α c (k : ℝ) := by
              nlinarith only [hpk_pos, hcond_k.2.2.1]
            dsimp only [qReal]; linarith only [hq, hp2]
          exact div_le_div_of_nonneg_left (by positivity) hqk_pos hqk_le101
        have h2' : (19 / 10 : ℝ) * Real.log (k : ℝ) / ((101 / 100 : ℝ) * pReal α c (k : ℝ))
            = (190 / 101 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c := by
          dsimp only [pReal]
          have hsp' : Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α = (Real.log (k : ℝ)) ^ (α + 1) := by
            conv_lhs => lhs; rw [← Real.rpow_one (Real.log (k : ℝ))]
            rw [← Real.rpow_add hlogk_pos]; congr 1; ring
          field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogk_pos α).ne']
          linarith only [hsp', show 190 * (Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α) = 190 * (Real.log (k : ℝ)) ^ (α + 1) by rw [hsp']]
        have hnn : 0 ≤ (Real.log (k : ℝ)) ^ (α + 1) / c := by positivity
        linarith only [hs0_lo, h1', h2', hnn,
          show (190 / 101 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c = (190 / 101 : ℝ) * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring,
          show (3 / 4 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c = (3 / 4 : ℝ) * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring]
      have ha' : (3 / 4 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c / (8 * (k : ℝ) * Real.log (k : ℝ))
          ≤ s₀ / (8 * (k : ℝ) * Real.log (k : ℝ)) :=
        div_le_div_of_nonneg_right hs0_lb_sharp (by positivity)
      have hb' : (3 / 4 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c / (8 * (k : ℝ) * Real.log (k : ℝ))
          = (3 / 32 : ℝ) * ((Real.log (k : ℝ)) ^ α / (c * (k : ℝ))) := by
        rw [← hsp]; field_simp [hc0.ne', hk_pos.ne', hlogk_pos.ne']; ring
      have hc' : (Real.log (k : ℝ)) ^ α / (12 * c * (k : ℝ))
          = (1 / 12 : ℝ) * ((Real.log (k : ℝ)) ^ α / (c * (k : ℝ))) := by ring
      have hnn : 0 ≤ (Real.log (k : ℝ)) ^ α / (c * (k : ℝ)) := by positivity
      linarith only [ha', hb', hc', hnn]
    exact le_trans h5 h4
  · have h1 : (1 / 2 : ℝ) * Real.log (k : ℝ) * (s₁ - s₀) ≤ 2 * (α + 1) * s₀ / (k : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ -ds by linarith only [hds_hi, hlogk1_ge]) hs10_pos.le
      linarith only [hphi_k1_s0_hi, heq_mul, hm]
    have h2 : s₁ - s₀ ≤ 4 * (α + 1) * s₀ / ((k : ℝ) * Real.log (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) * Real.log (k : ℝ))]
      have h3 := (le_div_iff₀ hk_pos).mp h1
      linarith only [h3, show (s₁ - s₀) * ((k : ℝ) * Real.log (k : ℝ)) = 2 * ((1 / 2 : ℝ) * Real.log (k : ℝ) * (s₁ - s₀) * (k : ℝ)) by ring]
    have h3 : s₀ ≤ 3 * (Real.log (k : ℝ)) ^ (α + 1) / c := by
      have ha : sHiSmooth α c (k : ℝ) ≤ (11 / 5 : ℝ) * Real.log (k : ℝ) / pReal α c (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpk_pos hqk_ge_pk
      have hb : (11 / 5 : ℝ) * Real.log (k : ℝ) / pReal α c (k : ℝ) = (11 / 5 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c := by
        dsimp only [pReal]
        have hsp' : Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α = (Real.log (k : ℝ)) ^ (α + 1) := by
          conv_lhs => lhs; rw [← Real.rpow_one (Real.log (k : ℝ))]
          rw [← Real.rpow_add hlogk_pos]; congr 1; ring
        field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogk_pos α).ne']
        linarith only [hsp', show 11 * (Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α) = 11 * (Real.log (k : ℝ)) ^ (α + 1) by rw [hsp']]
      have hnn : 0 ≤ (Real.log (k : ℝ)) ^ (α + 1) / c := by positivity
      linarith only [hs0_hi, ha, hb, hnn,
        show (11 / 5 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c = (11 / 5 : ℝ) * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring,
        show 3 * (Real.log (k : ℝ)) ^ (α + 1) / c = 3 * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring]
    have h4 : 4 * (α + 1) * s₀ / ((k : ℝ) * Real.log (k : ℝ))
        ≤ 4 * (α + 1) * (3 * (Real.log (k : ℝ)) ^ (α + 1) / c) / ((k : ℝ) * Real.log (k : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    have h5 : 4 * (α + 1) * (3 * (Real.log (k : ℝ)) ^ (α + 1) / c) / ((k : ℝ) * Real.log (k : ℝ))
        = 12 * (α + 1) * (Real.log (k : ℝ)) ^ α / (c * (k : ℝ)) := by
      rw [← hsp]; field_simp [hc0.ne', hk_pos.ne', hlogk_pos.ne']; ring
    linarith only [h2, h4, h5]

/-! ### Part 3: Exact `O(k)` Stirling + Hypergeometric Approximation of `log Z_eq_gnm - log C(k, n % k)` -/

/-- Simple two-sided Stirling bound for `m ≥ 1`:
`m * log m - m + (1 / 2) * log m ≤ log (m!) ≤ m * log m - m + (1 / 2) * log m + 2`. -/
lemma log_factorial_two_sided_simple {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ) ≤ Real.log (m.factorial : ℝ) ∧
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (m : ℝ) + 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpi_lt : 2 * Real.pi < Real.exp 2 := by
    have h1 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
    have h2 : (7 : ℝ) ≤ Real.exp 2 := by
      have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
      norm_num at h3; linarith
    linarith only [h1, h2]
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg hpi_gt.le
  have hlog2pi_le2 : Real.log (2 * Real.pi) ≤ 2 := by
    have h := Real.log_le_log (by positivity) hpi_lt.le
    rwa [Real.log_exp] at h
  constructor
  · have hlo := Stirling.le_factorial_stirling m
    have hlog := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (pow_pos (by positivity) m).ne',
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) hm_pos.ne', Real.log_pow,
      Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    linarith only [hlog, hlog2pi_nn]
  · have hrob := log_factorial_le_robbins hm
    have h12 : 1 / (12 * (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith only [hm1]
    linarith only [hrob, hlog2pi_le2, h12]

/-- Exact `O(k)` approximation:
`|log Z_eq_gnm(n, m, k) - log C(k, n % k) - k * equitableSmoothPhi α c k (n / k)| ≤ 9 * k`. -/
lemma log_Z_eq_gnm_sub_log_choose_approx {α c : ℝ} {n m k : ℕ}
    (_hα1 : 1 ≤ α) (_hc0 : 0 < c)
    (hn10 : 10000 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hs0_ge1 : 1 ≤ n / k)
    (hsk : 2 * ((n : ℝ) / (k : ℝ)) ≤ (k : ℝ))
    (hm1 : 1 ≤ m) (hm_eq : m = Nat.floor (pReal α c (n : ℝ) * (n.choose 2 : ℝ)))
    (hp_le14 : pReal α c (n : ℝ) ≤ 1 / 4)
    (hFm : equitableMonoPairs n k + m ≤ n.choose 2)
    (hF_half : (equitableMonoPairs n k : ℝ) ≤ (n.choose 2 : ℝ) / 2)
    (hps_le : ((m : ℝ) / (n.choose 2 : ℝ)) * ((n : ℝ) / (k : ℝ)) ≤ 3 * Real.log (n : ℝ))
    (hlogs_le_k : 12 * Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (k : ℝ)) :
    |Real.log (Z_eq_gnm n m k) - Real.log ((k.choose (n % k) : ℕ) : ℝ)
        - (k : ℝ) * equitableSmoothPhi α c (k : ℝ) ((n : ℝ) / (k : ℝ))| ≤ 9 * (k : ℝ) := by
  set N := n.choose 2
  set F := equitableMonoPairs n k
  set s0 := n / k
  set r := n % k
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hs_pos : 0 < s := by positivity
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr hs0_ge1
  have hr_lt : r < k := Nat.mod_lt n hk1
  have hdiv_nat : k * s0 + r = n := by have := Nat.div_add_mod n k; omega
  have hdiv_R : (k : ℝ) * (s0 : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv_nat
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    dsimp only [N]; rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hZeq_pos : 0 < Z_eq_gnm n m k := (Z_eq_and_all_gnm_pos hk1 hFm).1
  have hch_pos : (0 : ℝ) < ((k.choose r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr_lt.le)
  -- Step 1: Exact combinatorial identity for `Z_eq_gnm n m k / C(k, r)`:
  have hcard_fac := card_equitableColorings_mul_factorial (n := n) (k := k) hk1
  have hch_fac := Nat.choose_mul_factorial_mul_factorial hr_lt.le
  have hpow_fac : s0.factorial ^ (k - r) * (s0 + 1).factorial ^ r = s0.factorial ^ k * (s0 + 1) ^ r := by
    have h1 : (s0 + 1).factorial ^ r = s0.factorial ^ r * (s0 + 1) ^ r := by
      rw [Nat.factorial_succ, mul_pow, mul_comm ((s0 + 1) ^ r)]
    rw [h1, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr_lt.le]
  have hdiv_id : Z_eq_gnm n m k / ((k.choose r : ℕ) : ℝ)
      = ((n.factorial : ℝ) / ((k.factorial : ℝ) * (s0.factorial : ℝ) ^ k * ((s0 + 1 : ℕ) : ℝ) ^ r))
        * ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
    rw [Z_eq_gnm_eq_div_factorial, gnmExp_equitableColoringCount hk1]
    have hcard_nat : (equitableColorings n k).card * (s0.factorial ^ k * (s0 + 1) ^ r) = k.choose r * n.factorial := by
      have hpos : 0 < r.factorial * (k - r).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (equitableColorings n k).card * (s0.factorial ^ k * (s0 + 1) ^ r) * (r.factorial * (k - r).factorial)
          = (equitableColorings n k).card * (r.factorial * (k - r).factorial * (s0.factorial ^ (k - r) * (s0 + 1).factorial ^ r)) := by
              rw [hpow_fac]; ring
        _ = (equitableColorings n k).card * r.factorial * (k - r).factorial * s0.factorial ^ (k - r) * (s0 + 1).factorial ^ r := by ring
        _ = k.factorial * n.factorial := hcard_fac
        _ = k.choose r * r.factorial * (k - r).factorial * n.factorial := by rw [hch_fac]
        _ = k.choose r * n.factorial * (r.factorial * (k - r).factorial) := by ring
    have hcard_R : ((equitableColorings n k).card : ℝ) * ((s0.factorial : ℝ) ^ k * ((s0 + 1 : ℕ) : ℝ) ^ r)
        = ((k.choose r : ℕ) : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hcard_nat
    have hden_pos : (0 : ℝ) < (s0.factorial : ℝ) ^ k * ((s0 + 1 : ℕ) : ℝ) ^ r := by
      have h1 : (0 : ℝ) < (s0.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hNch_pos : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hstep1 : ((equitableColorings n k).card : ℝ) / ((k.choose r : ℕ) : ℝ)
        = (n.factorial : ℝ) / ((s0.factorial : ℝ) ^ k * ((s0 + 1 : ℕ) : ℝ) ^ r) := by
      rw [div_eq_div_iff hch_pos.ne' hden_pos.ne']; exact hcard_R.trans (mul_comm _ _)
    calc _ = (((equitableColorings n k).card : ℝ) / ((k.choose r : ℕ) : ℝ)) / (k.factorial : ℝ) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) := by ring
      _ = ((n.factorial : ℝ) / ((s0.factorial : ℝ) ^ k * ((s0 + 1 : ℕ) : ℝ) ^ r)) / (k.factorial : ℝ) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) := by rw [hstep1]
      _ = (n.factorial : ℝ) / ((k.factorial : ℝ) * (s0.factorial : ℝ) ^ k * ((s0 + 1 : ℕ) : ℝ) ^ r) * ((((N - F).choose m : ℕ) : ℝ) / (N.choose m : ℝ)) := by ring
  have hhyp_pos : (0 : ℝ) < (((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hlog_split : Real.log (Z_eq_gnm n m k) - Real.log ((k.choose r : ℕ) : ℝ)
      = (Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
          - (k : ℝ) * Real.log (s0.factorial : ℝ) - (r : ℝ) * Real.log ((s0 + 1 : ℕ) : ℝ))
        + Real.log ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ)) := by
    rw [← Real.log_div hZeq_pos.ne' hch_pos.ne', hdiv_id,
      Real.log_mul (by
        have h1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h2 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h3 : (0 : ℝ) < (s0.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        positivity) hhyp_pos.ne']
    congr 1
    have h1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : (0 : ℝ) < (s0.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h4 : (0 : ℝ) < ((s0 + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_div h1.ne' (by positivity), Real.log_mul (by positivity) (pow_pos h4 r).ne',
      Real.log_mul h2.ne' (pow_pos h3 k).ne', Real.log_pow, Real.log_pow]
    ring
  -- Step 2: Bound the Stirling part `|T₁ - (k*(s - 1)*log k - (1/2)*k*log s)| ≤ 6 * k`!
  have hT1_err : |(Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
        - (k : ℝ) * Real.log (s0.factorial : ℝ) - (r : ℝ) * Real.log ((s0 + 1 : ℕ) : ℝ))
      - ((k : ℝ) * (s - 1) * Real.log (k : ℝ) - (1 / 2 : ℝ) * (k : ℝ) * Real.log s)| ≤ 6 * (k : ℝ) := by
    obtain ⟨hn_lo, hn_hi⟩ := log_factorial_two_sided_simple (show 1 ≤ n by omega)
    obtain ⟨hk_lo, hk_hi⟩ := log_factorial_two_sided_simple hk1
    obtain ⟨hs0_lo, hs0_hi⟩ := log_factorial_two_sided_simple hs0_ge1
    have hlogn_eq : Real.log (n : ℝ) = Real.log (k : ℝ) + Real.log s := by
      have : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
      rw [this, Real.log_mul hk_pos.ne' hs_pos.ne']
    have hs_ge_s0 : (s0 : ℝ) ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self n k
    have hs_le_s01 : s ≤ ((s0 + 1 : ℕ) : ℝ) := by
      dsimp only [s]; rw [div_le_iff₀ hk_pos]; push_cast
      have hr_R : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr_lt
      nlinarith only [hdiv_R, hr_R]
    have hratio_s : s / (s0 : ℝ) = 1 + (r : ℝ) / ((k : ℝ) * (s0 : ℝ)) := by
      dsimp only [s]; field_simp [hk_pos.ne', hs0_pos.ne']; linarith only [hdiv_R]
    have hlog_ss0_hi : Real.log (s / (s0 : ℝ)) ≤ (r : ℝ) / ((k : ℝ) * (s0 : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hs_pos hs0_pos)
      linarith only [h, hratio_s]
    have hlog_ss0_lo : (r : ℝ) / ((k : ℝ) * (s0 : ℝ)) - ((r : ℝ) / ((k : ℝ) * (s0 : ℝ))) ^ 2
        ≤ Real.log (s / (s0 : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hs0_pos hs_pos)
      rw [Real.log_div hs0_pos.ne' hs_pos.ne'] at h
      have hinv : 1 - (s0 : ℝ) / s = ((r : ℝ) / ((k : ℝ) * (s0 : ℝ))) / (1 + (r : ℝ) / ((k : ℝ) * (s0 : ℝ))) := by
        have h1 : (s0 : ℝ) / s = 1 / (s / (s0 : ℝ)) := by field_simp [hs_pos.ne', hs0_pos.ne']
        rw [h1, hratio_s]; field_simp [(show 0 < 1 + (r : ℝ) / ((k : ℝ) * (s0 : ℝ)) by positivity).ne']; ring
      have hx_nn : 0 ≤ (r : ℝ) / ((k : ℝ) * (s0 : ℝ)) := by positivity
      have hquad : (r : ℝ) / ((k : ℝ) * (s0 : ℝ)) - ((r : ℝ) / ((k : ℝ) * (s0 : ℝ))) ^ 2
          ≤ ((r : ℝ) / ((k : ℝ) * (s0 : ℝ))) / (1 + (r : ℝ) / ((k : ℝ) * (s0 : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [sq_nonneg ((r : ℝ) / ((k : ℝ) * (s0 : ℝ))), hx_nn]
      have hlog_ge : 1 - (s0 : ℝ) / s ≤ Real.log (s / (s0 : ℝ)) := by
        rw [Real.log_div hs_pos.ne' hs0_pos.ne']; linarith only [h]
      linarith only [hlog_ge, hinv, hquad]
    have hks0_log_hi : (k : ℝ) * (s0 : ℝ) * (Real.log s - Real.log (s0 : ℝ)) ≤ (r : ℝ) := by
      rw [← Real.log_div hs_pos.ne' hs0_pos.ne']
      have hm := mul_le_mul_of_nonneg_left hlog_ss0_hi (by positivity : 0 ≤ (k : ℝ) * (s0 : ℝ))
      have hrw : (k : ℝ) * (s0 : ℝ) * ((r : ℝ) / ((k : ℝ) * (s0 : ℝ))) = (r : ℝ) := by field_simp [hk_pos.ne', hs0_pos.ne']
      linarith only [hm, hrw]
    have hks0_log_lo : (r : ℝ) - (k : ℝ) ≤ (k : ℝ) * (s0 : ℝ) * (Real.log s - Real.log (s0 : ℝ)) := by
      rw [← Real.log_div hs_pos.ne' hs0_pos.ne']
      have hm := mul_le_mul_of_nonneg_left hlog_ss0_lo (by positivity : 0 ≤ (k : ℝ) * (s0 : ℝ))
      have hrw : (k : ℝ) * (s0 : ℝ) * ((r : ℝ) / ((k : ℝ) * (s0 : ℝ)) - ((r : ℝ) / ((k : ℝ) * (s0 : ℝ))) ^ 2)
          = (r : ℝ) - (r : ℝ) ^ 2 / ((k : ℝ) * (s0 : ℝ)) := by field_simp [hk_pos.ne', hs0_pos.ne']
      have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
      have hs0_ge1R : (1 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_ge1
      have hsq_le : (r : ℝ) ^ 2 / ((k : ℝ) * (s0 : ℝ)) ≤ (k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le_k 2
        have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) * (s0 : ℝ)) := by nlinarith only [hs0_ge1R, sq_nonneg (k : ℝ)]
        linarith only [h1, h2]
      linarith only [hm, hrw, hsq_le]
    have hr_log_hi : (r : ℝ) * (Real.log s - Real.log ((s0 + 1 : ℕ) : ℝ)) ≤ 0 := by
      have hle : Real.log s ≤ Real.log ((s0 + 1 : ℕ) : ℝ) := Real.log_le_log hs_pos hs_le_s01
      nlinarith only [hle, Nat.cast_nonneg (α := ℝ) r]
    have hr_log_lo : -(k : ℝ) ≤ (r : ℝ) * (Real.log s - Real.log ((s0 + 1 : ℕ) : ℝ)) := by
      have h1 : Real.log ((s0 + 1 : ℕ) : ℝ) - Real.log (s0 : ℝ) ≤ 1 / (s0 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((s0 + 1 : ℕ) : ℝ)) hs0_pos)
        rw [Real.log_div (by positivity) hs0_pos.ne'] at h
        have hrw : ((s0 + 1 : ℕ) : ℝ) / (s0 : ℝ) - 1 = 1 / (s0 : ℝ) := by push_cast; field_simp [hs0_pos.ne']; ring
        linarith only [h, hrw]
      have h2 : Real.log (s0 : ℝ) ≤ Real.log s := Real.log_le_log hs0_pos hs_ge_s0
      have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
      have hs0_ge1R : (1 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_ge1
      have h3 : (r : ℝ) * (1 / (s0 : ℝ)) ≤ (k : ℝ) := by
        rw [mul_one_div, div_le_iff₀ hs0_pos]; nlinarith only [hr_le_k, hs0_ge1R]
      have h4 : (r : ℝ) * (Real.log ((s0 + 1 : ℕ) : ℝ) - Real.log s) ≤ (r : ℝ) * (1 / (s0 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (Nat.cast_nonneg _)
      linarith only [h3, h4]
    have hhalf_k_diff : 0 ≤ (1 / 2 : ℝ) * (k : ℝ) * (Real.log s - Real.log (s0 : ℝ)) ∧
        (1 / 2 : ℝ) * (k : ℝ) * (Real.log s - Real.log (s0 : ℝ)) ≤ (k : ℝ) := by
      have hge0 : 0 ≤ Real.log s - Real.log (s0 : ℝ) := sub_nonneg.mpr (Real.log_le_log hs0_pos hs_ge_s0)
      constructor
      · positivity
      · have hs0_ge1R : (1 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_ge1
        have h1 : (k : ℝ) * (Real.log s - Real.log (s0 : ℝ)) ≤ (r : ℝ) := by
          nlinarith only [hks0_log_hi, hs0_ge1R, hge0, hk_pos]
        have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
        linarith only [h1, hr_le_k]
    have hhalf_logs : 0 ≤ (1 / 2 : ℝ) * Real.log s ∧ (1 / 2 : ℝ) * Real.log s ≤ (k : ℝ) := by
      have hs1 : 1 ≤ s := le_trans (by exact_mod_cast hs0_ge1) hs_ge_s0
      have h1 : 0 ≤ Real.log s := Real.log_nonneg hs1
      have h2 : Real.log s ≤ s := Real.log_le_self hs_pos.le
      constructor <;> linarith only [h1, h2, hsk]
    -- Algebra identity combining all main terms:
    have hmain_id : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ)
        - ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (k : ℝ))
        - (k : ℝ) * ((s0 : ℝ) * Real.log (s0 : ℝ) - (s0 : ℝ) + (1 / 2 : ℝ) * Real.log (s0 : ℝ))
        - (r : ℝ) * Real.log ((s0 + 1 : ℕ) : ℝ)
        - ((k : ℝ) * (s - 1) * Real.log (k : ℝ) - (1 / 2 : ℝ) * (k : ℝ) * Real.log s)
        = (k : ℝ) + ((k : ℝ) * (s0 : ℝ) * (Real.log s - Real.log (s0 : ℝ)) - (r : ℝ))
          + (r : ℝ) * (Real.log s - Real.log ((s0 + 1 : ℕ) : ℝ))
          + (1 / 2 : ℝ) * Real.log s + (1 / 2 : ℝ) * (k : ℝ) * (Real.log s - Real.log (s0 : ℝ)) := by
      have hks : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
      rw [hlogn_eq]
      have h1 : (n : ℝ) * (Real.log (k : ℝ) + Real.log s) = (n : ℝ) * Real.log (k : ℝ) + (k : ℝ) * (s0 : ℝ) * Real.log s + (r : ℝ) * Real.log s := by
        have : (n : ℝ) * Real.log s = (k : ℝ) * (s0 : ℝ) * Real.log s + (r : ℝ) * Real.log s := by rw [← hdiv_R]; ring
        linarith only [this, show (n : ℝ) * (Real.log (k : ℝ) + Real.log s) = (n : ℝ) * Real.log (k : ℝ) + (n : ℝ) * Real.log s by ring]
      have h2 : (k : ℝ) * (s - 1) * Real.log (k : ℝ) = (n : ℝ) * Real.log (k : ℝ) - (k : ℝ) * Real.log (k : ℝ) := by
        rw [show (k : ℝ) * (s - 1) = (k : ℝ) * s - (k : ℝ) by ring, hks]; ring
      rw [h1, h2, ← hdiv_R]; ring
    have hk_ge1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hks0_hi' := mul_le_mul_of_nonneg_left hs0_hi hk_pos.le
    have hks0_lo' := mul_le_mul_of_nonneg_left hs0_lo hk_pos.le
    rw [abs_le]; constructor <;>
      linarith only [hn_lo, hn_hi, hk_lo, hk_hi, hks0_lo', hks0_hi', hmain_id,
        hks0_log_lo, hks0_log_hi, hr_log_lo, hr_log_hi, hhalf_k_diff.1, hhalf_k_diff.2,
        hhalf_logs.1, hhalf_logs.2, hk_ge1R]
  -- Step 3: Bound the hypergeometric part `|T₂ + (k * s * (s - 1) / 2) * qReal α c n| ≤ 3 * k`!
  have hT2_err : |Real.log ((((N - F).choose m : ℕ) : ℝ) / ((N.choose m : ℕ) : ℝ))
      + (k : ℝ) * (s * (s - 1) / 2) * qReal α c (n : ℝ)| ≤ 3 * (k : ℝ) := by
    have hN_ge_F : F < N := by
      have h1 : (F : ℝ) < (N : ℝ) := by linarith only [hF_half, hN_pos]
      exact_mod_cast h1
    have hpn_le_p : (m : ℝ) / (N : ℝ) ≤ pReal α c (n : ℝ) := by
      rw [div_le_iff₀ hN_pos, hm_eq]
      exact Nat.floor_le (by
        have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hp_nn : 0 ≤ pReal α c (n : ℝ) := by dsimp only [pReal]; positivity
        positivity)
    have hpn_ge_p : pReal α c (n : ℝ) - 1 / (N : ℝ) ≤ (m : ℝ) / (N : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos, hm_eq]
      linarith [Nat.lt_floor_add_one (pReal α c (n : ℝ) * (N : ℝ))]
    have hpn_le14 : (m : ℝ) / (N : ℝ) ≤ 1 / 4 := le_trans hpn_le_p hp_le14
    have h1pn_pos : 0 < 1 - (m : ℝ) / (N : ℝ) := by linarith only [hpn_le14]
    have hm_le_N : m ≤ N := by omega
    have hNF_ge : (N : ℝ) / 2 ≤ ((N - F : ℕ) : ℝ) := by
      rw [Nat.cast_sub hN_ge_F.le]; linarith only [hF_half]
    have hNF_pos : (0 : ℝ) < ((N - F : ℕ) : ℝ) := by linarith only [hNF_ge, hN_pos]
    have hpeff_le12 : (m : ℝ) / ((N - F : ℕ) : ℝ) ≤ 1 / 2 := by
      have h1 : (m : ℝ) / ((N - F : ℕ) : ℝ) ≤ (m : ℝ) / ((N : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hNF_ge
      have h2 : (m : ℝ) / ((N : ℝ) / 2) = 2 * ((m : ℝ) / (N : ℝ)) := by ring
      linarith only [h1, h2, hpn_le14]
    have h1peff_pos : 0 < 1 - (m : ℝ) / ((N - F : ℕ) : ℝ) := by linarith only [hpeff_le12]
    have hup := Real.log_le_log hhyp_pos (choose_sub_div_choose_le_pow hm_le_N (by omega) F)
    rw [Real.log_pow] at hup
    have hlo := Real.log_le_log (pow_pos h1peff_pos F) (choose_sub_div_choose_ge_pow_eff hFm hN_ge_F)
    rw [Real.log_pow] at hlo
    -- Bound `(F : ℝ) * (log(1 - m/N) - log(1 - m/(N - F))) ≤ k`:
    have hlog_gap : Real.log (1 - (m : ℝ) / (N : ℝ)) - Real.log (1 - (m : ℝ) / ((N - F : ℕ) : ℝ))
        ≤ 4 * ((m : ℝ) / (N : ℝ)) * ((F : ℝ) / (N : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos h1pn_pos h1peff_pos)
      rw [Real.log_div h1pn_pos.ne' h1peff_pos.ne'] at h1
      have hnum : (1 - (m : ℝ) / (N : ℝ)) / (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) - 1
          = ((m : ℝ) / ((N - F : ℕ) : ℝ) - (m : ℝ) / (N : ℝ)) / (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) := by
        rw [div_sub_one h1peff_pos.ne']; congr 1; ring
      have hdiff_eq : (m : ℝ) / ((N - F : ℕ) : ℝ) - (m : ℝ) / (N : ℝ)
          = (m : ℝ) * (F : ℝ) / ((N : ℝ) * ((N - F : ℕ) : ℝ)) := by
        have hsub : ((N - F : ℕ) : ℝ) = (N : ℝ) - (F : ℝ) := Nat.cast_sub hN_ge_F.le
        field_simp [hN_pos.ne', hNF_pos.ne']; linarith only [hsub,
          show (m : ℝ) * (N : ℝ) - (m : ℝ) * ((N - F : ℕ) : ℝ) = (m : ℝ) * ((N : ℝ) - ((N - F : ℕ) : ℝ)) by ring]
      have h2 : (m : ℝ) * (F : ℝ) / ((N : ℝ) * ((N - F : ℕ) : ℝ))
          ≤ 2 * ((m : ℝ) / (N : ℝ)) * ((F : ℝ) / (N : ℝ)) := by
        have ha : (N : ℝ) * ((N : ℝ) / 2) ≤ (N : ℝ) * ((N - F : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hNF_ge hN_pos.le
        have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ (m : ℝ) * (F : ℝ)) (by positivity) ha
        have hrw : (m : ℝ) * (F : ℝ) / ((N : ℝ) * ((N : ℝ) / 2)) = 2 * ((m : ℝ) / (N : ℝ)) * ((F : ℝ) / (N : ℝ)) := by
          field_simp [hN_pos.ne']
        linarith only [hb, hrw]
      have h3 : ((m : ℝ) / ((N - F : ℕ) : ℝ) - (m : ℝ) / (N : ℝ)) / (1 - (m : ℝ) / ((N - F : ℕ) : ℝ))
          ≤ 2 * ((m : ℝ) / ((N - F : ℕ) : ℝ) - (m : ℝ) / (N : ℝ)) := by
        rw [div_le_iff₀ h1peff_pos]
        have hnn : 0 ≤ (m : ℝ) / ((N - F : ℕ) : ℝ) - (m : ℝ) / (N : ℝ) := by rw [hdiff_eq]; positivity
        nlinarith only [hpeff_le12, hnn]
      linarith only [h1, hnum, hdiff_eq, h2, h3]
    have hF_ub : (F : ℝ) ≤ (n : ℝ) * s / 2 := by
      have hsq := equitableMonoPairs_sq_identity (n := n) hk1
      have hr : (n % k) * (k - n % k) ≤ k * n :=
        le_trans (Nat.mul_le_mul hr_lt.le (Nat.sub_le k _)) (Nat.mul_le_mul_left k hkn)
      have hnat : k * (2 * F) ≤ n ^ 2 := by nlinarith only [hsq, hr]
      have hR : (k : ℝ) * (2 * (F : ℝ)) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      have hd := div_le_div_of_nonneg_right hR hk_pos.le
      rw [mul_div_cancel_left₀ _ hk_pos.ne', sq (n : ℝ), mul_div_assoc] at hd
      dsimp only [s]; linarith only [hd]
    have hhyp_gap : (F : ℝ) * (Real.log (1 - (m : ℝ) / (N : ℝ)) - Real.log (1 - (m : ℝ) / ((N - F : ℕ) : ℝ))) ≤ (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_gap (Nat.cast_nonneg F)
      have h2 : (F : ℝ) ^ 2 / (N : ℝ) ≤ s ^ 2 := by
        have ha : (F : ℝ) ^ 2 ≤ ((n : ℝ) * s / 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hF_ub 2
        have hb := div_le_div₀ (by positivity) ha (by positivity) hN_ge
        have hrw : ((n : ℝ) * s / 2) ^ 2 / ((n : ℝ) ^ 2 / 4) = s ^ 2 := by field_simp [hn_pos.ne']; ring
        linarith only [hb, hrw]
      have h3 : 4 * ((m : ℝ) / (N : ℝ)) * ((F : ℝ) ^ 2 / (N : ℝ)) ≤ 4 * (((m : ℝ) / (N : ℝ)) * s) * s := by
        have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * ((m : ℝ) / (N : ℝ)) by positivity)
        linarith only [hm, show 4 * ((m : ℝ) / (N : ℝ)) * s ^ 2 = 4 * (((m : ℝ) / (N : ℝ)) * s) * s by ring]
      have h4 : 4 * (((m : ℝ) / (N : ℝ)) * s) * s ≤ 12 * Real.log (n : ℝ) * s := by
        have hm := mul_le_mul_of_nonneg_right hps_le hs_pos.le
        linarith only [hm]
      have hrw : (F : ℝ) * (4 * ((m : ℝ) / (N : ℝ)) * ((F : ℝ) / (N : ℝ)))
          = 4 * ((m : ℝ) / (N : ℝ)) * ((F : ℝ) ^ 2 / (N : ℝ)) := by ring
      linarith only [h1, hrw, h3, h4, hlogs_le_k]
    -- Bound `|F * (qReal α c n - (-log(1 - m/N)))| ≤ k`:
    have hq_diff_F : 0 ≤ qReal α c (n : ℝ) - (-Real.log (1 - (m : ℝ) / (N : ℝ))) ∧
        (F : ℝ) * (qReal α c (n : ℝ) - (-Real.log (1 - (m : ℝ) / (N : ℝ)))) ≤ (k : ℝ) := by
      have h1p_pos : 0 < 1 - pReal α c (n : ℝ) := by linarith only [hp_le14]
      have hq_ge : -Real.log (1 - (m : ℝ) / (N : ℝ)) ≤ qReal α c (n : ℝ) := by
        dsimp only [qReal]
        have := Real.log_le_log h1p_pos (by linarith only [hpn_le_p] : 1 - pReal α c (n : ℝ) ≤ 1 - (m : ℝ) / (N : ℝ))
        linarith only [this]
      have hq_le : qReal α c (n : ℝ) - (-Real.log (1 - (m : ℝ) / (N : ℝ))) ≤ 2 / (N : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos h1pn_pos h1p_pos)
        rw [Real.log_div h1pn_pos.ne' h1p_pos.ne'] at h1
        have hrw : (1 - (m : ℝ) / (N : ℝ)) / (1 - pReal α c (n : ℝ)) - 1
            = (pReal α c (n : ℝ) - (m : ℝ) / (N : ℝ)) / (1 - pReal α c (n : ℝ)) := by
          field_simp [h1p_pos.ne']; ring
        have h2 : (pReal α c (n : ℝ) - (m : ℝ) / (N : ℝ)) / (1 - pReal α c (n : ℝ)) ≤ (1 / (N : ℝ)) / (3 / 4 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [hpn_ge_p]) (by norm_num) (by linarith only [hp_le14])
        have h3 : (1 / (N : ℝ)) / (3 / 4 : ℝ) ≤ 2 / (N : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]
          have hposN : (0 : ℝ) < 1 / (N : ℝ) := by positivity
          linarith only [hposN, show 2 / (N : ℝ) * (3 / 4 : ℝ) = (3 / 2 : ℝ) * (1 / (N : ℝ)) by ring]
        dsimp only [qReal]; linarith only [h1, hrw, h2, h3]
      refine ⟨by linarith only [hq_ge], ?_⟩
      have hm := mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg F)
      have hFN : (F : ℝ) * (2 / (N : ℝ)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hN_pos]; linarith only [hF_half]
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith only [hm, hFN, hk1R]
    -- Bound `|(F - k * s * (s - 1) / 2) * qReal α c n| ≤ k`:
    have hF_exact : (F : ℝ) = (k : ℝ) * (s * (s - 1) / 2) + (r : ℝ) * ((k - r : ℕ) : ℝ) / (2 * (k : ℝ)) := by
      have hsq := equitableMonoPairs_sq_identity (n := n) hk1
      have hsq_R : (k : ℝ) * (2 * (F : ℝ)) + (k : ℝ) * (n : ℝ)
          = (n : ℝ) ^ 2 + (r : ℝ) * ((k - r : ℕ) : ℝ) := by
        have hnat : k * (2 * F) + k * n = n ^ 2 + r * (k - r) := by
          dsimp only [F, r]; linarith only [hsq, show k * (2 * equitableMonoPairs n k + n) = k * (2 * equitableMonoPairs n k) + k * n by ring]
        exact_mod_cast hnat
      dsimp only [s]; field_simp [hk_pos.ne']
      linarith only [hsq_R]
    have hF_rem_le : 0 ≤ ((F : ℝ) - (k : ℝ) * (s * (s - 1) / 2)) * qReal α c (n : ℝ) ∧
        ((F : ℝ) - (k : ℝ) * (s * (s - 1) / 2)) * qReal α c (n : ℝ) ≤ (k : ℝ) := by
      have hq_nn : 0 ≤ qReal α c (n : ℝ) := by
        have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hp_nn : 0 ≤ pReal α c (n : ℝ) := by dsimp only [pReal]; positivity
        dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (n : ℝ) < 1 by linarith only [hp_le14]), hp_nn]
      have hq_le1 : qReal α c (n : ℝ) ≤ 1 := by
        have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hp_nn : 0 ≤ pReal α c (n : ℝ) := by dsimp only [pReal]; positivity
        have hq := le_log_one_sub_quad hp_nn (by linarith only [hp_le14])
        dsimp only [qReal]; nlinarith only [hq, hp_nn, hp_le14]
      have hrem_nn : 0 ≤ (r : ℝ) * ((k - r : ℕ) : ℝ) / (2 * (k : ℝ)) := by positivity
      have hrem_le : (r : ℝ) * ((k - r : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ (k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hr_le : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
        have hkr_le : ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k r
        nlinarith only [hr_le, hkr_le, hk_pos]
      rw [show (F : ℝ) - (k : ℝ) * (s * (s - 1) / 2) = (r : ℝ) * ((k - r : ℕ) : ℝ) / (2 * (k : ℝ)) by linarith only [hF_exact]]
      exact ⟨mul_nonneg hrem_nn hq_nn, by nlinarith only [hrem_le, hq_le1, hrem_nn, hq_nn]⟩
    have hq_diff_F_nn : 0 ≤ (F : ℝ) * (qReal α c (n : ℝ) - (-Real.log (1 - (m : ℝ) / (N : ℝ)))) :=
      mul_nonneg (Nat.cast_nonneg F) hq_diff_F.1
    have hlog_eq_neg : (F : ℝ) * Real.log (1 - (m : ℝ) / (N : ℝ)) = -((F : ℝ) * (-Real.log (1 - (m : ℝ) / (N : ℝ)))) := by ring
    have hq_exp : (F : ℝ) * (qReal α c (n : ℝ) - (-Real.log (1 - (m : ℝ) / (N : ℝ))))
        = (F : ℝ) * qReal α c (n : ℝ) - (F : ℝ) * (-Real.log (1 - (m : ℝ) / (N : ℝ))) := by ring
    have hgap_exp : (F : ℝ) * (Real.log (1 - (m : ℝ) / (N : ℝ)) - Real.log (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)))
        = (F : ℝ) * Real.log (1 - (m : ℝ) / (N : ℝ)) - (F : ℝ) * Real.log (1 - (m : ℝ) / ((N - F : ℕ) : ℝ)) := by ring
    rw [abs_le]; constructor <;>
      linarith only [hup, hlo, hhyp_gap, hgap_exp, hlog_eq_neg, hq_diff_F_nn, hq_diff_F.2, hq_exp,
        hF_rem_le.1, hF_rem_le.2,
        show (F : ℝ) * qReal α c (n : ℝ) - (k : ℝ) * (s * (s - 1) / 2) * qReal α c (n : ℝ)
          = ((F : ℝ) - (k : ℝ) * (s * (s - 1) / 2)) * qReal α c (n : ℝ) by ring]
  -- Combine `hT1_err` and `hT2_err`:
  have hks_eq : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
  have hphi_expand : (k : ℝ) * equitableSmoothPhi α c (k : ℝ) s
      = ((k : ℝ) * (s - 1) * Real.log (k : ℝ) - (1 / 2 : ℝ) * (k : ℝ) * Real.log s)
        - (k : ℝ) * (s * (s - 1) / 2) * qReal α c (n : ℝ) := by
    dsimp only [equitableSmoothPhi]; rw [hks_eq]; ring
  rw [hlog_split, hphi_expand]
  have h1 := abs_le.mp hT1_err
  have h2 := abs_le.mp hT2_err
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-! ### Part 4: Flagship Theorem 1.4(b) Regime C Upgrade to Sharp `O(1 / log N₀)` -/

/-- Helper isolating the per-`n` smooth-root proximity bound `|n / k - equitableSmoothRoot α c k| ≤ 22 / log k`
for any bad `n` in fiber `k = K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)`. -/
private lemma regimeC_bad_n_close_to_smoothRoot {α c ε ω_val : ℝ} {n k m_pow : ℕ}
    (hα1 : 1 ≤ α) (hc0 : 0 < c) (hε0 : 0 < ε) (hε2 : ε < 2)
    (hm_pow_ge : α + 2 ≤ (m_pow : ℝ))
    (hn10 : 10000 ≤ n)
    (hlog_req : max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2) ≤ Real.log (n : ℝ))
    (hlog_sm : L_smooth α c ≤ Real.log (n : ℝ))
    (hn001 : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ))
    (hmpow : (144 / c) * (Real.log (n : ℝ)) ^ m_pow ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hplo : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ pReal α c (n : ℝ))
    (hphi : pReal α c (n : ℝ) ≤ (2 - ε) / Real.log (n : ℝ))
    (hω4 : 4 ≤ ω_val) (hωhi : ω_val ≤ Real.log (n : ℝ))
    (hωp : ω_val * Real.sqrt (pReal α c (n : ℝ)) ≤ 1 / 100)
    (hkn_eq : K_eq_gnm n (M_ceil n (pReal α c (n : ℝ)) ω_val) (1 / ω_val) = k)
    (hcond_k : SmoothRootCond α c (k : ℝ))
    (hbad_lo : -(n : ℝ) / (k : ℝ) ≤ Real.log (Z_eq_gnm n (Nat.floor (pReal α c (n : ℝ) * (n.choose 2 : ℝ))) k))
    (hbad_hi : Real.log (Z_eq_gnm n (Nat.floor (pReal α c (n : ℝ) * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ))) :
    |(n : ℝ) / (k : ℝ) - equitableSmoothRoot α c k| ≤ 22 / Real.log (k : ℝ) := by
  have hloc := gnp_threshold_m0_bounds hε0 hε2 hn10 hlog_req hn001 hlog2 hplo hphi hω4 hωhi hωp
  dsimp only at hloc; rw [hkn_eq] at hloc
  have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog_req
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ k := le_trans hloc.2.2.2.2.2.1 hloc.2.2.2.2.2.2.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := le_trans hloc.2.2.2.2.1 (by exact_mod_cast hloc.2.2.2.2.2.2.1)
  have hkn_le : k ≤ n := hloc.2.2.2.2.2.2.2.1
  have hlogk12 : (10 : ℝ) ^ 12 ≤ Real.log (k : ℝ) := le_trans (le_max_left _ _) hcond_k.2.1
  have hlogk_α : 1000 * (α + 1) ^ 2 ≤ Real.log (k : ℝ) := le_trans (le_max_right _ _) hcond_k.2.1
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk12]
  set m := Nat.floor (pReal α c (n : ℝ) * (n.choose 2 : ℝ))
  set s : ℝ := (n : ℝ) / (k : ℝ)
  have hs_ge20 : 20 ≤ s := by have h1 := hloc.2.2.2.2.2.2.2.2.1; nlinarith only [h1, hlogn12]
  have hs_pos : 0 < s := by linarith only [hs_ge20]
  have hs0_ge1 : 1 ≤ n / k := by
    have hdiv := Nat.div_add_mod n k
    have hmod : n % k < k := Nat.mod_lt n hk1
    have hR : (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    have hmodR : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hmod
    have hge : s - 1 ≤ ((n / k : ℕ) : ℝ) := by
      dsimp only [s]; rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; nlinarith only [hR, hmodR]
    exact_mod_cast (show (1 : ℝ) ≤ ((n / k : ℕ) : ℝ) by linarith only [hs_ge20, hge])
  have hpn4 : pReal α c (n : ℝ) ≤ 1 / 4 := by
    have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
    have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
    linarith only [hphi, h1, h2]
  have hs_ub_n : s ≤ 6 * (Real.log (n : ℝ)) ^ (α + 1) / c := by
    have h1 : s ≤ (n : ℝ) / (K_gnm n (M_ceil n (pReal α c (n : ℝ)) ω_val) (1 / ω_val) : ℝ) :=
      div_le_div_of_nonneg_left hn_pos.le (Nat.cast_pos.mpr hloc.2.2.2.2.2.1) (by exact_mod_cast hloc.2.2.2.2.2.2.1)
    have h2 := hloc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hqp_ge : pReal α c (n : ℝ) ≤ -Real.log (1 - pReal α c (n : ℝ)) := by
      linarith only [log_one_sub_le (show pReal α c (n : ℝ) < 1 by linarith only [hpn4])]
    have h3 : 6 * Real.log (n : ℝ) / (-Real.log (1 - pReal α c (n : ℝ))) ≤ 6 * Real.log (n : ℝ) / pReal α c (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α)) hqp_ge
    have h4 : 6 * Real.log (n : ℝ) / pReal α c (n : ℝ) = 6 * (Real.log (n : ℝ)) ^ (α + 1) / c := by
      dsimp only [pReal]
      have hsp : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ α = (Real.log (n : ℝ)) ^ (α + 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
        rw [← Real.rpow_add hlogn_pos]; congr 1; ring
      field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogn_pos α).ne']
      linarith only [hsp, show 6 * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ α) = 6 * (Real.log (n : ℝ)) ^ (α + 1) by rw [hsp]]
    linarith only [h1, h2, h3, h4]
  have hlogs_le_k : 12 * Real.log (n : ℝ) * s ≤ (k : ℝ) := by
    have h1 : 12 * Real.log (n : ℝ) * s ≤ (72 / c) * (Real.log (n : ℝ)) ^ (α + 2) := by
      have hm := mul_le_mul_of_nonneg_left hs_ub_n (show 0 ≤ 12 * Real.log (n : ℝ) by positivity)
      have hsp : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (α + 1) = (Real.log (n : ℝ)) ^ (α + 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
        rw [← Real.rpow_add hlogn_pos]; congr 1; ring
      have hrw : 12 * Real.log (n : ℝ) * (6 * (Real.log (n : ℝ)) ^ (α + 1) / c)
          = (72 / c) * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (α + 1)) := by ring
      rw [hrw, hsp] at hm; exact hm
    have h2 : (Real.log (n : ℝ)) ^ (α + 2) ≤ (Real.log (n : ℝ)) ^ m_pow := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogn12]) hm_pow_ge
    have h3 : (72 / c) * (Real.log (n : ℝ)) ^ m_pow ≤ (144 / c) * (Real.log (n : ℝ)) ^ m_pow := by
      have hnn : 0 ≤ (Real.log (n : ℝ)) ^ m_pow / c := by positivity
      linarith only [hnn, show (72 / c) * (Real.log (n : ℝ)) ^ m_pow = 72 * ((Real.log (n : ℝ)) ^ m_pow / c) by ring,
        show (144 / c) * (Real.log (n : ℝ)) ^ m_pow = 144 * ((Real.log (n : ℝ)) ^ m_pow / c) by ring]
    have h4 : (72 / c) * (Real.log (n : ℝ)) ^ (α + 2) ≤ (72 / c) * (Real.log (n : ℝ)) ^ m_pow :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h1, h4, h3, hmpow, hk_ge_n13]
  have hsk : 2 * s ≤ (k : ℝ) := by nlinarith only [hlogs_le_k, hlogn12, hs_ge20]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [choose_two_cast]
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    nlinarith only [hnR]
  have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hpm_le4 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 4 := by
    have h1 : (m : ℝ) / (n.choose 2 : ℝ) ≤ pReal α c (n : ℝ) := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by
      have hp_nn : 0 ≤ pReal α c (n : ℝ) := by dsimp only [pReal]; positivity
      positivity))
    linarith only [h1, hpn4]
  have hF_half : (equitableMonoPairs n k : ℝ) ≤ (n.choose 2 : ℝ) / 2 := by
    have hFeq := equitableMonoPairs_le_ns_half (n := n) hk1
    have hk10 : (10 : ℝ) ≤ (k : ℝ) := by nlinarith only [hsk, hs_ge20]
    have hs_le : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / 10 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) hk10
    have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    nlinarith only [hFeq, hs_le, hnR, hN_ge, hn_pos]
  have hFm : equitableMonoPairs n k + m ≤ n.choose 2 := by
    have hm_le : (m : ℝ) ≤ (n.choose 2 : ℝ) / 4 := by linarith only [(div_le_iff₀ hN_pos).mp hpm_le4]
    exact_mod_cast (show ((equitableMonoPairs n k + m : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) by push_cast; linarith only [hF_half, hm_le, hN_pos])
  have hps_le : ((m : ℝ) / (n.choose 2 : ℝ)) * s ≤ 3 * Real.log (n : ℝ) := by
    have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ)) := by
      linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
    have hqs := (abs_le.mp hloc.2.2.2.2.2.2.2.2.2.2.1).2
    have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn_le)
    have h205 : 205 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
    have hm := mul_le_mul_of_nonneg_right hqn_ge hs_pos.le
    linarith only [hm, hqs, hlk, h205, hlogn12]
  have happrox := log_Z_eq_gnm_sub_log_choose_approx hα1 hc0 hn10 hk1 hkn_le hs0_ge1 hsk
    hloc.1 rfl hpn4 hFm hF_half hps_le hlogs_le_k
  have hlog_ch : 0 ≤ Real.log ((k.choose (n % k) : ℕ) : ℝ) ∧
      Real.log ((k.choose (n % k) : ℕ) : ℝ) ≤ (k : ℝ) := by
    have hr_lt : n % k < k := Nat.mod_lt n hk1
    have hch1 : 1 ≤ k.choose (n % k) := Nat.choose_pos hr_lt.le
    have hch2 : k.choose (n % k) ≤ 2 ^ k := nat_choose_le_two_pow k (n % k)
    constructor
    · exact Real.log_nonneg (by exact_mod_cast hch1)
    · have h1 := Real.log_le_log (Nat.cast_pos.mpr hch1) (by exact_mod_cast hch2 : ((k.choose (n % k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k)
      rw [Real.log_pow] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith only [h1, hl2, hk_pos]
  have hphi_le11 : |equitableSmoothPhi α c (k : ℝ) s| ≤ 11 := by
    have h1 := abs_le.mp happrox
    have hZ_lo : -(k : ℝ) ≤ Real.log (Z_eq_gnm n m k) := by linarith only [hbad_lo, hsk, show -(n : ℝ) / (k : ℝ) = -s by dsimp only [s]; ring]
    have hZ_hi : Real.log (Z_eq_gnm n m k) ≤ (k : ℝ) := by linarith only [hbad_hi, hsk]
    have htot : |(k : ℝ) * equitableSmoothPhi α c (k : ℝ) s| ≤ 11 * (k : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hlog_ch.1, hlog_ch.2, hZ_lo, hZ_hi]
    rw [abs_mul, abs_of_pos hk_pos] at htot
    exact le_of_mul_le_mul_left (by linarith only [htot]) hk_pos
  -- Bound `qReal α c n * s ∈ [1.99 log k, 2.01 log k]`:
  have hqn_s_bounds : (199 / 100 : ℝ) * Real.log (k : ℝ) ≤ qReal α c (n : ℝ) * s ∧
      qReal α c (n : ℝ) * s ≤ (201 / 100 : ℝ) * Real.log (k : ℝ) := by
    have hqs_m := abs_le.mp hloc.2.2.2.2.2.2.2.2.2.2.1
    have hpn_le_p : (m : ℝ) / (n.choose 2 : ℝ) ≤ pReal α c (n : ℝ) := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by
      have hp_nn : 0 ≤ pReal α c (n : ℝ) := by dsimp only [pReal]; positivity
      positivity))
    have hpn_ge_p : pReal α c (n : ℝ) - 1 / (n.choose 2 : ℝ) ≤ (m : ℝ) / (n.choose 2 : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one (pReal α c (n : ℝ) * (n.choose 2 : ℝ))]
    have hq_ge : -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ)) ≤ qReal α c (n : ℝ) := by
      dsimp only [qReal]
      have := Real.log_le_log (show 0 < 1 - pReal α c (n : ℝ) by linarith only [hpn4])
        (by linarith only [hpn_le_p] : 1 - pReal α c (n : ℝ) ≤ 1 - (m : ℝ) / (n.choose 2 : ℝ))
      linarith only [this]
    have hq_diff : qReal α c (n : ℝ) - (-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))) ≤ 2 / (n.choose 2 : ℝ) := by
      have h1p : 0 < 1 - pReal α c (n : ℝ) := by linarith only [hpn4]
      have h1m : 0 < 1 - (m : ℝ) / (n.choose 2 : ℝ) := by linarith only [hpm_le4]
      have h1 := Real.log_le_sub_one_of_pos (div_pos h1m h1p)
      rw [Real.log_div h1m.ne' h1p.ne'] at h1
      have hrw : (1 - (m : ℝ) / (n.choose 2 : ℝ)) / (1 - pReal α c (n : ℝ)) - 1
          = (pReal α c (n : ℝ) - (m : ℝ) / (n.choose 2 : ℝ)) / (1 - pReal α c (n : ℝ)) := by
        field_simp [h1p.ne']; ring
      have h2 : (pReal α c (n : ℝ) - (m : ℝ) / (n.choose 2 : ℝ)) / (1 - pReal α c (n : ℝ))
          ≤ (1 / (n.choose 2 : ℝ)) / (3 / 4 : ℝ) :=
        div_le_div₀ (by positivity) (by linarith only [hpn_ge_p]) (by norm_num) (by linarith only [hpn4])
      have h3 : (1 / (n.choose 2 : ℝ)) / (3 / 4 : ℝ) ≤ 2 / (n.choose 2 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have hposN : (0 : ℝ) < 1 / (n.choose 2 : ℝ) := by positivity
        linarith only [hposN, show 2 / (n.choose 2 : ℝ) * (3 / 4 : ℝ) = (3 / 2 : ℝ) * (1 / (n.choose 2 : ℝ)) by ring]
      dsimp only [qReal]; linarith only [h1, hrw, h2, h3]
    have hdiff_s : (qReal α c (n : ℝ) - (-Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ)))) * s ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hq_diff hs_pos.le
      have h1 : (2 / (n.choose 2 : ℝ)) * s ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hN_pos]
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
        have hs_le_n : s ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast hk1)
        nlinarith only [hN_ge, hnR, hs_le_n]
      linarith only [hm, h1]
    have h205 : 205 / Real.log (n : ℝ) ≤ 1 := by rw [div_le_one hlogn_pos]; linarith only [hlogn12]
    have hge_s := mul_le_mul_of_nonneg_right hq_ge hs_pos.le
    constructor <;> linarith only [hqs_m.1, hqs_m.2, hge_s, hdiff_s, h205, hlogk12]
  -- Verify `s ∈ [sLoSmooth α c k, sHiSmooth α c k]`:
  have hpk_pos : 0 < pReal α c (k : ℝ) := div_pos hc0 (Real.rpow_pos_of_pos hlogk_pos α)
  have hqk_pos : 0 < qReal α c (k : ℝ) := by
    dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (k : ℝ) < 1 by linarith only [hcond_k.2.2.1]), hpk_pos]
  have hs_ub_k : s ≤ 4 * (Real.log (k : ℝ)) ^ (α + 1) / c := by
    have hcond_n : SmoothRootCond α c (n : ℝ) := smoothRootCond_of_log_ge hα1 hc0 (by exact_mod_cast hn10) hlog_sm
    have hlogn_2k : Real.log (n : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have hlogs_50 : Real.log s ≤ Real.log (n : ℝ) / 50 := by
        have h2 := Real.log_le_log hs_pos hs_ub_n
        have hrw : 6 * (Real.log (n : ℝ)) ^ (α + 1) / c = (3 / 2 : ℝ) * ((4 / c) * (Real.log (n : ℝ)) ^ (α + 1)) := by ring
        rw [hrw, Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlogn_pos _).ne',
          Real.log_rpow hlogn_pos] at h2
        have hl32 : Real.log (3 / 2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
        have h100 : Real.log (n : ℝ) / (100 * α) ≤ Real.log (n : ℝ) / 100 :=
          div_le_div_of_nonneg_left hlogn_pos.le (by norm_num) (by linarith only [hα1])
        linarith only [h2, hl32, hcond_n.2.2.2, h100, hlogn12]
      have hlog_eq : Real.log (n : ℝ) = Real.log (k : ℝ) + Real.log s := by
        have : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [this, Real.log_mul hk_pos.ne' hs_pos.ne']
      linarith only [hlogs_50, hlog_eq, hlogk_pos]
    have hlogn_le_sharp : Real.log (n : ℝ) ≤ (1 + 1 / (50 * α)) * Real.log (k : ℝ) := by
      have h2 := Real.log_le_log hs_pos hs_ub_n
      have hrw : 6 * (Real.log (n : ℝ)) ^ (α + 1) / c = (3 / 2 : ℝ) * ((4 / c) * (Real.log (n : ℝ)) ^ (α + 1)) := by ring
      rw [hrw, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlogn_pos _).ne',
        Real.log_rpow hlogn_pos] at h2
      have hlln : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (k : ℝ)) + 1 := by
        have ha := Real.log_le_log hlogn_pos hlogn_2k
        rw [Real.log_mul (by norm_num) hlogk_pos.ne'] at ha
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith only [ha, hl2]
      have hl32 : Real.log (3 / 2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
      have hrem : 1 + (α + 1) ≤ Real.log (k : ℝ) / (100 * α) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 100 * α)]
        nlinarith only [hlogk_α, hα1]
      have hlogs_le : Real.log s ≤ Real.log (k : ℝ) / (50 * α) := by
        have hmul := mul_le_mul_of_nonneg_left hlln (by positivity : 0 ≤ α + 1)
        linarith only [h2, hl32, hmul, hcond_k.2.2.2, hrem,
          show Real.log (k : ℝ) / (100 * α) + Real.log (k : ℝ) / (100 * α) = Real.log (k : ℝ) / (50 * α) by ring]
      have hlog_eq : Real.log (n : ℝ) = Real.log (k : ℝ) + Real.log s := by
        have : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
        rw [this, Real.log_mul hk_pos.ne' hs_pos.ne']
      linarith only [hlogs_le, hlog_eq, show (1 + 1 / (50 * α)) * Real.log (k : ℝ) = Real.log (k : ℝ) + Real.log (k : ℝ) / (50 * α) by ring]
    have hrat_pow : (Real.log (n : ℝ) / Real.log (k : ℝ)) ^ α ≤ 105 / 100 := by
      have hrat : Real.log (n : ℝ) / Real.log (k : ℝ) ≤ 1 + 1 / (50 * α) := (div_le_iff₀ hlogk_pos).mpr hlogn_le_sharp
      have h1 : Real.log (n : ℝ) / Real.log (k : ℝ) ≤ Real.exp (1 / (50 * α)) :=
        le_trans hrat (by linarith [Real.add_one_le_exp (1 / (50 * α))])
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith only [hα1])
      rw [← Real.exp_mul, show 1 / (50 * α) * α = 1 / 50 by field_simp [(show 0 < α by linarith only [hα1]).ne']] at h2
      have hexp : Real.exp (1 / 50 : ℝ) ≤ 105 / 100 := by
        have h3 := Real.add_one_le_exp (-(1 / 50 : ℝ))
        rw [Real.exp_neg] at h3
        have h4 : (49 / 50 : ℝ) * Real.exp (1 / 50 : ℝ) ≤ 1 := by
          have hm := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (1 / 50 : ℝ)).le
          rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith only [hm]
        linarith only [h4]
      exact le_trans h2 hexp
    have hqn_ge_pk : pReal α c (k : ℝ) / (105 / 100 : ℝ) ≤ qReal α c (n : ℝ) := by
      have hpn_pos : 0 < pReal α c (n : ℝ) := div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α)
      have heq : pReal α c (k : ℝ) / pReal α c (n : ℝ) = (Real.log (n : ℝ) / Real.log (k : ℝ)) ^ α := by
        dsimp only [pReal]
        rw [Real.div_rpow hlogn_pos.le hlogk_pos.le]
        field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogk_pos α).ne', (Real.rpow_pos_of_pos hlogn_pos α).ne']
      have h1 : pReal α c (k : ℝ) / (105 / 100 : ℝ) ≤ pReal α c (n : ℝ) := by
        have ha := (div_le_iff₀ hpn_pos).mp (heq ▸ hrat_pow)
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 105 / 100)]; linarith only [ha]
      have h2 : pReal α c (n : ℝ) ≤ qReal α c (n : ℝ) := by
        dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (n : ℝ) < 1 by linarith only [hpn4])]
      exact le_trans h1 h2
    have h1 : s ≤ (201 / 100 : ℝ) * Real.log (k : ℝ) / (pReal α c (k : ℝ) / (105 / 100 : ℝ)) := by
      have hqn_pos : 0 < qReal α c (n : ℝ) := lt_of_lt_of_le (by positivity) hqn_ge_pk
      have ha : s ≤ (201 / 100 : ℝ) * Real.log (k : ℝ) / qReal α c (n : ℝ) := by
        rw [le_div_iff₀ hqn_pos]; linarith only [hqn_s_bounds.2, mul_comm s (qReal α c (n : ℝ))]
      exact le_trans ha (div_le_div_of_nonneg_left (by positivity) (by positivity) hqn_ge_pk)
    have h2 : (201 / 100 : ℝ) * Real.log (k : ℝ) / (pReal α c (k : ℝ) / (105 / 100 : ℝ))
        = (21105 / 10000 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c := by
      dsimp only [pReal]
      have hsp : Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α = (Real.log (k : ℝ)) ^ (α + 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (k : ℝ))]
        rw [← Real.rpow_add hlogk_pos]; congr 1; ring
      field_simp [hc0.ne', (Real.rpow_pos_of_pos hlogk_pos α).ne']
      linarith only [hsp, show 21105 * (Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ α) = 21105 * (Real.log (k : ℝ)) ^ (α + 1) by rw [hsp]]
    have hnn : 0 ≤ (Real.log (k : ℝ)) ^ (α + 1) / c := by positivity
    linarith only [h1, h2, hnn,
      show (21105 / 10000 : ℝ) * (Real.log (k : ℝ)) ^ (α + 1) / c = (21105 / 10000 : ℝ) * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring,
      show 4 * (Real.log (k : ℝ)) ^ (α + 1) / c = 4 * ((Real.log (k : ℝ)) ^ (α + 1) / c) by ring]
  have hq_ks := qReal_mul_bounds hα1 hc0 hcond_k (by linarith only [hs_ge20]) hs_ub_k
  have hks_eq : (k : ℝ) * s = (n : ℝ) := by dsimp only [s]; field_simp [hk_pos.ne']
  rw [hks_eq] at hq_ks
  have hs_lo : sLoSmooth α c (k : ℝ) ≤ s := by
    dsimp only [sLoSmooth]; rw [div_le_iff₀ hqk_pos]
    have hm := mul_le_mul_of_nonneg_right hq_ks.2.2.2 hs_pos.le
    linarith only [hqn_s_bounds.1, hm, hlogk_pos, mul_comm (qReal α c (k : ℝ)) s]
  have hs_hi : s ≤ sHiSmooth α c (k : ℝ) := by
    dsimp only [sHiSmooth]; rw [le_div_iff₀ hqk_pos]
    have hm := mul_le_mul_of_nonneg_right hq_ks.2.2.1 hs_pos.le
    nlinarith only [hqn_s_bounds.2, hm, hlogk_pos, mul_comm (qReal α c (k : ℝ)) s]
  exact le_trans (abs_sub_equitableSmoothRoot_le hα1 hc0 hcond_k hs_lo hs_hi)
    (div_le_div_of_nonneg_right (by linarith only [hphi_le11]) hlogk_pos.le)

set_option maxHeartbeats 1200000 in
/-- **THEOREM 1.4(b) IN `G(n, p)` (LOGARITHMIC DENSITIES `p(n) = c / (log n)^α`, SHARP `O(1 / log N₀)`):**
Resolves Open Problem 3 of Paper 13 v2! For fixed `α > 1, c > 0` or `α = 1, 0 < c < 2`, and
`ω(n) → ∞` with `ω(n) ≤ log n` and `ω(n) * √(p(n)) → 0`, there exists a natural-density-1 set
`S_eq ⊆ ℕ` with exceptional proportion **`O(1 / log N₀)`** on `[1, N₀]` along which
`P_{G(n, p(n))}(χ_eq(G) = K_eq(n, p(n))) → 1`! -/
theorem main_thm_1_4b_equitable_gnp_ae_one_point_log_sharp {α c : ℝ}
    (hreg : (1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2))
    (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop)
    (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
    (hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (c / (Real.log (n : ℝ)) ^ α)) atTop (nhds 0)) :
    let p : ℕ → ℝ := fun n => c / (Real.log (n : ℝ)) ^ α
    ∃ S_eq : Set ℕ,
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ S_eq →
        1 - δ ≤ gnpProb n (p n) (fun G =>
          equitableChromaticNumber G = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop,
        (((Finset.Icc 1 N₀).filter (fun n => n ∉ S_eq)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log (N₀ : ℝ)) := by
  intro p
  obtain ⟨hα1, hc0, hε0, hε2, hp_lo, hp_hi, hnp4⟩ := log_density_eventually_in_range hreg
  set ε : ℝ := if 1 < α then 1 else (2 - c) / 2
  set S_eq := goodSetGnpEq p ω
  have hred := gnp_one_point_reduction hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub hωp_zero
  refine ⟨S_eq, hred.2.2.1, ?_⟩
  set r₁ : ℕ := Nat.ceil (Real.exp (8 * α + 200))
  set m_pow : ℕ := Nat.ceil (α + 2)
  have hm_pow_ge : α + 2 ≤ (m_pow : ℝ) := Nat.le_ceil _
  set L_req : ℝ := max (max ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12 / ε ^ 2))
    (max (4 * L_smooth α c + 1000) (100 * (r₁ : ℝ) + 100 * α + 2000))
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      10000 ≤ n ∧ L_req ≤ Real.log (n : ℝ) ∧
      (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
      (144 / c) * (Real.log (n : ℝ)) ^ m_pow ≤ (n : ℝ) ^ (1 / 3 : ℝ) ∧
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n ∧
      p n ≤ (2 - ε) / Real.log (n : ℝ) ∧ 4 ≤ (n : ℝ) * p n ∧
      4 ≤ ω n ∧ ω n ≤ Real.log (n : ℝ) ∧ ω n * Real.sqrt (p n) ≤ 1 / 100 ∧
      (n ∉ S_eq →
        let k := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        (-(n : ℝ) / (k : ℝ) ≤ Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) ∧
         Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k) < 2 * ((n : ℝ) / (k : ℝ)))) := by
    have hlim_mpow := tendsto_log_pow_div_rpow_zero m_pow (by norm_num : (0 : ℝ) < 1 / 3)
    filter_upwards [eventually_ge_atTop 10000, tendsto_log_nat_atTop.eventually_ge_atTop L_req,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 : ℝ) ^ 6),
      (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hlim_mpow.eventually (Iic_mem_nhds (show 0 < c / 144 by positivity)),
      hp_lo, hp_hi, hnp4, hω_top.eventually_ge_atTop (4 : ℝ), hω_ub,
      hωp_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)), hred.2.2.2] with
      n hn hlog hn001 hlog2r hmpow hlo hhi hnp hω4 hωhi hωp hbad
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmp : (144 / c) * (Real.log (n : ℝ)) ^ m_pow ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hmpow
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 144 / c by positivity)
      have hrw : (144 / c) * (c / 144 * (n : ℝ) ^ (1 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by field_simp [hc0.ne']
      linarith only [h2, hrw]
    exact ⟨hn, hlog, hn001, (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mp hlog2r, hmp,
      hlo, hhi, hnp, hω4, hωhi, hωp, hbad⟩
  rw [Filter.eventually_atTop] at hall_ev
  rcases hall_ev with ⟨M₀, hM₀⟩
  set C_bad : ℝ := 140000 * (α + 1) * (2 : ℝ) ^ α * 200
  set C_blk : ℝ := 360 * (20 + C_bad)
  have hCbad_pos : 0 < C_bad := by dsimp only [C_bad]; positivity
  have hCblk_pos : 0 < C_blk := by dsimp only [C_blk]; positivity
  refine ⟨2 * C_blk + 10, by linarith only [hCblk_pos], ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max ((M₀ + 2) ^ 2) 100000, fun N₀ hN₀ => ?_⟩
  have hM₀_lt : M₀ < Nat.sqrt N₀ := by
    have h1 : (M₀ + 2) ^ 2 ≤ N₀ := le_trans (le_max_left _ _) hN₀
    have h2 : M₀ + 2 ≤ Nat.sqrt N₀ := (Nat.le_sqrt).mpr (by nlinarith only [h1])
    omega
  have hN₀M : M₀ ≤ N₀ := by have h1 := le_trans (le_max_left _ _) hN₀; nlinarith only [h1]
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN₀; omega)
  have hlogN₀_ge : (10 : ℝ) ^ 12 ≤ Real.log (N₀ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hM₀ N₀ hN₀M).2.1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := by linarith only [hlogN₀_ge]
  have hdyad := dyadic_bad_count_le (B := fun n => n ∉ S_eq) (N₀ := N₀) (m_lo := Nat.sqrt N₀)
    (C := C_blk) (G := Real.log (N₀ : ℝ)) hCblk_pos.le hlogN₀_pos ?_
  · have hsq_le : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) / Real.log (N₀ : ℝ) := by
      have hsq : ((Nat.sqrt N₀ : ℕ) : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hN₀_pos.le, sq]; exact_mod_cast Nat.sqrt_le N₀
      have hlog_sq : Real.log (N₀ : ℝ) ≤ Real.sqrt (N₀ : ℝ) := by
        have ha : Real.log (N₀ : ℝ) ≤ 4 * (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hN₀_pos] at h; linarith
        have hb : 4 ≤ (N₀ : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (4 : ℝ) ^ (4 : ℕ) ≤ (N₀ : ℝ) := by
            norm_num; exact_mod_cast (show 256 ≤ N₀ by have := le_trans (le_max_right _ _) hN₀; omega)
          have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
        have hsp : (N₀ : ℝ) ^ (1 / 4 : ℝ) * (N₀ : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N₀ : ℝ) := by
          rw [← Real.rpow_add hN₀_pos, Real.sqrt_eq_rpow]; norm_num
        nlinarith only [ha, hb, hsp, Real.rpow_pos_of_pos hN₀_pos (1 / 4 : ℝ)]
      rw [le_div_iff₀ hlogN₀_pos]
      have h1 := mul_le_mul hsq hlog_sq hlogN₀_pos.le (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hN₀_pos.le] at h1
    rw [div_le_iff₀ hN₀_pos]
    have hcoeff : (2 * C_blk + 1) * (N₀ : ℝ) / Real.log (N₀ : ℝ) ≤ (2 * C_blk + 10) / Real.log (N₀ : ℝ) * (N₀ : ℝ) := by
      rw [show (2 * C_blk + 10) / Real.log (N₀ : ℝ) * (N₀ : ℝ) = (2 * C_blk + 10) * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hN₀_pos]) hlogN₀_pos.le
    linarith only [hdyad, hsq_le, hcoeff,
      show (N₀ : ℝ) / Real.log (N₀ : ℝ) + 2 * C_blk * (N₀ : ℝ) / Real.log (N₀ : ℝ)
        = (2 * C_blk + 1) * (N₀ : ℝ) / Real.log (N₀ : ℝ) by ring]
  · -- Dyadic block `[a, b]` with `√N₀ < a ≤ b ≤ N₀` and `b ≤ 2 * a`:
    intro a b ha_gt hab hb_le hb2a
    have ha_ge : M₀ ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloga_req := (hM₀ a ha_ge).2.1
    have hloga_ge : (10 : ℝ) ^ 12 ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hloga_req
    have hloga_sm : 4 * L_smooth α c + 1000 ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hloga_req
    have hloga_r1 : 100 * (r₁ : ℝ) + 100 * α + 2000 ≤ Real.log (a : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hloga_req
    have hloga_pos : 0 < Real.log (a : ℝ) := by linarith only [hloga_ge]
    have hlogb_ge : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hab)
    have hlogb_pos : 0 < Real.log (b : ℝ) := lt_of_lt_of_le hloga_pos hlogb_ge
    have hlogb_le2a : Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) := by
      have h1 : Real.log (b : ℝ) ≤ Real.log (2 * (a : ℝ)) := Real.log_le_log hb_pos (by exact_mod_cast hb2a)
      rw [Real.log_mul (by norm_num) ha_pos.ne'] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [h1, hl2, hloga_ge]
    have hlogN₀_le3a : Real.log (N₀ : ℝ) ≤ 3 * Real.log (a : ℝ) := by
      have hN₀_le_a2 : (N₀ : ℝ) ≤ (a : ℝ) ^ 2 := by
        have hnat : N₀ < (Nat.sqrt N₀ + 1) ^ 2 := Nat.lt_succ_sqrt' N₀
        exact_mod_cast (show N₀ ≤ a ^ 2 by nlinarith only [hnat, ha_gt])
      have h1 := Real.log_le_log hN₀_pos hN₀_le_a2
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, hloga_pos]
    set q_b : ℝ := -Real.log (1 - p b)
    have hpb_pos : 0 < p b := div_pos hc0 (Real.rpow_pos_of_pos hlogb_pos α)
    have hpb_le14 : p b ≤ 1 / 4 := by
      have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.2.1
      have h2 : (2 - ε) / Real.log (b : ℝ) ≤ 2 / Real.log (b : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogb_pos.le
      have h3 : 2 / Real.log (b : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogb_pos (by norm_num)]; linarith only [hloga_ge, hlogb_ge]
      linarith only [h1, h2, h3]
    have hqb_pos : 0 < q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14]), hpb_pos]
    set X : ℝ := (b : ℝ) * q_b / Real.log (a : ℝ)
    set K_min : ℕ := Nat.floor (X / 24)
    set K_max : ℕ := Nat.ceil (4 * X)
    set s_max : ℝ := 12 * Real.log (b : ℝ) / q_b
    have hsmax_pos : 0 < s_max := by dsimp only [s_max]; positivity
    -- Lower bound `X / 24 ≥ a^{1/3}` so `K_min` is huge and `K_max ≤ 120 * K_min`:
    have hX24_ge : (a : ℝ) ^ (1 / 3 : ℝ) ≤ X / 24 := by
      have hplo_b := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.1
      have hqb_ge : p b ≤ q_b := by dsimp only [q_b]; linarith only [log_one_sub_le (show p b < 1 by linarith only [hpb_le14])]
      have hbp : (b : ℝ) ^ (1 / 3 : ℝ) * (Real.log (b : ℝ)) ^ 2 ≤ (b : ℝ) * q_b := by
        have hm := mul_le_mul_of_nonneg_left (le_trans hplo_b hqb_ge) hb_pos.le
        have hsp : (b : ℝ) * (b : ℝ) ^ (-(2 / 3 : ℝ)) = (b : ℝ) ^ (1 / 3 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (b : ℝ)]
          rw [← Real.rpow_add hb_pos]; norm_num
        rwa [← mul_assoc, hsp] at hm
      have ha13_le_b13 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (b : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hab) (by norm_num)
      dsimp only [X]; rw [div_div, le_div_iff₀ (by positivity)]
      have hlog_sq : 24 * Real.log (a : ℝ) ≤ (Real.log (b : ℝ)) ^ 2 := by nlinarith only [hlogb_ge, hloga_ge]
      nlinarith only [hbp, ha13_le_b13, hlog_sq, Real.rpow_pos_of_pos ha_pos (1 / 3 : ℝ)]
    have ha13_ge : (10 : ℝ) ^ 6 ≤ (a : ℝ) ^ (1 / 3 : ℝ) := by
      have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by have := (hM₀ a ha_ge).1; omega)
      exact le_trans (hM₀ a ha_ge).2.2.1 (Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num))
    have hKmin_ge : (a : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (K_min : ℝ) := by
      have hlt := Nat.sub_one_lt_floor (X / 24)
      linarith only [hlt, hX24_ge, ha13_ge]
    have hKmin_ge10 : 10000 ≤ K_min := by
      exact_mod_cast (show (10000 : ℝ) ≤ (K_min : ℝ) by linarith only [hKmin_ge, ha13_ge])
    have hKmin_pos : (0 : ℝ) < (K_min : ℝ) := by exact_mod_cast (show 0 < K_min by omega)
    have hKmin_le_a : K_min ≤ a := by
      have h1 : (K_min : ℝ) ≤ X / 24 := Nat.floor_le (by positivity)
      have hqb_le1 : q_b ≤ 1 := by
        have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
        dsimp only [q_b]; nlinarith only [hq, hpb_pos, hpb_le14]
      have h2 : X / 24 ≤ (a : ℝ) := by
        dsimp only [X]; rw [div_div, div_le_iff₀ (by positivity)]
        have hb_R : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
        nlinarith only [hb_R, hqb_le1, hloga_ge, ha_pos]
      exact_mod_cast (le_trans h1 h2)
    have hKmax_le_120 : (K_max : ℝ) ≤ 120 * (K_min : ℝ) := by
      have h1 : (K_max : ℝ) < 4 * X + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : X / 25 ≤ (K_min : ℝ) := by
        have hlt := Nat.sub_one_lt_floor (X / 24)
        linarith only [hlt, hX24_ge, ha13_ge]
      linarith only [h1, h2, hX24_ge, ha13_ge]
    have hKmin_lt_Kmax : K_min < K_max := by
      have h1 : (K_min : ℝ) ≤ X / 24 := Nat.floor_le (by positivity)
      have h2 : 4 * X ≤ (K_max : ℝ) := Nat.le_ceil _
      exact_mod_cast (show (K_min : ℝ) < (K_max : ℝ) by linarith only [h1, h2, hX24_ge, ha13_ge])
    have hKmax_le_diff : K_min ≤ K_max + 1 - K_min := by
      have h1 : (K_min : ℝ) ≤ X / 24 := Nat.floor_le (by positivity)
      have h2 : 4 * X ≤ (K_max : ℝ) := Nat.le_ceil _
      have h3 : 2 * (K_min : ℝ) ≤ (K_max : ℝ) := by linarith only [h1, h2, hX24_ge, ha13_ge]
      have h4 : 2 * K_min ≤ K_max := by exact_mod_cast h3
      omega
    have hlogKmin_ge : (1 / 4 : ℝ) * Real.log (a : ℝ) ≤ Real.log (K_min : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hKmin_ge
      rw [Real.log_div (Real.rpow_pos_of_pos ha_pos _).ne' (by norm_num), Real.log_rpow ha_pos] at h1
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [h1, hl2, hloga_ge]
    have hlogKmax_le2 : Real.log (K_max : ℝ) ≤ 2 * Real.log (K_min : ℝ) := by
      have h1 : (K_max : ℝ) ≤ (K_min : ℝ) ^ 2 := by
        have hKminR : (10000 : ℝ) ≤ (K_min : ℝ) := by exact_mod_cast hKmin_ge10
        nlinarith only [hKmax_le_120, hKminR]
      have h2 := Real.log_le_log (by exact_mod_cast (show 0 < K_max by omega)) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    have hcond_ge_Kmin : ∀ t : ℝ, (K_min : ℝ) ≤ t → SmoothRootCond α c t := fun t ht => by
      have hKminR : (10000 : ℝ) ≤ (K_min : ℝ) := by exact_mod_cast hKmin_ge10
      have hlogt : Real.log (K_min : ℝ) ≤ Real.log t := Real.log_le_log hKmin_pos ht
      exact smoothRootCond_of_log_ge hα1 hc0 (le_trans hKminR ht)
        (by linarith only [hlogt, hlogKmin_ge, hloga_sm])
    have hsmax_ge_big : 4 * (Real.log (b : ℝ)) ^ 2 ≤ s_max := by
      have hqb_le3 : q_b ≤ 3 / Real.log (b : ℝ) := by
        have h1 := (hM₀ b (le_trans ha_ge hab)).2.2.2.2.2.2.1
        have h2 : p b ≤ 2 / Real.log (b : ℝ) := le_trans h1 (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogb_pos.le)
        have hq := le_log_one_sub_quad hpb_pos.le (by linarith only [hpb_le14])
        have hp2 : p b ^ 2 ≤ 1 / Real.log (b : ℝ) := by
          have ha := pow_le_pow_left₀ hpb_pos.le h2 2
          have hb' : (2 / Real.log (b : ℝ)) ^ 2 ≤ 1 / Real.log (b : ℝ) := by
            rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogb_pos) hlogb_pos]; nlinarith only [hloga_ge, hlogb_ge]
          exact le_trans ha hb'
        dsimp only [q_b]; linarith only [hq, h2, hp2, show 2 / Real.log (b : ℝ) + 1 / Real.log (b : ℝ) = 3 / Real.log (b : ℝ) by ring]
      dsimp only [s_max]; rw [le_div_iff₀ hqb_pos]
      have h1 := mul_le_mul_of_nonneg_left hqb_le3 (show 0 ≤ 4 * (Real.log (b : ℝ)) ^ 2 by positivity)
      have hrw : 4 * (Real.log (b : ℝ)) ^ 2 * (3 / Real.log (b : ℝ)) = 12 * Real.log (b : ℝ) := by
        field_simp [hlogb_pos.ne']; ring
      linarith only [h1, hrw]
    -- Monotonicity of `x * q(p(x))` on `[a, b)`:
    have hqn_mono_step : ∀ x, a ≤ x → x < b →
        (x : ℝ) * (-Real.log (1 - p x)) ≤ ((x + 1 : ℕ) : ℝ) * (-Real.log (1 - p (x + 1))) := by
      intro x hxa hxb
      have hxM : M₀ ≤ x := le_trans ha_ge hxa
      obtain ⟨hx10, hlogx_req, _, _, _, _, hxhi, hxnp, _, _, _, _⟩ := hM₀ x hxM
      have hlogx12 : (10 : ℝ) ^ 12 ≤ Real.log (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogx_req
      have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith only [hlogx12]
      have hlogx_ge : max 100 (4 * α) ≤ Real.log (x : ℝ) := by
        have ha1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogx_req
        exact max_le (by linarith only [hlogx12]) (by linarith only [ha1, hα1, Nat.cast_nonneg (α := ℝ) r₁])
      have hpx4 : p x ≤ 1 / 4 := by
        have h1 : (2 - ε) / Real.log (x : ℝ) ≤ 2 / Real.log (x : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogx_pos.le
        have h2 : 2 / Real.log (x : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogx_pos (by norm_num)]; linarith only [hlogx12]
        linarith only [hxhi, h1, h2]
      exact (log_seq_step_bounds hα1 hc0 hx10 hlogx_ge hpx4 hxnp).2.2.2
    -- Per-`n` bounds for `n ∈ Icc a b`:
    have hn_prop : ∀ n ∈ Finset.Icc a b,
        let k := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
        K_min ≤ k ∧ k ≤ K_max ∧ (n : ℝ) / (k : ℝ) ≤ s_max ∧
        |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)| ≤ 205 / Real.log (a : ℝ) := by
      intro n hn_mem
      have hnb := Finset.mem_Icc.mp hn_mem
      have ha_n : M₀ ≤ n := le_trans ha_ge hnb.1
      obtain ⟨hn10, hlogn_req, hn001, hlog2, _, hplo, hphi, _, hω4, hωhi, hωp, _⟩ := hM₀ n ha_n
      have hloc := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
      dsimp only at hloc
      obtain ⟨_, _, _, _, _, hK1, hK_Keq, _, _, _, hKeq_qs, hKeq_ub, hsK_ub, _⟩ := hloc
      have hnq_le_bq : (n : ℝ) * (-Real.log (1 - p n)) ≤ (b : ℝ) * q_b := by
        have haux : ∀ y, n ≤ y → y ≤ b → (n : ℝ) * (-Real.log (1 - p n)) ≤ (y : ℝ) * (-Real.log (1 - p y)) := by
          intro y hny hyb
          induction y, hny using Nat.le_induction with
          | base => exact le_rfl
          | succ y hny' ih => exact le_trans (ih (by omega)) (hqn_mono_step y (by omega) (by omega))
        exact haux b hnb.2 le_rfl
      have hloga_le_n : Real.log (a : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos (by exact_mod_cast hnb.1)
      have hlogn_le_b : Real.log (n : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hnb.2)
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hloga_pos hloga_le_n
      have hqp_ge_qb : q_b ≤ -Real.log (1 - p n) := by
        have hpb_le_pn : p b ≤ p n := by
          dsimp only [p]
          exact div_le_div_of_nonneg_left hc0.le (Real.rpow_pos_of_pos hlogn_pos α)
            (Real.rpow_le_rpow hlogn_pos.le hlogn_le_b (by linarith only [hα1]))
        have hpn4 : p n ≤ 1 / 4 := by
          have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
          have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hloga_ge, hloga_le_n]
          linarith only [hphi, h1, h2]
        dsimp only [q_b]; linarith [Real.log_le_log (show 0 < 1 - p n by linarith only [hpn4]) (by linarith only [hpb_le_pn] : 1 - p n ≤ 1 - p b)]
      have hs_le_smax : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ s_max := by
        dsimp only [s_max]
        have h1 : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ)
            ≤ (n : ℝ) / (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_Keq)
        have h2 : 6 * Real.log (n : ℝ) / (-Real.log (1 - p n)) ≤ 6 * Real.log (b : ℝ) / q_b :=
          div_le_div₀ (by positivity) (by linarith only [hlogn_le_b]) hqb_pos hqp_ge_qb
        have hpos : 0 < Real.log (b : ℝ) / q_b := div_pos hlogb_pos hqb_pos
        linarith only [h1, hsK_ub, h2, hpos, show 12 * Real.log (b : ℝ) / q_b = 6 * Real.log (b : ℝ) / q_b + 6 * (Real.log (b : ℝ) / q_b) by ring]
      have hk_ge_Kmin : K_min ≤ K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) := by
        have hKeq_pos : (0 : ℝ) < (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) :=
          Nat.cast_pos.mpr (le_trans hK1 hK_Keq)
        have h1 : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ 12 * Real.log (a : ℝ) / q_b := by
          have ha : (n : ℝ) / (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ 6 * Real.log (b : ℝ) / q_b :=
            le_trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hK1) (by exact_mod_cast hK_Keq))
              (le_trans hsK_ub (div_le_div₀ (by positivity) (by linarith only [hlogn_le_b]) hqb_pos hqp_ge_qb))
          exact le_trans ha (div_le_div_of_nonneg_right (by linarith only [hlogb_le2a]) hqb_pos.le)
        have h2 : (n : ℝ) * q_b / (12 * Real.log (a : ℝ)) ≤ (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have h1' := (div_le_iff₀ hKeq_pos).mp h1
          have hmul := mul_le_mul_of_nonneg_right h1' hqb_pos.le
          have hrw : 12 * Real.log (a : ℝ) / q_b * (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) * q_b
              = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) * (12 * Real.log (a : ℝ)) := by
            field_simp [hqb_pos.ne']
          linarith only [hmul, hrw]
        have h3 : X / 24 ≤ (n : ℝ) * q_b / (12 * Real.log (a : ℝ)) := by
          dsimp only [X]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hbn : (b : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show b ≤ 2 * n by omega)
          have hql : 0 < q_b * Real.log (a : ℝ) := mul_pos hqb_pos hloga_pos
          nlinarith only [hbn, hql, show (b : ℝ) * q_b * (12 * Real.log (a : ℝ)) = 12 * (b : ℝ) * (q_b * Real.log (a : ℝ)) by ring,
            show (n : ℝ) * q_b * (Real.log (a : ℝ) * 24) = 24 * (n : ℝ) * (q_b * Real.log (a : ℝ)) by ring]
        exact_mod_cast (le_trans (Nat.floor_le (by positivity)) (le_trans h3 h2))
      have hk_le_Kmax : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) ≤ K_max := by
        have h1 : (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℝ) ≤ 4 * X :=
          le_trans hKeq_ub (by
            dsimp only [X]
            have hrw : 4 * ((b : ℝ) * q_b / Real.log (a : ℝ)) = 4 * (b : ℝ) * q_b / Real.log (a : ℝ) := by ring
            rw [hrw]
            exact div_le_div₀ (by positivity) (by linarith only [hnq_le_bq]) hloga_pos hloga_le_n)
        exact_mod_cast (le_trans h1 (Nat.le_ceil _))
      exact ⟨hk_ge_Kmin, hk_le_Kmax, hs_le_smax, le_trans hKeq_qs (div_le_div_of_nonneg_left (by norm_num) hloga_pos hloga_le_n)⟩
    set B_blk := (Finset.Icc a b).filter (fun n => n ∉ S_eq)
    set δ : ℝ := 200 / Real.log (a : ℝ)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_half : δ < 1 / 2 := by dsimp only [δ]; rw [div_lt_iff₀ hloga_pos]; linarith only [hloga_ge]
    set K_range := Finset.Icc K_min K_max
    set K_good := K_range.filter (fun k => δ ≤ Int.fract (equitableSmoothRoot α c k) ∧ Int.fract (equitableSmoothRoot α c k) ≤ 1 - δ)
    set K_bad := K_range.filter (fun k => Int.fract (equitableSmoothRoot α c k) < δ ∨ 1 - δ < Int.fract (equitableSmoothRoot α c k))
    have hpart_split : B_blk.card
        ≤ (∑ k ∈ K_good, (B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card)
          + (∑ k ∈ K_bad, (B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card) := by
      have hsub1 : B_blk ⊆ K_range.biUnion (fun k => B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)) := by
        intro n hn
        have hp := hn_prop n (Finset.mem_filter.mp hn).1
        exact Finset.mem_biUnion.mpr ⟨K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n),
          Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
      have htot := le_trans (Finset.card_le_card hsub1) Finset.card_biUnion_le
      have hK_union : K_range = K_good ∪ K_bad := by
        ext k; simp only [K_good, K_bad, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hk
          by_cases h1 : δ ≤ Int.fract (equitableSmoothRoot α c k) ∧ Int.fract (equitableSmoothRoot α c k) ≤ 1 - δ
          · exact Or.inl ⟨hk, h1⟩
          · refine Or.inr ⟨hk, ?_⟩
            by_cases hlt : Int.fract (equitableSmoothRoot α c k) < δ
            · exact Or.inl hlt
            · exact Or.inr (by push Not at hlt h1; exact h1 hlt)
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      have hK_disj : Disjoint K_good K_bad := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have ha := (Finset.mem_filter.mp h1).2
        have hb := (Finset.mem_filter.mp h2).2
        rcases hb with hlt | hgt
        · linarith only [ha.1, hlt]
        · linarith only [ha.2, hgt]
      rw [hK_union, Finset.sum_union hK_disj] at htot; exact htot
    -- Bound `#K_bad` via `monotone_step_fract_bad_upper`!
    have hKbad_card : (K_bad.card : ℝ) ≤ C_bad * (K_max : ℝ) / Real.log (a : ℝ) := by
      set d_min : ℝ := (Real.log (K_min : ℝ)) ^ α / (12 * c * (K_max : ℝ))
      set d_max : ℝ := 12 * (α + 1) * (2 * Real.log (K_min : ℝ)) ^ α / (c * (K_min : ℝ))
      have hlogKmin_pos : 0 < Real.log (K_min : ℝ) := by linarith only [hlogKmin_ge, hloga_ge]
      have hdmin_pos : 0 < d_min := by dsimp only [d_min]; positivity
      have hdmax_le : d_min ≤ d_max := by
        dsimp only [d_min, d_max]
        have h1 : (Real.log (K_min : ℝ)) ^ α ≤ (2 * Real.log (K_min : ℝ)) ^ α :=
          Real.rpow_le_rpow hlogKmin_pos.le (by linarith only [hlogKmin_pos]) (by linarith only [hα1])
        have h2 : c * (K_min : ℝ) ≤ 12 * c * (K_max : ℝ) := by
          have : (K_min : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hKmin_lt_Kmax.le
          nlinarith only [this, hc0, hKmin_pos]
        have h3 : (Real.log (K_min : ℝ)) ^ α / (12 * c * (K_max : ℝ))
            ≤ (2 * Real.log (K_min : ℝ)) ^ α / (c * (K_min : ℝ)) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
        have hnn : 0 ≤ (2 * Real.log (K_min : ℝ)) ^ α / (c * (K_min : ℝ)) := by positivity
        nlinarith only [h3, hnn, hα1, show 12 * (α + 1) * (2 * Real.log (K_min : ℝ)) ^ α / (c * (K_min : ℝ))
          = 12 * (α + 1) * ((2 * Real.log (K_min : ℝ)) ^ α / (c * (K_min : ℝ))) by ring]
      have hIcc_eq : K_range = Finset.Ico K_min (K_max + 1) := by ext k; simp only [K_range, Finset.mem_Icc, Finset.mem_Ico]; omega
      have hcnt := monotone_step_fract_bad_upper (a := equitableSmoothRoot α c)
        (L := K_min) (R := K_max + 1) (d_min := d_min) (d_max := d_max) (δ := δ)
        (by omega) hdmin_pos hdmax_le hδ_pos hδ_half ?_
      · rw [← hIcc_eq] at hcnt
        have h3_le : (3 : ℝ) ≤ ((K_max + 1 - K_min : ℕ) : ℝ) * d_max := by
          have h1 : (K_min : ℝ) ≤ ((K_max + 1 - K_min : ℕ) : ℝ) := by exact_mod_cast hKmax_le_diff
          have h2 : (K_min : ℝ) * d_max = 12 * (α + 1) * (2 * Real.log (K_min : ℝ)) ^ α / c := by
            dsimp only [d_max]; field_simp [hKmin_pos.ne', hc0.ne']
          have hpKmin := (hcond_ge_Kmin (K_min : ℝ) le_rfl).2.2.1
          have hpow_ge : 100 * c ≤ (Real.log (K_min : ℝ)) ^ α := by
            dsimp only [pReal] at hpKmin
            have h := (div_le_div_iff₀ (Real.rpow_pos_of_pos hlogKmin_pos α) (by norm_num : (0 : ℝ) < 100)).mp hpKmin
            linarith only [h]
          have hpow2 : (Real.log (K_min : ℝ)) ^ α ≤ (2 * Real.log (K_min : ℝ)) ^ α :=
            Real.rpow_le_rpow hlogKmin_pos.le (by linarith only [hlogKmin_pos]) (by linarith only [hα1])
          have h3 : (1200 : ℝ) ≤ 12 * (α + 1) * (2 * Real.log (K_min : ℝ)) ^ α / c := by
            rw [le_div_iff₀ hc0]; nlinarith only [hpow_ge, hpow2, hα1, hc0]
          have h4 := mul_le_mul_of_nonneg_right h1 (lt_of_lt_of_le hdmin_pos hdmax_le).le
          linarith only [h4, h2, h3]
        have h1_le_rat : (1 : ℝ) ≤ 2 * δ / d_min := by
          rw [one_le_div hdmin_pos]
          dsimp only [d_min, δ]
          rw [div_le_iff₀ (by positivity)]
          have hlogK_le_a : Real.log (K_min : ℝ) ≤ Real.log (a : ℝ) :=
            Real.log_le_log hKmin_pos (by exact_mod_cast hKmin_le_a)
          have hmpow_a := (hM₀ a ha_ge).2.2.2.2.1
          have hlog_a_ge1 : 1 ≤ Real.log (a : ℝ) := by linarith only [hloga_ge]
          have hpow_le : (Real.log (a : ℝ)) ^ (α + 1) ≤ (Real.log (a : ℝ)) ^ m_pow := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hlog_a_ge1 (by linarith only [hm_pow_ge])
          have hKmax_ge : (a : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (K_max : ℝ) :=
            le_trans hKmin_ge (by exact_mod_cast hKmin_lt_Kmax.le)
          have ha1 : (Real.log (K_min : ℝ)) ^ α * Real.log (a : ℝ) ≤ (Real.log (a : ℝ)) ^ (α + 1) := by
            have h := Real.rpow_le_rpow hlogKmin_pos.le hlogK_le_a (by linarith only [hα1])
            have hsp : (Real.log (a : ℝ)) ^ α * Real.log (a : ℝ) = (Real.log (a : ℝ)) ^ (α + 1) := by
              conv_lhs => rhs; rw [← Real.rpow_one (Real.log (a : ℝ))]
              rw [← Real.rpow_add hloga_pos]
            nlinarith only [h, hsp, hloga_pos]
          have ha2 : (Real.log (K_min : ℝ)) ^ α * Real.log (a : ℝ) ≤ (c / 144) * (a : ℝ) ^ (1 / 3 : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hmpow_a (show 0 ≤ c / 144 by positivity)
            have hrw : (c / 144) * ((144 / c) * (Real.log (a : ℝ)) ^ m_pow) = (Real.log (a : ℝ)) ^ m_pow := by field_simp [hc0.ne']
            linarith only [ha1, hpow_le, h, hrw]
          have hrew : 2 * (200 / Real.log (a : ℝ)) * (12 * c * (K_max : ℝ))
              = 4800 * c * (K_max : ℝ) / Real.log (a : ℝ) := by ring
          rw [hrew, le_div_iff₀ hloga_pos]
          nlinarith only [ha2, hKmax_ge, hc0, Real.rpow_pos_of_pos ha_pos (1 / 3 : ℝ)]
        have hprod_le : (((K_max + 1 - K_min : ℕ) : ℝ) * d_max + 3) * (2 * δ / d_min + 1)
            ≤ 8 * (((K_max + 1 - K_min : ℕ) : ℝ) * d_max) * (δ / d_min) := by
          have h1 : ((K_max + 1 - K_min : ℕ) : ℝ) * d_max + 3 ≤ 2 * (((K_max + 1 - K_min : ℕ) : ℝ) * d_max) := by linarith only [h3_le]
          have h2 : 2 * δ / d_min + 1 ≤ 4 * (δ / d_min) := by
            linarith only [h1_le_rat, show 2 * δ / d_min = 2 * (δ / d_min) by ring]
          have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith only [hm, show 2 * (((K_max + 1 - K_min : ℕ) : ℝ) * d_max) * (4 * (δ / d_min))
            = 8 * (((K_max + 1 - K_min : ℕ) : ℝ) * d_max) * (δ / d_min) by ring]
        have hdiff_le_Kmax : ((K_max + 1 - K_min : ℕ) : ℝ) ≤ (K_max : ℝ) := by
          exact_mod_cast (show K_max + 1 - K_min ≤ K_max by omega)
        have hrat_d : d_max / d_min ≤ 17280 * (α + 1) * (2 : ℝ) ^ α := by
          dsimp only [d_min, d_max]
          rw [Real.mul_rpow (by norm_num) hlogKmin_pos.le]
          have hrew : 12 * (α + 1) * ((2 : ℝ) ^ α * (Real.log (K_min : ℝ)) ^ α) / (c * (K_min : ℝ))
              / ((Real.log (K_min : ℝ)) ^ α / (12 * c * (K_max : ℝ)))
              = 144 * (α + 1) * (2 : ℝ) ^ α * ((K_max : ℝ) / (K_min : ℝ)) := by
            field_simp [hc0.ne', hKmin_pos.ne', (Real.rpow_pos_of_pos hlogKmin_pos α).ne']; ring
          rw [hrew]
          have hratK : (K_max : ℝ) / (K_min : ℝ) ≤ 120 := (div_le_iff₀ hKmin_pos).mpr hKmax_le_120
          have hnn : 0 ≤ 144 * (α + 1) * (2 : ℝ) ^ α := by positivity
          nlinarith only [hratK, hnn]
        have hfin : 8 * (((K_max + 1 - K_min : ℕ) : ℝ) * d_max) * (δ / d_min)
            ≤ C_bad * (K_max : ℝ) / Real.log (a : ℝ) := by
          have hrw : 8 * (((K_max + 1 - K_min : ℕ) : ℝ) * d_max) * (δ / d_min)
              = 8 * (d_max / d_min) * ((K_max + 1 - K_min : ℕ) : ℝ) * (200 / Real.log (a : ℝ)) := by
            dsimp only [δ]; field_simp [hdmin_pos.ne', hloga_pos.ne']
          rw [hrw]
          have h1 := mul_le_mul hrat_d hdiff_le_Kmax (Nat.cast_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8))
            (show 0 ≤ 200 / Real.log (a : ℝ) by positivity)
          have h3 : 8 * (17280 * (α + 1) * (2 : ℝ) ^ α * (K_max : ℝ)) * (200 / Real.log (a : ℝ))
              = 138240 * (α + 1) * (2 : ℝ) ^ α * 200 * (K_max : ℝ) / Real.log (a : ℝ) := by ring
          have hnn : 0 ≤ (α + 1) * (2 : ℝ) ^ α * 200 * (K_max : ℝ) / Real.log (a : ℝ) := by positivity
          dsimp only [C_bad]
          linarith only [h2, h3, hnn,
            show 140000 * (α + 1) * (2 : ℝ) ^ α * 200 * (K_max : ℝ) / Real.log (a : ℝ)
              = 140000 * ((α + 1) * (2 : ℝ) ^ α * 200 * (K_max : ℝ) / Real.log (a : ℝ)) by ring,
            show 138240 * (α + 1) * (2 : ℝ) ^ α * 200 * (K_max : ℝ) / Real.log (a : ℝ)
              = 138240 * ((α + 1) * (2 : ℝ) ^ α * 200 * (K_max : ℝ) / Real.log (a : ℝ)) by ring]
        exact le_trans hcnt (le_trans hprod_le hfin)
      · intro k hk_lo hk_hi
        have hk_le : k ≤ K_max := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogk_ge : Real.log (K_min : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hKmin_pos (by exact_mod_cast hk_lo)
        have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.log (K_min : ℝ) :=
          le_trans (Real.log_le_log hk_pos (by exact_mod_cast hk_le)) hlogKmax_le2
        have hst := equitableSmoothRoot_step_bounds hα1 hc0
          (hcond_ge_Kmin (k : ℝ) (by exact_mod_cast hk_lo))
          (hcond_ge_Kmin ((k + 1 : ℕ) : ℝ) (by exact_mod_cast (show K_min ≤ k + 1 by omega)))
          (fun t ht _ => hcond_ge_Kmin t (le_trans (by exact_mod_cast hk_lo) ht))
        constructor
        · refine le_trans ?_ hst.1
          dsimp only [d_min]
          exact div_le_div₀ (by positivity)
            (Real.rpow_le_rpow hlogKmin_pos.le hlogk_ge (by linarith only [hα1]))
            (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_le) (by positivity))
        · refine le_trans hst.2 ?_
          dsimp only [d_max]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hlogKmin_pos, hlogk_ge]) hlogk_le (by linarith only [hα1])) (by positivity))
            (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hk_lo) hc0.le)
    -- Shared fiber helper for any `k ∈ K_range` (gives `|S_k| ≤ s_max` for ALL `k`, and `|S_k| ≤ 20 * s_max / log a` for `k ∈ K_good`!):
    have hfiber_both : ∀ k ∈ K_range,
        let S_k := B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)
        (S_k.card : ℝ) ≤ s_max ∧
        (k ∈ K_good → (S_k.card : ℝ) ≤ 20 * s_max / Real.log (a : ℝ)) := by
      intro k hk_mem
      set S_k := B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)
      by_cases hne : S_k.Nonempty
      · set n₁ := S_k.min' hne
        set n₂ := S_k.max' hne
        have hn1_mem := Finset.min'_mem S_k hne
        have hn2_mem := Finset.max'_mem S_k hne
        have hn1_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1_mem).1).1
        have hn2_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn2_mem).1).1
        have hn12 : n₁ ≤ n₂ := Finset.min'_le S_k n₂ hn2_mem
        have hk_eq1 : K_eq_gnm n₁ (M_ceil n₁ (p n₁) (ω n₁)) (1 / ω n₁) = k := (Finset.mem_filter.mp hn1_mem).2
        have hk_eq2 : K_eq_gnm n₂ (M_ceil n₂ (p n₂) (ω n₂)) (1 / ω n₂) = k := (Finset.mem_filter.mp hn2_mem).2
        have hk_ge_Kmin : K_min ≤ k := (Finset.mem_Icc.mp hk_mem).1
        have hk1 : 1 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hqs_Icc : ∀ n, n₁ ≤ n → n ≤ n₂ →
            |(-Real.log (1 - (Nat.floor (p n * (n.choose 2 : ℝ)) : ℝ) / (n.choose 2 : ℝ))) * ((n : ℝ) / (k : ℝ)) - 2 * Real.log (k : ℝ)|
              ≤ 215 / Real.log (a : ℝ) := by
          refine qs_close_on_Icc_of_endpoint_close (p := p) (a := a) (n₁ := n₁) (n₂ := n₂) (k := k)
            (hM₀ a ha_ge).1 hloga_ge hn1_ab.1 hn12 hk1 ?_ ?_ ?_ ?_
          · intro n hn1 hn2
            have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
            have hlogn_ge : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hM₀ n hnM).2.1
            have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge]
            have h1 := (hM₀ n hnM).2.2.2.2.2.2.1
            have h2 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
            have h3 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn_ge]
            exact ⟨div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α), by linarith only [h1, h2, h3]⟩
          · intro n hn1 hn2; exact hqn_mono_step n (le_trans hn1_ab.1 hn1) (lt_of_lt_of_le hn2 hn2_ab.2)
          · have h := (hn_prop n₁ (Finset.mem_Icc.mpr hn1_ab)).2.2.2; rwa [hk_eq1] at h
          · have h := (hn_prop n₂ (Finset.mem_Icc.mpr hn2_ab)).2.2.2; rwa [hk_eq2] at h
        have hk_bounds1 : (n₁ : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧ k ≤ n₁ := by
          have hn1M : M₀ ≤ n₁ := le_trans ha_ge hn1_ab.1
          obtain ⟨hn10, hlogn_req, hn001, hlog2, _, hplo, hphi, _, hω4, hωhi, hωp, _⟩ := hM₀ n₁ hn1M
          have hloc := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
          dsimp only at hloc; rw [hk_eq1] at hloc
          exact ⟨le_trans hloc.2.2.2.2.1 (by exact_mod_cast hloc.2.2.2.2.2.2.1), hloc.2.2.2.2.2.2.2.1⟩
        have hlogk_ge3 : (1 / 3 : ℝ) * Real.log (a : ℝ) ≤ Real.log (k : ℝ) := by
          have h1 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
            le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
          have := Real.log_le_log (Real.rpow_pos_of_pos ha_pos _) h1; rwa [Real.log_rpow ha_pos] at this
        let f : ℕ → ℝ := fun n => Real.log (Z_eq_gnm n (Nat.floor (p n * (n.choose 2 : ℝ))) k)
        have hS_sub : S_k ⊆ (Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max) := by
          intro n hn
          have hn_B := (Finset.mem_filter.mp hn).1
          have hkn_eq : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k := (Finset.mem_filter.mp hn).2
          have hn_ab := (Finset.mem_filter.mp hn_B).1
          have hbad := (hM₀ n (le_trans ha_ge (Finset.mem_Icc.mp hn_ab).1)).2.2.2.2.2.2.2.2.2.2.2 (Finset.mem_filter.mp hn_B).2
          dsimp only at hbad; rw [hkn_eq] at hbad
          have hs_le : (n : ℝ) / (k : ℝ) ≤ s_max := by have := (hn_prop n hn_ab).2.2.1; rwa [hkn_eq] at this
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le S_k n hn, Finset.le_max' S_k n hn⟩, ?_, ?_⟩
          · dsimp only [f]; linarith only [hbad.1, hs_le, show -(n : ℝ) / (k : ℝ) = -((n : ℝ) / (k : ℝ)) by ring]
          · dsimp only [f]; linarith only [hbad.2, hs_le]
        -- Common step prep for `[n₁, n₂)`:
        have hstep_prepC : ∀ n, n₁ ≤ n → n < n₂ →
            let m := Nat.floor (p n * (n.choose 2 : ℝ))
            let m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
            let s : ℝ := (n : ℝ) / (k : ℝ)
            let q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
            0 < Z_eq_gnm n m k ∧ 0 < Z_eq_gnm (n + 1) m₁ k ∧
            10000 ≤ n ∧ (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) ∧ (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) ∧
            k ≤ n ∧ 1 ≤ m ∧ m ≤ m₁ ∧ m₁ < (n + 1).choose 2 ∧
            (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ) ∧
            (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) ∧
            q_n * s ≤ 7 * Real.log (n : ℝ) ∧
            |q_n * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 ∧
            ((m : ℝ) / (n.choose 2 : ℝ)) * s - ((m₁ - m : ℕ) : ℝ) * ((s - 1) / ((n + 1 : ℕ) : ℝ)) ≤ 2 * α + 4 := by
          intro n hn1 hn2
          have hnM : M₀ ≤ n := le_trans ha_ge (le_trans hn1_ab.1 hn1)
          have hn1M : M₀ ≤ n + 1 := by omega
          obtain ⟨hn10, hlogn_req, hn001, hlog2, _, hplo, hphi, hnp, hω4, hωhi, hωp, _⟩ := hM₀ n hnM
          obtain ⟨hn1_10, hlogn1_req, hn1_001, hlog2_1, _, hplo1, hphi1, _, hω4_1, hωhi_1, hωp_1, _⟩ := hM₀ (n + 1) hn1M
          have hlogn12 : (10 : ℝ) ^ 12 ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn_req
          have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn12]
          have hlogn1_12 : (10 : ℝ) ^ 12 ≤ Real.log ((n + 1 : ℕ) : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn1_req
          have hloc_n := gnp_threshold_m0_bounds hε0 hε2 hn10 (le_trans (le_max_left _ _) hlogn_req) hn001 hlog2 hplo hphi hω4 hωhi hωp
          have hloc_n1 := gnp_threshold_m0_bounds hε0 hε2 hn1_10 (le_trans (le_max_left _ _) hlogn1_req) hn1_001 hlog2_1 hplo1 hphi1 hω4_1 hωhi_1 hωp_1
          dsimp only at hloc_n hloc_n1
          set m := Nat.floor (p n * (n.choose 2 : ℝ))
          set m₁ := Nat.floor (p (n + 1) * ((n + 1).choose 2 : ℝ))
          set s : ℝ := (n : ℝ) / (k : ℝ)
          set q_n : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
          have hpn4 : p n ≤ 1 / 4 := by
            have h1 : (2 - ε) / Real.log (n : ℝ) ≤ 2 / Real.log (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le
            have h2 : 2 / Real.log (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn_pos (by norm_num)]; linarith only [hlogn12]
            linarith only [hphi, h1, h2]
          have hlogn_ge : max 100 (4 * α) ≤ Real.log (n : ℝ) := by
            have ha1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogn_req
            exact max_le (by linarith only [hlogn12]) (by linarith only [ha1, hα1, Nat.cast_nonneg (α := ℝ) r₁])
          have hlogseq := log_seq_step_bounds hα1 hc0 hn10 hlogn_ge hpn4 hnp
          dsimp only at hlogseq
          have hqs_cl : |q_n * s - 2 * Real.log (k : ℝ)| ≤ 1 / 100 :=
            le_trans (hqs_Icc n hn1 hn2.le) (by rw [div_le_div_iff₀ hloga_pos (by norm_num)]; linarith only [hloga_ge])
          have hkn_le : k ≤ n := le_trans hk_bounds1.2 hn1
          have hpm_le2 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 2 / Real.log (n : ℝ) :=
            le_trans hloc_n.2.2.2.1 (div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn_pos.le)
          have hpn_le : (m : ℝ) / (n.choose 2 : ℝ) ≤ p n := by
            have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))
          have hqs_le7 : q_n * s ≤ 7 * Real.log (n : ℝ) := by
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn_le)
            linarith only [(abs_le.mp hqs_cl).2, hlk, hlogn12]
          have hk_ge_n13 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1 := le_trans (mul_le_mul_of_nonneg_right (le_trans hloc_n.2.2.1 hqn_ge) (by positivity : 0 ≤ s)) hqs_le7
            have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
            have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsp : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos']; norm_num
            have hrew : (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 * s * (k : ℝ)
                = (1 / 2 : ℝ) * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by dsimp only [s]; field_simp [hk_pos.ne']
            rw [hrew, hsp] at h2
            have h3 : 14 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hlogn12]) (Real.rpow_pos_of_pos hn_pos' _).le
            nlinarith only [h2, h3, hlogn_pos]
          have hZ_pos : 0 < Z_eq_gnm n m k ∧ 0 < Z_eq_gnm (n + 1) m₁ k := by
            have hFm_le : ∀ j mj : ℕ, 10000 ≤ j → k ≤ j → (j : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) →
                (mj : ℝ) / (j.choose 2 : ℝ) ≤ 1 / 4 → equitableMonoPairs j k + mj ≤ j.choose 2 := by
              intro j mj hj10 hkj hkj_lo hpmj
              have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
              have hN_ge : (j : ℝ) ^ 2 / 4 ≤ (j.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
                nlinarith only [hjR]
              have hN_pos : (0 : ℝ) < (j.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
              have hFeq := equitableMonoPairs_le_ns_half (n := j) hk1
              have hk10 : (10 : ℝ) ≤ (k : ℝ) := by
                have h1 : (20 : ℝ) ≤ (j : ℝ) ^ (1 / 3 : ℝ) := by
                  have ha : (20 : ℝ) ^ (3 : ℕ) ≤ (j : ℝ) := by norm_num; exact_mod_cast (show 8000 ≤ j by omega)
                  have hb := Real.rpow_le_rpow (by norm_num) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hb; norm_num at hb; exact hb
                linarith only [h1, hkj_lo]
              have hs_le : (j : ℝ) / (k : ℝ) ≤ (j : ℝ) / 10 := div_le_div_of_nonneg_left hj_pos.le (by norm_num) hk10
              have hjR : (10000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj10
              have hF_le : (equitableMonoPairs j k : ℝ) ≤ (j.choose 2 : ℝ) / 2 := by nlinarith only [hFeq, hs_le, hjR, hN_ge, hj_pos]
              have hm_le : (mj : ℝ) ≤ (j.choose 2 : ℝ) / 4 := by linarith only [(div_le_iff₀ hN_pos).mp hpmj]
              exact_mod_cast (show ((equitableMonoPairs j k + mj : ℕ) : ℝ) ≤ (j.choose 2 : ℝ) by push_cast; linarith only [hF_le, hm_le, hN_pos])
            have hn1_pos' : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by have := (hM₀ a ha_ge).1; omega)
            have hk_n1 : ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
              have ha := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show n + 1 ≤ 2 * n₁ by omega) : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n₁ : ℝ)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              rw [Real.mul_rpow (by norm_num) hn1_pos'.le] at ha
              have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              nlinarith only [ha, h2, hk_bounds1.1, Real.rpow_pos_of_pos hn1_pos' (1 / 3 : ℝ)]
            have hpm_4 : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 4 := le_trans hpn_le hpn4
            have hpm1_4 : (m₁ : ℝ) / ((n + 1).choose 2 : ℝ) ≤ 1 / 4 := by
              have h1 := hloc_n1.2.2.2.1
              have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by linarith only [hlogn1_12]
              have h2 : (2 - ε / 2) / Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 / Real.log ((n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε0]) hlogn1_pos.le
              have h3 : 2 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hlogn1_pos (by norm_num)]; linarith only [hlogn1_12]
              linarith only [h1, h2, h3]
            exact ⟨(Z_eq_and_all_gnm_pos hk1 (hFm_le n m hn10 hkn_le (by linarith only [hk_ge_n13, Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ)) (1 / 3 : ℝ)]) hpm_4)).1,
              (Z_eq_and_all_gnm_pos hk1 (hFm_le (n + 1) m₁ hn1_10 (by omega) hk_n1 hpm1_4)).1⟩
          have hs_ge2 : 2 ≤ s := by
            have hqn_le3 : q_n ≤ 3 / Real.log (n : ℝ) := by
              have hnn : 0 ≤ (m : ℝ) / (n.choose 2 : ℝ) := by positivity
              have hhalf : (m : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 2 := le_trans hpn_le (by linarith only [hpn4])
              have hq := le_log_one_sub_quad hnn hhalf
              have hsq : ((m : ℝ) / (n.choose 2 : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
                have ha := pow_le_pow_left₀ hnn hpm_le2 2
                have hb' : (2 / Real.log (n : ℝ)) ^ 2 ≤ 1 / Real.log (n : ℝ) := by
                  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) hlogn_pos]; nlinarith only [hlogn12]
                exact le_trans ha hb'
              dsimp only [q_n]; linarith only [hq, hsq, hpm_le2, show 2 / Real.log (n : ℝ) + 1 / Real.log (n : ℝ) = 3 / Real.log (n : ℝ) by ring]
            have hqs_ge : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ q_n * s := by linarith only [(abs_le.mp hqs_cl).1, hlogk_ge3, hloga_ge]
            have h1 := le_trans hqs_ge (mul_le_mul_of_nonneg_right hqn_le3 (by positivity : 0 ≤ s))
            have h2 := (le_div_iff₀ hlogn_pos).mp (by linarith only [h1, show 3 / Real.log (n : ℝ) * s = 3 * s / Real.log (n : ℝ) by ring] : (1 / 2 : ℝ) * Real.log (a : ℝ) ≤ 3 * s / Real.log (n : ℝ))
            nlinarith only [h2, hloga_ge, hlogn12]
          have hps_le : p n * s ≤ 3 * Real.log (n : ℝ) := by
            have hpn_ge : p n - 1 / (n.choose 2 : ℝ) ≤ (m : ℝ) / (n.choose 2 : ℝ) := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith [Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
            have hqn_ge : (m : ℝ) / (n.choose 2 : ℝ) ≤ q_n := by
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              dsimp only [q_n]; linarith only [log_one_sub_le ((div_lt_one hN_pos).mpr (by exact_mod_cast hloc_n.2.1 : (m : ℝ) < (n.choose 2 : ℝ)))]
            have h1s : (1 / (n.choose 2 : ℝ)) * s ≤ 1 := by
              have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
                rw [choose_two_cast]
                have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
                nlinarith only [hnR]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              have h1 : (n : ℝ) ≤ (n.choose 2 : ℝ) := by nlinarith only [hN_ge, hnR]
              have hN_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by linarith only [h1, hnR]
              rw [one_div_mul_eq_div, div_le_one hN_pos]
              exact le_trans (div_le_self (by positivity) (by exact_mod_cast hk1)) h1
            have hm := mul_le_mul_of_nonneg_right (le_trans hpn_ge hqn_ge) (by positivity : 0 ≤ s)
            have hlk : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hk_pos (by exact_mod_cast hkn_le)
            linarith only [hm, h1s, (abs_le.mp hqs_cl).2, hlk, hlogn12]
          have hps_le_n : p n * s ≤ (n : ℝ) := by
            have hlogn_le : 3 * Real.log (n : ℝ) ≤ (n : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 10 by positivity)
              rw [Real.log_div (by positivity) (by norm_num)] at h
              have hl10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]
              have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
              linarith only [h, hl10, hnR]
            linarith only [hps_le, hlogn_le]
          have hγ1 : α / (2 * Real.log (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; have := le_trans (le_max_right _ _) hlogn_ge; linarith
          have hcancel := edge_increment_partial_cancel (n := n) (m := m) (m₁ := m₁) (p_val := p n) (s := s)
            (γ := α / (2 * Real.log (n : ℝ))) (by omega) hlogseq.2.2.1 (div_pos hc0 (Real.rpow_pos_of_pos hlogn_pos α)).le
            (by linarith only [hpn4]) hpn_le (by positivity) hγ1 hs_ge2
            (div_le_self (by positivity) (by exact_mod_cast hk1)) hps_le_n hlogseq.2.1
          have hα_term : (α / (2 * Real.log (n : ℝ))) * (p n * s) ≤ 2 * α := by
            have h1 := mul_le_mul_of_nonneg_left hps_le (show 0 ≤ α / (2 * Real.log (n : ℝ)) by positivity)
            have hrw : α / (2 * Real.log (n : ℝ)) * (3 * Real.log (n : ℝ)) = (3 / 2 : ℝ) * α := by field_simp [hlogn_pos.ne']
            linarith only [h1, hrw, hα1]
          exact ⟨hZ_pos.1, hZ_pos.2, hn10, hlogn12, hn001, hkn_le, hloc_n.1, hlogseq.2.2.1, hloc_n1.2.1,
            hpm_le2, hk_ge_n13, hqs_le7, hqs_cl, by linarith only [hcancel, hα_term]⟩
        constructor
        · -- Part A: Universal bad-`k` fiber bound `|S_k| ≤ s_max` using constant `r₁ := ⌈exp(8 * α + 200)⌉₊`, `D = 100`:
          have hlog_r1_ge : 8 * α + 200 ≤ Real.log (r₁ : ℝ) := by
            have h1 : Real.exp (8 * α + 200) ≤ (r₁ : ℝ) := Nat.le_ceil _
            have h2 := Real.log_le_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at h2
          have hr1_le_loga : 100 * (r₁ : ℝ) ≤ Real.log (a : ℝ) := by
            have hnn : 0 ≤ 100 * α + 2000 := by positivity
            linarith only [hloga_r1, hnn]
          have hloga_le_k : Real.log (a : ℝ) ≤ (k : ℝ) := by
            have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by have := (hM₀ a ha_ge).1; omega)
            have h1 : Real.log (a : ℝ) ≤ (a : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [(hM₀ a ha_ge).2.2.2.1, hloga_ge]
            have h2 : (a : ℝ) ^ (1 / 1000 : ℝ) ≤ (a : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
            have h3 : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
              le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
            linarith only [h1, h2, h3]
          have h2r1_le_k : 2 * r₁ ≤ k := by exact_mod_cast (show (2 * r₁ : ℝ) ≤ (k : ℝ) by linarith only [hr1_le_loga, hloga_le_k])
          have hr1_R_le : (r₁ : ℝ) * (4 * α + 90) ≤ s_max := by
            have h1 : (r₁ : ℝ) ≤ Real.log (a : ℝ) := by linarith only [hr1_le_loga, hloga_pos]
            have h2 : 4 * α + 90 ≤ Real.log (a : ℝ) := by linarith only [hloga_r1, Nat.cast_nonneg (α := ℝ) r₁, hα1]
            have h3 := mul_le_mul h1 h2 (by positivity) hloga_pos.le
            nlinarith only [h3, hsmax_ge_big, hlogb_ge, hloga_pos]
          have hdrift_dom : 2 * ((r₁ : ℝ) * (4 * α + 90)) ≤ ((k - r₁ : ℕ) : ℝ) * 100 := by
            have hkr_ge : (k : ℝ) / 2 ≤ ((k - r₁ : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : r₁ ≤ k)]
              have h2r : 2 * (r₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2r1_le_k
              linarith only [h2r]
            have h1 : (r₁ : ℝ) ≤ Real.log (a : ℝ) / 100 := by linarith only [hr1_le_loga]
            have h2 : 4 * α + 90 ≤ Real.log (a : ℝ) := by linarith only [hloga_r1, Nat.cast_nonneg (α := ℝ) r₁, hα1]
            have h3 : (r₁ : ℝ) * (4 * α + 90) ≤ (Real.log (a : ℝ)) ^ 2 / 100 := by
              have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
              linarith only [hm, show Real.log (a : ℝ) / 100 * Real.log (a : ℝ) = (Real.log (a : ℝ)) ^ 2 / 100 by ring]
            have hlog2_le_k : (Real.log (a : ℝ)) ^ 2 ≤ (k : ℝ) := by
              have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by have := (hM₀ a ha_ge).1; omega)
              have h1' : (Real.log (a : ℝ)) ^ 2 ≤ (a : ℝ) ^ (1 / 1000 : ℝ) := (hM₀ a ha_ge).2.2.2.1
              have h2' : (a : ℝ) ^ (1 / 1000 : ℝ) ≤ (a : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
              have h3' : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
                le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
              linarith only [h1', h2', h3']
            nlinarith only [h3, hlog2_le_k, hkr_ge, hk_pos]
          have hstep_rise : ∀ n, n₁ ≤ n → n < n₂ → n % k < r₁ → f (n + 1) ≤ f n + (4 * α + 90) := by
            intro n hn1 hn2 hlt_r1
            obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prepC n hn1 hn2
            have hlast : n % k + 1 < k := by omega
            have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).1 hlast
            have hlog_step := Real.log_le_log hZ1 hstep
            rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
            have hlogr_nn : 0 ≤ Real.log ((n % k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n % k + 1 by omega))
            dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlogr_nn, hα1]
          have hstep_drop : ∀ n, n₁ ≤ n → n < n₂ → r₁ ≤ n % k → f (n + 1) ≤ f n - 100 := by
            intro n hn1 hn2 hge_r1
            obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prepC n hn1 hn2
            have hmod_lt : n % k < k := Nat.mod_lt n hk1
            by_cases hlast : n % k + 1 < k
            · have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).1 hlast
              have hlog_step := Real.log_le_log hZ1 hstep
              rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
              have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
              have hlogr_ge : 8 * α + 200 ≤ Real.log ((n % k + 1 : ℕ) : ℝ) :=
                le_trans hlog_r1_ge (Real.log_le_log hr1_pos (by exact_mod_cast (show r₁ ≤ n % k + 1 by omega)))
              dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlogr_ge, hα1]
            · have hreq : n % k + 1 = k := by omega
              have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).2 hreq
              have hlog_step := Real.log_le_log hZ1 hstep
              rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
              dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlogk_ge3, hloga_r1, hα1, Nat.cast_nonneg (α := ℝ) r₁]
          have hcnt := count_window_of_periodic_drift (f := f) (a := n₁) (b := n₂) (k := k) (r₁ := r₁)
            (lo := -s_max) (hi := 2 * s_max) (D := 100) (R_step := 4 * α + 90)
            hk1 h2r1_le_k (by norm_num) (by positivity) (by linarith only [hsmax_pos]) hdrift_dom
            hstep_rise hstep_drop
          have hS_le : (S_k.card : ℝ) ≤ (((Finset.Icc n₁ n₂).filter (fun n => -s_max ≤ f n ∧ f n ≤ 2 * s_max)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hS_sub
          have hr1_smax : (r₁ : ℝ) + 1 ≤ s_max / 2 := by
            have h1 : (r₁ : ℝ) ≤ Real.log (a : ℝ) := by linarith only [hr1_le_loga, hloga_pos]
            nlinarith only [h1, hsmax_ge_big, hlogb_ge, hloga_ge]
          linarith only [hS_le, hcnt, hr1_R_le, hr1_smax, hsmax_pos]
        · -- Part B: Good-`k` sharp fiber bound `|S_k| ≤ 20 * s_max / log a`!
          intro hk_good
          have hfr_good := (Finset.mem_filter.mp hk_good).2
          have hcond_k : SmoothRootCond α c (k : ℝ) := hcond_ge_Kmin (k : ℝ) (by exact_mod_cast hk_ge_Kmin)
          -- Show `|n / k - equitableSmoothRoot α c k| ≤ δ / 2` for BOTH `n = n₁` and `n = n₂`!
          have hend_close : ∀ n : ℕ, n ∈ S_k → |(n : ℝ) / (k : ℝ) - equitableSmoothRoot α c k| ≤ δ / 2 := by
            intro n hn_Sk
            have hn_B := (Finset.mem_filter.mp hn_Sk).1
            have hkn_eq : K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k := (Finset.mem_filter.mp hn_Sk).2
            have hn_ab := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_B).1
            have hnM : M₀ ≤ n := le_trans ha_ge hn_ab.1
            obtain ⟨hn10, hlogn_req, hn001, hlog2, hmpow, hplo, hphi, _, hω4, hωhi, hωp, hbad_fn⟩ := hM₀ n hnM
            have hbad := hbad_fn (Finset.mem_filter.mp hn_B).2
            dsimp only at hbad; rw [hkn_eq] at hbad
            have hlog_sm_n : L_smooth α c ≤ Real.log (n : ℝ) := by
              have h1 : 4 * L_smooth α c + 1000 ≤ Real.log (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogn_req
              have hL_nn : 0 ≤ L_smooth α c := by
                dsimp only [L_smooth]; exact le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
              linarith only [h1, hL_nn]
            have hcl_k := regimeC_bad_n_close_to_smoothRoot hα1 hc0 hε0 hε2 hm_pow_ge hn10
              (le_trans (le_max_left _ _) hlogn_req) hlog_sm_n hn001 hlog2 hmpow hplo hphi hω4 hωhi hωp
              hkn_eq hcond_k hbad.1 hbad.2
            have h2 : 22 / Real.log (k : ℝ) ≤ 66 / Real.log (a : ℝ) := by
              rw [div_le_div_iff₀ (by linarith only [hlogk_ge3, hloga_ge]) hloga_pos]
              linarith only [hlogk_ge3]
            have h3 : 66 / Real.log (a : ℝ) ≤ δ / 2 := by
              dsimp only [δ]; rw [div_div, div_le_div_iff₀ hloga_pos (by positivity)]; linarith only [hloga_pos]
            exact le_trans hcl_k (le_trans h2 h3)
          have hcl1 := hend_close n₁ hn1_mem
          have hcl2 := hend_close n₂ hn2_mem
          -- Every `n ∈ [n₁, n₂)` satisfies `|n / k - equitableSmoothRoot α c k| ≤ δ / 2`, hence drops `f` by `(1 / 6) * log a`!
          have hsStar_nn : 0 ≤ equitableSmoothRoot α c k := by
            have hspec := equitableSmoothRoot_spec hα1 hc0 hcond_k
            have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge3, hloga_ge]
            have hpk_pos : 0 < pReal α c (k : ℝ) := div_pos hc0 (Real.rpow_pos_of_pos hlogk_pos α)
            have hqk_pos : 0 < qReal α c (k : ℝ) := by
              dsimp only [qReal]; linarith only [log_one_sub_le (show pReal α c (k : ℝ) < 1 by linarith only [hcond_k.2.2.1]), hpk_pos]
            have hslo_nn : 0 ≤ sLoSmooth α c (k : ℝ) := by dsimp only [sLoSmooth]; positivity
            linarith only [hspec.1, hslo_nn]
          have hδk_ge2 : 2 ≤ (δ / 2) * (k : ℝ) := by
            have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by have := (hM₀ a ha_ge).1; omega)
            have hlog2_le_k : (Real.log (a : ℝ)) ^ 2 ≤ (k : ℝ) := by
              have h1' : (Real.log (a : ℝ)) ^ 2 ≤ (a : ℝ) ^ (1 / 1000 : ℝ) := (hM₀ a ha_ge).2.2.2.1
              have h2' : (a : ℝ) ^ (1 / 1000 : ℝ) ≤ (a : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
              have h3' : (a : ℝ) ^ (1 / 3 : ℝ) ≤ (k : ℝ) :=
                le_trans (Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hn1_ab.1) (by norm_num)) hk_bounds1.1
              linarith only [h1', h2', h3']
            dsimp only [δ]; rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            nlinarith only [hlog2_le_k, hloga_ge]
          have hstep_good : ∀ n, n₁ ≤ n → n < n₂ → f (n + 1) ≤ f n - (1 / 6 : ℝ) * Real.log (a : ℝ) := by
            intro n hn1 hn2
            have hcl_n : |(n : ℝ) / (k : ℝ) - equitableSmoothRoot α c k| ≤ δ / 2 := by
              have h1 := abs_le.mp hcl1
              have h2 := abs_le.mp hcl2
              have hle1 : (n₁ : ℝ) / (k : ℝ) ≤ (n : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hn1) hk_pos.le
              have hle2 : (n : ℝ) / (k : ℝ) ≤ (n₂ : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hn2.le) hk_pos.le
              rw [abs_le]; constructor <;> linarith only [h1.1, h2.2, hle1, hle2]
            have hmod := fract_away_from_int_imp_mod_bounds hk1 hδ_pos hδ_half hsStar_nn hfr_good.1 hfr_good.2 hcl_n hδk_ge2
            obtain ⟨hZ0, hZ1, hn10, hlogn12, hn001, hkn_le, hm1, hmm1, hm1_lt, hpm2, hk_n13, hqs7, hqs_cl, hcancel⟩ := hstep_prepC n hn1 hn2
            have hstep := (Z_eq_gnm_succ_n_le hn10 hlogn12 hn001 hk1 hkn_le hm1 hmm1 hm1_lt hpm2 hk_n13 hqs7).1 hmod.1
            have hlog_step := Real.log_le_log hZ1 hstep
            rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at hlog_step
            have hlog_mod_ge : (1 / 4 : ℝ) * Real.log (a : ℝ) ≤ Real.log ((n % k + 1 : ℕ) : ℝ) := by
              have hge_klog : (k : ℝ) / Real.log (a : ℝ) ≤ ((n % k + 1 : ℕ) : ℝ) := by
                have h1 : (k : ℝ) / Real.log (a : ℝ) ≤ (δ / 2) * (k : ℝ) := by
                  dsimp only [δ]; rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ hloga_pos (by positivity)]
                  nlinarith only [hk_pos, hloga_pos]
                exact le_trans h1 hmod.2
              have hlog1 := Real.log_le_log (by positivity) hge_klog
              rw [Real.log_div hk_pos.ne' hloga_pos.ne'] at hlog1
              have hll_le : Real.log (Real.log (a : ℝ)) ≤ (1 / 12 : ℝ) * Real.log (a : ℝ) := by
                have h := Real.log_le_sub_one_of_pos (show 0 < Real.log (a : ℝ) / 24 by positivity)
                rw [Real.log_div hloga_pos.ne' (by norm_num)] at h
                have hl24 : Real.log 24 ≤ 24 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)]
                linarith only [h, hl24, hloga_ge]
              linarith only [hlog1, hlogk_ge3, hll_le]
            have hα_sm : 2 * α + 85 ≤ (1 / 12 : ℝ) * Real.log (a : ℝ) := by
              linarith only [hloga_r1, hloga_ge, hα1, Nat.cast_nonneg (α := ℝ) r₁]
            dsimp only [f]; linarith only [hlog_step, hcancel, (abs_le.mp hqs_cl).1, hlog_mod_ge, hα_sm]
          -- Telescoping induction on `n₂ - n₁`:
          have htele : ∀ d : ℕ, n₁ + d ≤ n₂ → f (n₁ + d) ≤ f n₁ - (d : ℝ) * ((1 / 6 : ℝ) * Real.log (a : ℝ)) := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have h1 := ih (by omega)
              have h2 := hstep_good (n₁ + d) (by omega) (by omega)
              have heq : n₁ + (d + 1) = (n₁ + d) + 1 := by omega
              rw [heq]; push_cast; linarith only [h1, h2]
          have hfn2 := htele (n₂ - n₁) (by omega)
          rw [Nat.add_sub_cancel' hn12] at hfn2
          have hfn1_hi : f n₁ ≤ 2 * s_max := (Finset.mem_filter.mp (hS_sub hn1_mem)).2.2
          have hfn2_lo : -s_max ≤ f n₂ := (Finset.mem_filter.mp (hS_sub hn2_mem)).2.1
          have hdiff_le : ((n₂ - n₁ : ℕ) : ℝ) * ((1 / 6 : ℝ) * Real.log (a : ℝ)) ≤ 3 * s_max := by linarith only [hfn2, hfn1_hi, hfn2_lo]
          have hn21_le : ((n₂ - n₁ : ℕ) : ℝ) ≤ 18 * s_max / Real.log (a : ℝ) := by
            rw [le_div_iff₀ hloga_pos]; linarith only [hdiff_le]
          have hcard_nat : S_k.card ≤ n₂ - n₁ + 1 := by
            have hsub_Icc : S_k ⊆ Finset.Icc n₁ n₂ := fun n hn =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le S_k n hn, Finset.le_max' S_k n hn⟩
            have h1 := Finset.card_le_card hsub_Icc
            rw [Nat.card_Icc] at h1; omega
          have hcard_R : (S_k.card : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
          have h1_le : (1 : ℝ) ≤ s_max / Real.log (a : ℝ) := by
            rw [one_le_div hloga_pos]; nlinarith only [hsmax_ge_big, hlogb_ge, hloga_ge]
          linarith only [hcard_R, hn21_le, h1_le,
            show 18 * s_max / Real.log (a : ℝ) + s_max / Real.log (a : ℝ) = 19 * s_max / Real.log (a : ℝ) by ring,
            show 20 * s_max / Real.log (a : ℝ) - 19 * s_max / Real.log (a : ℝ) = s_max / Real.log (a : ℝ) by ring,
            div_pos hsmax_pos hloga_pos]
      · dsimp only
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        exact ⟨hsmax_pos.le, fun _ => by positivity⟩
    -- Combine Good `k` sum + Bad `k` sum!
    have hgood_sum : (∑ k ∈ K_good, ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ))
        ≤ (K_max : ℝ) * (20 * s_max / Real.log (a : ℝ)) := by
      have h1 : ∑ k ∈ K_good, ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ)
          ≤ ∑ _k ∈ K_good, (20 * s_max / Real.log (a : ℝ)) :=
        Finset.sum_le_sum fun k hk => (hfiber_both k (Finset.mem_filter.mp hk).1).2 hk
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (K_good.card : ℝ) ≤ (K_max : ℝ) := by
        have ha : K_good.card ≤ K_range.card := Finset.card_filter_le _ _
        have hb : K_range.card ≤ K_max := by dsimp only [K_range]; rw [Nat.card_Icc]; omega
        exact_mod_cast le_trans ha hb
      exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    have hbad_sum : (∑ k ∈ K_bad, ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ))
        ≤ (C_bad * (K_max : ℝ) / Real.log (a : ℝ)) * s_max := by
      have h1 : ∑ k ∈ K_bad, ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ)
          ≤ ∑ _k ∈ K_bad, s_max :=
        Finset.sum_le_sum fun k hk => (hfiber_both k (Finset.mem_filter.mp hk).1).1
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right hKbad_card hsmax_pos.le)
    have hKmax_smax : (K_max : ℝ) * s_max ≤ 120 * (b : ℝ) := by
      have hK_lt : (K_max : ℝ) ≤ 5 * X := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * X by positivity)
        linarith only [hlt, hX24_ge, ha13_ge]
      have hprod : (5 * X) * s_max ≤ 120 * (b : ℝ) := by
        dsimp only [X, s_max]
        have hrw : 5 * ((b : ℝ) * q_b / Real.log (a : ℝ)) * (12 * Real.log (b : ℝ) / q_b)
            = 60 * (b : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) := by field_simp [hqb_pos.ne', hloga_pos.ne']; ring
        rw [hrw]
        have hrat : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 2 := (div_le_iff₀ hloga_pos).mpr hlogb_le2a
        nlinarith only [hrat, hb_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hK_lt hsmax_pos.le) hprod
    have hB_R : (B_blk.card : ℝ)
        ≤ (∑ k ∈ K_good, ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ))
          + (∑ k ∈ K_bad, ((B_blk.filter (fun n => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) = k)).card : ℝ)) := by
      exact_mod_cast hpart_split
    have htot_a : (B_blk.card : ℝ) ≤ (20 + C_bad) * (120 * (b : ℝ)) / Real.log (a : ℝ) := by
      have hsum_rew : (K_max : ℝ) * (20 * s_max / Real.log (a : ℝ)) + (C_bad * (K_max : ℝ) / Real.log (a : ℝ)) * s_max
          = (20 + C_bad) * ((K_max : ℝ) * s_max) / Real.log (a : ℝ) := by ring
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKmax_smax (by positivity : 0 ≤ 20 + C_bad)) hloga_pos.le
      linarith only [hB_R, hgood_sum, hbad_sum, hsum_rew, hmul]
    have htot_N0 : (20 + C_bad) * (120 * (b : ℝ)) / Real.log (a : ℝ) ≤ C_blk * (b : ℝ) / Real.log (N₀ : ℝ) := by
      dsimp only [C_blk]
      rw [div_le_div_iff₀ hloga_pos hlogN₀_pos]
      have hnn : 0 ≤ (20 + C_bad) * (120 * (b : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hlogN₀_le3a hnn
      linarith only [hm, show 360 * (20 + C_bad) * (b : ℝ) * Real.log (a : ℝ) = (20 + C_bad) * (120 * (b : ℝ)) * (3 * Real.log (a : ℝ)) by ring]
    exact le_trans htot_a htot_N0

end ChiGnpE2E
