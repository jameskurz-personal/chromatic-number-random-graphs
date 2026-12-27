module

public import ChiGnpE2E.V3LargeSupplyBasic

/-!
# Large-Supply Regime: Facts on the Polylogarithmic Band Around the Center

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

namespace ChiGnpE2E

/-- Uniform facts for every `k` within `L ^ 60` of the shared center. -/
theorem v3ls_band {η : ℝ} (hη : 0 < η) : ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧
    ∀ (n k : ℕ) (p : ℝ), V3LSHyp n p L₀ → |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      1 ≤ k ∧ k ≤ n
        ∧ |(n : ℝ) / k - v3S0 n p| ≤ 10 * Real.log (v3L n) / v3L n
        ∧ |Real.log k - v3L n| ≤ 3 * Real.log (v3L n)
        ∧ |v3q p * ((n : ℝ) / k) - 2 * Real.log k| ≤ η := by
  obtain ⟨X, hX1, hX⟩ := v3ls_log_pow_le_rpow 200 1 (c := 1) one_pos (ε := min η 1) (by positivity)
  refine ⟨max (10 ^ 6) X, le_max_left _ _, fun n k p h hk => ?_⟩
  have hb := h.bounds (le_max_left _ _)
  obtain ⟨hn1, hL6, hp0, -, -, -, -, -⟩ := h.basic (le_max_left _ _)
  obtain ⟨-, -, -, -, -, hband⟩ := v3ZCenter_spec_large_supply hb hp0 h.p_hi h.mu_lo
  obtain ⟨hk1, hk2, hs⟩ := hband k hk
  have hlogX := hX _ ((le_max_right _ _).trans h.L_ge)
  rw [pow_one, Real.rpow_one] at hlogX
  set L := v3L n with hLdef
  set s₀ := v3S0 n p
  have hLpos : 0 < L := by linarith
  have hk1000 : 1000 ≤ k := (v3Band_basic hb).1.trans hk1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogL2 : 2 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
    norm_num at this ⊢; linarith
  have hlogη : 200 * Real.log L ≤ η * L :=
    hlogX.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hLpos.le)
  have hlog1 : 200 * Real.log L ≤ L := by
    refine hlogX.trans ?_
    calc min η 1 * L ≤ 1 * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hLpos.le
      _ = L := one_mul L
  set d : ℝ := 10 * Real.log L / L
  have hd1 : d ≤ 1 := by rw [div_le_one hLpos]; linarith
  have hdη : d ≤ η / 20 := by rw [div_le_iff₀ hLpos]; linarith
  set s : ℝ := (n : ℝ) / k
  have hL2 : (10 ^ 6 : ℝ) * L ≤ L ^ 2 := by nlinarith
  have hs0lo : L ^ 2 / 3 ≤ s₀ := hb.s0_range_lo
  have hs0hi : s₀ ≤ 2 * L ^ 2 := hb.s0_range_hi
  have hs0pos : 0 < s₀ := lt_of_lt_of_le (by positivity) hs0lo
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  have hs1 : 1 ≤ s := by nlinarith
  have hspos : 0 < s := by linarith
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by rwa [one_le_div hkpos] at hs1
    exact_mod_cast this
  have hlogk : Real.log k = L - Real.log s := by
    rw [Real.log_div hnpos.ne' hkpos.ne', hLdef]; unfold v3L; ring
  have hlogs_hi : Real.log s ≤ 3 * Real.log L := by
    have h1 : s ≤ L ^ 3 := by nlinarith
    calc Real.log s ≤ Real.log (L ^ 3) := Real.log_le_log hspos h1
      _ = 3 * Real.log L := by rw [Real.log_pow]; norm_num
  have hlogs_lo : 0 ≤ Real.log s := Real.log_nonneg hs1
  refine ⟨by omega, hkn, hs, ?_, ?_⟩
  · rw [hlogk, abs_le]; constructor <;> linarith
  · have hqs0 : v3q p * s₀ = 2 * L - 2 * Real.log s₀ := by
      have h1 := (v3S0_spec (n := n) (by omega) hp0
        (lt_of_le_of_lt (h.basic (le_max_left _ _)).2.2.2.1 (by norm_num))).2.2
      have hqpos : 0 < v3q p := lt_of_lt_of_le (by positivity) hb.q_lo
      rw [Real.log_div hnpos.ne' hs0pos.ne'] at h1
      have h2 : v3q p * v3H p = 1 := by unfold v3H; field_simp
      calc v3q p * s₀ = v3q p * (2 * v3H p * (Real.log n - Real.log s₀)) := by rw [← h1]
        _ = 2 * (v3q p * v3H p) * (Real.log n - Real.log s₀) := by ring
        _ = _ := by rw [h2, hLdef]; unfold v3L; ring
    have hq0 : 0 ≤ v3q p := le_trans (by positivity) hb.q_lo
    have hq1 : v3q p ≤ 1 := hb.q_hi.trans (by rw [div_le_one hLpos]; linarith)
    have hrat : |Real.log s - Real.log s₀| ≤ 2 * d := by
      have hu : Real.log s - Real.log s₀ ≤ d := by
        rw [← Real.log_div hspos.ne' hs0pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hspos hs0pos)).trans ?_
        rw [div_sub_one hs0pos.ne', div_le_iff₀ hs0pos]; nlinarith [(abs_nonneg _).trans hs]
      have hl : Real.log s₀ - Real.log s ≤ d := by
        rw [← Real.log_div hs0pos.ne' hspos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hs0pos hspos)).trans ?_
        rw [div_sub_one hspos.ne', div_le_iff₀ hspos]; nlinarith [(abs_nonneg _).trans hs]
      have hd0 : 0 ≤ d := (abs_nonneg _).trans hs
      rw [abs_le]; constructor <;> linarith
    have hsplit : v3q p * s - 2 * Real.log k
        = v3q p * (s - s₀) + 2 * (Real.log s - Real.log s₀) := by
      rw [hlogk]; linear_combination hqs0
    have h1 : |v3q p * (s - s₀)| ≤ d := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc v3q p * |s - s₀| ≤ 1 * d := mul_le_mul hq1 hs (abs_nonneg _) one_pos.le
        _ = d := one_mul d
    rw [hsplit]
    calc _ ≤ |v3q p * (s - s₀)| + |2 * (Real.log s - Real.log s₀)| := abs_add_le _ _
      _ ≤ d + 2 * (2 * d) := by rw [abs_mul (2 : ℝ), abs_two]; linarith
      _ ≤ η := by linarith

end ChiGnpE2E
