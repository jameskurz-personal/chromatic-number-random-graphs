module

public import ChiGnpE2E.V3Window52
public import ChiGnpE2E.Theorem17aAttainment
import Mathlib.Tactic

/-!
# Theorem 1.7(b): Natural Density One Gaussian Law in the Second Critical Window (`Theorem17bDensityOne`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Closes the unformalized clause of Theorem 1.7(b) in Paper 13 v4:
Along `p(n) = win52P A' n = (4 + A' * log (log n) / log n) / log n` for any fixed `A' : ℝ`,
there exists a set `S : Set ℕ` of natural density `1` and a common deterministic centre `z : ℕ → ℝ`
such that along `S` (`atTop ⊓ 𝓟 S`), `σ_tot → ∞` and `(χ(G) - z_n) / σ_tot ⇒ N(0, 1)` in both
`G(n, p)` and `G(n, ⌊p N⌋)`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Monotonicity of `win52P A'` and filter subsequence helper -/

/-- `win52P A' n` is eventually nonincreasing in `n`. -/
lemma win52P_antitone (A' : ℝ) : ∀ᶠ n : ℕ in atTop, win52P A' (n + 1) ≤ win52P A' n := by
  have hL : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := tendsto_logL_div_L_atTop
  have h1 := hLL.const_mul (4 * (|A'| + 1))
  rw [mul_zero] at h1
  filter_upwards [hL.eventually_ge_atTop 100, h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 1] with n hx hsmall hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  set x := v3L n
  set y := v3L (n + 1)
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ y := Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ _)
  have hy0 : 0 < y := by linarith
  have hd : y - x ≤ 1 / (n : ℝ) := by
    unfold y x v3L
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast; field_simp [hn0.ne']; ring
  have hd0 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hd1 : y - x ≤ 1 := hd.trans (by rw [div_le_one hn0]; exact_mod_cast hn)
  have hlx1 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hlxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hly : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy0.ne' hx0.ne', sub_div, div_self hx0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hcor : |Real.log x / x ^ 2 - Real.log y / y ^ 2| ≤ 3 * (Real.log x / x) * ((y - x) / x ^ 2) := by
    have e : Real.log x / x ^ 2 - Real.log y / y ^ 2 =
        Real.log x * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2) - (Real.log y - Real.log x) / y ^ 2 := by
      field_simp [hx0.ne', hy0.ne']; ring
    have t1 : Real.log x * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2) ≤ 2 * (Real.log x / x) * ((y - x) / x ^ 2) := by
      have h2 : (y + x) / y ^ 2 ≤ 2 / x := by
        rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.log x * (y - x) / x ^ 2 by positivity)
      refine le_trans (le_of_eq (by field_simp [hx0.ne', hy0.ne'])) (h3.trans_eq (by field_simp [hx0.ne']))
    have t2 : (Real.log y - Real.log x) / y ^ 2 ≤ Real.log x / x * ((y - x) / x ^ 2) := by
      have h2 : (Real.log y - Real.log x) / y ^ 2 ≤ ((y - x) / x) / x ^ 2 :=
        div_le_div₀ (by positivity) hly (by positivity) (pow_le_pow_left₀ hx0.le hxy 2)
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_right hlx1 (show 0 ≤ (y - x) / x / x ^ 2 by positivity)
      refine le_trans (le_of_eq (one_mul _).symm) (h3.trans_eq (by field_simp [hx0.ne']))
    have p1 : 0 ≤ Real.log x * ((y - x) * (y + x)) / (x ^ 2 * y ^ 2) := by positivity
    have p2 : 0 ≤ (Real.log y - Real.log x) / y ^ 2 := div_nonneg (sub_nonneg.mpr hlxy) (by positivity)
    rw [e, abs_le]; constructor <;> linarith
  have hA : |A' * (Real.log x / x ^ 2 - Real.log y / y ^ 2)| ≤ 1 / 4 * ((y - x) / x ^ 2) := by
    rw [abs_mul]
    have h2 := mul_le_mul_of_nonneg_left hcor (abs_nonneg A')
    have h3 : 3 * |A'| * (Real.log x / x) ≤ 1 / 4 := by
      have h4 : 0 ≤ Real.log x / x := by positivity
      have h5 := mul_nonneg (abs_nonneg A') h4
      have h6 : 4 * (|A'| + 1) * (Real.log x / x) < 1 / 4 := hsmall
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (y - x) / x ^ 2 by positivity)
    linarith
  have hmain : 4 / x - 4 / y = 4 * (y - x) / (x * y) := by field_simp [hx0.ne', hy0.ne']
  have hlo : 2 * ((y - x) / x ^ 2) ≤ 4 * (y - x) / (x * y) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : y ≤ 2 * x := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (y - x) * x by positivity)
    linarith
  have e : win52P A' n - win52P A' (n + 1)
      = (4 / x - 4 / y) + A' * (Real.log x / x ^ 2 - Real.log y / y ^ 2) := by
    change (4 + A' * Real.log x / x) / x - (4 + A' * Real.log y / y) / y = _
    ring
  obtain ⟨a1, _⟩ := abs_le.mp hA
  have hfr : 0 ≤ (y - x) / x ^ 2 := by positivity
  linarith [e, hmain, hlo, a1, hfr]

/-- To show `Tendsto f (atTop ⊓ 𝓟 S) (𝓝 L)`, it suffices to show `Tendsto (f ∘ φ) atTop (𝓝 L)`
along every strictly increasing subsequence `φ` with `∀ k, φ k ∈ S`. -/
lemma tendsto_inf_principal_of_strictMono {f : ℕ → ℝ} {S : Set ℕ} {L : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ k, φ k ∈ S) → Tendsto (fun k => f (φ k)) atTop (𝓝 L)) :
    Tendsto f (atTop ⊓ 𝓟 S) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  have hbad : ∀ M : ℕ, ∃ n : ℕ, M < n ∧ n ∈ S ∧ ε ≤ dist (f n) L := by
    intro M
    by_contra hall
    push Not at hall
    apply hcon
    rw [eventually_inf_principal]
    filter_upwards [eventually_gt_atTop M] with n hn hS
    exact hall n hn hS
  let φ : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad prev).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => (hbad (φ k)).choose_spec.1
  have hφ_S : ∀ k, φ k ∈ S := by
    intro k; cases k with
    | zero => exact (hbad 0).choose_spec.2.1
    | succ k => exact (hbad (φ k)).choose_spec.2.1
  have hφ_far : ∀ k, ε ≤ dist (f (φ k)) L := by
    intro k; cases k with
    | zero => exact (hbad 0).choose_spec.2.2
    | succ k => exact (hbad (φ k)).choose_spec.2.2
  have hlim := Metric.tendsto_nhds.mp (h φ hφ_mono hφ_S) ε hε
  obtain ⟨k, hk⟩ := hlim.exists
  linarith [hφ_far k, hk]

/-! ### Part 2: Natural Density One Good Set in the Second Critical Window -/

/-- The good phase set in the second critical window `win52P A'`:
`10 * log L < log μ_a < L - (|A'| / 4 + 20) * log L`. -/
def win52GoodSet (A' : ℝ) : Set ℕ :=
  {n : ℕ | 10 * Real.log (v3L n) < Real.log (v3Mu n (win52P A' n) (v3ACut n (win52P A' n))) ∧
    Real.log (v3Mu n (win52P A' n) (v3ACut n (win52P A' n)))
      < v3L n - (|A'| / 4 + 20) * Real.log (v3L n)}

set_option maxHeartbeats 800000 in
/-- `win52GoodSet A'` has natural density `1`. -/
theorem win52GoodSet_density_one (A' : ℝ) :
    Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => n ∈ win52GoodSet A')).card : ℝ) / (X : ℝ))
      atTop (𝓝 1) := by
  let Rare : ℕ → Prop := fun n => n ∉ win52GoodSet A'
  -- Suffices to show `Rare` has natural density `0`
  suffices h0 : Tendsto (fun X : ℕ => (((Finset.range X).filter Rare).card : ℝ) / (X : ℝ)) atTop (𝓝 0) by
    have h1 := h0.const_sub 1
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have hsum : ((Finset.range X).filter (fun n => n ∈ win52GoodSet A')).card
        + ((Finset.range X).filter Rare).card = X := by
      have := card_filter_add_card_filter_not (s := Finset.range X) (p := fun n => n ∈ win52GoodSet A')
      rwa [Finset.card_range] at this
    have hsumR : (((Finset.range X).filter (fun n => n ∈ win52GoodSet A')).card : ℝ)
        + (((Finset.range X).filter Rare).card : ℝ) = (X : ℝ) := by exact_mod_cast hsum
    field_simp [hXpos.ne']; linarith
  -- Pointwise facts for `win52P A'`
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL_div_L : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := tendsto_logL_div_L_atTop
  have hAb := win52_const_bounded A'
  have hH_asymp := win52HSeq_asymp hAb
  have hR := win52_range hAb
  set C_A : ℝ := |A'| / 4 + 20 with hCA_def
  have hCA_pos : 20 ≤ C_A := by dsimp only [C_A]; linarith [abs_nonneg A']
  -- Step 1: Block bound `|Icc N (2*N) ∩ Rare| ≤ ε * N` for every `ε > 0`
  have hblock : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc N (2 * N)).filter Rare).card : ℝ) ≤ ε * (N : ℝ) := by
    intro ε hε
    -- Collect eventually-valid pointwise bounds
    have hpt : ∀ᶠ n : ℕ in atTop,
        10 ^ 4 ≤ v3L n ∧ 0 < win52P A' n ∧ win52P A' n ≤ 1 / 2 ∧
        100 * Real.log (v3L n) ≤ v3H (win52P A' n) ∧ v3H (win52P A' n) ≤ (3 / 2 : ℝ) * v3L n ∧
        100 * (v3L n) ^ 4 ≤ (n : ℝ) ∧
        win52P A' (n + 1) ≤ win52P A' n ∧
        |v3H (win52P A' n) - (v3L n / 4 - (A' / 16) * Real.log (v3L n) - 1 / 2)| ≤ 1 := by
      filter_upwards [hR.facts.1, win52P_antitone A',
        hH_asymp.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n ⟨h1, h2, h3, h4, h5, h6⟩ hd hH
      change 0 < win52P A' n at h2
      change win52P A' n ≤ 1 / 2 at h3
      change max (10 ^ 100) (100 * Real.log (v3L n)) ≤ v3H (win52P A' n) at h4
      change v3H (win52P A' n) ≤ v3L n at h5
      have hH' : |v3H (win52P A' n) - (v3L n / 4 - (A' / 16) * Real.log (v3L n) - 1 / 2)| < 1 := by
        simpa [Real.dist_eq, win52HSeq, win52QSeq, win52P, v3H, v3q, v3L] using hH
      exact ⟨le_trans (by norm_num) h1, h2, h3, (le_max_right _ _).trans h4, by linarith [h1, h5], h6, hd, hH'.le⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hpt
    have hlog2_div_L : Tendsto (fun N : ℕ => (Real.log (v3L N + 2)) ^ 2 / v3L N) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have h2 := h1.comp (hLtop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      refine squeeze_zero' (by filter_upwards [hLtop.eventually_ge_atTop 1] with N hL; positivity) ?_
        (by simpa using h2.const_mul 2)
      filter_upwards [hLtop.eventually_ge_atTop 2] with N hL
      change (Real.log (v3L N + 2)) ^ 2 / v3L N ≤ 2 * ((Real.log (v3L N + 2)) ^ 2 / (v3L N + 2))
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [sq_nonneg (Real.log (v3L N + 2))]
    have hLlogL_div_N : Tendsto (fun N : ℕ => v3L N * Real.log (v3L N + 2) / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      refine squeeze_zero' (by
          filter_upwards [hLtop.eventually_ge_atTop 2] with N hL
          have : 0 ≤ Real.log (v3L N + 2) := Real.log_nonneg (by linarith)
          positivity) ?_ (h1.comp hLtop)
      filter_upwards [hLtop.eventually_ge_atTop 10, eventually_ge_atTop 1] with N hL hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      dsimp only [Function.comp_apply]
      have hlog_le : Real.log (v3L N + 2) ≤ v3L N := by
        have h1' : Real.log ((v3L N + 2) / 2) ≤ (v3L N + 2) / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        have h2' : Real.log (v3L N + 2) = Real.log ((v3L N + 2) / 2) + Real.log 2 := by
          rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
        linarith [Real.log_two_lt_d9]
      have hexp : Real.exp (-v3L N) = 1 / (N : ℝ) := by unfold v3L; rw [Real.exp_neg, Real.exp_log hNpos, one_div]
      rw [hexp, mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hNpos.le
    set M_const : ℝ := (|A'| + 40) * (12 * (C_A + 30))
    have hMpos : 0 < M_const := by dsimp only [M_const]; positivity
    filter_upwards [eventually_ge_atTop (max N₀ 10),
      hLtop.eventually_ge_atTop (max (10 ^ 4) (100 * (|A'| + 10))),
      hlog2_div_L.eventually (Iio_mem_nhds (show 0 < min (ε / (4 * M_const)) (1 / (16 * (|A'| + 40))) by positivity)),
      hLlogL_div_N.eventually (Iio_mem_nhds (show 0 < ε / (8 * (|A'| + 40)) by positivity))]
      with N hNge hLbig hsmall1_all hsmall2
    have hsmall1 : (Real.log (v3L N + 2)) ^ 2 / v3L N < ε / (4 * M_const) :=
      lt_of_lt_of_le hsmall1_all (min_le_left _ _)
    have hsmall1_A : (Real.log (v3L N + 2)) ^ 2 / v3L N < 1 / (16 * (|A'| + 40)) :=
      lt_of_lt_of_le hsmall1_all (min_le_right _ _)
    have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hNge
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 10 ≤ N := le_trans (le_max_right _ _) hNge; positivity
    set L := v3L N with hL_def
    have hL4 : (10 ^ 4 : ℝ) ≤ L := le_trans (le_max_left _ _) hLbig
    have hLpos : 0 < L := by linarith
    have hlogL1 : 1 ≤ Real.log (L + 2) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    -- For every `n ∈ [N, 2*N]`, `L ≤ v3L n ≤ L + 1` and `a(n) ∈ [L^2/2 - K_A * L * log(L+2), L^2/2 + K_A * L * log(L+2)]`
    have hL_blk : ∀ n ∈ Finset.Icc N (2 * N), L ≤ v3L n ∧ v3L n ≤ L + 1 := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      refine ⟨Real.log_le_log hNpos (by exact_mod_cast h1), ?_⟩
      have h3 : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h2
      have hn_pos' : (0 : ℝ) < (n : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have h4 := Real.log_le_log hn_pos' h3
      rw [Real.log_mul (by norm_num) hNpos.ne'] at h4
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      change Real.log (n : ℝ) ≤ L + 1; rw [hL_def]; unfold v3L; linarith
    have ha_blk : ∀ n ∈ Finset.Icc N (2 * N),
        L ^ 2 / 2 - (|A'| / 4 + 10) * L * Real.log (L + 2) ≤ (v3ACut n (win52P A' n) : ℝ) ∧
        (v3ACut n (win52P A' n) : ℝ) ≤ L ^ 2 / 2 + (|A'| / 4 + 10) * L * Real.log (L + 2) ∧
        L ^ 2 / 4 ≤ (v3ACut n (win52P A' n) : ℝ) := by
      intro n hn
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hn
      obtain ⟨hLn4, hp0, hp1, hHlo, hHhi, hLn, _, hHabs⟩ := hN₀ n (hN1.trans h1)
      obtain ⟨hl1, hl2⟩ := hL_blk n hn
      have hloc := v3ACut_location_bounds hLn4 hp0 hp1 hHlo hHhi hLn
      have hsb := v3S0_and_v3D_bounds hLn4 hp0 hp1 hHlo (by linarith)
      have hH_bds := abs_le.mp hHabs
      have hlogn_le : Real.log (v3L n) ≤ Real.log (L + 2) := Real.log_le_log (by linarith) (by linarith)
      have hlogn_pos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
      have h2H_lo : L / 2 - (|A'| / 8) * Real.log (L + 2) - 3 ≤ 2 * v3H (win52P A' n) := by
        have : -(A' / 16) * Real.log (v3L n) ≥ -(|A'| / 16) * Real.log (L + 2) := by
          have h1' : -|A'| ≤ -A' := neg_le_neg (le_abs_self A')
          have h2' : -(|A'| / 16) * Real.log (L + 2) ≤ -(|A'| / 16) * Real.log (v3L n) := by nlinarith [abs_nonneg A']
          nlinarith
        linarith [hH_bds.1, hl1]
      have h2H_hi : 2 * v3H (win52P A' n) ≤ (L + 1) / 2 + (|A'| / 8) * Real.log (L + 2) + 3 := by
        have : -(A' / 16) * Real.log (v3L n) ≤ (|A'| / 16) * Real.log (L + 2) := by
          have h1' : -A' ≤ |A'| := neg_le.mp (neg_abs_le A')
          nlinarith [abs_nonneg A']
        linarith [hH_bds.2, hl2]
      have hs0_lo : L ^ 2 / 2 - (|A'| / 8 + 4) * L * Real.log (L + 2) ≤ v3S0 n (win52P A' n) := by
        have h1' : L - 3 * Real.log (L + 2) ≤ v3L n - 3 * Real.log (v3L n) := by linarith
        have h2' : 0 ≤ L - 3 * Real.log (L + 2) := by
          have : Real.log (L + 2) ≤ L / 100 := by
            have := Real.log_le_sub_one_of_pos (show 0 < (L + 2) / 1000 by positivity)
            have h1000 : Real.log 1000 ≤ 7 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
              rw [h7]; calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
                _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
            have heq : Real.log (L + 2) = Real.log ((L + 2) / 1000) + Real.log 1000 := by
              rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
            linarith
          linarith
        have hmul := mul_le_mul h2H_lo h1' h2' (by linarith [v3H_pos hp0 (by linarith)])
        have hprod : (L / 2 - (|A'| / 8) * Real.log (L + 2) - 3) * (L - 3 * Real.log (L + 2))
            ≥ L ^ 2 / 2 - (|A'| / 8 + 4) * L * Real.log (L + 2) := by
          have hexp : (L / 2 - (|A'| / 8) * Real.log (L + 2) - 3) * (L - 3 * Real.log (L + 2))
              - (L ^ 2 / 2 - (|A'| / 8 + 4) * L * Real.log (L + 2))
              = (5 / 2 : ℝ) * L * Real.log (L + 2) - 3 * L
                + (3 * |A'| / 8) * (Real.log (L + 2)) ^ 2 + 9 * Real.log (L + 2) := by ring
          have h1'' : 3 * L ≤ (5 / 2 : ℝ) * L * Real.log (L + 2) := by
            have hlog2 : (2 : ℝ) ≤ Real.log (L + 2) := by
              rw [Real.le_log_iff_exp_le (by linarith)]
              have he2 : Real.exp 2 ≤ 9 := by
                have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
                rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_natCast_mul]; norm_num]
                nlinarith [Real.exp_pos 1]
              linarith
            nlinarith only [hLpos, hlog2]
          have h2'' : 0 ≤ (3 * |A'| / 8) * (Real.log (L + 2)) ^ 2 := by positivity
          have h3'' : 0 ≤ 9 * Real.log (L + 2) := by positivity
          linarith only [hexp, h1'', h2'', h3'']
        linarith only [hsb.1, hmul, hprod]
      have hs0_hi : v3S0 n (win52P A' n) ≤ L ^ 2 / 2 + (|A'| / 8 + 5) * L * Real.log (L + 2) := by
        have hmul := mul_le_mul h2H_hi hl2 (by linarith) (by positivity)
        have h1' : ((L + 1) / 2 + (|A'| / 8) * Real.log (L + 2) + 3) * (L + 1)
            ≤ L ^ 2 / 2 + (|A'| / 8 + 5) * L * Real.log (L + 2) := by
          have hexp : L ^ 2 / 2 + (|A'| / 8 + 5) * L * Real.log (L + 2)
              - ((L + 1) / 2 + (|A'| / 8) * Real.log (L + 2) + 3) * (L + 1)
              = (5 * L - |A'| / 8) * Real.log (L + 2) - 4 * L - 7 / 2 := by ring
          have hAL : 100 * (|A'| + 10) ≤ L := le_trans (le_max_right _ _) hLbig
          have h2' : 4 * L + 7 / 2 ≤ (5 * L - |A'| / 8) * Real.log (L + 2) := by
            have h3' : 4 * L + 7 / 2 ≤ (5 * L - |A'| / 8) := by linarith only [hAL, hL4, abs_nonneg A']
            have h4' : 0 ≤ 5 * L - |A'| / 8 := by linarith only [hAL, hL4, abs_nonneg A']
            nlinarith only [h3', h4', hlogL1]
          linarith only [hexp, h2']
        linarith only [hsb.2.1, hmul, h1']
      have ha_lo : L ^ 2 / 2 - (|A'| / 4 + 10) * L * Real.log (L + 2) ≤ (v3ACut n (win52P A' n) : ℝ) := by
        have hH0 : 0 < v3H (win52P A' n) := v3H_pos hp0 (by linarith)
        have h4a : 6 * L ≤ (|A'| / 8 + 6) * L := by nlinarith only [hL4, abs_nonneg A']
        have h4 : 4 ≤ (|A'| / 8 + 6) * L * Real.log (L + 2) := by nlinarith only [h4a, hL4, hlogL1]
        linarith only [hloc.1.1, hs0_lo, hH0, h4]
      have ha_hi : (v3ACut n (win52P A' n) : ℝ) ≤ L ^ 2 / 2 + (|A'| / 4 + 10) * L * Real.log (L + 2) := by
        have hAL : 100 * (|A'| + 10) ≤ L := le_trans (le_max_right _ _) hLbig
        have h2H_sm : 2 * v3H (win52P A' n) + 4 ≤ (|A'| / 8 + 5) * L * Real.log (L + 2) := by
          have h1' : (L + 1) / 2 + (|A'| / 8) * Real.log (L + 2) + 7 ≤ 5 * L * Real.log (L + 2) := by
            have h2' : |A'| / 8 ≤ L := by linarith only [hAL, abs_nonneg A']
            nlinarith only [h2', hL4, hlogL1, abs_nonneg A']
          have h3' : 0 ≤ (|A'| / 8) * L * Real.log (L + 2) := by positivity
          linarith only [h2H_hi, h1', h3']
        linarith only [hloc.1.2, hs0_hi, h2H_sm]
      have ha_quarter : L ^ 2 / 4 ≤ (v3ACut n (win52P A' n) : ℝ) := by
        have h1' : (|A'| / 4 + 10) * Real.log (L + 2) ≤ L / 4 := by
          have h2' : Real.log (L + 2) / L ≤ (Real.log (L + 2)) ^ 2 / L :=
            div_le_div_of_nonneg_right (by nlinarith) hLpos.le
          have h3' : Real.log (L + 2) / L < 1 / (16 * (|A'| + 40)) := lt_of_le_of_lt h2' hsmall1_A
          rw [div_lt_iff₀ hLpos] at h3'
          have h4' : 16 * (|A'| + 40) * (1 / (16 * (|A'| + 40)) * L) = L := by
            field_simp [(show (0 : ℝ) < |A'| + 40 by positivity).ne']
          have h5' := mul_lt_mul_of_pos_left h3' (show (0 : ℝ) < 16 * (|A'| + 40) by positivity)
          linarith [abs_nonneg A']
        nlinarith [ha_lo]
      exact ⟨ha_lo, ha_hi, ha_quarter⟩
    -- Count distinct values `J = image a (Icc N (2*N))`: lies in an interval of length `2 * (|A'|/4 + 10) * L * log(L+2)`
    set S := (Finset.Icc N (2 * N)).filter Rare
    set J := S.image (fun n => v3ACut n (win52P A' n))
    have hJ_card : (J.card : ℝ) ≤ (|A'| + 40) * L * Real.log (L + 2) := by
      set lo_nat := Nat.floor (L ^ 2 / 2 - (|A'| / 4 + 10) * L * Real.log (L + 2))
      set hi_nat := Nat.ceil (L ^ 2 / 2 + (|A'| / 4 + 10) * L * Real.log (L + 2))
      have hJ_sub : J ⊆ Finset.Icc lo_nat hi_nat := by
        intro j hj
        obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hj
        have hblk := ha_blk n (Finset.mem_filter.mp hnS).1
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.floor_le_of_le hblk.1
        · have : (v3ACut n (win52P A' n) : ℝ) ≤ (hi_nat : ℝ) := hblk.2.1.trans (Nat.le_ceil _)
          exact_mod_cast this
      have hcard := Finset.card_le_card hJ_sub
      rw [Nat.card_Icc] at hcard
      have hcast : (J.card : ℝ) ≤ ((hi_nat + 1 - lo_nat : ℕ) : ℝ) := by exact_mod_cast hcard
      have hhi_le : (hi_nat : ℝ) ≤ L ^ 2 / 2 + (|A'| / 4 + 10) * L * Real.log (L + 2) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hlo_ge : L ^ 2 / 2 - (|A'| / 4 + 10) * L * Real.log (L + 2) - 1 ≤ (lo_nat : ℝ) := by
        by_cases hnn : 0 ≤ L ^ 2 / 2 - (|A'| / 4 + 10) * L * Real.log (L + 2)
        · exact (Nat.sub_one_lt_floor _).le
        · push Not at hnn; linarith [Nat.cast_nonneg (α := ℝ) lo_nat]
      by_cases hJ0 : J.card = 0
      · rw [hJ0, Nat.cast_zero]; positivity
      · have hle : lo_nat ≤ hi_nat := by
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hJ0)
          have := Finset.mem_Icc.mp (hJ_sub hj); omega
        have hcast2 : ((hi_nat + 1 - lo_nat : ℕ) : ℝ) = (hi_nat : ℝ) + 1 - (lo_nat : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hLlog : 1 ≤ L * Real.log (L + 2) := by nlinarith only [hL4, hlogL1]
        have h2 : (|A'| / 2 + 20) * L * Real.log (L + 2) + 3 ≤ (|A'| + 40) * L * Real.log (L + 2) := by
          nlinarith only [hLlog, abs_nonneg A']
        linarith only [hcast, hcast2, hhi_le, hlo_ge, h2]
    -- For each fixed `j ∈ J`, the fiber `S.filter (a n = j)` has size `≤ 12 * (C_A + 30) * log(L+2) * N / L^2 + 2`
    have hfib : ∀ j ∈ J, ((S.filter (fun n => v3ACut n (win52P A' n) = j)).card : ℝ)
        ≤ 12 * (C_A + 30) * Real.log (L + 2) * (N : ℝ) / L ^ 2 + 2 := by
      intro j hj
      set F := S.filter (fun n => v3ACut n (win52P A' n) = j)
      -- Split `F` into bottom-rare (`log μ ≤ 10 log L`) and top-rare (`log μ ≥ L - C_A log L`)
      set F_lo := F.filter (fun n => Real.log (v3Mu n (win52P A' n) j) ≤ 10 * Real.log (v3L n))
      set F_hi := F.filter (fun n => v3L n - C_A * Real.log (v3L n) ≤ Real.log (v3Mu n (win52P A' n) j))
      have hF_sub : F ⊆ F_lo ∪ F_hi := by
        intro n hn
        have hS := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
        have ha_eq : v3ACut n (win52P A' n) = j := (Finset.mem_filter.mp hn).2
        have hrare : ¬ (10 * Real.log (v3L n) < Real.log (v3Mu n (win52P A' n) j) ∧
            Real.log (v3Mu n (win52P A' n) j) < v3L n - C_A * Real.log (v3L n)) := by
          rw [← ha_eq]; exact hS.2
        rcases le_or_gt (Real.log (v3Mu n (win52P A' n) j)) (10 * Real.log (v3L n)) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, ?_⟩)
          by_contra hlt; push Not at hlt; exact hrare ⟨h, hlt⟩
      -- Key step lower bound: for any `m ∈ [N, 2*N)` with `L^2 / 4 ≤ j ≤ n`, `log μ_j(m+1) - log μ_j(m) ≥ L^2 / (12 N)`
      have hj_lo : L ^ 2 / 4 ≤ (j : ℝ) := by
        obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hj
        exact (ha_blk n₀ (Finset.mem_filter.mp hn₀).1).2.2
      have hstep_lb : ∀ m : ℕ, N ≤ m → m < 2 * N →
          L ^ 2 / (12 * (N : ℝ)) ≤ Real.log (v3Mu (m + 1) (win52P A' (m + 1)) j) - Real.log (v3Mu m (win52P A' m) j) := by
        intro m hm1 hm2
        obtain ⟨hLm, hp0, hp1, hHlo, hHhi, hLn, hdec, _⟩ := hN₀ m (hN1.trans hm1)
        have hL_m := hL_blk m (Finset.mem_Icc.mpr ⟨hm1, hm2.le⟩)
        have hj_le_m : 2 * j ≤ m + 1 := by
          obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hj
          have h1 := (ha_blk n₀ (Finset.mem_filter.mp hn₀).1).2.1
          have h2 : (v3ACut n₀ (win52P A' n₀) : ℝ) ≤ 2 * L ^ 2 := by
            have h1' : (|A'| / 4 + 10) * Real.log (L + 2) ≤ L / 4 := by
              have h2' : Real.log (L + 2) / L ≤ (Real.log (L + 2)) ^ 2 / L :=
                div_le_div_of_nonneg_right (by nlinarith) hLpos.le
              have h3' : Real.log (L + 2) / L < 1 / (16 * (|A'| + 40)) := lt_of_le_of_lt h2' hsmall1_A
              rw [div_lt_iff₀ hLpos] at h3'
              have h4' : 16 * (|A'| + 40) * (1 / (16 * (|A'| + 40)) * L) = L := by
                field_simp [(show (0 : ℝ) < |A'| + 40 by positivity).ne']
              have h5' := mul_lt_mul_of_pos_left h3' (show (0 : ℝ) < 16 * (|A'| + 40) by positivity)
              linarith [abs_nonneg A']
            nlinarith [h1]
          have h3 : 4 * L ^ 2 ≤ (m : ℝ) := by
            have hsq : L ^ 2 ≤ (v3L m) ^ 4 := (pow_le_pow_left₀ hLpos.le hL_m.1 2).trans
              (pow_le_pow_right₀ (by linarith) (by norm_num))
            linarith
          have : (2 : ℝ) * (v3ACut n₀ (win52P A' n₀) : ℝ) ≤ (m : ℝ) + 1 := by linarith
          exact_mod_cast this
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have h1p : 0 < 1 - win52P A' m := by linarith
        have h1p' : 0 < 1 - win52P A' (m + 1) := by linarith
        have hch : (0 : ℝ) < (m.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hch' : (0 : ℝ) < ((m + 1).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hid : ((m + 1).choose j : ℝ) / (m.choose j : ℝ) = ((m : ℝ) + 1) / ((m : ℝ) + 1 - j) := by
          have hx : 0 < (m : ℝ) + 1 - j := by
            have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j ≤ m)
            linarith
          rw [div_eq_div_iff hch.ne' hx.ne', mul_comm ((m : ℝ) + 1)]
          have h2 := (Nat.choose_mul_succ_eq m j).symm
          have h3 := congrArg (Nat.cast (R := ℝ)) h2
          push_cast [Nat.cast_sub (show j ≤ m + 1 by omega)] at h3; exact h3
        have hlog_eq : Real.log (v3Mu (m + 1) (win52P A' (m + 1)) j) - Real.log (v3Mu m (win52P A' m) j)
            = Real.log (((m : ℝ) + 1) / ((m : ℝ) + 1 - j))
              + (j.choose 2 : ℝ) * Real.log ((1 - win52P A' (m + 1)) / (1 - win52P A' m)) := by
          unfold v3Mu
          rw [Real.log_mul hch'.ne' (by positivity), Real.log_mul hch.ne' (by positivity),
            Real.log_pow, Real.log_pow, ← hid, Real.log_div hch'.ne' hch.ne', Real.log_div h1p'.ne' h1p.ne']
          ring
        rw [hlog_eq]
        have hterm2 : 0 ≤ (j.choose 2 : ℝ) * Real.log ((1 - win52P A' (m + 1)) / (1 - win52P A' m)) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div h1p).mpr (by linarith)))
        have hterm1 : (j : ℝ) / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / ((m : ℝ) + 1 - j)) := by
          have hx : 0 < (m : ℝ) + 1 - j := by
            have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j ≤ m)
            linarith
          have h3 := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1 - j) / ((m : ℝ) + 1) by positivity)
          have h4 : Real.log (((m : ℝ) + 1) / ((m : ℝ) + 1 - j))
              = -Real.log (((m : ℝ) + 1 - j) / ((m : ℝ) + 1)) := by rw [← Real.log_inv, inv_div]
          have h5 : ((m : ℝ) + 1 - j) / ((m : ℝ) + 1) = 1 - (j : ℝ) / ((m : ℝ) + 1) := by field_simp
          rw [h4, h5]; rw [h5] at h3; linarith
        have hstep_N : L ^ 2 / (12 * (N : ℝ)) ≤ (j : ℝ) / ((m : ℝ) + 1) := by
          have hm3 : (m : ℝ) + 1 ≤ 3 * (N : ℝ) := by
            have : m + 1 ≤ 3 * N := by omega
            exact_mod_cast this
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      -- Telescoping lemma: for any subset `G ⊆ F` with `log μ_j ∈ [lo, hi]` on `G`, `G.card ≤ (hi - lo) / (L^2 / (12 N)) + 1`
      have hspan : ∀ (G : Finset ℕ) (lo hi : ℝ), lo ≤ hi → G ⊆ F →
          (∀ n ∈ G, lo ≤ Real.log (v3Mu n (win52P A' n) j) ∧ Real.log (v3Mu n (win52P A' n) j) ≤ hi) →
          (G.card : ℝ) ≤ (hi - lo) * (12 * (N : ℝ)) / L ^ 2 + 1 := by
        intro G lo hi hlohi hGF hGbd
        by_cases hGne : G.Nonempty
        · set a_min := G.min' hGne
          set b_max := G.max' hGne
          have ha_mem : a_min ∈ G := Finset.min'_mem G hGne
          have hb_mem : b_max ∈ G := Finset.max'_mem G hGne
          have ha_Icc := (Finset.mem_filter.mp (Finset.mem_filter.mp (hGF ha_mem)).1).1
          have hb_Icc := (Finset.mem_filter.mp (Finset.mem_filter.mp (hGF hb_mem)).1).1
          have hab : a_min ≤ b_max := Finset.min'_le G b_max hb_mem
          -- Telescope `hstep_lb` from `a_min` to `b_max`
          have htele : ∀ d : ℕ, a_min + d ≤ 2 * N →
              (d : ℝ) * (L ^ 2 / (12 * (N : ℝ)))
                ≤ Real.log (v3Mu (a_min + d) (win52P A' (a_min + d)) j) - Real.log (v3Mu a_min (win52P A' a_min) j) := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have h1 := ih (by omega)
              have h2 := hstep_lb (a_min + d) (by have := (Finset.mem_Icc.mp ha_Icc).1; omega) (by omega)
              rw [← add_assoc]; push_cast; linarith
          have ht := htele (b_max - a_min) (by have := (Finset.mem_Icc.mp hb_Icc).2; omega)
          rw [Nat.add_sub_cancel' hab] at ht
          have hdiff : Real.log (v3Mu b_max (win52P A' b_max) j) - Real.log (v3Mu a_min (win52P A' a_min) j) ≤ hi - lo := by
            linarith [(hGbd a_min ha_mem).1, (hGbd b_max hb_mem).2]
          have hd_ub : ((b_max - a_min : ℕ) : ℝ) ≤ (hi - lo) * (12 * (N : ℝ)) / L ^ 2 := by
            have h1 : ((b_max - a_min : ℕ) : ℝ) * (L ^ 2 / (12 * (N : ℝ))) ≤ hi - lo := ht.trans hdiff
            rw [le_div_iff₀ (by positivity)]
            have h2 := (mul_le_mul_of_nonneg_right h1 (show 0 ≤ 12 * (N : ℝ) by positivity))
            have h3 : ((b_max - a_min : ℕ) : ℝ) * (L ^ 2 / (12 * (N : ℝ))) * (12 * (N : ℝ))
                = ((b_max - a_min : ℕ) : ℝ) * L ^ 2 := by field_simp [hNpos.ne']
            linarith
          have hsub : G ⊆ Finset.Icc a_min b_max := fun x hx =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le G x hx, Finset.le_max' G x hx⟩
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hc
          have hcast : (G.card : ℝ) ≤ ((b_max + 1 - a_min : ℕ) : ℝ) := by exact_mod_cast hc
          have hcast2 : ((b_max + 1 - a_min : ℕ) : ℝ) = ((b_max - a_min : ℕ) : ℝ) + 1 := by
            rw [show b_max + 1 - a_min = (b_max - a_min) + 1 by omega]; push_cast; rfl
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hGne, Finset.card_empty, Nat.cast_zero]
          have : 0 ≤ (hi - lo) * (12 * (N : ℝ)) / L ^ 2 := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
          linarith
      -- Apply `hspan` to `F_lo` (range `[-log(L+2), 10 * log(L+2)]`) and `F_hi` (range `[L - C_A * log(L+2), L + 2]`)
      have hlo_card : (F_lo.card : ℝ) ≤ 11 * Real.log (L + 2) * (12 * (N : ℝ)) / L ^ 2 + 1 := by
        refine (hspan F_lo (-Real.log (L + 2)) (10 * Real.log (L + 2)) (by linarith) (Finset.filter_subset _ _) ?_).trans (le_of_eq (by ring))
        intro n hn
        have hF := Finset.mem_filter.mp hn
        have ha_eq : v3ACut n (win52P A' n) = j := (Finset.mem_filter.mp hF.1).2
        have hIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp hF.1).1).1
        obtain ⟨hLn4, hp0, hp1, hHlo, hHhi, hLn, _, _⟩ := hN₀ n (hN1.trans (Finset.mem_Icc.mp hIcc).1)
        obtain ⟨hl1, hl2⟩ := hL_blk n hIcc
        have hloc := v3ACut_location_bounds hLn4 hp0 hp1 hHlo hHhi hLn
        have hlogn_le : Real.log (v3L n) ≤ Real.log (L + 2) := Real.log_le_log (by linarith) (by linarith)
        have hlogn_pos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
        constructor
        · have hmu_ge : 1 / Real.log (v3L n) ≤ v3Mu n (win52P A' n) j := by rw [← ha_eq]; exact hloc.2.1.1
          have h1 := Real.log_le_log (one_div_pos.mpr hlogn_pos) hmu_ge
          rw [one_div, Real.log_inv] at h1
          have h2 : Real.log (Real.log (v3L n)) ≤ Real.log (L + 2) := by
            have := Real.log_le_sub_one_of_pos hlogn_pos; linarith
          linarith
        · linarith [hF.2]
      have hhi_card : (F_hi.card : ℝ) ≤ (C_A + 2) * Real.log (L + 2) * (12 * (N : ℝ)) / L ^ 2 + 1 := by
        refine (hspan F_hi (L - C_A * Real.log (L + 2)) (L + 2 * Real.log (L + 2)) (by nlinarith) (Finset.filter_subset _ _) ?_).trans (le_of_eq (by ring))
        intro n hn
        have hF := Finset.mem_filter.mp hn
        have ha_eq : v3ACut n (win52P A' n) = j := (Finset.mem_filter.mp hF.1).2
        have hIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp hF.1).1).1
        obtain ⟨hLn4, hp0, hp1, hHlo, hHhi, hLn, _, _⟩ := hN₀ n (hN1.trans (Finset.mem_Icc.mp hIcc).1)
        obtain ⟨hl1, hl2⟩ := hL_blk n hIcc
        have hloc := v3ACut_location_bounds hLn4 hp0 hp1 hHlo hHhi hLn
        have hsb := v3S0_and_v3D_bounds hLn4 hp0 hp1 hHlo (by linarith)
        have hlogn_le : Real.log (v3L n) ≤ Real.log (L + 2) := Real.log_le_log (by linarith) (by linarith)
        have hlogn_pos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
        constructor
        · have hCA_mul : C_A * Real.log (v3L n) ≤ C_A * Real.log (L + 2) :=
            mul_le_mul_of_nonneg_left hlogn_le (by linarith)
          linarith [hF.2, hl1, hCA_mul]
        · have hmu_ub : v3Mu n (win52P A' n) j ≤ 20 * (n : ℝ) / (v3S0 n (win52P A' n) * Real.log (v3L n)) := by
            rw [← ha_eq]; exact hloc.2.2.2.1.1
          have hmu_pos : 0 < v3Mu n (win52P A' n) j := by
            rw [← ha_eq]; exact lt_of_lt_of_le (one_div_pos.mpr hlogn_pos) hloc.2.1.1
          have hmu_le_n : v3Mu n (win52P A' n) j ≤ (n : ℝ) := by
            refine hmu_ub.trans ?_
            have hden : 20 ≤ v3S0 n (win52P A' n) * Real.log (v3L n) := by
              have h1' : Real.log (v3L n) ≤ v3L n / 100 := v3L_log_le_div100 hLn4
              have hlog1 : 1 ≤ Real.log (v3L n) := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
              have hH1 : 1 ≤ v3H (win52P A' n) := by linarith
              have hs0_20 : 20 ≤ v3S0 n (win52P A' n) := by nlinarith [hsb.1]
              nlinarith
            rw [div_le_iff₀ (by linarith)]; nlinarith [lt_of_lt_of_le (by positivity : (0 : ℝ) < 100 * (v3L n) ^ 4) hLn]
          have hlog_le : Real.log (v3Mu n (win52P A' n) j) ≤ v3L n := Real.log_le_log hmu_pos hmu_le_n
          linarith
      have hcard_u : (F.card : ℝ) ≤ (F_lo.card : ℝ) + (F_hi.card : ℝ) := by
        have := (Finset.card_le_card hF_sub).trans (Finset.card_union_le _ _)
        rw [← Nat.cast_add]; exact_mod_cast this
      have hsum_bd : 11 * Real.log (L + 2) * (12 * (N : ℝ)) / L ^ 2 + 1
          + ((C_A + 2) * Real.log (L + 2) * (12 * (N : ℝ)) / L ^ 2 + 1)
          ≤ 12 * (C_A + 30) * Real.log (L + 2) * (N : ℝ) / L ^ 2 + 2 := by
        have hdiff : (12 * (C_A + 30) * Real.log (L + 2) * (N : ℝ) / L ^ 2 + 2)
            - (11 * Real.log (L + 2) * (12 * (N : ℝ)) / L ^ 2 + 1
              + ((C_A + 2) * Real.log (L + 2) * (12 * (N : ℝ)) / L ^ 2 + 1))
            = 204 * (Real.log (L + 2) * (N : ℝ) / L ^ 2) := by ring
        have hpos_f : 0 ≤ Real.log (L + 2) * (N : ℝ) / L ^ 2 := by positivity
        linarith
      linarith
    -- Combine `|J|` and `hfib`
    have hcard : (S.card : ℝ) = ∑ j ∈ J, ((S.filter (fun n => v3ACut n (win52P A' n) = j)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun n hn => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn))
    have htot : (S.card : ℝ) ≤ (J.card : ℝ) * (12 * (C_A + 30) * Real.log (L + 2) * (N : ℝ) / L ^ 2 + 2) := by
      rw [hcard]
      refine (Finset.sum_le_card_nsmul _ _ _ hfib).trans (le_of_eq (nsmul_eq_mul _ _))
    refine htot.trans ?_
    have h1 := mul_le_mul_of_nonneg_right hJ_card (by positivity : 0 ≤ 12 * (C_A + 30) * Real.log (L + 2) * (N : ℝ) / L ^ 2 + 2)
    refine h1.trans ?_
    have hpart1 : (|A'| + 40) * L * Real.log (L + 2) * (12 * (C_A + 30) * Real.log (L + 2) * (N : ℝ) / L ^ 2)
        ≤ (ε / 2) * (N : ℝ) := by
      have heq : (|A'| + 40) * L * Real.log (L + 2) * (12 * (C_A + 30) * Real.log (L + 2) * (N : ℝ) / L ^ 2)
          = M_const * ((Real.log (L + 2)) ^ 2 / L) * (N : ℝ) := by
        dsimp only [M_const]; field_simp [hLpos.ne']
      rw [heq]
      have hsm : (Real.log (L + 2)) ^ 2 / L < ε / (4 * M_const) := hsmall1
      have h2 : M_const * ((Real.log (L + 2)) ^ 2 / L) ≤ ε / 4 := by
        have := mul_lt_mul_of_pos_left hsm hMpos
        have hr : M_const * (ε / (4 * M_const)) = ε / 4 := by field_simp [hMpos.ne']
        linarith
      nlinarith
    have hpart2 : (|A'| + 40) * L * Real.log (L + 2) * 2 ≤ (ε / 2) * (N : ℝ) := by
      have hsm : L * Real.log (L + 2) / (N : ℝ) < ε / (8 * (|A'| + 40)) := hsmall2
      rw [div_lt_iff₀ hNpos] at hsm
      have hAp : (0 : ℝ) < |A'| + 40 := by positivity
      have h2 := mul_lt_mul_of_pos_left hsm (show 0 < 2 * (|A'| + 40) by positivity)
      have hr : 2 * (|A'| + 40) * (ε / (8 * (|A'| + 40)) * (N : ℝ)) = (ε / 4) * (N : ℝ) := by
        field_simp [hAp.ne']; ring
      nlinarith
    linarith
  -- Step 2: Dyadic induction from `hblock` to natural density `0`
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hblock (η / 8) (by positivity))
  set c := fun X : ℕ => (((Finset.range X).filter Rare).card : ℝ)
  set M := 2 * N₁ + 4
  have hind : ∀ X : ℕ, c X ≤ η / 4 * (X : ℝ) + (M : ℝ) := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      by_cases hX : X ≤ M
      · have h1 : c X ≤ (X : ℝ) := by
          dsimp only [c]
          have h0 := Finset.card_le_card (Finset.filter_subset Rare (Finset.range X))
          rw [Finset.card_range] at h0; exact_mod_cast h0
        have h2 : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast hX
        linarith [show 0 ≤ η / 4 * (X : ℝ) by positivity]
      · set Y := (X + 1) / 2
        have h1 := ih Y (by omega)
        have h2 : (Finset.range X).filter Rare
            ⊆ (Finset.range Y).filter Rare ∪ (Finset.Icc Y (2 * Y)).filter Rare := by
          intro m hm
          obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hm
          have h5 := Finset.mem_range.mp h3
          by_cases h6 : m < Y
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h6, h4⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h4⟩)
        have h3 : c X ≤ c Y + (((Finset.Icc Y (2 * Y)).filter Rare).card : ℝ) := by
          have h0 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
          dsimp only [c]; rw [← Nat.cast_add]; exact_mod_cast h0
        have h4 := hN₁ Y (by omega)
        have h5 : 3 * (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 3 * Y ≤ 2 * X)
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η / 8 by positivity)
        linarith
  have hlim : Tendsto (fun X : ℕ => (M : ℝ) / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (Iio_mem_nhds (show 0 < η / 4 by positivity)),
    eventually_ge_atTop 1] with X h1 h2
  have hX0 : (0 : ℝ) < (X : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h3 := div_le_div_of_nonneg_right (hind X) hX0.le
  rw [add_div, mul_div_cancel_right₀ _ hX0.ne'] at h3
  have h4 : (M : ℝ) / (X : ℝ) < η / 4 := h1
  linarith

/-! ### Part 3: Divergence of `σ_tot` on `win52GoodSet A'` and Density-One Gaussian Law -/

/-- On `win52GoodSet A'`, `v3TwoLayerSigma n (win52P A' n) → ∞`. -/
theorem win52SigmaTot_tendsto_atTop_on_goodSet (A' : ℝ) :
    Tendsto (fun n => v3TwoLayerSigma n (win52P A' n)) (atTop ⊓ 𝓟 (win52GoodSet A')) atTop := by
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hAb := win52_const_bounded A'
  have hH_asymp := win52HSeq_asymp hAb
  have hR := win52_range hAb
  -- Show `v3TwoLayerSigma n (win52P A' n) ≥ v3L n` eventually on `atTop ⊓ 𝓟 (win52GoodSet A')`
  refine tendsto_atTop_mono' (atTop ⊓ 𝓟 (win52GoodSet A')) ?_ (hLtop.mono_left inf_le_left)
  change ∀ᶠ n in atTop ⊓ 𝓟 (win52GoodSet A'), v3L n ≤ v3TwoLayerSigma n (win52P A' n)
  rw [eventually_inf_principal]
  filter_upwards [hR.facts.1, hH_asymp.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
    hLtop.eventually_ge_atTop (10 ^ 6)] with n ⟨h1, hp0, hp1, h4, h5, hLn⟩ hH hL6 hgood
  change 0 < win52P A' n at hp0
  change win52P A' n ≤ 1 / 2 at hp1
  change max (10 ^ 100) (100 * Real.log (v3L n)) ≤ v3H (win52P A' n) at h4
  change v3H (win52P A' n) ≤ v3L n at h5
  have hL4 : (10 ^ 4 : ℝ) ≤ v3L n := by linarith
  have hLpos : 0 < v3L n := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hLn
  have hHlo : 100 * Real.log (v3L n) ≤ v3H (win52P A' n) := (le_max_right _ _).trans h4
  have hHhi : v3H (win52P A' n) ≤ (3 / 2 : ℝ) * v3L n := by linarith
  have hloc := v3ACut_location_bounds hL4 hp0 hp1 hHlo hHhi hLn
  have hsb := v3S0_and_v3D_bounds hL4 hp0 hp1 hHlo (by linarith)
  have hHpos : 0 < v3H (win52P A' n) := v3H_pos hp0 (by linarith)
  have hlogLpos : 0 < Real.log (v3L n) := Real.log_pos (by linarith)
  set μ := v3Mu n (win52P A' n) (v3ACut n (win52P A' n))
  set Ta := v3TProxy n (win52P A' n) (v3ACut n (win52P A' n))
  set D := v3D n (win52P A' n)
  have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hloc.2.1.1
  have hTpos : 0 < v3TwoLayerT n (win52P A' n) := by unfold v3TwoLayerT; positivity
  have hTapos : 0 < Ta := lt_of_lt_of_le (by positivity) (hloc.2.2.2.2.1 (v3ACut n (win52P A' n)) (by simp)).1
  have hDpos : 0 < D := by
    have := (v3_s0_D_pos_of_norm hL4 hp0 hp1 hHlo hHhi).2.2.1
    dsimp only [D]; linarith
  have hD_ub : D ≤ 3 * (v3L n) ^ 3 := by nlinarith [hsb.2.2.2.2.2]
  have hA2_ge : (1 / 4 : ℝ) * min μ (Ta ^ 2 / μ) ≤ (v3TwoLayerA n (win52P A' n)) ^ 2 := by
    unfold v3TwoLayerA
    have htermB_nn : 0 ≤ v3Mu n (win52P A' n) (v3ACut n (win52P A' n) - 1) *
        (Real.log (1 + v3TProxy n (win52P A' n) (v3ACut n (win52P A' n) - 1)
          / v3Mu n (win52P A' n) (v3ACut n (win52P A' n) - 1))) ^ 2 :=
      mul_nonneg (v3Mu_nonneg _ _ (by linarith)) (sq_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact (mu_sq_log_one_add_ge_min hμpos hTapos).trans (by linarith)
  have hμ_ge : (v3L n) ^ 10 ≤ μ := by
    have h1' : 10 * Real.log (v3L n) ≤ Real.log μ := hgood.1.le
    have h2' := Real.exp_le_exp.mpr h1'
    rw [Real.exp_log hμpos] at h2'
    exact (exp_nat_mul_log hLpos 10).symm.le.trans h2'
  have hTa2_ge : 40 * (v3L n) ^ 8 ≤ Ta ^ 2 / μ := by
    have hH' : |v3H (win52P A' n) - (v3L n / 4 - (A' / 16) * Real.log (v3L n) - 1 / 2)| < 1 := by
      simpa [Real.dist_eq, win52HSeq, win52QSeq, win52P, v3H, v3q, v3L] using hH
    have h4H : 4 * v3H (win52P A' n) ≤ v3L n - (A' / 4) * Real.log (v3L n) + 2 := by
      linarith [(abs_le.mp hH'.le).2]
    have hμ_ub : μ ≤ (n : ℝ) * (v3L n) ^ (-(|A'| / 4 + 20)) := by
      have h1' : Real.log μ ≤ v3L n - (|A'| / 4 + 20) * Real.log (v3L n) := hgood.2.le
      have h2' := Real.exp_le_exp.mpr h1'
      rw [Real.exp_log hμpos, Real.exp_sub, show Real.exp (v3L n) = (n : ℝ) from Real.exp_log hn_pos] at h2'
      refine h2'.trans_eq ?_
      rw [Real.rpow_def_of_pos hLpos, mul_neg, Real.exp_neg, ← div_eq_mul_inv, mul_comm (Real.log (v3L n))]
    have hTa_sq : Real.exp (-24) * (n : ℝ) ^ 2 * Real.exp (-4 * v3H (win52P A' n))
        / ((v3L n) ^ 2 * (v3H (win52P A' n)) ^ (3 : ℝ)) ≤ Ta ^ 2 := by
      have h1' := pow_le_pow_left₀ (by positivity) (hloc.2.2.2.2.1 (v3ACut n (win52P A' n)) (by simp)).1 2
      rw [mul_pow, ← Real.exp_natCast_mul] at h1'
      refine le_trans (le_of_eq ?_) h1'
      unfold v3TwoLayerT
      have hH3 : ((v3H (win52P A' n)) ^ (3 / 2 : ℝ)) ^ 2 = (v3H (win52P A' n)) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
      rw [div_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, hH3]
      push_cast; norm_num; ring_nf
    -- `H ≤ (3/2) L`, so `L^2 * H^3 ≤ 4 * L^5`
    have hden_ub : (v3L n) ^ 2 * (v3H (win52P A' n)) ^ (3 : ℝ) ≤ 4 * (v3L n) ^ 5 := by
      have h1' : (v3H (win52P A' n)) ^ (3 : ℝ) = (v3H (win52P A' n)) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      rw [h1']
      have h2' : (v3H (win52P A' n)) ^ 3 ≤ ((3 / 2 : ℝ) * v3L n) ^ 3 := pow_le_pow_left₀ hHpos.le hHhi 3
      nlinarith [pow_pos hLpos 2, pow_pos hLpos 3, show ((3 / 2 : ℝ) * v3L n) ^ 3 = (27 / 8 : ℝ) * (v3L n) ^ 3 by ring]
    -- `n * e^{-4H} ≥ e^{-2} * L^{A'/4}`
    have hne4H : Real.exp (-2) * (v3L n) ^ (A' / 4) ≤ (n : ℝ) * Real.exp (-4 * v3H (win52P A' n)) := by
      rw [Real.rpow_def_of_pos hLpos, ← Real.exp_add, show (n : ℝ) = Real.exp (v3L n) from (Real.exp_log hn_pos).symm,
        ← Real.exp_add, Real.exp_le_exp]
      linarith
    -- Combine: `Ta^2 / μ ≥ e^{-26} / 4 * L^{A'/4 + |A'|/4 + 20 - 5} ≥ e^{-26} / 4 * L^15 ≥ 40 * L^8`
    have hL15 : (v3L n) ^ (15 : ℝ) ≤ (v3L n) ^ (A' / 4) / (v3L n) ^ (-(|A'| / 4 + 20)) / (v3L n) ^ 5 := by
      rw [← Real.rpow_sub hLpos, ← Real.rpow_natCast (v3L n) 5, ← Real.rpow_sub hLpos]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : -|A'| ≤ A' := neg_abs_le A'
      push_cast; linarith
    have hL7 : 160 * Real.exp 26 ≤ (v3L n) ^ (7 : ℝ) := by
      have he26 : Real.exp 26 ≤ (3 : ℝ) ^ 26 := by
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        rw [show Real.exp 26 = (Real.exp 1) ^ 26 by rw [← Real.exp_natCast_mul]; norm_num]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he 26
      have h7 : (v3L n) ^ (7 : ℝ) = (v3L n) ^ (7 : ℕ) := Real.rpow_natCast _ 7
      rw [h7]
      calc 160 * Real.exp 26 ≤ 160 * (3 : ℝ) ^ 26 := by linarith
        _ ≤ (10 ^ 6 : ℝ) ^ 7 := by norm_num
        _ ≤ (v3L n) ^ 7 := pow_le_pow_left₀ (by norm_num) hL6 7
    have hstep1 : Real.exp (-26) / 4 * ((v3L n) ^ (A' / 4) / (v3L n) ^ (-(|A'| / 4 + 20)) / (v3L n) ^ 5)
        ≤ Ta ^ 2 / μ := by
      have hdiv1 : Real.exp (-24) * (n : ℝ) ^ 2 * Real.exp (-4 * v3H (win52P A' n)) / (4 * (v3L n) ^ 5)
          ≤ Ta ^ 2 :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ub).trans hTa_sq
      have hdiv2 : Real.exp (-24) * (n : ℝ) ^ 2 * Real.exp (-4 * v3H (win52P A' n)) / (4 * (v3L n) ^ 5)
          / ((n : ℝ) * (v3L n) ^ (-(|A'| / 4 + 20))) ≤ Ta ^ 2 / μ :=
        div_le_div₀ (by positivity) hdiv1 hμpos hμ_ub
      refine le_trans ?_ hdiv2
      have hmul : Real.exp (-26) * (n : ℝ) * (v3L n) ^ (A' / 4)
          ≤ Real.exp (-24) * (n : ℝ) ^ 2 * Real.exp (-4 * v3H (win52P A' n)) := by
        have h1' := mul_le_mul_of_nonneg_left hne4H (show 0 ≤ Real.exp (-24) * (n : ℝ) by positivity)
        have hlhs : Real.exp (-24) * (n : ℝ) * (Real.exp (-2) * (v3L n) ^ (A' / 4))
            = Real.exp (-26) * (n : ℝ) * (v3L n) ^ (A' / 4) := by
          rw [show Real.exp (-26) = Real.exp (-24) * Real.exp (-2) by rw [← Real.exp_add]; norm_num]; ring
        have hrhs : Real.exp (-24) * (n : ℝ) * ((n : ℝ) * Real.exp (-4 * v3H (win52P A' n)))
            = Real.exp (-24) * (n : ℝ) ^ 2 * Real.exp (-4 * v3H (win52P A' n)) := by ring
        linarith
      have hdiv3 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hmul (show 0 ≤ 4 * (v3L n) ^ 5 by positivity))
        (show 0 ≤ (n : ℝ) * (v3L n) ^ (-(|A'| / 4 + 20)) by positivity)
      refine le_trans (le_of_eq ?_) hdiv3
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hLpos _).ne', (pow_pos hLpos 5).ne']
    have hstep2 : 40 * (v3L n) ^ 8 ≤ Real.exp (-26) / 4 * (v3L n) ^ (15 : ℝ) := by
      have h15 : (v3L n) ^ (15 : ℝ) = (v3L n) ^ (8 : ℝ) * (v3L n) ^ (7 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have h8 : (v3L n) ^ (8 : ℝ) = (v3L n) ^ (8 : ℕ) := Real.rpow_natCast _ 8
      rw [h15, h8, Real.exp_neg]
      have h1' : 40 ≤ (Real.exp 26)⁻¹ / 4 * (v3L n) ^ (7 : ℝ) := by
        have hrew : (Real.exp 26)⁻¹ / 4 * (v3L n) ^ (7 : ℝ) = (v3L n) ^ (7 : ℝ) / (4 * Real.exp 26) := by
          field_simp [(Real.exp_pos 26).ne']
        rw [hrew, le_div_iff₀ (by positivity)]
        linarith [hL7]
      have := mul_le_mul_of_nonneg_right h1' (show 0 ≤ (v3L n) ^ 8 by positivity)
      linarith [show (Real.exp 26)⁻¹ / 4 * (v3L n) ^ (7 : ℝ) * (v3L n) ^ 8
          = (Real.exp 26)⁻¹ / 4 * ((v3L n) ^ 8 * (v3L n) ^ (7 : ℝ)) by ring]
    exact hstep2.trans ((mul_le_mul_of_nonneg_left hL15 (by positivity)).trans hstep1)
  -- Therefore `A_n^2 ≥ 10 * L^8`, so `A_n ≥ 3 * L^4 ≥ L * D`, hence `σ_tot = A_n / D ≥ L`!
  have hmin_ge : 40 * (v3L n) ^ 8 ≤ min μ (Ta ^ 2 / μ) := by
    refine le_min ?_ hTa2_ge
    have h1' : 40 ≤ (v3L n) ^ 2 := by nlinarith
    have h2' : (v3L n) ^ 10 = (v3L n) ^ 2 * (v3L n) ^ 8 := by ring
    nlinarith [pow_pos hLpos 8]
  have hA_ge : 3 * (v3L n) ^ 4 ≤ v3TwoLayerA n (win52P A' n) := by
    have h1' : (3 * (v3L n) ^ 4) ^ 2 ≤ (v3TwoLayerA n (win52P A' n)) ^ 2 := by
      have h10 : 10 * (v3L n) ^ 8 ≤ (v3TwoLayerA n (win52P A' n)) ^ 2 := by linarith [hA2_ge, hmin_ge]
      have : (3 * (v3L n) ^ 4) ^ 2 = 9 * (v3L n) ^ 8 := by ring
      linarith [pow_pos hLpos 8]
    exact le_of_sq_le_sq h1' (by unfold v3TwoLayerA; positivity)
  unfold v3TwoLayerSigma
  rw [le_div_iff₀ hDpos]
  nlinarith

/-- **Theorem 1.7(b), Natural Density One Gaussian Law:**
For every fixed `A' : ℝ`, along `p(n) = win52P A' n = (4 + A' * ln(ln n) / ln n) / ln n`,
there exist a set `S : Set ℕ` of natural density `1` and a deterministic centre `z : ℕ → ℝ`
(common to `G(n, p)` and `G(n, ⌊p N⌋)`) such that along `S`, `σ_tot → ∞` and
`(χ - z_n) / σ_tot ⇒ N(0, 1)` in both models. -/
theorem main_thm_1_7b_density_one (A' : ℝ) :
    ∃ (S : Set ℕ) (z : ℕ → ℝ),
      Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => n ∈ S)).card : ℝ) / (X : ℝ))
        atTop (𝓝 1) ∧
      Tendsto (fun n => v3TwoLayerSigma n (win52P A' n)) (atTop ⊓ 𝓟 S) atTop ∧
      (∀ x : ℝ,
        Tendsto (fun n => gnpProb n (win52P A' n) (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v3TwoLayerSigma n (win52P A' n)))
          (atTop ⊓ 𝓟 S) (𝓝 (stdNormalCDF x)) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (win52P A' n * (n.choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v3TwoLayerSigma n (win52P A' n)))
          (atTop ⊓ 𝓟 S) (𝓝 (stdNormalCDF x))) := by
  refine ⟨win52GoodSet A', fun n => v3TLCenter n (win52P A' n),
    win52GoodSet_density_one A', win52SigmaTot_tendsto_atTop_on_goodSet A', fun x => ?_⟩
  have hσ_S := win52SigmaTot_tendsto_atTop_on_goodSet A'
  have hAb := win52_const_bounded A'
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ k, φ k ∈ win52GoodSet A') →
      Tendsto (fun k => v3TwoLayerSigma (φ k) (win52P A' (φ k))) atTop atTop := by
    intro φ hφ hmem
    have hmap : Tendsto φ atTop (atTop ⊓ 𝓟 (win52GoodSet A')) :=
      tendsto_inf.mpr ⟨hφ.tendsto_atTop, tendsto_principal.mpr (Eventually.of_forall hmem)⟩
    exact hσ_S.comp hmap
  exact ⟨tendsto_inf_principal_of_strictMono fun φ hφ hmem =>
      (thm17b_gaussian hAb hφ.tendsto_atTop (hsub φ hφ hmem) x).1,
    tendsto_inf_principal_of_strictMono fun φ hφ hmem =>
      (thm17b_gaussian hAb hφ.tendsto_atTop (hsub φ hφ hmem) x).2⟩

end ChiGnpE2E
