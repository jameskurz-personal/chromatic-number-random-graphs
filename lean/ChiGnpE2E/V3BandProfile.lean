module

public import ChiGnpE2E.V3SaddleWindow
import Mathlib.Tactic

/-!
# Rounded saddle profiles

For every point `(v, l)` of the band there is a vector of class sizes whose
moments, upper tail and multiplicities follow the saddle weights, and whose
contribution to the first moment is within `10 (ln n)²` of the maximum.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- A class-size vector that follows the saddle weights at `(v, l)` with cap `A₀`. -/
structure V3Prof (n : ℕ) (p : ℝ) (A₀ v l : ℕ) (b : Fin l → ℕ) : Prop where
  sum : ∑ i, b i = v
  lo : ∀ i, (v : ℝ) / l - 6 * v3L n ≤ b i
  hi : ∀ i, b i ≤ A₀
  mom : ∑ i, Real.exp (60 * v3q p * |(b i : ℝ) - (v : ℝ) / l|) ≤ 3 / 2 * l
  tail : ∑ i, max ((b i : ℝ) - (v : ℝ) / l - Real.exp (-100) / 40 * v3H p) 0 ≤ l / v3L n ^ 8
  top : ((univ.filter (fun i => b i = A₀)).card : ℝ) ≤ l * v3PiExtrap A₀ (v3q p) ((v : ℝ) / l) A₀
  cnt : ∀ j ≤ A₀, ((univ.filter (fun i => b i = j)).card : ℝ) ≤ 2 * (l * v3PiExtrap A₀ (v3q p) ((v : ℝ) / l) j)
  ent : v3SInt A₀ (v3q p) v l - 10 * v3L n ^ 2 ≤
    Real.log (v.factorial : ℝ) - ∑ i, Real.log ((b i).factorial : ℝ) - v3q p * ((∑ i, (b i).choose 2 : ℕ) : ℝ)
      - Real.log ((profileStabilizer b).card : ℝ)

theorem v3_exists_fibres {l : ℕ} (B : Finset ℕ) (m : ℕ → ℕ) (hm : ∑ j ∈ B, m j = l) :
    ∃ b : Fin l → ℕ, (∀ i, b i ∈ B) ∧ ∀ j ∈ B, (univ.filter (fun i => b i = j)).card = m j := by
  let T := Σ j : B, Fin (m j)
  have hT : Fintype.card T = l := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← hm]; exact (sum_coe_sort B m)
  let e : Fin l ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hT])
  refine ⟨fun i => (e i).1.1, fun i => (e i).1.2, fun j hj => ?_⟩
  have h1 : (univ.filter (fun i => ((e i).1 : ℕ) = j)).card = (univ.filter (fun t : T => (t.1 : ℕ) = j)).card := by
    refine card_bij (fun i _ => e i) (fun i hi => ?_) (fun i _ i' _ h => e.injective h) (fun t ht => ⟨e.symm t, ?_, by simp⟩)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp ht).2⟩
  rw [h1]
  have h2 : univ.filter (fun t : T => (t.1 : ℕ) = j) = (univ : Finset (Fin (m j))).image (fun x => (⟨⟨j, hj⟩, x⟩ : T)) := by
    ext ⟨⟨j', hj'⟩, x⟩
    simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩; exact (congrArg (fun t : T => (t.1 : ℕ)) hy).symm
  rw [h2, card_image_of_injective, card_univ, Fintype.card_fin]
  intro x y h
  have h' : (⟨⟨j, hj⟩, x⟩ : T) = ⟨⟨j, hj⟩, y⟩ := h
  exact eq_of_heq (Sigma.mk.inj h').2

theorem v3_fibre_sum {l : ℕ} {b : Fin l → ℕ} {B : Finset ℕ} {m : ℕ → ℕ} (hb : ∀ i, b i ∈ B)
    (hm : ∀ j ∈ B, (univ.filter (fun i => b i = j)).card = m j) (f : ℕ → ℝ) :
    ∑ i, f (b i) = ∑ j ∈ B, m j * f j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := B) (g := b) (fun i _ => hb i)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl (g := fun _ => f j) (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, hm j hj, nsmul_eq_mul]

/-- Entropy lost by rounding. -/
theorem v3_rounding_entropy {B : Finset ℕ} {m : ℕ → ℕ} {x : ℕ → ℝ} {l c : ℕ} {L Δ : ℝ} (hl : 1 ≤ l)
    (hx : ∀ j ∈ B, 0 < x j) (hm : ∑ j ∈ B, m j = l) (hlL : Real.log l ≤ L) (hL : 10 ≤ L)
    (hc : c ∈ B) (hc1 : c + 1 ∈ B)
    (hfl : ∀ j ∈ B, j ≠ c → j ≠ c + 1 → (m j : ℝ) ≤ x j ∧ x j ≤ m j + 1)
    (h1 : |(m c : ℝ) - x c| ≤ Δ) (h2 : |(m (c + 1) : ℝ) - x (c + 1)| ≤ Δ)
    (hΔ1 : Δ ^ 2 ≤ x c) (hΔ2 : Δ ^ 2 ≤ x (c + 1)) (hsum : (l : ℝ) ≤ ∑ j ∈ B, x j + 1) :
    -(B.card * (L + 1) + 3) ≤ Real.log (l.factorial : ℝ) +
      ∑ j ∈ B, (m j * Real.log (x j / l) - Real.log ((m j).factorial : ℝ)) := by
  have hl0 : 0 < (l : ℝ) := by positivity
  -- lower bound for `log l!`
  have hlf : (l : ℝ) * Real.log l - l ≤ Real.log (l.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (l : ℝ) hl0.le l
    have hf : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    have h3 := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h3
    linarith
  let t : ℕ → ℝ := fun j => if j = c ∨ j = c + 1 then (m j : ℝ) - x j + 1 else 0
  have hterm : ∀ j ∈ B, (m j : ℝ) * Real.log l * (-1) + m j - t j - L ≤
      m j * Real.log (x j / l) - Real.log ((m j).factorial : ℝ) := by
    intro j hj
    have hxj := hx j hj
    have hml : m j ≤ l := hm ▸ single_le_sum (fun _ _ => Nat.zero_le _) hj
    have ht0 : (m j : ℝ) * Real.log (m j / x j) ≤ t j := by
      dsimp only [t]
      by_cases hz : m j = 0
      · split_ifs with h
        · rw [hz]; simp only [Nat.cast_zero, zero_mul]
          rcases h with rfl | rfl
          · rw [hz] at h1; have := (abs_le.mp h1); push_cast at this
            nlinarith [sq_nonneg (Δ - 1)]
          · rw [hz] at h2; have := (abs_le.mp h2); push_cast at this
            nlinarith [sq_nonneg (Δ - 1)]
        · simp [hz]
      have hm0 : (0 : ℝ) < m j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      split_ifs with h
      · have h3 : Real.log ((m j : ℝ) / x j) ≤ m j / x j - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have h4 : ((m j : ℝ) - x j) ^ 2 ≤ x j := by
          rcases h with rfl | rfl
          · exact (sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2).trans hΔ1
          · exact (sq_le_sq' (by linarith [(abs_le.mp h2).1]) (abs_le.mp h2).2).trans hΔ2
        have h5 : (m j : ℝ) * (m j / x j - 1) = (m j - x j) + (m j - x j) ^ 2 / x j := by field_simp; ring
        have h6 : ((m j : ℝ) - x j) ^ 2 / x j ≤ 1 := (div_le_one hxj).mpr h4
        nlinarith [mul_le_mul_of_nonneg_left h3 hm0.le]
      · push Not at h
        refine mul_nonpos_of_nonneg_of_nonpos hm0.le (Real.log_nonpos (by positivity) ?_)
        exact (div_le_one hxj).mpr (hfl j hj h.1 h.2).1
    by_cases hz : m j = 0
    · simp only [hz, Nat.cast_zero, zero_mul, Nat.factorial_zero, Nat.cast_one, Real.log_one, sub_zero, zero_add]
      simp only [hz, Nat.cast_zero, zero_mul] at ht0
      linarith
    have hm0 : (0 : ℝ) < m j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have h3 := log_factorial_le_robbins (Nat.pos_of_ne_zero hz)
    have h4 : Real.log (m j) ≤ L := (Real.log_le_log hm0 (by exact_mod_cast hml)).trans hlL
    have h5 : 1 / (12 * (m j : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m j := by exact_mod_cast Nat.pos_of_ne_zero hz
      linarith
    have h6 : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h7 := Real.pi_lt_four
    rw [Real.log_div hm0.ne' hxj.ne'] at ht0
    rw [Real.log_div hxj.ne' hl0.ne']
    nlinarith
  have ht : ∑ j ∈ B, t j ≤ B.card + 3 := by
    have hcc : c ≠ c + 1 := by omega
    have h3 : ∑ j ∈ B, t j = ((m c : ℝ) - x c + 1) + ((m (c + 1) : ℝ) - x (c + 1) + 1) := by
      rw [← sum_filter_add_sum_filter_not B (fun j => j = c ∨ j = c + 1)]
      rw [show B.filter (fun j => j = c ∨ j = c + 1) = {c, c + 1} by
        ext j; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩, sum_pair hcc]
      rw [sum_eq_zero (s := B.filter (fun j => ¬(j = c ∨ j = c + 1))) (fun j hj => by
        simp [t, (mem_filter.mp hj).2])]
      simp [t]
    have h4 : (l : ℝ) = ∑ j ∈ B, (m j : ℝ) := by exact_mod_cast hm.symm
    have h5 : ∑ j ∈ B, (x j - m j) ≤ (x c - m c) + (x (c + 1) - m (c + 1)) + B.card := by
      rw [← sum_filter_add_sum_filter_not B (fun j => j = c ∨ j = c + 1)]
      rw [show B.filter (fun j => j = c ∨ j = c + 1) = {c, c + 1} by
        ext j; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩, sum_pair hcc]
      refine add_le_add le_rfl ((sum_le_card_nsmul _ _ 1 fun j hj => ?_).trans ?_)
      · obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
        push Not at hj2
        linarith [(hfl j hj1 hj2.1 hj2.2).2]
      · rw [nsmul_eq_mul, mul_one]; exact_mod_cast card_le_card (filter_subset _ _)
    rw [sum_sub_distrib] at h5
    rw [h3]
    linarith
  have h4 : ∑ j ∈ B, (m j : ℝ) = l := by exact_mod_cast hm
  have h5 := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, h4, sum_const, nsmul_eq_mul] at h5
  linarith

/-- First absolute moment from the variance. -/
theorem v3_abs_moment {A₀ : ℕ} {w : ℕ → ℝ} {s K V : ℝ} (hw : ∀ j ≤ A₀, 0 ≤ w j)
    (h1 : ∑ j ∈ range (A₀ + 1), w j = 1) (hmean : finMean A₀ w = s) (hV : finVariance A₀ w ≤ V) (hK : 0 < K) :
    ∑ j ∈ range (A₀ + 1), w j * |(j : ℝ) - s| ≤ V / (2 * K) + K / 2 := by
  have h2 : ∀ j ∈ range (A₀ + 1), w j * |(j : ℝ) - s| ≤ ((j : ℝ) - s) ^ 2 * w j / (2 * K) + w j * (K / 2) := by
    intro j hj
    have h3 : |(j : ℝ) - s| ≤ ((j : ℝ) - s) ^ 2 / (2 * K) + K / 2 := by
      rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity), ← sq_abs]
      nlinarith [sq_nonneg (|(j : ℝ) - s| - K)]
    have h4 := mul_le_mul_of_nonneg_left h3 (hw j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    refine h4.trans_eq (by ring)
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← sum_div, ← sum_mul, h1, one_mul]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  unfold finVariance at hV
  rwa [hmean] at hV

/-- Existence of saddle profiles throughout the band. -/
theorem v3_exists_profile : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ A₀ : ℕ, A₀ = v3ACut n p ∨ A₀ = v3ACut n p - 1 → ∀ v l : ℕ, v ≤ n → n ≤ 2 * v → 1 ≤ l →
    |(v : ℝ) / l - v3S0 n p| ≤ 1 → ∃ b : Fin l → ℕ, V3Prof n p A₀ v l b := by
  obtain ⟨Λ₀, h0, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  set ε₁ := Real.exp (-100) / 40 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set κ := Real.exp (-1860) / 480 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 11 1000 (show (0 : ℝ) < ε₁ ^ 2 / 10 by positivity)
  obtain ⟨Λ₂, _, hΛ₂⟩ := v3_poly_exp 12 (10 ^ 6) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max (max Λ₀ (20 / κ ^ 2)) (max Λ₁ (max Λ₂ (100 / ε₁))), h0.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n p h A₀ hA v l hvn hnv hl hs => ?_⟩
  have hbig := h.big
  obtain ⟨hs0, hsH, hA1, hV1, hV2, hπ⟩ := hwin n p (h.mono ((le_max_left _ _).trans (le_max_left _ _))) A₀ hA _ (hs.trans (by norm_num))
  have hLκ : 20 / κ ^ 2 ≤ v3L n := (((le_max_right _ _).trans (le_max_left _ _))).trans hbig
  have hP1 := hΛ₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans hbig)
  have hP2 := hΛ₂ _ ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig)
  have hLε : 100 / ε₁ ≤ v3L n := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig
  clear hΛ₁ hΛ₂ hwin hbig
  have hL := h.L0
  have hL4 := h.L4
  have hq0 := h.q0
  have hH0 := h.H0
  have hqH := h.qH
  have hl0 : 0 < (l : ℝ) := by positivity
  set s := (v : ℝ) / l
  set π := v3PiExtrap A₀ (v3q p) s
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hsA : s < A₀ := by linarith only [hsH, hH0]
  obtain ⟨hν, hmean⟩ := v3SaddleNu_spec hA1 (v3q p) hs0 hsA
  have hπ0 : ∀ j, 0 < π j := fun j => div_pos (tiltedWeight_pos hν _ j) (tiltedZ_pos _ hν _)
  have hπeq : ∀ j ≤ A₀, tiltedPMF A₀ (v3SaddleNu A₀ (v3q p) s) (v3q p) j = π j := fun j hj => by
    simp [tiltedPMF, hj, π, v3PiExtrap]
  have hπsum : ∑ j ∈ range (A₀ + 1), π j = 1 := by
    rw [← tiltedPMF_sum_eq_one A₀ hν (v3q p)]
    exact sum_congr rfl fun j hj => (hπeq j (Nat.lt_succ_iff.mp (mem_range.mp hj))).symm
  have hπmean : ∑ j ∈ range (A₀ + 1), (j : ℝ) * π j = s := by
    rw [← hmean]; unfold finMean
    exact sum_congr rfl fun j hj => by rw [hπeq j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  have hAu : (A₀ : ℝ) ≤ s + 2 * v3H p + 5 := by
    have h1 : (A₀ : ℝ) ≤ v3ACut n p := by rcases hA with rfl | rfl; exacts [le_rfl, by exact_mod_cast Nat.sub_le _ _]
    linarith only [h1, h.a2, hs1]
  have hA5 : (A₀ : ℝ) ≤ 5 * v3L n ^ 2 := by
    have h1 : (A₀ : ℝ) ≤ v3ACut n p := by rcases hA with rfl | rfl; exacts [le_rfl, by exact_mod_cast Nat.sub_le _ _]
    exact h1.trans h.a3
  have hH2 := h.H2
  have hL2 : 10000 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL4]
  have hsL : v3L n ^ 2 ≤ 4 * s := by linarith only [h.s1, hs1, hL2, hL4]
  have hsU : s ≤ 3 * v3L n ^ 2 := by linarith only [h.s2, hs2, hL2, hL4]
  -- the number of classes is large
  have hnexp := h.nexp
  have hvl : (v : ℝ) = l * s := by change (v : ℝ) = l * ((v : ℝ) / l); field_simp
  have hnl : (n : ℝ) ≤ 6 * v3L n ^ 2 * l := by
    have h1 : (n : ℝ) ≤ 2 * v := by exact_mod_cast hnv
    have h2 := mul_le_mul_of_nonneg_left hsU hl0.le
    linarith only [h1, h2, hvl]
  have hln : (l : ℝ) ≤ n := by
    have h1 : (v : ℝ) ≤ n := by exact_mod_cast hvn
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ s by linarith only [hsL, hL2, hL4]) hl0.le
    linarith only [h1, h2, hvl]
  rw [one_mul, ← hnexp] at hP2
  have hlP : 10 ^ 5 * v3L n ^ 10 ≤ l := by
    have h1 := hP2.trans hnl
    have h2 : v3L n ^ 2 * (10 ^ 5 * v3L n ^ 10) ≤ v3L n ^ 2 * l := by
      linarith only [h1, show v3L n ^ 2 * (10 ^ 5 * v3L n ^ 10) = 10 ^ 5 * v3L n ^ 12 by ring, pow_pos hL 12]
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- pointwise bounds on the weights
  have hlog2π : 0 ≤ Real.log (2 * Real.pi / v3q p) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hq0]
    have := Real.pi_gt_three
    linarith only [this, h.q_small]
  have hup : ∀ j : ℕ, |(j : ℝ) - s| ≤ 10 * v3L n → π j ≤ Real.exp (1 - v3q p / 2 * ((j : ℝ) - s) ^ 2) := by
    intro j hj
    rw [← Real.log_le_iff_le_exp (hπ0 j)]
    have h1 := (abs_le.mp (hπ j hj)).2
    have h2 : 0 ≤ 1 / s / 2 * ((j : ℝ) - s) ^ 2 := by positivity
    linarith only [h1, h2, hlog2π, show -((v3q p + 1 / s) / 2) * ((j : ℝ) - s) ^ 2 =
      -(v3q p / 2 * ((j : ℝ) - s) ^ 2) - 1 / s / 2 * ((j : ℝ) - s) ^ 2 by ring]
  have hcen : ∀ j : ℕ, |(j : ℝ) - s| ≤ 1 → 1 / v3L n ≤ π j := by
    intro j hj
    have h1 := (abs_le.mp (hπ j (hj.trans (by linarith only [hL4])))).1
    have h2 : ((j : ℝ) - s) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hj
    have h3 : (v3q p + 1 / s) / 2 ≤ 1 := by
      have : 1 / s ≤ 1 := by rw [div_le_one hs0]; linarith only [hsL, hL2, hL4]
      linarith only [this, h.q_small]
    have h4 : (v3q p + 1 / s) / 2 * ((j : ℝ) - s) ^ 2 ≤ 1 * 1 := mul_le_mul h3 h2 (sq_nonneg _) (by norm_num)
    have h5 : Real.log (2 * Real.pi / v3q p) ≤ 2 * Real.log (v3L n) - 4 := by
      have h6 : 2 * Real.pi / v3q p ≤ 8 * v3L n := by
        rw [div_le_iff₀ hq0]
        have := Real.pi_lt_four
        linarith only [this, h.q1]
      have h7 : 8 * v3L n ≤ v3L n ^ 2 * Real.exp (-4) := by
        have h8 : 1 / 1000 ≤ Real.exp (-4) := by
          rw [Real.exp_neg, one_div]
          apply inv_anti₀ (Real.exp_pos _)
          calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
            _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 4
            _ ≤ 1000 := by norm_num
        have := mul_le_mul_of_nonneg_left h8 (sq_nonneg (v3L n))
        linarith only [this, hL2, hL]
      have h9 := Real.log_le_log (by positivity) (h6.trans h7)
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h9
      push_cast at h9
      linarith only [h9]
    have h10 : -Real.log (v3L n) ≤ Real.log (π j) := by
      linarith only [h1, h4, h5]
    rw [one_div, ← Real.exp_log hL, ← Real.exp_neg, ← Real.le_log_iff_exp_le (hπ0 j)]
    exact h10
  -- the support
  let i₀ := ⌈s - 6 * v3L n⌉₊
  let c := ⌊s⌋₊
  have hi1 : s - 6 * v3L n ≤ i₀ := Nat.le_ceil _
  have hi2 : (i₀ : ℝ) < s - 6 * v3L n + 1 := Nat.ceil_lt_add_one (by linarith only [hsL, hL2, hL4])
  have hc1 : (c : ℝ) ≤ s := Nat.floor_le hs0.le
  have hc2 : s < c + 1 := Nat.lt_floor_add_one s
  have hic : i₀ ≤ c := by exact_mod_cast (show (i₀ : ℝ) ≤ c by linarith only [hi2, hc2, hL4])
  have hH5 := h.H1
  have hcA : c + 1 < A₀ := by exact_mod_cast (show ((c + 1 : ℕ) : ℝ) < A₀ by push_cast; linarith only [hc1, hsH, hH5, hL4])
  have hlow : ∀ j ≤ i₀, π j ≤ Real.exp (-(17 * v3L n)) := by
    have hi3 : |(i₀ : ℝ) - s| ≤ 10 * v3L n := by rw [abs_le]; constructor <;> linarith only [hi1, hi2, hL4]
    have hi4 : |((i₀ + 1 : ℕ) : ℝ) - s| ≤ 10 * v3L n := by
      push_cast; rw [abs_le]; constructor <;> linarith only [hi1, hi2, hL4]
    have hstep : π i₀ ≤ π (i₀ + 1) := by
      rw [← Real.log_le_log_iff (hπ0 _) (hπ0 _)]
      have g1 := (abs_le.mp (hπ _ hi3)).2
      have g2 := (abs_le.mp (hπ _ hi4)).1
      push_cast at g2
      have g3 : 0 ≤ 1 / s := by positivity
      have g4 : 5 * v3L n * v3q p ≤ (v3q p + 1 / s) / 2 * (2 * (s - i₀) - 1) := by
        have g5 : 11 * v3L n ≤ 2 * (s - i₀) - 1 := by linarith only [hi2, hL4]
        have g6 : v3q p / 2 * (11 * v3L n) ≤ (v3q p + 1 / s) / 2 * (2 * (s - i₀) - 1) :=
          mul_le_mul (by linarith only [g3]) g5 (by positivity) (by positivity)
        have g7 : 0 < v3q p * v3L n := by positivity
        linarith only [g6, g7]
      linarith only [g1, g2, g4, h.q1, show -((v3q p + 1 / s) / 2) * ((i₀ : ℝ) + 1 - s) ^ 2 =
        -((v3q p + 1 / s) / 2) * ((i₀ : ℝ) - s) ^ 2 + (v3q p + 1 / s) / 2 * (2 * (s - i₀) - 1) by ring]
    intro j hj
    refine (v3_pi_mono_below hν hq0.le hstep j hj).trans ((hup _ hi3).trans (Real.exp_le_exp.mpr ?_))
    have g1 : (6 * v3L n - 1) ^ 2 ≤ ((i₀ : ℝ) - s) ^ 2 := by
      rw [show ((i₀ : ℝ) - s) ^ 2 = (s - i₀) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith only [hL4]) (by linarith only [hi2]) 2
    have g2 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ v3q p / 2 by positivity)
    have g3 : 35 * v3L n ^ 2 ≤ (6 * v3L n - 1) ^ 2 := by nlinarith only [hL4]
    have g4 := mul_le_mul_of_nonneg_left g3 (show 0 ≤ v3q p / 2 by positivity)
    have g5 := mul_le_mul_of_nonneg_right h.q1 hL.le
    linarith only [g2, g4, g5, hL4]
  have hsmall : (l : ℝ) * ∑ i ∈ range (A₀ + 1) \ Icc i₀ A₀, ((A₀ + 1 : ℕ) : ℝ) * π i ≤ 1 := by
    have g1 : ∀ i ∈ range (A₀ + 1) \ Icc i₀ A₀, ((A₀ + 1 : ℕ) : ℝ) * π i ≤ ((A₀ + 1 : ℕ) : ℝ) * Real.exp (-(17 * v3L n)) := by
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
      refine mul_le_mul_of_nonneg_left (hlow i ?_) (Nat.cast_nonneg _)
      have h3 : i ≤ A₀ := Nat.lt_succ_iff.mp (mem_range.mp h1)
      by_contra hn
      exact h2 (mem_Icc.mpr ⟨by omega, h3⟩)
    have g2 := sum_le_card_nsmul _ _ _ g1
    rw [nsmul_eq_mul] at g2
    have g3 : ((range (A₀ + 1) \ Icc i₀ A₀).card : ℝ) ≤ ((A₀ + 1 : ℕ) : ℝ) := by
      have := card_le_card (Finset.sdiff_subset (s := range (A₀ + 1)) (t := Icc i₀ A₀))
      rw [card_range] at this; exact_mod_cast this
    have g4 : ((A₀ + 1 : ℕ) : ℝ) ≤ 6 * v3L n ^ 2 := by push_cast; linarith only [hA5, hL2, hL4]
    have g5 : ((A₀ + 1 : ℕ) : ℝ) * ((A₀ + 1 : ℕ) : ℝ) ≤ 36 * v3L n ^ 4 := by
      refine (mul_le_mul g4 g4 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have g6 : (n : ℝ) * Real.exp (-(17 * v3L n)) ≤ (n : ℝ)⁻¹ := by
      conv_lhs => rw [hnexp]
      conv_rhs => rw [hnexp]
      rw [← Real.exp_add, ← Real.exp_neg, Real.exp_le_exp]; linarith only [hL]
    calc (l : ℝ) * ∑ i ∈ range (A₀ + 1) \ Icc i₀ A₀, ((A₀ + 1 : ℕ) : ℝ) * π i
        ≤ n * (((A₀ + 1 : ℕ) : ℝ) * (((A₀ + 1 : ℕ) : ℝ) * Real.exp (-(17 * v3L n)))) := by
          refine mul_le_mul hln (g2.trans (mul_le_mul_of_nonneg_right g3 (by positivity)))
            (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hπ0 i).le) (Nat.cast_nonneg _)
      _ = ((A₀ + 1 : ℕ) : ℝ) * ((A₀ + 1 : ℕ) : ℝ) * (n * Real.exp (-(17 * v3L n))) := by ring
      _ ≤ 36 * v3L n ^ 4 * (n : ℝ)⁻¹ := mul_le_mul g5 g6 (by positivity) (by positivity)
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one h.n0]
          have : v3L n ^ 4 ≤ v3L n ^ 12 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
          linarith only [this, hP2, pow_pos hL 12]
  -- rounding
  set Δ : ℝ := ((A₀ + 1 : ℕ) : ℝ) ^ 2 + 1 with hΔ
  have hA6 : ((A₀ + 1 : ℕ) : ℝ) ≤ 6 * v3L n ^ 2 := by push_cast; linarith only [hA5, hL2, hL4]
  have hΔL : Δ ≤ 37 * v3L n ^ 4 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA6 2
    have h2 : 1 ≤ v3L n ^ 4 := one_le_pow₀ (by linarith only [hL4])
    linarith only [h1, h2, hΔ, show (6 * v3L n ^ 2) ^ 2 = 36 * v3L n ^ 4 by ring]
  have hΔ1 : 1 ≤ Δ := le_add_of_nonneg_left (sq_nonneg _)
  have hcent : ∀ j : ℕ, |(j : ℝ) - s| ≤ 1 → Δ ^ 2 ≤ l * π j ∧ Δ + 1 ≤ l * π j := by
    intro j hj
    have h1 : 10 ^ 5 * v3L n ^ 9 ≤ l * π j := by
      have h2 := mul_le_mul hlP (hcen j hj) (by positivity) hl0.le
      rwa [show 10 ^ 5 * v3L n ^ 10 * (1 / v3L n) = 10 ^ 5 * v3L n ^ 9 by field_simp] at h2
    have h3 : Δ ^ 2 ≤ (37 * v3L n ^ 4) ^ 2 := pow_le_pow_left₀ (by linarith only [hΔ1]) hΔL 2
    have h4 : v3L n ^ 8 ≤ v3L n ^ 9 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
    have h5 : Δ ^ 2 ≤ l * π j / 2 := by
      linarith only [h1, h3, h4, pow_pos hL 9, show (37 * v3L n ^ 4) ^ 2 = 1369 * v3L n ^ 8 by ring]
    have h6 : 1 ≤ Δ ^ 2 := one_le_pow₀ hΔ1
    have h7 : Δ ≤ Δ ^ 2 := le_self_pow₀ hΔ1 (by norm_num)
    constructor <;> linarith only [h5, h6, h7]
  have hcs : |(c : ℝ) - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hc1, hc2]
  have hcs1 : |((c + 1 : ℕ) : ℝ) - s| ≤ 1 := by push_cast; rw [abs_le]; constructor <;> linarith only [hc1, hc2]
  obtain ⟨m, _, hm1, hm2, hm3, hm4, hm5⟩ := exists_v3_rounded_histogram (v := v) (l := l) (i_lo := i₀) (A₀ := A₀) (c₀ := c)
    (π := π) hic hcA.le (fun i _ => (hπ0 i).le) hπsum hπmean hl (Δ_band := Δ) (by linarith only [hsmall, hΔ])
    (hcent c hcs).2 (hcent (c + 1) hcs1).2
  obtain ⟨b, hbB, hbm⟩ := v3_exists_fibres (Icc i₀ A₀) m hm1
  have hcB : c ∈ Icc i₀ A₀ := mem_Icc.mpr ⟨hic, by omega⟩
  have hcB1 : c + 1 ∈ Icc i₀ A₀ := mem_Icc.mpr ⟨by omega, by omega⟩
  have hfs := fun f => v3_fibre_sum hbB hbm f
  have hx0 : ∀ j, 0 < (l : ℝ) * π j := fun j => mul_pos hl0 (hπ0 j)
  have hcount : ∀ j ∈ Icc i₀ A₀, (m j : ℝ) ≤ 2 * (l * π j) := by
    intro j hj
    by_cases h1 : j = c
    · subst h1; linarith only [(abs_le.mp hm4).2, (hcent _ hcs).2]
    by_cases h2 : j = c + 1
    · subst h2; linarith only [(abs_le.mp hm5).2, (hcent _ hcs1).2]
    rw [hm3 j hj h1 h2]
    linarith only [Nat.floor_le (hx0 j).le, hx0 j]
  have hmj0 : ∀ j ∉ Icc i₀ A₀, (univ.filter (fun i => b i = j)).card = 0 := fun j hj => by
    rw [card_eq_zero, filter_eq_empty_iff]; intro i _ h; exact hj (h ▸ hbB i)
  have hspan : ∀ j ∈ Icc i₀ A₀, |(j : ℝ) - s| ≤ 6 * v3L n := by
    intro j hj
    have h1 : (i₀ : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have h2 : (j : ℝ) ≤ A₀ := by exact_mod_cast (mem_Icc.mp hj).2
    rw [abs_le]; constructor <;> linarith only [h1, h2, hi1, hAu, hH2, hL4]
  have hBcard : ((Icc i₀ A₀).card : ℝ) ≤ 9 * v3L n := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast; linarith only [hi1, hAu, hH2, hL4]
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hfs (fun j => (j : ℝ))
    have h2 : ∑ j ∈ Icc i₀ A₀, (m j : ℝ) * (j : ℝ) = v := by
      rw [← hm2]; push_cast; exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h2] at h1; exact_mod_cast h1
  · intro i
    have h1 : (i₀ : ℝ) ≤ b i := by exact_mod_cast (mem_Icc.mp (hbB i)).1
    exact hi1.trans h1
  · intro i; exact (mem_Icc.mp (hbB i)).2
  · -- exponential moment
    rw [hfs (fun j => Real.exp (60 * v3q p * |(j : ℝ) - s|))]
    have h1 : ∀ j ∈ Icc i₀ A₀, (m j : ℝ) * Real.exp (60 * v3q p * |(j : ℝ) - s|) ≤
        m j + 2 * l * (60 * v3q p * Real.exp 1800) * (π j * |(j : ℝ) - s|) := by
      intro j hj
      have h2 : 60 * v3q p * |(j : ℝ) - s| ≤ 1800 := by
        have := mul_le_mul_of_nonneg_left (hspan j hj) (show 0 ≤ 60 * v3q p by positivity)
        linarith only [this, h.q5]
      have h3 : 0 ≤ 60 * v3q p * |(j : ℝ) - s| := by positivity
      have h4 : Real.exp (60 * v3q p * |(j : ℝ) - s|) ≤ 1 + 60 * v3q p * |(j : ℝ) - s| * Real.exp 1800 := by
        have h5 := Real.add_one_le_exp (-(60 * v3q p * |(j : ℝ) - s|))
        have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (60 * v3q p * |(j : ℝ) - s|)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h6
        have h7 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) h3
        linarith only [h6, h7]
      have h8 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (m j))
      have h9 := mul_le_mul_of_nonneg_right (hcount j hj) (show 0 ≤ 60 * v3q p * |(j : ℝ) - s| * Real.exp 1800 by positivity)
      linarith only [h8, h9]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have h2 : ∑ j ∈ Icc i₀ A₀, (m j : ℝ) = l := by exact_mod_cast hm1
    have h3 : ∑ j ∈ Icc i₀ A₀, π j * |(j : ℝ) - s| ≤ 2 * v3H p / (2 * (κ * v3H p)) + κ * v3H p / 2 := by
      refine (sum_le_sum_of_subset_of_nonneg (t := range (A₀ + 1)) (fun j hj =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)) (fun j _ _ => mul_nonneg (hπ0 j).le (abs_nonneg _))).trans ?_
      have h4 := v3_abs_moment (w := tiltedPMF A₀ (v3SaddleNu A₀ (v3q p) s) (v3q p)) (s := s) (K := κ * v3H p)
        (fun j _ => tiltedPMF_nonneg A₀ hν _ j) (tiltedPMF_sum_eq_one A₀ hν _) hmean hV2 (by positivity)
      refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) h4
      rw [hπeq j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    have h5 : v3q p * (2 * v3H p / (2 * (κ * v3H p)) + κ * v3H p / 2) ≤ κ := by
      have h6 : 2 * v3H p / (2 * (κ * v3H p)) = 1 / κ := by field_simp
      have h7 : v3q p * (1 / κ) ≤ κ / 2 := by
        rw [mul_one_div, div_le_iff₀ hκ0]
        have h8 : v3q p * (20 / κ ^ 2) ≤ 5 := (mul_le_mul_of_nonneg_left hLκ hq0.le).trans h.q5
        rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h8
        linarith only [h8, sq_nonneg κ, show κ / 2 * κ = κ ^ 2 / 2 by ring]
      rw [h6, mul_add]
      linarith only [h7, show v3q p * (κ * v3H p / 2) = κ / 2 * (v3q p * v3H p) by ring, show κ / 2 * (v3q p * v3H p) = κ / 2 by rw [hqH, mul_one]]
    have h6 : 60 * Real.exp 1800 * κ ≤ 1 / 8 := by
      rw [hκ, show 60 * Real.exp 1800 * (Real.exp (-1860) / 480) = Real.exp 1800 * Real.exp (-1860) / 8 by ring, ← Real.exp_add]
      have : Real.exp (1800 + -1860) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact div_le_div_of_nonneg_right this (by norm_num)
    rw [h2]
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * l * (60 * v3q p * Real.exp 1800) by positivity)
    have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * l * (60 * Real.exp 1800) by positivity)
    have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * (l : ℝ) by positivity)
    linarith only [h7, h8, h9, hl0]
  · -- upper tail
    rw [hfs (fun j => max ((j : ℝ) - s - ε₁ * v3H p) 0)]
    have hP : 1000 * v3L n ^ 11 * Real.exp (-(ε₁ ^ 2 / 10 * v3L n)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hP1
    have h1 : ∀ j ∈ Icc i₀ A₀, (m j : ℝ) * max ((j : ℝ) - s - ε₁ * v3H p) 0 ≤
        36 * v3L n * l * Real.exp (-(ε₁ ^ 2 / 10 * v3L n)) := by
      intro j hj
      by_cases h2 : (j : ℝ) - s - ε₁ * v3H p ≤ 0
      · rw [max_eq_right h2, mul_zero]; positivity
      push Not at h2
      rw [max_eq_left h2.le]
      have h3 := hspan j hj
      have h4 := (hcount j hj).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hup j (h3.trans (by linarith only [hL]))) hl0.le) (by norm_num : (0 : ℝ) ≤ 2))
      have h5 : ε₁ ^ 2 / 10 * v3L n ≤ v3q p / 2 * ((j : ℝ) - s) ^ 2 := by
        have h6 : (ε₁ * v3H p) ^ 2 ≤ ((j : ℝ) - s) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [h2]) 2
        have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ v3q p / 2 by positivity)
        have h8 : v3q p / 2 * (ε₁ * v3H p) ^ 2 = ε₁ ^ 2 / 2 * v3H p := by
          linear_combination (ε₁ ^ 2 / 2 * v3H p) * hqH
        have h9 := mul_le_mul_of_nonneg_left hH5 (show 0 ≤ ε₁ ^ 2 / 10 by positivity)
        linarith only [h7, h8, h9]
      have h6 : Real.exp (1 - v3q p / 2 * ((j : ℝ) - s) ^ 2) ≤ 3 * Real.exp (-(ε₁ ^ 2 / 10 * v3L n)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        exact mul_le_mul (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_le_exp.mpr (by linarith only [h5]))
          (Real.exp_pos _).le (by norm_num)
      have h7 : (j : ℝ) - s - ε₁ * v3H p ≤ 6 * v3L n := by
        have := le_abs_self ((j : ℝ) - s)
        have h8 : 0 < ε₁ * v3H p := by positivity
        linarith only [this, h3, h8]
      refine (mul_le_mul (h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hl0.le)
        (by norm_num : (0 : ℝ) ≤ 2))) h7 h2.le (by positivity)).trans_eq (by ring)
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hBcard (show 0 ≤ 36 * v3L n * l * Real.exp (-(ε₁ ^ 2 / 10 * v3L n)) * v3L n ^ 8 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hP hl0.le
    have h4 : v3L n ^ 10 ≤ v3L n ^ 11 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (l : ℝ) * Real.exp (-(ε₁ ^ 2 / 10 * v3L n)) by positivity)
    have h6 : 0 ≤ (l : ℝ) * Real.exp (-(ε₁ ^ 2 / 10 * v3L n)) * v3L n ^ 11 := by positivity
    linarith only [h2, h3, h5, h6]
  · -- top multiplicity
    have h1 : A₀ ∈ Icc i₀ A₀ := mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [hbm A₀ h1, hm3 A₀ h1 (by omega) (by omega)]
    exact Nat.floor_le (hx0 A₀).le
  · intro j _
    by_cases hj : j ∈ Icc i₀ A₀
    · rw [hbm j hj]; exact hcount j hj
    · rw [hmj0 j hj, Nat.cast_zero]; linarith only [hx0 j]
  · -- entropy
    have hent := v3_rounding_entropy (B := Icc i₀ A₀) (m := m) (x := fun j => l * π j) (l := l) (c := c) (L := v3L n)
      (Δ := Δ) hl (fun j _ => hx0 j) hm1 (Real.log_le_log hl0 hln) (by linarith only [hL4]) hcB hcB1
      (fun j hj h1 h2 => by
        rw [hm3 j hj h1 h2]; exact ⟨Nat.floor_le (hx0 j).le, (Nat.lt_floor_add_one _).le⟩)
      hm4 hm5 (hcent c hcs).1 (hcent (c + 1) hcs1).1
      (by
        have g1 : ∑ j ∈ Icc i₀ A₀, π j + ∑ j ∈ range (A₀ + 1) \ Icc i₀ A₀, π j = 1 := by
          rw [← hπsum, add_comm]
          exact sum_sdiff (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))
        have g2 : (l : ℝ) * ∑ j ∈ range (A₀ + 1) \ Icc i₀ A₀, π j ≤ 1 := by
          refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hl0.le) hsmall
          exact le_mul_of_one_le_left (hπ0 j).le (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) A₀])
        rw [← mul_sum]
        linarith only [congrArg ((l : ℝ) * ·) g1, g2])
    have hstab := card_profileStabilizer_eq_prod_factorial b (Icc i₀ A₀) hbB m hbm
    have hstabl : Real.log ((profileStabilizer b).card : ℝ) = ∑ j ∈ Icc i₀ A₀, Real.log ((m j).factorial : ℝ) := by
      rw [hstab]; push_cast
      exact Real.log_prod (fun j _ => (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')
    have hZ := tiltedZ_pos A₀ hν (v3q p)
    set ν := v3SaddleNu A₀ (v3q p) s
    have hlπ : ∀ j, Real.log (π j) = (j : ℝ) * Real.log ν - Real.log (j.factorial : ℝ) - v3q p * (j.choose 2 : ℝ) -
        Real.log (tiltedZ A₀ ν (v3q p)) := fun j => by
      change Real.log (tiltedWeight ν (v3q p) j / tiltedZ A₀ ν (v3q p)) = _
      rw [Real.log_div (tiltedWeight_pos hν _ j).ne' hZ.ne', log_tiltedWeight hν]
    have hcanc : ∀ j, (l : ℝ) * π j / l = π j := fun j => mul_div_cancel_left₀ _ hl0.ne'
    have hmain : ∑ j ∈ Icc i₀ A₀, (m j : ℝ) * Real.log (l * π j / l) = v * Real.log ν -
        ∑ i, Real.log ((b i).factorial : ℝ) - v3q p * ((∑ i, (b i).choose 2 : ℕ) : ℝ) -
        l * Real.log (tiltedZ A₀ ν (v3q p)) := by
      have g1 := hfs (fun j => (j : ℝ))
      have g2 := hfs (fun j => Real.log (j.factorial : ℝ))
      have g3 := hfs (fun j => (j.choose 2 : ℝ))
      have g4 : ∑ j ∈ Icc i₀ A₀, (m j : ℝ) * (j : ℝ) = v := by
        rw [← hm2]; push_cast; exact sum_congr rfl fun j _ => mul_comm _ _
      have g5 : ∑ j ∈ Icc i₀ A₀, (m j : ℝ) = l := by exact_mod_cast hm1
      simp_rw [hcanc]
      push_cast
      rw [g2, g3, ← g4, ← g5, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [hlπ j]; ring
    rw [sum_sub_distrib, hmain] at hent
    have hdef : v3SInt A₀ (v3q p) v l = Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ) +
        (l * Real.log (tiltedZ A₀ ν (v3q p)) - v * Real.log ν) := rfl
    rw [hdef, hstabl]
    have hE := mul_le_mul_of_nonneg_right hBcard (show 0 ≤ v3L n + 1 by linarith only [hL])
    linarith only [hent, hE, hL2, hL4]

end ChiGnpE2E
