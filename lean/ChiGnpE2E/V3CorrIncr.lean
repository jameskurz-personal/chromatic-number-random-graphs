module

public import ChiGnpE2E.V3CorrEntropy
import Mathlib.Tactic

/-!
# Increments of the Matching Sum and Linearisation (`V3CorrIncr`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The increment of `log Z` when a label `W` of size `u` is added is `log(1 + ρ_u y_W)`. This file proves

* `pi_lip`, `insert_sharp`: the insertion factor is `ρ_u / Q_u` up to `e^{± 160 / H³}`, so (144) holds
  with ratio `1 + o(1)` when `H → ∞`;
* `lin_var`: the variance of `log Z - ∑_u log(1 + ρ_u) N_u` is at most
  `∑_u log²(1 + ρ_u) ∑_{|W| = u} p_u E[(y_W - 1)²]`, by (185) and (189);
* `quench_tail`: large matchings have exponentially small quenched weight.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Variance along the tilt -/

/-- The saddle law has variance at least `H / 10`. -/
theorem GaussReg.var_ge {H s R : ℝ} {d : ℕ} (h : GaussReg H s R d) :
    H / 10 ≤ finVariance d (tiltedPMF d (v3SaddleNu d (1 / H) s) (1 / H)) := by
  have hH := h.hH
  have hH0 : 0 < H := by linarith
  have hsd : s < (d : ℝ) := by linarith [h.hlo]
  have hd : 1 ≤ d := by exact_mod_cast (h.hs.trans hsd)
  obtain ⟨hν, hmean⟩ := v3SaddleNu_spec hd (1 / H) h.hs hsd
  obtain ⟨β, B⟩ := h.sadB
  set π := tiltedPMF d (v3SaddleNu d (1 / H) s) (1 / H) with hπ
  have hπsum : ∑ i ∈ Finset.range (d + 1), π i = 1 := tiltedPMF_sum_eq_one d hν _
  have hπ0 : ∀ i, 0 ≤ π i := fun i => tiltedPMF_nonneg d hν _ i
  have hrH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hrH2 := Real.mul_self_sqrt hH0.le
  set S := (Finset.range (d + 1)).filter (fun i : ℕ => |(i : ℝ) - s| < Real.sqrt H / 2) with hS
  have hpt : ∀ i ∈ S, π i ≤ 41 / 100 / Real.sqrt H := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have h1 : π i = v3PiExtrap d (1 / H) s i := by simp [hπ, tiltedPMF, hid, v3PiExtrap]
    rw [h1]
    refine (B.piHi i).trans ?_
    obtain ⟨hx1, hx2⟩ := expb_bounds hH B.hβ
    have h2 : gw H β ((i : ℝ) - s) ≤ 1 + 9 / (10 ^ 4 * H) := by
      rw [gw_square hH0]
      refine le_trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_) hx2
      refine Real.exp_le_one_iff.mpr ?_
      rw [neg_div]; exact neg_nonpos.mpr (by positivity)
    have h3 : 9 / (10 ^ 4 * H) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h4 : 25 / 10 * Real.sqrt H ≤ Real.sqrt (2 * Real.pi * H) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hH0.le]
      nlinarith [Real.pi_gt_d4]
    unfold gd
    calc 1002 / 1000 * (gw H β ((i : ℝ) - s) / Real.sqrt (2 * Real.pi * H))
        ≤ 1002 / 1000 * ((1 + 1 / 1000) / (25 / 10 * Real.sqrt H)) := by
          gcongr; linarith
      _ ≤ _ := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hrH]
          nlinarith
  have hcard : (S.card : ℝ) ≤ Real.sqrt H + 1 := by
    set lo := ⌈s - Real.sqrt H / 2⌉ with hlo
    set hi := ⌊s + Real.sqrt H / 2⌋ with hhi
    have h1 : S.card ≤ (Finset.Icc lo hi).card := by
      refine Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ fun i _ j _ hij => by simpa using hij
      intro i hiS
      have h2 := abs_lt.mp (Finset.mem_filter.mp hiS).2
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩) <;>
        push_cast <;> linarith
    rw [Int.card_Icc] at h1
    have h2 : (lo : ℝ) ≥ s - Real.sqrt H / 2 := Int.le_ceil _
    have h3 : (hi : ℝ) ≤ s + Real.sqrt H / 2 := Int.floor_le _
    have h4 : (((hi + 1 - lo).toNat : ℤ) : ℝ) ≤ Real.sqrt H + 1 := by
      rcases le_total 0 (hi + 1 - lo) with h5 | h5
      · rw [Int.toNat_of_nonneg h5]; push_cast; linarith
      · rw [Int.toNat_of_nonpos h5]; push_cast; linarith
    have h5 : (S.card : ℝ) ≤ (((hi + 1 - lo).toNat : ℤ) : ℝ) := by exact_mod_cast h1
    linarith
  have hSm : ∑ i ∈ S, π i ≤ 60 / 100 := by
    calc _ ≤ ∑ _i ∈ S, 41 / 100 / Real.sqrt H := Finset.sum_le_sum hpt
      _ = S.card * (41 / 100 / Real.sqrt H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt H + 1) * (41 / 100 / Real.sqrt H) := by gcongr
      _ ≤ _ := by
          rw [mul_div_assoc', div_le_iff₀ hrH]
          have : 244 / 100 ≤ Real.sqrt H := Real.le_sqrt_of_sq_le (by norm_num; linarith)
          linarith
  unfold finVariance
  rw [hmean]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1))
    (fun i : ℕ => |(i : ℝ) - s| < Real.sqrt H / 2) π
  rw [hπsum] at hsplit
  calc H / 10 ≤ H / 4 * (1 - 60 / 100) := by linarith
    _ ≤ H / 4 * ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| < Real.sqrt H / 2), π i := by
        gcongr; linarith
    _ = ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| < Real.sqrt H / 2), H / 4 * π i := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| < Real.sqrt H / 2),
          ((i : ℝ) - s) ^ 2 * π i := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hπ0 i)
        have h1 := not_lt.mp (Finset.mem_filter.mp hi).2
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [sq_abs] at h2
        nlinarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => mul_nonneg (sq_nonneg _) (hπ0 i)

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- `log π_u` is Lipschitz in the mean, with constant `24`. -/
theorem pi_lip (S : SZ n k p) {s₁ s₂ : ℝ} {u : ℕ} (h1 : v3S0 n p - 1 / 50 ≤ s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ v3S0 n p + 1 / 10 ^ 30) (hu : |(u : ℝ) - v3S0 n p| ≤ 2 * v3H p + 2) :
    |Real.log (v3PiExtrap (cap n p) (v3q p) s₂ u) - Real.log (v3PiExtrap (cap n p) (v3q p) s₁ u)|
      ≤ 24 * (s₂ - s₁) := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hsb := S.s0_big
  have hd := S.cap_pos
  have hcap := S.cap_cast
  have hloc := S.aCut_loc.1
  have hs1 : 0 < s₁ := by linarith
  have hs1d : s₁ < (cap n p : ℝ) := by rw [hcap]; linarith
  have hs2d : s₂ < (cap n p : ℝ) := by rw [hcap]; linarith
  obtain ⟨n1, m1⟩ := v3SaddleNu_spec hd (v3q p) hs1 hs1d
  obtain ⟨n2, m2⟩ := v3SaddleNu_spec hd (v3q p) (hs1.trans_le h12) hs2d
  set ν₁ := v3SaddleNu (cap n p) (v3q p) s₁
  set ν₂ := v3SaddleNu (cap n p) (v3q p) s₂
  set t₁ := Real.log ν₁
  set t₂ := Real.log ν₂
  set μ : ℝ → ℝ := fun t => finMean (cap n p) (tiltedPMF (cap n p) (Real.exp t) (v3q p)) with hμ
  have e1 : μ t₁ = s₁ := by simp only [hμ, t₁, Real.exp_log n1, m1]
  have e2 : μ t₂ = s₂ := by simp only [hμ, t₂, Real.exp_log n2, m2]
  have hder := hasDerivAt_finMean_tiltedPMF_exp (cap n p) (v3q p)
  have hmono : StrictMono μ := strictMono_of_deriv_pos fun t => by
    rw [(hder t).deriv]; exact finVariance_tiltedPMF_pos hd (Real.exp_pos t) _
  have ht : t₁ ≤ t₂ := hmono.le_iff_le.mp (by rw [e1, e2]; exact h12)
  -- the variance at every intermediate tilt
  have hvar : ∀ t ∈ Set.Icc t₁ t₂, v3H p / 10
      ≤ finVariance (cap n p) (tiltedPMF (cap n p) (Real.exp t) (v3q p)) := by
    intro t htt
    have a1 : s₁ ≤ μ t := e1 ▸ hmono.monotone htt.1
    have a2 : μ t ≤ s₂ := e2 ▸ hmono.monotone htt.2
    have G := S.gaussReg (s' := μ t) (h := cap n p) (h1.trans a1) (a2.trans h2)
      (by unfold cap; omega) (by unfold cap; omega)
    have h3 := G.var_ge
    rw [← S.q_eq] at h3
    obtain ⟨n3, m3⟩ := v3SaddleNu_spec hd (v3q p) (hs1.trans_le a1) (a2.trans_lt hs2d)
    have h4 : v3SaddleNu (cap n p) (v3q p) (μ t) = Real.exp t := by
      refine (strictMonoOn_finMean_tiltedPMF hd (v3q p)).injOn n3 (Real.exp_pos t) ?_
      simp only [m3]; rfl
    rw [h4] at h3; exact h3
  have hdt : v3H p / 10 * (t₂ - t₁) ≤ s₂ - s₁ := by
    rw [← e1, ← e2]
    exact Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t₁ t₂)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
      (fun t htt => by rw [(hder t).deriv]; exact hvar t (interior_subset htt))
      t₁ (Set.left_mem_Icc.mpr ht) t₂ (Set.right_mem_Icc.mpr ht) ht
  have l1 := tilted_legendre_min hd (v3q p) (v := s₁) (l := 1) one_pos n1 n2 (by rw [div_one]; exact m1)
  have l2 := tilted_legendre_min hd (v3q p) (v := s₂) (l := 1) one_pos n2 n1 (by rw [div_one]; exact m2)
  have hZ1 := tiltedZ_pos (cap n p) n1 (v3q p)
  have hZ2 := tiltedZ_pos (cap n p) n2 (v3q p)
  have hπ : ∀ ν : ℝ, 0 < ν → Real.log (tiltedWeight ν (v3q p) u / tiltedZ (cap n p) ν (v3q p))
      = u * Real.log ν - Real.log (u.factorial : ℝ) + -v3q p * ((u.choose 2 : ℕ) : ℝ)
        - Real.log (tiltedZ (cap n p) ν (v3q p)) := by
    intro ν hν
    have hz := tiltedZ_pos (cap n p) hν (v3q p)
    rw [Real.log_div (tiltedWeight_pos hν _ _).ne' hz.ne']
    unfold tiltedWeight
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
  unfold v3PiExtrap
  rw [hπ ν₂ n2, hπ ν₁ n1]
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have hdt0 : 0 ≤ t₂ - t₁ := by linarith
  have hfin : (2 * v3H p + 203 / 100) * (t₂ - t₁) ≤ 24 * (s₂ - s₁) := by
    have : (2 * v3H p + 203 / 100) * (t₂ - t₁) ≤ 24 * (v3H p / 10 * (t₂ - t₁)) := by
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · have : -(2 * v3H p + 203 / 100) * (t₂ - t₁) ≤ ((u : ℝ) - s₂) * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_right (by linarith) hdt0
    linarith
  · have : ((u : ℝ) - s₁) * (t₂ - t₁) ≤ (2 * v3H p + 203 / 100) * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_right (by linarith) hdt0
    linarith

/-- The relative error in the insertion estimate. -/
noncomputable def epsH (p : ℝ) : ℝ := 160 / v3H p ^ 3

theorem shift_sharp (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p))) :
    (n : ℝ) / k - ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ) ≤ 6 / v3H p ^ 3 ∧
    Real.log k - Real.log ((k - M.card : ℕ) : ℝ) ≤ 2 / v3H p ^ 3 ∧
    Real.log ((k - M.card : ℕ) : ℝ) ≤ Real.log k := by
  have F := S.mfacts hM
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hfr := S.frac_labels hMc
  have hk := S.k_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hjge := F.jge
  have htle := F.tle
  obtain ⟨hs1, hs2⟩ := S.s_bounds
  set t : ℝ := (M.card : ℝ) with ht
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have ej : ((k - M.card : ℕ) : ℝ) = k - t := by rw [Nat.cast_sub (by omega)]
  have ev : ((n - (matchingVerts M).card : ℕ) : ℝ) = n - ((matchingVerts M).card : ℝ) := by
    rw [Nat.cast_sub F.vle]
  have hV : ((matchingVerts M).card : ℝ) ≤ t * (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4) := by
    rw [card_verts hMd, ht]; push_cast
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun W hW => (S.label_loc (hMΛ hW)).2
  rw [ej] at hjge
  have hj0 : 0 < (k : ℝ) - t := by linarith
  have hH3 : 0 < v3H p ^ 3 := by positivity
  have htH : t * v3H p * v3H p ^ 3 ≤ 10001 / 10000 * k := by
    have : t * v3H p * v3H p ^ 3 = t * v3H p ^ 4 := by ring
    rw [this]; exact hfr
  refine ⟨?_, ?_, ?_⟩
  · rw [ej, ev, div_sub_div _ _ hk.ne' hj0.ne', div_le_div_iff₀ (by positivity) hH3]
    have h1 : (n : ℝ) * (k - t) - k * (n - ((matchingVerts M).card : ℝ))
        = k * ((matchingVerts M).card : ℝ) - n * t := by ring
    have h2 : (n : ℝ) = (n : ℝ) / k * k := by field_simp
    have h3 : k * ((matchingVerts M).card : ℝ) - n * t ≤ k * (t * (3 * v3H p)) := by
      have h4 : k * ((matchingVerts M).card : ℝ) ≤ k * (t * (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4)) := by
        gcongr
      have h5 : (v3S0 n p - 1 / 10 ^ 30) * k * t ≤ n * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht0
        rw [← le_div_iff₀ hk]; exact hs1
      have h6 : k * (t * (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4)) - (v3S0 n p - 1 / 10 ^ 30) * k * t
          ≤ k * (t * (3 * v3H p)) := by
        have : k * (t * (v3S0 n p + 2 * v3H p + 1 + 1 / 10 ^ 4)) - (v3S0 n p - 1 / 10 ^ 30) * k * t
          = (k * t) * (2 * v3H p + 1 + 1 / 10 ^ 4 + 1 / 10 ^ 30) := by ring
        rw [this, show k * (t * (3 * v3H p)) = (k * t) * (3 * v3H p) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    rw [h1]
    calc _ ≤ k * (t * (3 * v3H p)) * v3H p ^ 3 := mul_le_mul_of_nonneg_right h3 hH3.le
      _ = 3 * k * (t * v3H p * v3H p ^ 3) := by ring
      _ ≤ 3 * k * (10001 / 10000 * k) := by gcongr
      _ ≤ 6 * (k * (k - t)) := by nlinarith
  · rw [ej, ← Real.log_div hk.ne' hj0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have h1 : (k : ℝ) / (k - t) - 1 = t / (k - t) := by field_simp; ring
    rw [h1, div_le_div_iff₀ hj0 hH3]
    have h2 : t * v3H p ^ 3 * 6 ≤ t * v3H p * v3H p ^ 3 := by
      have : 0 ≤ t * v3H p ^ 3 := by positivity
      nlinarith
    linarith
  · rw [ej]; exact Real.log_le_log hj0 (by linarith)

/-- **(144) with ratio `1 + O(H⁻³)`.** -/
theorem insert_sharp (S : SZ n k p) {M : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)))
    (hW : W ∈ labels n (v3ACut n p)) (hdis : ∀ U ∈ M, Disjoint U W) (hc : M.card + 1 ≤ mStar n p) :
    Real.exp (-epsH p) * rho n k p W.card * wt n k p M
        ≤ Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M) ∧
    Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M)
        ≤ Real.exp (epsH p) * rho n k p W.card * wt n k p M := by
  obtain ⟨hlo, hup⟩ := S.insert_exact hM hW hdis
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hM0 : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) :=
    mem_matchingsIn_iff.mpr ⟨hMΛ, hMd, hMc.trans (Nat.le_succ _)⟩
  have hM1 : insert W M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff]
    refine ⟨Finset.insert_subset hW hMΛ, ?_, (Finset.card_insert_le _ _).trans (by omega)⟩
    rw [Finset.coe_insert]
    exact hMd.insert fun U hU _ => (hdis U hU).symm
  have F0 := S.mfacts hM0
  have F1 := S.mfacts hM1
  obtain ⟨a1, a2, a3⟩ := S.shift_sharp hM0
  obtain ⟨b1, -, -⟩ := S.shift_sharp hM1
  obtain ⟨hs1, hs2⟩ := S.s_bounds
  have hun : W.card ≤ n := (card_le_of_mem_labels hW).trans S.aCut_loc.2.2.2
  have hmun := S.mu_pos hun
  have hd := S.label_dist hW
  have hk := S.k_pos
  have hwM := wt_pos n k p M
  have hH0 := S.H_pos
  have r1 := S.pi_lip (u := W.card) (by linarith [F0.lo]) F0.hi hs2 hd
  have r2 := S.pi_lip (u := W.card) (by linarith [F1.lo]) F1.hi hs2 hd
  have hj0 : 0 < ((k - M.card : ℕ) : ℝ) := by have := F0.jge; linarith
  have p0 := pi_pos (cap n p) (v3q p) ((n : ℝ) / k) W.card
  have p1 := pi_pos (cap n p) (v3q p)
    (((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ)) W.card
  have p2 := pi_pos (cap n p) (v3q p)
    (((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) / ((k - (insert W M).card : ℕ) : ℝ)) W.card
  obtain ⟨r1a, r1b⟩ := abs_le.mp r1
  obtain ⟨r2a, r2b⟩ := abs_le.mp r2
  have e : epsH p = 144 / v3H p ^ 3 + 16 / v3H p ^ 3 := by unfold epsH; ring
  have e6 : 24 * (6 / v3H p ^ 3) = 144 / v3H p ^ 3 := by ring
  have h2 : 2 / v3H p ^ 3 ≤ 16 / v3H p ^ 3 := by gcongr; norm_num
  have h0 : 0 ≤ 16 / v3H p ^ 3 := by positivity
  have hmain : ∀ {x y ε : ℝ}, 0 < x → 0 < y → Real.log x ≤ ε + Real.log y → x ≤ Real.exp ε * y := by
    intro x y ε hx hy h
    calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (ε + Real.log y) := Real.exp_le_exp.mpr h
      _ = _ := by rw [Real.exp_add, Real.exp_log hy]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hwM.le) hlo
    unfold rho rhoCap
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hmun.le
    have h3 := hmain (x := (k : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) W.card)
      (y := ((k - M.card : ℕ) : ℝ) * v3PiExtrap (cap n p) (v3q p)
        (((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) / ((k - (insert W M).card : ℕ) : ℝ)) W.card)
      (ε := epsH p) (by positivity) (by positivity)
      (by rw [Real.log_mul hk.ne' p0.ne', Real.log_mul hj0.ne' p2.ne', e]; linarith)
    calc _ ≤ Real.exp (-epsH p) * (Real.exp (epsH p) * _) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · refine le_trans hup (mul_le_mul_of_nonneg_right ?_ hwM.le)
    unfold rho rhoCap
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hmun.le
    exact hmain (by positivity) (by positivity)
      (by rw [Real.log_mul hk.ne' p0.ne', Real.log_mul hj0.ne' p1.ne', e]; linarith)

end SZ

end ChiGnpE2E.Corr
