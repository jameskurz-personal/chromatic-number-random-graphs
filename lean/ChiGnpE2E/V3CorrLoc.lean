module

public import ChiGnpE2E.V3CorrMain
public import ChiGnpE2E.V3CorrCentre
public import ChiGnpE2E.V3CorrIncr
import Mathlib.Tactic

/-!
# The Matching Sum near the Centre (`V3CorrLoc`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For `k = ⌊z_n + d⌋` with `|d| ≤ n / (2 L^{10})` the mean of `𝔉_k` is `d D` up to `O(D (1 + |d|/L))`
(`RG.mean_at`), and the scale `A` at `k` agrees with the scale at `⌊z_n⌋` up to a factor
`1 + O(1/L)` (`RG.AA_at`). These are the two facts that turn limit laws for `𝔉_k` into limit laws for `χ`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Events for `F` and for one `k` -/

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem lower_event_F (S : SZ n k p) :
    gnpProb n p (fun G => v3L n ^ 12 ≤ F n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞))
      ≤ 5 * Real.exp (-(1 / 1000) * v3L n) := by
  have hL := S.L_pos
  have h1 := gnpProb_mono (n := n) S.hp0.le S.hp1.le
    (E₁ := fun G => v3L n ^ 12 ≤ F n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞))
    (E₂ := fun G => (v3L n ^ 12 - 1 ≤ Phi n k p G ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞)) ∨
      1 ≤ F n k p G - Phi n k p G) (fun G hG => by
        by_cases h : v3L n ^ 12 - 1 ≤ Phi n k p G
        · exact Or.inl ⟨h, hG.2⟩
        · right; push Not at h; linarith [hG.1])
  have h2 := h1.trans (gnpProb_union_le S.hp0.le S.hp1.le _ _)
  have h3 := S.exist_event
  have h4 := S.cut_event
  have h5 : Real.exp (-v3L n) ≤ Real.exp (-(1 / 1000) * v3L n) := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem upper_event_F (S : SZ n k p) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ F n k p G < -v3L n ^ 12)
      ≤ 3 / Real.log (v3L n) :=
  (gnpProb_mono S.hp0.le S.hp1.le fun G h => ⟨h.1, (S.F_bridge G).1.trans_lt h.2⟩).trans
    S.upper_event_plus

/-- `P(χ ≤ k)` from above. -/
theorem chi_prob_le (S : SZ n k p) :
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ 1 - gnpProb n p (fun G => F n k p G < -v3L n ^ 12) + 3 / Real.log (v3L n) := by
  have h := prob_le_of_event S.hp0.le S.hp1.le
    (A := fun G => G.chromaticNumber ≤ (k : ℕ∞)) (B := fun G => ¬ F n k p G < -v3L n ^ 12)
    (ε := 3 / Real.log (v3L n))
    ((gnpProb_mono S.hp0.le S.hp1.le fun G h => ⟨h.1, not_not.mp h.2⟩).trans S.upper_event_F)
  rwa [gnpProb_compl] at h

/-- `P(χ ≤ k)` from below. -/
theorem chi_prob_ge (S : SZ n k p) :
    1 - gnpProb n p (fun G => F n k p G < v3L n ^ 12) - 5 * Real.exp (-(1 / 1000) * v3L n)
      ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) := by
  have h := prob_le_of_event S.hp0.le S.hp1.le
    (A := fun G => ¬ F n k p G < v3L n ^ 12) (B := fun G => G.chromaticNumber ≤ (k : ℕ∞))
    (ε := 5 * Real.exp (-(1 / 1000) * v3L n))
    ((gnpProb_mono S.hp0.le S.hp1.le fun G h => ⟨not_lt.mp h.1, h.2⟩).trans S.lower_event_F)
  rw [gnpProb_compl] at h
  linarith

/-! ### Part 2: The scale `A` at two values of `k` -/

theorem log_scale {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) :
    Real.log (1 + Real.exp δ * ρ) ≤ Real.exp δ * Real.log (1 + ρ) := by
  have h1 := one_add_mul_self_le_rpow_one_add (s := ρ) (by linarith) (Real.one_le_exp hδ)
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_rpow (by linarith)] at h2

theorem AA_lip {k' : ℕ} (S : SZ n k p) (S' : SZ n k' p) {δ : ℝ}
    (h : |Real.log k' - Real.log k| + 24 * |(n : ℝ) / k' - (n : ℝ) / k| ≤ δ) :
    AA n k' p ≤ Real.exp δ * AA n k p := by
  have hδ : 0 ≤ δ := le_trans (by positivity) h
  have hs := S.s_bounds
  have hs' := S'.s_bounds
  have hlay : ∀ u ∈ sz n p, lay n k' p u ≤ Real.exp δ ^ 2 * lay n k p u := by
    intro u hu
    have hloc := S.sz_loc hu
    have hu' : |(u : ℝ) - v3S0 n p| ≤ 2 * v3H p + 2 := by
      have := S.hH
      rw [abs_le]; constructor <;> linarith
    have hπ : |Real.log (v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k') u)
        - Real.log (v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u)| ≤ 24 * |(n : ℝ) / k' - (n : ℝ) / k| := by
      rcases le_total ((n : ℝ) / k) ((n : ℝ) / k') with hle | hle
      · have := S.pi_lip (u := u) (by linarith) hle (by linarith) hu'
        rwa [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) / k' - (n : ℝ) / k)]
      · have := S.pi_lip (u := u) (by linarith) hle (by linarith) hu'
        rwa [abs_sub_comm, abs_sub_comm ((n : ℝ) / k'), abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) / k - (n : ℝ) / k')]
    have hd := S.dem_pos u
    have hd' := S'.dem_pos u
    have hdem : dem n k' p u ≤ Real.exp δ * dem n k p u := by
      rw [← Real.log_le_log_iff hd' (by positivity), Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp]
      unfold dem
      rw [Real.log_mul S'.k_pos.ne' (pi_pos _ _ _ _).ne', Real.log_mul S.k_pos.ne' (pi_pos _ _ _ _).ne']
      linarith [le_abs_self (Real.log k' - Real.log k), le_abs_self (Real.log (v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k') u)
        - Real.log (v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u))]
    have hmu := v3Mu_nonneg n u S.hp1.le
    have hρ : rho n k p u = dem n k p u / v3Mu n p u := rfl
    have hρ' : rho n k' p u = dem n k' p u / v3Mu n p u := rfl
    have hρ0 : 0 ≤ rho n k p u := by rw [hρ]; positivity
    have hρ0' : 0 ≤ rho n k' p u := by rw [hρ']; positivity
    have h1 : Real.log (1 + rho n k' p u) ≤ Real.exp δ * Real.log (1 + rho n k p u) := by
      refine le_trans (Real.log_le_log (by linarith) ?_) (log_scale hρ0 hδ)
      rw [hρ, hρ', mul_div_assoc']
      gcongr
    unfold lay
    calc _ ≤ v3Mu n p u * (Real.exp δ * Real.log (1 + rho n k p u)) ^ 2 := by
          gcongr; exact Real.log_nonneg (by linarith)
      _ = _ := by ring
  have hA := S.AA_pos
  have hsq : AA n k' p ^ 2 ≤ (Real.exp δ * AA n k p) ^ 2 := by
    rw [mul_pow, S.AA_sq, S'.AA_sq, mul_add]
    exact add_le_add (hlay _ (by simp [sz])) (hlay _ (by simp [sz]))
  exact le_of_sq_le_sq hsq (by positivity)

/-- `A ≤ 9 √n`. -/
theorem AA_le (S : SZ n k p) : AA n k p ≤ 9 * Real.sqrt n := by
  have hlay : ∀ u ∈ sz n p, lay n k p u ≤ 40 * n := by
    intro u hu
    have hmu := v3Mu_nonneg n u S.hp1.le
    have hd := S.dem_pos u
    have h1 := (S.dem_T hu).2
    have h2 := S.T_ge.2
    refine le_trans ?_ (h1.trans (by linarith))
    unfold lay
    have hρ : rho n k p u = dem n k p u / v3Mu n p u := rfl
    rcases hmu.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hd.le
    · have h3 : 0 < rho n k p u := by rw [hρ]; positivity
      calc _ ≤ v3Mu n p u * rho n k p u := by gcongr; exact (sq_log_one_add_lt h3).le
        _ = _ := by rw [hρ]; field_simp
  have hn := S.n_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [S.AA_sq, mul_pow, Real.sq_sqrt hn.le]
  linarith [hlay _ (by simp [sz] : v3ACut n p ∈ sz n p), hlay _ (by simp [sz] : v3ACut n p - 1 ∈ sz n p)]

theorem D_bounds (S : SZ n k p) : 1 ≤ v3D n p ∧ v3D n p ≤ v3L n ^ 6 := by
  have hs := S.s0_big
  have hsH := S.s0_bigH
  have hH := S.hH
  have hH0 := S.H_pos
  rw [S.D_eq]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · have h1 : v3S0 n p ≤ v3L n ^ 3 := by
      have := S.a_le_cube; have := S.aCut_loc.1; linarith
    rw [div_le_iff₀ (by positivity)]
    calc v3S0 n p ^ 2 ≤ (v3L n ^ 3) ^ 2 := by gcongr
      _ = v3L n ^ 6 * 1 := by ring
      _ ≤ _ := by have := S.L_pos; gcongr; linarith

/-- The mean over several steps. -/
theorem mean_steps {a b : ℕ} (hab : a ≤ b) (h : ∀ k, a ≤ k → k ≤ b → SZ n k p) :
    |gnpExp n p (F n b p) - gnpExp n p (F n a p) - ((b : ℝ) - a) * v3D n p|
      ≤ ((b : ℝ) - a) * (11 / v3L n * v3D n p) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h1 := ih fun k h1 h2 => h k h1 (by omega)
    have h2 := ((h b hb (by omega)).mean_slope (h (b + 1) (by omega) le_rfl)).1
    push_cast
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SZ

/-! ### Part 3: Near the centre -/

namespace RG

variable {K : ℝ} {n : ℕ} {p : ℝ}

/-- Integers within `n / L^{10}` of a point of the band. -/
theorem sz_near (R : RG K n p) {z : ℝ} (hz : 0 < z)
    (hb : |(n : ℝ) / z - v3S0 n p| ≤ K * Real.log (v3L n) / v3L n) {k : ℕ}
    (hk : |(k : ℝ) - z| ≤ n / v3L n ^ 10) :
    SZ n k p ∧ |(n : ℝ) / k - (n : ℝ) / z| ≤ 1 / v3L n ^ 2 ∧ |Real.log k - Real.log z| ≤ 1 / v3L n ^ 2 := by
  have hL := R.hL
  have hL0 : 0 < v3L n := by linarith
  have hn := R.n_pos
  obtain ⟨s1, s2⟩ := R.s0
  have hbl := R.band_le
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  set x := (n : ℝ) / z with hx
  have hx0 : 1 ≤ x := by linarith
  have hx1 : x ≤ 3 * v3L n ^ 2 := by nlinarith
  have hnx : (n : ℝ) = x * z := by rw [hx]; field_simp
  -- `|k - z| ≤ 3 z / L^8`
  have h1 : |(k : ℝ) - z| ≤ z * (3 / v3L n ^ 8) := by
    refine hk.trans ?_
    rw [div_le_iff₀ (by positivity), hnx]
    have : z * (3 / v3L n ^ 8) * v3L n ^ 10 = 3 * v3L n ^ 2 * z := by field_simp
    rw [this]; gcongr
  have hL2 : 0 < v3L n ^ 2 := by positivity
  have hL6 : 100 ≤ v3L n ^ 4 := by
    calc (100 : ℝ) ≤ v3L n := by linarith
      _ = v3L n ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 3 / v3L n ^ 8 ≤ 1 / 30 / v3L n ^ 4 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : v3L n ^ 8 = v3L n ^ 4 * v3L n ^ 4 := by ring
    rw [this]; nlinarith [pow_pos hL0 4]
  have h3 : 1 / 30 / v3L n ^ 4 ≤ 1 / 3000 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨c1, c2⟩ := abs_le.mp h1
  have h4 : z * (3 / v3L n ^ 8) ≤ z * (1 / 3000) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) hz.le
  have hk0 : z / 2 ≤ k := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have h5 : z / k ≤ 2 := by rw [div_le_iff₀ hkpos]; linarith
  have h6 : |(k : ℝ) - z| / k ≤ 1 / 10 / v3L n ^ 4 := by
    calc |(k : ℝ) - z| / k ≤ z * (3 / v3L n ^ 8) / k := by gcongr
      _ = z / k * (3 / v3L n ^ 8) := by ring
      _ ≤ 2 * (1 / 30 / v3L n ^ 4) := by gcongr
      _ ≤ _ := by
        have : 0 < 1 / v3L n ^ 4 := by positivity
        have e1 : 1 / 30 / v3L n ^ 4 = 1 / 30 * (1 / v3L n ^ 4) := by ring
        have e2 : 1 / 10 / v3L n ^ 4 = 1 / 10 * (1 / v3L n ^ 4) := by ring
        rw [e1, e2]; linarith
  have g1 : |(n : ℝ) / k - x| ≤ 1 / v3L n ^ 2 := by
    have e : (n : ℝ) / k - x = x * ((z - k) / k) := by rw [hx]; field_simp
    rw [e, abs_mul, abs_of_pos (by linarith : 0 < x), abs_div, abs_of_pos hkpos, abs_sub_comm]
    calc x * (|(k : ℝ) - z| / k) ≤ 3 * v3L n ^ 2 * (1 / 10 / v3L n ^ 4) := by gcongr
      _ = 3 / 10 / v3L n ^ 2 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  have g2 : |Real.log k - Real.log z| ≤ 1 / v3L n ^ 2 := by
    have h7 : 1 / 10 / v3L n ^ 4 ≤ 1 / 2 / v3L n ^ 2 := by
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : v3L n ^ 4 = v3L n ^ 2 * v3L n ^ 2 := by ring
      have h8 : 1 ≤ v3L n ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    have h9 : 1 / 2 / v3L n ^ 2 ≤ 1 / v3L n ^ 2 := by gcongr; norm_num
    have u1 := Real.log_le_sub_one_of_pos (div_pos hkpos hz)
    have u2 := Real.log_le_sub_one_of_pos (div_pos hz hkpos)
    rw [Real.log_div hkpos.ne' hz.ne'] at u1
    rw [Real.log_div hz.ne' hkpos.ne'] at u2
    have e1 : (k : ℝ) / z - 1 = (k - z) / z := by field_simp
    have e2 : z / (k : ℝ) - 1 = (z - k) / k := by field_simp
    rw [e1] at u1; rw [e2] at u2
    have v1 : ((k : ℝ) - z) / z ≤ 1 / v3L n ^ 2 := by
      calc ((k : ℝ) - z) / z ≤ 3 / v3L n ^ 8 := by rw [div_le_iff₀ hz]; linarith
        _ ≤ 1 / 10 / v3L n ^ 4 := h2.trans (by gcongr; norm_num)
        _ ≤ _ := h7.trans h9
    have v2 : (z - (k : ℝ)) / k ≤ 1 / v3L n ^ 2 := by
      calc (z - (k : ℝ)) / k ≤ |(k : ℝ) - z| / k := by
            gcongr; rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ _ := h6.trans (h7.trans h9)
    rw [abs_le]; constructor <;> linarith
  refine ⟨⟨R.hp0, R.hp1, R.hH, R.hpow, ?_, ?_⟩, g1, g2⟩
  · exact_mod_cast hkpos
  · have h7 := abs_sub_le ((n : ℝ) / k) x (v3S0 n p)
    have h8 : 1 / v3L n ^ 2 ≤ 1 / v3L n := by
      refine one_div_le_one_div_of_le hL0 ?_
      nlinarith
    linarith [R.hK]

/-- The integer below the centre. -/
noncomputable def k0 (n : ℕ) (p : ℝ) : ℕ := ⌊center 3000 n p⌋₊

/-- The scale `σ_n = A / D` at the centre. -/
noncomputable def sig (n : ℕ) (p : ℝ) : ℝ := SZ.AA n (k0 n p) p / v3D n p

theorem two_le_room (R : RG K n p) : 8 ≤ (n : ℝ) / v3L n ^ 10 := by
  have hL := R.hL
  have hL0 : 0 < v3L n := by linarith
  rw [le_div_iff₀ (by positivity), ← R.exp_L]
  have h1 := Real.pow_div_factorial_le_exp (v3L n) hL0.le 11
  have h2 : (Nat.factorial 11 : ℝ) ≤ 10 ^ 8 := by norm_num [Nat.factorial]
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by positivity)]
  calc 8 * v3L n ^ 10 * (Nat.factorial 11 : ℝ) ≤ 8 * v3L n ^ 10 * 10 ^ 8 := by gcongr
    _ = v3L n ^ 10 * (8 * 10 ^ 8) := by ring
    _ ≤ v3L n ^ 10 * v3L n := by gcongr; linarith
    _ = _ := by ring

theorem sz_k0 (R : RG 3000 n p) : SZ n (k0 n p) p := by
  obtain ⟨c1, c2, -⟩ := R.center_spec le_rfl
  have h1 := Nat.floor_le c1.le
  have h2 := Nat.lt_floor_add_one (center 3000 n p)
  exact (R.sz_next c1 c2 (k := k0 n p) (by unfold k0; linarith) (by unfold k0; linarith)).2

/-- Facts at `k = ⌊z + d⌋`. -/
theorem at_shift (R : RG 3000 n p) {d : ℝ} (hd : |d| ≤ n / v3L n ^ 10 / 2) :
    SZ n ⌊center 3000 n p + d⌋₊ p ∧
      |gnpExp n p (F n ⌊center 3000 n p + d⌋₊ p) - d * v3D n p|
        ≤ v3D n p * (1 + 11 / v3L n * (|d| + 4)) ∧
      SZ.AA n ⌊center 3000 n p + d⌋₊ p ≤ Real.exp (60 / v3L n) * SZ.AA n (k0 n p) p ∧
      SZ.AA n (k0 n p) p ≤ Real.exp (60 / v3L n) * SZ.AA n ⌊center 3000 n p + d⌋₊ p := by
  obtain ⟨c1, c2, c3, -⟩ := R.center_spec le_rfl
  have hroom := R.two_le_room
  have hL := R.hL
  have hL0 : 0 < v3L n := by linarith
  have hn := R.n_pos
  set z := center 3000 n p
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  -- `z` is larger than the shift
  have hzr : (n : ℝ) / v3L n ^ 10 ≤ z := by
    obtain ⟨s1, s2⟩ := R.s0
    have hbl := R.band_le
    have h1 := (abs_le.mp c2).2
    have h2 : (n : ℝ) / z ≤ v3L n ^ 10 := by
      calc (n : ℝ) / z ≤ 3 * v3L n ^ 2 := by nlinarith
        _ ≤ v3L n ^ 8 * v3L n ^ 2 := by
            gcongr
            calc (3 : ℝ) ≤ v3L n := by linarith
              _ = v3L n ^ 1 := (pow_one _).symm
              _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ = _ := by ring
    rw [div_le_iff₀ c1] at h2
    rw [div_le_iff₀ (by positivity)]; linarith
  have hzd : 0 ≤ z + d := by linarith
  have f1 := Nat.floor_le hzd
  have f2 := Nat.lt_floor_add_one (z + d)
  have g1 := Nat.floor_le c1.le
  have g2 := Nat.lt_floor_add_one z
  set k := ⌊z + d⌋₊
  have hk0 : k0 n p = ⌊z⌋₊ := rfl
  rw [hk0]
  set m := ⌊z⌋₊
  have near : ∀ i : ℕ, min (k : ℝ) m ≤ i → (i : ℝ) ≤ max (k : ℝ) m + 1 → |(i : ℝ) - z| ≤ n / v3L n ^ 10 := by
    intro i h1 h2
    have h3 : min (k : ℝ) m ≥ z - |d| - 1 := by
      refine le_min ?_ ?_ <;> linarith [neg_abs_le d, abs_nonneg d]
    have h4 : max (k : ℝ) m ≤ z + |d| := by
      refine max_le ?_ ?_ <;> linarith [le_abs_self d, abs_nonneg d]
    rw [abs_le]; constructor <;> linarith
  have hsz : ∀ i : ℕ, min (k : ℝ) m ≤ i → (i : ℝ) ≤ max (k : ℝ) m + 1 → SZ n i p := fun i h1 h2 =>
    (R.sz_near c1 c2 (near i h1 h2)).1
  have hbig : max (k : ℝ) m ≤ max (k : ℝ) m + 1 := by linarith
  have Sk := R.sz_near c1 c2 (near k (min_le_left _ _) ((le_max_left _ _).trans hbig))
  have Sm := R.sz_near c1 c2 (near m (min_le_right _ _) ((le_max_right _ _).trans hbig))
  have hD := Sm.1.D_bounds.1
  have hD0 : 0 < v3D n p := by linarith
  set f : ℕ → ℝ := fun i => gnpExp n p (F n i p) with hf
  -- the value at `m`
  have hm : |f m + (z - m) * v3D n p| ≤ 11 / v3L n * v3D n p := by
    have S1 := hsz (m + 1) (by push_cast; linarith [min_le_right (k : ℝ) m])
      (by push_cast; linarith [le_max_right (k : ℝ) m])
    have h1 := (Sm.1.mean_slope S1).1
    have h2 : f m + (z - m) * (f (m + 1) - f m) = 0 := c3
    have h3 : f m + (z - m) * v3D n p = -((z - m) * (f (m + 1) - f m - v3D n p)) := by linarith
    rw [h3, abs_neg, abs_mul]
    have h4 : |z - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 * (11 / v3L n * v3D n p) := by gcongr
      _ = _ := one_mul _
  have hstep : |f k - f m - ((k : ℝ) - m) * v3D n p| ≤ |(k : ℝ) - m| * (11 / v3L n * v3D n p) := by
    rcases le_total m k with h | h
    · have hR : (m : ℝ) ≤ k := by exact_mod_cast h
      have := SZ.mean_steps h fun i h1 h2 => hsz i
        ((min_le_right _ _).trans (by exact_mod_cast h1))
        (le_trans (by exact_mod_cast h2) ((le_max_left _ _).trans hbig))
      rwa [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - m)]
    · have hR : (k : ℝ) ≤ m := by exact_mod_cast h
      have := SZ.mean_steps h fun i h1 h2 => hsz i
        ((min_le_left _ _).trans (by exact_mod_cast h1))
        (le_trans (by exact_mod_cast h2) ((le_max_right _ _).trans hbig))
      rw [abs_sub_comm (k : ℝ), abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - k)]
      have e : f k - f m - ((k : ℝ) - m) * v3D n p = -(f m - f k - ((m : ℝ) - k) * v3D n p) := by ring
      rw [e, abs_neg]; exact this
  have hkm : |(k : ℝ) - m| ≤ |d| + 2 := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le d, le_abs_self d]
  have hq : 0 < 11 / v3L n * v3D n p := by positivity
  have hscale : ∀ {i i' : ℕ}, SZ n i p ∧ |(n : ℝ) / i - (n : ℝ) / z| ≤ 1 / v3L n ^ 2 ∧
      |Real.log i - Real.log z| ≤ 1 / v3L n ^ 2 → SZ n i' p ∧ |(n : ℝ) / i' - (n : ℝ) / z| ≤ 1 / v3L n ^ 2 ∧
      |Real.log i' - Real.log z| ≤ 1 / v3L n ^ 2 →
      SZ.AA n i' p ≤ Real.exp (60 / v3L n) * SZ.AA n i p := by
    rintro i i' ⟨S1, a1, a2⟩ ⟨S2, b1, b2⟩
    refine S1.AA_lip S2 ?_
    have t1 := abs_sub_le (Real.log i') (Real.log z) (Real.log i)
    have t2 := abs_sub_le ((n : ℝ) / i') ((n : ℝ) / z) ((n : ℝ) / i)
    rw [abs_sub_comm (Real.log z)] at t1
    rw [abs_sub_comm ((n : ℝ) / z)] at t2
    have h8 : 1 / v3L n ^ 2 ≤ 1 / v3L n := by
      refine one_div_le_one_div_of_le hL0 ?_
      nlinarith
    have h9 : 60 / v3L n = 60 * (1 / v3L n) := by ring
    have h10 : 0 < 1 / v3L n := by positivity
    rw [h9]; linarith
  refine ⟨Sk.1, ?_, hscale Sm Sk, hscale Sk Sm⟩
  have e : f k - d * v3D n p = (f k - f m - ((k : ℝ) - m) * v3D n p) + (f m + (z - m) * v3D n p)
      + ((k : ℝ) - (z + d)) * v3D n p := by ring
  change |f k - d * v3D n p| ≤ _
  rw [e]
  have h1 : |((k : ℝ) - (z + d)) * v3D n p| ≤ v3D n p := by
    rw [abs_mul, abs_of_pos hD0]
    refine mul_le_of_le_one_left hD0.le ?_
    rw [abs_le]; constructor <;> linarith
  have h2 : |(k : ℝ) - m| * (11 / v3L n * v3D n p) ≤ (|d| + 2) * (11 / v3L n * v3D n p) := by gcongr
  have h3 := abs_add_le (f k - f m - ((k : ℝ) - m) * v3D n p + (f m + (z - m) * v3D n p))
    (((k : ℝ) - (z + d)) * v3D n p)
  have h4 := abs_add_le (f k - f m - ((k : ℝ) - m) * v3D n p) (f m + (z - m) * v3D n p)
  have e2 : v3D n p * (1 + 11 / v3L n * (|d| + 4))
      = v3D n p + (|d| + 2) * (11 / v3L n * v3D n p) + 2 * (11 / v3L n * v3D n p) := by ring
  rw [e2]; linarith

theorem sig_facts (R : RG 3000 n p) :
    0 < v3D n p ∧ SZ.AA n (k0 n p) p = sig n p * v3D n p ∧ 0 < sig n p ∧ sig n p ≤ 9 * Real.sqrt n ∧
      Real.exp (24 / 100 * v3L n) / v3L n ^ 6 ≤ sig n p := by
  have S := R.sz_k0
  have hD := S.D_bounds
  have hA := S.AA_pos
  have hD0 : 0 < v3D n p := by linarith
  refine ⟨hD0, by unfold sig; field_simp, div_pos hA hD0, ?_, ?_⟩
  · unfold sig
    refine (div_le_self hA.le hD.1).trans S.AA_le
  · unfold sig
    exact div_le_div₀ hA.le S.AA_ge hD0 hD.2

end RG

end ChiGnpE2E.Corr
