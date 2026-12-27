module

public import ChiGnpE2E.V3CorrSlope
public import ChiGnpE2E.V3CorrTransfer
public import ChiGnpE2E.V3CorrScale
import Mathlib.Tactic

/-!
# The Bridge between Empty and Nonempty Classes (`V3CorrPlus`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The saddle `v3SInt` of v3 allows classes of size `0`. The paper's potential `S(v, j)` in Section 13
uses only the sizes `1, …, a - 3`. Here `SPlus` is the paper's potential and `Fp` is the paper's
matching sum `𝔉_k`. The two potentials satisfy `0 ≤ S₀ - S₊ ≤ j / Z₊(τ₊)` (`bridge_gen`), and in the
corridor `Z₊(τ₊) ≥ e^{2L}`, so `0 ≤ 𝔉_k^{(0)} - 𝔉_k ≤ e^{-L}` for every graph (`SZ.F_bridge`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: The saddle over sizes `1, …, A` -/

/-- `Z₊(ν) = ∑_{1 ≤ i ≤ A} ν^i e^{-q C(i,2)} / i!`. -/
noncomputable def tiltedZp (A : ℕ) (ν q : ℝ) : ℝ := ∑ i ∈ Finset.Icc 1 A, tiltedWeight ν q i

/-- The first moment of the weights over sizes `1, …, A`. -/
noncomputable def tiltedMp (A : ℕ) (ν q : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 A, (i : ℝ) * tiltedWeight ν q i

theorem range_succ_eq (A : ℕ) : Finset.range (A + 1) = insert 0 (Finset.Icc 1 A) := by
  ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

theorem tiltedWeight_zero (ν q : ℝ) : tiltedWeight ν q 0 = 1 := by simp [tiltedWeight]

theorem tiltedWeight_one (ν q : ℝ) : tiltedWeight ν q 1 = ν := by simp [tiltedWeight]

theorem tiltedZ_eq_plus (A : ℕ) (ν q : ℝ) : tiltedZ A ν q = 1 + tiltedZp A ν q := by
  unfold tiltedZ tiltedZp
  rw [range_succ_eq, Finset.sum_insert (by simp), tiltedWeight_zero]

theorem finMean_eq_plus (A : ℕ) {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    finMean A (tiltedPMF A ν q) * tiltedZ A ν q = tiltedMp A ν q := by
  have hZ := tiltedZ_pos A hν q
  unfold finMean tiltedMp
  rw [range_succ_eq, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i ≤ A := (Finset.mem_Icc.mp hi).2
  unfold tiltedPMF
  rw [ite_eq_left this]; field_simp

theorem tiltedZp_pos {A : ℕ} (hA : 1 ≤ A) {ν : ℝ} (hν : 0 < ν) (q : ℝ) : 0 < tiltedZp A ν q :=
  Finset.sum_pos (fun i _ => tiltedWeight_pos hν q i) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hA⟩⟩

/-- The saddle equation over sizes `1, …, A` has a solution for every mean in `(1, A)`. -/
theorem exists_plusNu {A : ℕ} (q : ℝ) {s : ℝ} (h1 : 1 < s) (h2 : s < (A : ℝ)) :
    ∃ ν : ℝ, 0 < ν ∧ tiltedMp A ν q = s * tiltedZp A ν q := by
  have hA : 1 ≤ A := by
    have : (1 : ℝ) < A := h1.trans h2
    exact_mod_cast this.le
  obtain ⟨ν₁, hν₁, hm⟩ := exists_tiltedMean_eq hA q (by linarith : 0 < s) h2
  set g : ℝ → ℝ := fun ν => tiltedMp A ν q - s * tiltedZp A ν q with hg
  have hcont : Continuous g := by
    simp only [hg]; unfold tiltedMp tiltedZp tiltedWeight; fun_prop
  have hg1 : 0 ≤ g ν₁ := by
    simp only [hg]
    rw [← finMean_eq_plus A hν₁ q, hm, tiltedZ_eq_plus]
    linarith
  set C := tiltedMp A 1 q with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (tiltedWeight_pos one_pos q i).le
  set ν₂ := min 1 ((s - 1) / (C + 1)) with hν₂
  have hν₂0 : 0 < ν₂ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hν₂1 : ν₂ ≤ 1 := min_le_left _ _
  have hν₂C : ν₂ * C ≤ s - 1 := by
    have h3 : ν₂ ≤ (s - 1) / (C + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith
  have hg2 : g ν₂ ≤ 0 := by
    have h3 : g ν₂ = ∑ i ∈ Finset.Icc 1 A, ((i : ℝ) - s) * tiltedWeight ν₂ q i := by
      simp only [hg]; unfold tiltedMp tiltedZp
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : ∀ i ∈ Finset.Icc 1 A, ((i : ℝ) - s) * tiltedWeight ν₂ q i
        ≤ (if i = 1 then (1 - s) * ν₂ else 0) + ν₂ ^ 2 * ((i : ℝ) * tiltedWeight 1 q i) := by
      intro i hi
      have hw := tiltedWeight_pos hν₂0 q i
      have hw1 := tiltedWeight_pos one_pos q i
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      by_cases h : i = 1
      · subst h
        rw [ite_eq_left rfl, tiltedWeight_one, tiltedWeight_one, Nat.cast_one]
        nlinarith [sq_nonneg ν₂]
      · rw [ite_eq_right h, zero_add]
        have h5 : tiltedWeight ν₂ q i ≤ ν₂ ^ 2 * tiltedWeight 1 q i := by
          unfold tiltedWeight
          have h6 : ν₂ ^ i ≤ ν₂ ^ 2 :=
            pow_le_pow_of_le_one hν₂0.le hν₂1 (by have := (Finset.mem_Icc.mp hi).1; omega)
          rw [one_pow]
          calc _ ≤ ν₂ ^ 2 / (i.factorial : ℝ) * Real.exp (-q * ((i.choose 2 : ℕ) : ℝ)) := by gcongr
            _ = _ := by ring
        calc _ ≤ (i : ℝ) * tiltedWeight ν₂ q i := by nlinarith
          _ ≤ (i : ℝ) * (ν₂ ^ 2 * tiltedWeight 1 q i) := by gcongr
          _ = _ := by ring
    rw [h3]
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hA⟩),
      ← Finset.mul_sum]
    change (1 - s) * ν₂ + ν₂ ^ 2 * C ≤ 0
    nlinarith
  obtain ⟨ν, hν, h0⟩ := intermediate_value_uIcc (a := ν₂) (b := ν₁) hcont.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨hg2, hg1⟩))
  refine ⟨ν, ?_, by simp only [hg] at h0; linarith⟩
  have := hν.1
  exact (lt_min hν₂0 hν₁).trans_le this

/-- The saddle over sizes `1, …, A` for the mean `s`. -/
noncomputable def plusNu (A : ℕ) (q s : ℝ) : ℝ :=
  if h : 1 < s ∧ s < (A : ℝ) then (exists_plusNu q h.1 h.2).choose else 1

theorem plusNu_spec {A : ℕ} (q : ℝ) {s : ℝ} (h1 : 1 < s) (h2 : s < (A : ℝ)) :
    0 < plusNu A q s ∧ tiltedMp A (plusNu A q s) q = s * tiltedZp A (plusNu A q s) q := by
  have h : 1 < s ∧ s < (A : ℝ) := ⟨h1, h2⟩
  unfold plusNu
  rw [dite_eq_left h]
  exact (exists_plusNu q h1 h2).choose_spec

/-- **The potential of the paper**: `S₊(v, j) = log(v!/j!) + j log Z₊(τ₊) - v log τ₊`, with nonempty
classes only. -/
noncomputable def SPlus (A : ℕ) (q : ℝ) (v l : ℕ) : ℝ :=
  Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ)
    + ((l : ℝ) * Real.log (tiltedZp A (plusNu A q ((v : ℝ) / l)) q)
      - (v : ℝ) * Real.log (plusNu A q ((v : ℝ) / l)))

/-- The saddle is the minimum over all tilts, so `SPlus` does not depend on the choice of the
solution of the saddle equation. -/
theorem plus_min {A : ℕ} (hA : 1 ≤ A) (q : ℝ) {v l ν₀ ν : ℝ} (hl : 0 < l) (h0 : 0 < ν₀) (hν : 0 < ν)
    (hm : tiltedMp A ν₀ q = v / l * tiltedZp A ν₀ q) :
    l * Real.log (tiltedZp A ν₀ q) - v * Real.log ν₀ ≤ l * Real.log (tiltedZp A ν q) - v * Real.log ν := by
  set s := v / l with hs
  set t := Real.log ν - Real.log ν₀ with ht
  have hZ0 := tiltedZp_pos hA h0 q
  have hZ := tiltedZp_pos hA hν q
  have hνt : ν = ν₀ * Real.exp t := by
    rw [ht, Real.exp_sub, Real.exp_log hν, Real.exp_log h0]; field_simp
  have h1 : Real.exp (s * t) * tiltedZp A ν₀ q ≤ tiltedZp A ν q := by
    have h2 : ∀ i ∈ Finset.Icc 1 A, Real.exp (s * t) * (tiltedWeight ν₀ q i
        + t * ((i : ℝ) * tiltedWeight ν₀ q i - s * tiltedWeight ν₀ q i)) ≤ tiltedWeight ν q i := by
      intro i _
      have hw := tiltedWeight_pos h0 q i
      have h3 : tiltedWeight ν q i = Real.exp (i * t) * tiltedWeight ν₀ q i := by
        unfold tiltedWeight
        rw [hνt, mul_pow, ← Real.exp_natCast_mul]; ring
      have h4 : Real.exp (i * t) = Real.exp (s * t) * Real.exp ((i - s) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 := Real.add_one_le_exp (((i : ℝ) - s) * t)
      rw [h3, h4]
      calc _ = Real.exp (s * t) * ((((i : ℝ) - s) * t + 1) * tiltedWeight ν₀ q i) := by ring
        _ ≤ Real.exp (s * t) * (Real.exp ((i - s) * t) * tiltedWeight ν₀ q i) := by gcongr
        _ = _ := by ring
    have h3 := Finset.sum_le_sum h2
    refine le_trans (le_of_eq ?_) h3
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    change _ = Real.exp (s * t) * (tiltedZp A ν₀ q + t * (tiltedMp A ν₀ q - s * tiltedZp A ν₀ q))
    rw [hm]; ring
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ0) h1
  rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hl.le
  have h4 : l * (s * t) = v * t := by rw [hs]; field_simp
  have h5 : l * (s * t + Real.log (tiltedZp A ν₀ q)) = v * t + l * Real.log (tiltedZp A ν₀ q) := by
    rw [mul_add, h4]
  rw [h5, ht] at h3
  linarith

/-- **The bridge** `0 ≤ S₀(v, j) - S₊(v, j) ≤ j / Z₊(τ₊)`. -/
theorem bridge_gen {A v l : ℕ} (q : ℝ) (hl : 0 < l) (h1 : 1 < (v : ℝ) / l) (h2 : (v : ℝ) / l < A) :
    SPlus A q v l ≤ v3SInt A q v l ∧
      v3SInt A q v l ≤ SPlus A q v l + l / tiltedZp A (plusNu A q ((v : ℝ) / l)) q := by
  have hA : 1 ≤ A := by
    have : (1 : ℝ) < A := h1.trans h2
    exact_mod_cast this.le
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨p1, p2⟩ := plusNu_spec q h1 h2
  obtain ⟨z1, z2⟩ := v3SaddleNu_spec hA q (by linarith : 0 < (v : ℝ) / l) h2
  set νp := plusNu A q ((v : ℝ) / l)
  set ν0 := v3SaddleNu A q ((v : ℝ) / l) with hν0
  have hZp := tiltedZp_pos hA p1 q
  have hZ0 := tiltedZp_pos hA z1 q
  have m1 := plus_min hA q (v := (v : ℝ)) hl' p1 z1 p2
  have m2 := tilted_legendre_min hA q (v := (v : ℝ)) hl' z1 p1 z2
  have m3 : Real.log (tiltedZp A ν0 q) ≤ Real.log (tiltedZ A ν0 q) :=
    Real.log_le_log hZ0 (by rw [tiltedZ_eq_plus]; linarith)
  have m4 : Real.log (tiltedZ A νp q) ≤ Real.log (tiltedZp A νp q) + 1 / tiltedZp A νp q := by
    rw [tiltedZ_eq_plus]
    have e : 1 + tiltedZp A νp q = tiltedZp A νp q * (1 + 1 / tiltedZp A νp q) := by field_simp; ring
    rw [e, Real.log_mul hZp.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / tiltedZp A νp q by positivity)
    linarith
  have m5 := mul_le_mul_of_nonneg_left m3 hl'.le
  have m6 := mul_le_mul_of_nonneg_left m4 hl'.le
  rw [mul_add, mul_one_div] at m6
  unfold SPlus v3SInt v3Legendre
  simp only
  constructor <;> linarith

/-! ### Part 2: The corridor -/

/-- The weight `w_M` of the paper. -/
noncomputable def wtp (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) : ℝ :=
  Real.exp (SPlus (cap n p) (v3q p) (n - (matchingVerts M).card) (k - M.card))

/-- **`𝔉_k(G)` of the paper** (nonempty classes, cutoff `m_*`). -/
noncomputable def Fp (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (flZ (mStar n p) (wtp n k p) (avail n p G))

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- `Z₊(τ₊) ≥ e^{2L}` at every mean that occurs. -/
theorem Zp_big (S : SZ n k p) {s : ℝ} (h1 : v3S0 n p - 12 / 1000 ≤ s) (h2 : s ≤ v3S0 n p + 1 / 10 ^ 30)
    (hc : s < (cap n p : ℝ)) :
    Real.exp (2 * v3L n) ≤ tiltedZp (cap n p) (plusNu (cap n p) (v3q p) s) (v3q p) := by
  have hsb := S.s0_big
  have hs1 : 1 < s := by linarith
  have hH := S.hH
  have hq : 0 < v3q p := by rw [S.q_eq]; have := S.H_pos; positivity
  have hq6 : v3q p ≤ 1 / 6 := by
    rw [S.q_eq]; exact one_div_le_one_div_of_le (by norm_num) hH
  obtain ⟨p1, p2⟩ := plusNu_spec (v3q p) hs1 hc
  have hA := S.cap_pos
  set A := cap n p
  set q := v3q p
  set ν := plusNu A q s
  have hZ := tiltedZp_pos hA p1 q
  have hw1 : ν ≤ tiltedZp A ν q := by
    have := Finset.single_le_sum (f := tiltedWeight ν q) (fun i _ => (tiltedWeight_pos p1 q i).le)
      (Finset.mem_Icc.mpr ⟨le_rfl, hA⟩)
    rwa [tiltedWeight_one] at this
  -- `s Z₊ ≤ ν (1 + Z₊)`
  have hM : tiltedMp A ν q ≤ ν * (1 + tiltedZp A ν q) := by
    have h3 : ∀ i ∈ Finset.Icc 1 A, (i : ℝ) * tiltedWeight ν q i ≤ ν * tiltedWeight ν q (i - 1) := by
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
      rw [Nat.add_sub_cancel]
      have h4 : ((j + 1 : ℕ) : ℝ) * tiltedWeight ν q (j + 1)
          = ν * (ν ^ j / (j.factorial : ℝ) * Real.exp (-q * (((j + 1).choose 2 : ℕ) : ℝ))) := by
        unfold tiltedWeight
        rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
      rw [h4]
      refine mul_le_mul_of_nonneg_left ?_ p1.le
      unfold tiltedWeight
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h5 : ((j.choose 2 : ℕ) : ℝ) ≤ (((j + 1).choose 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (Nat.le_succ j)
      nlinarith
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum, ← tiltedZ_eq_plus]
    refine mul_le_mul_of_nonneg_left ?_ p1.le
    have h6 : ∑ i ∈ Finset.Icc 1 A, tiltedWeight ν q (i - 1) = ∑ j ∈ Finset.range A, tiltedWeight ν q j := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range]
      rw [show Finset.Icc 1 A = Finset.Ico 1 (A + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range]
      simp
    rw [h6]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ A))
      fun i _ _ => (tiltedWeight_pos p1 q i).le
  have hνs : s / 2 ≤ ν := by
    by_contra h
    push Not at h
    rw [p2] at hM
    nlinarith
  -- the weight of size `4`
  have hA4 : 4 ≤ A := by
    have : (4 : ℝ) < A := by linarith
    exact_mod_cast this.le
  have hw4 : s ^ 4 / 1152 ≤ tiltedZp A ν q := by
    refine le_trans ?_ (Finset.single_le_sum (f := tiltedWeight ν q)
      (fun i _ => (tiltedWeight_pos p1 q i).le) (Finset.mem_Icc.mpr ⟨by norm_num, hA4⟩))
    unfold tiltedWeight
    have h3 : Real.exp (-1) ≤ Real.exp (-q * ((Nat.choose 4 2 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show Nat.choose 4 2 = 6 by decide]; push_cast; linarith
    have h4 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have h5 : (s / 2) ^ 4 ≤ ν ^ 4 := pow_le_pow_left₀ (by linarith) hνs 4
    rw [show Nat.factorial 4 = 24 by decide]
    calc s ^ 4 / 1152 = (s / 2) ^ 4 / ((24 : ℕ) : ℝ) * (1 / 3) := by push_cast; ring
      _ ≤ _ := by gcongr; exact h4.trans h3
  -- the mean with size `0` allowed
  have hZ0 := tiltedZ_pos A p1 q
  set s' := finMean A (tiltedPMF A ν q) with hs'
  have hs'eq : s' * (1 + tiltedZp A ν q) = s * tiltedZp A ν q := by
    rw [← tiltedZ_eq_plus, hs', finMean_eq_plus A p1 q, p2]
  have hs'le : s' ≤ s := by
    by_contra h; push Not at h; nlinarith
  have hs'ge : s - 1 / 1000 ≤ s' := by
    have h3 : s ^ 3 ≥ 1152000 := by
      have : (1000 : ℝ) ≤ s := by linarith
      nlinarith [pow_le_pow_left₀ (by norm_num) this 3]
    have h4 : 1000 * s ≤ tiltedZp A ν q := by
      refine le_trans ?_ hw4
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    by_contra h; push Not at h
    nlinarith
  have hsad : v3SaddleNu A q s' = ν := by
    obtain ⟨n1, n2⟩ := v3SaddleNu_spec hA q (by linarith : 0 < s') (hs'le.trans_lt hc)
    exact (strictMonoOn_finMean_tiltedPMF hA q).injOn n1 p1 n2
  have hlog := (abs_le.mp (S.logZ_near (s' := s') (by linarith) (by linarith))).1
  change -(6 * v3S0 n p) ≤ Real.log (tiltedZ A (v3SaddleNu A q s') q) - v3D n p at hlog
  rw [hsad] at hlog
  have hL := S.hL
  have hD : 10 * v3S0 n p ≤ v3D n p := by
    rw [S.D_eq, le_div_iff₀ (by have := S.H_pos; positivity)]
    have := S.s0_bigH
    nlinarith
  have hsL : v3L n ≤ v3S0 n p := by have := S.s0_ge; nlinarith
  have h9 : 4 * v3L n ≤ Real.log (tiltedZ A ν q) := by linarith
  have h10 := (Real.le_log_iff_exp_le hZ0).mp h9
  rw [tiltedZ_eq_plus] at h10
  have h11 : 2 ≤ Real.exp (2 * v3L n) := by linarith [Real.add_one_le_exp (2 * v3L n)]
  have h12 : Real.exp (4 * v3L n) = Real.exp (2 * v3L n) * Real.exp (2 * v3L n) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith

/-- **The bridge for the potentials of a matching**: with `v = n - |V(M)|` and `j = k - |M|`,
`0 ≤ S₀(v, j) - S₊(v, j) ≤ j / Z₊(τ₊) ≤ e^{-L}`. -/
theorem S_bridge (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) :
    let v := n - (matchingVerts M).card
    let j := k - M.card
    let Zp := tiltedZp (cap n p) (plusNu (cap n p) (v3q p) ((v : ℝ) / j)) (v3q p)
    0 ≤ v3SInt (cap n p) (v3q p) v j - SPlus (cap n p) (v3q p) v j ∧
      v3SInt (cap n p) (v3q p) v j - SPlus (cap n p) (v3q p) v j ≤ j / Zp ∧
      j / Zp ≤ Real.exp (-v3L n) := by
  intro v j Zp
  have hM' : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hM ⊢; exact ⟨hM.1, hM.2.1, by omega⟩
  have Fa := S.mfacts hM'
  have hsb := S.s0_big
  have hs := S.s_bounds
  have hc := S.mean_lt_cap Fa.hi
  have hj : 0 < k - M.card := by have := Fa.tle; omega
  have hb := bridge_gen (A := cap n p) (v3q p) hj (v := n - (matchingVerts M).card)
    (by linarith [Fa.lo]) hc
  have hZ := S.Zp_big (s := ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ))
    (by linarith [Fa.lo, hs.1]) (by linarith [Fa.hi]) hc
  have hjn : ((k - M.card : ℕ) : ℝ) ≤ Real.exp (v3L n) := by
    rw [S.exp_L]
    refine le_trans ?_ S.k_bounds.2.2
    exact_mod_cast Nat.sub_le _ _
  refine ⟨by linarith [hb.1], by linarith [hb.2], ?_⟩
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le hZ)]
  calc _ ≤ Real.exp (v3L n) := hjn
    _ = Real.exp (-v3L n) * Real.exp (2 * v3L n) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr

/-- The two weights of a matching differ by a factor in `[1, e^{e^{-L}}]`. -/
theorem wt_bridge (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) :
    wtp n k p M ≤ wt n k p M ∧ wt n k p M ≤ Real.exp (Real.exp (-v3L n)) * wtp n k p M := by
  obtain ⟨h1, h2, h3⟩ := S.S_bridge hM
  unfold wtp wt
  rw [← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- **The bridge for the matching sums**: `0 ≤ 𝔉_k^{(0)} - 𝔉_k ≤ e^{-L}` for every graph. -/
theorem F_bridge (S : SZ n k p) (G : SimpleGraph (Fin n)) :
    Fp n k p G ≤ F n k p G ∧ F n k p G ≤ Fp n k p G + Real.exp (-v3L n) := by
  have hpos : ∀ M, 0 < wtp n k p M := fun M => Real.exp_pos _
  have h1 : 0 < flZ (mStar n p) (wtp n k p) (avail n p G) := flZ_pos hpos _
  have h2 : 0 < flZ (mStar n p) (wt n k p) (avail n p G) := flZ_pos (wt_pos n k p) _
  have hmem : ∀ M ∈ matchingsIn (mStar n p) (avail n p G),
      M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) := by
    intro M hM
    rw [mem_matchingsIn_iff] at hM ⊢
    exact ⟨hM.1.trans (Finset.filter_subset _ _), hM.2⟩
  constructor
  · unfold Fp F
    refine Real.log_le_log h1 ?_
    unfold flZ
    exact Finset.sum_le_sum fun M hM => (S.wt_bridge (hmem M hM)).1
  · have h3 : flZ (mStar n p) (wt n k p) (avail n p G)
        ≤ Real.exp (Real.exp (-v3L n)) * flZ (mStar n p) (wtp n k p) (avail n p G) := by
      unfold flZ
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun M hM => (S.wt_bridge (hmem M hM)).2
    have h4 := Real.log_le_log h2 h3
    rw [Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_exp] at h4
    unfold Fp F
    linarith

end SZ

end ChiGnpE2E.Corr
