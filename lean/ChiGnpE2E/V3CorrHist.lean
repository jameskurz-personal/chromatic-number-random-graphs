module

public import ChiGnpE2E.V3CorrFail
public import ChiGnpE2E.V3CorrRow
import Mathlib.Tactic

/-!
# Colorings with the Rounded Histogram (`V3CorrHist`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

One histogram `hm M` is chosen for every matching `M` (Section 13.6 of Paper 13 v4), and `HCM M` is the
set of ordered colorings of the uncovered vertices with this histogram. The file collects what the
later modules use: class sizes, exponential moments (152), the number of colorings against the weight
`w_M` (150), and the disjoint family formed by the labels and the classes.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- The uncovered vertices of a matching. -/
noncomputable def Vm {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ \ matchingVerts M

/-- Properties of the rounded histogram of `M`. -/
structure HistOK (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) (m : ℕ → ℕ) : Prop where
  supp : ∀ i, m i ≠ 0 → (1 - 1 / 10 ^ 6) * ((n : ℝ) / k) ≤ i ∧ i ≤ cap n p
  sum0 : ∑ i ∈ Finset.Icc 1 (cap n p), m i = k - M.card
  sum1 : ∑ i ∈ Finset.Icc 1 (cap n p), i * m i = (Vm M).card
  lo : wt n k p M ≤ Real.exp (v3L n ^ 4) * hcount p (cap n p) (Vm M).card m
  mom : ∀ t : ℝ, t = 1 ∨ t = 1 / 2 → ∑ i ∈ Finset.Icc 1 (cap n p),
    (m i : ℝ) * Real.exp (t * max ((i : ℝ) - v3S0 n p) 0) ≤ (1 + 105 / 100 * Real.exp (v3H p * t ^ 2 / 2)) * k
  near : ∀ P : Finpartition (Finset.univ : Finset (Fin n)), M ⊆ P.parts →
    (∀ i, ((P.parts \ M).filter (fun A => A.card = i)).card = m i) →
    NearClass k (v3ACut n p) (v3q p) (1 - 1 / 10 ^ 6) P

/-- The chosen histogram. -/
noncomputable def hm (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) : ℕ → ℕ :=
  if h : ∃ m, HistOK n k p M m then h.choose else 0

/-- Ordered colorings of the uncovered vertices with the chosen histogram. -/
noncomputable def HCM (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) :
    Finset (Fin (k - M.card) → Finset (Fin n)) :=
  histColorings (Vm M) (k - M.card) (Finset.Icc 1 (cap n p)) (hm n k p M)

theorem card_Vm {n : ℕ} (M : Finset (Finset (Fin n))) : (Vm M).card = n - (matchingVerts M).card := by
  unfold Vm
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- Positive exponential moments of the rounded histogram. -/
theorem rhist_mom (S : SZ n k p) {s' : ℝ} {v j : ℕ} {m : ℕ → ℕ} {c : ℕ} (hj : j ≤ k)
    (R : RHist n p s' v j m c) (h1 : v3S0 n p - 1 / 50 ≤ s') (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30)
    {t : ℝ} (ht : t = 1 ∨ t = 1 / 2) :
    ∑ i ∈ Finset.range (cap n p + 1), (m i : ℝ) * Real.exp (t * max ((i : ℝ) - v3S0 n p) 0)
      ≤ (1 + 105 / 100 * Real.exp (v3H p * t ^ 2 / 2)) * k := by
  obtain ⟨d0, -, d2, -⟩ := S.Dl_facts
  have hH := S.hH
  have hH0 := S.H_pos
  have ht0 : 0 < t := by rcases ht with rfl | rfl <;> norm_num
  have ht1 : t ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj
  set π : ℕ → ℝ := v3PiExtrap (cap n p) (v3q p) s' with hπ
  have hπ0 : ∀ i, 0 < π i := fun i => pi_pos _ _ _ _
  have G := S.gaussReg (s' := s') (h := cap n p) h1 h2 (by unfold cap; omega) (by unfold cap; omega)
  obtain ⟨β, B⟩ := G.sadB
  have hmom := B.expMom hH t (Finset.range (cap n p + 1))
  rw [← S.q_eq] at hmom
  set E := Real.exp (v3H p * t ^ 2 / 2) with hE
  have hE1 : 2 ≤ E := by
    have : 3 / 4 ≤ v3H p * t ^ 2 / 2 := by rcases ht with rfl | rfl <;> linarith
    refine le_trans ?_ (Real.exp_le_exp.mpr this)
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    linarith
  have hEb : 1003 / 1000 * Real.exp ((β + t) ^ 2 * v3H p / 2) ≤ 10447 / 10000 * E := by
    have h3 : (β + t) ^ 2 * v3H p / 2 ≤ v3H p * t ^ 2 / 2 + 402 / 10000 := by
      have h4 := B.hβ
      have h5 : |β| * v3H p ≤ 1 / 25 := by
        calc |β| * v3H p ≤ 1 / (25 * v3H p) * v3H p := by gcongr
          _ = 1 / 25 := by field_simp
      have h6 : β * v3H p ≤ 1 / 25 := (mul_le_mul_of_nonneg_right (le_abs_self β) hH0.le).trans h5
      have h7 : β ^ 2 * v3H p ≤ 1 / 25 * (1 / 150) := by
        have h8 : |β| ≤ 1 / 150 := h4.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
        have : β ^ 2 * v3H p = (|β| * v3H p) * |β| := by rw [← sq_abs]; ring
        rw [this]; exact mul_le_mul h5 h8 (abs_nonneg _) (by norm_num)
      have h9 : β * v3H p * t ≤ 1 / 25 := by
        rcases le_or_gt (β * v3H p) 0 with h | h
        · nlinarith
        · nlinarith
      nlinarith
    have h10 : Real.exp (402 / 10000 : ℝ) ≤ 10415 / 10000 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 201 / 10000) (by norm_num) (by norm_num)
      rw [show (402 / 10000 : ℝ) = 201 / 10000 + 201 / 10000 by norm_num, Real.exp_add]
      exact (mul_le_mul this this (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    calc _ ≤ 1003 / 1000 * Real.exp (v3H p * t ^ 2 / 2 + 402 / 10000) := by gcongr
      _ = 1003 / 1000 * (E * Real.exp (402 / 10000)) := by rw [Real.exp_add]
      _ ≤ 1003 / 1000 * (E * (10415 / 10000)) := by gcongr
      _ ≤ _ := by linarith
  have hterm : ∀ i ∈ Finset.range (cap n p + 1),
      (m i : ℝ) * Real.exp (t * max ((i : ℝ) - v3S0 n p) 0)
        ≤ (j : ℝ) * π i + (j : ℝ) * (Real.exp (1 / 10 ^ 30) * (π i * Real.exp (t * ((i : ℝ) - s'))))
          + (if i = c ∨ i = c + 1 then 3 * Dl n p else 0) := by
    intro i hi
    have h5 := R.up i hi
    have h6 : Real.exp (t * max ((i : ℝ) - v3S0 n p) 0)
        ≤ 1 + Real.exp (1 / 10 ^ 30) * Real.exp (t * ((i : ℝ) - s')) := by
      rw [← Real.exp_add]
      rcases max_choice ((i : ℝ) - v3S0 n p) 0 with h | h <;> rw [h]
      · have : t * ((i : ℝ) - v3S0 n p) ≤ 1 / 10 ^ 30 + t * ((i : ℝ) - s') := by nlinarith
        linarith [Real.exp_le_exp.mpr this]
      · rw [mul_zero, Real.exp_zero]; linarith [Real.exp_pos (1 / 10 ^ 30 + t * ((i : ℝ) - s'))]
    have h7 : 0 ≤ (j : ℝ) * π i := mul_nonneg hj0 (hπ0 i).le
    have hX := Real.exp_pos (t * max ((i : ℝ) - v3S0 n p) 0)
    have e2 : (j : ℝ) * π i + (j : ℝ) * (Real.exp (1 / 10 ^ 30) * (π i * Real.exp (t * ((i : ℝ) - s'))))
        = (j : ℝ) * π i * (1 + Real.exp (1 / 10 ^ 30) * Real.exp (t * ((i : ℝ) - s'))) := by ring
    rw [e2]
    have h8 := mul_le_mul_of_nonneg_left h6 h7
    by_cases h9 : i = c ∨ i = c + 1
    · rw [ite_eq_left h9] at h5 ⊢
      have h10 : Real.exp (t * max ((i : ℝ) - v3S0 n p) 0) ≤ 3 := by
        have h11 : max ((i : ℝ) - v3S0 n p) 0 ≤ 101 / 100 := by
          have h12 : (i : ℝ) ≤ c + 1 := by rcases h9 with rfl | rfl <;> push_cast <;> linarith
          exact max_le (by linarith [R.cle]) (by norm_num)
        have h13 : t * max ((i : ℝ) - v3S0 n p) 0 ≤ 1 * (101 / 100) :=
          mul_le_mul ht1 h11 (le_max_right _ _) (by norm_num)
        refine (Real.exp_le_exp.mpr h13).trans ?_
        rw [one_mul, show (101 / 100 : ℝ) = 1 + 1 / 100 by norm_num, Real.exp_add]
        have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 100) (by norm_num) (by norm_num)
        have e1 := Real.exp_one_lt_d9
        calc _ ≤ 2.7182818286 * (1 / (1 - 1 / 100)) :=
              mul_le_mul e1.le this (Real.exp_pos _).le (by norm_num)
          _ ≤ 3 := by norm_num
      have h14 := mul_le_mul_of_nonneg_right h5 hX.le
      have h15 := mul_le_mul_of_nonneg_left h10 d0
      linarith
    · rw [ite_eq_right h9, add_zero] at h5
      rw [ite_eq_right h9, add_zero]
      exact (mul_le_mul_of_nonneg_right h5 hX.le).trans h8
  refine (Finset.sum_le_sum hterm).trans ?_
  obtain ⟨p0, -, -⟩ := S.pi_sum h1 h2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, R.central, ← Finset.mul_sum, p0,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h17 : Real.exp (1 / 10 ^ 30 : ℝ) ≤ 1 + 1 / 10 ^ 10 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 10 ^ 30) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have hE0 : 0 < E := Real.exp_pos _
  have h16 : Real.exp (1 / 10 ^ 30 : ℝ) * ∑ i ∈ Finset.range (cap n p + 1), π i * Real.exp (t * ((i : ℝ) - s'))
      ≤ (1 + 1 / 10 ^ 10) * (10447 / 10000 * E) := by
    refine mul_le_mul h17 (hmom.trans hEb) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hπ0 i).le (Real.exp_pos _).le) (by norm_num)
  have h18 := mul_le_mul_of_nonneg_left h16 hj0
  have h19 : (j : ℝ) * ((1 + 1 / 10 ^ 10) * (10447 / 10000 * E)) ≤ k * ((1 + 1 / 10 ^ 10) * (10447 / 10000 * E)) := by
    gcongr
  have hk := S.k_pos
  nlinarith

theorem mt_sub' (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p) :
    M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
  obtain ⟨h1, h2, h3⟩ := mem_matchingsIn_iff.mp hM
  exact mem_matchingsIn_iff.mpr ⟨h1, h2, h3.trans (S.m0_le_mStar'.trans (Nat.le_succ _))⟩

theorem hist_ok (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p) :
    HistOK n k p M (hm n k p M) := by
  have hM' := S.mt_sub' hM
  have F := S.mfacts hM'
  obtain ⟨s1, s2⟩ := S.s_bounds
  have a1 := F.lo
  have a2 := F.hi
  have htle := F.tle
  have hsb := S.s0_big
  have ex : ∃ m, HistOK n k p M m := by
    obtain ⟨m, c, R⟩ := S.exists_rhist (v := n - (matchingVerts M).card) (j := k - M.card)
      (Nat.sub_le _ _) F.jge (by linarith) (by linarith)
    obtain ⟨-, c2⟩ := RHist.count S R (by omega) (Nat.sub_le _ _) (by linarith) (by linarith)
    have hr : 10 * Real.sqrt (v3H p * v3L n) ≤ v3S0 n p / 10 ^ 10 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (mul_pos S.H_pos S.L_pos).le, div_pow]
      have := S.s0_ge
      have hH := S.hH
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [mul_pos S.H_pos S.L_pos]
    have hz : m 0 = 0 := by
      by_contra h
      have := (R.supp 0 h).1
      push_cast at this; linarith
    have hset : Finset.range (cap n p + 1) = insert 0 (Finset.Icc 1 (cap n p)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hn0 : 0 ∉ Finset.Icc 1 (cap n p) := by simp
    refine ⟨m, fun i hi => ⟨?_, (R.supp i hi).2⟩, ?_, ?_, ?_, fun t ht => ?_,
      fun P h1 h2 => S.nearClass hM' R P h1 h2⟩
    · have := (R.supp i hi).1; linarith
    · have := R.sum0; rwa [hset, Finset.sum_insert hn0, hz, zero_add] at this
    · have := R.sum1; rw [hset, Finset.sum_insert hn0, zero_mul, zero_add] at this
      rw [this, card_Vm]
    · rw [card_Vm]; exact c2
    · have := S.rhist_mom (Nat.sub_le _ _) R (by linarith) (by linarith) ht
      rwa [hset, Finset.sum_insert hn0, hz, Nat.cast_zero, zero_mul, zero_add] at this
  unfold hm
  rw [dite_eq_left ex]
  exact ex.choose_spec

/-- The covered vertices are few. -/
theorem verts_le (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p) :
    ((matchingVerts M).card : ℝ) ≤ 17 / 100000 * n / 1 ∧ ((matchingVerts M).card : ℝ) * v3H p ≤ 99 / 100000 * n := by
  obtain ⟨h1, h2, h3⟩ := mem_matchingsIn_iff.mp hM
  have h4 := matchingVerts_card_le (M := M) fun W hW => card_le_of_mem_labels (h1 hW)
  obtain ⟨m1, -, -⟩ := S.m0_bounds
  obtain ⟨n0, n1, -⟩ := S.nu_bounds
  have hs := S.s0_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have ha := S.aCut_loc.2.1
  have hsH := S.s0_bigH
  have hsb := S.s0_big
  have hn := S.n_pos
  have ha0 : 0 < (v3ACut n p : ℝ) := by have := S.a_nat; positivity
  have h5 : ((matchingVerts M).card : ℝ) ≤ v3ACut n p * m0 n p := by
    exact_mod_cast h4.trans (Nat.mul_le_mul_left _ h3)
  have h6 : (v3ACut n p : ℝ) ≤ v3S0 n p * (1 + 1 / 10 ^ 10) := by linarith
  have h7 : ((matchingVerts M).card : ℝ) ≤ (1 + 1 / 10 ^ 10) * (n * nu (v3H p)) := by
    calc _ ≤ (v3ACut n p : ℝ) * m0 n p := h5
      _ ≤ (v3S0 n p * (1 + 1 / 10 ^ 10)) * (n * nu (v3H p) / v3S0 n p) := by gcongr
      _ = _ := by field_simp
  have h8 : nu (v3H p) * v3H p ≤ 98 / 100000 := by
    calc _ ≤ 98 / (100000 * v3H p) * v3H p := by gcongr
      _ = _ := by field_simp
  have h9 : ((matchingVerts M).card : ℝ) * v3H p ≤ 99 / 100000 * n := by
    calc _ ≤ (1 + 1 / 10 ^ 10) * (n * nu (v3H p)) * v3H p := by gcongr
      _ = (1 + 1 / 10 ^ 10) * n * (nu (v3H p) * v3H p) := by ring
      _ ≤ (1 + 1 / 10 ^ 10) * n * (98 / 100000) := by gcongr
      _ ≤ _ := by linarith
  refine ⟨?_, h9⟩
  have : ((matchingVerts M).card : ℝ) * 6 ≤ ((matchingVerts M).card : ℝ) * v3H p := by gcongr
  linarith

/-- What later modules use about a coloring in `HCM M`. -/
structure ColF (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) (f : Fin (k - M.card) → Finset (Fin n)) :
    Prop where
  blk : Blk (Vm M) f
  hi : ∀ c, (f c).card ≤ cap n p
  lo : ∀ c, (1 - 1 / 10 ^ 6) * ((n : ℝ) / k) ≤ ((f c).card : ℝ)
  mom : ∀ t : ℝ, t = 1 ∨ t = 1 / 2 → ∑ c, Real.exp (t * max (((f c).card : ℝ) - v3S0 n p) 0)
    ≤ (1 + 105 / 100 * Real.exp (v3H p * t ^ 2 / 2)) * k
  vlo : (9998 / 10000 : ℝ) * n ≤ (Vm M).card
  vH : (n : ℝ) - 99 / 100000 * n / v3H p ≤ (Vm M).card
  vhi : (Vm M).card ≤ n
  lek : M.card ≤ k

theorem hcm_facts (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    {f : Fin (k - M.card) → Finset (Fin n)} (hf : f ∈ HCM n k p M) : ColF n k p M f := by
  have H := S.hist_ok hM
  have F := S.mfacts (S.mt_sub' hM)
  obtain ⟨-, -, -, h4, h5⟩ := (Finset.mem_filter.mp hf).2
  have hv := S.verts_le hM
  have hvc : ((Vm M).card : ℝ) = n - (matchingVerts M).card := by rw [card_Vm, Nat.cast_sub F.vle]
  have hne : ∀ c, hm n k p M (f c).card ≠ 0 := fun c h => by
    have h6 := h5 _ (h4 c)
    rw [h, Finset.card_eq_zero] at h6
    exact Finset.notMem_empty c (h6 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  refine ⟨hc_blk hf, fun c => (H.supp _ (hne c)).2, fun c => (H.supp _ (hne c)).1, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (H.mom t ht)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c => (f c).card) fun c _ => h4 c]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const, h5 i hi,
      nsmul_eq_mul]
  · rw [hvc]; linarith [hv.1]
  · rw [hvc]
    have : ((matchingVerts M).card : ℝ) ≤ 99 / 100000 * n / v3H p := by
      rw [le_div_iff₀ S.H_pos]; exact hv.2
    linarith
  · rw [card_Vm]; exact Nat.sub_le _ _
  · have := F.tle; omega

/-- The number of ordered colorings: `w_M ≤ e^{L⁴} |HCM M| / (k - |M|)! (1 - p)^{|E(f)|}`. -/
theorem hcm_count (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p) :
    (HCM n k p M).Nonempty ∧ ∀ f ∈ HCM n k p M,
      wt n k p M * (((k - M.card).factorial : ℕ) : ℝ)
        ≤ Real.exp (v3L n ^ 4) * ((HCM n k p M).card : ℝ) * (1 - p) ^ (coloringEdges f).card := by
  have H := S.hist_ok hM
  have hcard := histColorings_card (n := n) (l := k - M.card) (Vm M) (Finset.Icc 1 (cap n p)) (hm n k p M)
    H.sum0 H.sum1
  have hne : (HCM n k p M).Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 : (0 : ℝ) < ((HCM n k p M).card : ℝ) := by
      unfold HCM; rw [hcard]
      have : ∀ m : ℕ, (0 : ℝ) < m.factorial := fun m => by exact_mod_cast m.factorial_pos
      refine div_pos (mul_pos (this _) (this _)) (mul_pos (Finset.prod_pos fun _ _ => this _)
        (Finset.prod_pos fun _ _ => pow_pos (this _) _))
    exact_mod_cast h1
  refine ⟨hne, fun f hf => ?_⟩
  have h1 := H.lo
  have hset : Finset.range (cap n p + 1) = insert 0 (Finset.Icc 1 (cap n p)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hz : hm n k p M 0 = 0 := by
    by_contra h
    have h2 := (H.supp 0 h).1
    have h3 := S.s_bounds.1
    have h4 := S.s0_big
    push_cast at h2; linarith
  have h2 : hcount p (cap n p) (Vm M).card (hm n k p M) * (((k - M.card).factorial : ℕ) : ℝ)
      = ((HCM n k p M).card : ℝ) * (1 - p) ^ (coloringEdges f).card := by
    unfold HCM
    rw [hcard, coloringEdges_card_eq hf]
    unfold hcount
    rw [hset, Finset.prod_insert (by simp), hz]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    have h3 : ∏ i ∈ Finset.Icc 1 (cap n p), ((1 - p) ^ (i.choose 2) / (i.factorial : ℝ)) ^ hm n k p M i
          / ((hm n k p M i).factorial : ℝ)
        = (1 - p) ^ (∑ t ∈ Finset.Icc 1 (cap n p), hm n k p M t * t.choose 2)
          / ((∏ t ∈ Finset.Icc 1 (cap n p), ((hm n k p M t).factorial : ℝ))
            * ∏ t ∈ Finset.Icc 1 (cap n p), ((t.factorial : ℝ) ^ (hm n k p M t))) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [div_pow, ← pow_mul, div_div, mul_comm (i.choose 2), mul_comm ((i.factorial : ℝ) ^ _)]
    rw [h3]; ring
  calc _ ≤ Real.exp (v3L n ^ 4) * hcount p (cap n p) (Vm M).card (hm n k p M) * (((k - M.card).factorial : ℕ) : ℝ) := by
        gcongr
    _ = Real.exp (v3L n ^ 4) * (hcount p (cap n p) (Vm M).card (hm n k p M) * (((k - M.card).factorial : ℕ) : ℝ)) := by
        ring
    _ = _ := by rw [h2]; ring

/-! ### The family of all classes -/

/-- Labels and residual classes together. -/
noncomputable def famOf {n l : ℕ} (M : Finset (Finset (Fin n))) (f : Fin l → Finset (Fin n)) :
    Finset (Finset (Fin n)) := M ∪ Finset.univ.image f

theorem mE_famOf {n l : ℕ} (M : Finset (Finset (Fin n))) (f : Fin l → Finset (Fin n)) :
    matchingEdges (famOf M f) = matchingEdges M ∪ coloringEdges f := by
  unfold famOf matchingEdges coloringEdges
  rw [Finset.union_biUnion, Finset.image_biUnion]

theorem disj_label {n l : ℕ} {M : Finset (Finset (Fin n))} {f : Fin l → Finset (Fin n)} (B : Blk (Vm M) f)
    {A : Finset (Fin n)} (hA : A ∈ M) (c : Fin l) : Disjoint A (f c) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp (B.sub c h2)).2
    (Finset.mem_biUnion.mpr ⟨A, hA, h1⟩)

theorem fam_M (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p) : Fam n p M := by
  obtain ⟨h1, h2, h3⟩ := mem_matchingsIn_iff.mp hM
  refine ⟨h2, fun A hA => card_le_of_mem_labels (h1 hA), h3.trans ?_⟩
  have := S.room; have := S.a_nat
  nlinarith

theorem fam_all (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ∈ Mt n p)
    {f : Fin (k - M.card) → Finset (Fin n)} (B : Blk (Vm M) f) (hf : ∀ c, (f c).card ≤ cap n p) :
    Fam n p (famOf M f) := by
  have F := S.fam_M hM
  have hmk := (S.mfacts (S.mt_sub' hM)).tle
  refine ⟨?_, ?_, ?_⟩
  · intro A hA B' hB hne
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hB) with h2 | h2
    · exact F.dis h1 h2 hne
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h2; exact disj_label B h1 c
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h1; exact (disj_label B h2 c).symm
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp h2
      exact B.dis c d fun h => hne (h ▸ rfl)
  · intro A hA
    rcases Finset.mem_union.mp hA with h1 | h1
    · exact F.size A h1
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h1
      have := hf c; unfold cap at this; omega
  · have h1 : (famOf M f).card ≤ M.card + (k - M.card) :=
      (Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_image_le.trans (by simp))
    have h2 : (k : ℝ) ≤ n := by
      have h3 := S.s_bounds.1
      have h4 := S.s0_big
      have h5 := S.k_pos
      have h6 : (1 : ℝ) ≤ (n : ℝ) / k := by linarith
      rw [le_div_iff₀ h5] at h6; linarith
    have h3 : k ≤ n := by exact_mod_cast h2
    omega

end SZ

end ChiGnpE2E.Corr
