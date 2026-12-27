module

public import ChiGnpE2E.V3CorrLists
import Mathlib.Tactic

/-!
# Crowding at the Ends of a Cycle (`V3CorrEndpoint`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Section 17.1 of Paper 13 v4 (Theorem 1.12(a), logarithmic side).

* `pack_sum`: the packing bound `P(r disjoint labels) ≤ (e μ / r)^r exp(-u² r (r-1) / (2n))`.
* `log_sq_split`: `log²(1 + y) ≤ ℓ² (4 y/(1+y) + y e^{-ℓ})` for `ℓ ≥ 2`. This one inequality replaces the
  two cases `μ_u ≥ T` and `μ_u < T` of the paper; no Cauchy-Schwarz or Jensen step is needed.
* `collapse`: in the window (15), `(𝔉_k - E 𝔉_k) / A → 0` in probability.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Two elementary inequalities -/

theorem log_sq_split {y ℓ : ℝ} (hy : 0 ≤ y) (hℓ : 2 ≤ ℓ) :
    Real.log (1 + y) ^ 2 ≤ ℓ ^ 2 * (4 * (y / (1 + y)) + 2 * (y * Real.exp (-ℓ))) := by
  have h1 : 0 < 1 + y := by linarith
  have hl0 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  have hd : 0 ≤ y / (1 + y) := by positivity
  have he : 0 ≤ y * Real.exp (-ℓ) := by positivity
  have hℓ2 : 4 ≤ ℓ ^ 2 := by nlinarith
  rcases le_total y 1 with h | h
  · -- `log²(1 + y) ≤ y² ≤ 2 y / (1 + y)`
    have h2 : Real.log (1 + y) ≤ y := by linarith [Real.log_le_sub_one_of_pos h1]
    have h3 : Real.log (1 + y) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hl0 h2 2
    have h4 : y ^ 2 ≤ 2 * (y / (1 + y)) := by rw [mul_div_assoc', le_div_iff₀ h1]; nlinarith
    nlinarith
  · have h2 : 1 / 2 ≤ y / (1 + y) := by rw [div_le_div_iff₀ (by norm_num) h1]; linarith
    rcases le_total (Real.log (1 + y)) ℓ with h3 | h3
    · have h4 : Real.log (1 + y) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hl0 h3 2
      nlinarith
    · -- `x² e^{-x}` decreases for `x ≥ 2`
      set x := Real.log (1 + y) with hx
      have hex : Real.exp x = 1 + y := Real.exp_log h1
      have h4 : x ^ 2 ≤ ℓ ^ 2 * Real.exp (x - ℓ) := by
        have h5 : x / ℓ ≤ Real.exp ((x - ℓ) / 2) := by
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have h6 := pow_le_pow_left₀ (by positivity) h5 2
        rw [← Real.exp_natCast_mul, div_pow, div_le_iff₀ (by positivity)] at h6
        refine h6.trans (le_of_eq ?_)
        rw [mul_comm]; congr 2; push_cast; ring
      have h7 : Real.exp (x - ℓ) ≤ 2 * (y * Real.exp (-ℓ)) := by
        rw [sub_eq_add_neg, Real.exp_add, hex]
        have := Real.exp_pos (-ℓ); nlinarith
      have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ℓ)
      nlinarith [mul_nonneg (sq_nonneg ℓ) hd]

/-- `x log²(1/x) ≤ 8 √x`. -/
theorem x_log_sq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : x * Real.log (1 / x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hss := Real.mul_self_sqrt hx.le
  have h0 : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
  set r := Real.sqrt (Real.sqrt x) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hs
  have hrr : r * r = Real.sqrt x := Real.mul_self_sqrt hs.le
  have hx4 : x = r ^ 4 := by rw [← hss, ← hrr]; ring
  have h1 : Real.log (1 / x) = 4 * Real.log (1 / r) := by
    rw [hx4, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
  have h2 : Real.log (1 / r) ≤ 1 / r := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / r by positivity)]
  have h3 : Real.log (1 / x) ≤ 4 / r := by rw [h1]; have : 4 / r = 4 * (1 / r) := by ring
                                           rw [this]; linarith
  calc x * Real.log (1 / x) ^ 2 ≤ x * (4 / r) ^ 2 := by gcongr
    _ = 16 * (r * r) := by rw [hx4]; field_simp; norm_num
    _ = _ := by rw [hrr]

/-- The comparison with `log²(1 + ϱ)` that covers both sides of `ϱ = 1`. -/
theorem window_ratio {ϱ h : ℝ} (hϱ : 0 < ϱ) (hh : 0 < h) (hh1 : h ≤ 1) (hϱh : ϱ * h ≤ 1) :
    ϱ * h * Real.log (1 / h) ^ 2 ≤ (64 * (Real.sqrt h / ϱ) + 8 * (ϱ * h) + 128 * Real.sqrt (ϱ * h))
      * Real.log (1 + ϱ) ^ 2 := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hθ : 0 < ϱ * h := by positivity
  have hsθ : 0 < Real.sqrt (ϱ * h) := Real.sqrt_pos.mpr hθ
  have hl : 0 ≤ Real.log (1 + ϱ) ^ 2 := sq_nonneg _
  rcases le_total ϱ 1 with h1 | h1
  · have h2 : ϱ / 2 ≤ Real.log (1 + ϱ) := by have := SZ.log_half hϱ.le; rwa [min_eq_left h1] at this
    have h3 : ϱ ^ 2 / 4 ≤ Real.log (1 + ϱ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2; linarith [this, show (ϱ / 2) ^ 2 = ϱ ^ 2 / 4 by ring]
    have h4 := x_log_sq hh hh1
    calc ϱ * h * Real.log (1 / h) ^ 2 = ϱ * (h * Real.log (1 / h) ^ 2) := by ring
      _ ≤ ϱ * (16 * Real.sqrt h) := by gcongr
      _ = 64 * (Real.sqrt h / ϱ) * (ϱ ^ 2 / 4) := by field_simp; ring
      _ ≤ 64 * (Real.sqrt h / ϱ) * Real.log (1 + ϱ) ^ 2 := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hl
          have : 0 ≤ 8 * (ϱ * h) + 128 * Real.sqrt (ϱ * h) := by positivity
          linarith
  · have h2 : 1 / 2 ≤ Real.log (1 + ϱ) := by have := SZ.log_half hϱ.le; rwa [min_eq_right h1] at this
    have h3 : 1 / 4 ≤ Real.log (1 + ϱ) ^ 2 := by nlinarith
    have h4 : Real.log (1 / h) = Real.log ϱ + Real.log (1 / (ϱ * h)) := by
      rw [← Real.log_mul hϱ.ne' (by positivity)]; congr 1; field_simp
    have h5 : 0 ≤ Real.log ϱ := Real.log_nonneg h1
    have h6 : Real.log ϱ ≤ Real.log (1 + ϱ) := Real.log_le_log hϱ (by linarith)
    have h7 : Real.log ϱ ^ 2 ≤ Real.log (1 + ϱ) ^ 2 := pow_le_pow_left₀ h5 h6 2
    have h8 := x_log_sq hθ hϱh
    have h9 : Real.log (1 / h) ^ 2 ≤ 2 * Real.log ϱ ^ 2 + 2 * Real.log (1 / (ϱ * h)) ^ 2 := by
      rw [h4]; nlinarith [sq_nonneg (Real.log ϱ - Real.log (1 / (ϱ * h)))]
    calc ϱ * h * Real.log (1 / h) ^ 2
        ≤ ϱ * h * (2 * Real.log ϱ ^ 2 + 2 * Real.log (1 / (ϱ * h)) ^ 2) := by gcongr
      _ = 2 * (ϱ * h) * Real.log ϱ ^ 2 + 2 * (ϱ * h * Real.log (1 / (ϱ * h)) ^ 2) := by ring
      _ ≤ 2 * (ϱ * h) * Real.log (1 + ϱ) ^ 2 + 2 * (16 * Real.sqrt (ϱ * h)) := by gcongr
      _ ≤ 2 * (ϱ * h) * Real.log (1 + ϱ) ^ 2 + 128 * Real.sqrt (ϱ * h) * Real.log (1 + ϱ) ^ 2 := by
          nlinarith
      _ ≤ _ := by
          have : 0 ≤ 64 * (Real.sqrt h / ϱ) := by positivity
          nlinarith [mul_nonneg this hl, mul_nonneg hθ.le hl]

/-! ### Part 2: Packing -/

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- `C(n - t u, u) ≤ C(n, u) e^{-t u² / n}`. -/
theorem choose_drop {n t u : ℕ} (hn : 0 < n) :
    ((n - t * u).choose u : ℝ) ≤ (n.choose u : ℝ) * Real.exp (-((t : ℝ) * u ^ 2 / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (t * u) n with h | h
  · have h1 := fl_choose_ratio (n := n) (t := n - t * u) (Nat.sub_le _ _) u
    have h2 : ((n - t * u).choose u : ℝ) * (n : ℝ) ^ u ≤ (n.choose u : ℝ) * ((n - t * u : ℕ) : ℝ) ^ u := by
      exact_mod_cast h1
    have h3 : ((n - t * u : ℕ) : ℝ) ≤ n * Real.exp (-((t : ℝ) * u / n)) := by
      rw [Nat.cast_sub h]; push_cast
      have h4 := Real.add_one_le_exp (-((t : ℝ) * u / n))
      calc (n : ℝ) - t * u = n * (-((t : ℝ) * u / n) + 1) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h5 : ((n - t * u : ℕ) : ℝ) ^ u ≤ (n : ℝ) ^ u * Real.exp (-((t : ℝ) * u ^ 2 / n)) := by
      calc _ ≤ (n * Real.exp (-((t : ℝ) * u / n))) ^ u := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _
        _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    have h6 : (0 : ℝ) < (n : ℝ) ^ u := by positivity
    refine le_of_mul_le_mul_right ?_ h6
    calc _ ≤ _ := h2
      _ ≤ (n.choose u : ℝ) * ((n : ℝ) ^ u * Real.exp (-((t : ℝ) * u ^ 2 / n))) := by gcongr
      _ = _ := by ring
  · have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h' | h'
      · rw [h', mul_zero] at h; omega
      · exact h'
    rw [Nat.sub_eq_zero_of_le h.le, Nat.choose_eq_zero_of_lt hu]
    simp only [Nat.cast_zero]; positivity

/-- **Packing.** The expected number of `r`-tuples of disjoint available `u`-sets. -/
theorem pack_sum (S : SZ n k p) (u r : ℕ) :
    ∑ M ∈ mt n {u} r, prM p M
      ≤ v3Mu n p u ^ r / (r.factorial : ℝ) * Real.exp (-((u : ℝ) ^ 2 * (r * (r - 1)) / (2 * n))) := by
  have hn := S.n_pos
  have hn' : 0 < n := by exact_mod_cast hn
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  have hμ := v3Mu_nonneg n u S.hp1.le
  induction r with
  | zero =>
    have : mt n {u} 0 = {∅} := by
      ext M; rw [mem_mt, Finset.mem_singleton, Finset.card_eq_zero]
      constructor
      · exact fun h => h.2.2
      · rintro rfl; simp
    rw [this, Finset.sum_singleton]; simp [prM]
  | succ t ih =>
    have h1 := sum_mt_succ (n := n) (U := {u}) t (prM p) fun M => (S.prM_pos M).le
    have h2 : ∑ M ∈ mt n {u} t, ∑ W ∈ (setsOf n {u}).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
          prM p (insert W M)
        ≤ ∑ M ∈ mt n {u} t, prM p M * (v3Mu n p u * Real.exp (-((t : ℝ) * u ^ 2 / n))) := by
      refine Finset.sum_le_sum fun M hM => ?_
      obtain ⟨m1, m2, m3⟩ := mem_mt.mp hM
      have hV : (matchingVerts M).card = t * u := by
        rw [card_verts m2, Finset.sum_congr rfl (g := fun _ => u) fun W hW => by
          have := mem_setsOf.mp (m1 hW); simpa using this, Finset.sum_const, m3, smul_eq_mul]
      have h3 : ∀ W ∈ (setsOf n {u}).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
          prM p (insert W M) = prM p M * (1 - p) ^ (u.choose 2) := by
        intro W hW
        obtain ⟨h4, h5, -⟩ := Finset.mem_filter.mp hW
        have h6 : W.card = u := by simpa using mem_setsOf.mp h4
        unfold prM; rw [Finset.prod_insert h5, h6]; ring
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
      have h7 : ((((setsOf n {u}).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W)).card : ℕ) : ℝ)
          ≤ ((n - t * u).choose u : ℝ) := by
        rw [← hV, ← card_avoid M u]
        refine Nat.cast_le.mpr (Finset.card_le_card fun W hW => ?_)
        obtain ⟨h4, -, h5⟩ := Finset.mem_filter.mp hW
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using mem_setsOf.mp h4, h5⟩
      have hpM := (S.prM_pos M).le
      calc _ ≤ ((n.choose u : ℝ) * Real.exp (-((t : ℝ) * u ^ 2 / n))) * (prM p M * (1 - p) ^ (u.choose 2)) :=
            mul_le_mul_of_nonneg_right (h7.trans (choose_drop hn')) (by positivity)
        _ = _ := by unfold v3Mu; ring
    rw [← Finset.sum_mul] at h2
    have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_right ih (by positivity)))
    rw [← le_div_iff₀' ht0] at h4
    refine h4.trans (le_of_eq ?_)
    rw [Nat.factorial_succ, pow_succ (v3Mu n p u) t]
    push_cast
    have e : Real.exp (-((u : ℝ) ^ 2 * (((t : ℝ) + 1) * ((t : ℝ) + 1 - 1)) / (2 * n)))
        = Real.exp (-((u : ℝ) ^ 2 * (t * (t - 1)) / (2 * n))) * Real.exp (-((t : ℝ) * u ^ 2 / n)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [e]; field_simp

/-- The quenched expected number of labels of size `u` used by the matching. -/
noncomputable def usd (n k : ℕ) (p : ℝ) (u : ℕ) (Y : Finset (Finset (Fin n))) : ℝ :=
  (∑ M ∈ matchingsIn (m0 n p) Y, wt n k p M * ((M.filter fun W => W.card = u).card : ℝ)) / ZZ n k p Y

/-- Crowding: `E⟨|M_u|⟩ ≤ r + n P(r disjoint labels)`. -/
theorem usd_le (S : SZ n k p) (u r : ℕ) (hu : u ∈ sz n p) :
    EI n p (usd n k p u) ≤ r + n * ∑ M ∈ mt n {u} r, prM p M := by
  have hr := S.prob01
  have key : ∀ Y ⊆ labels n (v3ACut n p), usd n k p u Y
      ≤ r + n * ∑ M ∈ mt n {u} r, (if M ⊆ Y then (1 : ℝ) else 0) := by
    intro Y hY
    have hZ := ZZ_pos n k p Y
    have hs0 : 0 ≤ ∑ M ∈ mt n {u} r, (if M ⊆ Y then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun M _ => by split_ifs <;> norm_num
    unfold usd
    rw [div_le_iff₀ hZ]
    have h1 : ∀ M ∈ matchingsIn (m0 n p) Y, wt n k p M * ((M.filter fun W => W.card = u).card : ℝ)
        ≤ (r + n * ∑ M ∈ mt n {u} r, (if M ⊆ Y then (1 : ℝ) else 0)) * wt n k p M := by
      intro M hM
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (wt_pos n k p M).le
      obtain ⟨m1, m2, m3⟩ := mem_matchingsIn_iff.mp hM
      set Mu := M.filter fun W => W.card = u
      rcases le_or_gt Mu.card r with h | h
      · have : (Mu.card : ℝ) ≤ r := by exact_mod_cast h
        have : 0 ≤ (n : ℝ) * ∑ M ∈ mt n {u} r, (if M ⊆ Y then (1 : ℝ) else 0) :=
          mul_nonneg S.n_pos.le hs0
        linarith
      · obtain ⟨M', hM'1, hM'2⟩ := Finset.exists_subset_card_eq h.le
        have hsubM : M' ⊆ M := hM'1.trans (Finset.filter_subset _ _)
        have hmem : M' ∈ mt n {u} r := mem_mt.mpr ⟨fun W hW => mem_setsOf.mpr (by
            simpa using (Finset.mem_filter.mp (hM'1 hW)).2),
          m2.subset (by exact_mod_cast hsubM), hM'2⟩
        have h2 : (1 : ℝ) ≤ ∑ M ∈ mt n {u} r, (if M ⊆ Y then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun M => if M ⊆ Y then (1 : ℝ) else 0)
            (fun M _ => by split_ifs <;> norm_num) hmem
          rwa [ite_eq_left (hsubM.trans m1)] at this
        have h3 : (Mu.card : ℝ) ≤ n := by
          have h4 : Mu.card ≤ m0 n p := (Finset.card_filter_le _ _).trans m3
          have h5 := S.room
          have h6 := S.a_nat
          have : m0 n p ≤ n := by nlinarith
          exact_mod_cast h4.trans this
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        nlinarith [S.n_pos]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]; rfl
  unfold EI
  refine (pe_mono hr key).trans (le_of_eq ?_)
  rw [pe_add, pe_const, pe_mul, pe_sum]
  congr 2
  refine Finset.sum_congr rfl fun M hM => ?_
  refine pe_superset (fun W hW => ?_) _
  rw [labels_eq_setsOf]
  have := mem_setsOf.mp ((mem_mt.mp hM).1 hW)
  rw [Finset.mem_singleton] at this
  exact mem_setsOf.mpr (this ▸ hu)

/-- The relative increment when `W` is added to a list from which it was removed. -/
noncomputable def dW (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) (W : Finset (Fin n)) : ℝ :=
  inc (m0 n p) (wt n k p) Y W / ZZ n k p Y

theorem dW_nonneg (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    0 ≤ dW n k p Y W :=
  div_nonneg (inc_nonneg (fun M => (wt_pos n k p M).le) Y W) (ZZ_pos n k p Y).le

/-- The identity behind (195): `∑_W p_u E[δ_W / (1 + δ_W)] = E⟨|M_u|⟩`. -/
theorem sum_member {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
        * EI n p (fun Y => dW n k p (Y.erase W) W / (1 + dW n k p (Y.erase W) W))
      = EI n p (usd n k p u) := by
  have hWΛ : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, W ∈ labels n (v3ACut n p) := by
    intro W hW
    rw [labels_eq_setsOf]; exact mem_setsOf.mpr ((Finset.mem_powersetCard.mp hW).2 ▸ hu)
  -- probability that `W` is used, for a list `Y`
  let g : Finset (Fin n) → Finset (Finset (Fin n)) → ℝ := fun W Y =>
    (∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => W ∈ M), wt n k p M) / ZZ n k p Y
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
        * EI n p (fun Y => dW n k p (Y.erase W) W / (1 + dW n k p (Y.erase W) W))
      = EI n p (fun Y => if W ∈ Y then g W Y else 0) := by
    intro W hW
    unfold EI
    rw [pe_present (hWΛ W hW)]
    congr 1
    refine pe_congr fun Y _ => ?_
    have hWe := Finset.notMem_erase W Y
    set Y' := Y.erase W
    have hZ := ZZ_pos n k p Y'
    have hi := inc_nonneg (m := m0 n p) (fun M => (wt_pos n k p M).le) Y' W
    have e1 : ZZ n k p (insert W Y') = ZZ n k p Y' + inc (m0 n p) (wt n k p) Y' W := flZ_insert _ hWe
    have e2 : ∑ M ∈ (matchingsIn (m0 n p) (insert W Y')).filter (fun M => W ∈ M), wt n k p M
        = inc (m0 n p) (wt n k p) Y' W := by
      have h2 := Finset.sum_filter_add_sum_filter_not (matchingsIn (m0 n p) (insert W Y'))
        (fun M => W ∈ M) (wt n k p)
      have h3 : (matchingsIn (m0 n p) (insert W Y')).filter (fun M => ¬ W ∈ M) = matchingsIn (m0 n p) Y' := by
        ext M
        simp only [Finset.mem_filter, mem_matchingsIn_iff]
        constructor
        · rintro ⟨⟨a1, a2⟩, a3⟩
          exact ⟨fun U hU => (Finset.mem_insert.mp (a1 hU)).resolve_left fun h => a3 (h ▸ hU), a2⟩
        · rintro ⟨a1, a2⟩
          exact ⟨⟨a1.trans (Finset.subset_insert _ _), a2⟩, fun h => hWe (a1 h)⟩
      rw [h3] at h2
      have h4 : ZZ n k p (insert W Y') = ∑ M ∈ matchingsIn (m0 n p) (insert W Y'), wt n k p M := rfl
      have h5 : ZZ n k p Y' = ∑ M ∈ matchingsIn (m0 n p) Y', wt n k p M := rfl
      rw [← h4, ← h5, e1] at h2
      linarith
    simp only [g]
    rw [e2, e1]
    unfold dW
    have : ZZ n k p Y' + inc (m0 n p) (wt n k p) Y' W ≠ 0 := by linarith
    field_simp
  rw [Finset.sum_congr rfl h1]
  unfold EI
  rw [← pe_sum]
  refine pe_congr fun Y _ => ?_
  have h2 : ∀ W, (if W ∈ Y then g W Y else 0) = g W Y := by
    intro W
    by_cases h : W ∈ Y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp only [g]
      rw [Finset.filter_eq_empty_iff.mpr fun M hM hWM => h ((mem_matchingsIn_iff.mp hM).1 hWM)]
      simp
  simp only [h2, g]
  rw [← Finset.sum_div]
  unfold usd
  congr 1
  have h3 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => W ∈ M), wt n k p M
        = ∑ M ∈ matchingsIn (m0 n p) Y, if W ∈ M then wt n k p M else 0 := fun W _ => Finset.sum_filter _ _
  rw [Finset.sum_congr rfl h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  congr 1
  ext W
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact and_comm

/-- The mean of the increments: `∑_W p_u E[δ_W] ≤ 4 k π_u`. -/
theorem sum_dW (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
        * EI n p (fun Y => dW n k p (Y.erase W) W) ≤ 4 * dem n k p u := by
  have hr := S.prob01
  have hWΛ : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, W ∈ labels n (v3ACut n p) := by
    intro W hW
    rw [labels_eq_setsOf]; exact mem_setsOf.mpr ((Finset.mem_powersetCard.mp hW).2 ▸ hu)
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
        * EI n p (fun Y => dW n k p (Y.erase W) W) ≤ 2 * (lr p W * EI n p (fun Y => dW n k p Y W)) := by
    intro W hW
    have hl := S.lr_small (hWΛ W hW)
    have h2 := pe_absent (hWΛ W hW) (lr p) (fun Y => dW n k p Y W)
    have h3 : prodExp (labels n (v3ACut n p)) (lr p) (fun Y => if W ∈ Y then 0 else dW n k p Y W)
        ≤ EI n p (fun Y => dW n k p Y W) := by
      refine pe_mono hr fun Y _ => ?_
      split_ifs
      · exact dW_nonneg n k p Y W
      · exact le_rfl
    rw [h2] at h3
    have h4 : 0 ≤ EI n p (fun Y => dW n k p (Y.erase W) W) := pe_nonneg hr fun Y _ => dW_nonneg _ _ _ _ _
    have h5 : EI n p (fun Y => dW n k p (Y.erase W) W) ≤ 2 * EI n p (fun Y => dW n k p Y W) := by
      have h6 : 1 / 2 * EI n p (fun Y => dW n k p (Y.erase W) W)
          ≤ (1 - lr p W) * EI n p (fun Y => dW n k p (Y.erase W) W) :=
        mul_le_mul_of_nonneg_right (by linarith [hl.2]) h4
      have h7 := h6.trans h3
      linarith
    have := mul_le_mul_of_nonneg_left h5 hl.1.le
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W * EI n p (fun Y => dW n k p Y W)
      ≤ 2 * dem n k p u := by
    have e : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W * EI n p (fun Y => dW n k p Y W)
        = EI n p (fun Y => ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W * dW n k p Y W) := by
      unfold EI
      rw [pe_sum]; exact Finset.sum_congr rfl fun W _ => (pe_mul _ _ _ _).symm
    rw [e]
    unfold EI
    rw [← pe_const (labels n (v3ACut n p)) (lr p) (2 * dem n k p u)]
    refine pe_mono hr fun Y hY => ?_
    have hZ := ZZ_pos n k p Y
    have h3 := sum_inc_le (m := m0 n p) (w := wt n k p) (Λ := (Finset.univ : Finset (Fin n)).powersetCard u
        ∪ labels n (v3ACut n p)) (r := fun W => if W.card = u then lr p W else 0) (K := 2 * dem n k p u)
      (fun M => (wt_pos n k p M).le) (fun W _ => by
        split_ifs
        · exact (lr_mem S.hp0 S.hp1 W).1.le
        · exact le_rfl) (fun M hM => ?_) (hY.trans Finset.subset_union_right)
    · have e2 : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W * dW n k p Y W
          = (∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u ∪ labels n (v3ACut n p),
            (if W.card = u then lr p W else 0) * inc (m0 n p) (wt n k p) Y W) / ZZ n k p Y := by
        rw [Finset.sum_div]
        refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left (fun W hW => ?_) fun W hW => ?_
        · have h4 : ¬ W.card = u := fun h => (Finset.mem_sdiff.mp hW).2
            (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
          rw [ite_eq_right h4]; simp
        · rw [ite_eq_left (Finset.mem_powersetCard.mp hW).2]; unfold dW; ring
      rw [e2, div_le_iff₀ hZ]; exact h3
    · have hun : (Finset.univ : Finset (Fin n)).powersetCard u ∪ labels n (v3ACut n p)
          = labels n (v3ACut n p) := Finset.union_eq_right.mpr fun W hW => hWΛ W hW
      rw [hun] at hM ⊢
      have hM' : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) := by
        rw [mem_matchingsIn_iff] at hM ⊢
        exact ⟨hM.1, hM.2.1, hM.2.2.trans S.m0_le_mStar'⟩
      refine le_trans (le_of_eq ?_) (S.insert_layer hM' hu S.m0_le_mStar')
      refine (Finset.sum_subset_zero_on_sdiff (Finset.filter_subset_filter _ fun W hW => hWΛ W hW)
        (fun W hW => ?_) fun W hW => ?_).symm
      · obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp hW
        have h6 : ¬ W.card = u := fun h => h5 (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩, (Finset.mem_filter.mp h4).2⟩)
        rw [ite_eq_right h6, zero_mul]
      · rw [ite_eq_left (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2]
  linarith

/-- The contribution of one layer to the Efron-Stein bound. -/
noncomputable def esL (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ :=
  ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
    * EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2)

/-- **The price of a crowded layer collapses**: (196) with explicit constants. -/
theorem esL_crowd (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    esL n k p u ≤ ℓ ^ 2 * (4 * EI n p (usd n k p u) + 8 * dem n k p u * Real.exp (-ℓ)) := by
  have hr := S.prob01
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
        * EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2)
      ≤ ℓ ^ 2 * 4 * (lr p W * EI n p (fun Y => dW n k p (Y.erase W) W / (1 + dW n k p (Y.erase W) W)))
        + ℓ ^ 2 * 2 * Real.exp (-ℓ) * (lr p W * EI n p (fun Y => dW n k p (Y.erase W) W)) := by
    intro W _
    have h2 := pe_mono hr (f := fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2)
      (g := fun Y => ℓ ^ 2 * 4 * (dW n k p (Y.erase W) W / (1 + dW n k p (Y.erase W) W))
        + ℓ ^ 2 * 2 * Real.exp (-ℓ) * dW n k p (Y.erase W) W) fun Y _ =>
        (log_sq_split (dW_nonneg n k p _ W) hℓ).trans (le_of_eq (by ring))
    rw [pe_add, pe_mul, pe_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (lr_mem S.hp0 S.hp1 W).1.le
    unfold EI
    linarith
  unfold esL
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_member hu]
  have h4 := mul_le_mul_of_nonneg_left (S.sum_dW hu) (show 0 ≤ ℓ ^ 2 * 2 * Real.exp (-ℓ) by positivity)
  linarith

/-- The variance of `log Z` by layers. -/
theorem var_esL (S : SZ n k p) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y)) ≤ ∑ u ∈ sz n p, esL n k p u := by
  have hr := S.prob01
  refine (pe_var_le hr _).trans ?_
  unfold esL
  have e : ∑ u ∈ sz n p, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
        * EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2)
      = ∑ W ∈ labels n (v3ACut n p), lr p W * EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2) :=
    (S.sum_labels _).symm
  rw [e]
  refine Finset.sum_le_sum fun W hW => ?_
  obtain ⟨r0, r1⟩ := hr W hW
  have h1 : prodExp (labels n (v3ACut n p)) (lr p) (fun Y => (Real.log (ZZ n k p (insert W Y))
        - Real.log (ZZ n k p (Y.erase W))) ^ 2)
      = EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2) := by
    refine pe_congr fun Y _ => ?_
    have hWe := Finset.notMem_erase W Y
    have e0 : insert W Y = insert W (Y.erase W) := by
      by_cases h : W ∈ Y
      · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
      · rw [Finset.erase_eq_of_notMem h]
    have hZ := ZZ_pos n k p (Y.erase W)
    have hd := dW_nonneg n k p (Y.erase W) W
    have e1 : ZZ n k p (insert W (Y.erase W)) = ZZ n k p (Y.erase W) * (1 + dW n k p (Y.erase W) W) := by
      have : ZZ n k p (insert W (Y.erase W)) = ZZ n k p (Y.erase W)
          + inc (m0 n p) (wt n k p) (Y.erase W) W := flZ_insert _ hWe
      rw [this]; unfold dW; field_simp
    rw [e0, e1, Real.log_mul hZ.ne' (by linarith)]; ring
  rw [h1]
  have h2 : 0 ≤ EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2) :=
    pe_nonneg hr fun Y _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ h2
  nlinarith

/-- Crude bounds for the other layers. -/
theorem esL_crude (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    esL n k p u ≤ v3Mu n p u * price n k p u ^ 2 := by
  have hr := S.prob01
  have hP := priced_wt S.saddleFacts S.m0_le_mStar'
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W
        * EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2)
      ≤ (1 - p) ^ (u.choose 2) * price n k p u ^ 2 := by
    intro W hW
    have hWc := (Finset.mem_powersetCard.mp hW).2
    have hWΛ : W ∈ labels n (v3ACut n p) := by
      rw [labels_eq_setsOf]; exact mem_setsOf.mpr (hWc ▸ hu)
    have h2 : EI n p (fun Y => Real.log (1 + dW n k p (Y.erase W) W) ^ 2) ≤ price n k p u ^ 2 := by
      unfold EI
      rw [← pe_const (labels n (v3ACut n p)) (lr p) (price n k p u ^ 2)]
      refine pe_mono hr fun Y hY => ?_
      have hY' : Y.erase W ⊆ labels n (v3ACut n p) := (Finset.erase_subset _ _).trans hY
      have hd := dW_nonneg n k p (Y.erase W) W
      have hZ := ZZ_pos n k p (Y.erase W)
      refine pow_le_pow_left₀ (Real.log_nonneg (by linarith)) ?_ 2
      rw [Real.log_le_iff_le_exp (by linarith)]
      have h3 : inc (m0 n p) (wt n k p) (Y.erase W) W
          ≤ (Real.exp (price n k p W.card) - 1) * ZZ n k p (Y.erase W) := inc_le hP hY' hWΛ
      have h4 : dW n k p (Y.erase W) W ≤ Real.exp (price n k p W.card) - 1 := by
        unfold dW; rw [div_le_iff₀ hZ]; exact h3
      rw [hWc] at h4; linarith
    have e : lr p W = (1 - p) ^ (u.choose 2) := by unfold lr; rw [hWc]
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith [S.hp1]) _)
  unfold esL
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold v3Mu; ring

/-- **Lemma 16.1, variance clause**: `Var_I(𝔉_k^∘) ≤ ∑_u μ_u P_u² ≤ n^{1.003}`. -/
theorem var_prices (S : SZ n k p) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y))
        ≤ ∑ u ∈ sz n p, v3Mu n p u * price n k p u ^ 2 ∧
      ∑ u ∈ sz n p, v3Mu n p u * price n k p u ^ 2 ≤ (n : ℝ) ^ (1003 / 1000 : ℝ) := by
  refine ⟨S.var_esL.trans (Finset.sum_le_sum fun u hu => S.esL_crude hu), ?_⟩
  have hL := S.hL
  have h1 : ∀ u ∈ sz n p, v3Mu n p u * price n k p u ^ 2 ≤ 3 * v3L n * (n * Real.exp (v3L n / 500)) := by
    intro u hu
    obtain ⟨p0, p1, p2⟩ := S.price_bounds' (k := k) hu
    have hmu := v3Mu_nonneg n u S.hp1.le
    calc _ = price n k p u * (v3Mu n p u * price n k p u) := by ring
      _ ≤ _ := mul_le_mul p1 p2 (mul_nonneg hmu p0) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((sz n p).card : ℝ) ≤ 3 := by unfold sz; exact_mod_cast Finset.card_le_three
  have h2 : 9 * v3L n ≤ Real.exp (v3L n / 2000) := by
    have h3 := S.Lpow (i := 2) (by norm_num)
    refine le_trans ?_ (h3.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [sq]; gcongr; linarith
  have e : (n : ℝ) ^ (1003 / 1000 : ℝ) = Real.exp (v3L n * (1003 / 1000)) := by
    rw [Real.rpow_def_of_pos S.n_pos]; rfl
  rw [e]
  have hn := S.n_pos
  calc _ ≤ 3 * (3 * v3L n * (n * Real.exp (v3L n / 500))) := by gcongr
    _ = 9 * v3L n * (n * Real.exp (v3L n / 500)) := by ring
    _ ≤ Real.exp (v3L n / 2000) * (n * Real.exp (v3L n / 500)) := by gcongr
    _ = Real.exp (v3L n / 2000 + (v3L n + v3L n / 500)) := by
        rw [Real.exp_add, Real.exp_add (v3L n), S.exp_L]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-! ### Part 3: The window for one triple -/

/-- `P = T u² / n` and `h_P = log P / P`. -/
noncomputable def PPu (n : ℕ) (p : ℝ) (u : ℕ) : ℝ := v3TwoLayerT n p * (u : ℝ) ^ 2 / n

noncomputable def hPu (n : ℕ) (p : ℝ) (u : ℕ) : ℝ := Real.log (PPu n p u) / PPu n p u

/-- The window (15) for one triple, with explicit margins. -/
structure Win (n : ℕ) (p : ℝ) (u : ℕ) : Prop where
  hP : Real.exp 10 ≤ PPu n p u
  lo : v3TwoLayerT n p * hPu n p u ≤ v3Mu n p u
  hi : v3Mu n p u * Real.sqrt (hPu n p u) ≤ v3TwoLayerT n p

theorem u_facts (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    (10 : ℝ) ≤ u ∧ (u : ℝ) ≤ v3L n ^ 3 ∧ v3L n ≤ n / (u : ℝ) ^ 2 ∧
      Real.exp (99 / 100 * v3L n) ≤ n / (u : ℝ) ^ 2 := by
  have h1 := S.sz_loc hu
  have h2 := S.s_bounds.1
  have h3 := S.s0_big
  have h4 := S.hH
  have hu10 : (10 : ℝ) ≤ u := by linarith [h1.1]
  have hu3 : (u : ℝ) ≤ v3L n ^ 3 :=
    (show (u : ℝ) ≤ v3ACut n p by exact_mod_cast sz_le hu).trans S.a_le_cube
  have hL := S.L_pos
  have hu0 : (0 : ℝ) < (u : ℝ) ^ 2 := by positivity
  have h5 : (u : ℝ) ^ 2 ≤ v3L n ^ 6 := by
    calc _ ≤ (v3L n ^ 3) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨hu10, hu3, ?_, ?_⟩
  · rw [le_div_iff₀ hu0]
    calc _ ≤ v3L n * v3L n ^ 6 := by gcongr
      _ = v3L n ^ 7 := by ring
      _ ≤ _ := S.Lpow_n (by norm_num)
  · rw [le_div_iff₀ hu0]
    calc _ ≤ Real.exp (99 / 100 * v3L n) * Real.exp (v3L n / 10 ^ 20) := by
          gcongr; exact h5.trans (S.Lpow (by norm_num))
      _ ≤ _ := by
          rw [← Real.exp_add, ← S.exp_L]; exact Real.exp_le_exp.mpr (by linarith)

theorem Win.basic {u : ℕ} (W : Win n p u) :
    0 < PPu n p u ∧ 10 ≤ Real.log (PPu n p u) ∧ 0 < hPu n p u ∧ hPu n p u ≤ 1 ∧
      2 ≤ Real.log (1 / hPu n p u) ∧ Real.log (1 / hPu n p u) ≤ Real.log (PPu n p u) ∧
      1 / hPu n p u ≤ PPu n p u := by
  have h0 : 0 < PPu n p u := (Real.exp_pos _).trans_le W.hP
  have hl : 10 ≤ Real.log (PPu n p u) := (Real.le_log_iff_exp_le h0).mpr W.hP
  have hh : 0 < hPu n p u := by unfold hPu; positivity
  have h1 : 1 / hPu n p u = PPu n p u / Real.log (PPu n p u) := by unfold hPu; rw [one_div_div]
  have h2 : 1 / hPu n p u ≤ PPu n p u := by rw [h1]; exact div_le_self h0.le (by linarith)
  -- `log x ≤ 2 √x`, so `x / log x ≥ √x / 2 ≥ e²`
  have h3 : Real.exp 2 ≤ 1 / hPu n p u := by
    rw [h1, le_div_iff₀ (by linarith)]
    have h4 := log_le_two_sqrt h0
    have h5 : Real.exp 5 ≤ Real.sqrt (PPu n p u) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_natCast_mul]; refine le_trans (Real.exp_le_exp.mpr ?_) W.hP; norm_num
    have h6 : Real.exp 5 = Real.exp 2 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
    have h7 : 2 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have h8 := Real.mul_self_sqrt h0.le
    have h9 : 2 * Real.exp 2 ≤ Real.sqrt (PPu n p u) := by
      refine le_trans ?_ h5; rw [h6]; have := Real.exp_pos (2 : ℝ); nlinarith
    have := Real.sqrt_nonneg (PPu n p u)
    calc Real.exp 2 * Real.log (PPu n p u) ≤ Real.exp 2 * (2 * Real.sqrt (PPu n p u)) := by gcongr
      _ = 2 * Real.exp 2 * Real.sqrt (PPu n p u) := by ring
      _ ≤ Real.sqrt (PPu n p u) * Real.sqrt (PPu n p u) := by gcongr
      _ = _ := h8
  have h4 : 0 < 1 / hPu n p u := by positivity
  refine ⟨h0, hl, hh, ?_, ?_, Real.log_le_log h4 h2, h2⟩
  · have h5 : 1 ≤ 1 / hPu n p u := (Real.one_le_exp (by norm_num)).trans h3
    rwa [le_div_iff₀ hh, one_mul] at h5
  · rw [Real.le_log_iff_exp_le h4]; exact h3

theorem Win.Th {u : ℕ} (S : SZ n k p) (hu : u ∈ sz n p) (W : Win n p u) :
    v3TwoLayerT n p * hPu n p u = n / (u : ℝ) ^ 2 * Real.log (PPu n p u) ∧
      v3L n ≤ v3TwoLayerT n p * hPu n p u ∧
      Real.exp (99 / 100 * v3L n) ≤ v3TwoLayerT n p * hPu n p u := by
  obtain ⟨h0, hl, -⟩ := W.basic
  obtain ⟨u1, -, u3, u4⟩ := S.u_facts hu
  have hT := S.T_pos
  have hn := S.n_pos
  have e : v3TwoLayerT n p * hPu n p u = n / (u : ℝ) ^ 2 * Real.log (PPu n p u) := by
    unfold hPu
    have h1 : PPu n p u ≠ 0 := h0.ne'
    have h2 : v3TwoLayerT n p = n / (u : ℝ) ^ 2 * PPu n p u := by unfold PPu; field_simp
    nth_rewrite 1 [h2]; field_simp
  have h3 : n / (u : ℝ) ^ 2 ≤ n / (u : ℝ) ^ 2 * Real.log (PPu n p u) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨e, by rw [e]; exact u3.trans h3, by rw [e]; exact u4.trans h3⟩

/-- **The crowding bound**: `E⟨|M_u|⟩ ≤ 9 T h_P` in the window. -/
theorem usd_window (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) (W : Win n p u) :
    EI n p (usd n k p u) ≤ 9 * (v3TwoLayerT n p * hPu n p u) := by
  obtain ⟨h0, hl, hh, hh1, hl2, hl3, -⟩ := W.basic
  obtain ⟨e, t1, -⟩ := Win.Th S hu W
  obtain ⟨u1, -, -, -⟩ := S.u_facts hu
  have hL := S.hL
  have hn := S.n_pos
  have hT := S.T_pos
  have hmu := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  set y := v3TwoLayerT n p * hPu n p u with hy
  have hy0 : 0 < y := by positivity
  set r := ⌈8 * y⌉₊ with hr
  have r1 : 8 * y ≤ r := Nat.le_ceil _
  have r2 : (r : ℝ) < 8 * y + 1 := Nat.ceil_lt_add_one (by positivity)
  have r0 : (0 : ℝ) < r := by linarith
  have hpk := S.pack_sum u r
  have hinv : Real.log (1 / hPu n p u) = -Real.log (hPu n p u) := by rw [one_div, Real.log_inv]
  have hbr : 1 + Real.log (v3Mu n p u) - Real.log r - (u : ℝ) ^ 2 * (r - 1) / (2 * n) ≤ -1 := by
    have h1 : Real.log (v3Mu n p u) ≤ Real.log (v3TwoLayerT n p) + 1 / 2 * Real.log (1 / hPu n p u) := by
      have h2 := Real.log_le_log (mul_pos hmu (Real.sqrt_pos.mpr hh)) W.hi
      rw [Real.log_mul hmu.ne' (Real.sqrt_pos.mpr hh).ne', Real.log_sqrt hh.le] at h2
      rw [hinv]; linarith
    have h2 : Real.log (v3TwoLayerT n p) - Real.log (1 / hPu n p u) + 2 ≤ Real.log r := by
      have h3 := Real.log_le_log (by positivity) r1
      rw [hy, Real.log_mul (by norm_num) (by positivity), Real.log_mul hT.ne' hh.ne'] at h3
      have h4 : 2 ≤ Real.log 8 := by
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        rw [this]; linarith [Real.log_two_gt_d9]
      rw [hinv]; linarith
    have h3 : 4 * Real.log (PPu n p u) - 1 ≤ (u : ℝ) ^ 2 * (r - 1) / (2 * n) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : (u : ℝ) ^ 2 * y = n * Real.log (PPu n p u) := by rw [e]; field_simp
      have h5 : (u : ℝ) ^ 2 ≤ n := by
        have := (S.u_facts hu).2.2.1
        have h6 : (0 : ℝ) < (u : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ h6] at this; nlinarith
      have h7 : (u : ℝ) ^ 2 * (8 * y - 1) ≤ (u : ℝ) ^ 2 * (r - 1) := by gcongr
      nlinarith
    linarith
  have hS : ∑ M ∈ mt n {u} r, prM p M ≤ Real.exp (-r) := by
    refine hpk.trans ?_
    have h1 : v3Mu n p u ^ r / (r.factorial : ℝ) ≤ Real.exp (r * (1 + Real.log (v3Mu n p u) - Real.log r)) := by
      have h2 := Real.pow_div_factorial_le_exp (r : ℝ) r0.le r
      have h3 : Real.exp (r * (1 + Real.log (v3Mu n p u) - Real.log r))
          = Real.exp r * (v3Mu n p u ^ r / (r : ℝ) ^ r) := by
        have : (r : ℝ) * (1 + Real.log (v3Mu n p u) - Real.log r)
            = r + (r * Real.log (v3Mu n p u) - r * Real.log r) := by ring
        rw [this, Real.exp_add, Real.exp_sub, Real.exp_natCast_mul, Real.exp_natCast_mul,
          Real.exp_log hmu, Real.exp_log r0]
      rw [h3]
      have hrr : (0 : ℝ) < (r : ℝ) ^ r := by positivity
      calc v3Mu n p u ^ r / (r.factorial : ℝ)
          = (r : ℝ) ^ r / (r.factorial : ℝ) * (v3Mu n p u ^ r / (r : ℝ) ^ r) := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ Real.exp (r * (1 + Real.log (v3Mu n p u) - Real.log r))
          * Real.exp (-((u : ℝ) ^ 2 * (r * (r - 1)) / (2 * n))) := by gcongr
      _ = Real.exp (r * (1 + Real.log (v3Mu n p u) - Real.log r - (u : ℝ) ^ 2 * (r - 1) / (2 * n))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hS2 : (n : ℝ) * ∑ M ∈ mt n {u} r, prM p M ≤ 1 := by
    calc _ ≤ (n : ℝ) * Real.exp (-r) := by gcongr
      _ = Real.exp (v3L n - r) := by rw [sub_eq_add_neg, Real.exp_add, S.exp_L]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have := S.usd_le u r hu
  linarith

/-- The collapse factor. -/
noncomputable def colF (n : ℕ) (p : ℝ) (u : ℕ) : ℝ :=
  64 * (v3Mu n p u * Real.sqrt (hPu n p u) / v3TwoLayerT n p)
    + 8 * (v3TwoLayerT n p * hPu n p u / v3Mu n p u)
    + 128 * Real.sqrt (v3TwoLayerT n p * hPu n p u / v3Mu n p u)

theorem esL_window (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) (W : Win n p u) :
    esL n k p u ≤ 4 * 10 ^ 8 * colF n p u * lay n k p u := by
  obtain ⟨h0, hl, hh, hh1, hl2, hl3, -⟩ := W.basic
  have hT := S.T_pos
  have hmu := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  have hd := S.dem_T hu
  have hρ := S.rho_pos hu
  set ℓ := Real.log (1 / hPu n p u) with hℓ
  have h1 := S.esL_crowd hu hl2
  have hexp : Real.exp (-ℓ) = hPu n p u := by
    rw [hℓ, one_div, Real.log_inv, neg_neg, Real.exp_log hh]
  rw [hexp] at h1
  have h2 := S.usd_window hu W
  have h3 : esL n k p u ≤ 356 * (v3TwoLayerT n p * hPu n p u * ℓ ^ 2) := by
    refine h1.trans ?_
    have h4 : 4 * EI n p (usd n k p u) + 8 * dem n k p u * hPu n p u
        ≤ 356 * (v3TwoLayerT n p * hPu n p u) := by
      have : 8 * dem n k p u * hPu n p u ≤ 8 * (40 * v3TwoLayerT n p) * hPu n p u := by
        gcongr; exact hd.2
      linarith
    calc _ ≤ ℓ ^ 2 * (356 * (v3TwoLayerT n p * hPu n p u)) := by gcongr
      _ = _ := by ring
  set ϱ := v3TwoLayerT n p / v3Mu n p u with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hw := window_ratio hϱ0 hh hh1 (by
    rw [hϱ, div_mul_eq_mul_div, div_le_one hmu]; exact W.lo)
  have h5 : Real.log (1 + ϱ) ≤ 1000 * Real.log (1 + rho n k p u) := by
    have h6 : ϱ / 1000 ≤ rho n k p u := by
      rw [rho_eq, hϱ, div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right hd.1 hmu.le
    have h7 := fl_log_one_add_mul_le (x := ϱ / 1000) (c := 1000) (by positivity) (by norm_num)
    rw [show 1000 * (ϱ / 1000) = ϱ by ring] at h7
    refine h7.trans ?_
    gcongr
  have h8 : Real.log (1 + ϱ) ^ 2 ≤ 10 ^ 6 * Real.log (1 + rho n k p u) ^ 2 := by
    have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h5 2
    linarith [this, show (1000 * Real.log (1 + rho n k p u)) ^ 2
      = 10 ^ 6 * Real.log (1 + rho n k p u) ^ 2 by ring]
  have hc : 64 * (Real.sqrt (hPu n p u) / ϱ) + 8 * (ϱ * hPu n p u) + 128 * Real.sqrt (ϱ * hPu n p u)
      = colF n p u := by
    unfold colF
    have e1 : Real.sqrt (hPu n p u) / ϱ = v3Mu n p u * Real.sqrt (hPu n p u) / v3TwoLayerT n p := by
      rw [hϱ]; field_simp
    have e2 : ϱ * hPu n p u = v3TwoLayerT n p * hPu n p u / v3Mu n p u := by rw [hϱ]; ring
    rw [e1, e2]
  rw [hc] at hw
  have hc0 : 0 ≤ colF n p u := by unfold colF; positivity
  have e3 : v3TwoLayerT n p * hPu n p u * ℓ ^ 2 = v3Mu n p u * (ϱ * hPu n p u * ℓ ^ 2) := by
    rw [hϱ]; field_simp
  calc _ ≤ _ := h3
    _ = 356 * (v3Mu n p u * (ϱ * hPu n p u * ℓ ^ 2)) := by rw [e3]
    _ ≤ 356 * (v3Mu n p u * (colF n p u * (10 ^ 6 * Real.log (1 + rho n k p u) ^ 2))) := by
        have hw2 := hw.trans (mul_le_mul_of_nonneg_left h8 hc0)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2 hmu.le) (by norm_num)
    _ = 356 * 10 ^ 6 * (colF n p u * lay n k p u) := by unfold lay; ring
    _ ≤ 4 * 10 ^ 8 * (colF n p u * lay n k p u) := by
        have := mul_nonneg hc0 (S.lay_nonneg (k := k) u)
        nlinarith
    _ = _ := by ring

/-- A layer whose mean is far from `n` contributes a small power of `n`. -/
theorem esL_far (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p)
    (h : Real.log (v3Mu n p u) ≤ 2 / 100 * v3L n ∨ 197 / 100 * v3L n ≤ Real.log (v3Mu n p u)) :
    esL n k p u ≤ Real.exp (4 / 100 * v3L n) := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hmu := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  obtain ⟨p0, p1, -⟩ := S.price_bounds hu
  refine (S.esL_crude hu).trans ?_
  have hsmall : 9 * v3L n ^ 2 ≤ Real.exp (1 / 100 * v3L n) := by
    have h1 := S.Lpow (i := 3) (by norm_num)
    refine le_trans ?_ (h1.trans (Real.exp_le_exp.mpr (by linarith)))
    have : v3L n ^ 3 = v3L n * v3L n ^ 2 := by ring
    rw [this]; gcongr; linarith
  rcases h with h | h
  · have h1 : v3Mu n p u ≤ Real.exp (2 / 100 * v3L n) := by
      rw [← Real.exp_log hmu]; exact Real.exp_le_exp.mpr h
    calc _ ≤ Real.exp (2 / 100 * v3L n) * (3 * v3L n) ^ 2 := by gcongr
      _ = Real.exp (2 / 100 * v3L n) * (9 * v3L n ^ 2) := by ring
      _ ≤ Real.exp (2 / 100 * v3L n) * Real.exp (1 / 100 * v3L n) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  · have h1 : Real.exp (197 / 100 * v3L n) ≤ v3Mu n p u := by
      rw [← Real.exp_log hmu]; exact Real.exp_le_exp.mpr h
    have h2 := (S.price_factor hu).1
    have h3 : price n k p u ≤ 2 * rho n k p u * Real.exp (v3L n / 500) := by
      linarith [Real.add_one_le_exp (price n k p u)]
    have hd0 := S.dem_pos u
    have hd : dem n k p u ≤ 40 * Real.exp (v3L n) := by
      rw [S.exp_L]; refine (S.dem_T hu).2.trans ?_; have := S.T_ge.2; linarith
    have h4 : v3Mu n p u * (2 * rho n k p u * Real.exp (v3L n / 500)) ^ 2
        = 4 * dem n k p u ^ 2 * Real.exp (v3L n / 250) / v3Mu n p u := by
      have : Real.exp (v3L n / 250) = Real.exp (v3L n / 500) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [this, rho_eq]; field_simp; norm_num
    calc _ ≤ v3Mu n p u * (2 * rho n k p u * Real.exp (v3L n / 500)) ^ 2 := by gcongr
      _ = _ := h4
      _ ≤ 4 * (40 * Real.exp (v3L n)) ^ 2 * Real.exp (v3L n / 250) / Real.exp (197 / 100 * v3L n) := by
          gcongr
      _ = 6400 * Real.exp (2 * v3L n + v3L n / 250 - 197 / 100 * v3L n) := by
          have e40 : Real.exp (2 * v3L n) = Real.exp (v3L n) ^ 2 := by
            rw [← Real.exp_natCast_mul]; norm_num
          rw [Real.exp_sub, Real.exp_add, e40]; ring
      _ ≤ Real.exp (5 / 1000 * v3L n) * Real.exp (2 * v3L n + v3L n / 250 - 197 / 100 * v3L n) := by
          gcongr; linarith [Real.add_one_le_exp (5 / 1000 * v3L n)]
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- **The variance collapses in the window**: (185), (196) and the bounds for the other two layers. -/
theorem var_window (S : SZ n k p) {u : ℕ} (hu : u = v3ACut n p ∨ u = v3ACut n p - 1) (W : Win n p u) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y)) / AA n k p ^ 2
      ≤ 4 * 10 ^ 8 * colF n p u + 2 * Real.exp (-(4 / 10 * v3L n)) := by
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  have hL0 := S.L_pos
  have hL := S.hL
  have hA := S.AA_pos
  have hu' : u ∈ sz n p := by rcases hu with h | h <;> simp [sz, h]
  have hmu := S.mu_pos ((sz_le hu').trans S.aCut_loc.2.2.2)
  have hT := S.T_pos
  obtain ⟨h0, hl, hh, hh1, hl2, hl3, hl4⟩ := W.basic
  have hTh := (Win.Th S hu' W).2.2
  have hlo : 99 / 100 * v3L n ≤ Real.log (v3Mu n p u) :=
    (Real.le_log_iff_exp_le hmu).mpr (hTh.trans W.lo)
  have hc0 : 0 ≤ colF n p u := by unfold colF; positivity
  have hv := S.var_esL (k := k)
  unfold sz at hv
  rw [Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]), Finset.sum_singleton] at hv
  have m1 := abs_le.mp (S.mu_next (r := 1) (by norm_num))
  have m2 := abs_le.mp (S.mu_next (r := 2) le_rfl)
  push_cast at m1 m2
  have f2 := S.esL_far (k := k) (u := v3ACut n p - 2) (by simp [sz])
  have f1 := S.esL_far (k := k) (u := v3ACut n p - 1) (by simp [sz])
  have f0 := S.esL_far (k := k) (u := v3ACut n p) (by simp [sz])
  have hAsq := S.AA_sq (k := k)
  have l0 := S.lay_nonneg (k := k) (v3ACut n p)
  have l1 := S.lay_nonneg (k := k) (v3ACut n p - 1)
  have hw := S.esL_window hu' W
  have hsmall : 2 * Real.exp (4 / 100 * v3L n) ≤ 2 * Real.exp (-(4 / 10 * v3L n)) * AA n k p ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le S.AA_ge 2
    calc 2 * Real.exp (4 / 100 * v3L n)
        ≤ 2 * (Real.exp (-(4 / 10 * v3L n)) * Real.exp (24 / 100 * v3L n) ^ 2) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          gcongr; push_cast; linarith
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  rw [div_le_iff₀ (by positivity), add_mul]
  rcases hu with rfl | rfl
  · have g1 := f1 (Or.inr (by linarith [m1.1]))
    have g2 := f2 (Or.inr (by linarith [m2.1]))
    have g3 : 4 * 10 ^ 8 * colF n p (v3ACut n p) * lay n k p (v3ACut n p)
        ≤ 4 * 10 ^ 8 * colF n p (v3ACut n p) * AA n k p ^ 2 := by gcongr; linarith
    linarith
  · -- the upper bound on `μ_{a-1}` makes `μ_a` a small power of `n`
    have hup : Real.log (v3Mu n p (v3ACut n p - 1)) ≤ 101 / 100 * v3L n := by
      obtain ⟨u1, u2, -, -⟩ := S.u_facts hu'
      have h1 := Real.log_le_log (mul_pos hmu (Real.sqrt_pos.mpr hh)) W.hi
      rw [Real.log_mul hmu.ne' (Real.sqrt_pos.mpr hh).ne', Real.log_sqrt hh.le] at h1
      have h2 : Real.log (v3TwoLayerT n p) ≤ v3L n := Real.log_le_log hT S.T_ge.2
      have h3 : Real.log (PPu n p (v3ACut n p - 1)) ≤ 6 * Real.log (v3L n) := by
        have h4 : PPu n p (v3ACut n p - 1) ≤ v3L n ^ 6 := by
          unfold PPu
          rw [div_le_iff₀ S.n_pos]
          calc _ ≤ (n : ℝ) * (v3L n ^ 3) ^ 2 := by gcongr; exact S.T_ge.2
            _ = _ := by ring
        have h5 := Real.log_le_log h0 h4
        rw [Real.log_pow] at h5; push_cast at h5; exact h5
      have h4 : Real.log (1 / hPu n p (v3ACut n p - 1)) = -Real.log (hPu n p (v3ACut n p - 1)) := by
        rw [one_div, Real.log_inv]
      have h5 := S.logL
      linarith
    have g0 := f0 (Or.inl (by linarith [m1.1]))
    have g2 := f2 (Or.inr (by linarith [m2.1, m1.2]))
    have g3 : 4 * 10 ^ 8 * colF n p (v3ACut n p - 1) * lay n k p (v3ACut n p - 1)
        ≤ 4 * 10 ^ 8 * colF n p (v3ACut n p - 1) * AA n k p ^ 2 := by gcongr; linarith
    linarith

end SZ

/-! ### Part 4: Collapse along sequences -/

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ}

/-- If the variance under independent labels is `o(A²)`, then `(𝔉_k - E 𝔉_k) / A → 0` in probability. -/
theorem collapse_of_var (Q : CSeq N K P)
    (hvar : Tendsto (fun j => prodVar (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
      (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y)) / SZ.AA (N j) (K j) (P j) ^ 2) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => η * SZ.AA (N j) (K j) (P j)
      < |F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))|)) atTop (𝓝 0) := by
  have hA1 : ∀ j, 1 ≤ SZ.AA (N j) (K j) (P j) := fun j =>
    (Real.one_le_exp (by have := (Q.S j).L_pos; positivity)).trans (Q.S j).AA_ge
  let X : ∀ j, Finset (Finset (Fin (N j))) → ℝ := fun j Y =>
    (Real.log (SZ.ZZ (N j) (K j) (P j) Y) - mI (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j)
  let X' : ∀ j, SimpleGraph (Fin (N j)) → ℝ := fun j G =>
    (Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j)
  have hκ : Tendsto (fun j => (N j : ℝ) ^ (5 / 1000 : ℝ) / SZ.AA (N j) (K j) (P j)) atTop (𝓝 0) :=
    Q.div_AA (f := fun j => (N j : ℝ) ^ (5 / 1000 : ℝ)) (fun j => by positivity) fun j => by
      rw [npow (Q.S j)]
      refine Real.exp_le_exp.mpr ?_
      have := (Q.S j).L_pos; linarith
  have hT : ∀ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ 2 g → (∀ z, |deriv g z| ≤ c) →
      (∀ z, |deriv (deriv g) z| ≤ c) → ∀ j,
      |Ew (gnpWeight (N j) (P j)) (fun ω => g (X' j ω)) - Ew (lw (N j) (P j)) (fun ω => g (X j ω))|
        ≤ 2 * c * ((N j : ℝ) ^ (5 / 1000 : ℝ) / SZ.AA (N j) (K j) (P j)) := by
    intro g c hg h1 h2 j
    obtain ⟨g1, g2, g3⟩ := scaled_test hg h1 h2 (mI (N j) (K j) (P j)) (hA1 j)
    have h3 := (Q.S j).transfer g1 g2 g3
    rw [listExp_eq (Q.S j).a_nat] at h3
    rw [Ew_lw]
    refine h3.trans (le_of_eq ?_)
    ring
  -- Chebyshev under independent labels
  have hch : ∀ t > 0, Tendsto (fun j => Pw (lw (N j) (P j)) (fun Y => t < |X j Y|)) atTop (𝓝 0) := by
    intro t ht
    have h1 := hvar.div_const (t ^ 2)
    rw [zero_div] at h1
    refine squeeze_zero (fun j => Pw_nonneg (Q.S j).lw_isPW _) (fun j => ?_) h1
    have hA := (Q.S j).AA_pos
    refine (Pw_cheb (Q.S j).lw_isPW _ ht).trans (div_le_div_of_nonneg_right (le_of_eq ?_) (by positivity))
    rw [Ew_lw, prodVar_eq, eq_div_iff (by positivity)]
    unfold SZ.EI
    rw [mul_comm, ← pe_mul]
    refine pe_congr fun Y _ => ?_
    simp only [X]
    change _ = (_ - mI (N j) (K j) (P j)) ^ 2
    field_simp
  -- one-sided smooth tests
  obtain ⟨g, c, g1, g2, g3, g4, g5, g6⟩ := exists_step (η / 4) (show 0 < η / 4 by linarith)
  obtain ⟨f, d, f1, f2, f3, f4, f5, f6⟩ := exists_step (-(η / 2)) (show 0 < η / 4 by linarith)
  have hup : ∀ j, Pw (gnpWeight (N j) (P j)) (fun G => η / 2 < |X' j G|)
      ≤ 2 * Pw (lw (N j) (P j)) (fun Y => η / 8 < |X j Y|)
        + (2 * c + 2 * d) * ((N j : ℝ) ^ (5 / 1000 : ℝ) / SZ.AA (N j) (K j) (P j)) := by
    intro j
    have w1 := (Q.S j).gw_isPW
    have w2 := (Q.S j).lw_isPW
    have a1 := (abs_le.mp (hT g c g1 g2 g3 j)).1
    have a2 := (abs_le.mp (hT f d f1 f2 f3 j)).2
    have b1 : Pw (gnpWeight (N j) (P j)) (fun G => η / 2 < |X' j G|)
        ≤ (1 - Ew (gnpWeight (N j) (P j)) (fun ω => g (X' j ω)))
          + Ew (gnpWeight (N j) (P j)) (fun ω => f (X' j ω)) := by
      have e : (1 - Ew (gnpWeight (N j) (P j)) (fun ω => g (X' j ω)))
          + Ew (gnpWeight (N j) (P j)) (fun ω => f (X' j ω))
          = Ew (gnpWeight (N j) (P j)) (fun ω => (1 - g (X' j ω)) + f (X' j ω)) := by
        unfold Ew
        nth_rewrite 1 [← w1.one]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e, Pw_eq]
      refine Ew_mono w1 fun ω => ?_
      split_ifs with hc
      · rcases lt_abs.mp hc with h | h
        · rw [g6 _ (by linarith)]; linarith [(f4 (X' j ω)).1]
        · rw [f5 _ (by linarith)]; linarith [(g4 (X' j ω)).2]
      · linarith [(f4 (X' j ω)).1, (g4 (X' j ω)).2]
    have b2 : 1 - Ew (lw (N j) (P j)) (fun ω => g (X j ω))
        ≤ Pw (lw (N j) (P j)) (fun Y => η / 8 < |X j Y|) := by
      have e : 1 - Ew (lw (N j) (P j)) (fun ω => g (X j ω))
          = Ew (lw (N j) (P j)) (fun ω => 1 - g (X j ω)) := by
        unfold Ew
        nth_rewrite 1 [← w2.one]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e, Pw_eq]
      refine Ew_mono w2 fun ω => ?_
      split_ifs with hc
      · linarith [(g4 (X j ω)).1]
      · rw [g5 _ (by linarith [(abs_le.mp (not_lt.mp hc)).2])]; norm_num
    have b3 : Ew (lw (N j) (P j)) (fun ω => f (X j ω)) ≤ Pw (lw (N j) (P j)) (fun Y => η / 8 < |X j Y|) := by
      rw [Pw_eq]
      refine Ew_mono w2 fun ω => ?_
      split_ifs with hc
      · exact (f4 _).2
      · rw [f6 _ (by linarith [(abs_le.mp (not_lt.mp hc)).1])]
    linarith
  have hX' : Tendsto (fun j => Pw (gnpWeight (N j) (P j)) (fun G => η / 2 < |X' j G|)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => Pw_nonneg (Q.S j).gw_isPW _) hup ?_
    simpa using ((hch (η / 8) (by linarith)).const_mul 2).add (hκ.const_mul (2 * c + 2 * d))
  have hfin := hX'.add (Q.phi_F_close (η / 2) (by linarith))
  rw [add_zero] at hfin
  refine squeeze_zero (fun j => Pw_nonneg (Q.S j).gw_isPW _) (fun j => ?_) hfin
  refine le_trans ?_ (Pw_union (Q.S j).gw_isPW _ _)
  refine Pw_mono (Q.S j).gw_isPW fun G hG => ?_
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  obtain ⟨c1, c2⟩ := hc
  have hA := (Q.S j).AA_pos
  have h1 : |(F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))) / SZ.AA (N j) (K j) (P j)| ≤ η := by
    have h2 := abs_sub_abs_le_abs_sub
      ((F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))) / SZ.AA (N j) (K j) (P j)) (X' j G)
    rw [abs_sub_comm] at h2
    simp only [X'] at h2 c1
    linarith
  rw [abs_div, abs_of_pos hA, div_le_iff₀ hA] at h1
  linarith

/-- **Theorem 1.12(a), logarithmic side.** Let `u_j ∈ {α₊, α₊ - 1}` and `P = T u² / n`, `h_P = log P / P`.
If `P → ∞`, `μ_u / (T h_P) → ∞` and `μ_u √h_P / T → 0`, then `(𝔉_k - E_p 𝔉_k) / A → 0` in probability
under `G(n, p)`, for every sequence of integers `k` in the band. -/
theorem collapse (Q : CSeq N K P) {u : ℕ → ℕ}
    (hu : ∀ j, u j = v3ACut (N j) (P j) ∨ u j = v3ACut (N j) (P j) - 1)
    (h1 : Tendsto (fun j => SZ.PPu (N j) (P j) (u j)) atTop atTop)
    (h2 : Tendsto (fun j => v3Mu (N j) (P j) (u j) / (v3TwoLayerT (N j) (P j) * SZ.hPu (N j) (P j) (u j)))
      atTop atTop)
    (h3 : Tendsto (fun j => v3Mu (N j) (P j) (u j) * Real.sqrt (SZ.hPu (N j) (P j) (u j))
      / v3TwoLayerT (N j) (P j)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => η * SZ.AA (N j) (K j) (P j)
      < |F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))|)) atTop (𝓝 0) := by
  refine Q.collapse_of_var ?_ hη
  have hinv : Tendsto (fun j => v3TwoLayerT (N j) (P j) * SZ.hPu (N j) (P j) (u j)
      / v3Mu (N j) (P j) (u j)) atTop (𝓝 0) :=
    h2.inv_tendsto_atTop.congr fun j => by rw [Pi.inv_apply, inv_div]
  have hcol : Tendsto (fun j => SZ.colF (N j) (P j) (u j)) atTop (𝓝 0) := by
    have h4 := (Real.continuous_sqrt.tendsto _).comp hinv
    rw [Real.sqrt_zero] at h4
    simpa [SZ.colF, Function.comp_def] using
      ((h3.const_mul 64).add (hinv.const_mul 8)).add (h4.const_mul 128)
  have hb : Tendsto (fun j => 4 * 10 ^ 8 * SZ.colF (N j) (P j) (u j)
      + 2 * Real.exp (-(4 / 10 * v3L (N j)))) atTop (𝓝 0) := by
    simpa using (hcol.const_mul (4 * 10 ^ 8)).add
      ((Q.exp_neg_L (show (0 : ℝ) < 4 / 10 by norm_num)).const_mul 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun j =>
    div_nonneg (prodVar_nonneg (Q.S j).prob01 _) (by positivity)) ?_ hb
  filter_upwards [h1.eventually_ge_atTop (Real.exp 10), h2.eventually_ge_atTop 1,
    h3.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j j1 j2 j3
  have S := Q.S j
  have hT := S.T_pos
  have hP0 : 0 < SZ.PPu (N j) (P j) (u j) := (Real.exp_pos _).trans_le j1
  have hh : 0 < SZ.hPu (N j) (P j) (u j) := by
    unfold SZ.hPu
    have := Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10)).trans_le j1)
    positivity
  refine S.var_window (hu j) ⟨j1, ?_, ?_⟩
  · rwa [le_div_iff₀ (by positivity), one_mul] at j2
  · have j3' : v3Mu (N j) (P j) (u j) * Real.sqrt (SZ.hPu (N j) (P j) (u j))
        / v3TwoLayerT (N j) (P j) ≤ 1 := j3
    rwa [div_le_one hT] at j3'

end CSeq

end ChiGnpE2E.Corr
