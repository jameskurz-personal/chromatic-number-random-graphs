module

public import ChiGnpE2E.V3CorrPairExp
public import ChiGnpE2E.V3CorrLists
import Mathlib.Tactic

/-!
# Two Draws (`V3CorrDraws`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The fitting part of Lemma 16.3 of Paper 13 v4: the normalised fitting probability `𝒫_W` tends to `1` in mean
square (`Mid.Pf_ms`). The input is a **one-sided** estimate for two independent matchings from the quenched
measure: their uncovered sets do not intersect too much (`Mid.bad`). The numerator is the two-copy sum of
`V3CorrPairExp`; the denominator estimate is Lemma 16.2 for the sizes `α₊ - 1, α₊ - 2`.

The two-sided display (187) of the paper, with tolerance `n^{1 - η}` and a stretched exponential error, is not
stated here. The upper tail is all that the second moment of `𝒫_W` needs, because the pair factor increases with
the size of the intersection.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

theorem prod_le_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    refine mul_le_mul (h1 i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj)) fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      (Finset.prod_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)) ?_
    exact (h0 i (Finset.mem_insert_self _ _)).trans (h1 i (Finset.mem_insert_self _ _))

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The hypotheses of Lemma 16.3 for one triple. `κ` bounds the fitting price, `c` is the distance of the
phase from `κ` and from `1`. -/
structure Mid (n k : ℕ) (p κ c : ℝ) : Prop where
  hκ0 : 0 ≤ κ
  hκ1 : κ ≤ 1 / 100
  hc0 : 0 < c
  hc1 : c ≤ 1 / 100
  hQ : ∀ u ≤ v3ACut n p, (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (κ * v3L n)
  lo : (κ + c) * v3L n ≤ Real.log (v3Mu n p (v3ACut n p))
  hi : Real.log (v3Mu n p (v3ACut n p)) ≤ (1 - c) * v3L n
  poly : v3L n ^ 100 ≤ Real.exp (c / 100 * v3L n)
  hH : v3H p ≤ c / 1000 * v3L n

theorem Mid.Qm {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {u : ℕ} (hu : u ≤ v3ACut n p)
    {M : Finset (Finset (Fin n))} (hM : M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p))) :
    (Qfit n (n - (matchingVerts M).card) u)⁻¹ ≤ Real.exp (κ * v3L n) := by
  obtain ⟨hMΛ, -, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hVM : (matchingVerts M).card ≤ v3ACut n p * m0 n p :=
    (matchingVerts_card_le fun W hW => card_le_of_mem_labels (hMΛ hW)).trans (Nat.mul_le_mul_left _ hMc)
  refine le_trans (inv_anti₀ (S.Qinv_le hu).1 ?_) (D.hQ u hu)
  unfold Qfit
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.descFactorial_le _ (Nat.sub_le_sub_left hVM _)

/-- The threshold for `ψ`. -/
noncomputable def sgm (n : ℕ) (p : ℝ) : ℝ := n / (2 * v3ACut n p * v3L n)

/-- Quenched probability that the intersection of the uncovered sets of two draws is too large (upper tail only). -/
noncomputable def badQ (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) : ℝ :=
  (∑ M₁ ∈ matchingsIn (m0 n p) Y, ∑ M₂ ∈ matchingsIn (m0 n p) Y,
    if sgm n p < psi (matchingVerts M₁) M₂ then wt n k p M₁ * wt n k p M₂ else 0) / ZZ n k p Y ^ 2

theorem badQ_mem (n k : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) : 0 ≤ badQ n k p Y ∧ badQ n k p Y ≤ 1 := by
  have hZ := ZZ_pos n k p Y
  have hnn : ∀ M₁ M₂, 0 ≤ (if sgm n p < psi (matchingVerts M₁) M₂ then wt n k p M₁ * wt n k p M₂ else 0) :=
    fun M₁ M₂ => by
      have := wt_pos n k p M₁; have := wt_pos n k p M₂
      split_ifs <;> positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _) (sq_nonneg _), ?_⟩
  unfold badQ
  rw [div_le_one (by positivity)]
  have e : ZZ n k p Y ^ 2 = ∑ M₁ ∈ matchingsIn (m0 n p) Y, ∑ M₂ ∈ matchingsIn (m0 n p) Y,
      wt n k p M₁ * wt n k p M₂ := by
    rw [sq]; exact Finset.sum_mul_sum _ _ _ _
  rw [e]
  refine Finset.sum_le_sum fun M₁ _ => Finset.sum_le_sum fun M₂ _ => ?_
  have := wt_pos n k p M₁; have := wt_pos n k p M₂
  split_ifs
  · exact le_rfl
  · positivity

/-- The pair factor `(v₁₂)_u (n)_u / ((v₁)_u (v₂)_u)` when `ψ` is below the threshold. -/
theorem pair_factor (S : SZ n k p) {M₁ M₂ : Finset (Finset (Fin n))}
    (h1 : M₁ ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)))
    (h2 : M₂ ∈ matchingsIn (m0 n p) (labels n (v3ACut n p))) {u : ℕ} (hu : u ∈ sz n p)
    (hψ : psi (matchingVerts M₁) M₂ ≤ sgm n p) :
    (((matchingVerts M₁ ∪ matchingVerts M₂)ᶜ.card.choose u : ℕ) : ℝ)
      ≤ Real.exp (2 / v3L n) * (n.choose u : ℝ) * (Qfit n (n - (matchingVerts M₁).card) u
        * Qfit n (n - (matchingVerts M₂).card) u) := by
  have hroom := S.room
  have ha := S.a_nat
  have hn := S.n_pos
  have hL := S.L_pos
  have hua := sz_le hu
  have hcov : ∀ M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)),
      2 * (matchingVerts M).card + 2 * v3ACut n p ≤ n := by
    intro M hM
    obtain ⟨hMΛ, -, hMc⟩ := mem_matchingsIn_iff.mp hM
    have := (matchingVerts_card_le fun W hW => card_le_of_mem_labels (hMΛ hW)).trans
      (Nat.mul_le_mul_left (v3ACut n p) hMc)
    have e : v3ACut n p * (m0 n p + 1) = v3ACut n p * m0 n p + v3ACut n p := by ring
    omega
  have c1 := hcov M₁ h1
  have c2 := hcov M₂ h2
  set C₁ := matchingVerts M₁
  set C₂ := matchingVerts M₂
  obtain ⟨hQ1, hv1, hun⟩ := S.Q_pos h1 hua
  obtain ⟨hQ2, hv2, -⟩ := S.Q_pos h2 hua
  set v₁ := n - C₁.card with hv1d
  set v₂ := n - C₂.card with hv2d
  have hv1r : (v₁ : ℝ) = n - C₁.card := by rw [hv1d, Nat.cast_sub (by omega)]
  have hv2r : (v₂ : ℝ) = n - C₂.card := by rw [hv2d, Nat.cast_sub (by omega)]
  have c1r : (2 : ℝ) * C₁.card + 2 * v3ACut n p ≤ n := by exact_mod_cast c1
  have c2r : (2 : ℝ) * C₂.card + 2 * v3ACut n p ≤ n := by exact_mod_cast c2
  have huar : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast hua
  have har : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast ha
  have hv1p : 0 < (v₁ : ℝ) := by rw [hv1r]; linarith
  have hv2p : 0 < (v₂ : ℝ) := by rw [hv2r]; linarith
  -- the size of the common uncovered set
  set w := (C₁ ∪ C₂)ᶜ.card with hw
  have hwr : (w : ℝ) = n - C₁.card - C₂.card + ((C₁ ∩ C₂).card : ℝ) := by
    have h3 : w + (C₁ ∪ C₂).card = n := by
      rw [hw, Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ (C₁ ∪ C₂); rw [Fintype.card_fin] at this; omega
    have h4 := Finset.card_union_add_card_inter C₁ C₂
    have h3' : (w : ℝ) + ((C₁ ∪ C₂).card : ℝ) = n := by exact_mod_cast h3
    have h4' : ((C₁ ∪ C₂).card : ℝ) + ((C₁ ∩ C₂).card : ℝ) = C₁.card + C₂.card := by exact_mod_cast h4
    linarith
  have hwv : w ≤ v₁ := by
    rw [hw, hv1d, Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left (Finset.card_le_card Finset.subset_union_left) _
  have hratio : (n : ℝ) * w ≤ (1 + 1 / (v3ACut n p * v3L n)) * (v₁ * v₂) := by
    have h3 : psi C₁ M₂ * v₂ = (n : ℝ) * ((C₁ ∩ C₂).card : ℝ) - C₁.card * C₂.card := by
      unfold psi; rw [← hv2r, div_mul_cancel₀ _ hv2p.ne']
    have h4 : (n : ℝ) * w = v₁ * v₂ + psi C₁ M₂ * v₂ := by rw [h3, hwr, hv1r, hv2r]; ring
    have h5 : sgm n p ≤ v₁ / (v3ACut n p * v3L n) := by
      unfold sgm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n : ℝ) ≤ 2 * v₁ := by rw [hv1r]; linarith
      have hp : 0 < (v3ACut n p : ℝ) * v3L n := by positivity
      nlinarith
    rw [h4]
    have h6 : psi C₁ M₂ * v₂ ≤ v₁ / (v3ACut n p * v3L n) * v₂ :=
      mul_le_mul_of_nonneg_right (hψ.trans h5) hv2p.le
    calc _ ≤ v₁ * v₂ + v₁ / (v3ACut n p * v3L n) * v₂ := by linarith
      _ = _ := by ring
  -- falling factorials
  have hfac : (0 : ℝ) < (u.factorial : ℝ) := by positivity
  have hd : ∀ x : ℕ, (x.descFactorial u : ℝ) = (u.factorial : ℝ) * (x.choose u : ℝ) := fun x => by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose x u
  have f1 : (w.descFactorial u : ℝ) * (v₁ : ℝ) ^ u ≤ (v₁.descFactorial u : ℝ) * (w : ℝ) ^ u := by
    exact_mod_cast fl_descFactorial_ratio hwv u
  have f2 : ((v₂ : ℝ) - u) ^ u ≤ (v₂.descFactorial u : ℝ) := by
    have h3 : ((v₂ + 1 - u : ℕ) : ℝ) ^ u ≤ (v₂.descFactorial u : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial v₂ u
    refine le_trans (pow_le_pow_left₀ ?_ ?_ _) h3
    · have : (u : ℝ) ≤ v₂ := by exact_mod_cast hv2
      linarith
    · have h4 : ((v₂ + 1 - u : ℕ) : ℝ) = (v₂ : ℝ) + 1 - u := by
        rw [Nat.cast_sub (show u ≤ v₂ + 1 by omega)]; push_cast; ring
      linarith
  have hnpos : (0 : ℝ) < (n.descFactorial u : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hun
  have hv1pos : (0 : ℝ) < (v₁.descFactorial u : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hv1
  have f3 : (n.descFactorial u : ℝ) ≤ (n : ℝ) ^ u := by exact_mod_cast Nat.descFactorial_le_pow n u
  have hv2u : (n : ℝ) / 4 ≤ v₂ - u := by rw [hv2r]; linarith
  have hsmall : 4 * (v3ACut n p : ℝ) ^ 2 / n ≤ 1 / v3L n := by
    have h3 := S.a_le_cube
    rw [div_le_div_iff₀ hn hL, one_mul]
    calc 4 * (v3ACut n p : ℝ) ^ 2 * v3L n ≤ 4 * (v3L n ^ 3) ^ 2 * v3L n := by gcongr
      _ = 4 * v3L n ^ 7 := by ring
      _ ≤ v3L n * v3L n ^ 7 := by gcongr; linarith [S.hL]
      _ = v3L n ^ 8 := by ring
      _ ≤ _ := S.Lpow_n (by norm_num)
  have key : (n : ℝ) * w ≤ v₁ * (v₂ - u) * Real.exp ((1 / v3L n) / v3ACut n p + 4 * u / n) := by
    have h3 : (v₂ : ℝ) ≤ (v₂ - u) * Real.exp (4 * u / n) := by
      have h4 := Real.add_one_le_exp (4 * (u : ℝ) / n)
      have h5 : (u : ℝ) ≤ (v₂ - u) * (4 * u / n) := by
        calc (u : ℝ) = n / 4 * (4 * u / n) := by field_simp
          _ ≤ _ := by gcongr
      nlinarith
    have h4 : 1 + 1 / (v3ACut n p * v3L n) ≤ Real.exp ((1 / v3L n) / v3ACut n p) := by
      have := Real.add_one_le_exp ((1 / v3L n) / (v3ACut n p : ℝ))
      have e : 1 / ((v3ACut n p : ℝ) * v3L n) = (1 / v3L n) / v3ACut n p := by field_simp
      rw [e]; linarith
    calc (n : ℝ) * w ≤ (1 + 1 / (v3ACut n p * v3L n)) * (v₁ * v₂) := hratio
      _ ≤ Real.exp ((1 / v3L n) / v3ACut n p) * (v₁ * ((v₂ - u) * Real.exp (4 * u / n))) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
  have key2 : ((n : ℝ) * w) ^ u ≤ ((v₁ : ℝ) * (v₂ - u)) ^ u * Real.exp (2 / v3L n) := by
    have h3 := pow_le_pow_left₀ (by positivity) key u
    refine h3.trans ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (mul_nonneg hv1p.le (by linarith)) _)
    have h4 : (u : ℝ) * ((1 / v3L n) / v3ACut n p) ≤ 1 / v3L n := by
      calc _ ≤ (v3ACut n p : ℝ) * ((1 / v3L n) / v3ACut n p) := by gcongr
        _ = _ := by field_simp
    have h5 : (u : ℝ) * (4 * u / n) ≤ 4 * (v3ACut n p : ℝ) ^ 2 / n := by
      calc (u : ℝ) * (4 * u / n) = 4 * (u : ℝ) ^ 2 / n := by ring
        _ ≤ _ := by gcongr
    have e : (2 : ℝ) / v3L n = 1 / v3L n + 1 / v3L n := by ring
    rw [mul_add, e]; linarith
  unfold Qfit
  rw [div_mul_div_comm, mul_div_assoc', le_div_iff₀ (by positivity)]
  have hwd : (w.choose u : ℝ) = (w.descFactorial u : ℝ) / (u.factorial : ℝ) := by rw [hd]; field_simp
  have hnd : (n.choose u : ℝ) = (n.descFactorial u : ℝ) / (u.factorial : ℝ) := by rw [hd]; field_simp
  rw [hwd, hnd]
  have hv1u : (0 : ℝ) < (v₁ : ℝ) ^ u := by positivity
  have g1 : (w.descFactorial u : ℝ) * (n.descFactorial u : ℝ)
      ≤ Real.exp (2 / v3L n) * ((v₁.descFactorial u : ℝ) * (v₂.descFactorial u : ℝ)) := by
    refine le_of_mul_le_mul_right ?_ hv1u
    calc (w.descFactorial u : ℝ) * (n.descFactorial u : ℝ) * (v₁ : ℝ) ^ u
        = ((w.descFactorial u : ℝ) * (v₁ : ℝ) ^ u) * (n.descFactorial u : ℝ) := by ring
      _ ≤ ((v₁.descFactorial u : ℝ) * (w : ℝ) ^ u) * (n : ℝ) ^ u := by gcongr
      _ = (v₁.descFactorial u : ℝ) * ((n : ℝ) * w) ^ u := by rw [mul_pow]; ring
      _ ≤ (v₁.descFactorial u : ℝ) * (((v₁ : ℝ) * (v₂ - u)) ^ u * Real.exp (2 / v3L n)) := by gcongr
      _ = Real.exp (2 / v3L n) * ((v₁.descFactorial u : ℝ) * ((v₂ : ℝ) - u) ^ u) * (v₁ : ℝ) ^ u := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  calc _ = (w.descFactorial u : ℝ) * (n.descFactorial u : ℝ) * ((n.descFactorial u : ℝ) / (u.factorial : ℝ)) := by
        ring
    _ ≤ Real.exp (2 / v3L n) * ((v₁.descFactorial u : ℝ) * (v₂.descFactorial u : ℝ))
          * ((n.descFactorial u : ℝ) / (u.factorial : ℝ)) := by gcongr
    _ = _ := by ring

/-- **Second moment of the fitting probability** for a fixed list. -/
theorem Pf_sq (S : SZ n k p) {κ : ℝ} (hQm : ∀ u ≤ v3ACut n p,
    ∀ M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)),
      (Qfit n (n - (matchingVerts M).card) u)⁻¹ ≤ Real.exp (κ * v3L n)) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ labels n (v3ACut n p)) {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, Pf n k p Y W ^ 2
      ≤ (n.choose u : ℝ) * (Real.exp (2 / v3L n) + Real.exp (κ * v3L n) * badQ n k p Y) := by
  have hZ := ZZ_pos n k p Y
  have hch : (0 : ℝ) ≤ (n.choose u : ℝ) := Nat.cast_nonneg _
  set 𝓜 := matchingsIn (m0 n p) Y
  let q : Finset (Finset (Fin n)) → ℝ := fun M => wt n k p M / Qfit n (n - (matchingVerts M).card) u
  have hq0 : ∀ M ∈ 𝓜, 0 ≤ q M := fun M hM =>
    div_nonneg (wt_pos n k p M).le (S.Q_pos (matchingsIn_mono_fl hY hM) (sz_le hu)).1.le
  have h1 : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, Pf n k p Y W ^ 2
      = (∑ M₁ ∈ 𝓜, ∑ M₂ ∈ 𝓜, if Fits (m0 n p) M₁ W ∧ Fits (m0 n p) M₂ W then q M₁ * q M₂ else 0)
        / ZZ n k p Y ^ 2 := by
    intro W hW
    unfold Pf
    rw [div_pow, (Finset.mem_powersetCard.mp hW).2, Finset.sum_filter, sq, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun M₁ _ => Finset.sum_congr rfl fun M₂ _ => ?_
    by_cases a : Fits (m0 n p) M₁ W <;> by_cases b : Fits (m0 n p) M₂ W <;> simp [a, b, q]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, div_le_iff₀ (by positivity), Finset.sum_comm]
  have h2 : ∀ M₁ ∈ 𝓜, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        ∑ M₂ ∈ 𝓜, (if Fits (m0 n p) M₁ W ∧ Fits (m0 n p) M₂ W then q M₁ * q M₂ else 0)
      ≤ ∑ M₂ ∈ 𝓜, (n.choose u : ℝ) * (Real.exp (2 / v3L n) * (wt n k p M₁ * wt n k p M₂)
          + Real.exp (κ * v3L n) * (if sgm n p < psi (matchingVerts M₁) M₂ then wt n k p M₁ * wt n k p M₂ else 0)) := by
    intro M₁ hM₁
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun M₂ hM₂ => ?_
    have m1 := matchingsIn_mono_fl hY hM₁
    have m2 := matchingsIn_mono_fl hY hM₂
    obtain ⟨Q1, -, hun⟩ := S.Q_pos m1 (sz_le hu)
    obtain ⟨Q2, -, -⟩ := S.Q_pos m2 (sz_le hu)
    have w1 := wt_pos n k p M₁
    have w2 := wt_pos n k p M₂
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((((Finset.univ : Finset (Fin n)).powersetCard u).filter
        (fun W => Fits (m0 n p) M₁ W ∧ Fits (m0 n p) M₂ W)).card : ℝ)
        ≤ (((matchingVerts M₁ ∪ matchingVerts M₂)ᶜ.card.choose u : ℕ) : ℝ) := by
      rw [← Finset.card_powersetCard]
      refine Nat.cast_le.mpr (Finset.card_le_card fun W hW => ?_)
      obtain ⟨h3, ⟨h4, -⟩, h5, -⟩ := Finset.mem_filter.mp hW
      refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp h3).2⟩
      rw [Finset.subset_compl_iff_disjoint_left, Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_biUnion_left _ _ _ |>.mpr h4, Finset.disjoint_biUnion_left _ _ _ |>.mpr h5⟩
    have hqq : 0 ≤ q M₁ * q M₂ := mul_nonneg (hq0 M₁ hM₁) (hq0 M₂ hM₂)
    refine (mul_le_mul_of_nonneg_right hcard hqq).trans ?_
    have eqq : q M₁ * q M₂ = wt n k p M₁ * wt n k p M₂
        / (Qfit n (n - (matchingVerts M₁).card) u * Qfit n (n - (matchingVerts M₂).card) u) := by
      simp only [q]; rw [div_mul_div_comm]
    rw [eqq, mul_div_assoc', div_le_iff₀ (mul_pos Q1 Q2)]
    by_cases hψ : sgm n p < psi (matchingVerts M₁) M₂
    · rw [ite_eq_left hψ]
      -- crude bound: drop the second constraint
      have h3 : (((matchingVerts M₁ ∪ matchingVerts M₂)ᶜ.card.choose u : ℕ) : ℝ)
          ≤ Qfit n (n - (matchingVerts M₁).card) u * (n.choose u : ℝ) := by
        have h4 : Qfit n (n - (matchingVerts M₁).card) u * (n.choose u : ℝ)
            = ((n - (matchingVerts M₁).card).choose u : ℝ) := by
          rw [Qfit_eq hun S.hp1]
          have h5 : (n.choose u : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hun).ne'
          have h6 : (1 - p) ^ (u.choose 2) ≠ 0 := (pow_pos (by linarith [S.hp1]) _).ne'
          unfold v3Mu; field_simp
        rw [h4]
        refine Nat.cast_le.mpr (Nat.choose_le_choose u ?_)
        rw [Finset.card_compl, Fintype.card_fin]
        exact Nat.sub_le_sub_left (Finset.card_le_card Finset.subset_union_left) _
      have h5 : 1 ≤ Real.exp (κ * v3L n) * Qfit n (n - (matchingVerts M₂).card) u := by
        have := mul_le_mul_of_nonneg_right (hQm u (sz_le hu) M₂ m2) Q2.le
        rwa [inv_mul_cancel₀ Q2.ne'] at this
      have h6 : 0 ≤ Real.exp (2 / v3L n) * (wt n k p M₁ * wt n k p M₂) := by positivity
      calc _ ≤ Qfit n (n - (matchingVerts M₁).card) u * (n.choose u : ℝ) * (wt n k p M₁ * wt n k p M₂) * 1 := by
            rw [mul_one]; gcongr
        _ ≤ Qfit n (n - (matchingVerts M₁).card) u * (n.choose u : ℝ) * (wt n k p M₁ * wt n k p M₂)
              * (Real.exp (κ * v3L n) * Qfit n (n - (matchingVerts M₂).card) u) := by gcongr
        _ = (n.choose u : ℝ) * (Real.exp (κ * v3L n) * (wt n k p M₁ * wt n k p M₂))
              * (Qfit n (n - (matchingVerts M₁).card) u * Qfit n (n - (matchingVerts M₂).card) u) := by ring
        _ ≤ _ := by gcongr; linarith
    · rw [ite_eq_right hψ, mul_zero, add_zero]
      have h3 := S.pair_factor m1 m2 hu (not_lt.mp hψ)
      calc _ ≤ Real.exp (2 / v3L n) * (n.choose u : ℝ) * (Qfit n (n - (matchingVerts M₁).card) u
              * Qfit n (n - (matchingVerts M₂).card) u) * (wt n k p M₁ * wt n k p M₂) := by gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  have e1 : badQ n k p Y * ZZ n k p Y ^ 2 = ∑ M₁ ∈ 𝓜, ∑ M₂ ∈ 𝓜,
      if sgm n p < psi (matchingVerts M₁) M₂ then wt n k p M₁ * wt n k p M₂ else 0 := by
    unfold badQ; rw [div_mul_cancel₀ _ (by positivity)]
  have e2 : ZZ n k p Y ^ 2 = ∑ M₁ ∈ 𝓜, ∑ M₂ ∈ 𝓜, wt n k p M₁ * wt n k p M₂ := by
    rw [sq]; exact Finset.sum_mul_sum _ _ _ _
  rw [show (n.choose u : ℝ) * (Real.exp (2 / v3L n) + Real.exp (κ * v3L n) * badQ n k p Y) * ZZ n k p Y ^ 2
      = (n.choose u : ℝ) * (Real.exp (2 / v3L n) * ZZ n k p Y ^ 2
        + Real.exp (κ * v3L n) * (badQ n k p Y * ZZ n k p Y ^ 2)) by ring, e1, e2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

/-! ### The label size `α₊` -/

/-- Number of labels of size `α₊` in a list. -/
noncomputable def cntA (n : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) : ℕ :=
  (Y.filter fun W => W.card = v3ACut n p).card

/-- The bound used for the number of available labels of size `α₊`. -/
noncomputable def bA (n : ℕ) (p : ℝ) : ℕ := ⌈3 * v3Mu n p (v3ACut n p) + v3L n ^ 2⌉₊

theorem cntA_tail (S : SZ n k p) :
    EI n p (fun Y => if cntA n p Y ≤ bA n p then (0 : ℝ) else 1) ≤ Real.exp (-(v3L n ^ 2)) := by
  have hr := S.prob01
  set a := v3ACut n p
  have hmu := S.mu_pos S.aCut_loc.2.2.2
  let b : Finset (Fin n) → ℝ := fun W => if W.card = a then Real.exp 1 else 1
  have h1 : ∀ Y ⊆ labels n a, (if cntA n p Y ≤ bA n p then (0 : ℝ) else 1)
      ≤ Real.exp (-(3 * v3Mu n p a + v3L n ^ 2)) * ∏ W ∈ Y, b W := by
    intro Y _
    have e : ∏ W ∈ Y, b W = Real.exp (cntA n p Y) := by
      simp only [b]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_natCast_mul, mul_one]
      rfl
    rw [e, ← Real.exp_add]
    split_ifs with hc
    · positivity
    · refine Real.one_le_exp ?_
      rw [not_le] at hc
      have h2 : ((bA n p : ℕ) : ℝ) ≤ cntA n p Y := by exact_mod_cast hc.le
      have h3 := Nat.le_ceil (3 * v3Mu n p a + v3L n ^ 2)
      unfold bA at h2; linarith
  unfold EI
  refine (pe_mono hr h1).trans ?_
  rw [pe_mul, pe_prod]
  have h2 : ∏ W ∈ labels n a, (1 - lr p W + lr p W * b W) ≤ Real.exp (2 * v3Mu n p a) := by
    calc _ ≤ ∏ W ∈ labels n a, Real.exp (if W.card = a then 2 * lr p W else 0) := by
          refine prod_le_real (fun W hW => ?_) fun W hW => ?_
          · obtain ⟨r0, r1⟩ := hr W hW
            simp only [b]; split_ifs
            · have := Real.exp_pos (1 : ℝ); nlinarith
            · linarith
          · obtain ⟨r0, r1⟩ := hr W hW
            simp only [b]; split_ifs
            · refine le_trans ?_ (Real.add_one_le_exp _)
              have := Real.exp_one_lt_d9; nlinarith
            · rw [Real.exp_zero]; linarith
      _ = Real.exp (∑ W ∈ labels n a, if W.card = a then 2 * lr p W else 0) := (Real.exp_sum _ _).symm
      _ = _ := by
          congr 1
          rw [← Finset.sum_filter]
          have h3 : (labels n a).filter (fun W => W.card = a) = (Finset.univ : Finset (Fin n)).powersetCard a := by
            ext W
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨mem_labels.mpr (Or.inl h), h⟩⟩
          rw [h3, Finset.sum_congr rfl (g := fun _ => 2 * (1 - p) ^ (a.choose 2)) fun W hW => by
            unfold lr; rw [(Finset.mem_powersetCard.mp hW).2], Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold v3Mu; ring
  calc _ ≤ Real.exp (-(3 * v3Mu n p a + v3L n ^ 2)) * Real.exp (2 * v3Mu n p a) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- The dense sizes. -/
noncomputable def szD (n : ℕ) (p : ℝ) : Finset ℕ := {v3ACut n p - 1, v3ACut n p - 2}

theorem szD_sub (n : ℕ) (p : ℝ) : szD n p ⊆ sz n p := by
  intro u hu; simp only [szD, sz, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto

/-- Annealed weight of all matchings with at most `j` labels of size `α₊`. -/
noncomputable def annJ (n k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ∑ M ∈ (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter (fun M => cntA n p M = j), wt n k p M * prM p M

/-- Removing one label of size `α₊`. -/
theorem annJ_succ (S : SZ n k p) (j : ℕ) : annJ n k p (j + 1) ≤ 2 * dem n k p (v3ACut n p) * annJ n k p j := by
  set a := v3ACut n p with ha
  have haS : a ∈ sz n p := by simp [sz, ha]
  have hd := S.dem_pos a
  unfold annJ
  set 𝓜 := matchingsIn (m0 n p) (labels n a)
  -- choose one label of size `a` in every matching
  have hne : ∀ M ∈ 𝓜.filter (fun M => cntA n p M = j + 1), ∃ W ∈ M, W.card = a := by
    intro M hM
    have h1 := (Finset.mem_filter.mp hM).2
    have h2 : 0 < (M.filter fun W => W.card = v3ACut n p).card := by
      have : (M.filter fun W => W.card = v3ACut n p).card = j + 1 := h1
      omega
    obtain ⟨W, hW⟩ := Finset.card_pos.mp h2
    exact ⟨W, (Finset.mem_filter.mp hW).1, (Finset.mem_filter.mp hW).2⟩
  choose! f hf1 hf2 using hne
  let e : Finset (Finset (Fin n)) → (_ : Finset (Finset (Fin n))) × Finset (Fin n) := fun M => ⟨M.erase (f M), f M⟩
  have hinj : Set.InjOn e (𝓜.filter (fun M => cntA n p M = j + 1)) := by
    intro M₁ h₁ M₂ h₂ he
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at he
    rw [← Finset.insert_erase (hf1 M₁ h₁), he.1, he.2, Finset.insert_erase (hf1 M₂ h₂)]
  have h1 : ∑ M ∈ 𝓜.filter (fun M => cntA n p M = j + 1), wt n k p M * prM p M
      ≤ ∑ M ∈ 𝓜.filter (fun M => cntA n p M = j),
        ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard a).filter (Fits (m0 n p) M),
          lr p W * wt n k p (insert W M) * prM p M := by
    rw [Finset.sum_sigma']
    have h2 : ∑ M ∈ 𝓜.filter (fun M => cntA n p M = j + 1), wt n k p M * prM p M
        = ∑ y ∈ (𝓜.filter (fun M => cntA n p M = j + 1)).image e,
          lr p y.2 * wt n k p (insert y.2 y.1) * prM p y.1 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun M hM => ?_
      simp only [e]
      rw [Finset.insert_erase (hf1 M hM)]
      have : prM p M = lr p (f M) * prM p (M.erase (f M)) := by
        unfold prM lr
        exact (Finset.mul_prod_erase M (fun W => (1 - p) ^ (W.card.choose 2)) (hf1 M hM)).symm
      rw [this]; ring
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hM1, hM2⟩ := Finset.mem_filter.mp hM
      obtain ⟨m1, m2, m3⟩ := mem_matchingsIn_iff.mp hM1
      have hW := hf1 M hM
      have hWc := hf2 M hM
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨erase_mem_matchingsIn _ hM1, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hWc⟩, ?_, ?_⟩⟩
      · simp only [e]
        unfold cntA at hM2 ⊢
        rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hW, hWc⟩), hM2,
          Nat.add_sub_cancel]
      · intro U hU
        obtain ⟨hne, hU'⟩ := Finset.mem_erase.mp hU
        exact m2 hU' hW hne
      · simp only [e]
        rw [Finset.card_erase_of_mem hW]
        have : 0 < M.card := Finset.card_pos.mpr ⟨_, hW⟩
        omega
    · exact mul_nonneg (mul_nonneg (lr_mem S.hp0 S.hp1 _).1.le (wt_pos _ _ _ _).le) (S.prM_pos _).le
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  rw [← Finset.sum_mul]
  have hM' : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) := by
    have := (Finset.mem_filter.mp hM).1
    rw [mem_matchingsIn_iff] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2.trans S.m0_le_mStar'⟩
  have h2 := S.insert_layer hM' haS S.m0_le_mStar'
  calc _ ≤ 2 * dem n k p a * wt n k p M * prM p M := mul_le_mul_of_nonneg_right h2 (S.prM_pos M).le
    _ = _ := by ring

theorem annJ_le (S : SZ n k p) (j : ℕ) : annJ n k p j ≤ (2 * dem n k p (v3ACut n p)) ^ j * annJ n k p 0 := by
  have hd := S.dem_pos (v3ACut n p)
  induction j with
  | zero => simp
  | succ j ih =>
    refine (S.annJ_succ j).trans ?_
    calc _ ≤ 2 * dem n k p (v3ACut n p) * ((2 * dem n k p (v3ACut n p)) ^ j * annJ n k p 0) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- The annealed weight without labels of size `α₊` is the mean of the dense matching sum. -/
theorem annJ_zero (S : SZ n k p) :
    annJ n k p 0 = prodExp (setsOf n (szD n p)) (lr p) (flZ (m0 n p) (wt n k p)) := by
  obtain ⟨e1, e2, -⟩ := S.sizes_ne
  have h1 : (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter (fun M => cntA n p M = 0)
      = matchingsIn (m0 n p) (setsOf n (szD n p)) := by
    ext M
    rw [Finset.mem_filter, mem_matchingsIn_iff, mem_matchingsIn_iff]
    have h2 : (M ⊆ labels n (v3ACut n p) ∧ cntA n p M = 0) ↔ M ⊆ setsOf n (szD n p) := by
      unfold cntA
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · rintro ⟨h3, h4⟩ W hW
        have h5 := h4 hW
        have h6 := h3 hW
        rw [labels_eq_setsOf, mem_setsOf] at h6
        rw [mem_setsOf]
        simp only [szD, Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
        tauto
      · intro h3
        refine ⟨fun W hW => setsOf_sub (szD_sub n p) (h3 hW), fun W hW h4 => ?_⟩
        have h5 := mem_setsOf.mp (h3 hW)
        simp only [szD, Finset.mem_insert, Finset.mem_singleton] at h5
        omega
    tauto
  unfold annJ flZ
  rw [h1]
  have h3 : ∀ Y ⊆ setsOf n (szD n p), ∑ M ∈ matchingsIn (m0 n p) Y, wt n k p M
      = ∑ M ∈ matchingsIn (m0 n p) (setsOf n (szD n p)), wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := by
    intro Y hY
    refine Finset.sum_subset_zero_on_sdiff (matchingsIn_mono_fl hY) (fun M hM => ?_) fun M hM => ?_
    · obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp hM
      have : ¬ M ⊆ Y := fun h => h5 (mem_matchingsIn_iff.mpr ⟨h, (mem_matchingsIn_iff.mp h4).2⟩)
      rw [ite_eq_right this, mul_zero]
    · rw [ite_eq_left (mem_matchingsIn_iff.mp hM).1, mul_one]
  rw [pe_congr h3, pe_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [pe_mul, pe_superset (mem_matchingsIn_iff.mp hM).1]; rfl

/-! ### Exponents -/

theorem Mid.logL {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) : Real.log (v3L n) ≤ c / 10 ^ 4 * v3L n := by
  have hL := S.L_pos
  have h1 : v3L n ^ 100 = Real.exp (100 * Real.log (v3L n)) := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hL]
  have h2 := D.poly
  rw [h1, Real.exp_le_exp] at h2
  linarith

/-- `μ_{α₊ - 1} ≥ n^{1 + κ + 0.9 c}`, also for `α₊ - 2`. -/
theorem Mid.mu_b {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {u : ℕ} (hu : u ∈ szD n p) :
    Real.exp ((1 + κ + 9 / 10 * c) * v3L n) ≤ v3Mu n p u := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hlogL := Mid.logL S D
  have hDH := D.hH
  have hloc := S.aCut_loc
  have ha := S.a_nat
  have hs0 := S.s0_pos
  have hc : ((v3ACut n p - 1 : ℕ) : ℝ) = v3ACut n p - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h1 := abs_le.mp (S.logMu (j := v3ACut n p) (by rw [abs_le]; constructor <;> linarith))
  have h2 := abs_le.mp (S.logMu (j := v3ACut n p - 1) (by rw [hc, abs_le]; constructor <;> linarith))
  rw [hc] at h2
  have hls : Real.log (v3S0 n p) ≤ 3 * Real.log (v3L n) := by
    have h3 : v3S0 n p ≤ v3L n ^ 3 := le_trans (by linarith) S.a_le_cube
    have h4 := Real.log_le_log hs0 h3
    rw [Real.log_pow] at h4; push_cast at h4; exact h4
  have hs2 : v3S0 n p / (2 * v3H p) = v3L n - Real.log (v3S0 n p) := by
    rw [← S.log_ns0, Real.log_div S.n_pos.ne' hs0.ne']; rfl
  set a : ℝ := (v3ACut n p : ℝ)
  set δ := v3S0 n p + 2 * v3H p + 1 - a with hδ
  have e : (a - 1) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - (a - 1)) - a / (2 * v3H p) * δ
      = v3S0 n p / (2 * v3H p) + (a - v3S0 n p - δ - 1) / (2 * v3H p) := by rw [hδ]; field_simp; ring
  have h5 : 0 ≤ (a - v3S0 n p - δ - 1) / (2 * v3H p) := div_nonneg (by linarith [hloc.1]) (by positivity)
  have hcL : 100 ≤ c / 10 ^ 4 * v3L n := le_trans S.logL_ge hlogL
  have hb : (1 + κ + 9 / 10 * c) * v3L n ≤ Real.log (v3Mu n p (v3ACut n p - 1)) := by
    have := D.lo
    nlinarith
  have hmb := S.mu_pos (j := v3ACut n p - 1) ((Nat.sub_le _ _).trans hloc.2.2.2)
  have hb' : Real.exp ((1 + κ + 9 / 10 * c) * v3L n) ≤ v3Mu n p (v3ACut n p - 1) :=
    (Real.le_log_iff_exp_le hmb).mp hb
  simp only [szD, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact hb'
  · refine hb'.trans (S.mu_anti ?_ (by omega) ((Nat.sub_le _ _).trans hloc.2.2.2))
    rw [Nat.cast_sub (by omega)]; push_cast; linarith [hloc.1]

theorem dem_le_n (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) : dem n k p u ≤ 40 * Real.exp (v3L n) := by
  rw [S.exp_L]; refine (S.dem_T hu).2.trans ?_; have := S.T_ge.2; linarith

/-- The price factor of the dense layers. -/
noncomputable def etaD (n : ℕ) (c : ℝ) : ℝ := 80 * Real.exp (-(9 / 10 * c * v3L n))

theorem Mid.price_le {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {u : ℕ} (hu : u ∈ szD n p) :
    Real.exp (price n k p u) - 1 ≤ etaD n c := by
  have huS := szD_sub n p hu
  have hun : u ≤ n := (sz_le huS).trans S.aCut_loc.2.2.2
  have hmu := S.mu_pos hun
  have hρ := S.rho_pos huS
  have hQ := D.hQ u (sz_le huS)
  have hQ0 := (S.Qinv_le (sz_le huS)).1
  have e : Real.exp (price n k p u) - 1 = 2 * rho n k p u * (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ := by
    unfold price; rw [Real.exp_log (by positivity)]; ring
  rw [e, rho_eq]
  have h1 := Mid.mu_b S D hu
  have h2 := S.dem_le_n (k := k) huS
  have hd := S.dem_pos u
  calc _ ≤ 2 * (40 * Real.exp (v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n)) * Real.exp (κ * v3L n) := by
        gcongr
    _ = 80 * Real.exp (v3L n + κ * v3L n - (1 + κ + 9 / 10 * c) * v3L n) := by
        rw [Real.exp_sub, Real.exp_add]; ring
    _ = _ := by unfold etaD; congr 2; ring

theorem Mid.cL {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) : 10 ^ 6 ≤ c * v3L n := by
  have h1 := Mid.logL S D
  have := S.logL_ge
  linarith

/-- The loss in the denominator. -/
noncomputable def sD (n : ℕ) (c : ℝ) : ℝ :=
  2 * (4 * (etaD n c * (2 * (80 * Real.exp (v3L n))))) + v3L n ^ 2

theorem Mid.densD {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) :
    prodExp (setsOf n (szD n p)) (lr p) (fun Y => if Real.log (annJ n k p 0) - sD n c
        ≤ Real.log (flZ (m0 n p) (wt n k p) Y) then (0 : ℝ) else 1) ≤ Real.exp (-(v3L n ^ 2)) := by
  have hcL := Mid.cL S D
  have hη1 : etaD n c ≤ 1 := by
    unfold etaD
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (9 / 10 * c * v3L n)]
  have hη0 : 0 ≤ etaD n c := by unfold etaD; positivity
  have H := S.dens (szD_sub n p) hη1 hη0 (fun u hu => Mid.price_le S D hu) (le_refl (m0 n p))
  have h1 := (H.tail (v3L n ^ 2)).1
  rw [← S.annJ_zero] at h1
  refine le_trans (pe_mono (fun W hW => S.prob01 W (setsOf_sub (szD_sub n p) hW)) fun Y _ => ?_) h1
  have hK : 2 * ∑ u ∈ szD n p, dem n k p u ≤ 2 * (80 * Real.exp (v3L n)) := by
    have hc2 : ((szD n p).card : ℝ) ≤ 2 := by unfold szD; exact_mod_cast Finset.card_le_two
    have : ∑ u ∈ szD n p, dem n k p u ≤ (szD n p).card * (40 * Real.exp (v3L n)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun u hu => S.dem_le_n (szD_sub n p hu)
    have := Real.exp_pos (v3L n)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hη0
  by_cases h3 : Real.log (annJ n k p 0) - sD n c ≤ Real.log (flZ (m0 n p) (wt n k p) Y)
  · rw [ite_eq_left h3]; split_ifs <;> norm_num
  · rw [ite_eq_right h3, ite_eq_right]
    intro h4
    apply h3
    refine le_trans ?_ h4
    unfold sD; linarith

/-- The tilt. -/
noncomputable def lam (n : ℕ) (p : ℝ) : ℝ := 1 / (256 * (v3ACut n p : ℝ) ^ 3 * v3L n)

/-- The weight as a function of the sizes. -/
noncomputable def omB (n k : ℕ) (p : ℝ) (m : Multiset ℕ) : ℝ :=
  if m.count (v3ACut n p) ≤ bA n p then Real.exp (v3SInt (cap n p) (v3q p) (n - m.sum) (k - m.card)) else 0

theorem omB_prof {M : Finset (Finset (Fin n))} (hM : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    omB n k p (prof M) = if cntA n p M ≤ bA n p then wt n k p M else 0 := by
  unfold omB wt
  have h1 : (prof M).count (v3ACut n p) = cntA n p M := by
    unfold prof cntA
    rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun W _ => eq_comm
  have h2 : (prof M).card = M.card := by unfold prof; rw [Multiset.card_map]; rfl
  rw [h1, h2, prof_sum hM]

/-- Annealed weight with at most `bA` labels of size `α₊`. -/
noncomputable def annB (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ M ∈ (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter (fun M => cntA n p M ≤ bA n p),
    wt n k p M * prM p M

theorem annB_le (S : SZ n k p) :
    annB n k p ≤ Real.exp (6 * v3L n * (bA n p + 1)) * annJ n k p 0 := by
  have hL := S.hL
  have h0 : 0 ≤ annJ n k p 0 := Finset.sum_nonneg fun M _ => mul_nonneg (wt_pos _ _ _ _).le (S.prM_pos M).le
  have hmaps : ∀ M ∈ (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter (fun M => cntA n p M ≤ bA n p),
      cntA n p M ∈ Finset.range (bA n p + 1) := fun M hM =>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hM).2)
  unfold annB
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1 : ∀ j ∈ Finset.range (bA n p + 1),
      ∑ M ∈ ((matchingsIn (m0 n p) (labels n (v3ACut n p))).filter
        (fun M => cntA n p M ≤ bA n p)).filter (fun M => cntA n p M = j), wt n k p M * prM p M
      ≤ Real.exp (2 * v3L n) ^ (bA n p) * annJ n k p 0 := by
    intro j hj
    have hjB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : ∑ M ∈ ((matchingsIn (m0 n p) (labels n (v3ACut n p))).filter
        (fun M => cntA n p M ≤ bA n p)).filter (fun M => cntA n p M = j), wt n k p M * prM p M
        ≤ annJ n k p j := by
      unfold annJ
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) fun M _ _ =>
        mul_nonneg (wt_pos _ _ _ _).le (S.prM_pos M).le
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hM
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h3).1, h4⟩
    refine h2.trans ((S.annJ_le j).trans (mul_le_mul_of_nonneg_right ?_ h0))
    have hd := S.dem_pos (v3ACut n p)
    have h3 : 2 * dem n k p (v3ACut n p) ≤ Real.exp (2 * v3L n) := by
      have := S.dem_le_n (k := k) (u := v3ACut n p) (by simp [sz])
      have e : Real.exp (2 * v3L n) = Real.exp (v3L n) * Real.exp (v3L n) := by rw [← Real.exp_add]; congr 1; ring
      have := Real.add_one_le_exp (v3L n)
      have := Real.exp_pos (v3L n)
      rw [e]; nlinarith
    calc _ ≤ Real.exp (2 * v3L n) ^ j := pow_le_pow_left₀ (by positivity) h3 _
      _ ≤ _ := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) hjB
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h0
  have h3 : ((bA n p + 1 : ℕ) : ℝ) ≤ Real.exp (bA n p + 1) := by
    push_cast; linarith [Real.add_one_le_exp ((bA n p : ℝ) + 1)]
  rw [← Real.exp_natCast_mul]
  calc _ ≤ Real.exp (bA n p + 1) * Real.exp ((bA n p : ℝ) * (2 * v3L n)) := by gcongr
    _ = Real.exp (bA n p + 1 + (bA n p : ℝ) * (2 * v3L n)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have : (0 : ℝ) ≤ bA n p := Nat.cast_nonneg _
        nlinarith

/-- The exponential gain from the two-copy bound, before the choice of constants. -/
theorem Mid.inner {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {M₁ : Finset (Finset (Fin n))}
    (hM₁ : M₁ ∈ matchingsIn (m0 n p) (labels n (v3ACut n p))) :
    ∑ M₂ ∈ (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter (fun M => cntA n p M ≤ bA n p),
        wt n k p M₂ * two p (lam n p) M₁ M₂
      ≤ Real.exp (n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n))
          + 3 * v3L n * bA n p) * annB n k p := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hn := S.n_pos
  have har : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast S.a_nat
  obtain ⟨-, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM₁
  have hm0n : (m0 n p : ℝ) ≤ n := by
    have h5 := S.room
    have h6 := S.a_nat
    exact_mod_cast (show m0 n p ≤ n by nlinarith)
  have hcard : ∀ u, ((M₁.filter fun W => W.card = u).card : ℝ) ≤ n := fun u =>
    le_trans (by exact_mod_cast (Finset.card_filter_le _ _).trans hMc) hm0n
  set l := lam n p with hl
  have hl0 : 0 ≤ l := by rw [hl]; unfold lam; positivity
  have hla : l * (8 * v3ACut n p) ≤ 1 := by
    rw [hl]; unfold lam
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (v3ACut n p : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : (v3ACut n p : ℝ) ≤ (v3ACut n p : ℝ) ^ 3 := by
      have : (v3ACut n p : ℝ) ^ 3 = (v3ACut n p : ℝ) * (v3ACut n p : ℝ) ^ 2 := by ring
      rw [this]; exact le_mul_of_one_le_right (by linarith) h1
    have h3 : (1 : ℝ) ≤ v3L n := by linarith
    have h4 : 0 < (v3ACut n p : ℝ) ^ 3 := by positivity
    nlinarith
  set x := 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2
      + 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n) with hx
  have hx0 : 0 ≤ x := by positivity
  have hsmall : 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2 ≤ 1 := by
    have h1 : l * (8 * v3ACut n p) * (l * (8 * v3ACut n p)) ≤ 1 * 1 :=
      mul_le_mul hla hla (by positivity) (by norm_num)
    calc _ = l * (8 * v3ACut n p) * (l * (8 * v3ACut n p)) := by ring
      _ ≤ _ := by linarith
  let Kf : ℕ → ℝ := fun u => if u = v3ACut n p then Real.exp (3 * v3L n) else 1 + x
  have hK : ∀ u ∈ sz n p, 1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2
      + 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Real.exp (κ * v3L n) / v3Mu n p u ≤ Kf u := by
    intro u hu
    have hmu := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
    simp only [Kf]
    split_ifs with h
    · have hmu1 : 1 ≤ v3Mu n p u := by
        rw [h] at hmu ⊢
        have := D.lo
        have h1 : 0 ≤ Real.log (v3Mu n p (v3ACut n p)) := by
          have h2 : 0 ≤ (κ + c) * v3L n := mul_nonneg (by linarith [D.hκ0, D.hc0]) hL0.le
          linarith
        exact (Real.log_nonneg_iff hmu).mp h1
      have hE1 : Real.exp (κ * v3L n) ≤ Real.exp (v3L n) := Real.exp_le_exp.mpr (by
        have := D.hκ1; nlinarith)
      have h1 : 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Real.exp (κ * v3L n) / v3Mu n p u
          ≤ 3 * Real.exp (v3L n) * Real.exp (v3L n) := by
        refine (div_le_self (by positivity) hmu1).trans ?_
        have := hcard u
        rw [← S.exp_L] at this
        gcongr
      have e : Real.exp (3 * v3L n) = Real.exp (v3L n) * Real.exp (v3L n) * Real.exp (v3L n) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 := Real.add_one_le_exp (v3L n)
      rw [e]
      have h3 : 0 < Real.exp (v3L n) * Real.exp (v3L n) := by positivity
      have h4 : 1 ≤ Real.exp (v3L n) * Real.exp (v3L n) := by nlinarith
      nlinarith
    · have huD : u ∈ szD n p := by
        simp only [sz, szD, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
      have h1 := Mid.mu_b S D huD
      have h2 : 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Real.exp (κ * v3L n) / v3Mu n p u
          ≤ 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n) := by
        have := hcard u
        gcongr
      rw [hx]; linarith
  -- split by the number of labels
  have hsplit : ∀ g : Finset (Finset (Fin n)) → ℝ,
      ∑ M ∈ (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter (fun M => cntA n p M ≤ bA n p),
        wt n k p M * g M
      = ∑ t ∈ Finset.range (m0 n p + 1), ∑ M ∈ mt n (sz n p) t, omB n k p (prof M) * g M := by
    intro g
    rw [Finset.sum_filter]
    have hmaps : ∀ M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)), M.card ∈ Finset.range (m0 n p + 1) :=
      fun M hM => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (mem_matchingsIn_iff.mp hM).2.2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hset : (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter (fun M => M.card = t) = mt n (sz n p) t := by
      ext M
      rw [Finset.mem_filter, mem_matchingsIn_iff, mem_mt]
      unfold sz; rw [← labels_eq_setsOf]
      constructor
      · rintro ⟨⟨a, b, -⟩, d⟩; exact ⟨a, b, d⟩
      · rintro ⟨a, b, d⟩; exact ⟨⟨a, b, by omega⟩, d⟩
    rw [hset]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [omB_prof (mem_mt.mp hM).2.1]
    split_ifs <;> ring
  have hω : ∀ m, 0 ≤ omB n k p m := fun m => by unfold omB; split_ifs <;> positivity
  rw [hsplit]
  have h1 := Finset.sum_le_sum fun t (ht : t ∈ Finset.range (m0 n p + 1)) =>
    S.two_copy (U := sz n p) (Finset.Subset.refl _) M₁ hl0 hla (Kf := Kf) (Real.exp_pos (κ * v3L n)).le
      (fun u hu M hM => Mid.Qm S D (sz_le hu) hM) hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hω
  refine h1.trans ?_
  rw [← hsplit]
  unfold annB
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  obtain ⟨hM1, hM2⟩ := Finset.mem_filter.mp hM
  have hMc2 := (mem_matchingsIn_iff.mp hM1).2.2
  have hw := wt_pos n k p M
  have hpM := S.prM_pos M
  have hprod : ∏ W ∈ M, Kf W.card ≤ Real.exp (n * x + 3 * v3L n * bA n p) := by
    calc _ ≤ ∏ W ∈ M, Real.exp (x + if W.card = v3ACut n p then 3 * v3L n else 0) := by
          refine prod_le_real (fun W _ => ?_) fun W _ => ?_
          · simp only [Kf]; split_ifs <;> positivity
          · simp only [Kf]; split_ifs
            · exact Real.exp_le_exp.mpr (by linarith)
            · rw [add_zero]; linarith [Real.add_one_le_exp x]
      _ = Real.exp (M.card * x + cntA n p M * (3 * v3L n)) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have a1 : (M.card : ℝ) ≤ n := le_trans (by exact_mod_cast hMc2) hm0n
          have a2 : (cntA n p M : ℝ) ≤ bA n p := by exact_mod_cast hM2
          have a3 : (M.card : ℝ) * x ≤ n * x := by gcongr
          have a4 : (cntA n p M : ℝ) * (3 * v3L n) ≤ bA n p * (3 * v3L n) := by gcongr
          linarith
  calc wt n k p M * (prM p M * ∏ W ∈ M, Kf W.card)
      ≤ wt n k p M * (prM p M * Real.exp (n * x + 3 * v3L n * bA n p)) := by gcongr
    _ = _ := by ring

/-- The balance of exponents. -/
theorem Mid.expo {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) :
    2 * sD n c - lam n p * sgm n p + (n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n))
          + 3 * v3L n * bA n p) + 2 * (6 * v3L n * (bA n p + 1)) ≤ -(v3L n ^ 2) := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hn := S.n_pos
  have har : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast S.a_nat
  have ha3 := S.a_le_cube
  have hc0 := D.hc0
  have hc1 := D.hc1
  have hcL := Mid.cL S D
  set L := v3L n with hLd
  set a : ℝ := (v3ACut n p : ℝ)
  -- `E = n^{1 - 0.9 c}` bounds all losses, up to powers of `L`
  set E := Real.exp ((1 - 9 / 10 * c) * L) with hE
  have hnE : (n : ℝ) = Real.exp L := S.exp_L.symm
  have hLE : L ^ 10 ≤ E := by
    have h1 := S.Lpow (i := 10) (by norm_num)
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
  -- the gain
  have hgain : lam n p * sgm n p - n * (64 * lam n p ^ 2 * a ^ 2) = n / (1024 * a ^ 4 * L ^ 2) := by
    unfold lam sgm
    change 1 / (256 * a ^ 3 * L) * (n / (2 * a * L)) - n * (64 * (1 / (256 * a ^ 3 * L)) ^ 2 * a ^ 2) = _
    field_simp; norm_num
  have hG : L ^ 20 * E ≤ n / (1024 * a ^ 4 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 1024 * a ^ 4 * L ^ 2 ≤ L ^ 15 := by
      calc _ ≤ 1024 * (L ^ 3) ^ 4 * L ^ 2 := by gcongr
        _ = 1024 * L ^ 14 := by ring
        _ ≤ L * L ^ 14 := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ L ^ 20 * E * L ^ 15 := by gcongr
      _ = L ^ 35 * E := by ring
      _ ≤ L ^ 100 * E := by gcongr; · linarith
                            · norm_num
      _ ≤ Real.exp (c / 100 * L) * E := by gcongr; exact D.poly
      _ = Real.exp (c / 100 * L + (1 - 9 / 10 * c) * L) := by rw [hE, ← Real.exp_add]
      _ ≤ _ := by rw [hnE]; exact Real.exp_le_exp.mpr (by nlinarith)
  -- the losses
  have l1 : sD n c ≤ 10 ^ 6 * E + L ^ 2 := by
    unfold sD etaD
    have : Real.exp (-(9 / 10 * c * v3L n)) * Real.exp (v3L n) = E := by
      rw [← Real.exp_add, hE]; congr 1; rw [← hLd]; ring
    have hE0 : 0 < E := Real.exp_pos _
    calc 2 * (4 * (80 * Real.exp (-(9 / 10 * c * v3L n)) * (2 * (80 * Real.exp (v3L n))))) + v3L n ^ 2
        = 102400 * (Real.exp (-(9 / 10 * c * v3L n)) * Real.exp (v3L n)) + L ^ 2 := by ring
      _ ≤ _ := by rw [this]; linarith
  have l2 : (n : ℝ) * (3 * n * Real.exp (κ * L) / Real.exp ((1 + κ + 9 / 10 * c) * L)) = 3 * E := by
    rw [hnE, hE]
    have : Real.exp L * (3 * Real.exp L * Real.exp (κ * L) / Real.exp ((1 + κ + 9 / 10 * c) * L))
        = 3 * Real.exp (L + L + κ * L - (1 + κ + 9 / 10 * c) * L) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_add]; ring
    rw [this]; congr 2; ring
  have l3 : (bA n p : ℝ) + 1 ≤ 3 * E + L ^ 2 + 2 := by
    have h1 : v3Mu n p (v3ACut n p) ≤ E := by
      have hmu := S.mu_pos S.aCut_loc.2.2.2
      rw [← Real.exp_log hmu]
      exact Real.exp_le_exp.mpr (D.hi.trans (by nlinarith))
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 3 * v3Mu n p (v3ACut n p) + v3L n ^ 2 by
      have := v3Mu_nonneg n (v3ACut n p) S.hp1.le; positivity)
    unfold bA; linarith
  have hbA0 : (0 : ℝ) ≤ bA n p := Nat.cast_nonneg _
  have hE1 : 1 ≤ E := le_trans (one_le_pow₀ (by linarith)) hLE
  have l4 : 3 * L * bA n p + 2 * (6 * L * (bA n p + 1)) ≤ 15 * L * (3 * E + L ^ 2 + 2) := by
    have : 3 * L * bA n p + 2 * (6 * L * (bA n p + 1)) ≤ 15 * L * (bA n p + 1) := by nlinarith
    exact this.trans (by gcongr)
  have l5 : 2 * (10 ^ 6 * E + L ^ 2) + 3 * E + 15 * L * (3 * E + L ^ 2 + 2) + L ^ 2 ≤ L ^ 20 * E := by
    have b1 : L ^ 2 ≤ E := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hLE
    have b2 : 2 * (10 ^ 6 * E + L ^ 2) + 3 * E + 15 * L * (3 * E + L ^ 2 + 2) + L ^ 2
        ≤ (3 * 10 ^ 6 + 100 * L) * E := by
      have : 15 * L * (3 * E + L ^ 2 + 2) ≤ 15 * L * (6 * E) := by gcongr; linarith
      nlinarith
    refine b2.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have b3 : L ^ 2 ≤ L ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e : (n : ℝ) * (64 * lam n p ^ 2 * a ^ 2 + 3 * n * Real.exp (κ * L) / Real.exp ((1 + κ + 9 / 10 * c) * L))
      = n * (64 * lam n p ^ 2 * a ^ 2)
        + n * (3 * n * Real.exp (κ * L) / Real.exp ((1 + κ + 9 / 10 * c) * L)) := by ring
  rw [e, l2]
  linarith

theorem labels_union (S : SZ n k p) : labels n (v3ACut n p)
    = (Finset.univ : Finset (Fin n)).powersetCard (v3ACut n p) ∪ setsOf n (szD n p) := by
  have := S.a_nat
  ext W
  rw [labels_eq_setsOf, mem_setsOf, Finset.mem_union, mem_setsOf, Finset.mem_powersetCard]
  simp only [szD, Finset.mem_insert, Finset.mem_singleton, Finset.subset_univ, true_and]

/-- **Upper tail for two draws** (the one-sided part of (187) that is used for fitting): the uncovered sets of two
draws intersect in too many vertices, `ψ > n / (2 a L)`, with mean quenched probability at most `3 e^{-L²}`. Small
intersections are not bounded here. -/
theorem Mid.bad {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) :
    EI n p (badQ n k p) ≤ 3 * Real.exp (-(v3L n ^ 2)) := by
  have hr := S.prob01
  have hJ0 : 0 < annJ n k p 0 := by
    rw [S.annJ_zero]
    exact pe_pos (fun W hW => hr W (setsOf_sub (szD_sub n p) hW)) fun Y => flZ_pos (wt_pos n k p) Y
  set Λ := labels n (v3ACut n p) with hΛ
  set Λd := setsOf n (szD n p) with hΛd
  set 𝓑 := (matchingsIn (m0 n p) Λ).filter (fun M => cntA n p M ≤ bA n p) with h𝓑
  set D0 := Real.exp (-sD n c) * annJ n k p 0 with hD0
  have hD00 : 0 < D0 := by positivity
  let g1 : Finset (Finset (Fin n)) → ℝ := fun Y => if Real.log (annJ n k p 0) - sD n c
        ≤ Real.log (flZ (m0 n p) (wt n k p) (Y ∩ Λd)) then (0 : ℝ) else 1
  let g2 : Finset (Finset (Fin n)) → ℝ := fun Y => if cntA n p Y ≤ bA n p then (0 : ℝ) else 1
  let cc : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ := fun M₁ M₂ =>
    if sgm n p < psi (matchingVerts M₁) M₂ then wt n k p M₁ * wt n k p M₂ else 0
  have hcc : ∀ M₁ M₂, 0 ≤ cc M₁ M₂ := fun M₁ M₂ => by
    have := wt_pos n k p M₁; have := wt_pos n k p M₂
    simp only [cc]; split_ifs <;> positivity
  have hpt : ∀ Y ⊆ Λ, badQ n k p Y ≤ g1 Y + g2 Y
      + (D0 ^ 2)⁻¹ * ∑ M₁ ∈ 𝓑, ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) := by
    intro Y hY
    have hsum0 : 0 ≤ ∑ M₁ ∈ 𝓑, ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hcc _ _) (by split_ifs <;> norm_num)
    have hq := badQ_mem n k p Y
    have hrest : 0 ≤ (D0 ^ 2)⁻¹ * ∑ M₁ ∈ 𝓑, ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) := by
      positivity
    have g1n : 0 ≤ g1 Y := by simp only [g1]; split_ifs <;> norm_num
    have g2n : 0 ≤ g2 Y := by simp only [g2]; split_ifs <;> norm_num
    by_cases h1 : Real.log (annJ n k p 0) - sD n c ≤ Real.log (flZ (m0 n p) (wt n k p) (Y ∩ Λd))
    swap
    · have : g1 Y = 1 := ite_eq_right h1
      linarith [hq.2]
    by_cases h2 : cntA n p Y ≤ bA n p
    swap
    · have : g2 Y = 1 := ite_eq_right h2
      linarith [hq.2]
    have hZd : D0 ≤ ZZ n k p Y := by
      have h3 : D0 ≤ flZ (m0 n p) (wt n k p) (Y ∩ Λd) := by
        have hf := flZ_pos (m := m0 n p) (wt_pos n k p) (Y ∩ Λd)
        rw [← Real.log_le_log_iff hD00 hf, hD0, Real.log_mul (Real.exp_pos _).ne' hJ0.ne', Real.log_exp]
        linarith
      refine h3.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (matchingsIn_mono_fl Finset.inter_subset_left) fun M _ _ => (wt_pos n k p M).le)
    have hZ := ZZ_pos n k p Y
    refine le_trans ?_ (show (D0 ^ 2)⁻¹ * ∑ M₁ ∈ 𝓑, ∑ M₂ ∈ 𝓑,
      cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) ≤ _ by linarith)
    unfold badQ
    rw [div_eq_inv_mul]
    have hsub : matchingsIn (m0 n p) Y ⊆ 𝓑 := by
      intro M hM
      refine Finset.mem_filter.mpr ⟨matchingsIn_mono_fl hY hM, le_trans ?_ h2⟩
      exact Finset.card_le_card (Finset.filter_subset_filter _ (mem_matchingsIn_iff.mp hM).1)
    refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hD00.le hZd 2)) ?_
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hcc _ _) (by positivity)
    have hterm : ∀ M₁ ∈ matchingsIn (m0 n p) Y, ∀ M₂ ∈ matchingsIn (m0 n p) Y,
        cc M₁ M₂ = cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) := by
      intro M₁ h3 M₂ h4
      rw [ite_eq_left (Finset.union_subset (mem_matchingsIn_iff.mp h3).1 (mem_matchingsIn_iff.mp h4).1), mul_one]
    have hnn : ∀ M₁ M₂, 0 ≤ cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) :=
      fun M₁ M₂ => mul_nonneg (hcc _ _) (by split_ifs <;> norm_num)
    calc _ = ∑ M₁ ∈ matchingsIn (m0 n p) Y, ∑ M₂ ∈ matchingsIn (m0 n p) Y,
          cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun M₁ h3 => Finset.sum_congr rfl fun M₂ h4 => hterm M₁ h3 M₂ h4
      _ ≤ ∑ M₁ ∈ matchingsIn (m0 n p) Y, ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun M₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun M₂ _ _ => hnn _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun M₁ _ _ => Finset.sum_nonneg fun M₂ _ => hnn _ _
  -- the three expectations
  have e1 : EI n p g1 ≤ Real.exp (-(v3L n ^ 2)) := by
    refine le_trans (le_of_eq ?_) (Mid.densD S D)
    unfold EI
    have hdis : Disjoint ((Finset.univ : Finset (Fin n)).powersetCard (v3ACut n p)) Λd := by
      rw [Finset.disjoint_left]
      intro W h3 h4
      have h5 := (Finset.mem_powersetCard.mp h3).2
      have h6 := mem_setsOf.mp h4
      simp only [szD, Finset.mem_insert, Finset.mem_singleton] at h6
      have := S.a_nat; omega
    rw [S.labels_union, pe_union hdis]
    rw [← pe_const ((Finset.univ : Finset (Fin n)).powersetCard (v3ACut n p)) (lr p)
      (prodExp (setsOf n (szD n p)) (lr p) (fun Y => if Real.log (annJ n k p 0) - sD n c
        ≤ Real.log (flZ (m0 n p) (wt n k p) Y) then (0 : ℝ) else 1))]
    refine pe_congr fun X hX => pe_congr fun Y hY => ?_
    have h3 : (X ∪ Y) ∩ Λd = Y := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY]
      have : X ∩ Λd = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hX hdis)
      rw [this, Finset.empty_union]
    simp only [g1, h3]
  have e2 : EI n p g2 ≤ Real.exp (-(v3L n ^ 2)) := S.cntA_tail
  have e3 : EI n p (fun Y => ∑ M₁ ∈ 𝓑, ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0))
      ≤ Real.exp (-(lam n p * sgm n p)) * (Real.exp (n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n))
          + 3 * v3L n * bA n p) * annB n k p ^ 2) := by
    unfold EI
    rw [pe_sum]
    have hin : ∀ M₁ ∈ 𝓑, prodExp Λ (lr p)
          (fun Y => ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0))
        ≤ Real.exp (-(lam n p * sgm n p)) * (Real.exp (n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n))
          + 3 * v3L n * bA n p) * annB n k p) * (wt n k p M₁ * prM p M₁) := by
      intro M₁ hM₁
      have hM₁' := (Finset.mem_filter.mp hM₁).1
      have w1 := wt_pos n k p M₁
      have p1 := S.prM_pos M₁
      rw [pe_sum]
      have h3 : ∀ M₂ ∈ 𝓑, prodExp Λ (lr p) (fun Y => cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0))
          ≤ Real.exp (-(lam n p * sgm n p)) * (wt n k p M₁ * prM p M₁)
            * (wt n k p M₂ * two p (lam n p) M₁ M₂) := by
        intro M₂ hM₂
        have hM₂' := (Finset.mem_filter.mp hM₂).1
        have w2 := wt_pos n k p M₂
        have p2 := S.prM_pos M₂
        have p12 := S.prM_pos (M₂ ∩ M₁)
        rw [pe_mul, pe_superset (Finset.union_subset (mem_matchingsIn_iff.mp hM₁').1 (mem_matchingsIn_iff.mp hM₂').1)]
        have h4 : ∏ W ∈ M₁ ∪ M₂, lr p W = prM p M₁ * prM p M₂ * (prM p (M₂ ∩ M₁))⁻¹ := by
          have h5 := Finset.prod_union_inter (s₁ := M₁) (s₂ := M₂) (f := lr p)
          have h6 : ∏ W ∈ M₁ ∩ M₂, lr p W = prM p (M₂ ∩ M₁) := by rw [Finset.inter_comm]; rfl
          rw [h6] at h5
          rw [eq_mul_inv_iff_mul_eq₀ p12.ne']; exact h5
        rw [h4]
        have htwo : 0 ≤ two p (lam n p) M₁ M₂ := by unfold two; positivity
        simp only [cc]
        split_ifs with hψ
        · unfold two
          have hl0 : 0 ≤ lam n p := by unfold lam; have := S.L_pos; positivity
          have h7 : 1 ≤ Real.exp (-(lam n p * sgm n p)) * Real.exp (lam n p * psi (matchingVerts M₁) M₂) := by
            rw [← Real.exp_add]; refine Real.one_le_exp ?_
            have := mul_le_mul_of_nonneg_left hψ.le hl0; linarith
          calc _ = wt n k p M₁ * wt n k p M₂ * (prM p M₁ * prM p M₂ * (prM p (M₂ ∩ M₁))⁻¹) * 1 := by ring
            _ ≤ wt n k p M₁ * wt n k p M₂ * (prM p M₁ * prM p M₂ * (prM p (M₂ ∩ M₁))⁻¹)
                * (Real.exp (-(lam n p * sgm n p)) * Real.exp (lam n p * psi (matchingVerts M₁) M₂)) := by
                gcongr
            _ = _ := by ring
        · rw [zero_mul]; positivity
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      have h8 := mul_le_mul_of_nonneg_left (Mid.inner S D hM₁')
        (show 0 ≤ Real.exp (-(lam n p * sgm n p)) * (wt n k p M₁ * prM p M₁) by positivity)
      refine h8.trans (le_of_eq ?_); ring
    refine (Finset.sum_le_sum hin).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    have : ∑ M ∈ 𝓑, wt n k p M * prM p M = annB n k p := rfl
    rw [this]; ring
  have hE := pe_mono hr hpt
  rw [pe_add, pe_add, pe_mul] at hE
  have e4 : (D0 ^ 2)⁻¹ * EI n p (fun Y => ∑ M₁ ∈ 𝓑, ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0))
      ≤ Real.exp (-(v3L n ^ 2)) := by
    set A := n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n)) + 3 * v3L n * bA n p with hA
    have hB0 : 0 ≤ annB n k p := Finset.sum_nonneg fun M _ => mul_nonneg (wt_pos _ _ _ _).le (S.prM_pos M).le
    have h5 := S.annB_le (k := k)
    have hbal := Mid.expo S D
    rw [← hA] at hbal
    calc _ ≤ (D0 ^ 2)⁻¹ * (Real.exp (-(lam n p * sgm n p)) * (Real.exp A
          * (Real.exp (6 * v3L n * (bA n p + 1)) * annJ n k p 0) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (e3.trans ?_) (by positivity)
          gcongr
      _ = Real.exp (2 * sD n c - lam n p * sgm n p + A + 2 * (6 * v3L n * (bA n p + 1))) := by
          have x1 : Real.exp (2 * sD n c - lam n p * sgm n p + A + 2 * (6 * v3L n * (bA n p + 1)))
              = (Real.exp (-sD n c) ^ 2)⁻¹ * (Real.exp (-(lam n p * sgm n p)) * (Real.exp A
                * Real.exp (6 * v3L n * (bA n p + 1)) ^ 2)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add,
              ← Real.exp_add, ← Real.exp_add]
            congr 1; push_cast; ring
          rw [x1, hD0]
          field_simp
      _ ≤ _ := Real.exp_le_exp.mpr hbal
  unfold EI at e1 e2 e4 ⊢
  linarith

/-- The error in Lemma 16.3. -/
noncomputable def errD (n : ℕ) (κ p : ℝ) : ℝ :=
  2 * (Real.exp (2 / v3L n) - 1 + 3 * Real.exp (κ * v3L n - v3L n ^ 2)
    + 2 * Real.exp (-((m0 n p - 1 : ℕ) : ℝ) / 10))
    + 2 * (Real.exp (epsH p) - 1) ^ 2 * (Real.exp (2 / v3L n) + 3 * Real.exp (κ * v3L n - v3L n ^ 2))

/-- `E avg_W 𝒫_W² ≤ 1 + o(1)` and `E avg_W (𝒫_W - 1)² = o(1)`. -/
theorem Mid.Pf_ms {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => Pf n k p Y W ^ 2)
      ≤ (n.choose u : ℝ) * (Real.exp (2 / v3L n) + 3 * Real.exp (κ * v3L n - v3L n ^ 2)) ∧
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (Pf n k p Y W - 1) ^ 2)
      ≤ (n.choose u : ℝ) * (Real.exp (2 / v3L n) - 1 + 3 * Real.exp (κ * v3L n - v3L n ^ 2)
        + 2 * Real.exp (-((m0 n p - 1 : ℕ) : ℝ) / 10)) := by
  have hr := S.prob01
  have hch : (0 : ℝ) ≤ (n.choose u : ℝ) := Nat.cast_nonneg _
  have hbad := Mid.bad S D
  have hsq : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => Pf n k p Y W ^ 2)
      ≤ (n.choose u : ℝ) * (Real.exp (2 / v3L n) + 3 * Real.exp (κ * v3L n - v3L n ^ 2)) := by
    unfold EI at hbad ⊢
    rw [← pe_sum]
    refine (pe_mono hr fun Y hY => S.Pf_sq (fun u hu M hM => Mid.Qm S D hu hM) hY hu).trans ?_
    rw [pe_mul, pe_add, pe_const, pe_mul]
    refine mul_le_mul_of_nonneg_left ?_ hch
    have h1 := mul_le_mul_of_nonneg_left hbad (Real.exp_pos (κ * v3L n)).le
    have h2 : Real.exp (κ * v3L n - v3L n ^ 2) = Real.exp (κ * v3L n) * Real.exp (-(v3L n ^ 2)) := by
      rw [← Real.exp_add]; congr 1
    rw [h2]; linarith
  refine ⟨hsq, ?_⟩
  have hsat := S.quench_tail S.demand_pred.2 S.demand_pred.1
  have e1 : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (Pf n k p Y W - 1) ^ 2)
      = ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => Pf n k p Y W ^ 2)
        - 2 * EI n p (fun Y => ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, Pf n k p Y W)
        + (n.choose u : ℝ) := by
    unfold EI
    rw [pe_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : (n.choose u : ℝ) = ∑ _W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    have h2 : (fun Y => (Pf n k p Y W - 1) ^ 2) = fun Y => Pf n k p Y W ^ 2 - 2 * Pf n k p Y W + 1 := by
      funext Y; ring
    rw [h2, pe_add, pe_sub, pe_mul, pe_const]
  have e2 : EI n p (fun Y => ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, Pf n k p Y W)
      = (n.choose u : ℝ) * (1 - EI n p (qq n k p (m0 n p - 1))) := by
    unfold EI
    rw [pe_congr fun Y hY => S.sum_Pf hY hu, pe_mul, pe_sub, pe_const]
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hsat hch
  nlinarith

/-- **Lemma 16.3 for one layer**: the relative increments `y_W` are close to `1` in mean square. -/
theorem Mid.layer {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)
      ≤ (n.choose u : ℝ) * errD n κ p := by
  have hr := S.prob01
  obtain ⟨h1, h2⟩ := Mid.Pf_ms S D hu
  obtain ⟨e0, -⟩ := S.epsH_pos
  have hpt : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)
      ≤ 2 * EI n p (fun Y => (Pf n k p Y W - 1) ^ 2)
        + 2 * (Real.exp (epsH p) - 1) ^ 2 * EI n p (fun Y => Pf n k p Y W ^ 2) := by
    intro W hW
    have hWΛ : W ∈ labels n (v3ACut n p) := by
      rw [labels_eq_setsOf]; exact mem_setsOf.mpr ((Finset.mem_powersetCard.mp hW).2 ▸ hu)
    unfold EI
    rw [← pe_mul, ← pe_mul, ← pe_add]
    refine pe_mono hr fun Y hY => ?_
    obtain ⟨a1, a2, a3⟩ := S.yy_Pf hY hWΛ
    set P := Pf n k p Y W
    set y := yy n k p Y W
    set E := Real.exp (epsH p) with hE
    have hE1 : 1 ≤ E := Real.one_le_exp e0.le
    have h3 : |y - P| ≤ (E - 1) * P := by
      have h4 : (2 - E) * P ≤ y := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ a3) a1
        have h5 : Real.exp (-epsH p) = E⁻¹ := Real.exp_neg _
        rw [h5]
        have h6 : 0 < E := by linarith
        rw [← one_div, le_div_iff₀ h6]; nlinarith [sq_nonneg (E - 1)]
      rw [abs_le]; constructor <;> linarith
    have h7 : (y - P) ^ 2 ≤ ((E - 1) * P) ^ 2 := by
      rw [← sq_abs (y - P)]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h8 : (y - 1) ^ 2 ≤ 2 * (P - 1) ^ 2 + 2 * (y - P) ^ 2 := by nlinarith [sq_nonneg ((y - P) - (P - 1))]
    have h9 : ((E - 1) * P) ^ 2 = (E - 1) ^ 2 * P ^ 2 := mul_pow _ _ _
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (Real.exp (epsH p) - 1) ^ 2 by positivity)
  unfold errD
  nlinarith

end SZ

end ChiGnpE2E.Corr
