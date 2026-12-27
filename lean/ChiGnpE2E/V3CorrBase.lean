module

public import ChiGnpE2E.V3CorrGain
public import ChiGnpE2E.V3CorrRound
import Mathlib.Tactic

/-!
# Product Measures for the Planted Laws (`V3CorrBase`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Tools for Sections 14 and 15 of Paper 13 v4. All graphs are random edge sets with independent
coordinates and arbitrary densities (`prodExp`).

* `pe_fkg`, `pe_fkg_anti`: Harris' inequality for different densities.
* `pe_lik`: change of measure by a product likelihood ratio, with exact normaliser.
* `pe_del`, `pe_bits`: deletion of a fixed set, and of independent bits.
* `pe_rate`: lowering the densities of a functional with small relative decrements.
* `pe_few`: the expected value of `ρ^{(e - 2)₊}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {α : Type*} [DecidableEq α]

/-- Harris' inequality: increasing functions are positively correlated. -/
theorem pe_fkg {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {f g : Finset α → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    prodExp D r f * prodExp D r g ≤ prodExp D r (fun Y => f Y * g Y) := by
  induction D using Finset.induction_on generalizing f g with
  | empty => simp [pe_empty]
  | insert W D hW ih =>
    obtain ⟨h1, h2, h3⟩ := hr.of_insert
    rw [pe_insert hW, pe_insert hW, pe_insert hW]
    have mf : Monotone fun Y => f (insert W Y) := fun Y Z h => hf (Finset.insert_subset_insert _ h)
    have mg : Monotone fun Y => g (insert W Y) := fun Y Z h => hg (Finset.insert_subset_insert _ h)
    have i1 := ih h1 hf hg
    have i2 := ih h1 mf mg
    have a1 : prodExp D r f ≤ prodExp D r fun Y => f (insert W Y) :=
      pe_mono h1 fun Y _ => hf (Finset.subset_insert _ _)
    have b1 : prodExp D r g ≤ prodExp D r fun Y => g (insert W Y) :=
      pe_mono h1 fun Y _ => hg (Finset.subset_insert _ _)
    have e1 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.mpr h3)
    have e2 := mul_le_mul_of_nonneg_left i2 h2
    have e3 := mul_nonneg (mul_nonneg h2 (sub_nonneg.mpr h3))
      (mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1))
    nlinarith

/-- Harris' inequality for a decreasing and an increasing function. -/
theorem pe_fkg_anti {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {f g : Finset α → ℝ}
    (hf : Antitone f) (hg : Monotone g) :
    prodExp D r (fun Y => f Y * g Y) ≤ prodExp D r f * prodExp D r g := by
  have h := pe_fkg hr (f := fun Y => (-1) * f Y) (fun Y Z h => by simpa using hf h) hg
  have e : prodExp D r (fun Y => (-1) * f Y * g Y) = (-1) * prodExp D r (fun Y => f Y * g Y) := by
    rw [← pe_mul]; exact pe_congr fun Y _ => by ring
  rw [e, pe_mul] at h
  linarith

/-- Deleting the fixed set `U` sets the densities on `U` to zero. -/
theorem pe_del (D U : Finset α) (r : α → ℝ) (f : Finset α → ℝ) :
    prodExp D r (fun Y => f (Y \ U)) = prodExp D (fun e => if e ∈ U then 0 else r e) f := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [pe_empty]
  | insert W D hW ih =>
    rw [pe_insert hW, pe_insert hW, ih]
    by_cases h : W ∈ U
    · have : (fun Y => f (insert W Y \ U)) = fun Y => f (Y \ U) := by
        funext Y; rw [Finset.insert_sdiff_of_mem _ h]
      rw [this, ih]; simp only [h, ite_true]; ring
    · have : (fun Y => f (insert W Y \ U)) = fun Y => (fun Z => f (insert W Z)) (Y \ U) := by
        funext Y; rw [Finset.insert_sdiff_of_notMem _ h]
      rw [this, ih fun Z => f (insert W Z)]; simp only [h, ite_false]

/-- Product likelihood: factor `a e` for each present pair and `b e` for each absent pair. -/
noncomputable def lik (D : Finset α) (a b : α → ℝ) (Y : Finset α) : ℝ :=
  ∏ e ∈ D, if e ∈ Y then a e else b e

theorem lik_split {D Y : Finset α} (hY : Y ⊆ D) (a b : α → ℝ) :
    lik D a b Y = (∏ e ∈ Y, a e) * ∏ e ∈ D \ Y, b e := by
  unfold lik
  rw [← Finset.prod_sdiff hY, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun e he => by simp [he]
  · exact Finset.prod_congr rfl fun e he => by simp [(Finset.mem_sdiff.mp he).2]

theorem lik_mul (D : Finset α) (a b a' b' : α → ℝ) (Y : Finset α) :
    lik D a b Y * lik D a' b' Y = lik D (fun e => a e * a' e) (fun e => b e * b' e) Y := by
  unfold lik
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by split_ifs <;> rfl

theorem lik_nonneg {D : Finset α} {a b : α → ℝ} (ha : ∀ e ∈ D, 0 ≤ a e) (hb : ∀ e ∈ D, 0 ≤ b e)
    (Y : Finset α) : 0 ≤ lik D a b Y :=
  Finset.prod_nonneg fun e he => by split_ifs; exacts [ha e he, hb e he]

/-- **Change of measure.** A product likelihood changes the densities to `r a / N` and contributes the
normaliser `∏ N`. -/
theorem pe_lik {D : Finset α} {r a b N : α → ℝ} (hN : ∀ e ∈ D, r e * a e + (1 - r e) * b e = N e)
    (h0 : ∀ e ∈ D, N e ≠ 0) (f : Finset α → ℝ) :
    prodExp D r (fun Y => lik D a b Y * f Y)
      = (∏ e ∈ D, N e) * prodExp D (fun e => r e * a e / N e) f := by
  unfold prodExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y hY => ?_
  have hYD := Finset.mem_powerset.mp hY
  beta_reduce
  rw [lik_split hYD, ← Finset.prod_sdiff hYD (f := N)]
  have h1 : (∏ e ∈ Y, N e) * ∏ e ∈ Y, (r e * a e / N e) = (∏ e ∈ Y, r e) * ∏ e ∈ Y, a e := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e he => by have := h0 e (hYD he); field_simp
  have h2 : (∏ e ∈ D \ Y, N e) * ∏ e ∈ D \ Y, (1 - r e * a e / N e)
      = (∏ e ∈ D \ Y, (1 - r e)) * ∏ e ∈ D \ Y, b e := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he => ?_
    have heD := (Finset.mem_sdiff.mp he).1
    have := h0 e heD
    rw [mul_sub, mul_one, mul_div_cancel₀ _ this, ← hN e heD]; ring
  calc _ = ((∏ e ∈ Y, r e) * ∏ e ∈ Y, a e) * ((∏ e ∈ D \ Y, (1 - r e)) * ∏ e ∈ D \ Y, b e) * f Y := by
        ring
    _ = _ := by rw [← h1, ← h2]; ring

/-- Coordinates outside `D` do not matter, and coordinates in `D` enter linearly. -/
theorem pe_erase_rate (D : Finset α) (r : α → ℝ) (w : α) (t : ℝ) (f : Finset α → ℝ) :
    (1 - t) * prodExp D r f + t * prodExp D r (fun Y => f (Y.erase w))
      = prodExp D (fun e => if e = w then r e * (1 - t) else r e) f := by
  by_cases hw : w ∈ D
  · obtain ⟨D', h', rfl⟩ : ∃ D', w ∉ D' ∧ D = insert w D' :=
      ⟨D.erase w, Finset.notMem_erase _ _, (Finset.insert_erase hw).symm⟩
    have hc : ∀ g : Finset α → ℝ,
        prodExp D' (fun e => if e = w then r e * (1 - t) else r e) g = prodExp D' r g := fun g =>
      pe_congr_r (fun e he => by
        have : e ≠ w := fun h => h' (h ▸ he)
        simp [this]) g
    rw [pe_insert h', pe_insert h', pe_insert h', hc, hc]
    have e1 : prodExp D' r (fun Y => f (Y.erase w)) = prodExp D' r f :=
      pe_congr fun Y hY => by rw [Finset.erase_eq_of_notMem fun h => h' (hY h)]
    have e2 : prodExp D' r (fun Y => f ((insert w Y).erase w)) = prodExp D' r f :=
      pe_congr fun Y hY => by rw [Finset.erase_insert fun h => h' (hY h)]
    rw [e1, e2]; simp only [ite_true]; ring
  · have e1 : prodExp D r (fun Y => f (Y.erase w)) = prodExp D r f :=
      pe_congr fun Y hY => by rw [Finset.erase_eq_of_notMem fun h => hw (hY h)]
    have e2 : prodExp D (fun e => if e = w then r e * (1 - t) else r e) f = prodExp D r f :=
      pe_congr_r (fun e he => by
        have : e ≠ w := fun h => hw (h ▸ he)
        simp [this]) f
    rw [e1, e2]; ring

/-- Deleting independent bits of rate `t` on `U` multiplies the densities on `U` by `1 - t`. -/
theorem pe_bits (D U : Finset α) (r : α → ℝ) (t : ℝ) (f : Finset α → ℝ) :
    prodExp D r (fun Y => powersetExp U t (fun b => f (Y \ b)))
      = prodExp D (fun e => if e ∈ U then r e * (1 - t) else r e) f := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [powersetExp, bernoulliWeight]
  | insert w U hw ih =>
    have e0 : (fun Y => powersetExp (insert w U) t (fun b => f (Y \ b)))
        = fun Y => (1 - t) * powersetExp U t (fun b => f (Y \ b))
          + t * powersetExp U t (fun b => (fun Z => f (Z.erase w)) (Y \ b)) := by
      funext Y
      rw [powersetExp_insert hw]
      congr 2
      refine congrArg _ (funext fun b => ?_)
      congr 1
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    rw [e0, pe_add, pe_mul, pe_mul, ih, ih fun Z => f (Z.erase w), pe_erase_rate]
    refine pe_congr_r (fun e _ => ?_) f
    by_cases h1 : e = w
    · subst h1; simp [hw]
    · simp [h1]

/-- Lowering the densities increases a decreasing functional with relative decrements `h` only a
little. -/
theorem pe_rate {D : Finset α} {r r' h : α → ℝ} (h0 : ∀ e ∈ D, 0 ≤ r' e) (h1 : ∀ e ∈ D, r' e ≤ r e)
    (h2 : ∀ e ∈ D, r e ≤ 1 / 2) (hh0 : ∀ e, 0 ≤ h e) (hh1 : ∀ e, h e ≤ 1) {f : Finset α → ℝ}
    (hf : ∀ S, 0 < f S) (hanti : ∀ S e, f (insert e S) ≤ f S)
    (hstep : ∀ S e, f S - f (insert e S) ≤ h e * f S) :
    prodExp D r' f ≤ Real.exp (2 * ∑ e ∈ D, (r e - r' e) * h e) * prodExp D r f := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [pe_empty]
  | insert W D hW ih =>
    have m : ∀ e ∈ D, e ∈ insert W D := fun e he => Finset.mem_insert_of_mem he
    have hr01 : Prob01 D r := fun e he => ⟨(h0 e (m e he)).trans (h1 e (m e he)), by
      linarith [h2 e (m e he)]⟩
    have hr01' : Prob01 D r' := fun e he => ⟨h0 e (m e he), by
      linarith [h2 e (m e he), h1 e (m e he)]⟩
    have i0 := ih (fun e he => h0 e (m e he)) (fun e he => h1 e (m e he)) (fun e he => h2 e (m e he))
      hf hanti hstep
    have i1 := ih (fun e he => h0 e (m e he)) (fun e he => h1 e (m e he)) (fun e he => h2 e (m e he))
      (f := fun S => f (insert W S)) (fun S => hf _)
      (fun S e => by rw [Finset.insert_comm]; exact hanti _ _)
      (fun S e => by rw [Finset.insert_comm]; exact hstep _ _)
    rw [pe_insert hW, pe_insert hW, Finset.sum_insert hW]
    set A := prodExp D r' f
    set A' := prodExp D r' fun Y => f (insert W Y)
    set E := Real.exp (2 * ∑ e ∈ D, (r e - r' e) * h e)
    have w0 := h0 W (Finset.mem_insert_self _ _)
    have w1 := h1 W (Finset.mem_insert_self _ _)
    have w2 := h2 W (Finset.mem_insert_self _ _)
    have hA : 0 < A := pe_pos hr01' hf
    have hA1 : A' ≤ A := pe_mono hr01' fun Y _ => hanti _ _
    have hA2 : A - A' ≤ h W * A := by
      rw [← pe_mul, ← pe_sub]; exact pe_mono hr01' fun Y _ => hstep _ _
    have hW0 := hh0 W
    have hW1 := hh1 W
    set δ := (r W - r' W) * h W with hδ
    have hδ0 : 0 ≤ δ := mul_nonneg (by linarith) hW0
    have key : (1 - r' W) * A + r' W * A' ≤ (1 + 2 * δ) * ((1 - r W) * A + r W * A') := by
      have b1 : A / 2 ≤ (1 - r W) * A + r W * A' := by nlinarith
      have b2 : (1 - r' W) * A + r' W * A' - ((1 - r W) * A + r W * A') ≤ δ * A := by
        have : (r W - r' W) * (A - A') ≤ (r W - r' W) * (h W * A) :=
          mul_le_mul_of_nonneg_left hA2 (by linarith)
        rw [hδ]; linarith
      nlinarith
    have b3 : (1 - r W) * A + r W * A' ≤ E * ((1 - r W) * prodExp D r f
        + r W * prodExp D r fun Y => f (insert W Y)) := by
      have c1 := mul_le_mul_of_nonneg_left i0 (show 0 ≤ 1 - r W by linarith)
      have c2 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ r W by linarith)
      linarith
    have b4 : 1 + 2 * δ ≤ Real.exp (2 * δ) := by linarith [Real.add_one_le_exp (2 * δ)]
    have hB0 : 0 ≤ (1 - r W) * A + r W * A' := by
      have : 0 ≤ A' := (pe_pos hr01' fun S => hf _).le
      have := mul_nonneg (show 0 ≤ r W by linarith) this
      have := mul_nonneg (show 0 ≤ 1 - r W by linarith) hA.le
      linarith
    calc _ ≤ (1 + 2 * δ) * ((1 - r W) * A + r W * A') := key
      _ ≤ Real.exp (2 * δ) * (E * ((1 - r W) * prodExp D r f
        + r W * prodExp D r fun Y => f (insert W Y))) := by gcongr
      _ = _ := by rw [mul_add 2 δ, Real.exp_add]; ring

/-- Few present pairs: if all densities on `Q` are at least `p`, then `E ρ^{(e(Q) - j)₊}` is at most
`(1 + |Q|)^j e^{ρ |Q|} (1 - p)^{|Q|}`. -/
theorem pe_few {D Q : Finset α} (hQ : Q ⊆ D) {r : α → ℝ} {p ρ : ℝ} (hr : Prob01 D r)
    (h1 : ∀ e ∈ Q, p ≤ r e) (h2 : ∀ e ∈ Q, r e ≤ 1 / 2) (hρ0 : 0 ≤ ρ) (hp : p ≤ 1) (j : ℕ) :
    prodExp D r (fun Y => ρ ^ ((Y ∩ Q).card - j))
      ≤ (1 + Q.card : ℝ) ^ j * Real.exp (ρ * Q.card) * (1 - p) ^ Q.card := by
  induction D using Finset.induction_on generalizing Q j with
  | empty =>
    have : Q = ∅ := Finset.subset_empty.mp hQ
    subst this; simp [pe_empty]
  | insert W D hW ih =>
    obtain ⟨g1, g2, g3⟩ := hr.of_insert
    rw [pe_insert hW]
    by_cases hWQ : W ∈ Q
    · set Q' := Q.erase W with hQ'
      have hQD : Q' ⊆ D := fun e he => by
        obtain ⟨a1, a2⟩ := Finset.mem_erase.mp he
        exact (Finset.mem_insert.mp (hQ a2)).resolve_left a1
      have hc : Q.card = Q'.card + 1 := (Finset.card_erase_add_one hWQ).symm
      have k1 : ∀ e ∈ Q', p ≤ r e := fun e he => h1 e (Finset.mem_of_mem_erase he)
      have k2 : ∀ e ∈ Q', r e ≤ 1 / 2 := fun e he => h2 e (Finset.mem_of_mem_erase he)
      have e0 : ∀ i, prodExp D r (fun Y => ρ ^ ((Y ∩ Q).card - i))
          = prodExp D r (fun Y => ρ ^ ((Y ∩ Q').card - i)) := fun i => pe_congr fun Y hY => by
        have : Y ∩ Q = Y ∩ Q' := by
          ext x; simp only [Finset.mem_inter, hQ', Finset.mem_erase]
          exact ⟨fun h => ⟨h.1, fun h3 => hW (h3 ▸ hY h.1), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
        rw [this]
      have e1 : prodExp D r (fun Y => ρ ^ ((insert W Y ∩ Q).card - j))
          = prodExp D r (fun Y => ρ ^ ((Y ∩ Q').card + 1 - j)) := pe_congr fun Y hY => by
        have : insert W Y ∩ Q = insert W (Y ∩ Q') := by
          ext x; simp only [Finset.mem_inter, hQ', Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h3⟩
            · exact Or.inl h
            · exact Or.inr ⟨h, fun h4 => hW (h4 ▸ hY h), h3⟩
          · rintro (h | h)
            · exact ⟨Or.inl h, h ▸ hWQ⟩
            · exact ⟨Or.inr h.1, h.2.2⟩
        rw [this, Finset.card_insert_of_notMem fun h => hW (hY (Finset.mem_inter.mp h).1)]
      rw [e0, e1]
      set m : ℝ := (Q'.card : ℝ) with hm
      have hm0 : 0 ≤ m := Nat.cast_nonneg _
      set X := Real.exp (ρ * m) * (1 - p) ^ Q'.card with hX
      have hX0 : 0 ≤ X := mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
      have w1 := h1 W hWQ
      have w2 := h2 W hWQ
      have eX : Real.exp (ρ * Q.card) * (1 - p) ^ Q.card = Real.exp ρ * (1 - p) * X := by
        rw [hc, hX, pow_succ]; push_cast; rw [← hm, mul_add, Real.exp_add, mul_one]; ring
      have hexp : 1 + ρ ≤ Real.exp ρ := by linarith [Real.add_one_le_exp ρ]
      rw [mul_assoc, eX, hc]; push_cast; rw [← hm]
      have t0 := ih hQD g1 k1 k2 j
      rw [mul_assoc, ← hm, ← hX] at t0
      rcases j with _ | j
      · have t1 : prodExp D r (fun Y => ρ ^ ((Y ∩ Q').card + 1 - 0))
            = ρ * prodExp D r (fun Y => ρ ^ ((Y ∩ Q').card - 0)) := by
          rw [← pe_mul]; exact pe_congr fun Y _ => by simp [pow_succ]; ring
        rw [t1]
        simp only [pow_zero, one_mul] at t0 ⊢
        have : (1 - r W) + r W * ρ ≤ Real.exp ρ * (1 - p) := by
          have : (1 - r W) + r W * ρ ≤ (1 + ρ) * (1 - p) := by nlinarith
          exact this.trans (mul_le_mul_of_nonneg_right hexp (by linarith))
        have h5 : 0 ≤ (1 - r W) + r W * ρ := by nlinarith
        calc _ = ((1 - r W) + r W * ρ) * prodExp D r (fun Y => ρ ^ ((Y ∩ Q').card - 0)) := by ring
          _ ≤ ((1 - r W) + r W * ρ) * X := mul_le_mul_of_nonneg_left t0 h5
          _ ≤ _ := mul_le_mul_of_nonneg_right this hX0
      · have t1 := ih hQD g1 k1 k2 j
        rw [mul_assoc, ← hm, ← hX] at t1
        have e2 : (fun Y : Finset α => ρ ^ ((Y ∩ Q').card + 1 - (j + 1)))
            = fun Y => ρ ^ ((Y ∩ Q').card - j) := by
          funext Y; rw [Nat.add_sub_add_right]
        rw [e2]
        have hm1 : 0 ≤ (1 + m) ^ j := by positivity
        have h5 : (1 + m) ^ (j + 1) + (1 + m) ^ j ≤ (1 + (m + 1)) ^ (j + 1) := by
          have : (1 + m) ^ j ≤ (1 + (m + 1)) ^ j := by gcongr; linarith
          calc _ = (1 + (m + 1)) * (1 + m) ^ j := by ring
            _ ≤ (1 + (m + 1)) * (1 + (m + 1)) ^ j := by gcongr
            _ = _ := by ring
        have h6 : 1 ≤ Real.exp ρ := Real.one_le_exp hρ0
        have h7 : 0 ≤ (1 + m) ^ (j + 1) := by positivity
        calc _ ≤ (1 - r W) * ((1 + m) ^ (j + 1) * X) + r W * ((1 + m) ^ j * X) := by
              refine add_le_add (mul_le_mul_of_nonneg_left t0 (by linarith)) ?_
              exact mul_le_mul_of_nonneg_left t1 g2
          _ ≤ (1 - p) * ((1 + m) ^ (j + 1) * X) + (1 - p) * ((1 + m) ^ j * X) := by
              refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ?_
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ((1 + m) ^ (j + 1) + (1 + m) ^ j) * (1 * (1 - p) * X) := by ring
          _ ≤ (1 + (m + 1)) ^ (j + 1) * (Real.exp ρ * (1 - p) * X) := by
              have h8 : 0 ≤ 1 - p := by linarith
              gcongr
    · have e1 : prodExp D r (fun Y => ρ ^ ((insert W Y ∩ Q).card - j))
          = prodExp D r (fun Y => ρ ^ ((Y ∩ Q).card - j)) := pe_congr fun Y _ => by
        rw [Finset.insert_inter_of_notMem hWQ]
      have hQD : Q ⊆ D := fun e he =>
        (Finset.mem_insert.mp (hQ he)).resolve_left fun h => hWQ (h ▸ he)
      rw [e1, ← add_mul, sub_add_cancel, one_mul]
      exact ih hQD g1 h1 h2 j

/-- `G(n, p)` in terms of product measures. -/
theorem gnp_pe (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p f = prodExp (edgePairs n) (fun _ => p) (fun E => f (graphOfFinset E)) := by
  rw [gnpExp_eq_powersetExp, pe_uniform fun _ _ => rfl]

end ChiGnpE2E.Corr
