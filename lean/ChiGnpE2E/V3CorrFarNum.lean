module

public import ChiGnpE2E.V3CorrSmallSum
import Mathlib.Tactic

/-!
# Cancellation of the Exponent (`V3CorrFarNum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

* `pe_comm`, `pe_union2`: two independent sets of deletions.
* `tilt_out`: removing the factor `θ^{|b ∩ T|}` from an average over independent bits. This gives the
  cross incidences `-z (f₂ c₁ + f₁ c₂)` of (171) of Paper 13 v4 without a concentration estimate.
* `cancel`: the four groups of terms in Lemma 15.2 add up to at most `n^{-0.8}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Two sets of bits -/

theorem pe_comm {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Finset α) (D' : Finset β) (r : α → ℝ)
    (r' : β → ℝ) (F : Finset α → Finset β → ℝ) :
    prodExp D r (fun X => prodExp D' r' (fun Y => F X Y)) = prodExp D' r' (fun Y => prodExp D r (fun X => F X Y)) := by
  induction D using Finset.induction_on generalizing F with
  | empty => simp_rw [pe_empty]
  | insert W D hW ih =>
    simp_rw [pe_insert hW]
    rw [ih, ih (fun X => F (insert W X)), pe_add, pe_mul, pe_mul]

theorem pe_union2 {α : Type*} [DecidableEq α] (D : Finset α) (r r' : α → ℝ) (F : Finset α → ℝ) :
    prodExp D r (fun X => prodExp D r' (fun Y => F (X ∪ Y)))
      = prodExp D (fun e => 1 - (1 - r e) * (1 - r' e)) F := by
  induction D using Finset.induction_on generalizing F with
  | empty => simp [pe_empty]
  | insert W D hW ih =>
    simp_rw [pe_insert hW]
    have e1 : ∀ X Y : Finset α, X ∪ insert W Y = insert W (X ∪ Y) := fun X Y => Finset.union_insert _ _ _
    have e2 : ∀ X Y : Finset α, insert W X ∪ Y = insert W (X ∪ Y) := fun X Y => Finset.insert_union _ _ _
    have e3 : ∀ X Y : Finset α, insert W X ∪ insert W Y = insert W (X ∪ Y) := fun X Y => by
      rw [e1, e2, Finset.insert_idem]
    simp_rw [e1, e2, Finset.insert_idem]
    simp_rw [pe_add, pe_mul]
    rw [ih, ih (fun Z => F (insert W Z))]
    ring

/-- Removing the factor `θ^{|b ∩ T|}` from an average over bits. -/
theorem tilt_out {α : Type*} [DecidableEq α] {D T : Finset α} (hT : T ⊆ D) {r h : α → ℝ} {φ θ x y : ℝ}
    (hr0 : ∀ e, 0 ≤ r e) (hrT : ∀ e ∈ T, r e = φ) (hr1 : ∀ e, r e ≤ y) (hy : y ≤ 1 / 4) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hx : 1 - θ ≤ x) {K : Finset α → ℝ} (hK : ∀ S, 0 < K S) (hanti : ∀ S e, K (insert e S) ≤ K S)
    (hstep : ∀ S e, K S - K (insert e S) ≤ h e * K S) (hh0 : ∀ e, 0 ≤ h e) (hh1 : ∀ e, h e ≤ 1) :
    prodExp D r (fun b => K b * θ ^ (b ∩ T).card)
      ≤ Real.exp (-(φ * (1 - θ)) * T.card) * (Real.exp (4 * y * x * ∑ e ∈ D, h e) * prodExp D r K) := by
  set N : α → ℝ := fun e => if e ∈ T then 1 - r e * (1 - θ) else 1 with hN
  have hr4 : ∀ e, r e ≤ 1 / 4 := fun e => (hr1 e).trans hy
  have hN0 : ∀ e, 3 / 4 ≤ N e := fun e => by
    simp only [hN]; split_ifs
    · have := hr0 e; have := hr4 e; nlinarith
    · norm_num
  have hNe : ∀ e ∈ D, r e * (if e ∈ T then θ else 1) + (1 - r e) * 1 = N e := fun e _ => by
    simp only [hN]; split_ifs <;> ring
  have h1 := pe_lik (b := fun _ => (1 : ℝ)) hNe (fun e _ => (by linarith [hN0 e] : N e ≠ 0)) K
  have h2 : ∀ b ⊆ D, lik D (fun e => if e ∈ T then θ else 1) (fun _ => (1 : ℝ)) b = θ ^ (b ∩ T).card := by
    intro b hb
    rw [lik_split hb, Finset.prod_const_one, mul_one, ← Finset.prod_filter, Finset.prod_const,
      Finset.filter_mem_eq_inter]
  have h3 : prodExp D r (fun b => K b * θ ^ (b ∩ T).card)
      = prodExp D r (fun b => lik D (fun e => if e ∈ T then θ else 1) (fun _ => (1 : ℝ)) b * K b) :=
    pe_congr fun b hb => by rw [h2 b hb, mul_comm]
  rw [h3, h1]
  set r' : α → ℝ := fun e => r e * (if e ∈ T then θ else 1) / N e with hr'
  have h4 : ∏ e ∈ D, N e ≤ Real.exp (-(φ * (1 - θ)) * T.card) := by
    have e1 : ∏ e ∈ D, N e = ∏ e ∈ T, (1 - φ * (1 - θ)) := by
      simp only [hN]
      rw [← Finset.prod_filter]
      have : D.filter (fun e => e ∈ T) = T := by
        ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
      rw [this]; exact Finset.prod_congr rfl fun e he => by rw [hrT e he]
    rw [e1, Finset.prod_const, mul_comm (-(φ * (1 - θ))), Real.exp_natCast_mul]
    by_cases hTe : T.Nonempty
    · obtain ⟨e, he⟩ := hTe
      refine pow_le_pow_left₀ ?_ (by linarith [Real.add_one_le_exp (-(φ * (1 - θ)))]) _
      have a1 := hr0 e; have a2 := hr4 e
      rw [hrT e he] at a1 a2; nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTe]; simp
  have hx0 : 0 ≤ x := by linarith
  have hr'0 : ∀ e ∈ D, 0 ≤ r' e := fun e _ => by
    have := hr0 e; have := hN0 e
    simp only [hr']; split_ifs <;> positivity
  have hdiff : ∀ e, 0 ≤ r e - r' e ∧ r e - r' e ≤ 2 * y * x := fun e => by
    have a1 := hr0 e; have a2 := hr4 e; have a3 := hN0 e; have a4 := hr1 e
    simp only [hr']
    by_cases he : e ∈ T
    · rw [ite_eq_left he]
      have hNv : N e = 1 - r e * (1 - θ) := ite_eq_left he
      have e2 : r e - r e * θ / N e = r e * ((1 - r e) * (1 - θ)) / N e := by
        rw [eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith), hNv]; ring
      rw [e2]
      have b1 : 0 ≤ (1 - r e) * (1 - θ) := mul_nonneg (by linarith) (by linarith)
      refine ⟨div_nonneg (mul_nonneg a1 b1) (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith)]
      have b2 : (1 - r e) * (1 - θ) ≤ x := by nlinarith
      have b3 : r e * ((1 - r e) * (1 - θ)) ≤ y * x := mul_le_mul a4 b2 b1 (a1.trans a4)
      have b4 : 0 ≤ y * x := mul_nonneg (a1.trans a4) hx0
      nlinarith
    · have hNv : N e = 1 := ite_eq_right he
      rw [ite_eq_right he, hNv]; simp
      have := mul_nonneg (a1.trans a4) hx0
      linarith
  have h5 := pe_rate (D := D) (r := r) (r' := r') (h := h) hr'0 (fun e _ => by linarith [(hdiff e).1])
    (fun e _ => (hr4 e).trans (by norm_num)) hh0 hh1 hK hanti hstep
  have h01 : Prob01 D r := fun e _ => ⟨hr0 e, (hr4 e).trans (by norm_num)⟩
  have h01' : Prob01 D r' := fun e he => ⟨hr'0 e he, by linarith [(hdiff e).1, hr4 e]⟩
  have h6 : 2 * ∑ e ∈ D, (r e - r' e) * h e ≤ 4 * y * x * ∑ e ∈ D, h e := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have := mul_le_mul_of_nonneg_right (hdiff e).2 (hh0 e)
    linarith
  refine mul_le_mul h4 (h5.trans ?_) (pe_nonneg h01' fun S _ => (hK S).le) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h6) (pe_nonneg h01 fun S _ => (hK S).le)

/-- `tilt_out` for a functional with small decrements. -/
theorem tilt_mixed {ι : Type*} [inst : DecidableEq ι] {D T : Finset ι} (hT : T ⊆ D) {r h : ι → ℝ} {φ θ x y C : ℝ}
    (hr0 : ∀ e, 0 ≤ r e) (hrT : ∀ e ∈ T, r e = φ) (hr1 : ∀ e, r e ≤ y) (hy : y ≤ 1 / 4) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hx : 1 - θ ≤ x) {K : Finset ι → ℝ} (HK : MixedHyp K h C) :
    prodExp D r (fun b => K b * θ ^ (b ∩ T).card)
      ≤ Real.exp (-(φ * (1 - θ)) * T.card) * (Real.exp (4 * y * x * ∑ e ∈ D, h e) * prodExp D r K) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact tilt_out hT hr0 hrT hr1 hy hθ0 hθ1 hx HK.pos HK.anti HK.step HK.h0 HK.h1

/-! ### Part 2: The cancellation -/

/-- `z = p / (1 - p)`. -/
noncomputable def zq (p : ℝ) : ℝ := p / (1 - p)

/-- `g = φ / (1 - φ)`. -/
noncomputable def gq (φ : ℝ) : ℝ := φ / (1 - φ)

/-- `q' = q + z (g₁ + g₂)`. -/
noncomputable def qpr (p φ₁ φ₂ : ℝ) : ℝ := v3q p + zq p * (gq φ₁ + gq φ₂)

theorem gq_facts {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1 / 4) : φ ≤ gq φ ∧ gq φ ≤ φ + 2 * φ ^ 2 ∧ gq φ ≤ 4 / 3 * φ := by
  unfold gq
  have h2 : 0 < 1 - φ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ h2]; nlinarith
  · rw [div_le_iff₀ h2]; nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h2.le]
  · rw [div_le_iff₀ h2]; nlinarith

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem zq_facts (S : SZ n k p) : 0 < zq p ∧ zq p ≤ 1 / 5 ∧ Real.exp (v3q p) = 1 + zq p := by
  have h0 := S.hp0
  have h1 := S.p_le_sixth
  have h2 : 0 < 1 - p := by linarith
  unfold zq
  refine ⟨div_pos h0 h2, ?_, ?_⟩
  · rw [div_le_iff₀ h2]; linarith
  · unfold v3q; rw [Real.exp_neg, Real.exp_log h2]; field_simp; ring

/-- `e^{q'} - 1 ≤ z (1 + ρ)`. -/
theorem qpr_le (S : SZ n k p) {φ₁ φ₂ : ℝ} (h1 : 0 ≤ φ₁) (h1' : φ₁ ≤ rr n / 4) (h2 : 0 ≤ φ₂)
    (h2' : φ₂ ≤ rr n / 4) :
    0 ≤ qpr p φ₁ φ₂ ∧ Real.exp (qpr p φ₁ φ₂) - 1 ≤ zq p + zq p * rr n := by
  obtain ⟨z0, z1, z2⟩ := S.zq_facts
  obtain ⟨ρ0, ρ1, -⟩ := S.rr_facts
  obtain ⟨a1, -, a3⟩ := gq_facts h1 (by linarith)
  obtain ⟨b1, -, b3⟩ := gq_facts h2 (by linarith)
  set y := zq p * (gq φ₁ + gq φ₂) with hy
  have hs0 : 0 ≤ gq φ₁ + gq φ₂ := by linarith
  have hs1 : gq φ₁ + gq φ₂ ≤ 2 / 3 * rr n := by linarith
  have c0 : 0 ≤ y := mul_nonneg z0.le hs0
  have hzρ : 0 ≤ zq p * rr n := mul_nonneg z0.le ρ0.le
  have c1 : y ≤ 2 / 3 * (zq p * rr n) := by
    calc y ≤ zq p * (2 / 3 * rr n) := mul_le_mul_of_nonneg_left hs1 z0.le
      _ = _ := by ring
  have hzρ1 : zq p * rr n ≤ 1 / 5 := by
    calc zq p * rr n ≤ 1 / 5 * 1 := mul_le_mul z1 ρ1 ρ0.le (by norm_num)
      _ = _ := by norm_num
  refine ⟨by unfold qpr; rw [← hy]; linarith [S.q_pos], ?_⟩
  have c3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg c0]; linarith))).2
  have c4 : y ^ 2 ≤ 2 / 15 * y := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) c0
  have c5 : Real.exp y ≤ 1 + 34 / 45 * (zq p * rr n) := by linarith
  unfold qpr
  rw [Real.exp_add, z2, ← hy]
  have c6 : (1 + zq p) * Real.exp y ≤ (1 + zq p) * (1 + 34 / 45 * (zq p * rr n)) :=
    mul_le_mul_of_nonneg_left c5 (by linarith)
  have c7 : zq p * (zq p * rr n) ≤ 1 / 5 * (zq p * rr n) := mul_le_mul_of_nonneg_right z1 hzρ
  linarith

end SZ

/-- The algebra of the cancellation. `X = ρ³ n²` and `Y = ρ² n A` bound the errors. -/
theorem cancel_alg {z ρ φ₁ φ₂ g₁ g₂ N w n A β₁ β₂ I ε T₁ T₂ : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1 / 5) (ρ0 : 0 ≤ ρ)
    (h1 : 0 ≤ φ₁) (h1' : φ₁ ≤ ρ / 4) (h2 : 0 ≤ φ₂) (h2' : φ₂ ≤ ρ / 4) (a1 : φ₁ ≤ g₁) (a3 : g₁ ≤ ρ / 3)
    (b1 : φ₂ ≤ g₂) (b3 : g₂ ≤ ρ / 3) (b2 : g₂ - φ₂ ≤ ρ ^ 2 / 8)
    (hN : N = w ^ 2 / 2 - w / 2) (hN0 : 0 ≤ N) (hw0 : 0 ≤ w) (hw : w ≤ n) (hA : 1 ≤ A) (hβ₁ : 0 ≤ β₁)
    (hβ₁' : β₁ ≤ n * A) (hβ₂ : 0 ≤ β₂) (hβ₂' : β₂ ≤ n * A) (hε0 : 0 ≤ ε) (hε : ε ≤ z + z * ρ)
    (hI : I ≤ φ₁ * φ₂ * (w ^ 2 / 2) + (φ₁ * β₁ + φ₂ * β₂)) (hT₁ : z * g₂ - z * g₂ * (z * g₂) ≤ T₁)
    (hT₂ : z * g₁ - z * g₁ * (z * g₁) ≤ T₂) :
    z * g₁ * g₂ * N - z * g₁ * β₁ - z * g₂ * β₂ - φ₁ * T₁ * N - φ₂ * T₂ * N + ε * I
      ≤ 4 * (ρ ^ 3 * n ^ 2) + 3 * (ρ ^ 2 * n * A) := by
  have hn0 : 0 ≤ n := hw0.trans hw
  have hww : w ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hw0 hw 2
  have hNn : N ≤ n ^ 2 / 2 := by linarith
  have hX : 0 ≤ ρ ^ 3 * n ^ 2 := by positivity
  have hY : 0 ≤ ρ ^ 2 * n * A := by positivity
  have hφφ0 : 0 ≤ φ₁ * φ₂ := mul_nonneg h1 h2
  have hφφ : φ₁ * φ₂ ≤ (ρ / 4) * (ρ / 4) := mul_le_mul h1' h2' h2 (by positivity)
  have hR0 : 0 ≤ φ₁ * φ₂ * (w ^ 2 / 2) + (φ₁ * β₁ + φ₂ * β₂) := by positivity
  have hzρ : 0 ≤ z * ρ := mul_nonneg z0 ρ0
  have IQ : ε * I ≤ (z + z * ρ) * (φ₁ * φ₂ * (w ^ 2 / 2) + (φ₁ * β₁ + φ₂ * β₂)) :=
    (mul_le_mul_of_nonneg_left hI hε0).trans (mul_le_mul_of_nonneg_right hε hR0)
  have t1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₁ h1) hN0
  have t2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₂ h2) hN0
  have g10 : 0 ≤ g₁ := h1.trans a1
  have g20 : 0 ≤ g₂ := h2.trans b1
  have E1 : z * ((g₁ - φ₁) * (g₂ - φ₂)) * N ≤ ρ ^ 3 * n ^ 2 := by
    have c2 : (g₁ - φ₁) * (g₂ - φ₂) ≤ (ρ / 3) * (ρ ^ 2 / 8) :=
      mul_le_mul (by linarith) b2 (by linarith) (by positivity)
    have c4 : 0 ≤ (g₁ - φ₁) * (g₂ - φ₂) := mul_nonneg (by linarith) (by linarith)
    calc _ ≤ 1 / 5 * ((ρ / 3) * (ρ ^ 2 / 8)) * (n ^ 2 / 2) := by gcongr
      _ = ρ ^ 3 * n ^ 2 / 240 := by ring
      _ ≤ _ := by linarith
  have E3 : φ₁ * (z * g₂ * (z * g₂)) * N ≤ ρ ^ 3 * n ^ 2 := by
    calc _ ≤ (ρ / 4) * ((1 / 5 * (ρ / 3)) * (1 / 5 * (ρ / 3))) * (n ^ 2 / 2) := by gcongr
      _ = ρ ^ 3 * n ^ 2 / 1800 := by ring
      _ ≤ _ := by linarith
  have E4 : φ₂ * (z * g₁ * (z * g₁)) * N ≤ ρ ^ 3 * n ^ 2 := by
    calc _ ≤ (ρ / 4) * ((1 / 5 * (ρ / 3)) * (1 / 5 * (ρ / 3))) * (n ^ 2 / 2) := by gcongr
      _ = ρ ^ 3 * n ^ 2 / 1800 := by ring
      _ ≤ _ := by linarith
  have E5 : z * (φ₁ * φ₂) * (w / 2) ≤ ρ ^ 2 * n * A := by
    have hY1 : ρ ^ 2 * n ≤ ρ ^ 2 * n * A := le_mul_of_one_le_right (by positivity) hA
    have hY2 : 0 ≤ ρ ^ 2 * n := by positivity
    calc _ ≤ 1 / 5 * ((ρ / 4) * (ρ / 4)) * (n / 2) := by gcongr
      _ = ρ ^ 2 * n / 160 := by ring
      _ ≤ _ := by linarith
  have E6 : z * ρ * (φ₁ * φ₂ * (w ^ 2 / 2)) ≤ ρ ^ 3 * n ^ 2 := by
    calc _ ≤ 1 / 5 * ρ * ((ρ / 4) * (ρ / 4) * (n ^ 2 / 2)) := by gcongr
      _ = ρ ^ 3 * n ^ 2 / 160 := by ring
      _ ≤ _ := by linarith
  have E8 : z * ρ * (φ₁ * β₁) ≤ ρ ^ 2 * n * A := by
    calc _ ≤ 1 / 5 * ρ * (ρ / 4 * (n * A)) := by gcongr
      _ = ρ ^ 2 * n * A / 20 := by ring
      _ ≤ _ := by linarith
  have E9 : z * ρ * (φ₂ * β₂) ≤ ρ ^ 2 * n * A := by
    calc _ ≤ 1 / 5 * ρ * (ρ / 4 * (n * A)) := by gcongr
      _ = ρ ^ 2 * n * A / 20 := by ring
      _ ≤ _ := by linarith
  have E10 : z * φ₁ * β₁ ≤ z * g₁ * β₁ := by gcongr
  have E11 : z * φ₂ * β₂ ≤ z * g₂ * β₂ := by gcongr
  have e1 : (z + z * ρ) * (φ₁ * φ₂ * (w ^ 2 / 2) + (φ₁ * β₁ + φ₂ * β₂))
      = z * (φ₁ * φ₂) * N + z * (φ₁ * φ₂) * (w / 2) + z * φ₁ * β₁ + z * φ₂ * β₂
        + z * ρ * (φ₁ * φ₂ * (w ^ 2 / 2)) + z * ρ * (φ₁ * β₁) + z * ρ * (φ₂ * β₂) := by
    rw [hN]; ring
  have e2 : z * ((g₁ - φ₁) * (g₂ - φ₂)) * N = z * g₁ * g₂ * N - φ₁ * (z * g₂) * N - φ₂ * (z * g₁) * N
      + z * (φ₁ * φ₂) * N := by ring
  rw [e1] at IQ
  rw [e2] at E1
  linarith

namespace SZ

/-- The exponent of a pair, after the replacement of the hits. The arguments are the marginals `φ_i`, the
number `N` of common pairs, and the numbers `β_i` of pairs inside labels of the other matching. -/
theorem cancel (S : SZ n k p) {φ₁ φ₂ N w β₁ β₂ I₁ I₂ I₀ : ℝ} (h1 : 0 ≤ φ₁) (h1' : φ₁ ≤ rr n / 4) (h2 : 0 ≤ φ₂)
    (h2' : φ₂ ≤ rr n / 4) (hN : N = w * (w - 1) / 2) (hw0 : 1 ≤ w) (hw : w ≤ n) (hβ₁ : 0 ≤ β₁)
    (hβ₁' : β₁ ≤ n * (v3ACut n p : ℝ) ^ 2) (hβ₂ : 0 ≤ β₂) (hβ₂' : β₂ ≤ n * (v3ACut n p : ℝ) ^ 2)
    (hI₀ : I₀ ≤ φ₁ * φ₂ * (w ^ 2 / 2)) (hI₁ : I₁ ≤ φ₁ * β₁) (hI₂ : I₂ ≤ φ₂ * β₂) :
    zq p * gq φ₁ * gq φ₂ * N - zq p * gq φ₁ * β₁ - zq p * gq φ₂ * β₂
      - φ₁ * (1 - Real.exp (-(zq p * gq φ₂))) * N - φ₂ * (1 - Real.exp (-(zq p * gq φ₁))) * N
      + (Real.exp (qpr p φ₁ φ₂) - 1) * (I₀ + (I₁ + I₂)) ≤ Real.exp (-(8 / 10) * v3L n) := by
  have hn := S.n_pos
  have hL := S.L_pos
  obtain ⟨z0, z1, -⟩ := S.zq_facts
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  obtain ⟨a1, a2, a3⟩ := gq_facts h1 (by linarith)
  obtain ⟨b1, b2, b3⟩ := gq_facts h2 (by linarith)
  obtain ⟨hq0, hq1⟩ := S.qpr_le h1 h1' h2 h2'
  have tl : ∀ g : ℝ, 0 ≤ g → g ≤ rr n / 3 → zq p * g - zq p * g * (zq p * g) ≤ 1 - Real.exp (-(zq p * g)) :=
    fun g hg0 hg1 => by
      have c0 : 0 ≤ zq p * g := mul_nonneg z0.le hg0
      have c1 : zq p * g ≤ 1 := by
        calc zq p * g ≤ 1 / 5 * 1 := mul_le_mul z1 (by linarith) hg0 (by norm_num)
          _ ≤ 1 := by norm_num
      have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -(zq p * g))
        (by rw [abs_neg, abs_of_nonneg c0]; exact c1))).2
      have e : (-(zq p * g)) ^ 2 = zq p * g * (zq p * g) := by ring
      rw [e] at this; linarith
  have hA1 : 1 ≤ (v3ACut n p : ℝ) ^ 2 := by
    have : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast S.a_nat
    exact one_le_pow₀ (by linarith)
  have hb2 : gq φ₂ - φ₂ ≤ rr n ^ 2 / 8 := by
    have : φ₂ ^ 2 ≤ (rr n / 4) ^ 2 := pow_le_pow_left₀ h2 h2' 2
    have e : (rr n / 4) ^ 2 = rr n ^ 2 / 16 := by ring
    linarith
  have hN0 : 0 ≤ N := by
    have := mul_nonneg (show 0 ≤ w by linarith) (show 0 ≤ w - 1 by linarith)
    rw [hN]; linarith
  have key := cancel_alg (n := (n : ℝ)) (T₁ := 1 - Real.exp (-(zq p * gq φ₂)))
    (T₂ := 1 - Real.exp (-(zq p * gq φ₁))) z0.le z1 ρ0.le h1 h1' h2 h2' a1 (by linarith) b1 (by linarith) hb2
    (N := N) (w := w) (by rw [hN]; ring) hN0 (by linarith) hw hA1 hβ₁ hβ₁' hβ₂ hβ₂'
    (by linarith [Real.one_le_exp hq0]) hq1 (I := I₀ + (I₁ + I₂)) (by linarith)
    (tl _ (h2.trans b1) (by linarith)) (tl _ (h1.trans a1) (by linarith))
  refine key.trans ?_
  set ρ := rr n
  have hnρ : ρ * n ≤ Real.exp (1 / 1000 * v3L n) := by
    calc ρ * n ≤ Real.exp (-(999 / 1000) * v3L n) * Real.exp (v3L n) := by rw [S.exp_L]; gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hAe : (v3ACut n p : ℝ) ^ 2 ≤ Real.exp (1 / 1000 * v3L n) :=
    (S.apow (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith))
  set ε := Real.exp (1 / 1000 * v3L n) with hε
  have f1 : ρ ^ 3 * n ^ 2 ≤ ρ * (ε * ε) := by
    calc ρ ^ 3 * n ^ 2 = ρ * ((ρ * n) * (ρ * n)) := by ring
      _ ≤ _ := by gcongr
  have f2 : ρ ^ 2 * n * (v3ACut n p : ℝ) ^ 2 ≤ ρ * (ε * ε) := by
    calc _ = ρ * ((ρ * n) * (v3ACut n p : ℝ) ^ 2) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ 7 * (ρ * (ε * ε)) := by linarith
    _ ≤ Real.exp (1 / 100 * v3L n) * (Real.exp (-(999 / 1000) * v3L n) * (ε * ε)) := by
        gcongr; exact S.const_le (by norm_num) (by norm_num)
    _ = Real.exp (1 / 100 * v3L n + (-(999 / 1000) * v3L n + (1 / 1000 * v3L n + 1 / 1000 * v3L n))) := by
        rw [hε, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end SZ

end ChiGnpE2E.Corr
