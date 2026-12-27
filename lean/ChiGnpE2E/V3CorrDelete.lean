module

public import ChiGnpE2E.V3CorrGain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Anti-Concentration at Every Phase (`V3CorrDelete`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proposition 16.6 of Paper 13 v4. Labels of the marginal size are deleted independently with probability
`τ = 1 / (L √μ)`. The new list has nearly the same law (`tv_bound`), while `log Z` drops by at least `2d`
for most lists (`drop_bound`), because a typical matching uses many of these labels (`usage`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Thinning a product measure -/

section general

variable {α : Type*} [DecidableEq α]

/-- Deleting each element of the random list `Y` independently. -/
theorem pe_thin {D : Finset α} (r τ : α → ℝ) (f : Finset α → ℝ) :
    prodExp D (fun W => r W * (1 - τ W)) f
      = prodExp D r (fun Y => prodExp Y τ (fun R => f (Y \ R))) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [pe_empty]
  | insert V D hV ih =>
    rw [pe_insert hV, pe_insert hV, ih, ih]
    have h1 : prodExp D r (fun Y => prodExp (insert V Y) τ (fun R => f (insert V Y \ R)))
        = (1 - τ V) * prodExp D r (fun Y => prodExp Y τ (fun R => f (insert V (Y \ R))))
          + τ V * prodExp D r (fun Y => prodExp Y τ (fun R => f (Y \ R))) := by
      rw [← pe_mul, ← pe_mul, ← pe_add]
      refine pe_congr fun Y hY => ?_
      have hVY : V ∉ Y := fun h => hV (hY h)
      rw [pe_insert hVY]
      congr 2
      · refine pe_congr fun R hR => ?_
        rw [Finset.insert_sdiff_of_notMem _ fun h => hVY (hR h)]
      · refine pe_congr fun R _ => ?_
        congr 1
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h1 | h1, h2, h3⟩
          · exact absurd h1 h2
          · exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, fun h => hVY (h ▸ h1), h2⟩
    rw [h1]; ring

/-- No element of `B` is deleted with probability `∏ (1 - τ)`. -/
theorem pe_avoid {D B : Finset α} (hB : B ⊆ D) (r : α → ℝ) :
    prodExp D r (fun Y => if Disjoint B Y then (1 : ℝ) else 0) = ∏ W ∈ B, (1 - r W) := by
  induction D using Finset.induction_on generalizing B with
  | empty =>
    have : B = ∅ := Finset.subset_empty.mp hB
    subst this; rw [pe_empty]; simp
  | insert W D hW ih =>
    rw [pe_insert hW]
    by_cases hWB : W ∈ B
    · have h1 : prodExp D r (fun Y => if Disjoint B Y then (1 : ℝ) else 0)
          = prodExp D r (fun Y => if Disjoint (B.erase W) Y then (1 : ℝ) else 0) := by
        refine pe_congr fun Y hY => ?_
        have : Disjoint B Y ↔ Disjoint (B.erase W) Y := by
          constructor
          · exact fun h => Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h
          · intro h
            rw [Finset.disjoint_left] at h ⊢
            intro x hx hxY
            by_cases hxW : x = W
            · exact hW (hxW ▸ hY hxY)
            · exact h (Finset.mem_erase.mpr ⟨hxW, hx⟩) hxY
        simp only [this]
      have h2 : prodExp D r (fun Y => if Disjoint B (insert W Y) then (1 : ℝ) else 0) = 0 := by
        refine Eq.trans ?_ (pe_const D r 0)
        refine pe_congr fun Y _ => ite_eq_right fun h => ?_
        exact (Finset.disjoint_left.mp h) hWB (Finset.mem_insert_self _ _)
      have h3 : B.erase W ⊆ D := fun x hx => by
        rcases Finset.mem_insert.mp (hB (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hx)
        · exact h
      rw [h1, h2, ih h3, mul_zero, add_zero, Finset.mul_prod_erase B (fun W => 1 - r W) hWB]
    · have h3 : B ⊆ D := fun x hx => by
        rcases Finset.mem_insert.mp (hB hx) with h | h
        · exact absurd (h ▸ hx) hWB
        · exact h
      have h2 : prodExp D r (fun Y => if Disjoint B (insert W Y) then (1 : ℝ) else 0)
          = prodExp D r (fun Y => if Disjoint B Y then (1 : ℝ) else 0) := by
        refine pe_congr fun Y _ => ?_
        have : Disjoint B (insert W Y) ↔ Disjoint B Y := by
          rw [Finset.disjoint_insert_right]; exact ⟨fun h => h.2, fun h => ⟨hWB, h⟩⟩
        simp only [this]
      rw [h2, ih h3]; ring

/-- Expectation of a product over all coordinates. -/
theorem pe_prod_all (D : Finset α) (r a b : α → ℝ) :
    prodExp D r (fun Y => (∏ W ∈ Y, a W) * ∏ W ∈ D \ Y, b W) = ∏ W ∈ D, (r W * a W + (1 - r W) * b W) := by
  rw [Finset.prod_add]
  unfold prodExp
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring

/-- **Total variation** between a product measure and its thinning, by the second moment of the
likelihood ratio. -/
theorem tv_bound {D : Finset α} {r τ : α → ℝ} (hr : ∀ W ∈ D, 0 ≤ r W ∧ r W ≤ 1 / 2)
    (hτ : ∀ W ∈ D, 0 ≤ τ W ∧ τ W ≤ 1) {f : Finset α → ℝ} (hf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : ∑ W ∈ D, 2 * (r W * τ W ^ 2) ≤ s ^ 2 / 2) :
    |prodExp D (fun W => r W * (1 - τ W)) f - prodExp D r f| ≤ s := by
  have hr' : Prob01 D r := fun W hW => ⟨(hr W hW).1, by linarith [(hr W hW).2]⟩
  let b : α → ℝ := fun W => (1 - r W * (1 - τ W)) / (1 - r W)
  let ℓ : Finset α → ℝ := fun Y => (∏ W ∈ Y, (1 - τ W)) * ∏ W ∈ D \ Y, b W
  have hne : ∀ W ∈ D, 1 - r W ≠ 0 := fun W hW => by have := (hr W hW).2; intro h; linarith
  have e1 : ∀ g : Finset α → ℝ, prodExp D (fun W => r W * (1 - τ W)) g = prodExp D r (fun Y => ℓ Y * g Y) := by
    intro g
    unfold prodExp
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [ℓ, b]
    rw [Finset.prod_mul_distrib]
    have : ∏ W ∈ D \ Y, (1 - r W * (1 - τ W))
        = (∏ W ∈ D \ Y, (1 - r W)) * ∏ W ∈ D \ Y, ((1 - r W * (1 - τ W)) / (1 - r W)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun W hW => ?_
      have := hne W (Finset.mem_sdiff.mp hW).1
      field_simp
    rw [this]; ring
  have e2 : prodExp D r ℓ = 1 := by
    have := e1 (fun _ => 1)
    rw [pe_const] at this
    simpa using this.symm
  have e3 : prodExp D r (fun Y => ℓ Y ^ 2) ≤ Real.exp (s ^ 2 / 2) := by
    have h1 : (fun Y => ℓ Y ^ 2) = fun Y => (∏ W ∈ Y, (1 - τ W) ^ 2) * ∏ W ∈ D \ Y, b W ^ 2 := by
      funext Y; simp only [ℓ]; rw [mul_pow, Finset.prod_pow, Finset.prod_pow]
    rw [h1, pe_prod_all]
    calc _ ≤ ∏ W ∈ D, Real.exp (2 * (r W * τ W ^ 2)) := by
          refine prod_le_real (fun W hW => ?_) fun W hW => ?_
          · have := (hr W hW).1; have := (hr W hW).2
            have : 0 ≤ 1 - r W := by linarith
            positivity
          · obtain ⟨r0, r1⟩ := hr W hW
            obtain ⟨t0, t1⟩ := hτ W hW
            have h2 : 0 < 1 - r W := by linarith
            have h3 : r W * (1 - τ W) ^ 2 + (1 - r W) * b W ^ 2 = 1 + r W * τ W ^ 2 / (1 - r W) := by
              simp only [b]; field_simp; ring
            rw [h3]
            have h4 : r W * τ W ^ 2 / (1 - r W) ≤ 2 * (r W * τ W ^ 2) := by
              rw [div_le_iff₀ h2]
              have : 0 ≤ r W * τ W ^ 2 := by positivity
              nlinarith
            linarith [Real.add_one_le_exp (2 * (r W * τ W ^ 2))]
      _ = Real.exp (∑ W ∈ D, 2 * (r W * τ W ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hs
  have e4 : prodExp D (fun W => r W * (1 - τ W)) f - prodExp D r f = prodExp D r (fun Y => (ℓ Y - 1) * f Y) := by
    rw [e1, ← pe_sub]; exact pe_congr fun Y _ => by ring
  have e5 : prodExp D r (fun Y => (ℓ Y - 1) * f Y) ^ 2 ≤ s ^ 2 := by
    refine (pe_sq_le hr' _).trans ?_
    have h1 : prodExp D r (fun Y => ((ℓ Y - 1) * f Y) ^ 2) ≤ prodExp D r (fun Y => ℓ Y ^ 2 - 2 * ℓ Y + 1) := by
      refine pe_mono hr' fun Y _ => ?_
      obtain ⟨f0, f1⟩ := hf Y
      have : f Y ^ 2 ≤ 1 := pow_le_one₀ f0 f1
      rw [mul_pow]
      nlinarith [sq_nonneg (ℓ Y - 1)]
    refine h1.trans ?_
    rw [pe_add, pe_sub, pe_mul, pe_const, e2]
    have h2 := SZ.exp_quad (x := s ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; nlinarith)
    have h3 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
    have h4 : (s ^ 2 / 2) ^ 2 ≤ s ^ 2 / 2 := by nlinarith [sq_nonneg s]
    linarith
  rw [e4]
  exact abs_le_of_sq_le_sq e5 hs0 |> fun h => abs_le.mpr ⟨by linarith [(abs_le.mp h).1], (abs_le.mp h).2⟩

end general

namespace SZ

variable {n k : ℕ} {p : ℝ} {u₀ : ℕ} {D : Finset ℕ}

/-! ### Part 2: The gain in the full list -/

/-- The list without the labels of size `u₀`. -/
noncomputable def drp (u₀ : ℕ) (Y : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Y.filter fun W => ¬ W.card = u₀

/-- Labels of the sizes that are neither marginal nor dense. -/
noncomputable def oth (u₀ : ℕ) (D : Finset ℕ) (Y : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Y.filter fun W => W.card ∉ insert u₀ D

theorem logZ_add (S : SZ n k p) {Y T : Finset (Finset (Fin n))} (hT : T ⊆ labels n (v3ACut n p))
    (hY : Y ⊆ labels n (v3ACut n p)) :
    Real.log (ZZ n k p (Y ∪ T)) ≤ Real.log (ZZ n k p Y) + 3 * v3L n * T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert W T hW ih =>
    obtain ⟨h1, h2⟩ := Finset.insert_subset_iff.mp hT
    have h3 := ih h2
    have h4 := (S.price_incr (Finset.union_subset hY h2) h1).2
    have h5 := (S.price_bounds (k := k) (card_mem_sz h1)).2.1
    rw [Finset.union_insert, Finset.card_insert_of_notMem hW]
    push_cast; linarith

/-- Deterministic comparison of the gain in the full list with the gain among the layers `u₀` and `D`. -/
theorem gain_full (S : SZ n k p) (Q : Lay n k p u₀ D) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ labels n (v3ACut n p)) :
    gn n k p D (Y ∩ setsOf n (insert u₀ D)) - 3 * v3L n * (oth u₀ D Y).card
      ≤ Real.log (ZZ n k p Y) - Real.log (ZZ n k p (drp u₀ Y)) := by
  have h1 := logZ_mono n k p (Finset.inter_subset_left (s₁ := Y) (s₂ := setsOf n (insert u₀ D)))
  have h2 : drp u₀ Y = (Y ∩ setsOf n (insert u₀ D)) ∩ setsOf n D ∪ oth u₀ D Y := by
    ext W
    simp only [drp, oth, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, mem_setsOf, Finset.mem_insert,
      not_or]
    constructor
    · rintro ⟨a, b⟩
      by_cases h : W.card ∈ D
      · exact Or.inl ⟨⟨a, Or.inr h⟩, h⟩
      · exact Or.inr ⟨a, b, h⟩
    · rintro (⟨⟨a, -⟩, h⟩ | ⟨a, b, -⟩)
      · exact ⟨a, fun h' => Q.hnot (h' ▸ h)⟩
      · exact ⟨a, b⟩
  have h3 := S.logZ_add (Y := (Y ∩ setsOf n (insert u₀ D)) ∩ setsOf n D) (T := oth u₀ D Y) (k := k)
    ((Finset.filter_subset _ _).trans hY)
    ((Finset.inter_subset_left.trans Finset.inter_subset_left).trans hY)
  rw [← h2] at h3
  unfold gn
  linarith

/-- The gain is large for most full lists. -/
theorem gain_prob_full (S : SZ n k p) (Q : Lay n k p u₀ D) (hX : Real.exp (39 / 100 * v3L n) ≤ mX n k p u₀) :
    EI n p (fun Y => if mX n k p u₀ / v3L n ^ 41 ≤ gn n k p D (Y ∩ setsOf n (insert u₀ D)) then (0 : ℝ) else 1)
      ≤ 1 / v3L n := by
  have hr := S.prob01
  have hL0 := S.L_pos
  have hθ : 0 < th0 n := by unfold th0; positivity
  have T := Q.thin S (ϑ := th0 n) (by linarith) le_rfl
  have hsub := sub_labels T
  refine le_trans ?_ (S.gain_prob Q hX)
  let h : Finset (Finset (Fin n)) → ℝ := fun Y => if mX n k p u₀ / v3L n ^ 41 ≤ gn n k p D Y then (0 : ℝ) else 1
  -- marginalise the other labels
  have hun : labels n (v3ACut n p) = (labels n (v3ACut n p) \ setsOf n (insert u₀ D)) ∪ setsOf n (insert u₀ D) :=
    (Finset.sdiff_union_of_subset hsub).symm
  have e1 : EI n p (fun Y => h (Y ∩ setsOf n (insert u₀ D))) = prodExp (setsOf n (insert u₀ D)) (lr p) h := by
    unfold EI
    rw [hun, pe_union Finset.sdiff_disjoint,
      ← pe_const (labels n (v3ACut n p) \ setsOf n (insert u₀ D)) (lr p) (prodExp (setsOf n (insert u₀ D)) (lr p) h)]
    refine pe_congr fun X hX => pe_congr fun Y hY => ?_
    have h3 : (X ∪ Y) ∩ setsOf n (insert u₀ D) = Y := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY]
      have : X ∩ setsOf n (insert u₀ D) = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hX Finset.sdiff_disjoint)
      rw [this, Finset.empty_union]
    rw [h3]
  change EI n p (fun Y => h (Y ∩ setsOf n (insert u₀ D))) ≤ ET n p u₀ D (th0 n) h
  rw [e1]
  -- stochastic domination in the marginal coordinates
  have h4 := pe_mono_r (D := setsOf n (insert u₀ D)) (r := fun W => prT p u₀ (th0 n) W.card) (r' := lr p)
    (probT S T) (fun W hW => hr W (hsub hW)) (f := fun Y => 1 - h Y) fun W hW => by
      by_cases hWc : W.card = u₀
      · right
        refine ⟨prT_le S (T.ϑ_pos S).2 _, fun Y _ => ?_⟩
        have hWD : W ∉ setsOf n D := fun h => Q.hnot (hWc ▸ mem_setsOf.mp h)
        have h5 : gn n k p D Y ≤ gn n k p D (insert W Y) := by
          unfold gn
          rw [Finset.insert_inter_of_notMem hWD]
          have := logZ_mono n k p (Finset.subset_insert W Y)
          linarith
        simp only [h]
        split_ifs with a b b
        · exact le_rfl
        · exact absurd (a.trans h5) b
        · norm_num
        · exact le_rfl
      · left; unfold prT lr; rw [ite_eq_right hWc]
  rw [pe_sub, pe_sub, pe_const, pe_const] at h4
  unfold ET
  linarith

/-! ### Part 3: Typical matchings use many marginal labels -/

/-- Quenched weight with exactly `j` labels of size `u₀`. -/
noncomputable def Sj (n k : ℕ) (p : ℝ) (u₀ : ℕ) (Y : Finset (Finset (Fin n))) (j : ℕ) : ℝ :=
  ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => cnt u₀ M = j), wt n k p M

theorem Sj_zero (n k : ℕ) (p : ℝ) (u₀ : ℕ) (Y : Finset (Finset (Fin n))) :
    Sj n k p u₀ Y 0 = ZZ n k p (drp u₀ Y) := by
  unfold Sj ZZ flZ
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext M
  rw [Finset.mem_filter, mem_matchingsIn_iff, mem_matchingsIn_iff]
  have : (M ⊆ Y ∧ cnt u₀ M = 0) ↔ M ⊆ drp u₀ Y := by
    unfold cnt drp
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨h1, h2⟩ W hW; exact Finset.mem_filter.mpr ⟨h1 hW, h2 hW⟩
    · intro h
      exact ⟨fun W hW => (Finset.mem_filter.mp (h hW)).1, fun W hW => (Finset.mem_filter.mp (h hW)).2⟩
  tauto

theorem Sj_succ (S : SZ n k p) (hu : u₀ ∈ sz n p) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ labels n (v3ACut n p)) (j : ℕ) :
    Sj n k p u₀ Y (j + 1) ≤ (cnt u₀ Y : ℝ) * Real.exp (3 * v3L n) * Sj n k p u₀ Y j := by
  have := hu
  unfold Sj
  set 𝓜 := matchingsIn (m0 n p) Y
  have hne : ∀ M ∈ 𝓜.filter (fun M => cnt u₀ M = j + 1), ∃ W ∈ M, W.card = u₀ := by
    intro M hM
    have h1 := (Finset.mem_filter.mp hM).2
    have h2 : 0 < (M.filter fun W => W.card = u₀).card := by
      have : (M.filter fun W => W.card = u₀).card = j + 1 := h1
      omega
    obtain ⟨W, hW⟩ := Finset.card_pos.mp h2
    exact ⟨W, (Finset.mem_filter.mp hW).1, (Finset.mem_filter.mp hW).2⟩
  choose! f hf1 hf2 using hne
  let e : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) × Finset (Fin n) := fun M => (M.erase (f M), f M)
  have hinj : Set.InjOn e (𝓜.filter (fun M => cnt u₀ M = j + 1)) := by
    intro M₁ h₁ M₂ h₂ he
    simp only [e, Prod.mk.injEq] at he
    rw [← Finset.insert_erase (hf1 M₁ h₁), he.1, he.2, Finset.insert_erase (hf1 M₂ h₂)]
  have hP := priced_wt S.saddleFacts S.m0_le_mStar'
  have h1 : ∀ M ∈ 𝓜.filter (fun M => cnt u₀ M = j + 1),
      wt n k p M ≤ Real.exp (3 * v3L n) * wt n k p (e M).1 := by
    intro M hM
    have hM1 := (Finset.mem_filter.mp hM).1
    obtain ⟨m1, m2, m3⟩ := mem_matchingsIn_iff.mp hM1
    have hW := hf1 M hM
    have hWΛ := hY (m1 hW)
    have h2 := hP.ins (M.erase (f M)) (matchingsIn_mono_fl hY (erase_mem_matchingsIn _ hM1)) (f M) hWΛ
      (fun U hU => by
        obtain ⟨hne, hU'⟩ := Finset.mem_erase.mp hU
        exact m2 hU' hW hne) (by
        rw [Finset.card_erase_of_mem hW]
        have : 0 < M.card := Finset.card_pos.mpr ⟨_, hW⟩
        omega)
    rw [Finset.insert_erase hW] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (wt_pos _ _ _ _).le)
    have h3 := (S.price_bounds (k := k) (card_mem_sz hWΛ)).2.1
    linarith [Real.exp_le_exp.mpr h3]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ M ∈ 𝓜.filter (fun M => cnt u₀ M = j + 1), wt n k p (e M).1
      ≤ ∑ x ∈ (𝓜.filter (fun M => cnt u₀ M = j)) ×ˢ (Y.filter fun W => W.card = u₀), wt n k p x.1 := by
    rw [← Finset.sum_image (f := fun x : Finset (Finset (Fin n)) × Finset (Fin n) => wt n k p x.1) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => (wt_pos _ _ _ _).le
    intro x hx
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hM1, hM2⟩ := Finset.mem_filter.mp hM
    have hW := hf1 M hM
    have hWc := hf2 M hM
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨erase_mem_matchingsIn _ hM1, ?_⟩,
      Finset.mem_filter.mpr ⟨(mem_matchingsIn_iff.mp hM1).1 hW, hWc⟩⟩
    simp only [e]
    unfold cnt at hM2 ⊢
    rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hW, hWc⟩), hM2,
      Nat.add_sub_cancel]
  have h3 : ∑ x ∈ (𝓜.filter (fun M => cnt u₀ M = j)) ×ˢ (Y.filter fun W => W.card = u₀), wt n k p x.1
      = (cnt u₀ Y : ℝ) * ∑ M ∈ 𝓜.filter (fun M => cnt u₀ M = j), wt n k p M := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]; rfl
  rw [h3] at h2
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (3 * v3L n)).le
  linarith

/-- **Usage**: if the marginal layer increases `log Z` by `R`, matchings with fewer than `R / (10 L)`
marginal labels have quenched weight at most `e^{-R/4}`. -/
theorem usage (S : SZ n k p) (hu : u₀ ∈ sz n p) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ labels n (v3ACut n p)) (hN : (cnt u₀ Y : ℝ) ≤ Real.exp (2 * v3L n)) {R : ℝ}
    (hR : v3L n ^ 2 ≤ R) (hg : R ≤ Real.log (ZZ n k p Y) - Real.log (ZZ n k p (drp u₀ Y))) :
    (∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => (cnt u₀ M : ℝ) ≤ R / (10 * v3L n)), wt n k p M)
      ≤ Real.exp (-(R / 4)) * ZZ n k p Y := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hZ := ZZ_pos n k p Y
  have hZ0 := ZZ_pos n k p (drp u₀ Y)
  set r := ⌊R / (10 * v3L n)⌋₊ with hr
  have hr1 : (r : ℝ) ≤ R / (10 * v3L n) := Nat.floor_le (by have : 0 ≤ R := le_trans (sq_nonneg _) hR; positivity)
  have hSj : ∀ j, Sj n k p u₀ Y j ≤ Real.exp (5 * v3L n) ^ j * ZZ n k p (drp u₀ Y) := by
    intro j
    induction j with
    | zero => rw [Sj_zero]; simp
    | succ j ih =>
      refine (S.Sj_succ hu hY j).trans ?_
      have h1 : (cnt u₀ Y : ℝ) * Real.exp (3 * v3L n) ≤ Real.exp (5 * v3L n) := by
        calc _ ≤ Real.exp (2 * v3L n) * Real.exp (3 * v3L n) := by gcongr
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have h2 : 0 ≤ Sj n k p u₀ Y j := Finset.sum_nonneg fun M _ => (wt_pos _ _ _ _).le
      calc _ ≤ Real.exp (5 * v3L n) * (Real.exp (5 * v3L n) ^ j * ZZ n k p (drp u₀ Y)) :=
            mul_le_mul h1 ih h2 (Real.exp_pos _).le
        _ = _ := by rw [pow_succ]; ring
  have hsum : (∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => (cnt u₀ M : ℝ) ≤ R / (10 * v3L n)), wt n k p M)
      ≤ ∑ j ∈ Finset.range (r + 1), Sj n k p u₀ Y j := by
    have hmaps : ∀ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => (cnt u₀ M : ℝ) ≤ R / (10 * v3L n)),
        cnt u₀ M ∈ Finset.range (r + 1) := fun M hM =>
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (Finset.mem_filter.mp hM).2))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_)
      fun M _ _ => (wt_pos _ _ _ _).le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
  refine hsum.trans ?_
  have h1 : ∀ j ∈ Finset.range (r + 1), Sj n k p u₀ Y j
      ≤ Real.exp (5 * v3L n) ^ r * ZZ n k p (drp u₀ Y) := by
    intro j hj
    refine (hSj j).trans (mul_le_mul_of_nonneg_right ?_ hZ0.le)
    exact pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ZZ n k p (drp u₀ Y) ≤ Real.exp (-R) * ZZ n k p Y := by
    rw [← Real.log_le_log_iff hZ0 (by positivity), Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    linarith
  have h3 : ((r + 1 : ℕ) : ℝ) ≤ Real.exp (r) := by push_cast; exact Real.add_one_le_exp _
  have h4 : (r : ℝ) * (5 * v3L n) ≤ R / 2 := by
    calc _ ≤ R / (10 * v3L n) * (5 * v3L n) := by gcongr
      _ = _ := by field_simp; ring
  have h5 : (r : ℝ) ≤ R / 10 := by
    refine hr1.trans ?_
    have : 0 ≤ R := le_trans (sq_nonneg _) hR
    exact div_le_div_of_nonneg_left this (by norm_num) (by linarith)
  calc _ ≤ Real.exp r * (Real.exp (5 * v3L n) ^ r * (Real.exp (-R) * ZZ n k p Y)) := by gcongr
    _ = Real.exp (r + r * (5 * v3L n) - R) * ZZ n k p Y := by
        rw [← Real.exp_natCast_mul, Real.exp_sub, Real.exp_add, Real.exp_neg]; ring
    _ ≤ _ := by
        have : 0 ≤ R := le_trans (sq_nonneg _) hR
        gcongr; linarith

/-! ### Part 4: The drop -/

/-- Deletion probabilities. -/
noncomputable def dl (u₀ : ℕ) (τ : ℝ) (W : Finset (Fin n)) : ℝ := if W.card = u₀ then τ else 0

/-- The mean of `Z` after the deletion. -/
theorem mean_del {τ : ℝ} (Y : Finset (Finset (Fin n))) :
    prodExp Y (dl u₀ τ) (fun R => ZZ n k p (Y \ R))
      = ∑ M ∈ matchingsIn (m0 n p) Y, wt n k p M * (1 - τ) ^ cnt u₀ M := by
  have h1 : ∀ R ⊆ Y, ZZ n k p (Y \ R)
      = ∑ M ∈ matchingsIn (m0 n p) Y, wt n k p M * (if Disjoint M R then (1 : ℝ) else 0) := by
    intro R _
    unfold ZZ flZ
    refine Finset.sum_subset_zero_on_sdiff (matchingsIn_mono_fl Finset.sdiff_subset) (fun M hM => ?_) fun M hM => ?_
    · obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp hM
      have : ¬ Disjoint M R := fun h => h3 (mem_matchingsIn_iff.mpr
        ⟨fun W hW => Finset.mem_sdiff.mpr ⟨(mem_matchingsIn_iff.mp h2).1 hW, Finset.disjoint_left.mp h hW⟩,
          (mem_matchingsIn_iff.mp h2).2⟩)
      rw [ite_eq_right this, mul_zero]
    · have : Disjoint M R := Finset.disjoint_left.mpr fun W hW =>
        (Finset.mem_sdiff.mp ((mem_matchingsIn_iff.mp hM).1 hW)).2
      rw [ite_eq_left this, mul_one]
  rw [pe_congr h1, pe_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [pe_mul, pe_avoid (mem_matchingsIn_iff.mp hM).1]
  congr 1
  have h2 : ∀ W ∈ M, 1 - dl u₀ τ W = if W.card = u₀ then 1 - τ else 1 := fun W _ => by
    unfold dl; split_ifs <;> ring
  rw [Finset.prod_congr rfl h2, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl

/-- **The drop**: for a list with gain `R`, the logarithm drops by at least `2d` with high probability. -/
theorem drop_bound (S : SZ n k p) (hu : u₀ ∈ sz n p) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ labels n (v3ACut n p)) (hN : (cnt u₀ Y : ℝ) ≤ Real.exp (2 * v3L n)) {R τ d : ℝ}
    (hR : v3L n ^ 2 ≤ R) (hg : R ≤ Real.log (ZZ n k p Y) - Real.log (ZZ n k p (drp u₀ Y)))
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (h1 : 3 * d ≤ R / 4) (h2 : 3 * d ≤ τ * (R / (10 * v3L n))) (hd : 0 ≤ d) :
    prodExp Y (dl u₀ τ) (fun R' => if Real.log (ZZ n k p (Y \ R')) ≤ Real.log (ZZ n k p Y) - 2 * d
      then (0 : ℝ) else 1) ≤ 2 * Real.exp (-d) := by
  have := hd
  have hZ := ZZ_pos n k p Y
  have hdl : Prob01 Y (dl u₀ τ) := fun W _ => by unfold dl; split_ifs <;> constructor <;> linarith
  have h3 : prodExp Y (dl u₀ τ) (fun R => ZZ n k p (Y \ R)) ≤ 2 * Real.exp (-(3 * d)) * ZZ n k p Y := by
    rw [mean_del, ← Finset.sum_filter_add_sum_filter_not _ (fun M => (cnt u₀ M : ℝ) ≤ R / (10 * v3L n))]
    have a1 : ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => (cnt u₀ M : ℝ) ≤ R / (10 * v3L n)),
        wt n k p M * (1 - τ) ^ cnt u₀ M ≤ Real.exp (-(3 * d)) * ZZ n k p Y := by
      refine le_trans (Finset.sum_le_sum fun M _ => ?_) ((S.usage hu hY hN hR hg).trans ?_)
      · exact mul_le_of_le_one_right (wt_pos _ _ _ _).le (pow_le_one₀ (by linarith) (by linarith))
      · gcongr
    have a2 : ∑ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => ¬ (cnt u₀ M : ℝ) ≤ R / (10 * v3L n)),
        wt n k p M * (1 - τ) ^ cnt u₀ M ≤ Real.exp (-(3 * d)) * ZZ n k p Y := by
      have a3 : ∀ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => ¬ (cnt u₀ M : ℝ) ≤ R / (10 * v3L n)),
          wt n k p M * (1 - τ) ^ cnt u₀ M ≤ Real.exp (-(3 * d)) * wt n k p M := by
        intro M hM
        have h4 := (not_le.mp (Finset.mem_filter.mp hM).2).le
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (wt_pos _ _ _ _).le
        calc (1 - τ) ^ cnt u₀ M ≤ Real.exp (-τ) ^ cnt u₀ M :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-τ)]) _
          _ = Real.exp (-(τ * cnt u₀ M)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ _ := by
              refine Real.exp_le_exp.mpr ?_
              have := mul_le_mul_of_nonneg_left h4 hτ0; linarith
      refine (Finset.sum_le_sum a3).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => (wt_pos _ _ _ _).le
    linarith
  have h4 : prodExp Y (dl u₀ τ) (fun R' => if Real.log (ZZ n k p (Y \ R')) ≤ Real.log (ZZ n k p Y) - 2 * d
      then (0 : ℝ) else 1)
      ≤ prodExp Y (dl u₀ τ) (fun R' => (Real.exp (2 * d) / ZZ n k p Y) * ZZ n k p (Y \ R')) := by
    refine pe_mono hdl fun R' _ => ?_
    have hZ' := ZZ_pos n k p (Y \ R')
    split_ifs with hc
    · positivity
    · rw [not_le] at hc
      rw [div_mul_eq_mul_div, le_div_iff₀ hZ, one_mul]
      have h5 := Real.exp_le_exp.mpr hc.le
      rw [Real.exp_log hZ', Real.exp_sub, Real.exp_log hZ, div_le_iff₀ (Real.exp_pos _)] at h5
      linarith
  refine h4.trans ?_
  rw [pe_mul]
  calc _ ≤ Real.exp (2 * d) / ZZ n k p Y * (2 * Real.exp (-(3 * d)) * ZZ n k p Y) := by gcongr
    _ = 2 * (Real.exp (2 * d) * Real.exp (-(3 * d))) := by field_simp
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-! ### Part 5: Anti-concentration under independent labels -/

theorem mean_cnt (S : SZ n k p) (hu : u₀ ∈ sz n p) : EI n p (fun Y => (cnt u₀ Y : ℝ)) = v3Mu n p u₀ := by
  have h1 : ∀ Y : Finset (Finset (Fin n)), (cnt u₀ Y : ℝ) = ∑ W ∈ Y, if W.card = u₀ then (1 : ℝ) else 0 := by
    intro Y; unfold cnt; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold EI
  rw [pe_congr fun Y _ => h1 Y, pe_lin, S.sum_labels,
    Finset.sum_eq_single_of_mem u₀ (by unfold sz at hu; exact hu) fun u _ hne => ?_]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 - p) ^ (u₀.choose 2)) fun W hW => by
      rw [ite_eq_left (Finset.mem_powersetCard.mp hW).2, mul_one]; unfold lr
      rw [(Finset.mem_powersetCard.mp hW).2], Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; rfl
  · refine Finset.sum_eq_zero fun W hW => ?_
    rw [ite_eq_right (by rw [(Finset.mem_powersetCard.mp hW).2]; exact hne), mul_zero]

theorem cnt_markov (S : SZ n k p) (hu : u₀ ∈ sz n p) {t : ℝ} (ht : 0 < t) :
    EI n p (fun Y => if (cnt u₀ Y : ℝ) ≤ t then (0 : ℝ) else 1) ≤ v3Mu n p u₀ / t := by
  have hr := S.prob01
  rw [← S.mean_cnt hu, le_div_iff₀ ht]
  unfold EI
  rw [mul_comm, ← pe_mul]
  refine pe_mono hr fun Y _ => ?_
  split_ifs with h
  · rw [mul_zero]; exact Nat.cast_nonneg _
  · rw [mul_one]; exact (not_le.mp h).le

/-- **Proposition 16.6 under independent labels**, with explicit parameters. -/
theorem anti_I (S : SZ n k p) (Q : Lay n k p u₀ D) (hX : Real.exp (39 / 100 * v3L n) ≤ mX n k p u₀)
    (hup : Real.log (v3Mu n p u₀) ≤ 16 / 10 * v3L n)
    (ho : EI n p (fun Y => if 3 * v3L n * (oth u₀ D Y).card ≤ mX n k p u₀ / (2 * v3L n ^ 41) then (0 : ℝ) else 1)
      ≤ 1 / v3L n) {d : ℝ} (hd0 : 0 < d)
    (hd : 60 * v3L n ^ 43 * d ≤ mX n k p u₀ / Real.sqrt (v3Mu n p u₀)) (y : ℝ) :
    EI n p (fun Y => if y ≤ Real.log (ZZ n k p Y) ∧ Real.log (ZZ n k p Y) ≤ y + d then (1 : ℝ) else 0)
      ≤ 5 / v3L n + 2 * Real.exp (-d) := by
  have hr := S.prob01
  have hL := S.hL
  have hL0 := S.L_pos
  have hmu := S.mu_pos ((sz_le Q.hu).trans S.aCut_loc.2.2.2)
  set X := mX n k p u₀ with hXd
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
  set μ := v3Mu n p u₀ with hμ
  have hμ1 : 1 ≤ μ := (Real.log_nonneg_iff hmu).mp (le_trans (by positivity) Q.mid)
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hmu
  have hsq1 : 1 ≤ Real.sqrt μ := Real.one_le_sqrt.mpr hμ1
  set R := X / (2 * v3L n ^ 41) with hR
  have hR0 : 0 < R := by positivity
  set τ := 1 / (v3L n * Real.sqrt μ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one (by positivity)]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul (by linarith) hsq1 (by norm_num) hL0.le
  have hd2 : 3 * d ≤ τ * (R / (10 * v3L n)) := by
    have e : τ * (R / (10 * v3L n)) = X / Real.sqrt μ / (20 * v3L n ^ 43) := by
      rw [hτ, hR]; field_simp; norm_num
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have hd1 : 3 * d ≤ R / 4 := by
    refine hd2.trans ?_
    have h1 : τ * (R / (10 * v3L n)) ≤ 1 * (R / 4) := by
      refine mul_le_mul hτ1 ?_ (by positivity) (by norm_num)
      exact div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith)
    linarith
  have hRL : v3L n ^ 2 ≤ R := by
    rw [hR, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hX
    calc v3L n ^ 2 * (2 * v3L n ^ 41) = 2 * v3L n ^ 43 := by ring
      _ ≤ v3L n * v3L n ^ 43 := by gcongr; linarith
      _ = v3L n ^ 44 := by ring
      _ ≤ Real.exp (v3L n / 10 ^ 20) := S.Lpow (by norm_num)
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  let b1 : Finset (Finset (Fin n)) → ℝ := fun Y =>
    if X / v3L n ^ 41 ≤ gn n k p D (Y ∩ setsOf n (insert u₀ D)) then (0 : ℝ) else 1
  let b2 : Finset (Finset (Fin n)) → ℝ := fun Y => if 3 * v3L n * (oth u₀ D Y).card ≤ R then (0 : ℝ) else 1
  let b3 : Finset (Finset (Fin n)) → ℝ := fun Y => if (cnt u₀ Y : ℝ) ≤ Real.exp (2 * v3L n) then (0 : ℝ) else 1
  let fl : Finset (Finset (Fin n)) → ℝ := fun Y => if Real.log (ZZ n k p Y) < y then (1 : ℝ) else 0
  let fe : Finset (Finset (Fin n)) → ℝ := fun Y => if Real.log (ZZ n k p Y) ≤ y + d then (1 : ℝ) else 0
  have hfl : ∀ Y, 0 ≤ fl Y ∧ fl Y ≤ 1 := fun Y => by simp only [fl]; split_ifs <;> constructor <;> norm_num
  have hb1 : EI n p b1 ≤ 1 / v3L n := S.gain_prob_full Q hX
  have hb3 : EI n p b3 ≤ 1 / v3L n := by
    refine (S.cnt_markov Q.hu (Real.exp_pos _)).trans ?_
    rw [div_le_div_iff₀ (Real.exp_pos _) hL0, one_mul]
    have h1 : μ ≤ Real.exp (16 / 10 * v3L n) := (Real.log_le_iff_le_exp hmu).mp hup
    have h2 : v3L n ≤ Real.exp (4 / 10 * v3L n) := by
      have := S.Lpow (i := 1) (by norm_num); rw [pow_one] at this
      exact this.trans (Real.exp_le_exp.mpr (by linarith))
    calc μ * v3L n ≤ Real.exp (16 / 10 * v3L n) * Real.exp (4 / 10 * v3L n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  -- one list
  have hpt : ∀ Y ⊆ labels n (v3ACut n p), fe Y ≤ prodExp Y (dl u₀ τ) (fun R' => fl (Y \ R'))
      + (b1 Y + b2 Y + b3 Y) + 2 * Real.exp (-d) := by
    intro Y hY
    have hdl : Prob01 Y (dl u₀ τ) := fun W _ => by unfold dl; split_ifs <;> constructor <;> linarith
    have h0 : 0 ≤ prodExp Y (dl u₀ τ) (fun R' => fl (Y \ R')) := pe_nonneg hdl fun _ _ => (hfl _).1
    have hE := Real.exp_pos (-d)
    have hfe : fe Y ≤ 1 := by simp only [fe]; split_ifs <;> norm_num
    have n1 : 0 ≤ b1 Y := by simp only [b1]; split_ifs <;> norm_num
    have n2 : 0 ≤ b2 Y := by simp only [b2]; split_ifs <;> norm_num
    have n3 : 0 ≤ b3 Y := by simp only [b3]; split_ifs <;> norm_num
    by_cases c1 : X / v3L n ^ 41 ≤ gn n k p D (Y ∩ setsOf n (insert u₀ D))
    swap
    · have : b1 Y = 1 := ite_eq_right c1
      linarith
    by_cases c2 : 3 * v3L n * (oth u₀ D Y).card ≤ R
    swap
    · have : b2 Y = 1 := ite_eq_right c2
      linarith
    by_cases c3 : (cnt u₀ Y : ℝ) ≤ Real.exp (2 * v3L n)
    swap
    · have : b3 Y = 1 := ite_eq_right c3
      linarith
    have hg : R ≤ Real.log (ZZ n k p Y) - Real.log (ZZ n k p (drp u₀ Y)) := by
      have h1 := S.gain_full Q hY
      have h2 : X / v3L n ^ 41 = 2 * R := by rw [hR]; field_simp
      rw [h2] at c1; linarith
    have hdrop := S.drop_bound Q.hu hY c3 hRL hg hτ0.le hτ1 hd1 hd2 hd0.le
    have h3 : fe Y ≤ prodExp Y (dl u₀ τ) (fun R' => fl (Y \ R'))
        + prodExp Y (dl u₀ τ) (fun R' => if Real.log (ZZ n k p (Y \ R')) ≤ Real.log (ZZ n k p Y) - 2 * d
          then (0 : ℝ) else 1) := by
      rw [← pe_add, ← pe_const Y (dl u₀ τ) (fe Y)]
      refine pe_mono hdl fun R' _ => ?_
      simp only [fe, fl]
      by_cases h4 : Real.log (ZZ n k p (Y \ R')) ≤ Real.log (ZZ n k p Y) - 2 * d
      · rw [ite_eq_left h4, add_zero]
        by_cases h5 : Real.log (ZZ n k p Y) ≤ y + d
        · rw [ite_eq_left h5, ite_eq_left (show Real.log (ZZ n k p (Y \ R')) < y by linarith)]
        · rw [ite_eq_right h5]; split_ifs <;> norm_num
      · rw [ite_eq_right h4]
        split_ifs <;> norm_num
    linarith
  have hE := pe_mono hr hpt
  rw [pe_add, pe_add, pe_add, pe_add, pe_const, ← pe_thin] at hE
  -- total variation
  have hrs : ∀ W ∈ labels n (v3ACut n p), 0 ≤ lr p W ∧ lr p W ≤ 1 / 2 := fun W hW => by
    have := S.lr_small hW; exact ⟨this.1.le, by linarith [this.2]⟩
  have hdl' : ∀ W ∈ labels n (v3ACut n p), 0 ≤ dl u₀ τ W ∧ dl u₀ τ W ≤ 1 := fun W _ => by
    unfold dl; split_ifs <;> constructor <;> linarith
  have htv := tv_bound (D := labels n (v3ACut n p)) (r := lr p) (τ := dl u₀ τ) hrs hdl' hfl
    (s := 2 / v3L n) (by positivity) (by rw [div_le_one hL0]; linarith) (by
      have h1 : ∑ W ∈ labels n (v3ACut n p), 2 * (lr p W * dl u₀ τ W ^ 2) = 2 * τ ^ 2 * μ := by
        have h2 : ∀ W ∈ labels n (v3ACut n p), 2 * (lr p W * dl u₀ τ W ^ 2)
            = 2 * τ ^ 2 * (lr p W * (if W.card = u₀ then (1 : ℝ) else 0)) := fun W _ => by
          unfold dl; split_ifs <;> ring
        rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
        congr 1
        have h3 := S.mean_cnt (k := k) Q.hu
        have h4 : ∀ Y : Finset (Finset (Fin n)), (cnt u₀ Y : ℝ) = ∑ W ∈ Y, if W.card = u₀ then (1 : ℝ) else 0 := by
          intro Y; unfold cnt; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        unfold EI at h3
        rw [pe_congr fun Y _ => h4 Y, pe_lin] at h3
        exact h3
      rw [h1, hτ, div_pow, mul_pow, Real.sq_sqrt hmu.le]
      refine le_of_eq ?_
      field_simp)
  have htv' := (abs_le.mp htv).2
  have hsplit : EI n p (fun Y => if y ≤ Real.log (ZZ n k p Y) ∧ Real.log (ZZ n k p Y) ≤ y + d then (1 : ℝ) else 0)
      = prodExp (labels n (v3ACut n p)) (lr p) fe - prodExp (labels n (v3ACut n p)) (lr p) fl := by
    unfold EI
    rw [← pe_sub]
    refine pe_congr fun Y _ => ?_
    simp only [fe, fl]
    by_cases a : Real.log (ZZ n k p Y) < y
    · rw [ite_eq_right (fun h => absurd h.1 (not_le.mpr a)), ite_eq_left a,
        ite_eq_left (show Real.log (ZZ n k p Y) ≤ y + d by linarith)]; ring
    · rw [ite_eq_right a, sub_zero]
      by_cases b : Real.log (ZZ n k p Y) ≤ y + d
      · rw [ite_eq_left ⟨not_lt.mp a, b⟩, ite_eq_left b]
      · rw [ite_eq_right (fun h => b h.2), ite_eq_right b]
  rw [hsplit]
  unfold EI at hb1 ho hb3
  have e5 : 5 / v3L n = 2 / v3L n + (1 / v3L n + 1 / v3L n + 1 / v3L n) := by ring
  rw [e5]
  linarith

/-! ### Part 6: Every phase -/

/-- Sharp form of `μ_{α₊ - 1} ≈ n μ_{α₊}`, and the upper bound for `μ_{α₊}`. -/
theorem mu_sharp (S : SZ n k p) :
    |Real.log (v3Mu n p (v3ACut n p - 1)) - Real.log (v3Mu n p (v3ACut n p)) - v3L n|
      ≤ 26 * v3H p + 12 * Real.log (v3L n) ∧
    Real.log (v3Mu n p (v3ACut n p)) ≤ v3L n + 26 * v3H p + 12 * Real.log (v3L n) ∧
    -Real.log (v3L n) ≤ Real.log (v3Mu n p (v3ACut n p)) := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hloc := S.aCut_loc
  have ha := S.a_nat
  have hs0 := S.s0_pos
  have hll := S.logL_ge
  have hls : Real.log (v3S0 n p) ≤ 3 * Real.log (v3L n) := by
    have h3 : v3S0 n p ≤ v3L n ^ 3 := le_trans (by linarith) S.a_le_cube
    have h4 := Real.log_le_log hs0 h3
    rw [Real.log_pow] at h4; push_cast at h4; exact h4
  have hls0 : 0 ≤ Real.log (v3S0 n p) := Real.log_nonneg (by linarith [S.s0_big])
  have hs2 : v3S0 n p / (2 * v3H p) = v3L n - Real.log (v3S0 n p) := by
    rw [← S.log_ns0, Real.log_div S.n_pos.ne' hs0.ne']; rfl
  have hc : ((v3ACut n p - 1 : ℕ) : ℝ) = v3ACut n p - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h1 := abs_le.mp (S.logMu (j := v3ACut n p) (by rw [abs_le]; constructor <;> linarith))
  have h2 := abs_le.mp (S.logMu (j := v3ACut n p - 1) (by rw [hc, abs_le]; constructor <;> linarith))
  have hc' : ((v3ACut n p + 1 : ℕ) : ℝ) = v3ACut n p + 1 := by push_cast; ring
  have h3 := abs_le.mp (S.logMu (j := v3ACut n p + 1) (by rw [hc', abs_le]; constructor <;> linarith))
  rw [hc] at h2
  rw [hc'] at h3
  -- the next mean is below the cutoff
  have hnext : Real.log (v3Mu n p (v3ACut n p + 1)) ≤ 0 := by
    have hroom := S.room
    have hin : v3ACut n p + 1 ≤ n := by
      have : v3ACut n p * (m0 n p + 1) = v3ACut n p * m0 n p + v3ACut n p := by ring
      omega
    have hmu1 := S.mu_pos hin
    refine Real.log_nonpos hmu1.le ?_
    by_contra h
    have h4 : 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p (v3ACut n p + 1) := by
      refine le_trans ?_ (not_le.mp h).le
      change 1 / Real.log (v3L n) ≤ 1
      rw [div_le_one (by linarith)]; linarith
    have h5 : v3ACut n p + 1 ≤ v3ACut n p := by
      conv_rhs => unfold v3ACut
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h4⟩)
    omega
  set a : ℝ := (v3ACut n p : ℝ)
  set δ := v3S0 n p + 2 * v3H p + 1 - a with hδ
  have hδ1 : -(1 / 10 ^ 4) ≤ δ ∧ δ ≤ 1 + 1 / 10 ^ 4 := by constructor <;> linarith [hloc.1, hloc.2.1]
  have hq : ∀ z : ℝ, |z| ≤ 2 * v3H p * 2 → |z / (2 * v3H p)| ≤ 2 := fun z hz => by
    rw [abs_div, abs_of_pos (show 0 < 2 * v3H p by positivity), div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : (a - 1) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - (a - 1)) - a / (2 * v3H p) * δ
        = v3S0 n p / (2 * v3H p) + (a - v3S0 n p - δ - 1) / (2 * v3H p) := by rw [hδ]; field_simp; ring
    have h6 := abs_le.mp (hq (a - v3S0 n p - δ - 1) (by rw [abs_le]; constructor <;> linarith [hloc.1, hloc.2.1]))
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h6.1, h6.2]
  · have e : a / (2 * v3H p) * δ = (a + 1) / (2 * v3H p) * (v3S0 n p + 2 * v3H p + 1 - (a + 1))
        + v3S0 n p / (2 * v3H p) + (a - v3S0 n p - δ + 1) / (2 * v3H p) := by rw [hδ]; field_simp; ring
    have h6 := abs_le.mp (hq (a - v3S0 n p - δ + 1) (by rw [abs_le]; constructor <;> linarith [hloc.1, hloc.2.1]))
    linarith [h1.2, h3.1, h6.2]
  · have h7 := Real.log_le_log (one_div_pos.mpr (by linarith)) hloc.2.2.1
    rw [one_div, Real.log_inv] at h7
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log (v3L n) by linarith); linarith

/-- `log(k π_u) ≥ L - 2H - 4 log L`. -/
theorem log_dem (S : SZ n k p) (hu : u₀ ∈ sz n p) :
    v3L n - 2 * v3H p - 4 * Real.log (v3L n) ≤ Real.log (dem n k p u₀) := by
  have hH0 := S.H_pos
  have hL := S.L_pos
  have hT := S.T_pos
  have hr : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH0
  have h1 := Real.log_le_log (by positivity) (S.dem_T (k := k) hu).1
  rw [Real.log_div hT.ne' (by norm_num)] at h1
  have h2 : Real.log (v3TwoLayerT n p) + 2 * v3H p + Real.log (v3L n * v3H p * Real.sqrt (v3H p)) = v3L n := by
    have := congrArg Real.log S.T_eq
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul hT.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have h3 : Real.log (v3L n * v3H p * Real.sqrt (v3H p)) ≤ 3 * Real.log (v3L n) := by
    have h4 : v3L n * v3H p * Real.sqrt (v3H p) ≤ v3L n ^ 3 := by
      have hHL := S.HL
      have h5 : Real.sqrt (v3H p) ≤ v3H p := by
        rw [Real.sqrt_le_iff]; exact ⟨hH0.le, by nlinarith [S.hH]⟩
      calc _ ≤ v3L n * v3L n * v3L n := by gcongr <;> linarith
        _ = _ := by ring
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at h5; push_cast at h5; exact h5
  have h4 : Real.log 1000 ≤ Real.log (v3L n) :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) S.hL)
  linarith

/-- The exponent `ϖ L = max(log μ_{α₊}, L - log μ_{α₊}) / 2`. -/
noncomputable def wL (n : ℕ) (p : ℝ) : ℝ :=
  max (Real.log (v3Mu n p (v3ACut n p))) (v3L n - Real.log (v3Mu n p (v3ACut n p))) / 2

/-- Smallness of the subpolynomial terms relative to `ε`. -/
structure Eps (n : ℕ) (p ε : ℝ) : Prop where
  h1 : 60 * v3H p + 60 * Real.log (v3L n) ≤ ε * v3L n
  h2 : v3L n ^ 100 ≤ Real.exp (ε / 2 * v3L n)

theorem labels_card_split {Y : Finset (Finset (Fin n))} (hY : Y ⊆ labels n (v3ACut n p)) (hu : u₀ = v3ACut n p - 1)
    (hD : D = {v3ACut n p - 2}) : (oth u₀ D Y).card ≤ cnt (v3ACut n p) Y := by
  unfold oth cnt
  refine Finset.card_le_card fun W hW => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hW
  refine Finset.mem_filter.mpr ⟨h1, ?_⟩
  rcases mem_labels.mp (hY h1) with h | h | h
  · exact h
  · exact absurd (Finset.mem_insert.mpr (Or.inl (h.trans hu.symm))) h2
  · exact absurd (Finset.mem_insert.mpr (Or.inr (by rw [hD]; exact Finset.mem_singleton.mpr h))) h2

/-- **Proposition 16.6 under independent labels, at every phase.** -/
theorem anti_phase (S : SZ n k p) {ε : ℝ} (E : Eps n p ε) (y : ℝ) :
    EI n p (fun Y => if y ≤ Real.log (ZZ n k p Y) ∧ Real.log (ZZ n k p Y) ≤ y + Real.exp (wL n p - ε * v3L n)
      then (1 : ℝ) else 0) ≤ 5 / v3L n + 2 * Real.exp (-Real.exp (wL n p - ε * v3L n)) := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hH0 := S.H_pos
  have hll := S.logL_ge
  have hllL := S.logL
  obtain ⟨m1, m2, m3⟩ := S.mu_sharp
  obtain ⟨m4, m5⟩ := abs_le.mp m1
  have m6 := abs_le.mp (S.mu_next (r := 2) le_rfl)
  push_cast at m6
  have ha := S.a_nat
  have hloc := S.aCut_loc
  have hHL := S.HL
  have E1 := E.h1
  have E2 := E.h2
  set La := Real.log (v3Mu n p (v3ACut n p)) with hLa
  have hma := S.mu_pos hloc.2.2.2
  have hmb := S.mu_pos (j := v3ACut n p - 1) ((Nat.sub_le _ _).trans hloc.2.2.2)
  -- the elementary comparison `60 L⁴³ e^{w - εL} ≤ e^{w - εL/2}`
  have hpow : 60 * v3L n ^ 43 ≤ Real.exp (ε / 2 * v3L n) := by
    refine le_trans ?_ E2
    calc 60 * v3L n ^ 43 ≤ v3L n * v3L n ^ 43 := by gcongr; linarith
      _ = v3L n ^ 44 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hfin : ∀ {u : ℕ}, u ∈ sz n p → (wL n p - ε / 2 * v3L n ≤ Real.log (dem n k p u) - Real.log (v3Mu n p u) / 2) →
      (wL n p - ε / 2 * v3L n ≤ Real.log (v3Mu n p u) / 2) →
      60 * v3L n ^ 43 * Real.exp (wL n p - ε * v3L n) ≤ mX n k p u / Real.sqrt (v3Mu n p u) := by
    intro u hu g1 g2
    have hmu := S.mu_pos ((sz_le hu).trans hloc.2.2.2)
    have hd := S.dem_pos u
    have hs : Real.sqrt (v3Mu n p u) = Real.exp (Real.log (v3Mu n p u) / 2) := by
      rw [← Real.log_sqrt hmu.le, Real.exp_log (Real.sqrt_pos.mpr hmu)]
    calc _ ≤ Real.exp (ε / 2 * v3L n) * Real.exp (wL n p - ε * v3L n) := by gcongr
      _ = Real.exp (wL n p - ε / 2 * v3L n) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          unfold mX
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hmu), hs, ← Real.exp_add]
          refine le_min ?_ ?_
          · rw [← Real.log_le_log_iff (Real.exp_pos _) hd, Real.log_exp]; linarith
          · rw [← Real.log_le_log_iff (Real.exp_pos _) hmu, Real.log_exp]; linarith
  have hd0 : 0 < Real.exp (wL n p - ε * v3L n) := Real.exp_pos _
  rcases le_total (1 / 2 * v3L n) La with h | h
  · -- the marginal size is `α₊`
    have hu : v3ACut n p ∈ sz n p := by simp [sz]
    have hw : wL n p = La / 2 := by unfold wL; rw [max_eq_left (by linarith)]
    have Q : Lay n k p (v3ACut n p) {v3ACut n p - 1, v3ACut n p - 2} := by
      refine ⟨hu, fun u hu => ?_, ?_, by linarith, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [sz, Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · linarith
        · linarith [m6.1]
    have hdm := S.log_dem (k := k) hu
    have hX : Real.exp (39 / 100 * v3L n) ≤ mX n k p (v3ACut n p) := by
      unfold mX
      refine le_min ?_ ?_
      · rw [← Real.log_le_log_iff (Real.exp_pos _) (S.dem_pos _), Real.log_exp]; linarith
      · rw [← Real.log_le_log_iff (Real.exp_pos _) hma, Real.log_exp]; linarith
    refine S.anti_I Q hX (by linarith) ?_ hd0 (hfin hu ?_ ?_) y
    · -- there are no other labels
      refine le_trans (le_of_eq ?_) (show (0 : ℝ) ≤ 1 / v3L n by positivity)
      refine Eq.trans ?_ (pe_const (labels n (v3ACut n p)) (lr p) 0)
      refine pe_congr fun Y hY => ?_
      have h0 : oth (v3ACut n p) {v3ACut n p - 1, v3ACut n p - 2} Y = ∅ := by
        unfold oth
        refine Finset.filter_eq_empty_iff.mpr fun W hW hc => hc ?_
        have := card_mem_sz (hY hW)
        exact this
      have hX0 := (Real.exp_pos (39 / 100 * v3L n)).trans_le hX
      have hle : 3 * v3L n * (oth (v3ACut n p) {v3ACut n p - 1, v3ACut n p - 2} Y).card
          ≤ mX n k p (v3ACut n p) / (2 * v3L n ^ 41) := by
        rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
      simp only [hle, ite_true]
    · rw [hw]; linarith
    · rw [hw]; have : 0 ≤ ε / 2 * v3L n := by linarith
      linarith
  · -- the marginal size is `α₊ - 1`
    have hu : v3ACut n p - 1 ∈ sz n p := by simp [sz]
    have hw : wL n p = (v3L n - La) / 2 := by unfold wL; rw [max_eq_right (by linarith)]
    have Q : Lay n k p (v3ACut n p - 1) {v3ACut n p - 2} := by
      refine ⟨hu, fun u hu => ?_, ?_, by linarith, ?_⟩
      · simp only [Finset.mem_singleton] at hu
        simp only [sz, Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [Finset.mem_singleton]; omega
      · intro u hu
        simp only [Finset.mem_singleton] at hu
        subst hu; linarith [m6.1]
    have hdm := S.log_dem (k := k) hu
    have hX : Real.exp (39 / 100 * v3L n) ≤ mX n k p (v3ACut n p - 1) := by
      unfold mX
      refine le_min ?_ ?_
      · rw [← Real.log_le_log_iff (Real.exp_pos _) (S.dem_pos _), Real.log_exp]; linarith
      · rw [← Real.log_le_log_iff (Real.exp_pos _) hmb, Real.log_exp]; linarith
    have hX2 : Real.exp (9 / 10 * v3L n) ≤ mX n k p (v3ACut n p - 1) := by
      unfold mX
      refine le_min ?_ ?_
      · rw [← Real.log_le_log_iff (Real.exp_pos _) (S.dem_pos _), Real.log_exp]; linarith
      · rw [← Real.log_le_log_iff (Real.exp_pos _) hmb, Real.log_exp]; linarith
    refine S.anti_I Q hX (by linarith) ?_ hd0 (hfin hu ?_ ?_) y
    · -- few labels of size `α₊`
      set X := mX n k p (v3ACut n p - 1)
      have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
      set t := X / (2 * v3L n ^ 41) / (3 * v3L n) with ht
      have ht0 : 0 < t := by positivity
      have h1 := S.cnt_markov (u₀ := v3ACut n p) (by simp [sz]) ht0
      refine le_trans (pe_mono S.prob01 fun Y hY => ?_) (h1.trans ?_)
      · have h2 : ((oth (v3ACut n p - 1) {v3ACut n p - 2} Y).card : ℝ) ≤ cnt (v3ACut n p) Y := by
          exact_mod_cast labels_card_split hY rfl rfl
        split_ifs with a b b
        · exact le_rfl
        · norm_num
        · exfalso; apply a
          rw [ht, le_div_iff₀ (by positivity)] at b
          nlinarith
        · exact le_rfl
      · rw [div_le_div_iff₀ ht0 hL0, one_mul]
        have h3 : v3Mu n p (v3ACut n p) ≤ Real.exp (1 / 2 * v3L n) := (Real.log_le_iff_le_exp hma).mp h
        have h4 : 6 * v3L n ^ 43 ≤ Real.exp (1 / 10 * v3L n) := by
          have h5 := S.Lpow (i := 44) (by norm_num)
          refine le_trans ?_ (h5.trans (Real.exp_le_exp.mpr (by linarith)))
          have : v3L n ^ 44 = v3L n * v3L n ^ 43 := by ring
          rw [this]; gcongr; linarith
        rw [ht, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
        calc _ = v3Mu n p (v3ACut n p) * (6 * v3L n ^ 43) := by ring
          _ ≤ Real.exp (1 / 2 * v3L n) * Real.exp (1 / 10 * v3L n) := by gcongr
          _ ≤ Real.exp (9 / 10 * v3L n) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          _ ≤ _ := hX2
    · rw [hw]; linarith
    · rw [hw]; linarith

end SZ

/-! ### Part 7: `𝔉_k` under `G(n, p)` -/

/-- **Proposition 16.6 for one triple**, with a universal constant. -/
theorem anti_gnp : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n k : ℕ) (p ε : ℝ), SZ n k p → SZ.Eps n p (ε / 2) → 0 < ε → ε ≤ 1 / 8 →
    ∀ y : ℝ, gnpProb n p (fun G => y ≤ F n k p G ∧ F n k p G ≤ y + Real.exp (SZ.wL n p - ε * v3L n))
      ≤ (8 + c) / v3L n := by
  obtain ⟨g, c, g1, g2, g3, g4, g5, g6⟩ := exists_step 0 one_pos
  have hc : 0 ≤ c := (abs_nonneg _).trans (g2 0)
  refine ⟨4 * c, by positivity, fun n k p ε S E hε0 hε y => ?_⟩
  have hL := S.hL
  have hL0 := S.L_pos
  have w1 := S.gw_isPW
  set d := Real.exp (SZ.wL n p - ε * v3L n) with hd
  set d2 := Real.exp (SZ.wL n p - ε / 2 * v3L n) with hd2
  have hwL : v3L n / 4 ≤ SZ.wL n p := by
    unfold SZ.wL
    have h1 := le_max_left (Real.log (v3Mu n p (v3ACut n p))) (v3L n - Real.log (v3Mu n p (v3ACut n p)))
    have h2 := le_max_right (Real.log (v3Mu n p (v3ACut n p))) (v3L n - Real.log (v3Mu n p (v3ACut n p)))
    linarith
  have hdlo : Real.exp (1 / 8 * v3L n) ≤ d := Real.exp_le_exp.mpr (by nlinarith)
  have hd1 : v3L n ≤ d := by
    refine le_trans ?_ hdlo
    have := S.Lpow (i := 1) (by norm_num); rw [pow_one] at this
    exact this.trans (Real.exp_le_exp.mpr (by linarith))
  have hd0 : 0 < d := Real.exp_pos _
  have hd22 : 4 * d ≤ d2 := by
    have h1 : d2 = Real.exp (ε / 2 * v3L n) * d := by rw [hd2, hd, ← Real.exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hd0.le
    have h2 := E.h1
    have := S.H_pos
    have := S.logL_ge
    linarith [Real.add_one_le_exp (ε / 2 * v3L n)]
  have hd1' : 1 ≤ d := by linarith
  -- the two smooth steps
  have tr : ∀ x : ℝ, |gnpExp n p (fun G => g ((Phi n k p G - x) / d))
      - SZ.EI n p (fun Y => g ((Real.log (SZ.ZZ n k p Y) - x) / d))| ≤ 2 * c / d * (n : ℝ) ^ (5 / 1000 : ℝ) := by
    intro x
    obtain ⟨t1, t2, t3⟩ := CSeq.scaled_test g1 g2 g3 x hd1'
    have h1 := S.transfer t1 t2 t3
    rw [listExp_eq S.a_nat] at h1
    refine h1.trans (le_of_eq ?_); ring
  have t1 := abs_le.mp (tr (y + d))
  have t2 := abs_le.mp (tr (y - 1 - d))
  have hn5 : (n : ℝ) ^ (5 / 1000 : ℝ) * v3L n ≤ d := by
    rw [CSeq.npow S]
    refine le_trans ?_ hdlo
    have h1 := S.Lpow (i := 1) (by norm_num); rw [pow_one] at h1
    calc _ ≤ Real.exp (1 / 200 * v3L n) * Real.exp (v3L n / 10 ^ 20) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have herr : 2 * c / d * (n : ℝ) ^ (5 / 1000 : ℝ) ≤ 2 * c / v3L n := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd0 hL0]
    nlinarith
  -- upper bound under independent labels
  have hI := S.anti_phase E (y - 1 - d)
  have hr := S.prob01
  have hI2 : SZ.EI n p (fun Y => g ((Real.log (SZ.ZZ n k p Y) - (y + d)) / d))
      - SZ.EI n p (fun Y => g ((Real.log (SZ.ZZ n k p Y) - (y - 1 - d)) / d)) ≤ 5 / v3L n + 2 * Real.exp (-d2) := by
    refine le_trans ?_ hI
    unfold SZ.EI
    rw [← pe_sub]
    refine pe_mono hr fun Y _ => ?_
    set z := Real.log (SZ.ZZ n k p Y)
    have b1 := g4 ((z - (y + d)) / d)
    have b2 := g4 ((z - (y - 1 - d)) / d)
    split_ifs with hc
    · linarith [b1.2, b2.1]
    · rw [not_and_or, not_le, not_le] at hc
      rcases hc with hc | hc
      · rw [g5 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le),
          g5 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le)]; norm_num
      · rw [g6 ((z - (y + d)) / d) (by rw [zero_add, le_div_iff₀ hd0]; linarith)]; linarith [b2.1]
  -- from `𝔉_k` to the auxiliary sum
  have hcut : gnpProb n p (fun G => 1 < |F n k p G - Phi n k p G|) ≤ 1 / v3L n := by
    have h1 := Pw_markov w1 (fun G => F n k p G - Phi n k p G) one_pos
    rw [div_one] at h1
    have h2 : Ew (gnpWeight n p) (fun G => |F n k p G - Phi n k p G|)
        = gnpExp n p (fun G => F n k p G - Phi n k p G) := by
      unfold Ew gnpExp
      refine Finset.sum_congr rfl fun G _ => ?_
      have h3 : |F n k p G - Phi n k p G| = F n k p G - Phi n k p G :=
        abs_of_nonneg (sub_nonneg.mpr (Phi_le_F S.s0_pos S.H_pos G))
      simp only [h3]
    rw [h2] at h1
    refine le_trans h1 (S.cutoff.trans ?_)
    have h3 : v3L n ≤ (m0 n p : ℝ) / 10 := by
      have a1 := S.demand_le.1
      have a2 := S.mT_bounds.2.2.2
      have a3 : v3TwoLayerT n p / 1000 ≤ demand n k p (SZ.sz n p) := by
        refine (S.dem_T (u := v3ACut n p) (by simp [SZ.sz])).1.trans ?_
        rw [SZ.demand_eq]
        exact Finset.single_le_sum (f := SZ.dem n k p) (fun u _ => (S.dem_pos u).le) (by simp [SZ.sz])
      have a4 : 10 ^ 5 * v3L n ≤ v3TwoLayerT n p := by
        refine le_trans ?_ S.T_ge.1
        have h4 := S.Lpow (i := 2) (by norm_num)
        refine le_trans ?_ (h4.trans (Real.exp_le_exp.mpr (by linarith)))
        rw [sq]; gcongr; linarith
      unfold SZ.sz at a3
      linarith
    calc Real.exp (-(m0 n p : ℝ) / 10) ≤ Real.exp (-v3L n) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le hL0 (by linarith [Real.add_one_le_exp (v3L n)])
  have hmain : gnpProb n p (fun G => y ≤ F n k p G ∧ F n k p G ≤ y + d)
      ≤ gnpProb n p (fun G => 1 < |F n k p G - Phi n k p G|)
        + (gnpExp n p (fun G => g ((Phi n k p G - (y + d)) / d))
          - gnpExp n p (fun G => g ((Phi n k p G - (y - 1 - d)) / d))) := by
    have e1 : ∀ A : SimpleGraph (Fin n) → Prop, gnpProb n p A = Ew (gnpWeight n p) (fun G => if A G then 1 else 0) :=
      fun A => Pw_eq _ _
    rw [e1, e1]
    have e2 : Ew (gnpWeight n p) (fun G => if 1 < |F n k p G - Phi n k p G| then (1 : ℝ) else 0)
        + (gnpExp n p (fun G => g ((Phi n k p G - (y + d)) / d))
          - gnpExp n p (fun G => g ((Phi n k p G - (y - 1 - d)) / d)))
        = Ew (gnpWeight n p) (fun G => (if 1 < |F n k p G - Phi n k p G| then (1 : ℝ) else 0)
          + (g ((Phi n k p G - (y + d)) / d) - g ((Phi n k p G - (y - 1 - d)) / d))) := by
      unfold Ew gnpExp
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun G _ => by ring
    rw [e2]
    refine Ew_mono w1 fun G => ?_
    set z := Phi n k p G
    have b1 := g4 ((z - (y + d)) / d)
    have b2 := g4 ((z - (y - 1 - d)) / d)
    have hdiff : 0 ≤ g ((z - (y + d)) / d) - g ((z - (y - 1 - d)) / d) := by
      rcases le_total z (y + d) with h | h
      · rw [g5 ((z - (y + d)) / d) (div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le)]; linarith [b2.2]
      · rw [g6 ((z - (y - 1 - d)) / d) (by rw [zero_add, le_div_iff₀ hd0]; linarith)]; linarith [b1.1]
    by_cases hc : 1 < |F n k p G - Phi n k p G|
    · rw [ite_eq_left hc]; split_ifs <;> linarith
    · rw [ite_eq_right hc, zero_add]
      split_ifs with hF
      · have h1 := (abs_le.mp (not_lt.mp hc)).2
        have h2 := Phi_le_F (k := k) S.s0_pos S.H_pos G
        rw [g5 ((z - (y + d)) / d) (div_nonpos_of_nonpos_of_nonneg (by linarith [hF.2]) hd0.le),
          g6 ((z - (y - 1 - d)) / d) (by rw [zero_add, le_div_iff₀ hd0]; linarith [hF.1])]
        norm_num
      · exact hdiff
  have hexp : 2 * Real.exp (-d2) ≤ 2 / v3L n := by
    have h1 : Real.exp (-d2) ≤ 1 / v3L n := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hL0 (by linarith [Real.add_one_le_exp d2])
    calc _ ≤ 2 * (1 / v3L n) := by gcongr
      _ = _ := by ring
  have e3 : (8 + 4 * c) / v3L n = 1 / v3L n + (5 / v3L n + 2 / v3L n) + 2 * (2 * c / v3L n) := by ring
  rw [e3]
  linarith

/-- **Proposition 16.6 of Paper 13 v4 (anti-concentration at every phase).** For every `ε, δ > 0`, uniformly
in all `(n, k, p)` of the corridor with `L` large and in all `y`,
`P_p(y ≤ 𝔉_k ≤ y + n^{ϖ - ε}) ≤ δ`, where `ϖ = max(x, 1 - x) / 2` and `x = log μ_{α₊} / log n`. -/
theorem anti_concentration (C K₀ ε δ : ℝ) (hC : 0 < C) (hK : 0 < K₀) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p → ∀ y : ℝ,
      gnpProb n p (fun G => y ≤ F n k p G ∧ F n k p G ≤ y + Real.exp (SZ.wL n p - ε * v3L n)) ≤ δ := by
  obtain ⟨c, hc, h⟩ := anti_gnp
  obtain ⟨L₁, h1⟩ := reg_sz C K₀ hC hK
  set ε' := min ε (1 / 8) with hε'
  have hε0 : 0 < ε' := lt_min hε (by norm_num)
  have e1 : ∀ᶠ L : ℝ in atTop, 60 * (C * Real.log L) + 60 * Real.log L ≤ ε' / 2 * L := by
    have h2 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    filter_upwards [h2.eventually (Iic_mem_nhds (show 0 < ε' / 2 / (60 * C + 60) by positivity)),
      eventually_gt_atTop (0 : ℝ)] with L h3 h4
    have h3' : Real.log L / L ≤ ε' / 2 / (60 * C + 60) := h3
    rw [div_le_div_iff₀ h4 (by positivity)] at h3'
    linarith
  have e2 : ∀ᶠ L : ℝ in atTop, L ^ 100 ≤ Real.exp (ε' / 2 / 2 * L) := by
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 101
    set b := ε' / 2 / 2 with hb
    have hb0 : 0 < b := by positivity
    have h3 : Tendsto (fun x : ℝ => b * x) atTop atTop := tendsto_id.const_mul_atTop hb0
    have h4 := (h2.comp h3).eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h4, eventually_ge_atTop ((1 / b) ^ 101), eventually_gt_atTop (0 : ℝ)] with L h5 h6 h7
    have h5' : (b * L) ^ 101 * Real.exp (-(b * L)) ≤ 1 := h5
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h5'
    refine le_trans ?_ h5'
    calc L ^ 100 = b ^ 101 * (1 / b) ^ 101 * L ^ 100 := by
          rw [← mul_pow, mul_one_div, div_self hb0.ne', one_pow, one_mul]
      _ ≤ b ^ 101 * L * L ^ 100 := by gcongr
      _ = _ := by ring
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨max (max L₁ L₂) ((8 + c) / δ), fun n k p R y => ?_⟩
  have R' : Reg L₁ C K₀ n k p :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans R.hL, R.hp0, R.hp1, R.hH, R.hHhi, R.hk, R.band⟩
  have S := h1 n k p R'
  have hL := S.L_pos
  obtain ⟨a1, a2⟩ := hL₂ (v3L n) (((le_max_right _ _).trans (le_max_left _ _)).trans R.hL)
  have E : SZ.Eps n p (ε' / 2) := ⟨by have := R.hHhi; linarith, a2⟩
  have h5 := h n k p ε' S E hε0 (min_le_right _ _) y
  have h6 : (8 + c) / v3L n ≤ δ := by
    have h7 := (le_max_right (max L₁ L₂) ((8 + c) / δ)).trans R.hL
    rw [div_le_iff₀ hδ] at h7
    rw [div_le_iff₀ hL]; linarith
  refine le_trans ?_ (h5.trans h6)
  refine Pw_mono S.gw_isPW fun G hG => ⟨hG.1, hG.2.trans ?_⟩
  have h8 : ε' * v3L n ≤ ε * v3L n := mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
  have := Real.exp_le_exp.mpr (show SZ.wL n p - ε * v3L n ≤ SZ.wL n p - ε' * v3L n by linarith)
  linarith

end ChiGnpE2E.Corr
