module

public import ChiGnpE2E.V3CorrLong
import Mathlib.Tactic

/-!
# The Sum over Long Lists (`V3CorrLongSum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`long_term`: a list of large cells of total size `G` with `w / (8 H) < G ≤ 0.9 n` has weight at most
`exp(L + 1 - w / (1600 H))` times a factor `1 / (a n)` for every cell. `list_sum` combines this with
the short lists.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k l₁ l₂ : ℕ} {p q' : ℝ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]

namespace SZ

variable {w v₁ v₂ : ℕ} {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {b₁ : μ₂ → ℕ} {b₂ : μ₁ → ℕ}

theorem log_nw (S : SZ n k p) (hw : (w : ℝ)⁻¹ * n ≤ 1 + 3 / 1000 / v3H p) (hw0 : (0 : ℝ) < w) :
    v3L n - Real.log w ≤ 5 / 10 ^ 4 := by
  have hn := S.n_pos
  have hH := S.hH
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (w : ℝ)⁻¹ * n by positivity)
  rw [Real.log_mul (by positivity) hn.ne', Real.log_inv] at h1
  have h2 : 3 / 1000 / v3H p ≤ 5 / 10 ^ 4 := by rw [div_le_iff₀ S.H_pos]; linarith
  unfold v3L
  linarith

/-- **The weight of one long list.** -/
theorem long_term (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (hM : Mom k n p t₁) {s B : ℝ}
    (hs : 4 / 5 * v3S0 n p ≤ 85 / 100 * s) (hs2 : (cap n p : ℝ) < 17 / 10 * s) (hB : B ≤ 9 / 10 * n)
    {g : Fin l₁ × Fin l₂ → ℕ} (hg : g ∈ pairsLists l₂ s B t₁)
    (hlong : (w : ℝ) / (8 * v3H p) < ((∑ x, g x : ℕ) : ℝ)) :
    Lw p q' s w t₁ t₂ b₁ b₂ g ≤ Real.exp (v3L n + 1 - w / (1600 * v3H p))
      * ∏ x, (if g x = 0 then 1 else Real.exp (-v3L n - Real.log (v3ACut n p))) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hn := S.n_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hsb := S.s0_big
  have hs3 : 3 < s := by linarith
  obtain ⟨hw1, hw2⟩ := S.inv_w D.wlo
  have hw : (0 : ℝ) < w := by linarith
  have hcapa : cap n p ≤ v3ACut n p := Nat.sub_le _ _
  obtain ⟨hg0, hg1, hg2, hg3⟩ := Finset.mem_filter.mp hg
  rw [Fintype.mem_piFinset] at hg0
  have hgt : ∀ x, g x ≤ t₁ x.1 := fun x => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hg0 x))
  set G := ∑ x, g x with hG
  have hG0 : 0 < G := by
    have : (0 : ℝ) < G := lt_of_le_of_lt (by positivity) hlong
    exact_mod_cast this
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG0
  have hGn : (G : ℝ) ≤ 9 / 10 * n := hg3.trans hB
  have hGw : G < w := by
    have : (G : ℝ) < w := by linarith
    exact_mod_cast this
  set P := Finset.univ.filter fun x => g x ≠ 0 with hP
  have hPG : ∑ x ∈ P, g x = G := by rw [hP, hG]; exact Finset.sum_filter_ne_zero _
  have hinj : Set.InjOn Prod.fst (P : Set (Fin l₁ × Fin l₂)) := by
    rintro ⟨c, d⟩ hx ⟨c', d'⟩ hx' h
    simp only at h
    subst h
    have h1 := hg1 _ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h2 := hg1 _ (Finset.mem_filter.mp (Finset.mem_coe.mp hx')).2
    by_contra hne
    have hdd : d ≠ d' := fun h => hne (by rw [h])
    have h3 : g (c, d) + g (c, d') ≤ ∑ e, g (c, e) := by
      rw [← Finset.sum_pair (f := fun e => g (c, e)) hdd]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h4 : (g (c, d) : ℝ) + g (c, d') ≤ cap n p := by
      exact_mod_cast h3.trans ((hg2 c).trans (D.t₁ c))
    linarith
  -- the numerator
  set A := v3L n + Real.log (v3ACut n p) with hA
  have hnum : ∏ x, yw s q' t₁ t₂ b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) (g x) * Real.exp (th p) ^ g x
      ≤ Real.exp (∑ x ∈ P, (cellE n p q' (g x) + g x * v3L n - 2 * v3L n + g x * th p)) := by
    rw [Real.exp_sum, hP, Finset.prod_filter]
    refine Finset.prod_le_prod₀ (fun x _ => mul_nonneg (yw_nonneg hq0 _ _ _ _ _ _) (by positivity)) fun x _ => ?_
    split_ifs with h1
    · rw [Real.exp_add, ← Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_right (S.cell_one D s x (((hgt x).trans (D.t₁ _)).trans hcapa)) (Real.exp_pos _).le
    · rw [not_not] at h1
      rw [h1, yw_zero (by linarith)]; simp
  have hden := desc_ent hGw
  -- the entropy inequality
  set y := (G : ℝ) / w with hy
  have hy0 : 1 / (8 * v3H p) ≤ y := by
    rw [hy, le_div_iff₀ hw]
    calc 1 / (8 * v3H p) * w = w / (8 * v3H p) := by ring
      _ ≤ _ := hlong.le
  have hy1 : y ≤ 901 / 1000 := by rw [hy, div_le_iff₀ hw]; linarith
  obtain ⟨τ, hτ, hent⟩ := ent_num hH hy0 hy1
  have hgain := S.gain hw1 hM D.t₁ hgt hinj (le_of_eq hPG) hG0 hGn hτ
  set Ψ := (1 + 1 / 10 ^ 6) / (2 * v3H p * τ) * (Real.log (1 + 105 / 100 * Real.exp (v3H p * τ ^ 2 / 2))
        + Real.log (1 / y) + 6 / 10 ^ 4) with hΨ
  have hent2 : G * Ψ + 83 / 10 ^ 4 * G + (w - G) * Real.log (1 - y) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hent hw.le
    have h2 : (w : ℝ) * y = G := by rw [hy]; field_simp
    have h3 : (w : ℝ) * (y * (Ψ + 83 / 10 ^ 4) + (1 - y) * Real.log (1 - y))
        = (w * y) * Ψ + 83 / 10 ^ 4 * (w * y) + (w - w * y) * Real.log (1 - y) := by ring
    rw [h3, h2, mul_zero] at h1
    exact h1
  -- cells
  have hcells : ∑ x ∈ P, (cellE n p q' (g x) + g x * v3L n - 2 * v3L n + g x * th p)
      ≤ ∑ x ∈ P, v3q p / 2 * g x * max ((g x : ℝ) - v3S0 n p) 0
        + (v3L n - 1 + 1 / 1000 + th p) * G - ∑ _x ∈ P, A := by
    have h1 : ((G : ℕ) : ℝ) = ∑ x ∈ P, (g x : ℝ) := by rw [← hPG]; push_cast; rfl
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h2 := S.cell_row D.hq ((hgt x).trans (D.t₁ _)) (hs.trans (hg1 x (Finset.mem_filter.mp hx).2))
    rw [hA]; linarith
  have hlogw := S.log_nw hw2 hw
  have hthp : th p ≤ 17 / 10 ^ 4 := by
    unfold th; rw [div_le_iff₀ (by positivity)]; linarith
  have hlogwL : Real.log w ≤ v3L n := by
    have : (w : ℝ) ≤ n := by exact_mod_cast D.w₁.trans D.v₁
    exact Real.log_le_log hw this
  have hprod : ∏ x, (if g x = 0 then (1 : ℝ) else Real.exp (-v3L n - Real.log (v3ACut n p)))
      = Real.exp (-∑ _x ∈ P, A) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, hP, Finset.prod_filter]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases h1 : g x = 0
    · simp [h1]
    · rw [ite_eq_right h1, ite_eq_left h1, hA]; congr 1; ring
  rw [hprod, ← Real.exp_add]
  unfold Lw
  rw [← hG, div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hden)]
  refine hnum.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hG8 : 5 / 1000 * ((w : ℝ) / (8 * v3H p)) ≤ 5 / 1000 * G := by gcongr
  have hG9 : 5 / 1000 * ((w : ℝ) / (8 * v3H p)) = w / (1600 * v3H p) := by field_simp; norm_num
  rw [hG9] at hG8
  have hG10 : (v3L n - Real.log w) * G ≤ 5 / 10 ^ 4 * G := by gcongr
  have hG11 : th p * G ≤ 17 / 10 ^ 4 * G := by gcongr
  have hgain' : ∑ x ∈ P, v3q p / 2 * g x * max ((g x : ℝ) - v3S0 n p) 0 ≤ G * Ψ := hgain
  linarith

/-- **Lists of large cells.** The total weight is at most `4`. -/
theorem list_sum (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (hM : Mom k n p t₁) (hlk : l₁ ≤ k)
    {s B : ℝ} (hs : 4 / 5 * v3S0 n p ≤ 85 / 100 * s) (hs2 : (cap n p : ℝ) < 17 / 10 * s) (hB : B ≤ 9 / 10 * n) :
    ∑ g ∈ pairsLists l₂ s B t₁, Lw p q' s w t₁ t₂ b₁ b₂ g ≤ 4 := by
  have hn := S.n_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hL := S.hL
  obtain ⟨hw1, -⟩ := S.inv_w D.wlo
  have hap : (0 : ℝ) < v3ACut n p := by have := S.a_nat; positivity
  rw [← Finset.sum_filter_add_sum_filter_not (pairsLists l₂ s B t₁)
    (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ w / (8 * v3H p))]
  have h1 := S.list_short D (B := B) hs
  set c := Real.exp (-v3L n - Real.log (v3ACut n p)) with hc
  have hc1 : c = ((n : ℝ) * v3ACut n p)⁻¹ := by
    rw [hc, sub_eq_add_neg, Real.exp_add, S.expn, Real.exp_neg, Real.exp_log hap, mul_inv]
  set yy : Fin l₁ × Fin l₂ → ℕ → ℝ := fun _ j => if j = 0 then 1 else c with hyy
  have hyy0 : ∀ x j, 0 ≤ yy x j := fun x j => by
    simp only [hyy]; split_ifs; exacts [zero_le_one, (Real.exp_pos _).le]
  have h2 : ∑ g ∈ (pairsLists l₂ s B t₁).filter (fun g => ¬ ((∑ x, g x : ℕ) : ℝ) ≤ w / (8 * v3H p)),
      Lw p q' s w t₁ t₂ b₁ b₂ g ≤ Real.exp (v3L n + 1 - w / (1600 * v3H p)) * 2 ^ l₁ := by
    calc _ ≤ ∑ g ∈ (pairsLists l₂ s B t₁).filter (fun g => ¬ ((∑ x, g x : ℕ) : ℝ) ≤ w / (8 * v3H p)),
          Real.exp (v3L n + 1 - w / (1600 * v3H p)) * ∏ x, yy x (g x) := Finset.sum_le_sum fun g hg => by
            obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hg
            exact S.long_term D hM hs hs2 hB g1 (not_le.mp g2)
      _ ≤ ∑ g ∈ pairsLists l₂ s B t₁, Real.exp (v3L n + 1 - w / (1600 * v3H p)) * ∏ x, yy x (g x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
            mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => hyy0 x (g x))
      _ = Real.exp (v3L n + 1 - w / (1600 * v3H p)) * ∑ g ∈ pairsLists l₂ s B t₁, ∏ x, yy x (g x) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine (pairs_list_rows_le (a := cap n p) hs2 D.t₁ hyy0 fun x => by simp [hyy]).trans ?_
          calc _ ≤ ∏ _i : Fin l₁, (2 : ℝ) := by
                refine Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (Finset.sum_nonneg fun d _ =>
                  Finset.sum_nonneg fun h _ => hyy0 (i, d) h)) fun i _ => ?_
                have h3 : ∑ d, ∑ h ∈ (Finset.range (cap n p + 1)).filter (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)),
                    yy (i, d) h ≤ ∑ _d : Fin l₂, (v3ACut n p : ℝ) * c := by
                  refine Finset.sum_le_sum fun d _ => ?_
                  calc _ ≤ ∑ _h ∈ (Finset.range (cap n p + 1)).filter (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)), c := by
                        refine Finset.sum_le_sum fun h hh => ?_
                        have h4 := (Finset.mem_filter.mp hh).2
                        have h5 : h ≠ 0 := fun h0 => by
                          rw [h0] at h4; have := S.s0_big; push_cast at h4; linarith
                        simp only [hyy]; rw [ite_eq_right h5]
                    _ = (((Finset.range (cap n p + 1)).filter (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ))).card : ℝ)
                          * c := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ _ := by
                        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                        have h6 := Finset.card_filter_le (Finset.range (cap n p + 1))
                          (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ))
                        rw [Finset.card_range] at h6
                        have h7 : cap n p + 1 ≤ v3ACut n p := by unfold cap; have := S.a_nat; omega
                        exact_mod_cast h6.trans h7
                have h8 : ∑ _d : Fin l₂, (v3ACut n p : ℝ) * c ≤ 1 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc1]
                  have h9 : (l₂ : ℝ) ≤ n := by exact_mod_cast D.l₂
                  calc (l₂ : ℝ) * (v3ACut n p * ((n : ℝ) * v3ACut n p)⁻¹) = l₂ / n := by field_simp
                    _ ≤ 1 := (div_le_one hn).mpr h9
                linarith
            _ = 2 ^ l₁ := by simp
  have h3 : Real.exp (v3L n + 1 - w / (1600 * v3H p)) * 2 ^ l₁ ≤ 1 := by
    have h4 : (2 : ℝ) ^ l₁ ≤ Real.exp k := by
      calc (2 : ℝ) ^ l₁ ≤ Real.exp 1 ^ l₁ := by gcongr; linarith [Real.exp_one_gt_d9]
        _ = Real.exp l₁ := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ _ := Real.exp_le_exp.mpr (by exact_mod_cast hlk)
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    -- `w / (1600 H) ≥ n / (1601 H)`, while `k ≈ n / s₀` and `s₀ ≥ 1.9 H L`
    have h5 : (n : ℝ) / (1601 * v3H p) ≤ w / (1600 * v3H p) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hk := S.k_pos
    have h6 : (k : ℝ) * (4000 * v3H p) ≤ n := by
      have h7 := S.s_bounds.1
      have h8 := S.s0_ge
      have h9 : 4000 * v3H p ≤ (n : ℝ) / k := by nlinarith [S.s0_big]
      rwa [le_div_iff₀ hk, mul_comm] at h9
    have h10 : (k : ℝ) + k ≤ n / (1601 * v3H p) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h11 := S.k_big
    have h12 : v3L n + 1 ≤ v3L n ^ 10 := by
      have : v3L n ^ 2 ≤ v3L n ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    linarith
  linarith [Real.exp_one_lt_d9]

end SZ

end ChiGnpE2E.Corr
