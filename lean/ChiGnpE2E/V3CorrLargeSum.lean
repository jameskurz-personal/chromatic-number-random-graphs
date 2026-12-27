module

public import ChiGnpE2E.V3CorrLarge
import Mathlib.Tactic

/-!
# The Sum over All Specifications (`V3CorrLargeSum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`large_spec`: with the additional factor `e^{1/(100 H)}` per marked vertex, the sum over all profiles is at
most `exp(n^{0.001})`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k l₁ l₂ : ℕ} {p q' : ℝ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]

namespace SZ

variable {w v₁ v₂ : ℕ} {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {b₁ : μ₂ → ℕ} {b₂ : μ₁ → ℕ}

theorem th_pos (S : SZ n k p) : 0 < th p := by unfold th; have := S.H_pos; positivity

theorem th_small (S : SZ n k p) : Real.exp (th p) ≤ 101 / 100 := by
  have hH := S.hH
  have h1 : th p ≤ 1 / 600 := by
    unfold th; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have := Real.exp_bound_div_one_sub_of_interval S.th_pos.le (by linarith)
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

omit [Fintype μ₁] [Fintype μ₂] in
/-- The rates of the cells outside the list. -/
theorem uw_rate (S : SZ n k p) (hw : (w : ℝ)⁻¹ * n ≤ 1 + 3 / 1000 / v3H p) (x : Cell l₁ l₂ μ₁ μ₂) :
    0 ≤ Real.exp (th p) * rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x ∧
      Real.exp (th p) * rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x * n ≤ 30 := by
  have hn := S.n_pos
  have hH := S.hH
  have h1 := S.th_small
  have h2 : 3 / 1000 / v3H p ≤ 1 := by rw [div_le_iff₀ S.H_pos]; linarith
  have he := Real.exp_pos (th p)
  have hw0 : (0 : ℝ) ≤ (w : ℝ)⁻¹ := by positivity
  have h3 : rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x * n ≤ 28 ∧
      0 ≤ rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x := by
    rcases x with x | x | x <;> simp only [rh]
    · exact ⟨by rw [div_mul_cancel₀ _ hn.ne'], by positivity⟩
    · exact ⟨by linarith, hw0⟩
    · exact ⟨by linarith, hw0⟩
  refine ⟨mul_nonneg he.le h3.2, ?_⟩
  rw [mul_assoc]
  calc _ ≤ 101 / 100 * 28 := mul_le_mul h1 h3.1 (mul_nonneg h3.2 hn.le) (by norm_num)
    _ ≤ 30 := by norm_num

omit [Fintype μ₁] [Fintype μ₂] in
theorem uw_nonneg (S : SZ n k p) (hw : (w : ℝ)⁻¹ * n ≤ 1 + 3 / 1000 / v3H p) (hq0 : 0 ≤ q') (s : ℝ)
    (x : Cell l₁ l₂ μ₁ μ₂) (j : ℕ) : 0 ≤ uw n p q' s w t₁ t₂ b₁ b₂ x j := by
  unfold uw; split_ifs
  · exact le_rfl
  · exact mul_nonneg (yw_nonneg hq0 _ _ _ _ _ _) (pow_nonneg (S.uw_rate hw x).1 j)

/-- Moderate sizes. -/
theorem uw_low (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (s : ℝ) {j : ℕ} (hj : 3 ≤ j)
    (hjs : (j : ℝ) ≤ 87 / 100 * v3S0 n p) (hja : j ≤ v3ACut n p) :
    ∑ x : Cell l₁ l₂ μ₁ μ₂, uw n p q' s w t₁ t₂ b₁ b₂ x j ≤ 3 * Real.exp (-(32 / 100) * v3L n) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hn := S.n_pos
  have hL := S.L_pos
  have hw2 := (S.inv_w D.wlo).2
  have hnj : (0 : ℝ) < (n : ℝ) ^ j := by positivity
  have h30 : (30 : ℝ) ^ j ≤ Real.exp (4 * j) := by
    rw [mul_comm, Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ j
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr; exact Real.exp_one_gt_d9.le
    rw [h1]; exact le_trans (by norm_num) h2
  calc _ ≤ ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x j * (30 ^ j / (n : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hy := yw_nonneg (s := s) hq0 t₁ t₂ b₁ b₂ x j
        obtain ⟨r0, r1⟩ := S.uw_rate hw2 x
        unfold uw; split_ifs
        · positivity
        · refine mul_le_mul_of_nonneg_left ?_ hy
          rw [le_div_iff₀ hnj, ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg r0 hn.le) r1 j
    _ = (∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x j) * (30 ^ j / (n : ℝ) ^ j) := by rw [Finset.sum_mul]
    _ ≤ (3 * (Real.exp (cellE n p q' j) * (n : ℝ) ^ j)) * (30 ^ j / (n : ℝ) ^ j) := by
        gcongr; exact S.cells_le D s hja
    _ = 3 * (Real.exp (cellE n p q' j) * 30 ^ j) := by field_simp
    _ ≤ 3 * (Real.exp (cellE n p q' j) * Real.exp (4 * j)) := by gcongr
    _ = 3 * Real.exp (cellE n p q' j + 4 * j) := by rw [Real.exp_add]
    _ ≤ _ := by
        gcongr
        exact (S.cell_low D.hq hj le_rfl hjs).trans (by linarith)

/-- Large sizes occur only in mixed cells. -/
theorem uw_high (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) {s : ℝ}
    (hs : 85 / 100 * s ≤ 87 / 100 * v3S0 n p) {j : ℕ} (hj : 3 ≤ j) (hjs : 87 / 100 * v3S0 n p < (j : ℝ))
    (hjc : j ≤ cap n p) :
    ∑ x : Cell l₁ l₂ μ₁ μ₂, uw n p q' s w t₁ t₂ b₁ b₂ x j ≤ 3 * Real.exp (-(32 / 100) * v3L n) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hn := S.n_pos
  have hL := S.hL
  have hw2 := (S.inv_w D.wlo).2
  have hja : j ≤ v3ACut n p := hjc.trans (Nat.sub_le _ _)
  have hnj : (0 : ℝ) < (n : ℝ) ^ j := by positivity
  have hrate : (Real.exp (th p) * (w : ℝ)⁻¹) ^ j * (n : ℝ) ^ j ≤ Real.exp (4 / 100 * v3L n) := by
    have h5 := S.rate_pow (ρ := (w : ℝ)⁻¹) (by positivity) hw2 hja
    have h6 := S.exp_hH (c := 1 / 100) (by norm_num) hja
    have e : th p = 1 / 100 / v3H p := by unfold th; field_simp
    rw [← e] at h6
    calc _ = Real.exp (th p) ^ j * ((w : ℝ)⁻¹ * n) ^ j := by rw [mul_pow, mul_pow]; ring
      _ ≤ Real.exp (1 / 100 * (2 * v3L n + 3)) * Real.exp (1 / 100 * v3L n) := by gcongr
      _ = Real.exp (1 / 100 * (2 * v3L n + 3) + 1 / 100 * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x j * (Real.exp (4 / 100 * v3L n) / (n : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hy := yw_nonneg (s := s) hq0 t₁ t₂ b₁ b₂ x j
        unfold uw; split_ifs with h1
        · positivity
        · refine mul_le_mul_of_nonneg_left ?_ hy
          rw [le_div_iff₀ hnj]
          rcases x with x | x | x
          · exact absurd ⟨rfl, hs.trans hjs.le⟩ h1
          · exact hrate
          · exact hrate
    _ = (∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x j) * (Real.exp (4 / 100 * v3L n) / (n : ℝ) ^ j) := by
        rw [Finset.sum_mul]
    _ ≤ (3 * (Real.exp (cellE n p q' j) * (n : ℝ) ^ j)) * (Real.exp (4 / 100 * v3L n) / (n : ℝ) ^ j) := by
        gcongr; exact S.cells_le D s hja
    _ = 3 * (Real.exp (cellE n p q' j) * Real.exp (4 / 100 * v3L n)) := by field_simp
    _ ≤ 3 * (Real.exp (-(36 / 100) * v3L n) * Real.exp (4 / 100 * v3L n)) := by
        gcongr; exact S.cell_any D.hq hj hjc
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Marked pairs. -/
theorem uw_two (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (s : ℝ) :
    ∑ x : Cell l₁ l₂ μ₁ μ₂, uw n p q' s w t₁ t₂ b₁ b₂ x 2 ≤ Real.exp (1 / 2000 * v3L n) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hn := S.n_pos
  have hL := S.L_pos
  have hw2 := (S.inv_w D.wlo).2
  have h2a : 2 ≤ v3ACut n p := by have := S.a_nat; omega
  have hE : cellE n p q' 2 ≤ 4 * (v3L n / 10 ^ 20) + 3 := by
    have h1 := (S.log_choose_pow 2 h2a).1
    have h2 := S.loga.2.2
    have h3 := S.qp_choose D.hq h2a
    have h4 := S.q_le
    have h5 := Real.log_two_lt_d9
    unfold cellE
    norm_num [Nat.factorial] at h1 h3 ⊢
    linarith
  calc _ ≤ ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x 2 * (30 ^ 2 / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hy := yw_nonneg (s := s) hq0 t₁ t₂ b₁ b₂ x 2
        obtain ⟨r0, r1⟩ := S.uw_rate hw2 x
        unfold uw; split_ifs
        · positivity
        · refine mul_le_mul_of_nonneg_left ?_ hy
          rw [le_div_iff₀ (by positivity), ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg r0 hn.le) r1 2
    _ = (∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x 2) * (30 ^ 2 / (n : ℝ) ^ 2) := by rw [Finset.sum_mul]
    _ ≤ (3 * (Real.exp (cellE n p q' 2) * (n : ℝ) ^ 2)) * (30 ^ 2 / (n : ℝ) ^ 2) := by
        gcongr; exact S.cells_le D s h2a
    _ = 2700 * Real.exp (cellE n p q' 2) := by field_simp; norm_num
    _ ≤ Real.exp (1 / 10000 * v3L n) * Real.exp (4 * (v3L n / 10 ^ 20) + 3) := by
        gcongr; exact S.const_le (by norm_num) (by norm_num)
    _ = Real.exp (1 / 10000 * v3L n + (4 * (v3L n / 10 ^ 20) + 3)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [S.hL])

/-- All cells outside the list. -/
theorem uw_sum (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) {s : ℝ}
    (hs : 85 / 100 * s ≤ 87 / 100 * v3S0 n p) :
    ∑ x : Cell l₁ l₂ μ₁ μ₂, ∑ j ∈ Finset.Icc 2 n, uw n p q' s w t₁ t₂ b₁ b₂ x j
      ≤ Real.exp (1 / 2000 * v3L n) + 1 := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hL := S.L_pos
  have hap : (0 : ℝ) < v3ACut n p := by have := S.a_nat; positivity
  rw [Finset.sum_comm]
  have h2n : 2 ≤ n := by
    have := S.n_ge
    exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have hI : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  refine add_le_add (S.uw_two D s) ?_
  have hterm : ∀ j ∈ Finset.Icc 3 n, ∑ x : Cell l₁ l₂ μ₁ μ₂, uw n p q' s w t₁ t₂ b₁ b₂ x j
      ≤ if j ≤ cap n p then 3 * Real.exp (-(32 / 100) * v3L n) else 0 := by
    intro j hj
    have hj3 := (Finset.mem_Icc.mp hj).1
    split_ifs with hjc
    · rcases le_or_gt (j : ℝ) (87 / 100 * v3S0 n p) with h1 | h1
      · exact S.uw_low D s hj3 h1 (hjc.trans (Nat.sub_le _ _))
      · exact S.uw_high D hs hj3 h1 hjc
    · refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
      unfold uw yw; rw [fc_big D.t₁ D.t₂ x (not_le.mp hjc)]; simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.Icc 3 n).filter fun j => j ≤ cap n p).card : ℝ) ≤ v3ACut n p := by
    have : ((Finset.Icc 3 n).filter fun j => j ≤ cap n p).card ≤ (Finset.Icc 1 (cap n p)).card :=
      Finset.card_le_card fun j hj => by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h2).1; omega, h3⟩
    rw [Nat.card_Icc] at this
    exact_mod_cast this.trans (by unfold cap; omega)
  have ha := S.apow (i := 1) (by norm_num)
  rw [pow_one] at ha
  calc _ ≤ Real.exp (v3L n / 10 ^ 20) * (Real.exp (1 / 100 * v3L n) * Real.exp (-(32 / 100) * v3L n)) := by
        refine mul_le_mul (hc.trans ha) ?_ (by positivity) (Real.exp_pos _).le
        gcongr; exact S.const_le (by norm_num) (by norm_num)
    _ = Real.exp (v3L n / 10 ^ 20 + (1 / 100 * v3L n + -(32 / 100) * v3L n)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

/-- **The sum over all specifications.** -/
theorem large_spec (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (hM : Mom k n p t₁) (hlk : l₁ ≤ k)
    {s B : ℝ} (hs : 4 / 5 * v3S0 n p ≤ 85 / 100 * s) (hs' : 85 / 100 * s ≤ 87 / 100 * v3S0 n p)
    (hs2 : (cap n p : ℝ) < 17 / 10 * s) (hB : B ≤ 9 / 10 * n) :
    ∑ h ∈ profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) w (v₁ - w) (v₂ - w) n s B t₁,
        (∏ x, yw s q' t₁ t₂ b₁ b₂ x (h x)) * Real.exp (th p) ^ (∑ x, h x) * dn w v₁ v₂ h
      ≤ Real.exp (Real.exp (1 / 1000 * v3L n)) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hsb := S.s0_big
  have hs0 : 0 < s := by linarith
  have hs3 : 3 < s := by linarith
  obtain ⟨hw1, hw2⟩ := S.inv_w D.wlo
  set 𝓗 := profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) w (v₁ - w) (v₂ - w) n s B t₁ with h𝓗
  set 𝒰 := Fintype.piFinset fun _ : Cell l₁ l₂ μ₁ μ₂ => Finset.range (n + 1) with h𝒰
  set 𝓛 := pairsLists l₂ s B t₁ with h𝓛
  have hu0 := fun x j => S.uw_nonneg (t₁ := t₁) (t₂ := t₂) (b₁ := b₁) (b₂ := b₂) hw2 hq0 s x j
  have hLw0 : ∀ g, 0 ≤ Lw p q' s w t₁ t₂ b₁ b₂ g := fun g =>
    div_nonneg (Finset.prod_nonneg fun x _ => mul_nonneg (yw_nonneg hq0 _ _ _ _ _ _) (by positivity))
      (Nat.cast_nonneg _)
  have hmaps : ∀ h ∈ 𝓗, (shp s h, gxp s h) ∈ 𝒰 ×ˢ 𝓛 := by
    intro h hh
    have P := (Finset.mem_filter.mp hh).2
    have hgle : ∀ x, gxp s h x ≤ h (Sum.inl x) := fun x => by unfold gxp; split_ifs <;> omega
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun x => Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => Finset.mem_range.mpr ?_, fun x hx => ?_,
        fun c => ?_, P.mass⟩⟩
    · have := P.le x; dsimp only; unfold shp; split_ifs <;> omega
    · have h1 : h (Sum.inl (x.1, x.2)) ≤ ∑ d, h (Sum.inl (x.1, d)) :=
        Finset.single_le_sum (f := fun d => h (Sum.inl (x.1, d))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      exact Nat.lt_succ_of_le ((hgle x).trans (h1.trans (P.row x.1)))
    · dsimp only at hx ⊢; unfold gxp at hx ⊢
      split_ifs at hx ⊢ with h1
      · exact h1
      · exact absurd rfl hx
    · exact (Finset.sum_le_sum fun d _ => hgle (c, d)).trans (P.row c)
  have hinj : Set.InjOn (fun h : Cell l₁ l₂ μ₁ μ₂ → ℕ => (shp s h, gxp s h)) (𝓗 : Set _) := by
    intro h _ h' _ heq
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp heq
    simp only at e1 e2
    funext x
    rcases x with x | x
    · rw [shp_add s h x, shp_add s h' x, e1, e2]
    · rw [← shp_inr s h x, ← shp_inr s h' x, e1]
  have hU : ∑ σ ∈ 𝒰, ∏ x, uw n p q' s w t₁ t₂ b₁ b₂ x (σ x) ≤ Real.exp (Real.exp (1 / 2000 * v3L n) + 1) := by
    refine (prof_prod_le (n := n) (S := 𝒰) subset_rfl hu0 (fun x => ?_) (fun x => ?_)).trans
      (Real.exp_le_exp.mpr (S.uw_sum D hs'))
    · unfold uw bigC
      rw [ite_eq_right fun h => by have := h.2; push_cast at this; linarith, yw_zero hs0]; simp
    · unfold uw; rw [yw_one (by linarith)]; simp
  have hstep : ∑ h ∈ 𝓗, (∏ x, yw s q' t₁ t₂ b₁ b₂ x (h x)) * Real.exp (th p) ^ (∑ x, h x) * dn w v₁ v₂ h
      ≤ (∑ σ ∈ 𝒰, ∏ x, uw n p q' s w t₁ t₂ b₁ b₂ x (σ x)) * ∑ g ∈ 𝓛, Lw p q' s w t₁ t₂ b₁ b₂ g := by
    refine (Finset.sum_le_sum fun h hh => S.split_term hw1 D.w₁ D.w₂ hq0 hs0 hB hh).trans ?_
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_image (f := fun y : (Cell l₁ l₂ μ₁ μ₂ → ℕ) × (Fin l₁ × Fin l₂ → ℕ) =>
      (∏ x, uw n p q' s w t₁ t₂ b₁ b₂ x (y.1 x)) * Lw p q' s w t₁ t₂ b₁ b₂ y.2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
      mul_nonneg (Finset.prod_nonneg fun x _ => hu0 _ _) (hLw0 _)
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    exact hmaps h hh
  refine hstep.trans ?_
  calc _ ≤ Real.exp (Real.exp (1 / 2000 * v3L n) + 1) * 4 :=
        mul_le_mul hU (S.list_sum D hM hlk hs hs2 hB) (Finset.sum_nonneg fun g _ => hLw0 g) (Real.exp_pos _).le
    _ ≤ Real.exp (Real.exp (1 / 2000 * v3L n) + 1) * Real.exp 2 := by
        gcongr
        have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        have h2 := Real.exp_one_gt_d9
        rw [h1]; nlinarith
    _ = Real.exp (Real.exp (1 / 2000 * v3L n) + 1 + 2) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h3 := S.const_le (c := 4) (x := 1 / 2000) (by norm_num) (by norm_num)
        have h4 : Real.exp (1 / 1000 * v3L n) = Real.exp (1 / 2000 * v3L n) * Real.exp (1 / 2000 * v3L n) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h4]; nlinarith

end SZ

end ChiGnpE2E.Corr
