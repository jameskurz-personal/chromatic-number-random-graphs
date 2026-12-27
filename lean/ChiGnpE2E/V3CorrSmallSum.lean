module

public import ChiGnpE2E.V3CorrSmall
import Mathlib.Tactic

/-!
# The Small Specifications (`V3CorrSmallSum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`small_spec`: the sum over specifications of total mass at most `n^{0.1}` is at most `1 + n^{-0.2}` times
the exponential of the intensities `IC` of the marked pairs, (172) of Paper 13 v4.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k l₁ l₂ : ℕ} {p q' : ℝ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]

/-- Falling factorials of a profile. -/
noncomputable def dn (w v₁ v₂ : ℕ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : ℝ :=
  (w.descFactorial (oS h) : ℝ)
    / ((v₁.descFactorial (oS h + mS₁ h) : ℝ) * (v₂.descFactorial (oS h + mS₂ h) : ℝ))

/-- The intensities of the marked pairs. -/
noncomputable def IC (q' : ℝ) (w v₁ v₂ : ℕ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ)
    (b₂ : μ₁ → ℕ) : ℝ :=
  (Real.exp q' - 1) * (2 * (∑ c, ((t₁ c).choose 2 : ℝ)) * (∑ c, ((t₂ c).choose 2 : ℝ))
      * ((w : ℝ) / (v₁ * v₂)) ^ 2
    + (2 * (∑ c, ((t₁ c).choose 2 : ℝ)) * (∑ c, ((b₁ c).choose 2 : ℝ)) * ((v₁ : ℝ)⁻¹) ^ 2
      + 2 * (∑ c, ((t₂ c).choose 2 : ℝ)) * (∑ c, ((b₂ c).choose 2 : ℝ)) * ((v₂ : ℝ)⁻¹) ^ 2))

/-- Sums of products over profiles. -/
theorem prof_prod_le {κ : Type} [Fintype κ] [DecidableEq κ] {S : Finset (κ → ℕ)}
    (hS : S ⊆ Fintype.piFinset fun _ => Finset.range (n + 1)) {Y : κ → ℕ → ℝ} (hY : ∀ x h, 0 ≤ Y x h)
    (h0 : ∀ x, Y x 0 = 1) (h1 : ∀ x, Y x 1 = 0) :
    ∑ h ∈ S, ∏ x, Y x (h x) ≤ Real.exp (∑ x, ∑ j ∈ Finset.Icc 2 n, Y x j) := by
  calc _ ≤ ∑ h ∈ Fintype.piFinset fun _ : κ => Finset.range (n + 1), ∏ x, Y x (h x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun h _ _ => Finset.prod_nonneg fun x _ => hY _ _
    _ = ∏ x, ∑ j ∈ Finset.range (n + 1), Y x j := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ x, Real.exp (∑ j ∈ Finset.Icc 2 n, Y x j) := by
        refine Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun j _ => hY _ _) fun x _ => ?_
        have h2 : ∑ j ∈ Finset.range (n + 1), Y x j ≤ 1 + ∑ j ∈ Finset.Icc 2 n, Y x j := by
          have hsub : Finset.range (n + 1) ⊆ insert 0 (insert 1 (Finset.Icc 2 n)) := fun j hj => by
            have := Finset.mem_range.mp hj
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hY _ _).trans ?_
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0, h1, zero_add]
        exact h2.trans (by linarith [Real.add_one_le_exp (∑ j ∈ Finset.Icc 2 n, Y x j)])
    _ = _ := (Real.exp_sum _ _).symm

theorem rh_prod (ρ ρ₁ ρ₂ : ℝ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) :
    ∏ x, rh ρ ρ₁ ρ₂ x ^ h x = ρ ^ oS h * (ρ₁ ^ mS₁ h * ρ₂ ^ mS₂ h) := by
  rw [prod_cell]
  simp only [rh, Finset.prod_pow_eq_pow_sum]
  rfl

theorem desc_two (t : ℕ) : (t.descFactorial 2 : ℝ) = 2 * (t.choose 2 : ℝ) := by
  have := Nat.descFactorial_eq_factorial_mul_choose t 2
  rw [this]; push_cast; norm_num

theorem sum_pr {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    ∑ x : α × β, f x.1 * g x.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The marked pairs give exactly the intensities. -/
theorem pair_terms {s : ℝ} (hs : 3 < s) (w v₁ v₂ : ℕ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ)
    (b₂ : μ₁ → ℕ) : ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x 2
      * rh ((w : ℝ) / (v₁ * v₂)) ((v₁ : ℝ)⁻¹) ((v₂ : ℝ)⁻¹) x ^ 2 = IC q' w v₁ v₂ t₁ t₂ b₁ b₂ := by
  simp_rw [yw_two hs]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  unfold IC
  simp only [fc, nc, rh, desc_two]
  have e1 := sum_pr (fun c => ((t₁ c).choose 2 : ℝ)) fun c => ((t₂ c).choose 2 : ℝ)
  have e2 := sum_pr (fun c => ((t₁ c).choose 2 : ℝ)) fun c => ((b₁ c).choose 2 : ℝ)
  have e3 := sum_pr (fun c => ((b₂ c).choose 2 : ℝ)) fun c => ((t₂ c).choose 2 : ℝ)
  have g1 : ∀ x : Fin l₁ × Fin l₂, (Real.exp q' - 1) * (2 * ((t₁ x.1).choose 2 : ℝ) * (2 * ((t₂ x.2).choose 2 : ℝ)))
      * ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ * ((w : ℝ) / (v₁ * v₂)) ^ 2
      = (Real.exp q' - 1) * 2 * ((w : ℝ) / (v₁ * v₂)) ^ 2 * (((t₁ x.1).choose 2 : ℝ) * ((t₂ x.2).choose 2 : ℝ)) :=
    fun x => by push_cast [Nat.factorial]; ring
  have g2 : ∀ x : Fin l₁ × μ₂, (Real.exp q' - 1) * (2 * ((t₁ x.1).choose 2 : ℝ)) * ((b₁ x.2).choose 2 : ℝ)
      * ((v₁ : ℝ)⁻¹) ^ 2 = (Real.exp q' - 1) * 2 * ((v₁ : ℝ)⁻¹) ^ 2
        * (((t₁ x.1).choose 2 : ℝ) * ((b₁ x.2).choose 2 : ℝ)) := fun x => by ring
  have g3 : ∀ x : μ₁ × Fin l₂, (Real.exp q' - 1) * (2 * ((t₂ x.2).choose 2 : ℝ)) * ((b₂ x.1).choose 2 : ℝ)
      * ((v₂ : ℝ)⁻¹) ^ 2 = (Real.exp q' - 1) * 2 * ((v₂ : ℝ)⁻¹) ^ 2
        * (((b₂ x.1).choose 2 : ℝ) * ((t₂ x.2).choose 2 : ℝ)) := fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => g1 x, Finset.sum_congr rfl fun x _ => g2 x,
    Finset.sum_congr rfl fun x _ => g3 x, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, e3]
  ring

namespace SZ

variable {w v₁ v₂ : ℕ} {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {b₁ : μ₂ → ℕ} {b₂ : μ₁ → ℕ}

/-- Marked sets of size at least `3`, with rates `1/n` up to a factor `e^{x L}` per cell. -/
theorem tail_cells (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (s : ℝ)
    {r : Cell l₁ l₂ μ₁ μ₂ → ℝ}
    (h1 : ∀ x, ∀ j ≤ v3ACut n p, (r x * n) ^ j ≤ Real.exp (4 / 100 * v3L n)) :
    ∑ x : Cell l₁ l₂ μ₁ μ₂, ∑ j ∈ Finset.Icc 3 n, yw s q' t₁ t₂ b₁ b₂ x j * r x ^ j
      ≤ Real.exp (-(3 / 10) * v3L n) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hn := S.n_pos
  have hL := S.L_pos
  have hcapa : cap n p ≤ v3ACut n p := Nat.sub_le _ _
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.Icc 3 n, ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x j * r x ^ j
      ≤ if j ≤ cap n p then 3 * Real.exp (-(32 / 100) * v3L n) else 0 := by
    intro j hj
    split_ifs with hjc
    · have hja := hjc.trans hcapa
      have hnj : (0 : ℝ) < (n : ℝ) ^ j := by positivity
      calc _ ≤ ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x j * (Real.exp (4 / 100 * v3L n) / (n : ℝ) ^ j) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (yw_nonneg hq0 _ _ _ _ _ _)
            rw [le_div_iff₀ hnj, ← mul_pow]; exact h1 x j hja
        _ = (∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x j) * (Real.exp (4 / 100 * v3L n) / (n : ℝ) ^ j) := by
            rw [Finset.sum_mul]
        _ ≤ (3 * (Real.exp (cellE n p q' j) * (n : ℝ) ^ j)) * (Real.exp (4 / 100 * v3L n) / (n : ℝ) ^ j) := by
            gcongr; exact S.cells_le D s hja
        _ = 3 * (Real.exp (cellE n p q' j) * Real.exp (4 / 100 * v3L n)) := by field_simp
        _ ≤ 3 * (Real.exp (-(36 / 100) * v3L n) * Real.exp (4 / 100 * v3L n)) := by
            gcongr; exact S.cell_any D.hq (Finset.mem_Icc.mp hj).1 hjc
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
      unfold yw; rw [fc_big D.t₁ D.t₂ x (not_le.mp hjc)]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.Icc 3 n).filter fun j => j ≤ cap n p).card : ℝ) ≤ v3ACut n p := by
    have : ((Finset.Icc 3 n).filter fun j => j ≤ cap n p).card ≤ (Finset.Icc 1 (cap n p)).card :=
      Finset.card_le_card fun j hj => by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h2).1; omega, h3⟩
    rw [Nat.card_Icc] at this
    exact_mod_cast this.trans (by omega)
  have ha := S.apow (i := 1) (by norm_num)
  rw [pow_one] at ha
  calc _ ≤ Real.exp (v3L n / 10 ^ 20) * (Real.exp (1 / 100 * v3L n) * Real.exp (-(32 / 100) * v3L n)) := by
        refine mul_le_mul (hc.trans ha) ?_ (by positivity) (Real.exp_pos _).le
        gcongr; exact S.const_le (by norm_num) (by norm_num)
    _ = Real.exp (v3L n / 10 ^ 20 + (1 / 100 * v3L n + -(32 / 100) * v3L n)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- All rates of the pair are at most `1 / w`. -/
theorem rates (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (x : Cell l₁ l₂ μ₁ μ₂) :
    0 < (w : ℝ) ∧ 0 ≤ rh ((w : ℝ) / (v₁ * v₂)) ((v₁ : ℝ)⁻¹) ((v₂ : ℝ)⁻¹) x ∧
      rh ((w : ℝ) / (v₁ * v₂)) ((v₁ : ℝ)⁻¹) ((v₂ : ℝ)⁻¹) x ≤ (w : ℝ)⁻¹ := by
  have hn := S.n_pos
  have hw : (0 : ℝ) < w := by have := (S.inv_w D.wlo).1; linarith
  have h1 : (w : ℝ) ≤ v₁ := by exact_mod_cast D.w₁
  have h2 : (w : ℝ) ≤ v₂ := by exact_mod_cast D.w₂
  have hv1 : (0 : ℝ) < v₁ := hw.trans_le h1
  have hv2 : (0 : ℝ) < v₂ := hw.trans_le h2
  refine ⟨hw, ?_, ?_⟩
  · rcases x with x | x | x <;> simp only [rh] <;> positivity
  · rcases x with x | x | x <;> simp only [rh]
    · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hw]
      exact mul_le_mul h1 h2 hw.le hv1.le
    · exact inv_anti₀ hw h1
    · exact inv_anti₀ hw h2

/-- **The small specifications.** -/
theorem small_spec (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) {s B : ℝ} (hs : 3 < s) (J₁ J₂ : ℕ) :
    ∑ h ∈ (profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) w J₁ J₂ n s B t₁).filter
        (fun h => ((∑ x, h x : ℕ) : ℝ) ≤ Real.exp (1 / 10 * v3L n)),
        (∏ x, yw s q' t₁ t₂ b₁ b₂ x (h x)) * dn w v₁ v₂ h
      ≤ (1 + Real.exp (-(2 / 10) * v3L n)) * Real.exp (IC q' w v₁ v₂ t₁ t₂ b₁ b₂) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hn := S.n_pos
  have hL := S.L_pos
  obtain ⟨hw1, hw2⟩ := S.inv_w D.wlo
  have hw : (0 : ℝ) < w := by linarith
  have h1 : (w : ℝ) ≤ v₁ := by exact_mod_cast D.w₁
  have h2 : (w : ℝ) ≤ v₂ := by exact_mod_cast D.w₂
  have hv1 : (0 : ℝ) < v₁ := hw.trans_le h1
  have hv2 : (0 : ℝ) < v₂ := hw.trans_le h2
  set r : Cell l₁ l₂ μ₁ μ₂ → ℝ := rh ((w : ℝ) / (v₁ * v₂)) ((v₁ : ℝ)⁻¹) ((v₂ : ℝ)⁻¹) with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => (S.rates D x).2.1
  set m := Real.exp (1 / 10 * v3L n) with hm
  set ε := Real.exp (-(3 / 10) * v3L n) with hε
  have hm1 : 2 * m ≤ w := by
    have : 100 * m ≤ n := by
      calc 100 * m ≤ Real.exp (1 / 10 * v3L n) * m := by
            gcongr; exact S.const_le (by norm_num) (by norm_num)
        _ = Real.exp (1 / 10 * v3L n + 1 / 10 * v3L n) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (v3L n) := Real.exp_le_exp.mpr (by linarith)
        _ = n := S.exp_L
    linarith
  have hm2 : 2 * m ^ 2 / w ≤ ε := by
    rw [div_le_iff₀ hw]
    have : 4 * m ^ 2 ≤ ε * n := by
      calc 4 * m ^ 2 ≤ Real.exp (1 / 10 * v3L n) * Real.exp ((2 : ℕ) * (1 / 10 * v3L n)) := by
            rw [Real.exp_natCast_mul]; gcongr; exact S.const_le (by norm_num) (by norm_num)
        _ = Real.exp (1 / 10 * v3L n + (2 : ℕ) * (1 / 10 * v3L n)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(3 / 10) * v3L n + v3L n) := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = ε * n := by rw [Real.exp_add, S.exp_L]
    have : ε * (n / 2) ≤ ε * w := by gcongr; linarith
    linarith
  -- falling factorials against powers
  have hdf : ∀ v J : ℕ, (w : ℝ) ≤ v → (J : ℝ) ≤ m → (v : ℝ) ^ J * Real.exp (-ε) ≤ (v.descFactorial J : ℝ) := by
    intro v J hv hJ
    have h3 : 2 * J ≤ v := by
      have : (2 : ℝ) * J ≤ v := by linarith
      exact_mod_cast this
    refine le_trans ?_ (descFactorial_ge_pow_mul_exp_neg_sq h3)
    gcongr
    have hv0 : (0 : ℝ) < v := hw.trans_le hv
    have : 2 * (J : ℝ) ^ 2 / v ≤ 2 * m ^ 2 / w := by gcongr
    have e : -2 * (J : ℝ) ^ 2 / v = -(2 * (J : ℝ) ^ 2 / v) := by ring
    rw [e]; linarith
  have hdn : ∀ h ∈ (profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) w J₁ J₂ n s B t₁).filter
        (fun h => ((∑ x, h x : ℕ) : ℝ) ≤ m), dn w v₁ v₂ h ≤ Real.exp (2 * ε) * ∏ x, r x ^ h x := by
    intro h hh
    have hmass := (Finset.mem_filter.mp hh).2
    rw [sum_cell] at hmass
    have c1 : ((oS h + mS₁ h : ℕ) : ℝ) ≤ m := le_trans (by exact_mod_cast (by omega)) hmass
    have c2 : ((oS h + mS₂ h : ℕ) : ℝ) ≤ m := le_trans (by exact_mod_cast (by omega)) hmass
    have d1 := hdf v₁ _ h1 c1
    have d2 := hdf v₂ _ h2 c2
    have d3 : (w.descFactorial (oS h) : ℝ) ≤ (w : ℝ) ^ oS h := by exact_mod_cast Nat.descFactorial_le_pow _ _
    rw [hr, rh_prod]
    unfold dn
    have p1 : 0 < (v₁ : ℝ) ^ (oS h + mS₁ h) * Real.exp (-ε) := by positivity
    have p2 : 0 < (v₂ : ℝ) ^ (oS h + mS₂ h) * Real.exp (-ε) := by positivity
    calc _ ≤ (w : ℝ) ^ oS h / (((v₁ : ℝ) ^ (oS h + mS₁ h) * Real.exp (-ε))
            * ((v₂ : ℝ) ^ (oS h + mS₂ h) * Real.exp (-ε))) := by gcongr
      _ = _ := by
          have e1 : Real.exp (2 * ε) = (Real.exp (-ε) * Real.exp (-ε))⁻¹ := by
            rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
          rw [e1, div_pow, mul_pow, inv_pow, inv_pow, pow_add, pow_add]
          have := (Real.exp_pos (-ε)).ne'
          field_simp
  set Y : Cell l₁ l₂ μ₁ μ₂ → ℕ → ℝ := fun x j => yw s q' t₁ t₂ b₁ b₂ x j * r x ^ j with hY
  have hY0 : ∀ x j, 0 ≤ Y x j := fun x j => mul_nonneg (yw_nonneg hq0 _ _ _ _ _ _) (pow_nonneg (hr0 x) j)
  have step1 : ∑ h ∈ (profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) w J₁ J₂ n s B t₁).filter
        (fun h => ((∑ x, h x : ℕ) : ℝ) ≤ m), (∏ x, yw s q' t₁ t₂ b₁ b₂ x (h x)) * dn w v₁ v₂ h
      ≤ Real.exp (2 * ε) * ∑ h ∈ (profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) w J₁ J₂ n s B t₁).filter
        (fun h => ((∑ x, h x : ℕ) : ℝ) ≤ m), ∏ x, Y x (h x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have := mul_le_mul_of_nonneg_left (hdn h hh)
      (Finset.prod_nonneg fun x (_ : x ∈ Finset.univ) => yw_nonneg (s := s) hq0 t₁ t₂ b₁ b₂ x (h x))
    refine this.trans (le_of_eq ?_)
    simp only [hY, Finset.prod_mul_distrib]; ring
  have step2 := prof_prod_le (n := n) (Y := Y) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _) :
    (profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) w J₁ J₂ n s B t₁).filter
        (fun h => ((∑ x, h x : ℕ) : ℝ) ≤ m) ⊆ _) hY0
    (fun x => by simp only [hY]; rw [yw_zero (by linarith)]; simp)
    (fun x => by simp only [hY]; rw [yw_one (by linarith)]; simp)
  have step3 : ∑ x, ∑ j ∈ Finset.Icc 2 n, Y x j ≤ IC q' w v₁ v₂ t₁ t₂ b₁ b₂ + ε := by
    have hsplit : ∀ x, ∑ j ∈ Finset.Icc 2 n, Y x j = Y x 2 + ∑ j ∈ Finset.Icc 3 n, Y x j := fun x => by
      have : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
        have := S.n_ge
        have h2n : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    refine add_le_add (le_of_eq (pair_terms hs w v₁ v₂ t₁ t₂ b₁ b₂)) (S.tail_cells D s fun x j hj => ?_)
    have hr1 : r x * n ≤ 1 + 3 / 1000 / v3H p :=
      (mul_le_mul_of_nonneg_right (S.rates D x).2.2 hn.le).trans hw2
    exact (S.rate_pow (hr0 x) hr1 hj).trans (Real.exp_le_exp.mpr (by linarith))
  have hε3 : Real.exp (3 * ε) ≤ 1 + Real.exp (-(2 / 10) * v3L n) := by
    have e1 : 6 * ε ≤ Real.exp (-(2 / 10) * v3L n) := by
      calc 6 * ε ≤ Real.exp (1 / 10 * v3L n) * ε := by
            gcongr; exact S.const_le (by norm_num) (by norm_num)
        _ = _ := by rw [hε, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(2 / 10) * v3L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have e0 : 0 < ε := Real.exp_pos _
    have e3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 3 * ε) (by rw [abs_of_pos (by linarith)]; linarith))).2
    nlinarith
  calc _ ≤ Real.exp (2 * ε) * Real.exp (IC q' w v₁ v₂ t₁ t₂ b₁ b₂ + ε) := by
        refine step1.trans (mul_le_mul_of_nonneg_left (step2.trans (Real.exp_le_exp.mpr step3)) (Real.exp_pos _).le)
    _ = Real.exp (3 * ε) * Real.exp (IC q' w v₁ v₂ t₁ t₂ b₁ b₂) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr

end SZ

end ChiGnpE2E.Corr
