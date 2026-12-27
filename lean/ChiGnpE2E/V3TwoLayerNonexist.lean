module

public import ChiGnpE2E.V3TwoLayerTilt
import Mathlib.Tactic

/-!
# Nonexistence Below the Centre at a Frozen Reference Density (`V3TwoLayerNonexist`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For `G ~ G(n, p')` with `|p' - p| ≤ 2 (log L) √(p / N)` and all weights computed at `p`, this file
proves `P_{p'}(χ(G) ≤ k) ≤ P_p(log ℜ_k ≥ J₀ - 2h) + O(1 / log L)` with `h = D / √H`
(Step 2 of Section 12.6 of Paper 13 v3, valid over the whole range of Section 12). The exact
inequality `E[Z_k / ℜ_k] ≤ 1` is applied at the tilted density `p₁` with the weights of `p₁`; the
passage back to the weights of `p` is the deterministic estimate `v3SInt_shift`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Event decomposition -/

/-- If `χ(G) ≤ k`, then `ℜ_k` is large, or `Z_k ≥ 1`, or there is an independent `(a + 1)`-set, or
there are `k!` proper colorings with more than `m_cap` large classes. -/
theorem v3_event_decomposition {n k a m_cap : ℕ} {q η : ℝ} (hkn : k ≤ n)
    (ha3 : 3 ≤ a) (G : SimpleGraph (Fin n)) (hchi : G.chromaticNumber ≤ (k : ℕ∞)) :
    (η ≤ v3Rk n k a m_cap q G) ∨
    (1 ≤ v3ZkTrunc n k a m_cap G ∧ v3Rk n k a m_cap q G < η) ∨
    (1 ≤ indepSetCount G (a + 1)) ∨
    ((k.factorial : ℝ) ≤ (coloringSubsetCount ((boundedColorings n k a).filter fun σ =>
      m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card).card)
        G : ℝ)) := by
  let ManyLarge : Finset (Fin n → Fin k) :=
    (boundedColorings n k a).filter fun σ =>
      m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card).card
  change _ ∨ _ ∨ _ ∨ ((k.factorial : ℝ) ≤ (coloringSubsetCount ManyLarge G : ℝ))
  by_cases hR : η ≤ v3Rk n k a m_cap q G
  · exact Or.inl hR
  · push Not at hR
    by_cases hI : 1 ≤ indepSetCount G (a + 1)
    · exact Or.inr (Or.inr (Or.inl hI))
    · push Not at hI
      have hno_a1 : ∀ S : Finset (Fin n), S.card = a + 1 → ¬ isIndepSet G S := by
        intro S hSc hS
        have hpos : 0 < indepSetCount G (a + 1) := by
          unfold indepSetCount
          exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, hS⟩⟩
        omega
      have hcol : G.Colorable k := (chromaticNumber_le_iff_colorable_bridge G).mp hchi
      rcases hcol with ⟨C⟩
      have hbdd : ∀ c : Fin k, (colorClassFinset (fun v => C v) c).card ≤ a := by
        intro c
        by_contra hgt; push Not at hgt
        rcases Finset.exists_subset_card_eq hgt with ⟨S, hSc, hcardS⟩
        apply hno_a1 S hcardS
        intro u hu v hv hadj
        have h1 : C u = c := (Finset.mem_filter.mp (hSc hu)).2
        have h2 : C v = c := (Finset.mem_filter.mp (hSc hv)).2
        exact C.valid hadj (h1.trans h2.symm)
      obtain ⟨τ, hprop, hsurj, hτ_bdd⟩ :=
        exists_surjective_properMap_of_bounded hkn (by omega : 1 ≤ a) (fun v => C v)
          (fun _ _ hadj => C.valid hadj) hbdd
      -- Permuting colors of `τ` gives `k!` distinct proper `k`-colorings with the same class-size multiset!
      let permMap : Equiv.Perm (Fin k) → (Fin n → Fin k) := fun π v => π (τ v)
      have hperm_inj : Function.Injective permMap := by
        intro π₁ π₂ heq
        apply Equiv.ext; intro c
        rcases hsurj c with ⟨v, rfl⟩
        exact congrFun heq v
      have hperm_class : ∀ π : Equiv.Perm (Fin k), ∀ c : Fin k,
          colorClassFinset (permMap π) c = colorClassFinset τ (π.symm c) := by
        intro π c; ext v
        simp only [colorClassFinset, permMap, Finset.mem_filter, Finset.mem_univ, true_and]
        exact π.eq_symm_apply.symm
      have hperm_prop : ∀ π : Equiv.Perm (Fin k), isProperMap G (permMap π) := by
        intro π u v hadj hEq
        exact hprop u v hadj (π.injective hEq)
      have hperm_large : ∀ π : Equiv.Perm (Fin k),
          (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset (permMap π) c).card).card
            = (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset τ c).card).card := by
        intro π
        refine Finset.card_bij (fun c _ => π.symm c) ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter, hperm_class] at hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
        · intro c₁ _ c₂ _ h; exact π.symm.injective h
        · intro c hc
          refine ⟨π c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          rw [hperm_class, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp hc).2
      by_cases hmany : m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset τ c).card).card
      · right; right; right
        have hsub_many : Finset.univ.image permMap ⊆ ManyLarge.filter (isProperMap G) := by
          intro σ hσ
          rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, ?_⟩, hperm_prop π⟩
          · rw [hperm_class]; exact hτ_bdd _
          · rw [hperm_large]; exact hmany
        have hcard := Finset.card_le_card hsub_many
        rw [Finset.card_image_of_injective _ hperm_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
        exact_mod_cast hcard
      · push Not at hmany
        right; left
        refine ⟨?_, hR⟩
        unfold v3ZkTrunc
        rw [one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos k))]
        have hsub_tr : Finset.univ.image permMap ⊆ (truncatedLargeColorings n k a m_cap).filter (isProperMap G) := by
          intro σ hσ
          rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_, ?_⟩, hperm_prop π⟩
          · rw [hperm_class]
            refine ⟨?_, hτ_bdd _⟩
            rcases hsurj (π.symm c) with ⟨v, hv⟩
            exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
          · rw [hperm_large]; exact hmany
        have hcard := Finset.card_le_card hsub_tr
        rw [Finset.card_image_of_injective _ hperm_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
        exact_mod_cast hcard

/-! ### Part 2: Changing the weight parameter -/

/-- Effect of a small change of `q` on `S(v, l)`. -/
theorem v3SInt_shift {A v l : ℕ} {q δ : ℝ} (hA : 1 ≤ A) (hv : 1 ≤ v) (hl : 1 ≤ l)
    (hs : (v : ℝ) / (l : ℝ) < (A : ℝ)) (hδ : |δ| * (A : ℝ) ^ 2 ≤ 1) :
    ∃ M : ℝ, (v : ℝ) * ((v : ℝ) / (l : ℝ) - 1) / 2 ≤ M ∧ M ≤ (v : ℝ) * ((A : ℝ) - 1) / 2 ∧
      v3SInt A (q + δ) v l ≤ v3SInt A q v l - δ * M + (l : ℝ) * (δ ^ 2 * (A : ℝ) ^ 4) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hs_pos : 0 < (v : ℝ) / (l : ℝ) := div_pos hv_pos hl_pos
  obtain ⟨hν, hmean⟩ := v3SaddleNu_spec hA q hs_pos hs
  obtain ⟨hν1, hmean1⟩ := v3SaddleNu_spec hA (q + δ) hs_pos hs
  set s := (v : ℝ) / (l : ℝ) with hsdef
  set ν := v3SaddleNu A q s with hνdef
  set ν1 := v3SaddleNu A (q + δ) s with hν1def
  have hvls : (l : ℝ) * s = (v : ℝ) := by rw [hsdef]; field_simp
  set w := tiltedPMF A ν q with hw
  have hZ : 0 < tiltedZ A ν q := tiltedZ_pos A hν q
  have hZ1 : 0 < tiltedZ A ν (q + δ) := tiltedZ_pos A hν (q + δ)
  have hw_nn : ∀ i, 0 ≤ w i := by
    intro i
    rw [hw]; unfold tiltedPMF
    split_ifs
    · refine div_nonneg ?_ hZ.le
      unfold tiltedWeight; positivity
    · exact le_rfl
  have hw_sum : ∑ i ∈ Finset.range (A + 1), w i = 1 := tiltedPMF_sum_eq_one A hν q
  have hw_mean : ∑ i ∈ Finset.range (A + 1), (i : ℝ) * w i = s := hmean
  set B : ℕ → ℝ := fun i => ((i.choose 2 : ℕ) : ℝ) with hB
  have hBeq : ∀ i : ℕ, B i = (i : ℝ) * ((i : ℝ) - 1) / 2 := fun i => Nat.cast_choose_two ℝ i
  refine ⟨(l : ℝ) * ∑ i ∈ Finset.range (A + 1), B i * w i, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ ∑ i ∈ Finset.range (A + 1), ((i : ℝ) - s) ^ 2 * w i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hw_nn i)
    have h2 : ∑ i ∈ Finset.range (A + 1), ((i : ℝ) - s) ^ 2 * w i
        = 2 * (∑ i ∈ Finset.range (A + 1), B i * w i)
          + (1 - 2 * s) * (∑ i ∈ Finset.range (A + 1), (i : ℝ) * w i)
          + s ^ 2 * ∑ i ∈ Finset.range (A + 1), w i := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hBeq]; ring
    rw [h2, hw_mean, hw_sum] at h1
    have h3 : s * (s - 1) / 2 ≤ ∑ i ∈ Finset.range (A + 1), B i * w i := by linarith only [h1]
    have h4 := mul_le_mul_of_nonneg_left h3 hl_pos.le
    calc (v : ℝ) * (s - 1) / 2 = (l : ℝ) * (s * (s - 1) / 2) := by rw [← hvls]; ring
      _ ≤ _ := h4
  · have h1 : ∑ i ∈ Finset.range (A + 1), B i * w i
        ≤ ((A : ℝ) - 1) / 2 * ∑ i ∈ Finset.range (A + 1), (i : ℝ) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiA : (i : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2 : 0 ≤ (i : ℝ) * w i := mul_nonneg (Nat.cast_nonneg _) (hw_nn i)
      have h3 := mul_le_mul_of_nonneg_right (show (i : ℝ) - 1 ≤ (A : ℝ) - 1 by
        linarith only [hiA]) h2
      rw [hBeq]; linarith only [h3]
    rw [hw_mean] at h1
    calc (l : ℝ) * ∑ i ∈ Finset.range (A + 1), B i * w i
        ≤ (l : ℝ) * (((A : ℝ) - 1) / 2 * s) := mul_le_mul_of_nonneg_left h1 hl_pos.le
      _ = (v : ℝ) * ((A : ℝ) - 1) / 2 := by rw [← hvls]; ring
  · have hleg := tilted_legendre_min hA (q + δ) hl_pos hν1 hν hmean1
    have hratio : tiltedZ A ν (q + δ) / tiltedZ A ν q
        = ∑ i ∈ Finset.range (A + 1), w i * Real.exp (-δ * B i) := by
      unfold tiltedZ at *
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiA : i ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hw]; unfold tiltedPMF tiltedZ
      rw [ite_eq_left hiA]
      have h1 : tiltedWeight ν (q + δ) i = tiltedWeight ν q i * Real.exp (-δ * B i) := by
        unfold tiltedWeight
        rw [mul_assoc, ← Real.exp_add]
        congr 2; rw [hB]; ring
      rw [h1]; ring
    have hBbd : ∀ i ∈ Finset.range (A + 1), 0 ≤ B i ∧ B i ≤ (A : ℝ) ^ 2 / 2 := by
      intro i hi
      have hiA : (i : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine ⟨Nat.cast_nonneg _, ?_⟩
      rw [hBeq]
      nlinarith only [hiA, Nat.cast_nonneg (α := ℝ) i]
    have hpt : ∀ i ∈ Finset.range (A + 1),
        w i * Real.exp (-δ * B i) ≤ w i + -δ * (B i * w i) + δ ^ 2 * (A : ℝ) ^ 4 * w i := by
      intro i hi
      obtain ⟨hB0, hB1⟩ := hBbd i hi
      have h1 : |-δ * B i| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg hB0]
        have h2 := mul_le_mul_of_nonneg_left hB1 (abs_nonneg δ)
        linarith only [h2, hδ, mul_nonneg (abs_nonneg δ) (sq_nonneg (A : ℝ))]
      have h2 := (abs_le.mp (abs_exp_sub_lin_le (u := -δ * B i) (abs_le.mp h1).2)).2
      have h3 : (-δ * B i) ^ 2 ≤ δ ^ 2 * (A : ℝ) ^ 4 / 4 := by
        have h4 : B i ^ 2 ≤ ((A : ℝ) ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hB0 hB1 2
        have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg δ)
        calc (-δ * B i) ^ 2 = δ ^ 2 * B i ^ 2 := by ring
          _ ≤ δ ^ 2 * ((A : ℝ) ^ 2 / 2) ^ 2 := h5
          _ = _ := by ring
      have h6 : 0 ≤ δ ^ 2 * (A : ℝ) ^ 4 := by positivity
      have h7 : Real.exp (-δ * B i) ≤ 1 + -δ * B i + δ ^ 2 * (A : ℝ) ^ 4 := by
        linarith only [h2, h3, h6]
      have h8 := mul_le_mul_of_nonneg_left h7 (hw_nn i)
      linarith only [h8]
    have hsum : tiltedZ A ν (q + δ) / tiltedZ A ν q
        ≤ 1 + -δ * (∑ i ∈ Finset.range (A + 1), B i * w i) + δ ^ 2 * (A : ℝ) ^ 4 := by
      rw [hratio]
      refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hw_sum, mul_one]
    have hlog : Real.log (tiltedZ A ν (q + δ)) - Real.log (tiltedZ A ν q)
        ≤ -δ * (∑ i ∈ Finset.range (A + 1), B i * w i) + δ ^ 2 * (A : ℝ) ^ 4 := by
      rw [← Real.log_div hZ1.ne' hZ.ne']
      linarith only [Real.log_le_sub_one_of_pos (div_pos hZ1 hZ), hsum]
    have h1 := mul_le_mul_of_nonneg_left hlog hl_pos.le
    have e1 : v3SInt A (q + δ) v l = Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ)
        + ((l : ℝ) * Real.log (tiltedZ A ν1 (q + δ)) - (v : ℝ) * Real.log ν1) := rfl
    have e2 : v3SInt A q v l = Real.log (v.factorial : ℝ) - Real.log (l.factorial : ℝ)
        + ((l : ℝ) * Real.log (tiltedZ A ν q) - (v : ℝ) * Real.log ν) := rfl
    rw [e1, e2]
    linarith only [hleg, h1]

/-- `J₀ ≤ 2 D`. -/
theorem v3J0_le_two_D {n : ℕ} {p : ℝ} (B : V3Base n p) : v3J0 n p ≤ 2 * v3D n p := by
  have S := B.sizes
  have h1p : 0 < 1 - p := by linarith only [B.hp1]
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hn := S.n_pos
  have hn4 : (4 : ℝ) ≤ (n : ℝ) :=
    (show (4 : ℝ) ≤ v3L n from le_trans (by norm_num) S.L_big).trans
      ((le_self_pow₀ hL1 (by norm_num)).trans S.n_ge)
  have hN : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; nlinarith only [hn4]
  have hz : p / (1 - p) ≤ 2 / v3H p := by
    have h4 : p ≤ 1 / v3H p := by rw [← S.q_eq]; exact v3q_ge_p (by linarith only [B.hp1])
    rw [div_le_iff₀ h1p]
    have h5 : 0 < 1 / v3H p := by positivity
    have h6 : 2 / v3H p = 2 * (1 / v3H p) := by ring
    rw [h6]; nlinarith only [h4, h5, B.hp1]
  unfold v3J0
  rw [S.D_eq, S.q_eq, div_le_iff₀ (by linarith only [hN, sq_pos_of_pos hn])]
  calc p / (1 - p) * ((n : ℝ) * v3S0 n p / 2) ^ 2
      ≤ 2 / v3H p * ((n : ℝ) * v3S0 n p / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    _ = 2 * (1 / v3H p * v3S0 n p ^ 2 / 2) * (2 * ((n : ℝ) ^ 2 / 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hN]) (by positivity)

/-- Facts on the tilted density `p₁`. -/
theorem v3_tilted_density {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p')
    {i : ℝ} (hi0 : 0 ≤ i) (hi2 : i ≤ 2) :
    0 < v3Lam p' (i * v3Theta n k p p') ∧ 0 < v3PT p' (i * v3Theta n k p p') ∧
    v3PT p' (i * v3Theta n k p p') < 1 ∧
    v3q (v3PT p' (i * v3Theta n k p p'))
      = v3q p' + Real.log (v3Lam p' (i * v3Theta n k p p')) ∧
    |v3q (v3PT p' (i * v3Theta n k p p')) - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ) := by
  have S := R.base.sizes
  have T := v3_tilt_facts R hf
  have X := v3_tilt_exp R hf
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small R.base
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hn := S.n_pos
  set x := i * v3Theta n k p p'
  have hx0 : 0 ≤ x := mul_nonneg hi0 T.θ_pos.le
  have hx1 : x ≤ 2 * v3Theta n k p p' := mul_le_mul_of_nonneg_right hi2 T.θ_pos.le
  have hr : 0 < 1 - p' := by linarith only [T.p'_le]
  have hlam : 0 < v3Lam p' x := by unfold v3Lam; have := T.p'_pos; positivity
  have h1mp : 1 - v3PT p' x = (1 - p') / v3Lam p' x := by
    unfold v3PT
    rw [eq_div_iff hlam.ne', sub_mul, div_mul_cancel₀ _ hlam.ne', one_mul]
    unfold v3Lam; ring
  have hq : v3q (v3PT p' x) = v3q p' + Real.log (v3Lam p' x) := by
    unfold v3q
    rw [h1mp, Real.log_div hr.ne' hlam.ne']; ring
  have hl := v3_log_lam T.p'_pos.le (by linarith only [T.p'_le]) hx0
    (hx1.trans X.θ_small)
  refine ⟨hlam, div_pos (mul_pos T.p'_pos (Real.exp_pos _)) hlam, ?_, hq, ?_⟩
  · linarith only [h1mp, div_pos hr hlam]
  · have h2 : |v3q p' - v3q p| ≤ v3L n / (n : ℝ) := by
      refine T.q_close.trans ?_
      have hsq : 1 ≤ Real.sqrt (v3H p) := Real.one_le_sqrt.mpr hH1
      rw [div_le_div_iff₀ (by positivity) hn]
      exact mul_le_mul (by linarith only [hlogL, hlog100])
        (le_mul_of_one_le_right hn.le hsq) hn.le S.L_pos.le
    have h3 : Real.log (v3Lam p' x) ≤ 40 * (v3L n) ^ 2 / (n : ℝ) := by
      have := T.θ_hi
      calc Real.log (v3Lam p' x) ≤ 2 * x := hl.2.2
        _ ≤ 4 * (10 * (v3L n) ^ 2 / (n : ℝ)) := by linarith only [hx1, this]
        _ = _ := by ring
    have h4 : v3L n / (n : ℝ) + 40 * (v3L n) ^ 2 / (n : ℝ) ≤ (v3L n) ^ 3 / (n : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hn.le
      nlinarith only [hL100, mul_le_mul_of_nonneg_right hL100 (sq_nonneg (v3L n))]
    have h5 := abs_le.mp h2
    rw [hq, abs_le]
    constructor <;> linarith only [h5.1, h5.2, h3, h4, hl.2.1,
      div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) (sq_nonneg (v3L n))) hn.le,
      show 0 ≤ (v3L n) ^ 3 / (n : ℝ) by have := S.L_pos; positivity]

/-- **Passage between the weights of `p₁` and of `p`:**
`ℜ_k` with the weights of `p₁` is at most `exp(-2 J₀ + h / 10) ℜ_k` with those of `p`. -/
theorem v3Rk_tilted_le {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p')
    (G : SimpleGraph (Fin n)) :
    v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q (v3PT p' (v3Theta n k p p'))) G
      ≤ Real.exp (-2 * v3J0 n p + v3Gap n p / 10)
        * v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G := by
  have B := R.base
  have S := B.sizes
  have T := v3_tilt_facts R hf
  have X := v3_tilt_exp R hf
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := v3_gap_facts B
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small B
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hn := S.n_pos
  have hdens := v3_tilted_density R hf (i := 1) zero_le_one (by norm_num)
  rw [one_mul] at hdens
  obtain ⟨-, -, -, hq1, hq1c⟩ := hdens
  set θ := v3Theta n k p p'
  set l1 := Real.log (v3Lam p' θ) with hl1def
  set δ := v3q (v3PT p' θ) - v3q p with hδ
  have hδeq : δ = (v3q p' - v3q p) + l1 := by rw [hδ, hq1]; ring
  have hl10 : 0 ≤ l1 := (v3_log_lam T.p'_pos.le (by linarith only [T.p'_le]) T.θ_pos.le
    (by linarith only [X.θ_small, T.θ_pos])).2.1
  set F := v3FE n k p with hF
  have hs0_pos : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) S.s0_lo
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) T.F_lo
  -- `|δ| · 3 n H` is negligible
  have hJD := v3J0_le_two_D B
  have hl1F : l1 * F ≤ 5 * v3D n p := by
    have h1 := (abs_le.mp X.force).2
    have hD0 : 0 ≤ v3D n p := le_trans (by positivity) S.D_lo
    linarith only [h1, hJD, hg2, hD0]
  have hnH : 3 * ((n : ℝ) * v3H p) * (v3L n) ≤ 7 * F := by
    have h1 : (n : ℝ) * ((197 / 100 : ℝ) * (v3H p * v3L n)) / 4 ≤ F :=
      (by have := mul_le_mul_of_nonneg_left S.s0_lo hn.le; linarith only [this] :
        (n : ℝ) * ((197 / 100 : ℝ) * (v3H p * v3L n)) / 4 ≤ (n : ℝ) * v3S0 n p / 4).trans T.F_lo
    have h2 : 0 ≤ (n : ℝ) * (v3H p * v3L n) := by positivity
    linarith only [h1, h2]
  have hδnH : |δ| * (3 * ((n : ℝ) * v3H p)) ≤ v3Gap n p / 50 := by
    have h1 : |δ| * F ≤ v3Gap n p / 100 + 5 * v3D n p := by
      have h2 : |δ| ≤ |v3q p' - v3q p| + l1 := by
        rw [hδeq]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hl10])
      have h3 := mul_le_mul_of_nonneg_right h2 hF_pos.le
      have h4 := X.frozen
      linarith only [h3, h4, hl1F]
    have h5 : |δ| * (3 * ((n : ℝ) * v3H p)) * v3L n ≤ 7 * (v3Gap n p / 100 + 5 * v3D n p) := by
      have h6 := mul_le_mul_of_nonneg_left hnH (abs_nonneg δ)
      linarith only [h6, h1]
    have h7 : 7 * (v3Gap n p / 100 + 5 * v3D n p) ≤ v3Gap n p / 50 * v3L n := by
      have h8 : v3D n p ≤ 2 * (v3H p * v3L n) * v3L n := by
        refine S.D_hi.trans (le_of_eq ?_); ring
      have h9 := mul_le_mul_of_nonneg_right hg4 hL_pos.le
      have h10 : 0 ≤ v3Gap n p := le_trans (by positivity) hg1
      have h11 := mul_le_mul_of_nonneg_left hL100 h10
      have h12 : 0 ≤ v3H p * v3L n * v3L n := by positivity
      linarith only [h8, h9, h11, h10, h12]
    exact le_of_mul_le_mul_right (h5.trans h7) hL_pos
  have hδF : 2 * v3J0 n p - v3Gap n p / 50 ≤ δ * F := by
    have h1 := (abs_le.mp X.force).1
    have h2 := (abs_le.mp (by rw [abs_mul, abs_of_pos hF_pos]; exact X.frozen :
      |(v3q p' - v3q p) * F| ≤ v3Gap n p / 100)).1
    rw [hδeq]
    linarith only [h1, h2]
  -- termwise comparison
  unfold v3Rk v3RkFamily
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun 𝒮 h𝒮' => ?_
  have h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p) := by
    rw [matchingsIn_twoLayerLabelsOf_eq_filter] at h𝒮'
    exact (Finset.mem_filter.mp h𝒮').1
  obtain ⟨hlt, hv1, hcen⟩ := R.matching_central h𝒮
  obtain ⟨hc, hv⟩ := matching_card_facts h𝒮
  unfold matchingWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  set v := n - (matchingVerts 𝒮).card with hvdef
  set l := k - 𝒮.card with hldef
  have hAcast : ((v3ACut n p - 2 : ℕ) : ℝ) = (v3ACut n p : ℝ) - 2 := by
    rw [Nat.cast_sub (by have := S.a_ge; omega)]; norm_num
  have hcen' := abs_le.mp hcen
  have hA_le : ((v3ACut n p - 2 : ℕ) : ℝ) ≤ 2 * (v3L n) ^ 2 := by
    rw [hAcast]; linarith only [S.a_leL2]
  have hA0 : (0 : ℝ) ≤ ((v3ACut n p - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA2 : ((v3ACut n p - 2 : ℕ) : ℝ) ^ 2 ≤ 4 * (v3L n) ^ 4 := by
    calc _ ≤ (2 * (v3L n) ^ 2) ^ 2 := pow_le_pow_left₀ hA0 hA_le 2
      _ = _ := by ring
  have hA4 : ((v3ACut n p - 2 : ℕ) : ℝ) ^ 4 ≤ 16 * (v3L n) ^ 8 := by
    calc _ ≤ (2 * (v3L n) ^ 2) ^ 4 := pow_le_pow_left₀ hA0 hA_le 4
      _ = _ := by ring
  have hn20 : 16 * (v3L n) ^ 14 ≤ (n : ℝ) := by
    calc 16 * (v3L n) ^ 14 ≤ v3L n * (v3L n) ^ 14 :=
          mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
      _ = (v3L n) ^ 15 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hL1 (by norm_num)).trans S.n_ge
  have hδA : |δ| * ((v3ACut n p - 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    calc _ ≤ (v3L n) ^ 3 / (n : ℝ) * (4 * (v3L n) ^ 4) :=
          mul_le_mul hq1c hA2 (sq_nonneg _) (by positivity)
      _ = 4 * (v3L n) ^ 7 / (n : ℝ) := by ring
      _ ≤ 1 := by
        rw [div_le_one hn]
        have : (v3L n) ^ 7 ≤ (v3L n) ^ 14 := pow_le_pow_right₀ hL1 (by norm_num)
        linarith only [this, hn20, pow_pos hL_pos 7]
  obtain ⟨M, hM1, hM2, hM3⟩ := v3SInt_shift (A := v3ACut n p - 2) (v := v) (l := l) (q := v3q p)
    (δ := δ) (by have := S.a_ge; omega) hv1 (by omega)
    (by rw [hAcast]; linarith only [hcen'.2, S.a_lo, hH100]) hδA
  have hqd : v3q p + δ = v3q (v3PT p' θ) := by rw [hδ]; ring
  rw [hqd] at hM3
  -- `M = F + O(n H)`
  have hv_le : (v : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hv_ge : (n : ℝ) - (matchingVerts 𝒮).card ≤ (v : ℝ) := by
    rw [hvdef]
    have : n ≤ (n - (matchingVerts 𝒮).card) + (matchingVerts 𝒮).card := by omega
    have h1 : (n : ℝ) ≤ ((n - (matchingVerts 𝒮).card : ℕ) : ℝ) + ((matchingVerts 𝒮).card : ℝ) := by
      exact_mod_cast this
    linarith only [h1]
  have hy : ((matchingVerts 𝒮).card : ℝ) * (v3L n) ^ 2 ≤ (n : ℝ) := by
    have h1 : ((matchingVerts 𝒮).card : ℝ) ≤ (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) := by
      exact_mod_cast hv.trans (Nat.mul_le_mul_left _ hc)
    have h2 : (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ)
        ≤ 2 * (v3L n) ^ 2 * (v3TwoLayerMCap n p : ℝ) :=
      mul_le_mul_of_nonneg_right S.a_leL2 (Nat.cast_nonneg _)
    calc ((matchingVerts 𝒮).card : ℝ) * (v3L n) ^ 2
        ≤ 2 * (v3L n) ^ 2 * (v3TwoLayerMCap n p : ℝ) * (v3L n) ^ 2 :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 2 * (v3L n) ^ 4 * (v3TwoLayerMCap n p : ℝ) := by ring
      _ ≤ (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          calc 2 * (v3L n) ^ 4 ≤ v3L n * (v3L n) ^ 4 :=
                mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
            _ = (v3L n) ^ 5 := by ring
            _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ (n : ℝ) := S.m_hi
  have hs0L : v3S0 n p ≤ (v3L n) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le, S.s0_hi]
  have hFs := abs_le.mp (v3FE_sharp R)
  have hMF : |M - F| ≤ 3 * ((n : ℝ) * v3H p) := by
    have hnH100 : 100 * (n : ℝ) ≤ (n : ℝ) * v3H p := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hH100 hn.le
    rw [abs_le]
    constructor
    · have h1 : (v : ℝ) * (v3S0 n p - 2) / 2 ≤ M := by
        refine le_trans ?_ hM1
        have := mul_le_mul_of_nonneg_left
          (show v3S0 n p - 2 ≤ (v : ℝ) / (l : ℝ) - 1 by linarith only [hcen'.1])
          (Nat.cast_nonneg (α := ℝ) v)
        linarith only [this]
      have h2 : ((matchingVerts 𝒮).card : ℝ) * v3S0 n p ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hs0L (Nat.cast_nonneg _)).trans hy
      have h3 := mul_le_mul_of_nonneg_right hv_ge hs0_pos.le
      linarith only [h1, h2, h3, hFs.2, hv_le, hnH100, hn]
    · have h1 : M ≤ (n : ℝ) * (v3S0 n p + 2 * v3H p + 1) / 2 := by
        refine hM2.trans ?_
        rw [hAcast]
        have h2 : (v : ℝ) * ((v3ACut n p : ℝ) - 2 - 1)
            ≤ (n : ℝ) * (v3S0 n p + 2 * v3H p + 1) :=
          mul_le_mul hv_le (by linarith only [S.a_hi])
            (by have : (10 : ℝ) ≤ (v3ACut n p : ℝ) := by exact_mod_cast S.a_ge
                linarith only [this]) hn.le
        linarith only [h2]
      linarith only [h1, hFs.1, hnH100, hn]
  have hδM : 2 * v3J0 n p - v3Gap n p / 25 ≤ δ * M := by
    have h1 : δ * M = δ * F + δ * (M - F) := by ring
    have h2 : |δ * (M - F)| ≤ v3Gap n p / 50 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hMF (abs_nonneg δ)).trans hδnH
    linarith only [h1, (abs_le.mp h2).1, hδF]
  have hl_le : (l : ℝ) ≤ (n : ℝ) := by
    have h1 : l ≤ n := (Nat.sub_le _ _).trans R.k_facts.2.2.2.2.2
    exact_mod_cast h1
  have htiny : (l : ℝ) * (δ ^ 2 * ((v3ACut n p - 2 : ℕ) : ℝ) ^ 4) ≤ 1 := by
    have h1 : δ ^ 2 ≤ ((v3L n) ^ 3 / (n : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg δ) hq1c 2
    calc (l : ℝ) * (δ ^ 2 * ((v3ACut n p - 2 : ℕ) : ℝ) ^ 4)
        ≤ (n : ℝ) * (((v3L n) ^ 3 / (n : ℝ)) ^ 2 * (16 * (v3L n) ^ 8)) :=
          mul_le_mul hl_le (mul_le_mul h1 hA4 (by positivity) (by positivity)) (by positivity) hn.le
      _ = 16 * (v3L n) ^ 14 / (n : ℝ) := by field_simp
      _ ≤ 1 := by rw [div_le_one hn]; exact hn20
  have h10 : (1 : ℝ) ≤ v3Gap n p / 100 := by linarith only [hg5, hL100]
  linarith only [hM3, hδM, htiny, h10]

/-! ### Part 3: Perturbing the graph density -/

/-- Densities within `L³ / n` of `p` on the `q`-scale change `μ_j`, `j ≤ 2 L² + 1`, by at most a
factor `2`, and stay bounded away from `1`. -/
theorem v3Mu_close {n j : ℕ} {p r : ℝ} (B : V3Base n p) (hr1 : r < 1)
    (hq : |v3q r - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ)) (hj : (j : ℝ) ≤ 2 * (v3L n) ^ 2 + 1) :
    v3Mu n r j ≤ 2 * v3Mu n p j ∧ 1 / 3 ≤ 1 - r := by
  have S := B.sizes
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hn := S.n_pos
  have hr : 0 < 1 - r := by linarith only [hr1]
  have hp : 0 < 1 - p := by linarith only [B.hp1]
  have e1 : 1 - r = Real.exp (-v3q r) := by unfold v3q; rw [neg_neg, Real.exp_log hr]
  have e2 : 1 - p = Real.exp (-v3q p) := by unfold v3q; rw [neg_neg, Real.exp_log hp]
  have hq' := abs_le.mp hq
  have hsm : (v3L n) ^ 3 / (n : ℝ) * (16 * (v3L n) ^ 4) ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    have h1 : 64 * (v3L n) ^ 7 ≤ (n : ℝ) := by
      calc 64 * (v3L n) ^ 7 ≤ v3L n * (v3L n) ^ 7 :=
            mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
        _ = (v3L n) ^ 8 := by ring
        _ ≤ _ := (pow_le_pow_right₀ hL1 (by norm_num)).trans S.n_ge
    linarith only [h1]
  have hdiff0 : 0 ≤ (v3L n) ^ 3 / (n : ℝ) := by have := S.L_pos; positivity
  have hdiff : (v3L n) ^ 3 / (n : ℝ) ≤ 1 / 4 := by
    refine le_trans ?_ hsm
    refine le_mul_of_one_le_right hdiff0 ?_
    have := one_le_pow₀ hL1 (n := 4)
    linarith only [this]
  constructor
  · have hB : ((j.choose 2 : ℕ) : ℝ) ≤ 16 * (v3L n) ^ 4 := by
      rw [Nat.cast_choose_two]
      have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      have h1 : (j : ℝ) ≤ 3 * (v3L n) ^ 2 := by nlinarith only [hj, hL100]
      have h2 : (j : ℝ) * (j : ℝ) ≤ (3 * (v3L n) ^ 2) * (3 * (v3L n) ^ 2) :=
        mul_le_mul h1 h1 h0 (by positivity)
      have h3 : 0 ≤ (v3L n) ^ 4 := by positivity
      nlinarith only [h2, h0, h3]
    have h1 : (1 - r) ^ (j.choose 2) ≤ 2 * (1 - p) ^ (j.choose 2) := by
      rw [e1, e2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      have h2 : Real.exp ((j.choose 2 : ℕ) * -v3q r)
          ≤ Real.exp (1 / 4 + (j.choose 2 : ℕ) * -v3q p) := by
        rw [Real.exp_le_exp]
        have h3 : ((j.choose 2 : ℕ) : ℝ) * (v3q p - v3q r) ≤ 1 / 4 := by
          calc ((j.choose 2 : ℕ) : ℝ) * (v3q p - v3q r)
              ≤ ((j.choose 2 : ℕ) : ℝ) * ((v3L n) ^ 3 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith only [hq'.1]) (Nat.cast_nonneg _)
            _ ≤ 16 * (v3L n) ^ 4 * ((v3L n) ^ 3 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hB hdiff0
            _ ≤ 1 / 4 := by rw [mul_comm]; exact hsm
        linarith only [h3]
      rw [Real.exp_add] at h2
      have h4 : Real.exp (1 / 4) ≤ 2 := by
        have := (abs_le.mp (abs_exp_sub_lin_le (u := 1 / 4) (by norm_num))).2
        linarith only [this]
      exact h2.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
    unfold v3Mu
    calc (n.choose j : ℝ) * (1 - r) ^ (j.choose 2)
        ≤ (n.choose j : ℝ) * (2 * (1 - p) ^ (j.choose 2)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = _ := by ring
  · have h1 : (1 - p) * Real.exp (-(1 / 4)) ≤ 1 - r := by
      rw [e1, e2, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hq'.2, hdiff]
    have h2 : 3 / 4 ≤ Real.exp (-(1 / 4)) := by linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h3 := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - p by linarith only [B.hp1]) h2
      (by norm_num) hp.le
    linarith only [h1, h3]

/-- `|r - r'| ≤ |q_r - q_{r'}|` for densities in `[0, 1)`. -/
theorem abs_sub_le_abs_v3q_sub {r r' : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (h0' : 0 ≤ r') (h1' : r' < 1) :
    |r - r'| ≤ |v3q r - v3q r'| := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → y - x ≤ v3q y - v3q x := by
    intro x y hx hxy hy
    have hx1 : 0 < 1 - x := by linarith only [hxy, hy]
    have hy1 : 0 < 1 - y := by linarith only [hy]
    have h2 : v3q y - v3q x = -Real.log ((1 - y) / (1 - x)) := by
      unfold v3q; rw [Real.log_div hy1.ne' hx1.ne']; ring
    have h3 := Real.log_le_sub_one_of_pos (div_pos hy1 hx1)
    have h4 : (1 - y) / (1 - x) - 1 = -((y - x) / (1 - x)) := by field_simp; ring
    have h5 : y - x ≤ (y - x) / (1 - x) := by
      rw [le_div_iff₀ hx1]
      nlinarith only [hx, hxy]
    linarith only [h2, h3, h4, h5]
  rcases le_total r r' with h | h
  · have := key r r' h0 h h1'
    rw [abs_sub_comm r, abs_sub_comm (v3q r), abs_of_nonneg (by linarith only [h])]
    exact this.trans (le_abs_self _)
  · have := key r' r h0' h h1
    rw [abs_of_nonneg (by linarith only [h])]
    exact this.trans (le_abs_self _)

/-- **Coupling:** the first two moments of `min(1, ℜ_k / C)` change by at most `1 / L` between
densities within `L³ / n` of `p`. -/
theorem v3_ratio_coupling {n k : ℕ} {p r r' C : ℝ} (R : V3Reg n k p)
    (hr0 : 0 < r) (hr1 : r < 1) (hr0' : 0 < r') (hr1' : r' < 1)
    (hq : |v3q r - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ))
    (hq' : |v3q r' - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ)) (hC : 0 < C) (i : ℕ) (hi : i = 1 ∨ i = 2) :
    |gnpExp n r (fun G => (v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
          / v3RkPlus n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) C G) ^ i)
      - gnpExp n r' (fun G => (v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
          / v3RkPlus n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) C G) ^ i)| ≤ 1 / v3L n := by
  wlog hrr : r' ≤ r generalizing r r' with H
  · rw [abs_sub_comm]
    exact H hr0' hr1' hr0 hr1 hq' hq (le_of_not_ge hrr)
  have B := R.base
  have S := B.sizes
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hn := S.n_pos
  have h := abs_gnpExp_ratio_pow_sub_le_gen n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p)
    hr0'.le hrr hr1 hC (by have := S.a_ge; omega) i hi
  refine le_trans h ?_
  set a := v3ACut n p with ha
  have haL : ((a : ℕ) : ℝ) ≤ 2 * (v3L n) ^ 2 := S.a_leL2
  have hbL : ((a - 1 : ℕ) : ℝ) ≤ 2 * (v3L n) ^ 2 :=
    le_trans (by exact_mod_cast Nat.sub_le a 1) haL
  obtain ⟨hma, hthird⟩ := v3Mu_close (j := a) B hr1' hq' (by linarith only [haL])
  obtain ⟨hmb, -⟩ := v3Mu_close (j := a - 1) B hr1' hq' (by linarith only [hbL])
  have hchoose : ∀ j : ℕ, (j : ℝ) ≤ 2 * (v3L n) ^ 2 → ((j.choose 2 : ℕ) : ℝ) ≤ 2 * (v3L n) ^ 4 := by
    intro j hj
    rw [Nat.cast_choose_two]
    have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul hj hj h0 (by positivity)
    nlinarith only [h2, h0]
  have e1 := (v3RhoHat_le_of_insertion R.hL36 R.hp0 R.hp1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
    R.hk_band (Or.inl rfl)).2
  have e2 := (v3RhoHat_le_of_insertion R.hL36 R.hp0 R.hp1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
    R.hk_band (Or.inr rfl)).2
  have hterm : ∀ (u : ℕ), (u : ℝ) ≤ 2 * (v3L n) ^ 2 → v3Mu n r' u ≤ 2 * v3Mu n p u →
      Real.log (1 + v3RhoHat n k a (v3TwoLayerMCap n p) u (v3q p)) * v3Mu n p u
        ≤ 4 * Real.exp 12 * v3TwoLayerT n p →
      Real.log (1 + v3RhoHat n k a (v3TwoLayerMCap n p) u (v3q p)) * v3Mu n r' u
        * ((u.choose 2 : ℕ) : ℝ) ≤ 16 * Real.exp 12 * v3TwoLayerT n p * (v3L n) ^ 4 := by
    intro u hu hmu he
    have h0 : 0 ≤ Real.log (1 + v3RhoHat n k a (v3TwoLayerMCap n p) u (v3q p)) :=
      Real.log_nonneg (by linarith only [v3RhoHat_nonneg n k a (v3TwoLayerMCap n p) u (v3q p)])
    have h1 := mul_le_mul_of_nonneg_left hmu h0
    calc _ ≤ (8 * Real.exp 12 * v3TwoLayerT n p) * (2 * (v3L n) ^ 4) := by
          refine mul_le_mul (by linarith only [h1, he]) (hchoose u hu) (Nat.cast_nonneg _) ?_
          have := S.T_nonneg; positivity
      _ = _ := by ring
  have t1 := hterm a haL hma e1
  have t2 := hterm (a - 1) hbL hmb e2
  have hdr : (r - r') / (1 - r') ≤ 6 * ((v3L n) ^ 3 / (n : ℝ)) := by
    have h1 := abs_sub_le_abs_v3q_sub hr0.le hr1 hr0'.le hr1'
    rw [abs_of_nonneg (by linarith only [hrr])] at h1
    have h2 : |v3q r - v3q r'| ≤ 2 * ((v3L n) ^ 3 / (n : ℝ)) := by
      have h3 : v3q r - v3q r' = (v3q r - v3q p) - (v3q r' - v3q p) := by ring
      rw [h3]
      refine (abs_sub _ _).trans ?_
      linarith only [hq, hq']
    rw [div_le_iff₀ (by linarith only [hr1'])]
    have h4 : 0 ≤ (v3L n) ^ 3 / (n : ℝ) := by positivity
    have h5 := mul_le_mul_of_nonneg_left hthird (by linarith only [h4] :
      0 ≤ 6 * ((v3L n) ^ 3 / (n : ℝ)))
    linarith only [h1, h2, h5]
  have hi2 : (i : ℝ) ≤ 2 := by rcases hi with h | h <;> rw [h] <;> norm_num
  have hT0 := S.T_nonneg
  have hexp12 : Real.exp 12 ≤ v3L n := by
    have h2 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]
    calc (Real.exp 1) ^ 12 ≤ 3 ^ 12 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 12
      _ ≤ 10 ^ 110 := by norm_num
      _ ≤ v3L n := S.L_big
  have hsum0 : 0 ≤ 32 * v3L n * v3TwoLayerT n p * (v3L n) ^ 4 := by positivity
  have hdr0 : 0 ≤ (r - r') / (1 - r') :=
    div_nonneg (by linarith only [hrr]) (by linarith only [hr1'])
  calc (i : ℝ) * ((r - r') / (1 - r'))
        * (Real.log (1 + v3RhoHat n k a (v3TwoLayerMCap n p) a (v3q p)) * v3Mu n r' a
              * ((a.choose 2 : ℕ) : ℝ)
            + Real.log (1 + v3RhoHat n k a (v3TwoLayerMCap n p) (a - 1) (v3q p))
              * v3Mu n r' (a - 1) * (((a - 1).choose 2 : ℕ) : ℝ))
      ≤ (2 * (6 * ((v3L n) ^ 3 / (n : ℝ)))) * (32 * v3L n * v3TwoLayerT n p * (v3L n) ^ 4) := by
        have h1 : 32 * Real.exp 12 * v3TwoLayerT n p * (v3L n) ^ 4
            ≤ 32 * v3L n * v3TwoLayerT n p * (v3L n) ^ 4 := by gcongr
        have h2 : (i : ℝ) * ((r - r') / (1 - r')) ≤ 2 * (6 * ((v3L n) ^ 3 / (n : ℝ))) :=
          mul_le_mul hi2 hdr hdr0 (by norm_num)
        refine (mul_le_mul_of_nonneg_left (show _ ≤ 32 * v3L n * v3TwoLayerT n p * (v3L n) ^ 4 by
          linarith only [t1, t2, h1]) (mul_nonneg (Nat.cast_nonneg _) hdr0)).trans ?_
        exact mul_le_mul_of_nonneg_right h2 hsum0
    _ = 384 * ((v3L n) ^ 8 * v3TwoLayerT n p) / (n : ℝ) := by field_simp; ring
    _ ≤ 1 / v3L n := by
        rw [div_le_div_iff₀ hn hL_pos, one_mul]
        refine le_trans ?_ S.T_hi
        calc 384 * ((v3L n) ^ 8 * v3TwoLayerT n p) * v3L n
            = 384 * (v3L n) ^ 9 * v3TwoLayerT n p := by ring
          _ ≤ (v3L n) ^ 200 * v3TwoLayerT n p := by
              refine mul_le_mul_of_nonneg_right ?_ hT0
              calc 384 * (v3L n) ^ 9 ≤ v3L n * (v3L n) ^ 9 :=
                    mul_le_mul_of_nonneg_right (le_trans (by norm_num) S.L_big) (by positivity)
                _ = (v3L n) ^ 10 := by ring
                _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)

/-! ### Part 4: The remaining error events -/

/-- Lower tail of the edge count at density `p'`. -/
theorem v3_edge_lower_tail {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    gnpProb n p' (fun G => 4 * Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ))
      ≤ |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)|) ≤ 1 / Real.log (v3L n) := by
  have S := R.base.sizes
  have T := v3_tilt_facts R hf
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small R.base
  have hlog_pos := S.logL_pos
  have hn := S.n_pos
  have hN : 0 < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) T.N_lo
  have hpN : 0 < p * (n.choose 2 : ℝ) := mul_pos R.hp0 hN
  have ht : 0 < 4 * Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)) := by positivity
  refine (gnpProb_edgeCard_dev_chebyshev T.p'_pos.le (by linarith only [T.p'_le]) ht).trans ?_
  rw [mul_pow, Real.sq_sqrt hpN.le, div_le_div_iff₀ (by positivity) hlog_pos]
  have hp' : p' ≤ 2 * p := by
    have h1 := (abs_le.mp T.p_close).2
    have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
    have hH_pos : 0 < v3H p := by linarith only [hH1]
    have h2 : 1 / v3H p / 2 ≤ p := by
      have h3 := v3q_le_p_add_sq R.hp0.le R.hp1
      rw [S.q_eq] at h3
      nlinarith only [h3, R.hp0, R.hp1]
    have h4 : 4 * Real.log (v3L n) / ((n : ℝ) * Real.sqrt (v3H p)) ≤ 1 / v3H p / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : 1 ≤ Real.sqrt (v3H p) := Real.one_le_sqrt.mpr hH1
      have h6 : 4 * Real.log (v3L n) * (v3H p * 2) ≤ (v3L n) ^ 2 := by
        have h7 := mul_le_mul (show 8 * Real.log (v3L n) ≤ v3L n by
          linarith only [hlogL, hlog100]) (show v3H p ≤ v3L n by linarith only [S.H_le, S.L_pos])
          hH_pos.le S.L_pos.le
        linarith only [h7]
      have h8 : (v3L n) ^ 2 ≤ (n : ℝ) :=
        (pow_le_pow_right₀ (le_trans (by norm_num) S.L_big) (by norm_num)).trans S.n_ge
      have h9 : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (v3H p) := le_mul_of_one_le_right hn.le h5
      linarith only [h6, h8, h9]
    linarith only [h1, h2, h4]
  have h1 : p' * (1 - p') * (n.choose 2 : ℝ) ≤ 2 * (p * (n.choose 2 : ℝ)) := by
    have h2 : p' * (1 - p') ≤ 2 * p := by nlinarith only [hp', T.p'_pos]
    have := mul_le_mul_of_nonneg_right h2 hN.le
    linarith only [this]
  have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
  have h3 : 0 ≤ p * (n.choose 2 : ℝ) * Real.log (v3L n) := by positivity
  have h4 := mul_le_mul_of_nonneg_left hlog100 h3
  linarith only [h2, h3, h4]

/-- Independent `(a + 1)`-sets at density `p'`. -/
theorem v3_large_indep_le {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    gnpProb n p' (fun G => 1 ≤ indepSetCount G (v3ACut n p + 1)) ≤ 2 / Real.log (v3L n) := by
  have S := R.base.sizes
  have T := v3_tilt_facts R hf
  have hp0 := T.p'_pos.le
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have hdens := (v3_tilted_density R hf (i := 0) le_rfl (by norm_num)).2.2.2.2
  have hq0 : v3PT p' (0 * v3Theta n k p p') = p' := by
    unfold v3PT v3Lam; rw [zero_mul, Real.exp_zero]; ring_nf
  rw [hq0] at hdens
  have hmu := (v3Mu_close (j := v3ACut n p + 1) R.base hp1 hdens (by
    push_cast; linarith only [S.a_leL2])).1
  have hloc := (v3ACut_location_bounds (le_trans (by norm_num) S.L_big) R.hp0 R.hp1 S.logL_le_H
    (by linarith only [S.H_le, S.L_pos]) R.hL_n).2.1.2
  have hm := gnpExp_markov (n := n) hp0 hp1.le (t := (1 : ℝ)) zero_lt_one
    (fun G => (indepSetCount G (v3ACut n p + 1) : ℝ)) (fun G => Nat.cast_nonneg _)
  rw [div_one, ← v3Mu_eq_gnpExp] at hm
  refine ((gnpProb_mono hp0 hp1.le fun G h => by exact_mod_cast h).trans hm).trans ?_
  refine hmu.trans ?_
  calc 2 * v3Mu n p (v3ACut n p + 1) ≤ 2 * (1 / Real.log (v3L n)) :=
        mul_le_mul_of_nonneg_left hloc.le (by norm_num)
    _ = _ := by ring

/-- `log L ≤ L ≤ e^x` whenever `x ≥ L`; used to absorb exponentially small errors. -/
theorem v3_exp_neg_le {n : ℕ} {p x : ℝ} (B : V3Base n p) (hx : v3L n ≤ x) :
    Real.exp (-x) ≤ 1 / v3L n := by
  have S := B.sizes
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le S.L_pos
    ((by linarith only [Real.add_one_le_exp x, hx] : v3L n ≤ Real.exp x))

/-- Colorings with more than `m_cap` large classes at density `p'`. -/
theorem v3_many_large_le {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p')
    (hS : v3SInt (v3ACut n p - 2) (v3q p) n k ≤ (v3TwoLayerMCap n p : ℝ)) :
    gnpProb n p' (fun G => (k.factorial : ℝ) ≤ (coloringSubsetCount
      ((boundedColorings n k (v3ACut n p)).filter fun σ => v3TwoLayerMCap n p
        < (Finset.univ.filter fun c : Fin k => v3ACut n p - 1 ≤ (colorClassFinset σ c).card).card)
        G : ℝ)) ≤ 1 / v3L n := by
  have B := R.base
  have S := B.sizes
  have T := v3_tilt_facts R hf
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hH_pos : 0 < v3H p := by linarith only [hH1]
  have hn := S.n_pos
  have hp0 := T.p'_pos.le
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  obtain ⟨hb, hk_pos, -, -, -, hkn⟩ := R.k_facts
  have hdens := (v3_tilted_density R hf (i := 0) le_rfl (by norm_num)).2.2.2.2
  have hq0 : v3PT p' (0 * v3Theta n k p p') = p' := by
    unfold v3PT v3Lam; rw [zero_mul, Real.exp_zero]; ring_nf
  rw [hq0] at hdens
  set a := v3ACut n p with ha
  set m := v3TwoLayerMCap n p with hm
  set 𝒜 := (boundedColorings n k a).filter fun σ =>
    m < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card).card with h𝒜
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  -- Markov at `p'`
  have hmk := gnpExp_markov (n := n) hp0 hp1.le (t := (k.factorial : ℝ)) hfac
    (fun G => (coloringSubsetCount 𝒜 G : ℝ)) (fun G => Nat.cast_nonneg _)
  refine hmk.trans ?_
  -- compare the expectations at `p'` and `p`
  have hcmp : gnpExp n p' (fun G => (coloringSubsetCount 𝒜 G : ℝ))
      ≤ Real.exp (2 * (v3L n) ^ 5) * gnpExp n p (fun G => (coloringSubsetCount 𝒜 G : ℝ)) := by
    rw [gnpExp_coloringSubsetCount, gnpExp_coloringSubsetCount, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hbdd : ∀ c, (colorClassFinset σ c).card ≤ a :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    set F := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2 with hF
    have hFle : (F : ℝ) ≤ (n : ℝ) * (2 * (v3L n) ^ 2) := by
      have h1 : F ≤ n * a := by
        calc F ≤ ∑ c : Fin k, (colorClassFinset σ c).card * a := by
              refine Finset.sum_le_sum fun c _ => ?_
              rw [Nat.choose_two_right]
              refine (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ?_)
              have := hbdd c; omega
          _ = n * a := by rw [← Finset.sum_mul, sum_card_colorClassFinset]
      have h2 : (F : ℝ) ≤ (n : ℝ) * (a : ℝ) := by exact_mod_cast h1
      exact h2.trans (mul_le_mul_of_nonneg_left S.a_leL2 hn.le)
    have hpp : 0 < 1 - p' := by linarith only [hp1]
    have hppp : 0 < 1 - p := by linarith only [R.hp1]
    have e1 : 1 - p' = Real.exp (-v3q p') := by unfold v3q; rw [neg_neg, Real.exp_log hpp]
    have e2 : 1 - p = Real.exp (-v3q p) := by unfold v3q; rw [neg_neg, Real.exp_log hppp]
    rw [e1, e2, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have h3 : (F : ℝ) * (v3q p - v3q p') ≤ 2 * (v3L n) ^ 5 := by
      calc (F : ℝ) * (v3q p - v3q p') ≤ (F : ℝ) * ((v3L n) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hdens).1]) (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) * (2 * (v3L n) ^ 2) * ((v3L n) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hFle (by positivity)
        _ = 2 * (v3L n) ^ 5 := by field_simp
    linarith only [h3]
  have hAcast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by
    rw [Nat.cast_sub (by have := S.a_ge; omega)]; norm_num
  have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
  have hml := gnpExp_manyLargeClasses_le (n := n) (k := k) (a := a) (m_cap := m) (p := p)
    (by linarith only [R.hp1]) (by have := S.a_ge; omega) R.hk1 (R.hk1.trans hkn)
    (by rw [hAcast]; linarith only [(abs_le.mp hb).2, S.a_lo, hH100])
  have hdivE : gnpExp n p (fun G => (coloringSubsetCount 𝒜 G : ℝ) / (k.factorial : ℝ))
      = gnpExp n p (fun G => (coloringSubsetCount 𝒜 G : ℝ)) / (k.factorial : ℝ) := by
    simp_rw [div_eq_inv_mul]; rw [gnpExp_mul_const]
  -- size of `k π_hi`
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (one_le_pow₀ hL1 (n := 99)).trans S.m_lo
  have hexpH : Real.exp (-v3H p) * v3L n ^ 100 ≤ 1 := by rw [mul_comm]; exact S.expH
  have hTm : v3TwoLayerT n p * (v3L n) ^ 99 ≤ (m : ℝ) := by
    have h1 : (n : ℝ) * Real.exp (-v3H p) ≤ 2 * (m : ℝ) := by
      have h2 : (n : ℝ) * Real.exp (-v3H p) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith only [h2, hm1]
    have h3 : v3TwoLayerT n p ≤ (n : ℝ) * Real.exp (-v3H p) * Real.exp (-v3H p) := by
      have h4 : (1 : ℝ) ≤ v3L n * (v3H p) ^ (3 / 2 : ℝ) := by
        have h5 : (1 : ℝ) ≤ (v3H p) ^ (3 / 2 : ℝ) := Real.one_le_rpow hH1 (by norm_num)
        nlinarith only [h5, hL1]
      refine (div_le_self (by positivity) h4).trans (le_of_eq ?_)
      rw [show -2 * v3H p = -v3H p + -v3H p by ring, Real.exp_add]; ring
    have h6 : v3TwoLayerT n p ≤ 2 * (m : ℝ) * Real.exp (-v3H p) :=
      h3.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    have h7 : 2 * Real.exp (-v3H p) * (v3L n) ^ 99 ≤ 1 := by
      have h8 : Real.exp (-v3H p) * (v3L n) ^ 100
          = v3L n * (Real.exp (-v3H p) * (v3L n) ^ 99) := by ring
      rw [h8] at hexpH
      have h9 : 0 ≤ Real.exp (-v3H p) * (v3L n) ^ 99 := by positivity
      nlinarith only [hexpH, h9, hL100]
    calc v3TwoLayerT n p * (v3L n) ^ 99
        ≤ 2 * (m : ℝ) * Real.exp (-v3H p) * (v3L n) ^ 99 :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (m : ℝ) * (2 * Real.exp (-v3H p) * (v3L n) ^ 99) := by ring
      _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
      _ = _ := mul_one _
  set s := (n : ℝ) / (k : ℝ) with hs
  set π₀ := v3PiExtrap (a - 2) (v3q p) s a + v3PiExtrap (a - 2) (v3q p) s (a - 1) with hπ
  have hs_pos : 0 < s := div_pos hn hk_pos
  have hνpos : 0 < v3SaddleNu (a - 2) (v3q p) s :=
    (v3SaddleNu_spec (by have := S.a_ge; omega) (v3q p) hs_pos
      (by rw [hAcast]; linarith only [(abs_le.mp hb).2, S.a_lo, hH100])).1
  have hπpos : ∀ u, 0 < v3PiExtrap (a - 2) (v3q p) s u := by
    intro u
    refine div_pos ?_ (tiltedZ_pos _ hνpos _)
    unfold tiltedWeight; positivity
  have hloc := (v3ACut_location_bounds (le_trans (by norm_num) S.L_big) R.hp0 R.hp1 S.logL_le_H
    (by linarith only [S.H_le, S.L_pos]) R.hL_n).2.2.2.2.1
  have hkπ : ∀ u ∈ ({a - 2, a - 1, a} : Finset ℕ),
      (k : ℝ) * v3PiExtrap (a - 2) (v3q p) s u ≤ Real.exp 13 * v3TwoLayerT n p := by
    intro u hu
    have h1 := v3PiExtrap_asymp_TProxy R.hL6 R.hp0 R.hp1
      (max_le (le_trans (by norm_num) S.H_big) S.logL_le_H) R.hH_hi R.hL_n R.hk1 R.hk_band hu
    have h2 : (10 : ℝ) ^ 11 * (1 / Real.sqrt (v3H p) + (v3L n) ^ (-(1 / 3 : ℝ))) ≤ 1 := by
      have h3 : (1 : ℝ) / Real.sqrt (v3H p) ≤ 1 / 10 ^ 50 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        rw [Real.le_sqrt (by norm_num) hH_pos.le]
        exact le_trans (by norm_num) S.H_big
      have h4 : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 / 10 ^ 36 := by
        rw [Real.rpow_neg hL_pos.le, ← one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        calc (10 : ℝ) ^ 36 = ((10 : ℝ) ^ (108 : ℝ)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (v3L n) ^ (1 / 3 : ℝ) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              refine le_trans ?_ S.L_big
              rw [show (108 : ℝ) = ((108 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
      exact h5.trans (by norm_num)
    have hTu := hloc u hu
    have hTu_pos : 0 < v3TProxy n p u := by
      unfold v3TProxy
      have : 0 < v3S0 n p := lt_of_lt_of_le (by positivity) S.s0_lo
      positivity
    have h6 := (abs_le.mp (h1.trans h2)).2
    rw [Real.log_le_iff_le_exp (div_pos (mul_pos hk_pos (hπpos u)) hTu_pos),
      div_le_iff₀ hTu_pos] at h6
    calc _ ≤ Real.exp 1 * v3TProxy n p u := h6
      _ ≤ Real.exp 1 * (Real.exp 12 * v3TwoLayerT n p) :=
          mul_le_mul_of_nonneg_left hTu.2 (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; norm_num
  have hkπ₀ : Real.exp 4 * ((k : ℝ) * π₀) ≤ (m : ℝ) := by
    have h1 := hkπ a (by simp)
    have h2 := hkπ (a - 1) (by simp)
    have h3 : (k : ℝ) * π₀ ≤ 2 * Real.exp 13 * v3TwoLayerT n p := by
      rw [hπ, mul_add]; linarith only [h1, h2]
    have h4 : 2 * Real.exp 17 ≤ (v3L n) ^ 99 := by
      have h5 : Real.exp 17 = (Real.exp 1) ^ 17 := by rw [← Real.exp_natCast_mul]; norm_num
      calc 2 * Real.exp 17 ≤ 2 * 3 ^ 17 := by
            rw [h5]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le
              (by linarith only [Real.exp_one_lt_d9]) 17) (by norm_num)
        _ ≤ 10 ^ 110 := by norm_num
        _ ≤ v3L n := S.L_big
        _ ≤ _ := le_self_pow₀ hL1 (by norm_num)
    calc Real.exp 4 * ((k : ℝ) * π₀) ≤ Real.exp 4 * (2 * Real.exp 13 * v3TwoLayerT n p) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = v3TwoLayerT n p * (2 * Real.exp 17) := by
          rw [show (17 : ℝ) = 4 + 13 by norm_num, Real.exp_add]; ring
      _ ≤ v3TwoLayerT n p * (v3L n) ^ 99 := mul_le_mul_of_nonneg_left h4 S.T_nonneg
      _ ≤ _ := hTm
  have hπ₀ : 0 < π₀ := add_pos (hπpos _) (hπpos _)
  have hterm : ∀ j ∈ Finset.Icc (m + 1) k,
      (k.choose j : ℝ) * π₀ ^ j ≤ Real.exp (-3 * (m : ℝ)) := by
    intro j hj
    have hjm : (m : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (Nat.le_succ m).trans (Finset.mem_Icc.mp hj).1
    have h1 := choose_le_pow_div_factorial k j
    have h2 := Real.pow_div_factorial_le_exp (Real.exp 4 * ((k : ℝ) * π₀)) (by positivity) j
    calc (k.choose j : ℝ) * π₀ ^ j ≤ (k : ℝ) ^ j / (j.factorial : ℝ) * π₀ ^ j :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp (-4 * (j : ℝ)) * ((Real.exp 4 * ((k : ℝ) * π₀)) ^ j / (j.factorial : ℝ)) := by
          have h3 : Real.exp (-4 * (j : ℝ)) * (Real.exp 4) ^ j = 1 := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
            have : -4 * (j : ℝ) + (j : ℝ) * 4 = 0 := by ring
            rw [this, Real.exp_zero]
          rw [mul_pow, mul_pow]
          calc _ = 1 * ((k : ℝ) ^ j / (j.factorial : ℝ) * π₀ ^ j) := (one_mul _).symm
            _ = _ := by rw [← h3]; ring
      _ ≤ Real.exp (-4 * (j : ℝ)) * Real.exp (m : ℝ) :=
          mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.mpr hkπ₀)) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith only [hjm]
  have hsum : ∑ j ∈ Finset.Icc (m + 1) k, (k.choose j : ℝ) * π₀ ^ j
      ≤ Real.exp (v3L n) * Real.exp (-3 * (m : ℝ)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← S.n_eq]
    have h1 : (Finset.Icc (m + 1) k).card ≤ n := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast h1
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Icc (m + 1) k, (k.choose j : ℝ) * π₀ ^ j :=
    Finset.sum_nonneg fun j _ => by positivity
  have hE : gnpExp n p (fun G => (coloringSubsetCount 𝒜 G : ℝ)) / (k.factorial : ℝ)
      ≤ Real.exp (m : ℝ) * (Real.exp (v3L n) * Real.exp (-3 * (m : ℝ))) := by
    rw [← hdivE]
    refine hml.trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr hS) hsum hsum0 (Real.exp_pos _).le
  calc gnpExp n p' (fun G => (coloringSubsetCount 𝒜 G : ℝ)) / (k.factorial : ℝ)
      ≤ Real.exp (2 * (v3L n) ^ 5)
          * gnpExp n p (fun G => (coloringSubsetCount 𝒜 G : ℝ)) / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right hcmp hfac.le
    _ = Real.exp (2 * (v3L n) ^ 5)
          * (gnpExp n p (fun G => (coloringSubsetCount 𝒜 G : ℝ)) / (k.factorial : ℝ)) := by ring
    _ ≤ Real.exp (2 * (v3L n) ^ 5)
          * (Real.exp (m : ℝ) * (Real.exp (v3L n) * Real.exp (-3 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ = Real.exp (-(2 * (m : ℝ) - v3L n - 2 * (v3L n) ^ 5)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 1 / v3L n := by
        refine v3_exp_neg_le B ?_
        have h1 : (v3L n) ^ 6 ≤ (m : ℝ) :=
          (pow_le_pow_right₀ hL1 (by norm_num)).trans S.m_lo
        have h2 : (v3L n) ^ 6 = v3L n * (v3L n) ^ 5 := by ring
        have h3 : v3L n ≤ (v3L n) ^ 5 := le_self_pow₀ hL1 (by norm_num)
        have h4 := mul_le_mul_of_nonneg_right hL100 (by positivity : 0 ≤ (v3L n) ^ 5)
        have h5 : 0 ≤ (v3L n) ^ 5 := by positivity
        linarith only [h1, h2, h3, h4, h5]

/-! ### Part 5: The main comparison -/

/-- `Z_k ≥ 1` with a small normalizer is unlikely on the typical edge count. -/
theorem v3_mid_event_le {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    gnpProb n p' (fun G => (1 ≤ v3ZkTrunc n k (v3ACut n p) (v3TwoLayerMCap n p) G ∧
        v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
          < Real.exp (v3J0 n p - v3Gap n p)) ∧
        |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)|
          < 4 * Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)))
      ≤ Real.exp (-(v3Gap n p / 2)) := by
  have B := R.base
  have S := B.sizes
  have T := v3_tilt_facts R hf
  have X := v3_tilt_exp R hf
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := v3_gap_facts B
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have hdens := v3_tilted_density R hf (i := 1) zero_le_one (by norm_num)
  rw [one_mul] at hdens
  obtain ⟨hlam, hp1pos, hp1lt, hq1, hq1c⟩ := hdens
  set a := v3ACut n p
  set m := v3TwoLayerMCap n p
  set θ := v3Theta n k p p'
  set p₁ := v3PT p' θ with hp₁
  set h := v3Gap n p
  set J := v3J0 n p
  have hh0 : 0 ≤ h := by
    have := S.L_pos
    exact le_trans (by positivity) hg5
  have hθ := T.θ_pos
  -- exact inequality at `p₁`
  have hexact : gnpExp n p₁ (fun G => v3ZkTrunc n k a m G / v3Rk n k a m (v3q p₁) G) ≤ 1 := by
    obtain ⟨hb, hk_pos, -, -, hmk, hkn⟩ := R.k_facts
    have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
    have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
    have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
    have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (pow_pos S.L_pos 99) S.m_lo
    refine gnpExp_v3ZkTrunc_div_v3Rk_le_one hp1pos.le hp1lt (by have := S.a_ge; omega) R.hk1
      ?_ ?_ ?_
    · have h1 : 2 * (m : ℝ) ≤ (v3L n) ^ 97 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right ((show (2 : ℝ) ≤ v3L n by linarith only [hL100]).trans
          (le_self_pow₀ hL1 (by norm_num))) hmpos.le
      have h2 : (m : ℝ) < (k : ℝ) := by linarith only [h1, hmk, hmpos]
      exact_mod_cast h2
    · have h1 : (a : ℝ) * (m : ℝ) ≤ 2 * (v3L n) ^ 2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right S.a_leL2 hmpos.le
      have h2 : 2 * (v3L n) ^ 2 * (m : ℝ) < (v3L n) ^ 100 * (m : ℝ) := by
        refine mul_lt_mul_of_pos_right ?_ hmpos
        calc 2 * (v3L n) ^ 2 < v3L n * (v3L n) ^ 2 :=
              mul_lt_mul_of_pos_right (by linarith only [hL100]) (by have := S.L_pos; positivity)
          _ = (v3L n) ^ 3 := by ring
          _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
      have h3 : (a : ℝ) * (m : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 S.m_hi)
      exact_mod_cast h3
    · intro r hr y hy
      obtain ⟨-, h2, -, -⟩ := v3_twoLayer_insertion_identity R.hL6 R.hp0 R.hp1 R.hH_lo8 R.hH_hi
        R.hL_n R.hk1 R.hk_band hr hy (Or.inl rfl)
      have h3 : (v3L n) ^ 5 * Real.exp (-v3H p) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) S.expH
        exact pow_le_pow_right₀ hL1 (by norm_num)
      rw [Nat.cast_sub (by have := S.a_ge; omega : 2 ≤ a)]
      push_cast
      linarith only [(abs_le.mp h2).2, h3, (abs_le.mp hb).2, S.a_lo, hH100]
  -- the tilted expectation at `p'`
  have hexp : gnpExp n p' (fun G => Real.exp (θ * (G.edgeFinset.card : ℝ))
      * (v3ZkTrunc n k a m G / v3Rk n k a m (v3q p) G))
      ≤ Real.exp ((n.choose 2 : ℝ) * Real.log (v3Lam p' θ) - 2 * J + h / 10) := by
    have ht := (gnpExp_exp_mul_edgeCard n T.p'_pos hp1 θ
      (fun G => v3ZkTrunc n k a m G / v3Rk n k a m (v3q p) G)).2.2.2.2
    rw [ht]
    have hcomp : gnpExp n p₁ (fun G => v3ZkTrunc n k a m G / v3Rk n k a m (v3q p) G)
        ≤ Real.exp (-2 * J + h / 10) := by
      have h1 := gnpExp_mono (n := n) hp1pos.le hp1lt.le
        (f := fun G => v3ZkTrunc n k a m G / v3Rk n k a m (v3q p) G)
        (g := fun G => Real.exp (-2 * J + h / 10)
          * (v3ZkTrunc n k a m G / v3Rk n k a m (v3q p₁) G)) (fun G => by
            have h2 := v3Rk_tilted_le R hf G
            have hr1 := v3Rk_pos n k a m (v3q p) G
            have hr2 := v3Rk_pos n k a m (v3q p₁) G
            rw [div_le_iff₀ hr1]
            calc v3ZkTrunc n k a m G
                = v3ZkTrunc n k a m G / v3Rk n k a m (v3q p₁) G * v3Rk n k a m (v3q p₁) G := by
                  field_simp
              _ ≤ v3ZkTrunc n k a m G / v3Rk n k a m (v3q p₁) G
                  * (Real.exp (-2 * J + h / 10) * v3Rk n k a m (v3q p) G) :=
                  mul_le_mul_of_nonneg_left h2 (div_nonneg (v3ZkTrunc_nonneg _ _ _ _ _) hr2.le)
              _ = _ := by ring)
      rw [gnpExp_mul_const] at h1
      exact h1.trans (mul_le_of_le_one_right (Real.exp_pos _).le hexact)
    have hlamN : v3Lam p' θ ^ (n.choose 2) = Real.exp ((n.choose 2 : ℝ) * Real.log (v3Lam p' θ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hlam]
    change v3Lam p' θ ^ (n.choose 2) * gnpExp n p₁ _ ≤ _
    rw [hlamN]
    calc _ ≤ Real.exp ((n.choose 2 : ℝ) * Real.log (v3Lam p' θ)) * Real.exp (-2 * J + h / 10) :=
          mul_le_mul_of_nonneg_left hcomp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  -- Markov
  set t := Real.exp (θ * (p' * (n.choose 2 : ℝ)) - h / 100 - (J - h)) with ht
  have hmk := gnpExp_markov (n := n) T.p'_pos.le hp1.le (Real.exp_pos _ : 0 < t)
    (fun G => Real.exp (θ * (G.edgeFinset.card : ℝ))
      * (v3ZkTrunc n k a m G / v3Rk n k a m (v3q p) G))
    (fun G => mul_nonneg (Real.exp_pos _).le
      (div_nonneg (v3ZkTrunc_nonneg _ _ _ _ _) (v3Rk_pos _ _ _ _ _ _).le))
  refine (gnpProb_mono T.p'_pos.le hp1.le (fun G hG => ?_)).trans (hmk.trans ?_)
  · obtain ⟨⟨hZ, hRk⟩, he⟩ := hG
    have hr1 := v3Rk_pos n k a m (v3q p) G
    have h1 : Real.exp (-(J - h)) ≤ v3ZkTrunc n k a m G / v3Rk n k a m (v3q p) G := by
      rw [le_div_iff₀ hr1]
      calc Real.exp (-(J - h)) * v3Rk n k a m (v3q p) G
          ≤ Real.exp (-(J - h)) * Real.exp (J - h) :=
            mul_le_mul_of_nonneg_left hRk.le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := hZ
    have h2 : θ * (p' * (n.choose 2 : ℝ)) - h / 100 ≤ θ * (G.edgeFinset.card : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left (abs_lt.mp he).1.le hθ.le
      have h4 := T.edge
      have h5 : 0 ≤ Real.log (v3L n) * v3L n * Real.sqrt (v3H p) := by
        have := S.logL_pos; have := S.L_pos; positivity
      linarith only [h3, h4, hg6, h5]
    calc t = Real.exp (θ * (p' * (n.choose 2 : ℝ)) - h / 100) * Real.exp (-(J - h)) := by
          rw [ht, ← Real.exp_add]; congr 1
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr h2) h1 (Real.exp_pos _).le (Real.exp_pos _).le
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    linarith only [(abs_le.mp X.lin).2, hh0]

/-- **Nonexistence below the centre (eq:v3-w2-lower).** -/
theorem v3_twoLayer_upper {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p')
    (hS : v3SInt (v3ACut n p - 2) (v3q p) n k ≤ (v3TwoLayerMCap n p : ℝ)) :
    gnpProb n p' (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ gnpProb n p (fun G => v3J0 n p - 2 * v3Gap n p ≤ v3LogR n k p G)
        + 10 / Real.log (v3L n) := by
  have B := R.base
  have S := B.sizes
  have T := v3_tilt_facts R hf
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := v3_gap_facts B
  have hL_pos := S.L_pos
  have hp0 := T.p'_pos.le
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have hpp1 : p < 1 := by linarith only [R.hp1]
  have hkn := R.k_facts.2.2.2.2.2
  set a := v3ACut n p with ha
  set m := v3TwoLayerMCap n p with hm
  set h := v3Gap n p with hh
  set J := v3J0 n p with hJ
  set η := Real.exp (J - h) with hη
  have hη_pos : 0 < η := Real.exp_pos _
  set 𝒜 := (boundedColorings n k a).filter fun σ =>
    m < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card).card
  set d := 4 * Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ))
  have hsplit := gnpProb_mono (n := n) hp0 hp1.le
    (E₁ := fun G => G.chromaticNumber ≤ (k : ℕ∞))
    (E₂ := fun G => (η ≤ v3Rk n k a m (v3q p) G) ∨
      (((1 ≤ v3ZkTrunc n k a m G ∧ v3Rk n k a m (v3q p) G < η) ∧
        |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)| < d) ∨
      ((d ≤ |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)|) ∨
      ((1 ≤ indepSetCount G (a + 1)) ∨
        ((k.factorial : ℝ) ≤ (coloringSubsetCount 𝒜 G : ℝ)))))) (fun G hchi => by
      rcases v3_event_decomposition (n := n) (k := k) (a := a) (m_cap := m) (q := v3q p)
        (η := η) hkn (by have := S.a_ge; omega) G hchi with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · rcases lt_or_ge |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)| d with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1))))
  have u1 := gnpProb_union_le (n := n) hp0 hp1.le (fun G => η ≤ v3Rk n k a m (v3q p) G)
    (fun G => (((1 ≤ v3ZkTrunc n k a m G ∧ v3Rk n k a m (v3q p) G < η) ∧
        |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)| < d) ∨
      ((d ≤ |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)|) ∨
      ((1 ≤ indepSetCount G (a + 1)) ∨
        ((k.factorial : ℝ) ≤ (coloringSubsetCount 𝒜 G : ℝ))))))
  have u2 := gnpProb_union_le (n := n) hp0 hp1.le
    (fun G => (1 ≤ v3ZkTrunc n k a m G ∧ v3Rk n k a m (v3q p) G < η) ∧
        |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)| < d)
    (fun G => (d ≤ |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)|) ∨
      ((1 ≤ indepSetCount G (a + 1)) ∨
        ((k.factorial : ℝ) ≤ (coloringSubsetCount 𝒜 G : ℝ))))
  have u3 := gnpProb_union_le (n := n) hp0 hp1.le
    (fun G => d ≤ |(G.edgeFinset.card : ℝ) - p' * (n.choose 2 : ℝ)|)
    (fun G => (1 ≤ indepSetCount G (a + 1)) ∨
        ((k.factorial : ℝ) ≤ (coloringSubsetCount 𝒜 G : ℝ)))
  have u4 := gnpProb_union_le (n := n) hp0 hp1.le
    (fun G => 1 ≤ indepSetCount G (a + 1))
    (fun G => (k.factorial : ℝ) ≤ (coloringSubsetCount 𝒜 G : ℝ))
  have e1 := v3_mid_event_le R hf
  have e2 := v3_edge_lower_tail R hf
  have e3 := v3_large_indep_le R hf
  have e4 := v3_many_large_le R hf hS
  -- transfer of the normalizer event from `p'` to `p`
  set f : SimpleGraph (Fin n) → ℝ := fun G =>
    (v3Rk n k a m (v3q p) G / v3RkPlus n k a m (v3q p) η G) ^ 1 with hf1
  have hdens := (v3_tilted_density R hf (i := 0) le_rfl (by norm_num)).2.2.2.2
  have hq0 : v3PT p' (0 * v3Theta n k p p') = p' := by
    unfold v3PT v3Lam; rw [zero_mul, Real.exp_zero]; ring_nf
  rw [hq0] at hdens
  have hcoup := v3_ratio_coupling (C := η) R T.p'_pos hp1 R.hp0 hpp1 hdens
    (by rw [sub_self, abs_zero]; have := S.n_pos; positivity) hη_pos 1 (Or.inl rfl)
  have hlow : gnpProb n p' (fun G => η ≤ v3Rk n k a m (v3q p) G) ≤ gnpExp n p' f := by
    rw [gnpProb_eq_exp_indicator]
    refine gnpExp_mono hp0 hp1.le fun G => ?_
    have hr := v3Rk_pos n k a m (v3q p) G
    have hr' := v3RkPlus_pos n k a m (v3q p) η G
    rw [hf1]; dsimp only
    rw [pow_one]
    split_ifs with h1
    · have h2 : v3RkPlus n k a m (v3q p) η G = v3Rk n k a m (v3q p) G := max_eq_left h1
      rw [h2, div_self hr.ne']
    · exact (div_pos hr hr').le
  have hupp : gnpExp n p f ≤ gnpProb n p (fun G => J - 2 * h ≤ v3LogR n k p G)
      + Real.exp (-h) := by
    rw [gnpProb_eq_exp_indicator]
    have h1 := gnpExp_mono (n := n) R.hp0.le hpp1.le (f := f)
      (g := fun G => (if J - 2 * h ≤ v3LogR n k p G then (1 : ℝ) else 0) + Real.exp (-h))
      (fun G => by
        have hr := v3Rk_pos n k a m (v3q p) G
        have hr' := v3RkPlus_pos n k a m (v3q p) η G
        rw [hf1]; dsimp only
        rw [pow_one]
        split_ifs with h2
        · have h3 : v3Rk n k a m (v3q p) G / v3RkPlus n k a m (v3q p) η G ≤ 1 := by
            rw [div_le_one hr']; exact le_max_left _ _
          linarith only [h3, Real.exp_pos (-h)]
        · rw [zero_add, div_le_iff₀ hr']
          have h3 : v3Rk n k a m (v3q p) G ≤ Real.exp (J - 2 * h) :=
            ((Real.log_lt_iff_lt_exp hr).mp (not_le.mp h2)).le
          calc _ ≤ Real.exp (J - 2 * h) := h3
            _ = Real.exp (-h) * η := by rw [hη, ← Real.exp_add]; congr 1; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
    rw [gnpExp_add, gnpExp_const] at h1
    exact h1
  have hcoup' := (abs_le.mp hcoup).2
  have hexp1 : Real.exp (-h) ≤ 1 / v3L n := v3_exp_neg_le B (by linarith only [hg5, hL_pos])
  have hexp2 : Real.exp (-(h / 2)) ≤ 1 / v3L n := v3_exp_neg_le B (by linarith only [hg5, hL_pos])
  have hinv : 1 / v3L n ≤ 1 / Real.log (v3L n) :=
    one_div_le_one_div_of_le S.logL_pos (by linarith only [S.logL_le_L, S.logL_pos])
  have hten : 10 / Real.log (v3L n) = 10 * (1 / Real.log (v3L n)) := by ring
  have htwo : 2 / Real.log (v3L n) = 2 * (1 / Real.log (v3L n)) := by ring
  have hnn : 0 < 1 / Real.log (v3L n) := one_div_pos.mpr S.logL_pos
  rw [htwo] at e3
  rw [hten]
  linarith only [hsplit, u1, u2, u3, u4, e1, e2, e3, e4, hlow, hupp, hcoup', hexp1, hexp2, hinv, hnn]

end ChiGnpE2E
