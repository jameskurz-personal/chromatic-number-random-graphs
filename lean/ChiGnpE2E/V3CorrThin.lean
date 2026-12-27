module

public import ChiGnpE2E.V3CorrInterior
import Mathlib.Tactic

/-!
# Two Draws from a Thinned List (`V3CorrThin`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The two-copy bound for layers with arbitrary probabilities `pr u`, and its consequence for the lists used in
Proposition 16.6: one marginal layer `u₀`, thinned by a power of `L`, together with denser layers `D`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

theorem pe_congr_r {α : Type*} [DecidableEq α] {D : Finset α} {r r' : α → ℝ} (h : ∀ W ∈ D, r W = r' W)
    (f : Finset α → ℝ) : prodExp D r f = prodExp D r' f := by
  unfold prodExp
  refine Finset.sum_congr rfl fun Y hY => ?_
  have h1 : ∏ W ∈ Y, r W = ∏ W ∈ Y, r' W :=
    Finset.prod_congr rfl fun W hW => h W (Finset.mem_powerset.mp hY hW)
  have h2 : ∏ W ∈ D \ Y, (1 - r W) = ∏ W ∈ D \ Y, (1 - r' W) :=
    Finset.prod_congr rfl fun W hW => by rw [h W (Finset.mem_sdiff.mp hW).1]
  rw [h1, h2]

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- Probability that all labels of `M` are present, for layer probabilities `pr`. -/
noncomputable def prG {n : ℕ} (pr : ℕ → ℝ) (M : Finset (Finset (Fin n))) : ℝ := ∏ W ∈ M, pr W.card

theorem prG_pos {pr : ℕ → ℝ} (h : ∀ u, 0 < pr u) (M : Finset (Finset (Fin n))) : 0 < prG pr M :=
  Finset.prod_pos fun _ _ => h _

/-- The two-copy weight for layer probabilities `pr`. -/
noncomputable def twoG (pr : ℕ → ℝ) (l : ℝ) (M₁ M : Finset (Finset (Fin n))) : ℝ :=
  prG pr M * (prG pr (M ∩ M₁))⁻¹ * Real.exp (l * psi (matchingVerts M₁) M)

/-- **The two-copy bound.** For any weight that depends only on the sizes, the coincidences with `M₁` and
the exponential tilt cost at most a factor `Kf |W|` per label. -/
theorem two_copyG (S : SZ n k p) {U : Finset ℕ} (hU : U ⊆ sz n p) {pr : ℕ → ℝ}
    (hpr : ∀ u, 0 < pr u) (M₁ : Finset (Finset (Fin n))) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l * (8 * v3ACut n p) ≤ 1) {Kf : ℕ → ℝ} {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ u ∈ U, ∀ M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)),
      (Qfit n (n - (matchingVerts M).card) u)⁻¹ ≤ Q)
    (hK : ∀ u ∈ U, 1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2
      + 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Q / (pr u * (n.choose u : ℝ)) ≤ Kf u)
    {t : ℕ} (ht : t ≤ m0 n p) {ω : Multiset ℕ → ℝ} (hω : ∀ m, 0 ≤ ω m) :
    ∑ M ∈ mt n U t, ω (prof M) * twoG pr l M₁ M
      ≤ ∑ M ∈ mt n U t, ω (prof M) * (prG pr M * ∏ W ∈ M, Kf W.card) := by
  have ha := S.a_nat
  have hroom := S.room
  have hUpos : ∀ u ∈ U, 1 ≤ u ∧ u ≤ v3ACut n p := fun u hu => by
    have := hU hu; simp only [sz, Finset.mem_insert, Finset.mem_singleton] at this; omega
  have hKnn : ∀ u ∈ U, 0 ≤ Kf u := fun u hu => by
    refine le_trans ?_ (hK u hu)
    have := hpr u
    positivity
  induction t generalizing ω with
  | zero =>
    refine Finset.sum_le_sum fun M hM => ?_
    have hM0 : M = ∅ := Finset.card_eq_zero.mp (mem_mt.mp hM).2.2
    subst hM0
    have e : twoG pr l M₁ (∅ : Finset (Finset (Fin n))) = 1 := by
      unfold twoG psi
      simp [prG, matchingVerts]
    rw [e]; simp [prG]
  | succ t ih =>
    have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ ht0
    rw [sum_mt_succ_eq, sum_mt_succ_eq]
    -- the profile function one level down
    let ω' : Multiset ℕ → ℝ := fun m => ∑ u ∈ U,
      ω (u ::ₘ m) * (pr u * ((n - m.sum).choose u : ℝ) * Kf u)
    have hω' : ∀ m, 0 ≤ ω' m := fun m => Finset.sum_nonneg fun u hu =>
      mul_nonneg (hω _) (mul_nonneg (mul_nonneg (hpr u).le (Nat.cast_nonneg _)) (hKnn u hu))
    have hih := ih (by omega) hω'
    have hset : ∀ M : Finset (Finset (Fin n)), ∀ u ∈ U,
        ((setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W)).filter (fun W => W.card = u)
          = (matchingVerts M)ᶜ.powersetCard u := by
      intro M u hu
      rw [← fits_eq (hUpos u hu).1]
      ext W
      simp only [Finset.mem_filter, mem_setsOf, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨h3 ▸ hu, h2⟩, h3⟩
    have hsplit : ∀ M : Finset (Finset (Fin n)), ∀ f : Finset (Fin n) → ℝ,
        ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W), f W
          = ∑ u ∈ U, ∑ W ∈ (matchingVerts M)ᶜ.powersetCard u, f W := by
      intro M f
      rw [← Finset.sum_fiberwise_of_maps_to (t := U) (g := Finset.card)
        fun W hW => mem_setsOf.mp (Finset.mem_filter.mp hW).1]
      exact Finset.sum_congr rfl fun u hu => by rw [hset M u hu]
    have hnotin : ∀ (M : Finset (Finset (Fin n))) (u : ℕ), u ∈ U → ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u,
        W ∉ M ∧ W.card = u := by
      intro M u hu W hW
      rw [← hset M u hu] at hW
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hW
      exact ⟨(Finset.mem_filter.mp h2).2.1, h3⟩
    -- right side
    have hR : ∑ M ∈ mt n U t, ω' (prof M) * (prG pr M * ∏ W ∈ M, Kf W.card)
        = ∑ M ∈ mt n U t, ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
            ω (prof (insert W M)) * (prG pr (insert W M) * ∏ V ∈ insert W M, Kf V.card) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      obtain ⟨-, m2, -⟩ := mem_mt.mp hM
      rw [hsplit]
      simp only [ω']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have h2 : ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u,
          ω (prof (insert W M)) * (prG pr (insert W M) * ∏ V ∈ insert W M, Kf V.card)
            = ω (u ::ₘ prof M) * (pr u * prG pr M * (Kf u * ∏ V ∈ M, Kf V.card)) := by
        intro W hW
        obtain ⟨h3, h4⟩ := hnotin M u hu W hW
        unfold prG
        rw [prof_insert h3, Finset.prod_insert h3, Finset.prod_insert h3, h4]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_compl,
        Fintype.card_fin, nsmul_eq_mul, prof_sum m2]
      ring
    rw [← hR]
    refine le_trans ?_ hih
    refine Finset.sum_le_sum fun M hM => ?_
    obtain ⟨m1, m2, m3⟩ := mem_mt.mp hM
    have hMΛ : M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)) := by
      have := mt_sub (n := n) (p := p) (U := U) hU (show t ≤ m0 n p by omega) hM
      exact this
    have hVM : (matchingVerts M).card ≤ v3ACut n p * m0 n p :=
      (matchingVerts_card_le fun W hW => card_le_of_mem_labels ((mem_matchingsIn_iff.mp hMΛ).1 hW)).trans
        (Nat.mul_le_mul_left _ (by omega))
    have e0 : v3ACut n p * (m0 n p + 1) = v3ACut n p * m0 n p + v3ACut n p := by ring
    have hV2 : 2 * (matchingVerts M).card ≤ n := by omega
    have htwo : 0 ≤ twoG pr l M₁ M := by
      unfold twoG
      have := (prG_pos hpr M).le
      have := (prG_pos hpr (M ∩ M₁)).le
      positivity
    rw [hsplit]
    simp only [ω']
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    obtain ⟨u1, u2⟩ := hUpos u hu
    have hun : 20 * u ≤ n := by
      have h2 := S.s0_sq_le
      have h3 := S.s0_big
      have h4 : (v3ACut n p : ℝ) ≤ 2 * v3S0 n p := by linarith [S.aCut_loc.2.1, S.s0_bigH]
      have h5 : (20 : ℝ) * u ≤ n := by
        have : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast u2
        nlinarith
      exact_mod_cast h5
    have hlu : l * (8 * u) ≤ 1 := by
      refine le_trans ?_ hl
      have : (u : ℝ) ≤ v3ACut n p := by exact_mod_cast u2
      gcongr
    have hpu : 0 < pr u := hpr u
    -- the factor for one added set
    have h2 : ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u,
        ω (prof (insert W M)) * twoG pr l M₁ (insert W M)
          ≤ ω (u ::ₘ prof M) * twoG pr l M₁ M * (pr u
            * Real.exp (l * (psi (matchingVerts M₁) (insert W M) - psi (matchingVerts M₁) M))
            + (if W ∈ M₁ then 3 else 0)) := by
      intro W hW
      obtain ⟨h3, h4⟩ := hnotin M u hu W hW
      have h5 := (psi_step (matchingVerts M₁) u1 hV2 hun).2 W hW
      set E := Real.exp (l * (psi (matchingVerts M₁) (insert W M) - psi (matchingVerts M₁) M)) with hE
      have hE3 : E ≤ 3 := by
        have h6 : l * (psi (matchingVerts M₁) (insert W M) - psi (matchingVerts M₁) M) ≤ 1 := by
          refine le_trans ?_ hlu
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h5) hl0
        exact (Real.exp_le_exp.mpr h6).trans (by linarith [Real.exp_one_lt_d9])
      have hE0 : 0 < E := Real.exp_pos _
      have e1 : Real.exp (l * psi (matchingVerts M₁) (insert W M))
          = Real.exp (l * psi (matchingVerts M₁) M) * E := by rw [hE, ← Real.exp_add]; congr 1; ring
      have e2 : prG pr (insert W M) = pr u * prG pr M := by
        unfold prG; rw [Finset.prod_insert h3, h4]
      rw [prof_insert h3, h4, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hω _)
      unfold twoG at htwo ⊢
      rw [e1, e2]
      by_cases h7 : W ∈ M₁
      · have e3 : prG pr (insert W M ∩ M₁) = pr u * prG pr (M ∩ M₁) := by
          rw [Finset.insert_inter_of_mem h7]
          have : W ∉ M ∩ M₁ := fun h => h3 (Finset.mem_inter.mp h).1
          unfold prG; rw [Finset.prod_insert this, h4]
        rw [e3, ite_eq_left h7]
        have hq := (prG_pos hpr (M ∩ M₁)).ne'
        calc _ = prG pr M * (prG pr (M ∩ M₁))⁻¹ * Real.exp (l * psi (matchingVerts M₁) M) * E := by
              field_simp
          _ ≤ prG pr M * (prG pr (M ∩ M₁))⁻¹ * Real.exp (l * psi (matchingVerts M₁) M)
              * (pr u * E + 3) := by
              refine mul_le_mul_of_nonneg_left ?_ htwo
              have := mul_pos hpu hE0; linarith
      · rw [Finset.insert_inter_of_notMem h7, ite_eq_right h7, add_zero]
        refine le_of_eq ?_; ring
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 := psi_exp_step (matchingVerts M₁) u1 hV2 hun hl0 hlu
    have h4 : ∑ W ∈ (matchingVerts M)ᶜ.powersetCard u, (if W ∈ M₁ then (3 : ℝ) else 0)
        ≤ 3 * ((M₁.filter fun W => W.card = u).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      gcongr
      intro W hW
      obtain ⟨h5, h6⟩ := Finset.mem_filter.mp hW
      exact Finset.mem_filter.mpr ⟨h6, (Finset.mem_powersetCard.mp h5).2⟩
    have hrhs : ω (u ::ₘ prof M) * (pr u * ((n - (prof M).sum).choose u : ℝ) * Kf u)
          * twoG pr l M₁ M
        = ω (u ::ₘ prof M) * twoG pr l M₁ M
          * (pr u * ((n - (matchingVerts M).card).choose u : ℝ) * Kf u) := by
      rw [prof_sum m2]; ring
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hω _) htwo)
    -- `p_u C(v, u) = Q_u μ_u`
    obtain ⟨hq0, -, hun'⟩ := S.Q_pos hMΛ u2
    have hmu : 0 < pr u * (n.choose u : ℝ) := mul_pos (hpr u) (by exact_mod_cast Nat.choose_pos hun')
    have h5 : pr u * ((n - (matchingVerts M).card).choose u : ℝ)
        = Qfit n (n - (matchingVerts M).card) u * (pr u * (n.choose u : ℝ)) := by
      have hQe := Qfit_eq (x := n - (matchingVerts M).card) hun' S.hp1
      have hch : (n.choose u : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hun').ne'
      have h1p : (1 - p) ^ (u.choose 2) ≠ 0 := (pow_pos (by linarith [S.hp1]) _).ne'
      rw [hQe]; unfold v3Mu; field_simp
    set X := pr u * ((n - (matchingVerts M).card).choose u : ℝ) with hX
    have hX0 : 0 < X := by rw [h5]; positivity
    have h6 : 1 ≤ X * (Q / (pr u * (n.choose u : ℝ))) := by
      have h7 := hQ u hu M hMΛ
      rw [h5, mul_div_assoc', le_div_iff₀ hmu]
      have h8 : 1 ≤ Qfit n (n - (matchingVerts M).card) u * Q := by
        have := mul_le_mul_of_nonneg_left h7 hq0.le
        rwa [mul_inv_cancel₀ hq0.ne'] at this
      nlinarith
    set c := ((M₁.filter fun W => W.card = u).card : ℝ) with hc
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hua : (u : ℝ) ^ 2 ≤ (v3ACut n p : ℝ) ^ 2 := by gcongr
    calc _ ≤ pr u * (((n - (matchingVerts M).card).choose u : ℝ) * (1 + 64 * l ^ 2 * u ^ 2))
          + 3 * c := by gcongr
      _ = X * (1 + 64 * l ^ 2 * u ^ 2) + 3 * c * 1 := by rw [hX]; ring
      _ ≤ X * (1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2) + 3 * c * (X * (Q / (pr u * (n.choose u : ℝ)))) := by gcongr
      _ = X * (1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2 + 3 * c * Q / (pr u * (n.choose u : ℝ))) := by ring
      _ ≤ X * Kf u := mul_le_mul_of_nonneg_left (hK u hu) hX0.le

/-! ### The thinned model -/

/-- One marginal layer `u₀`, thinned by `ϑ`, and denser layers `D`. -/
structure Thin (n k : ℕ) (p : ℝ) (u₀ : ℕ) (D : Finset ℕ) (ϑ : ℝ) : Prop where
  hu : u₀ ∈ sz n p
  hD : D ⊆ sz n p
  hnot : u₀ ∉ D
  lo : 1 / (2 * v3L n ^ 40) ≤ ϑ
  hi : ϑ ≤ 1 / v3L n ^ 40
  mid : 4 / 10 * v3L n ≤ Real.log (v3Mu n p u₀)
  dense : ∀ u ∈ D, 149 / 100 * v3L n ≤ Real.log (v3Mu n p u)

/-- Layer probabilities of the thinned model. -/
noncomputable def prT (p : ℝ) (u₀ : ℕ) (ϑ : ℝ) (u : ℕ) : ℝ :=
  if u = u₀ then ϑ * (1 - p) ^ (u.choose 2) else (1 - p) ^ (u.choose 2)

/-- Expectation in the thinned model. -/
noncomputable def ET (n : ℕ) (p : ℝ) (u₀ : ℕ) (D : Finset ℕ) (ϑ : ℝ)
    (f : Finset (Finset (Fin n)) → ℝ) : ℝ :=
  prodExp (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card) f

/-- Number of labels of size `u₀`. -/
noncomputable def cnt {n : ℕ} (u₀ : ℕ) (Y : Finset (Finset (Fin n))) : ℕ := (Y.filter fun W => W.card = u₀).card

section thin

variable {u₀ : ℕ} {D : Finset ℕ} {ϑ : ℝ}

theorem Thin.ϑ_pos (S : SZ n k p) (T : Thin n k p u₀ D ϑ) : 0 < ϑ ∧ ϑ ≤ 1 := by
  have hL := S.L_pos
  have hL1 : (1 : ℝ) ≤ v3L n ^ 40 := one_le_pow₀ (by linarith [S.hL])
  refine ⟨lt_of_lt_of_le (by positivity) T.lo, T.hi.trans ?_⟩
  rw [div_le_one (by positivity)]; exact hL1

theorem prT_pos (S : SZ n k p) (hϑ : 0 < ϑ) (u : ℕ) : 0 < prT p u₀ ϑ u := by
  have : 0 < 1 - p := by linarith [S.hp1]
  unfold prT; split_ifs <;> positivity

theorem prT_le (S : SZ n k p) (hϑ : ϑ ≤ 1) (u : ℕ) : prT p u₀ ϑ u ≤ (1 - p) ^ (u.choose 2) := by
  have : 0 < (1 - p) ^ (u.choose 2) := pow_pos (by linarith [S.hp1]) _
  unfold prT; split_ifs
  · exact mul_le_of_le_one_left this.le hϑ
  · exact le_rfl

theorem ins_sub (T : Thin n k p u₀ D ϑ) : insert u₀ D ⊆ sz n p := Finset.insert_subset T.hu T.hD

theorem sub_labels (T : Thin n k p u₀ D ϑ) : setsOf n (insert u₀ D) ⊆ labels n (v3ACut n p) :=
  setsOf_sub (ins_sub T)

theorem probT (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    Prob01 (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card) := fun W _ =>
  ⟨(prT_pos S (T.ϑ_pos S).1 _).le, (prT_le S (T.ϑ_pos S).2 _).trans (lr_mem S.hp0 S.hp1 W).2⟩

theorem prG_le (S : SZ n k p) (T : Thin n k p u₀ D ϑ) (M : Finset (Finset (Fin n))) :
    prG (prT p u₀ ϑ) M ≤ prM p M :=
  prod_le_real (fun _ _ => (prT_pos S (T.ϑ_pos S).1 _).le) fun _ _ => prT_le S (T.ϑ_pos S).2 _

/-- The mean of the matching sum over the dense layers. -/
noncomputable def J0 (n k : ℕ) (p : ℝ) (D : Finset ℕ) : ℝ :=
  prodExp (setsOf n D) (lr p) (flZ (m0 n p) (wt n k p))

theorem J0_pos (S : SZ n k p) (hD : D ⊆ sz n p) : 0 < J0 n k p D :=
  pe_pos (fun W hW => S.prob01 W (setsOf_sub hD hW)) fun Y => flZ_pos (wt_pos n k p) Y

/-- Annealed weight with exactly `j` labels of size `u₀`. -/
noncomputable def annT (n k : ℕ) (p : ℝ) (u₀ : ℕ) (D : Finset ℕ) (ϑ : ℝ) (j : ℕ) : ℝ :=
  ∑ M ∈ (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => cnt u₀ M = j),
    wt n k p M * prG (prT p u₀ ϑ) M

theorem annT_nonneg (S : SZ n k p) (hϑ : 0 < ϑ) (j : ℕ) : 0 ≤ annT n k p u₀ D ϑ j :=
  Finset.sum_nonneg fun M _ => mul_nonneg (wt_pos _ _ _ _).le (prG_pos (prT_pos S hϑ) M).le

theorem annT_succ (S : SZ n k p) (T : Thin n k p u₀ D ϑ) (j : ℕ) :
    ((j : ℝ) + 1) * annT n k p u₀ D ϑ (j + 1) ≤ 2 * ϑ * dem n k p u₀ * annT n k p u₀ D ϑ j := by
  obtain ⟨t0, t1⟩ := T.ϑ_pos S
  have hd := S.dem_pos u₀
  unfold annT
  set 𝓜 := matchingsIn (m0 n p) (setsOf n (insert u₀ D))
  let g : Finset (Finset (Fin n)) → ℝ := fun M => wt n k p M * prG (prT p u₀ ϑ) M
  have hg : ∀ M, 0 ≤ g M := fun M => mul_nonneg (wt_pos _ _ _ _).le (prG_pos (prT_pos S t0) M).le
  have h1 : ((j : ℝ) + 1) * ∑ M ∈ 𝓜.filter (fun M => cnt u₀ M = j + 1), g M
      = ∑ x ∈ (𝓜.filter (fun M => cnt u₀ M = j + 1)).sigma (fun M => M.filter fun W => W.card = u₀), g x.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have h2 : ((M.filter fun W => W.card = u₀).card : ℝ) = (j : ℝ) + 1 := by
      have := (Finset.mem_filter.mp hM).2
      unfold cnt at this; rw [this]; push_cast; ring
    simp only [Finset.sum_const, nsmul_eq_mul, h2]
  let e : (_ : Finset (Finset (Fin n))) × Finset (Fin n) →
    (_ : Finset (Finset (Fin n))) × Finset (Fin n) := fun x => ⟨x.1.erase x.2, x.2⟩
  have hinj : Set.InjOn e ((𝓜.filter (fun M => cnt u₀ M = j + 1)).sigma
      (fun M => M.filter fun W => W.card = u₀)) := by
    rintro ⟨M₁, W₁⟩ h₁ ⟨M₂, W₂⟩ h₂ he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at h₁ h₂
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨h3, rfl⟩ := he
    have h4 : M₁ = M₂ := by
      rw [← Finset.insert_erase (Finset.mem_filter.mp h₁.2).1, h3,
        Finset.insert_erase (Finset.mem_filter.mp h₂.2).1]
    rw [h4]
  have h2 : ∑ x ∈ (𝓜.filter (fun M => cnt u₀ M = j + 1)).sigma (fun M => M.filter fun W => W.card = u₀), g x.1
      ≤ ∑ M ∈ 𝓜.filter (fun M => cnt u₀ M = j),
        ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u₀).filter (Fits (m0 n p) M), g (insert W M) := by
    rw [Finset.sum_sigma']
    have h3 : ∑ x ∈ (𝓜.filter (fun M => cnt u₀ M = j + 1)).sigma (fun M => M.filter fun W => W.card = u₀), g x.1
        = ∑ y ∈ ((𝓜.filter (fun M => cnt u₀ M = j + 1)).sigma
            (fun M => M.filter fun W => W.card = u₀)).image e, g (insert y.2 y.1) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [e]
      rw [Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1]
    rw [h3]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hM, hW⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hM1, hM2⟩ := Finset.mem_filter.mp hM
    obtain ⟨hW1, hW2⟩ := Finset.mem_filter.mp hW
    obtain ⟨m1, m2, m3⟩ := mem_matchingsIn_iff.mp hM1
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨erase_mem_matchingsIn _ hM1, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW2⟩, ?_, ?_⟩⟩
    · simp only [e]
      unfold cnt at hM2 ⊢
      rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hW1, hW2⟩), hM2,
        Nat.add_sub_cancel]
    · intro U hU
      obtain ⟨hne, hU'⟩ := Finset.mem_erase.mp hU
      exact m2 hU' hW1 hne
    · simp only [e]
      rw [Finset.card_erase_of_mem hW1]
      have : 0 < x.1.card := Finset.card_pos.mpr ⟨_, hW1⟩
      omega
  change ((j : ℝ) + 1) * ∑ M ∈ 𝓜.filter (fun M => cnt u₀ M = j + 1), g M ≤ _
  rw [h1]
  refine h2.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  have hMm := (Finset.mem_filter.mp hM).1
  have hM' : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hMm ⊢
    exact ⟨hMm.1.trans (sub_labels T), hMm.2.1, hMm.2.2.trans S.m0_le_mStar'⟩
  have h4 : ∀ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u₀).filter (Fits (m0 n p) M),
      g (insert W M) = ϑ * prG (prT p u₀ ϑ) M * (lr p W * wt n k p (insert W M)) := by
    intro W hW
    obtain ⟨h5, h6, -⟩ := Finset.mem_filter.mp hW
    have hWc := (Finset.mem_powersetCard.mp h5).2
    have hWM : W ∉ M := fun h => by
      have h7 := h6 W h
      rw [Finset.disjoint_self_iff_empty] at h7
      rw [h7, Finset.card_empty] at hWc
      have h8 := (S.sz_loc T.hu).1; have := S.s_bounds.1; have := S.s0_big; have := S.hH
      have h9 : (u₀ : ℝ) = 0 := by rw [← hWc]; norm_num
      linarith
    simp only [g]
    unfold prG
    rw [Finset.prod_insert hWM]
    unfold lr prT
    rw [hWc, ite_eq_left rfl]; ring
  rw [Finset.sum_congr rfl h4, ← Finset.mul_sum]
  have h5 := S.insert_layer hM' T.hu S.m0_le_mStar'
  have h6 := prG_pos (prT_pos (u₀ := u₀) S t0) M
  calc _ ≤ ϑ * prG (prT p u₀ ϑ) M * (2 * dem n k p u₀ * wt n k p M) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

theorem annT_zero (S : SZ n k p) (T : Thin n k p u₀ D ϑ) : annT n k p u₀ D ϑ 0 = J0 n k p D := by
  have h1 : (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => cnt u₀ M = 0)
      = matchingsIn (m0 n p) (setsOf n D) := by
    ext M
    rw [Finset.mem_filter, mem_matchingsIn_iff, mem_matchingsIn_iff]
    have h2 : (M ⊆ setsOf n (insert u₀ D) ∧ cnt u₀ M = 0) ↔ M ⊆ setsOf n D := by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · rintro ⟨h3, h4⟩ W hW
        have h6 := mem_setsOf.mp (h3 hW)
        exact mem_setsOf.mpr ((Finset.mem_insert.mp h6).resolve_left (h4 hW))
      · intro h3
        refine ⟨fun W hW => mem_setsOf.mpr (Finset.mem_insert_of_mem (mem_setsOf.mp (h3 hW))),
          fun W hW h4 => T.hnot (h4 ▸ mem_setsOf.mp (h3 hW))⟩
    tauto
  have := S.hk
  unfold annT J0 flZ
  rw [h1]
  have h3 : ∀ Y ⊆ setsOf n D, ∑ M ∈ matchingsIn (m0 n p) Y, wt n k p M
      = ∑ M ∈ matchingsIn (m0 n p) (setsOf n D), wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := by
    intro Y hY
    refine Finset.sum_subset_zero_on_sdiff (matchingsIn_mono_fl hY) (fun M hM => ?_) fun M hM => ?_
    · obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp hM
      have : ¬ M ⊆ Y := fun h => h5 (mem_matchingsIn_iff.mpr ⟨h, (mem_matchingsIn_iff.mp h4).2⟩)
      rw [ite_eq_right this, mul_zero]
    · rw [ite_eq_left (mem_matchingsIn_iff.mp hM).1, mul_one]
  rw [pe_congr h3, pe_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMD := (mem_matchingsIn_iff.mp hM).1
  rw [pe_mul, pe_superset hMD]
  congr 1
  unfold prG
  refine Finset.prod_congr rfl fun W hW => ?_
  have hne : W.card ≠ u₀ := fun h => T.hnot (h ▸ mem_setsOf.mp (hMD hW))
  unfold prT lr; rw [ite_eq_right hne]

theorem annT_le (S : SZ n k p) (T : Thin n k p u₀ D ϑ) (j : ℕ) :
    annT n k p u₀ D ϑ j ≤ (2 * ϑ * dem n k p u₀) ^ j / (j.factorial : ℝ) * J0 n k p D := by
  obtain ⟨t0, -⟩ := T.ϑ_pos S
  have hd := S.dem_pos u₀
  induction j with
  | zero => rw [annT_zero S T]; simp
  | succ j ih =>
    have h1 := annT_succ S T j
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [mul_comm, ← le_div_iff₀ hj] at h1
    refine h1.trans ?_
    calc _ ≤ 2 * ϑ * dem n k p u₀ * ((2 * ϑ * dem n k p u₀) ^ j / (j.factorial : ℝ) * J0 n k p D) / ((j : ℝ) + 1) := by
          gcongr
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- The bound on the number of marginal labels in a matching. -/
noncomputable def bT (n : ℕ) : ℕ := ⌈(n : ℝ) / v3L n ^ 30⌉₊

theorem thin_nums (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    0 < 2 * ϑ * dem n k p u₀ ∧ 2 * ϑ * dem n k p u₀ ≤ 80 * n / v3L n ^ 40 ∧
    (n : ℝ) / v3L n ^ 30 ≤ bT n ∧ (bT n : ℝ) ≤ n / v3L n ^ 30 + 1 ∧
      10 * (2 * ϑ * dem n k p u₀) ≤ bT n ∧ Real.exp (99 / 100 * v3L n) ≤ n / v3L n ^ 30 := by
  obtain ⟨t0, -⟩ := T.ϑ_pos S
  have hd := S.dem_pos u₀
  have hn := S.n_pos
  have hL := S.L_pos
  have hL1 := S.hL
  have h1 : dem n k p u₀ ≤ 40 * n := by have := S.dem_le_n (k := k) T.hu; rwa [S.exp_L] at this
  have h2 : 2 * ϑ * dem n k p u₀ ≤ 80 * n / v3L n ^ 40 := by
    calc _ ≤ 2 * (1 / v3L n ^ 40) * (40 * n) := by gcongr; exact T.hi
      _ = _ := by ring
  have h3 := Nat.le_ceil ((n : ℝ) / v3L n ^ 30)
  refine ⟨by positivity, h2, h3, (Nat.ceil_lt_add_one (by positivity)).le, ?_, ?_⟩
  · refine le_trans ?_ h3
    calc 10 * (2 * ϑ * dem n k p u₀) ≤ 10 * (80 * n / v3L n ^ 40) := by gcongr
      _ = 800 / v3L n ^ 10 * (n / v3L n ^ 30) := by field_simp; norm_num
      _ ≤ 1 * (n / v3L n ^ 30) := by
          gcongr
          rw [div_le_one (by positivity)]
          have : v3L n ≤ v3L n ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
          linarith
      _ = _ := one_mul _
  · rw [le_div_iff₀ (by positivity)]
    calc _ ≤ Real.exp (99 / 100 * v3L n) * Real.exp (v3L n / 10 ^ 20) := by
          gcongr; exact S.Lpow (by norm_num)
      _ ≤ _ := by rw [← Real.exp_add, ← S.exp_L]; exact Real.exp_le_exp.mpr (by linarith)

/-- Annealed weight with at most `bT` marginal labels. -/
noncomputable def annL (n k : ℕ) (p : ℝ) (u₀ : ℕ) (D : Finset ℕ) (ϑ : ℝ) : ℝ :=
  ∑ M ∈ (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => cnt u₀ M ≤ bT n),
    wt n k p M * prG (prT p u₀ ϑ) M

theorem annL_le (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    annL n k p u₀ D ϑ ≤ Real.exp (2 * ϑ * dem n k p u₀) * J0 n k p D := by
  obtain ⟨x0, -⟩ := thin_nums S T
  have hJ := J0_pos (k := k) S T.hD
  unfold annL
  have hmaps : ∀ M ∈ (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => cnt u₀ M ≤ bT n),
      cnt u₀ M ∈ Finset.range (bT n + 1) := fun M hM =>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hM).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1 : ∀ j ∈ Finset.range (bT n + 1),
      ∑ M ∈ ((matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => cnt u₀ M ≤ bT n)).filter
        (fun M => cnt u₀ M = j), wt n k p M * prG (prT p u₀ ϑ) M
      ≤ (2 * ϑ * dem n k p u₀) ^ j / (j.factorial : ℝ) * J0 n k p D := by
    intro j _
    refine le_trans ?_ (annT_le S T j)
    unfold annT
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) fun M _ _ =>
      mul_nonneg (wt_pos _ _ _ _).le (prG_pos (prT_pos S (T.ϑ_pos S).1) M).le
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h3).1, h4⟩
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg x0.le _) hJ.le

theorem annH_le (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    ∑ M ∈ (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => ¬ cnt u₀ M ≤ bT n),
      wt n k p M * prG (prT p u₀ ϑ) M ≤ Real.exp (-(bT n : ℝ)) * J0 n k p D := by
  obtain ⟨x0, -, -, -, x4, -⟩ := thin_nums S T
  have hJ := J0_pos (k := k) S T.hD
  set x := 2 * ϑ * dem n k p u₀
  have hmaps : ∀ M ∈ (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => ¬ cnt u₀ M ≤ bT n),
      cnt u₀ M ∈ Finset.Ioc (bT n) (bT n + m0 n p) := fun M hM => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hM
    have h3 : cnt u₀ M ≤ m0 n p := (Finset.card_filter_le _ _).trans (mem_matchingsIn_iff.mp h1).2.2
    exact Finset.mem_Ioc.mpr ⟨not_le.mp h2, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1 : ∀ j ∈ Finset.Ioc (bT n) (bT n + m0 n p),
      ∑ M ∈ ((matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => ¬ cnt u₀ M ≤ bT n)).filter
        (fun M => cnt u₀ M = j), wt n k p M * prG (prT p u₀ ϑ) M
      ≤ (3 / 10 : ℝ) ^ j * J0 n k p D := by
    intro j hj
    have hj1 := (Finset.mem_Ioc.mp hj).1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have h2 : annT n k p u₀ D ϑ j ≤ (3 / 10 : ℝ) ^ j * J0 n k p D := by
      refine (annT_le S T j).trans (mul_le_mul_of_nonneg_right ?_ hJ.le)
      have h3 : x ≤ 1 / 10 * j := by
        have : (bT n : ℝ) ≤ j := by exact_mod_cast hj1.le
        linarith
      have h4 : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp 1 ^ j := by
        rw [← Real.exp_natCast_mul, mul_one]
        exact Real.pow_div_factorial_le_exp (j : ℝ) hj0.le j
      calc x ^ j / (j.factorial : ℝ) ≤ (1 / 10 * j) ^ j / (j.factorial : ℝ) := by gcongr
        _ = (1 / 10) ^ j * ((j : ℝ) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring
        _ ≤ (1 / 10) ^ j * Real.exp 1 ^ j := by gcongr
        _ = (1 / 10 * Real.exp 1) ^ j := by rw [mul_pow]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
    refine le_trans ?_ h2
    unfold annT
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) fun M _ _ =>
      mul_nonneg (wt_pos _ _ _ _).le (prG_pos (prT_pos S (T.ϑ_pos S).1) M).le
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h3).1, h4⟩
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hJ.le
  have h5 : ∀ N, ∑ j ∈ Finset.Ioc (bT n) (bT n + N), (3 / 10 : ℝ) ^ j
      ≤ (3 / 10 : ℝ) ^ bT n - (3 / 10 : ℝ) ^ (bT n + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
      have h6 : (0 : ℝ) < (3 / 10 : ℝ) ^ (bT n + N) := by positivity
      have h7 : (3 / 10 : ℝ) ^ (bT n + N + 1) = 3 / 10 * (3 / 10 : ℝ) ^ (bT n + N) := by rw [pow_succ]; ring
      rw [h7]; linarith
  refine (h5 _).trans ?_
  have h6 : (0 : ℝ) < (3 / 10 : ℝ) ^ (bT n + m0 n p) := by positivity
  have h7 : (3 / 10 : ℝ) ^ bT n ≤ Real.exp (-(bT n : ℝ)) := by
    have h8 : Real.exp (-(bT n : ℝ)) = Real.exp (-1) ^ bT n := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [h8]
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  linarith

/-! ### Denominator and exponents -/

theorem Qm0 (S : SZ n k p) : ∀ u ≤ v3ACut n p, ∀ M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)),
    (Qfit n (n - (matchingVerts M).card) u)⁻¹ ≤ Real.exp (1 / 500 * v3L n) := by
  intro u hu M hM
  obtain ⟨hMΛ, -, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hVM : (matchingVerts M).card ≤ v3ACut n p * m0 n p :=
    (matchingVerts_card_le fun W hW => card_le_of_mem_labels (hMΛ hW)).trans (Nat.mul_le_mul_left _ hMc)
  obtain ⟨h1, h2⟩ := S.Qinv_le hu
  refine le_trans (inv_anti₀ h1 ?_) (h2.trans (le_of_eq ?_))
  · unfold Qfit
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Nat.descFactorial_le _ (Nat.sub_le_sub_left hVM _)
  · congr 1; ring

/-- The loss in the denominator. -/
noncomputable def sT (n : ℕ) : ℝ := 4 * 10 ^ 5 * Real.exp (52 / 100 * v3L n) + v3L n ^ 2

theorem densT (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    prodExp (setsOf n D) (lr p) (fun Y => if Real.log (J0 n k p D) - sT n
        ≤ Real.log (flZ (m0 n p) (wt n k p) Y) then (0 : ℝ) else 1) ≤ Real.exp (-(v3L n ^ 2)) := by
  have hL := S.hL
  set η : ℝ := 80 * Real.exp (-(48 / 100 * v3L n)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (48 / 100 * v3L n)]
  have hpf : ∀ u ∈ D, Real.exp (price n k p u) - 1 ≤ η := by
    intro u hu
    have huS := T.hD hu
    have hmu := S.mu_pos ((sz_le huS).trans S.aCut_loc.2.2.2)
    have h1 := (S.price_factor (k := k) huS).1
    have h2 := S.dem_le_n (k := k) huS
    have h3 : Real.exp (149 / 100 * v3L n) ≤ v3Mu n p u := (Real.le_log_iff_exp_le hmu).mp (T.dense u hu)
    refine h1.trans ?_
    rw [rho_eq]
    calc _ ≤ 2 * (40 * Real.exp (v3L n) / Real.exp (149 / 100 * v3L n)) * Real.exp (v3L n / 500) := by gcongr
      _ = 80 * Real.exp (v3L n + v3L n / 500 - 149 / 100 * v3L n) := by
          rw [Real.exp_sub, Real.exp_add]; ring
      _ ≤ _ := by rw [hη]; gcongr; linarith
  have H := S.dens T.hD hη1 hη0 hpf (le_refl (m0 n p))
  have h1 := (H.tail (v3L n ^ 2)).1
  refine le_trans (pe_mono (fun W hW => S.prob01 W (setsOf_sub T.hD hW)) fun Y _ => ?_) h1
  have hK : 2 * ∑ u ∈ D, dem n k p u ≤ 240 * Real.exp (v3L n) := by
    have hc3 : (D.card : ℝ) ≤ 3 := by
      have := (Finset.card_le_card T.hD).trans (show (sz n p).card ≤ 3 from Finset.card_le_three)
      exact_mod_cast this
    have : ∑ u ∈ D, dem n k p u ≤ D.card * (40 * Real.exp (v3L n)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun u hu => S.dem_le_n (T.hD hu)
    have := Real.exp_pos (v3L n)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hη0
  have h3 : η * (240 * Real.exp (v3L n)) = 19200 * Real.exp (52 / 100 * v3L n) := by
    rw [hη]
    have : Real.exp (52 / 100 * v3L n) = Real.exp (-(48 / 100 * v3L n)) * Real.exp (v3L n) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hE := Real.exp_pos (52 / 100 * v3L n)
  by_cases h4 : Real.log (J0 n k p D) - sT n ≤ Real.log (flZ (m0 n p) (wt n k p) Y)
  · rw [ite_eq_left h4]; split_ifs <;> norm_num
  · rw [ite_eq_right h4, ite_eq_right]
    intro h5
    apply h4
    refine le_trans ?_ h5
    unfold sT J0; linarith

theorem expoT (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    2 * sT n - lam n p * sgm n p + (n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (1 / 500 * v3L n) / Real.exp (149 / 100 * v3L n))
          + 3 * v3L n * bT n) + 2 * (2 * ϑ * dem n k p u₀) ≤ -(v3L n ^ 2) ∧ sT n - bT n ≤ -(v3L n ^ 2) := by
  have hL := S.hL
  have hL0 := S.L_pos
  have hn := S.n_pos
  have har : (10 : ℝ) ≤ v3ACut n p := by exact_mod_cast S.a_nat
  have ha3 := S.a_le_cube
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := thin_nums S T
  have hdl : 2 * ϑ * dem n k p u₀ ≤ bT n := by linarith
  set L := v3L n with hLd
  set a : ℝ := (v3ACut n p : ℝ)
  set E := Real.exp (52 / 100 * L) with hE
  set V := (n : ℝ) / L ^ 30 with hV
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hnE : (n : ℝ) = Real.exp L := S.exp_L.symm
  have hLE : L ^ 10 ≤ E := (S.Lpow (i := 10) (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith))
  -- `E L¹⁰ ≤ V`
  have hEV : L ^ 10 * E ≤ V := by
    refine le_trans ?_ x5
    calc L ^ 10 * E ≤ Real.exp (L / 10 ^ 20) * E := by gcongr; exact S.Lpow (by norm_num)
      _ = Real.exp (L / 10 ^ 20 + 52 / 100 * L) := by rw [hE, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hgain : lam n p * sgm n p - n * (64 * lam n p ^ 2 * a ^ 2) = n / (1024 * a ^ 4 * L ^ 2) := by
    unfold lam sgm
    change 1 / (256 * a ^ 3 * L) * (n / (2 * a * L)) - n * (64 * (1 / (256 * a ^ 3 * L)) ^ 2 * a ^ 2) = _
    field_simp; norm_num
  have hG : L ^ 15 * V ≤ n / (1024 * a ^ 4 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 1024 * a ^ 4 * L ^ 2 ≤ L ^ 15 := by
      calc _ ≤ 1024 * (L ^ 3) ^ 4 * L ^ 2 := by gcongr
        _ = 1024 * L ^ 14 := by ring
        _ ≤ L * L ^ 14 := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ L ^ 15 * V * L ^ 15 := by gcongr
      _ = n := by rw [hV]; field_simp
  have l2 : (n : ℝ) * (3 * n * Real.exp (1 / 500 * L) / Real.exp (149 / 100 * L)) ≤ 3 * E := by
    rw [hnE, hE]
    have : Real.exp L * (3 * Real.exp L * Real.exp (1 / 500 * L) / Real.exp (149 / 100 * L))
        = 3 * Real.exp (L + L + 1 / 500 * L - 149 / 100 * L) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_add]; ring
    rw [this]; gcongr; linarith
  have b1 : L ^ 2 ≤ E := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hLE
  have hs : sT n ≤ 5 * 10 ^ 5 * E := by unfold sT; linarith
  have hL10 : L ≤ L ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hEV2 : 10 ^ 20 * E ≤ V := by
    refine le_trans ?_ hEV; gcongr; linarith
  have hV1 : 1 ≤ V := by linarith
  have e : (n : ℝ) * (64 * lam n p ^ 2 * a ^ 2 + 3 * n * Real.exp (1 / 500 * L) / Real.exp (149 / 100 * L))
      = n * (64 * lam n p ^ 2 * a ^ 2)
        + n * (3 * n * Real.exp (1 / 500 * L) / Real.exp (149 / 100 * L)) := by ring
  constructor
  · rw [e]
    have h5 : 3 * L * bT n ≤ 6 * L * V := by nlinarith
    have h6 : (6 * L + 10) * V ≤ L ^ 15 * V := by
      gcongr
      have h7 : L ^ 2 ≤ L ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    nlinarith
  · linarith

/-! ### Two draws from the thinned list -/

theorem innerT (S : SZ n k p) (T : Thin n k p u₀ D ϑ) {M₁ : Finset (Finset (Fin n))}
    (hM₁ : M₁ ∈ matchingsIn (m0 n p) (setsOf n (insert u₀ D))) :
    ∑ M₂ ∈ (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => cnt u₀ M ≤ bT n),
        wt n k p M₂ * twoG (prT p u₀ ϑ) (lam n p) M₁ M₂
      ≤ Real.exp (n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (1 / 500 * v3L n) / Real.exp (149 / 100 * v3L n))
          + 3 * v3L n * bT n) * annL n k p u₀ D ϑ := by
  obtain ⟨t0, t1⟩ := T.ϑ_pos S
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
      + 3 * n * Real.exp (1 / 500 * v3L n) / Real.exp (149 / 100 * v3L n) with hx
  have hx0 : 0 ≤ x := by positivity
  have hsmall : 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2 ≤ 1 := by
    have h1 : l * (8 * v3ACut n p) * (l * (8 * v3ACut n p)) ≤ 1 * 1 :=
      mul_le_mul hla hla (by positivity) (by norm_num)
    calc _ = l * (8 * v3ACut n p) * (l * (8 * v3ACut n p)) := by ring
      _ ≤ _ := by linarith
  let Kf : ℕ → ℝ := fun u => if u = u₀ then Real.exp (3 * v3L n) else 1 + x
  have hK : ∀ u ∈ insert u₀ D, 1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2
      + 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Real.exp (1 / 500 * v3L n)
        / (prT p u₀ ϑ u * (n.choose u : ℝ)) ≤ Kf u := by
    intro u hu
    have huS := ins_sub T hu
    have hmu := S.mu_pos ((sz_le huS).trans S.aCut_loc.2.2.2)
    simp only [Kf]
    split_ifs with h
    · have e1 : prT p u₀ ϑ u * (n.choose u : ℝ) = ϑ * v3Mu n p u := by
        unfold prT v3Mu; rw [ite_eq_left h]; ring
      have h1 : 1 ≤ Real.exp (1 / 10 * v3L n) * (ϑ * v3Mu n p u) := by
        have h2 : Real.exp (4 / 10 * v3L n) ≤ v3Mu n p u := by
          rw [h] at hmu ⊢; exact (Real.le_log_iff_exp_le hmu).mp T.mid
        have h3 : 2 * v3L n ^ 40 ≤ Real.exp (1 / 10 * v3L n) := by
          have h4 := S.Lpow (i := 41) (by norm_num)
          refine le_trans ?_ (h4.trans (Real.exp_le_exp.mpr (by linarith)))
          have : v3L n ^ 41 = v3L n * v3L n ^ 40 := by ring
          rw [this]; gcongr; linarith
        have h4 : 1 ≤ 2 * v3L n ^ 40 * ϑ := by
          have := T.lo; rw [div_le_iff₀ (by positivity)] at this; linarith
        have h5 : 1 ≤ v3Mu n p u := (Real.one_le_exp (by positivity)).trans h2
        calc (1 : ℝ) ≤ 2 * v3L n ^ 40 * ϑ * 1 := by linarith
          _ ≤ Real.exp (1 / 10 * v3L n) * ϑ * v3Mu n p u := by gcongr
          _ = _ := by ring
      have hpos : 0 < ϑ * v3Mu n p u := by positivity
      have h2 : 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Real.exp (1 / 500 * v3L n)
            / (prT p u₀ ϑ u * (n.choose u : ℝ)) ≤ 3 * Real.exp (v3L n) * Real.exp (v3L n) := by
        rw [e1, div_le_iff₀ hpos]
        have h3 := hcard u
        rw [← S.exp_L] at h3
        have h4 : Real.exp (1 / 500 * v3L n) * Real.exp (1 / 10 * v3L n) ≤ Real.exp (v3L n) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc _ ≤ 3 * Real.exp (v3L n) * Real.exp (1 / 500 * v3L n) * 1 := by rw [mul_one]; gcongr
          _ ≤ 3 * Real.exp (v3L n) * Real.exp (1 / 500 * v3L n)
              * (Real.exp (1 / 10 * v3L n) * (ϑ * v3Mu n p u)) := by gcongr
          _ = 3 * Real.exp (v3L n) * (Real.exp (1 / 500 * v3L n) * Real.exp (1 / 10 * v3L n))
              * (ϑ * v3Mu n p u) := by ring
          _ ≤ _ := by gcongr
      have e : Real.exp (3 * v3L n) = Real.exp (v3L n) * Real.exp (v3L n) * Real.exp (v3L n) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 := Real.add_one_le_exp (v3L n)
      rw [e]
      have h4 : 1 ≤ Real.exp (v3L n) * Real.exp (v3L n) := by nlinarith
      nlinarith
    · have huD : u ∈ D := (Finset.mem_insert.mp hu).resolve_left h
      have e1 : prT p u₀ ϑ u * (n.choose u : ℝ) = v3Mu n p u := by
        unfold prT v3Mu; rw [ite_eq_right h]; ring
      have h1 : Real.exp (149 / 100 * v3L n) ≤ v3Mu n p u := (Real.le_log_iff_exp_le hmu).mp (T.dense u huD)
      have h2 : 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Real.exp (1 / 500 * v3L n)
          / (prT p u₀ ϑ u * (n.choose u : ℝ))
          ≤ 3 * n * Real.exp (1 / 500 * v3L n) / Real.exp (149 / 100 * v3L n) := by
        rw [e1]; have := hcard u; gcongr
      rw [hx]; linarith
  let om : Multiset ℕ → ℝ := fun m => if m.count u₀ ≤ bT n then
    Real.exp (v3SInt (cap n p) (v3q p) (n - m.sum) (k - m.card)) else 0
  have homp : ∀ M : Finset (Finset (Fin n)), (M : Set (Finset (Fin n))).PairwiseDisjoint id →
      om (prof M) = if cnt u₀ M ≤ bT n then wt n k p M else 0 := by
    intro M hM
    simp only [om]; unfold wt
    have h1 : (prof M).count u₀ = cnt u₀ M := by
      unfold prof cnt
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun W _ => eq_comm
    have h2 : (prof M).card = M.card := by unfold prof; rw [Multiset.card_map]; rfl
    rw [h1, h2, prof_sum hM]
  have hsplit : ∀ g : Finset (Finset (Fin n)) → ℝ,
      ∑ M ∈ (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => cnt u₀ M ≤ bT n),
        wt n k p M * g M
      = ∑ t ∈ Finset.range (m0 n p + 1), ∑ M ∈ mt n (insert u₀ D) t, om (prof M) * g M := by
    intro g
    rw [Finset.sum_filter]
    have hmaps : ∀ M ∈ matchingsIn (m0 n p) (setsOf n (insert u₀ D)), M.card ∈ Finset.range (m0 n p + 1) :=
      fun M hM => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (mem_matchingsIn_iff.mp hM).2.2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hset : (matchingsIn (m0 n p) (setsOf n (insert u₀ D))).filter (fun M => M.card = t)
        = mt n (insert u₀ D) t := by
      ext M
      rw [Finset.mem_filter, mem_matchingsIn_iff, mem_mt]
      constructor
      · rintro ⟨⟨a, b, -⟩, d⟩; exact ⟨a, b, d⟩
      · rintro ⟨a, b, d⟩; exact ⟨⟨a, b, by omega⟩, d⟩
    rw [hset]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [homp M (mem_mt.mp hM).2.1]
    split_ifs <;> ring
  have hω : ∀ m, 0 ≤ om m := fun m => by simp only [om]; split_ifs <;> positivity
  rw [hsplit]
  have h1 := Finset.sum_le_sum fun t (ht : t ∈ Finset.range (m0 n p + 1)) =>
    S.two_copyG (U := insert u₀ D) (ins_sub T) (prT_pos S t0) M₁ hl0 hla (Kf := Kf)
      (Real.exp_pos (1 / 500 * v3L n)).le
      (fun u hu M hM => S.Qm0 u (sz_le (ins_sub T hu)) M hM) hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hω
  refine h1.trans ?_
  rw [← hsplit]
  unfold annL
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  obtain ⟨hM1, hM2⟩ := Finset.mem_filter.mp hM
  have hMc2 := (mem_matchingsIn_iff.mp hM1).2.2
  have hw := wt_pos n k p M
  have hpM := prG_pos (prT_pos (u₀ := u₀) S t0) M
  have hprod : ∏ W ∈ M, Kf W.card ≤ Real.exp (n * x + 3 * v3L n * bT n) := by
    calc _ ≤ ∏ W ∈ M, Real.exp (x + if W.card = u₀ then 3 * v3L n else 0) := by
          refine prod_le_real (fun W _ => ?_) fun W _ => ?_
          · simp only [Kf]; split_ifs <;> positivity
          · simp only [Kf]; split_ifs
            · exact Real.exp_le_exp.mpr (by linarith)
            · rw [add_zero]; linarith [Real.add_one_le_exp x]
      _ = Real.exp (M.card * x + cnt u₀ M * (3 * v3L n)) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have a1 : (M.card : ℝ) ≤ n := le_trans (by exact_mod_cast hMc2) hm0n
          have a2 : (cnt u₀ M : ℝ) ≤ bT n := by exact_mod_cast hM2
          have a3 : (M.card : ℝ) * x ≤ n * x := by gcongr
          have a4 : (cnt u₀ M : ℝ) * (3 * v3L n) ≤ bT n * (3 * v3L n) := by gcongr
          linarith
  calc wt n k p M * (prG (prT p u₀ ϑ) M * ∏ W ∈ M, Kf W.card)
      ≤ wt n k p M * (prG (prT p u₀ ϑ) M * Real.exp (n * x + 3 * v3L n * bT n)) := by gcongr
    _ = _ := by ring

theorem badT (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    ET n p u₀ D ϑ (badQ n k p) ≤ 4 * Real.exp (-(v3L n ^ 2)) := by
  obtain ⟨t0, t1⟩ := T.ϑ_pos S
  have hr := probT S T
  have hJ0 := J0_pos (k := k) S T.hD
  set Λ := setsOf n (insert u₀ D) with hΛ
  set Λd := setsOf n D with hΛd
  set pr := prT p u₀ ϑ with hpr
  have hprp := prT_pos (u₀ := u₀) S t0
  set 𝓐 := matchingsIn (m0 n p) Λ
  set 𝓑 := 𝓐.filter (fun M => cnt u₀ M ≤ bT n) with h𝓑
  set 𝓗 := 𝓐.filter (fun M => ¬ cnt u₀ M ≤ bT n) with h𝓗
  set D0 := Real.exp (-sT n) * J0 n k p D with hD0
  have hD00 : 0 < D0 := by positivity
  let g1 : Finset (Finset (Fin n)) → ℝ := fun Y => if Real.log (J0 n k p D) - sT n
        ≤ Real.log (flZ (m0 n p) (wt n k p) (Y ∩ Λd)) then (0 : ℝ) else 1
  let cc : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ := fun M₁ M₂ =>
    if sgm n p < psi (matchingVerts M₁) M₂ then wt n k p M₁ * wt n k p M₂ else 0
  have hcc : ∀ M₁ M₂, 0 ≤ cc M₁ M₂ := fun M₁ M₂ => by
    have := wt_pos n k p M₁; have := wt_pos n k p M₂
    simp only [cc]; split_ifs <;> positivity
  have hcc2 : ∀ M₁ M₂, cc M₁ M₂ ≤ wt n k p M₁ * wt n k p M₂ := fun M₁ M₂ => by
    have := wt_pos n k p M₁; have := wt_pos n k p M₂
    simp only [cc]; split_ifs
    · exact le_rfl
    · positivity
  let hv : Finset (Finset (Fin n)) → ℝ := fun Y => ∑ M ∈ 𝓗, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0)
  let db : Finset (Finset (Fin n)) → ℝ := fun Y =>
    ∑ M₁ ∈ 𝓑, ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0)
  have hpt : ∀ Y ⊆ Λ, badQ n k p Y ≤ g1 Y + 2 * D0⁻¹ * hv Y + (D0 ^ 2)⁻¹ * db Y := by
    intro Y hY
    have hhv : 0 ≤ hv Y := Finset.sum_nonneg fun M _ => mul_nonneg (wt_pos _ _ _ _).le (by split_ifs <;> norm_num)
    have hdb : 0 ≤ db Y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hcc _ _) (by split_ifs <;> norm_num)
    have hq := badQ_mem n k p Y
    have r1 : 0 ≤ 2 * D0⁻¹ * hv Y := by positivity
    have r2 : 0 ≤ (D0 ^ 2)⁻¹ * db Y := by positivity
    by_cases h1 : Real.log (J0 n k p D) - sT n ≤ Real.log (flZ (m0 n p) (wt n k p) (Y ∩ Λd))
    swap
    · have : g1 Y = 1 := ite_eq_right h1
      linarith [hq.2]
    have hg : g1 Y = 0 := ite_eq_left h1
    have hZd : D0 ≤ ZZ n k p Y := by
      have h3 : D0 ≤ flZ (m0 n p) (wt n k p) (Y ∩ Λd) := by
        have hf := flZ_pos (m := m0 n p) (wt_pos n k p) (Y ∩ Λd)
        rw [← Real.log_le_log_iff hD00 hf, hD0, Real.log_mul (Real.exp_pos _).ne' hJ0.ne', Real.log_exp]
        linarith
      refine h3.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (matchingsIn_mono_fl Finset.inter_subset_left) fun M _ _ => (wt_pos n k p M).le)
    have hZ := ZZ_pos n k p Y
    set 𝓨 := matchingsIn (m0 n p) Y
    have hsubA : 𝓨 ⊆ 𝓐 := matchingsIn_mono_fl hY
    have hind : ∀ M ∈ 𝓨, (if M ⊆ Y then (1 : ℝ) else 0) = 1 := fun M hM =>
      ite_eq_left (mem_matchingsIn_iff.mp hM).1
    -- heavy matchings
    have hhvY : ∑ M ∈ 𝓨.filter (fun M => ¬ cnt u₀ M ≤ bT n), wt n k p M ≤ hv Y := by
      calc _ = ∑ M ∈ 𝓨.filter (fun M => ¬ cnt u₀ M ≤ bT n), wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun M hM => by rw [hind M (Finset.mem_filter.mp hM).1, mul_one]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsubA)
            fun M _ _ => mul_nonneg (wt_pos _ _ _ _).le (by split_ifs <;> norm_num)
    have hdbY : ∑ M₁ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n), ∑ M₂ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n), cc M₁ M₂
        ≤ db Y := by
      have hnn : ∀ M₁ M₂, 0 ≤ cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) :=
        fun M₁ M₂ => mul_nonneg (hcc _ _) (by split_ifs <;> norm_num)
      have hs : 𝓨.filter (fun M => cnt u₀ M ≤ bT n) ⊆ 𝓑 := Finset.filter_subset_filter _ hsubA
      calc _ = ∑ M₁ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n), ∑ M₂ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n),
            cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun M₁ h3 => Finset.sum_congr rfl fun M₂ h4 => by
              rw [ite_eq_left (Finset.union_subset (mem_matchingsIn_iff.mp (Finset.mem_filter.mp h3).1).1
                (mem_matchingsIn_iff.mp (Finset.mem_filter.mp h4).1).1), mul_one]
        _ ≤ ∑ M₁ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n), ∑ M₂ ∈ 𝓑,
            cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun M₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hs fun M₂ _ _ => hnn _ _
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun M₁ _ _ => Finset.sum_nonneg fun M₂ _ => hnn _ _
    set H := ∑ M ∈ 𝓨.filter (fun M => ¬ cnt u₀ M ≤ bT n), wt n k p M with hH
    have hZs : ZZ n k p Y = ∑ M ∈ 𝓨, wt n k p M := rfl
    have hH0 : 0 ≤ H := Finset.sum_nonneg fun M _ => (wt_pos _ _ _ _).le
    have hnum : ∑ M₁ ∈ 𝓨, ∑ M₂ ∈ 𝓨, cc M₁ M₂ ≤ 2 * H * ZZ n k p Y + db Y := by
      rw [← Finset.sum_filter_add_sum_filter_not 𝓨 (fun M => cnt u₀ M ≤ bT n)]
      have a1 : ∑ M₁ ∈ 𝓨.filter (fun M => ¬ cnt u₀ M ≤ bT n), ∑ M₂ ∈ 𝓨, cc M₁ M₂ ≤ H * ZZ n k p Y := by
        rw [hH, hZs, Finset.sum_mul_sum]
        exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hcc2 _ _
      have a2 : ∑ M₁ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n), ∑ M₂ ∈ 𝓨, cc M₁ M₂ ≤ H * ZZ n k p Y + db Y := by
        have a3 : ∀ M₁, ∑ M₂ ∈ 𝓨, cc M₁ M₂ = ∑ M₂ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n), cc M₁ M₂
            + ∑ M₂ ∈ 𝓨.filter (fun M => ¬ cnt u₀ M ≤ bT n), cc M₁ M₂ := fun M₁ =>
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        simp only [a3]
        rw [Finset.sum_add_distrib]
        have a4 : ∑ M₁ ∈ 𝓨.filter (fun M => cnt u₀ M ≤ bT n),
            ∑ M₂ ∈ 𝓨.filter (fun M => ¬ cnt u₀ M ≤ bT n), cc M₁ M₂ ≤ ZZ n k p Y * H := by
          rw [hH, hZs, Finset.sum_mul_sum]
          refine (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hcc2 _ _).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M₁ _ _ =>
            Finset.sum_nonneg fun M₂ _ => mul_nonneg (wt_pos _ _ _ _).le (wt_pos _ _ _ _).le
        linarith
      linarith
    rw [hg, zero_add]
    unfold badQ
    calc _ ≤ (2 * H * ZZ n k p Y + db Y) / ZZ n k p Y ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * (ZZ n k p Y)⁻¹ * H + (ZZ n k p Y ^ 2)⁻¹ * db Y := by field_simp
      _ ≤ _ := by
          have b1 : (ZZ n k p Y)⁻¹ ≤ D0⁻¹ := inv_anti₀ hD00 hZd
          have b2 : (ZZ n k p Y ^ 2)⁻¹ ≤ (D0 ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ hD00.le hZd 2)
          gcongr
  obtain ⟨x1, x2⟩ := expoT S T
  have e1 : ET n p u₀ D ϑ g1 ≤ Real.exp (-(v3L n ^ 2)) := by
    refine le_trans (le_of_eq ?_) (densT S T)
    unfold ET
    have hdis : Disjoint (setsOf n {u₀}) Λd := by
      rw [Finset.disjoint_left]
      intro W h3 h4
      have h5 := mem_setsOf.mp h3
      rw [Finset.mem_singleton] at h5
      exact T.hnot (h5 ▸ mem_setsOf.mp h4)
    have hun : setsOf n (insert u₀ D) = setsOf n {u₀} ∪ Λd := by
      ext W; simp only [mem_setsOf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hΛd]
    rw [hun, pe_union hdis]
    rw [← pe_const (setsOf n {u₀}) (fun W => prT p u₀ ϑ W.card)
      (prodExp (setsOf n D) (lr p) (fun Y => if Real.log (J0 n k p D) - sT n
        ≤ Real.log (flZ (m0 n p) (wt n k p) Y) then (0 : ℝ) else 1))]
    refine pe_congr fun X hX => ?_
    have h6 : ∀ f : Finset (Finset (Fin n)) → ℝ, prodExp Λd (fun W => prT p u₀ ϑ W.card) f
        = prodExp Λd (lr p) f := fun f => pe_congr_r (fun W hW => by
      have hne : W.card ≠ u₀ := fun h => T.hnot (h ▸ mem_setsOf.mp hW)
      unfold prT lr; rw [ite_eq_right hne]) f
    rw [h6]
    refine pe_congr fun Y hY => ?_
    have h3 : (X ∪ Y) ∩ Λd = Y := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY]
      have : X ∩ Λd = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hX hdis)
      rw [this, Finset.empty_union]
    simp only [g1, h3]
  have e2 : 2 * D0⁻¹ * ET n p u₀ D ϑ hv ≤ 2 * Real.exp (-(v3L n ^ 2)) := by
    have h3 : ET n p u₀ D ϑ hv = ∑ M ∈ 𝓗, wt n k p M * prG pr M := by
      unfold ET
      rw [pe_sum]
      refine Finset.sum_congr rfl fun M hM => ?_
      rw [pe_mul, pe_superset (mem_matchingsIn_iff.mp (Finset.mem_filter.mp hM).1).1]; rfl
    rw [h3]
    have h4 := annH_le S T (k := k)
    calc _ ≤ 2 * D0⁻¹ * (Real.exp (-(bT n : ℝ)) * J0 n k p D) := by gcongr
      _ = 2 * Real.exp (sT n - bT n) := by
          rw [hD0, sub_eq_add_neg, Real.exp_add, Real.exp_neg (sT n)]; field_simp
      _ ≤ _ := by gcongr
  have e3 : (D0 ^ 2)⁻¹ * ET n p u₀ D ϑ db ≤ Real.exp (-(v3L n ^ 2)) := by
    set A := n * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (1 / 500 * v3L n) / Real.exp (149 / 100 * v3L n)) + 3 * v3L n * bT n with hA
    have h3 : ET n p u₀ D ϑ db ≤ Real.exp (-(lam n p * sgm n p)) * (Real.exp A * annL n k p u₀ D ϑ ^ 2) := by
      unfold ET
      rw [pe_sum]
      have hin : ∀ M₁ ∈ 𝓑, prodExp Λ (fun W => prT p u₀ ϑ W.card)
            (fun Y => ∑ M₂ ∈ 𝓑, cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0))
          ≤ Real.exp (-(lam n p * sgm n p)) * (Real.exp A * annL n k p u₀ D ϑ) * (wt n k p M₁ * prG pr M₁) := by
        intro M₁ hM₁
        have hM₁' := (Finset.mem_filter.mp hM₁).1
        have w1 := wt_pos n k p M₁
        have p1 := prG_pos hprp M₁
        rw [pe_sum]
        have h3 : ∀ M₂ ∈ 𝓑, prodExp Λ (fun W => prT p u₀ ϑ W.card)
              (fun Y => cc M₁ M₂ * (if M₁ ∪ M₂ ⊆ Y then (1 : ℝ) else 0))
            ≤ Real.exp (-(lam n p * sgm n p)) * (wt n k p M₁ * prG pr M₁)
              * (wt n k p M₂ * twoG pr (lam n p) M₁ M₂) := by
          intro M₂ hM₂
          have hM₂' := (Finset.mem_filter.mp hM₂).1
          have w2 := wt_pos n k p M₂
          have p2 := prG_pos hprp M₂
          have p12 := prG_pos hprp (M₂ ∩ M₁)
          rw [pe_mul, pe_superset (Finset.union_subset (mem_matchingsIn_iff.mp hM₁').1
            (mem_matchingsIn_iff.mp hM₂').1)]
          have h4 : ∏ W ∈ M₁ ∪ M₂, prT p u₀ ϑ W.card = prG pr M₁ * prG pr M₂ * (prG pr (M₂ ∩ M₁))⁻¹ := by
            have h5 := Finset.prod_union_inter (s₁ := M₁) (s₂ := M₂) (f := fun W => prT p u₀ ϑ W.card)
            have h6 : ∏ W ∈ M₁ ∩ M₂, prT p u₀ ϑ W.card = prG pr (M₂ ∩ M₁) := by rw [Finset.inter_comm]; rfl
            rw [h6] at h5
            rw [eq_mul_inv_iff_mul_eq₀ p12.ne']; exact h5
          rw [h4]
          have htwo : 0 ≤ twoG pr (lam n p) M₁ M₂ := by unfold twoG; positivity
          simp only [cc]
          split_ifs with hψ
          · unfold twoG
            have hl0 : 0 ≤ lam n p := by unfold lam; have := S.L_pos; positivity
            have h7 : 1 ≤ Real.exp (-(lam n p * sgm n p)) * Real.exp (lam n p * psi (matchingVerts M₁) M₂) := by
              rw [← Real.exp_add]; refine Real.one_le_exp ?_
              have := mul_le_mul_of_nonneg_left hψ.le hl0; linarith
            calc _ = wt n k p M₁ * wt n k p M₂ * (prG pr M₁ * prG pr M₂ * (prG pr (M₂ ∩ M₁))⁻¹) * 1 := by ring
              _ ≤ wt n k p M₁ * wt n k p M₂ * (prG pr M₁ * prG pr M₂ * (prG pr (M₂ ∩ M₁))⁻¹)
                  * (Real.exp (-(lam n p * sgm n p)) * Real.exp (lam n p * psi (matchingVerts M₁) M₂)) := by
                  gcongr
              _ = _ := by ring
          · rw [zero_mul]; positivity
        refine (Finset.sum_le_sum h3).trans ?_
        rw [← Finset.mul_sum]
        have h8 := mul_le_mul_of_nonneg_left (innerT S T hM₁')
          (show 0 ≤ Real.exp (-(lam n p * sgm n p)) * (wt n k p M₁ * prG pr M₁) by positivity)
        refine h8.trans (le_of_eq ?_); ring
      refine (Finset.sum_le_sum hin).trans (le_of_eq ?_)
      rw [← Finset.mul_sum]
      have : ∑ M ∈ 𝓑, wt n k p M * prG pr M = annL n k p u₀ D ϑ := rfl
      rw [this]; ring
    have hB0 : 0 ≤ annL n k p u₀ D ϑ := Finset.sum_nonneg fun M _ =>
      mul_nonneg (wt_pos _ _ _ _).le (prG_pos hprp M).le
    have h5 := annL_le S T (k := k)
    calc _ ≤ (D0 ^ 2)⁻¹ * (Real.exp (-(lam n p * sgm n p)) * (Real.exp A
          * (Real.exp (2 * ϑ * dem n k p u₀) * J0 n k p D) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
          gcongr
      _ = Real.exp (2 * sT n - lam n p * sgm n p + A + 2 * (2 * ϑ * dem n k p u₀)) := by
          have x1 : Real.exp (2 * sT n - lam n p * sgm n p + A + 2 * (2 * ϑ * dem n k p u₀))
              = (Real.exp (-sT n) ^ 2)⁻¹ * (Real.exp (-(lam n p * sgm n p)) * (Real.exp A
                * Real.exp (2 * ϑ * dem n k p u₀) ^ 2)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add,
              ← Real.exp_add, ← Real.exp_add]
            congr 1; push_cast; ring
          rw [x1, hD0]
          field_simp
      _ ≤ _ := Real.exp_le_exp.mpr x1
  have hE := pe_mono hr hpt
  rw [pe_add, pe_add, pe_mul, pe_mul] at hE
  unfold ET at e1 e2 e3 ⊢
  linarith

/-- **Lemma 16.3 in the thinned model**: the fitting probability is close to `1` for most sets. -/
theorem PfT (S : SZ n k p) (T : Thin n k p u₀ D ϑ) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, ET n p u₀ D ϑ (fun Y => (Pf n k p Y W - 1) ^ 2)
      ≤ (n.choose u₀ : ℝ) * (1 / 1000) := by
  have hr := probT S T
  have hL := S.hL
  have hL0 := S.L_pos
  have hch : (0 : ℝ) ≤ (n.choose u₀ : ℝ) := Nat.cast_nonneg _
  have hbad := badT S T (k := k)
  have hsub := sub_labels T
  have hsq : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, ET n p u₀ D ϑ (fun Y => Pf n k p Y W ^ 2)
      ≤ (n.choose u₀ : ℝ) * (1 + 1 / 10000) := by
    unfold ET at hbad ⊢
    rw [← pe_sum]
    refine (pe_mono hr fun Y hY => S.Pf_sq (κ := 1 / 500) S.Qm0 (hY.trans hsub) T.hu).trans ?_
    rw [pe_mul, pe_add, pe_const, pe_mul]
    refine mul_le_mul_of_nonneg_left ?_ hch
    have h1 := mul_le_mul_of_nonneg_left hbad (Real.exp_pos (1 / 500 * v3L n)).le
    have h2 : Real.exp (1 / 500 * v3L n) * (4 * Real.exp (-(v3L n ^ 2))) ≤ 1 / 10 ^ 6 := by
      have h3 : Real.exp (1 / 500 * v3L n) * (4 * Real.exp (-(v3L n ^ 2)))
          = 4 * Real.exp (1 / 500 * v3L n - v3L n ^ 2) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      rw [h3]
      have h4 : Real.exp (1 / 500 * v3L n - v3L n ^ 2) ≤ Real.exp (-(v3L n)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h5 : Real.exp (-(v3L n)) ≤ 1 / 10 ^ 7 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (v3L n)])
      linarith
    have h6 : Real.exp (2 / v3L n) ≤ 1 + 1 / 10 ^ 5 := by
      have h7 : 2 / v3L n ≤ 1 / 10 ^ 6 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
      have h8 := exp_quad (x := 2 / v3L n) (by rw [abs_of_pos (by positivity)]; linarith)
      have h9 : 0 < 2 / v3L n := by positivity
      nlinarith
    linarith
  -- saturation is rare
  have hsat : ET n p u₀ D ϑ (qq n k p (m0 n p - 1)) ≤ 1 / 10 ^ 5 := by
    have hw := wt_pos n k p (∅ : Finset (Finset (Fin n)))
    obtain ⟨hD1, hD2⟩ := S.demand_pred (k := k)
    set m' := m0 n p - 1
    have h1 : ∀ Y ⊆ setsOf n (insert u₀ D), qq n k p m' Y
        ≤ (wt n k p ∅)⁻¹ * ∑ t ∈ Finset.Ioc m' (m0 n p), ∑ M ∈ mt n (insert u₀ D) t,
            wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := by
      intro Y hY
      have hZ : wt n k p ∅ ≤ ZZ n k p Y := flZ_ge_empty _ _
      unfold qq
      rw [div_eq_inv_mul]
      refine mul_le_mul (inv_anti₀ hw hZ) ?_
        (Finset.sum_nonneg fun M _ => (wt_pos n k p M).le) (inv_pos.mpr hw).le
      have hmaps : ∀ M ∈ (matchingsIn (m0 n p) Y).filter (fun M => m' < M.card),
          M.card ∈ Finset.Ioc m' (m0 n p) := fun M hM =>
        Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hM).2,
          (mem_matchingsIn_iff.mp (Finset.mem_filter.mp hM).1).2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun t _ => ?_
      refine (Finset.sum_congr rfl fun M hM => ?_).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun M =>
          wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0)) ?_ fun M _ _ =>
            mul_nonneg (wt_pos _ _ _ _).le (by split_ifs <;> norm_num))
      · have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).1
        rw [ite_eq_left (mem_matchingsIn_iff.mp h2).1, mul_one]
      · intro M hM
        obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hM
        obtain ⟨h4, h5, -⟩ := mem_matchingsIn_iff.mp (Finset.mem_filter.mp h2).1
        exact mem_mt.mpr ⟨h4.trans hY, h5, h3⟩
    unfold ET
    refine (pe_mono hr h1).trans ?_
    rw [pe_mul, pe_sum]
    have h2 : ∑ t ∈ Finset.Ioc m' (m0 n p), prodExp (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card)
          (fun Y => ∑ M ∈ mt n (insert u₀ D) t, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0))
        ≤ ∑ t ∈ Finset.Ioc m' (m0 n p), ∑ M ∈ mt n (sz n p) t, ann n k p M := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [pe_sum]
      have h3 : ∑ M ∈ mt n (insert u₀ D) t, prodExp (setsOf n (insert u₀ D)) (fun W => prT p u₀ ϑ W.card)
            (fun Y => wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0))
          ≤ ∑ M ∈ mt n (insert u₀ D) t, ann n k p M := by
        refine Finset.sum_le_sum fun M hM => ?_
        have hMΛ := (mem_mt.mp hM).1
        rw [pe_mul, pe_superset hMΛ]
        have h4 : wt n k p M ≤ annW n k p (n - (matchingVerts M).card) (k - M.card) := by
          refine S.wt_le_annW (mt_sub (ins_sub T) ?_ hM)
          have := (Finset.mem_Ioc.mp ht).2; have := S.m0_le_mStar'; omega
        exact mul_le_mul h4 (prG_le S T M) (prG_pos (prT_pos S (T.ϑ_pos S).1) M).le (annW_pos _ _ _ _ _).le
      refine h3.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) fun M _ _ => (S.ann_pos M).le)
      obtain ⟨h4, h5, h6⟩ := mem_mt.mp hM
      exact mem_mt.mpr ⟨fun W hW => mem_setsOf.mpr (ins_sub T (mem_setsOf.mp (h4 hW))), h5, h6⟩
    have h3 := h2.trans (S.annealed_tail (Finset.Subset.refl _) S.m0_le_mStar' hD2 hD1)
    rw [inv_mul_le_iff₀ hw]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    have h4 : (1000 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hD2
    calc Real.exp (-(m' : ℝ) / 10) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 10 ^ 5 := by
          rw [Real.exp_neg, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [this]
          calc (10 : ℝ) ^ 5 ≤ 2 ^ 100 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have e1 : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, ET n p u₀ D ϑ (fun Y => (Pf n k p Y W - 1) ^ 2)
      = ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, ET n p u₀ D ϑ (fun Y => Pf n k p Y W ^ 2)
        - 2 * ET n p u₀ D ϑ (fun Y => ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, Pf n k p Y W)
        + (n.choose u₀ : ℝ) := by
    unfold ET
    rw [pe_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : (n.choose u₀ : ℝ) = ∑ _W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    have h2 : (fun Y => (Pf n k p Y W - 1) ^ 2) = fun Y => Pf n k p Y W ^ 2 - 2 * Pf n k p Y W + 1 := by
      funext Y; ring
    rw [h2, pe_add, pe_sub, pe_mul, pe_const]
  have e2 : ET n p u₀ D ϑ (fun Y => ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u₀, Pf n k p Y W)
      = (n.choose u₀ : ℝ) * (1 - ET n p u₀ D ϑ (qq n k p (m0 n p - 1))) := by
    unfold ET
    rw [pe_congr fun Y hY => S.sum_Pf (hY.trans hsub) T.hu, pe_mul, pe_sub, pe_const]
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hsat hch
  nlinarith

end thin

end SZ

end ChiGnpE2E.Corr
