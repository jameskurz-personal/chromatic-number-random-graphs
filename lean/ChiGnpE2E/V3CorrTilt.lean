module

public import ChiGnpE2E.V3CorrFail
public import ChiGnpE2E.V3CorrRow
import Mathlib.Tactic

/-!
# The Reciprocal along One Row (`V3CorrTilt`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

* `mixed_mul`: the hypotheses of Lemma 14.1 are stable under multiplication by `θ^{|S ∩ T|}`. This
  carries the cross incidences `c₁, c₂` of (171) of Paper 13 v4 through the replacement, so that no
  concentration estimate for them is needed.
* `Kt`, `Ka`: reciprocal of the matching sum of the true graph and of the artificial menu.
* `Ka_ge`, `Ka_le`: they differ by the price `XX` of the labels created by deleting two or more edges.
* `bits_true`: under independent deletions from a passing graph the two have the same average.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Multiplication by a product weight -/

/-- Weights after multiplication by `θ^{|S ∩ T|}`. -/
noncomputable def twt {ι : Type*} (h : ι → ℝ) (T : Finset ι) (θ : ℝ) (e : ι) : ℝ :=
  1 - (1 - h e) * (1 - if e ∈ T then 1 - θ else 0)

theorem mixed_mul {ι : Type*} [inst : DecidableEq ι] {K : Finset ι → ℝ} {h : ι → ℝ} {C : ℝ} (HK : MixedHyp K h C)
    (T : Finset ι) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    MixedHyp (fun S => K S * θ ^ (S ∩ T).card) (twt h T θ) (C + 2) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  set ε : ι → ℝ := fun e => if e ∈ T then 1 - θ else 0 with hε
  have ε0 : ∀ e, 0 ≤ ε e := fun e => by simp only [hε]; split_ifs <;> linarith
  have ε1 : ∀ e, ε e < 1 := fun e => by simp only [hε]; split_ifs <;> linarith
  have htw : ∀ e, twt h T θ e = ε e + (1 - ε e) * h e := fun e => by unfold twt; simp only [hε]; ring
  have hE : ∀ (S : Finset ι) (e : ι), e ∉ S →
      θ ^ (insert e S ∩ T).card = θ ^ (S ∩ T).card * (1 - ε e) := by
    intro S e he
    simp only [hε]
    by_cases hT : e ∈ T
    · rw [Finset.insert_inter_of_mem hT, Finset.card_insert_of_notMem
        fun h => he (Finset.mem_inter.mp h).1, pow_succ, ite_eq_left hT]; ring
    · rw [Finset.insert_inter_of_notMem hT, ite_eq_right hT]; ring
  have hEpos : ∀ S : Finset ι, 0 < θ ^ (S ∩ T).card := fun S => pow_pos h0 _
  have t0 : ∀ e, 0 ≤ twt h T θ e := fun e => by
    rw [htw]; have := mul_nonneg (sub_nonneg.mpr (ε1 e).le) (HK.h0 e); linarith [ε0 e]
  have tε : ∀ e, ε e ≤ twt h T θ e := fun e => by
    rw [htw]; linarith [mul_nonneg (sub_nonneg.mpr (ε1 e).le) (HK.h0 e)]
  have th : ∀ e, h e ≤ twt h T θ e := fun e => by
    rw [htw]; nlinarith [ε0 e, HK.h1 e]
  -- one step
  have hstep : ∀ (S : Finset ι) (e : ι), e ∉ S →
      K S * θ ^ (S ∩ T).card - K (insert e S) * θ ^ (insert e S ∩ T).card
        = θ ^ (S ∩ T).card * ((K S - K (insert e S)) + ε e * K (insert e S)) := fun S e he => by
    rw [hE S e he]; ring
  have hA : ∀ (S : Finset ι) (e : ι), 0 ≤ (K S - K (insert e S)) + ε e * K (insert e S) ∧
      (K S - K (insert e S)) + ε e * K (insert e S) ≤ twt h T θ e * K S := fun S e => by
    have a1 := HK.anti S e
    have a2 := HK.step S e
    have a3 := (HK.pos (insert e S)).le
    refine ⟨by have := mul_nonneg (ε0 e) a3; linarith, ?_⟩
    rw [htw]
    have a4 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr (ε1 e).le)
    linarith
  refine MixedHyp.of_dec (fun S => mul_pos (HK.pos S) (hEpos S)) t0 (fun e => ?_)
    (by linarith [HK.hC]) (fun S e => ?_) (fun S e => ?_) (fun S e g heg => ?_)
  · rw [htw]; nlinarith [ε1 e, ε0 e, HK.h1 e]
  · by_cases he : e ∈ S
    · rw [Finset.insert_eq_of_mem he]
    · have := hstep S e he
      have := mul_nonneg (hEpos S).le (hA S e).1
      linarith
  · by_cases he : e ∈ S
    · rw [Finset.insert_eq_of_mem he, sub_self]
      exact mul_nonneg (t0 e) (mul_pos (HK.pos S) (hEpos S)).le
    · rw [hstep S e he]
      calc _ ≤ θ ^ (S ∩ T).card * (twt h T θ e * K S) := mul_le_mul_of_nonneg_left (hA S e).2 (hEpos S).le
        _ = _ := by ring
  · have hrhs : 0 ≤ (C + 2) * twt h T θ e * twt h T θ g * (K S * θ ^ (S ∩ T).card) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith [HK.hC]) (t0 e)) (t0 g))
        (mul_pos (HK.pos S) (hEpos S)).le
    by_cases hg : g ∈ S
    · rw [Finset.insert_eq_of_mem hg, sub_self, abs_zero]; exact hrhs
    by_cases he : e ∈ S
    · rw [Finset.insert_eq_of_mem he, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem he), sub_self,
        sub_self, sub_self, abs_zero]; exact hrhs
    have he' : e ∉ insert g S := fun h => (Finset.mem_insert.mp h).elim heg he
    rw [hstep S e he, hstep (insert g S) e he', hE S g hg]
    set A := (K S - K (insert e S)) + ε e * K (insert e S)
    set A' := (K (insert g S) - K (insert e (insert g S))) + ε e * K (insert e (insert g S)) with hA'
    have b1 : |A' - A| ≤ C * h e * h g * K S + ε e * (h g * K S) := by
      have c1 := HK.mixed S e g heg
      have c2 : |K (insert e (insert g S)) - K (insert e S)| ≤ h g * K S := by
        rw [Finset.insert_comm, abs_sub_comm, abs_of_nonneg (by linarith [HK.anti (insert e S) g])]
        exact (HK.step (insert e S) g).trans (mul_le_mul_of_nonneg_left (HK.anti S e) (HK.h0 g))
      have e1 : A' - A = ((K (insert g S) - K (insert e (insert g S))) - (K S - K (insert e S)))
          + ε e * (K (insert e (insert g S)) - K (insert e S)) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add c1 ?_)
      rw [abs_mul, abs_of_nonneg (ε0 e)]
      exact mul_le_mul_of_nonneg_left c2 (ε0 e)
    have b2 : 0 ≤ A' ∧ A' ≤ twt h T θ e * K S := ⟨(hA (insert g S) e).1,
      (hA (insert g S) e).2.trans (mul_le_mul_of_nonneg_left (HK.anti S g) (t0 e))⟩
    have e2 : θ ^ (S ∩ T).card * (1 - ε g) * A' - θ ^ (S ∩ T).card * A
        = θ ^ (S ∩ T).card * ((A' - A) - ε g * A') := by ring
    rw [e2, abs_mul, abs_of_pos (hEpos S)]
    have hK := (HK.pos S).le
    have b3 : |A' - A - ε g * A'| ≤ (C + 2) * twt h T θ e * twt h T θ g * K S := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (ε0 g) b2.1)]
      have d1 : C * h e * h g * K S ≤ C * twt h T θ e * twt h T θ g * K S := by
        have := HK.hC; have := HK.h0 e; have := HK.h0 g; have := t0 e; have := t0 g
        gcongr
        · exact th e
        · exact th g
      have d2 : ε e * (h g * K S) ≤ twt h T θ e * twt h T θ g * K S := by
        have := HK.h0 g; have := t0 e
        calc _ ≤ twt h T θ e * (twt h T θ g * K S) := by
              gcongr
              · exact tε e
              · exact th g
          _ = _ := by ring
      have d3 : ε g * A' ≤ twt h T θ e * twt h T θ g * K S := by
        calc _ ≤ twt h T θ g * (twt h T θ e * K S) := mul_le_mul (tε g) b2.2 b2.1 (t0 g)
          _ = _ := by ring
      calc _ ≤ (C * twt h T θ e * twt h T θ g * K S + twt h T θ e * twt h T θ g * K S)
            + twt h T θ e * twt h T θ g * K S := by linarith
        _ = _ := by ring
    calc _ ≤ θ ^ (S ∩ T).card * ((C + 2) * twt h T θ e * twt h T θ g * K S) := by gcongr
      _ = _ := by ring

theorem twt_le {ι : Type*} {h : ι → ℝ} {T : Finset ι} {θ : ℝ} (h1 : θ ≤ 1) (hh : ∀ e, 0 ≤ h e) (e : ι) :
    twt h T θ e ≤ h e + (1 - θ) := by
  unfold twt; have := hh e
  split_ifs <;> nlinarith

/-! ### Part 2: True and artificial reciprocals -/

/-- The matching sum `R` of the graph with edge set `E`. -/
noncomputable def Rs (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  flZ (m0 n p) (wt n k p) (avail n p (graphOfFinset E))

/-- `(R + B)^{-i}` for the graph with edge set `E`. -/
noncomputable def Kt (n k : ℕ) (p B : ℝ) (i : ℕ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ((Rs n k p E + B) ^ i)⁻¹

/-- `(R₁(S) + B)^{-i}` for the artificial menu of `E` after deletion of `S`. -/
noncomputable def Ka (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) (B : ℝ) (i : ℕ)
    (S : Finset (Sym2 (Fin n))) : ℝ :=
  recip (m0 n p) (wt n k p) (labels n (v3ACut n p)) (graphOfFinset E) B i S

/-- Total price of the labels created by deleting at least two edges. -/
noncomputable def XX (n k : ℕ) (p : ℝ) (E S : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => 2 ≤ (E ∩ indepEdges W).card ∧ E ∩ indepEdges W ⊆ S),
    price n k p W.card

theorem indep_iff {n : ℕ} {E : Finset (Sym2 (Fin n))} {W : Finset (Fin n)} :
    isIndepSet (graphOfFinset E) W ↔ E ∩ indepEdges W = ∅ := by
  have adj : ∀ u v, (graphOfFinset E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := fun u v => by
    unfold graphOfFinset; simp [SimpleGraph.fromEdgeSet_adj]
  unfold isIndepSet
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
      obtain ⟨h3, h4, h5⟩ := mem_iE.mp h2
      exact h u h4 v h5 ((adj u v).mpr ⟨h1, h3⟩)
  · intro h u hu v hv huv
    obtain ⟨h1, h2⟩ := (adj u v).mp huv
    exact h s(u, v) (Finset.mem_inter.mpr ⟨h1, mem_iE.mpr ⟨h2, hu, hv⟩⟩)

theorem mem_avail {n : ℕ} {p : ℝ} {E : Finset (Sym2 (Fin n))} {W : Finset (Fin n)} :
    W ∈ avail n p (graphOfFinset E) ↔ W ∈ labels n (v3ACut n p) ∧ E ∩ indepEdges W = ∅ := by
  unfold avail; rw [Finset.mem_filter, indep_iff]

theorem flZ_mono_fl {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} (hw : ∀ M, 0 ≤ w M)
    {F F' : Finset (Finset (Fin n))} (h : F ⊆ F') : flZ m w F ≤ flZ m w F' :=
  Finset.sum_le_sum_of_subset_of_nonneg (matchingsIn_mono_fl h) fun M _ _ => hw M

theorem flZ_union_le {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ : Finset (Finset (Fin n))}
    {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) {F X : Finset (Finset (Fin n))} (hF : F ⊆ Λ) (hX : X ⊆ Λ) :
    flZ m w (F ∪ X) ≤ flZ m w F * Real.exp (∑ W ∈ X, P W) := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert W X hW ih =>
    have h1 := ih ((Finset.subset_insert _ _).trans hX)
    have hFX : F ∪ X ⊆ Λ := Finset.union_subset hF ((Finset.subset_insert _ _).trans hX)
    have h2 := (log_inc_le H hFX (hX (Finset.mem_insert_self W X))).2
    have p1 := flZ_pos (m := m) H.pos (F ∪ X)
    have p2 := flZ_pos (m := m) H.pos (insert W (F ∪ X))
    rw [Finset.union_insert, Finset.sum_insert hW, add_comm, Real.exp_add, ← mul_assoc]
    have h3 : flZ m w (insert W (F ∪ X)) ≤ flZ m w (F ∪ X) * Real.exp (P W) := by
      rw [← Real.log_le_log_iff p2 (by positivity), Real.log_mul p1.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)

theorem pe_zero {α : Type*} [DecidableEq α] (D : Finset α) (f : Finset α → ℝ) :
    prodExp D (fun _ => (0 : ℝ)) f = f ∅ := by
  induction D using Finset.induction_on with
  | empty => exact pe_empty _ _
  | insert W D hW ih => rw [pe_insert hW, ih]; ring

theorem pe_rate0 {ι : Type*} [inst : DecidableEq ι] {D : Finset ι} {τ h : ι → ℝ} {C : ℝ} (h0 : ∀ e ∈ D, 0 ≤ τ e)
    (h2 : ∀ e ∈ D, τ e ≤ 1 / 2) {K : Finset ι → ℝ} (HK : MixedHyp K h C) :
    K ∅ ≤ Real.exp (2 * ∑ e ∈ D, τ e * h e) * prodExp D τ K := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have := pe_rate (D := D) (r := τ) (r' := fun _ => 0) (h := h) (fun _ _ => le_rfl) h0 h2 HK.h0 HK.h1
    HK.pos HK.anti HK.step
  rw [pe_zero] at this
  simpa using this

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem Rs_pos (_ : SZ n k p) (E : Finset (Sym2 (Fin n))) : 0 < Rs n k p E := flZ_pos (wt_pos n k p) _

theorem Rs_anti (_ : SZ n k p) : Antitone (Rs n k p) := fun E E' h =>
  flZ_mono_fl (fun M => (wt_pos n k p M).le) fun W hW => by
    obtain ⟨h1, h2⟩ := mem_avail.mp hW
    exact mem_avail.mpr ⟨h1, Finset.subset_empty.mp (h2 ▸ Finset.inter_subset_inter_right h)⟩

theorem Kt_pos (S : SZ n k p) {B : ℝ} (hB : 0 < B) (i : ℕ) (E : Finset (Sym2 (Fin n))) :
    0 < Kt n k p B i E := inv_pos.mpr (pow_pos (by linarith [S.Rs_pos E]) i)

/-- The reciprocal increases with the edge set. -/
theorem Kt_mono (S : SZ n k p) {B : ℝ} (hB : 0 < B) (i : ℕ) : Monotone (Kt n k p B i) := fun E E' h => by
  have := S.Rs_pos E'
  refine inv_anti₀ (pow_pos (by linarith) i) (pow_le_pow_left₀ (by linarith) ?_ i)
  linarith [S.Rs_anti h]

/-- The matching sum as a sum over all matchings. -/
theorem Rs_sum (E : Finset (Sym2 (Fin n))) :
    Rs n k p E = ∑ M ∈ Mt n p, if Disjoint E (matchingEdges M) then wt n k p M else 0 := by
  unfold Rs flZ
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext M
  rw [Finset.mem_filter, mem_matchingsIn_iff, mem_matchingsIn_iff]
  have h1 : Disjoint E (matchingEdges M) ↔ ∀ W ∈ M, E ∩ indepEdges W = ∅ := by
    unfold matchingEdges
    rw [Finset.disjoint_biUnion_right]
    exact forall₂_congr fun W _ => Finset.disjoint_iff_inter_eq_empty
  rw [h1]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨⟨fun W hW => (mem_avail.mp (a hW)).1, b, c⟩, fun W hW => (mem_avail.mp (a hW)).2⟩
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨fun W hW => mem_avail.mpr ⟨a hW, d W hW⟩, b, c⟩

theorem prices (S : SZ n k p) : Priced (m0 n p) (wt n k p) (labels n (v3ACut n p))
    (fun W => price n k p W.card) := priced_wt S.saddleFacts S.m0_le_mStar'

theorem Ka_mixed (S : SZ n k p) (E : Finset (Sym2 (Fin n))) {B : ℝ} (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2) : MixedHyp (Ka n k p E B i) (hw n k p E) 8 :=
  seamMixed n k p S.saddleFacts S.m0_le_mStar' (graphOfFinset E) B i hB hi1 hi2

theorem menu_sub_avail {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (D : Finset (Sym2 (Fin n))) :
    menu (labels n (v3ACut n p)) (graphOfFinset E) D ⊆ avail n p (graphOfFinset (E \ D)) := fun W hW => by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hW
  rw [edgesIn_gof hE] at h2
  refine mem_avail.mpr ⟨h1, ?_⟩
  rcases h2 with h2 | ⟨e, he, h2⟩
  · exact Finset.subset_empty.mp (h2 ▸ Finset.inter_subset_inter_right Finset.sdiff_subset)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨h3, h4⟩ := Finset.mem_inter.mp hx
    obtain ⟨h5, h6⟩ := Finset.mem_sdiff.mp h3
    have : x ∈ E ∩ indepEdges W := Finset.mem_inter.mpr ⟨h5, h4⟩
    rw [h2, Finset.mem_singleton] at this
    exact h6 (this ▸ he)

/-- The true reciprocal is at most the artificial one. -/
theorem Ka_ge (_ : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) {B : ℝ} (hB : 0 < B) (i : ℕ)
    (D : Finset (Sym2 (Fin n))) : Kt n k p B i (E \ D) ≤ Ka n k p E B i D := by
  have h1 := flZ_mono_fl (m := m0 n p) (w := wt n k p) (fun M => (wt_pos n k p M).le)
    (menu_sub_avail (p := p) hE D)
  have h2 := flZ_pos (m := m0 n p) (wt_pos n k p) (menu (labels n (v3ACut n p)) (graphOfFinset E) D)
  unfold Kt Ka recip Rs
  exact inv_anti₀ (pow_pos (by linarith) i) (pow_le_pow_left₀ (by linarith) (by linarith) i)

/-- The artificial reciprocal exceeds the true one by at most the price of multiple creations. -/
theorem Ka_le (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) {B : ℝ} (hB : 0 < B) (i : ℕ)
    (D : Finset (Sym2 (Fin n))) : Ka n k p E B i D * (1 - i * XX n k p E D) ≤ Kt n k p B i (E \ D) := by
  set Λ := labels n (v3ACut n p) with hΛ
  set F := menu Λ (graphOfFinset E) D with hF
  set X := Λ.filter (fun W => 2 ≤ (E ∩ indepEdges W).card ∧ E ∩ indepEdges W ⊆ D) with hX
  have hcov : avail n p (graphOfFinset (E \ D)) ⊆ F ∪ X := fun W hW => by
    obtain ⟨h1, h2⟩ := mem_avail.mp hW
    have h3 : E ∩ indepEdges W ⊆ D := fun x hx => by
      obtain ⟨a, b⟩ := Finset.mem_inter.mp hx
      by_contra h
      have : x ∈ (E \ D) ∩ indepEdges W := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨a, h⟩, b⟩
      rw [h2] at this; exact Finset.notMem_empty _ this
    rcases Nat.lt_or_ge (E ∩ indepEdges W).card 2 with h4 | h4
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, ?_⟩)
      rw [edgesIn_gof hE]
      rcases Nat.lt_or_ge (E ∩ indepEdges W).card 1 with h5 | h5
      · exact Or.inl (Finset.card_eq_zero.mp (by omega))
      · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by omega : (E ∩ indepEdges W).card = 1)
        exact Or.inr ⟨e, h3 (he ▸ Finset.mem_singleton_self e), he⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h4, h3⟩)
  have h1 : Rs n k p (E \ D) ≤ flZ (m0 n p) (wt n k p) F * Real.exp (XX n k p E D) :=
    (flZ_mono_fl (fun M => (wt_pos n k p M).le) hcov).trans
      (flZ_union_le S.prices (menu_sub _ _ _) (Finset.filter_subset _ _))
  have hZ := flZ_pos (m := m0 n p) (wt_pos n k p) F
  have hX0 : 0 ≤ XX n k p E D := Finset.sum_nonneg fun W hW => S.pr_nonneg (Finset.mem_filter.mp hW).1
  set Y := Real.exp (XX n k p E D) with hY
  have hY1 : 1 ≤ Y := Real.one_le_exp hX0
  have h2 : Rs n k p (E \ D) + B ≤ (flZ (m0 n p) (wt n k p) F + B) * Y := by nlinarith
  have hR := S.Rs_pos (E \ D)
  have hKa : 0 < Ka n k p E B i D := by
    unfold Ka recip; exact inv_pos.mpr (pow_pos (by linarith) i)
  calc Ka n k p E B i D * (1 - i * XX n k p E D) ≤ Ka n k p E B i D * Real.exp (-(i * XX n k p E D)) := by
        gcongr; linarith [Real.add_one_le_exp (-(i * XX n k p E D))]
    _ = ((((flZ (m0 n p) (wt n k p) F + B) * Y) ^ i))⁻¹ := by
        unfold Ka recip
        rw [mul_pow, mul_inv, Real.exp_neg, Real.exp_natCast_mul]
    _ ≤ _ := inv_anti₀ (pow_pos (by linarith) i) (pow_le_pow_left₀ (by linarith) h2 i)

/-! ### Part 3: Independent deletions from a passing graph -/

theorem XX_mean (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hP : CC n k p E ≤ Real.exp (101 / 100 * v3L n))
    {τ : Sym2 (Fin n) → ℝ} (h0 : ∀ e, 0 ≤ τ e) (h1 : ∀ e, τ e ≤ rr n) {F : Finset (Sym2 (Fin n)) → ℝ}
    (hF : Antitone F) (hF0 : ∀ D, 0 ≤ F D) :
    prodExp (edgePairs n) τ (fun D => XX n k p E D * F D)
      ≤ Real.exp (-(9 / 10) * v3L n) * prodExp (edgePairs n) τ F := by
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  have hL := S.L_pos
  have h01 : Prob01 (edgePairs n) τ := fun e _ => ⟨h0 e, (h1 e).trans ρ1⟩
  have hEF := pe_nonneg h01 (f := F) fun D _ => hF0 D
  have e1 : (fun D => XX n k p E D * F D) = fun D => ∑ W ∈ (labels n (v3ACut n p)).filter
      (fun W => 2 ≤ (E ∩ indepEdges W).card),
        price n k p W.card * ((if E ∩ indepEdges W ⊆ D then 1 else 0) * F D) := by
    funext D
    unfold XX
    rw [← Finset.filter_filter, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun W _ => ?_
    split_ifs <;> simp
  rw [e1, pe_sum]
  have h2 : ∀ W ∈ (labels n (v3ACut n p)).filter (fun W => 2 ≤ (E ∩ indepEdges W).card),
      prodExp (edgePairs n) τ (fun D => price n k p W.card * ((if E ∩ indepEdges W ⊆ D then 1 else 0) * F D))
        ≤ rr n ^ 2 * (price n k p W.card * rr n ^ ((E ∩ indepEdges W).card - 2)) * prodExp (edgePairs n) τ F := by
    intro W hW
    obtain ⟨hW1, hW2⟩ := Finset.mem_filter.mp hW
    rw [pe_mul]
    have hsub : E ∩ indepEdges W ⊆ edgePairs n := Finset.inter_subset_right.trans (iE_sub W)
    have h3 := pe_fkg_anti h01 (f := F) (g := fun D => if E ∩ indepEdges W ⊆ D then (1 : ℝ) else 0) hF
      (fun D D' h => by
        by_cases h4 : E ∩ indepEdges W ⊆ D
        · simp only [h4, h4.trans h, ite_true]; exact le_rfl
        · simp only [h4, ite_false]; split_ifs <;> norm_num)
    rw [pe_superset hsub] at h3
    have h5 : ∏ e ∈ E ∩ indepEdges W, τ e ≤ rr n ^ (E ∩ indepEdges W).card := by
      rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun e _ => h0 e) fun e _ => h1 e
    have h6 : rr n ^ (E ∩ indepEdges W).card = rr n ^ 2 * rr n ^ ((E ∩ indepEdges W).card - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [h6] at h5
    have hPW := S.pr_nonneg hW1
    calc _ = price n k p W.card * prodExp (edgePairs n) τ
          (fun D => F D * (if E ∩ indepEdges W ⊆ D then 1 else 0)) := by
          congr 1; exact pe_congr fun D _ => mul_comm _ _
      _ ≤ price n k p W.card * (prodExp (edgePairs n) τ F
            * (rr n ^ 2 * rr n ^ ((E ∩ indepEdges W).card - 2))) := by
          gcongr; exact h3.trans (mul_le_mul_of_nonneg_left h5 hEF)
      _ = _ := by ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ hEF
  have h3 : ∑ W ∈ (labels n (v3ACut n p)).filter (fun W => 2 ≤ (E ∩ indepEdges W).card),
      price n k p W.card * rr n ^ ((E ∩ indepEdges W).card - 2) ≤ CC n k p E :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun W hW _ =>
      mul_nonneg (S.pr_nonneg hW) (pow_nonneg ρ0.le _)
  calc _ ≤ Real.exp (-(999 / 1000) * v3L n) ^ 2 * Real.exp (101 / 100 * v3L n) :=
        mul_le_mul (pow_le_pow_left₀ ρ0.le ρ2 2) (h3.trans hP) (Finset.sum_nonneg fun W hW =>
          mul_nonneg (S.pr_nonneg (Finset.mem_filter.mp hW).1) (pow_nonneg ρ0.le _)) (by positivity)
    _ = Real.exp ((2 : ℕ) * (-(999 / 1000) * v3L n) + 101 / 100 * v3L n) := by
        rw [Real.exp_add, Real.exp_natCast_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)

theorem Ka_anti (S : SZ n k p) (E : Finset (Sym2 (Fin n))) {B : ℝ} (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2) : Antitone (Ka n k p E B i) := fun _ _ h => (S.Ka_mixed E hB hi1 hi2).anti_sub h

/-- Under independent deletions of rate at most `ρ` from a passing graph, the artificial average is at
most `1 + e^{-L/2}` times the true one. -/
theorem bits_true (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    {τ : Sym2 (Fin n) → ℝ} (h0 : ∀ e, 0 ≤ τ e) (h1 : ∀ e, τ e ≤ rr n) {B : ℝ} (hB : 0 < B) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    prodExp (edgePairs n) τ (Ka n k p E B i)
      ≤ (1 + Real.exp (-(1 / 2) * v3L n)) * prodExp (edgePairs n) τ (fun D => Kt n k p B i (E \ D)) := by
  have hL := S.L_pos
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  have h01 : Prob01 (edgePairs n) τ := fun e _ => ⟨h0 e, (h1 e).trans ρ1⟩
  have hK := S.Ka_mixed E hB hi1 hi2
  have hi : (i : ℝ) ≤ 2 := by exact_mod_cast hi2
  set A := prodExp (edgePairs n) τ (Ka n k p E B i)
  have hA0 : 0 < A := pe_pos h01 hK.pos
  have h2 := S.XX_mean hP.1 h0 h1 (S.Ka_anti E hB hi1 hi2) fun D => (hK.pos D).le
  have h3 : A - i * prodExp (edgePairs n) τ (fun D => XX n k p E D * Ka n k p E B i D)
      ≤ prodExp (edgePairs n) τ (fun D => Kt n k p B i (E \ D)) := by
    rw [← pe_mul, ← pe_sub]
    refine pe_mono h01 fun D _ => le_trans (le_of_eq ?_) (S.Ka_le hE hB i D)
    ring
  set δ := Real.exp (-(9 / 10) * v3L n) with hδ
  have hX : 0 ≤ prodExp (edgePairs n) τ (fun D => XX n k p E D * Ka n k p E B i D) :=
    pe_nonneg h01 fun D _ => mul_nonneg (Finset.sum_nonneg fun W hW =>
      S.pr_nonneg (Finset.mem_filter.mp hW).1) (hK.pos D).le
  have h4 : (1 - 2 * δ) * A ≤ prodExp (edgePairs n) τ (fun D => Kt n k p B i (E \ D)) := by nlinarith
  have h5 : 4 * δ ≤ Real.exp (-(1 / 2) * v3L n) := by
    calc 4 * δ ≤ Real.exp (4 / 10 * v3L n) * δ := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = Real.exp (4 / 10 * v3L n + -(9 / 10) * v3L n) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h6 : Real.exp (-(1 / 2) * v3L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ0 : 0 < δ := Real.exp_pos _
  have h7 : 1 ≤ (1 + Real.exp (-(1 / 2) * v3L n)) * (1 - 2 * δ) := by nlinarith
  calc A = 1 * A := (one_mul A).symm
    _ ≤ ((1 + Real.exp (-(1 / 2) * v3L n)) * (1 - 2 * δ)) * A := by gcongr
    _ = (1 + Real.exp (-(1 / 2) * v3L n)) * ((1 - 2 * δ) * A) := by ring
    _ ≤ _ := by gcongr

theorem rr_half (S : SZ n k p) : rr n ≤ 1 / 2 := by
  refine S.rr_facts.2.2.trans ?_
  have := S.const_le (c := 2) (x := 999 / 1000) (by norm_num) (by norm_num)
  rw [neg_mul, Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) this

/-- The total weight removed by deletions of rate at most `ρ`. -/
theorem bits_sum (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    {τ : Sym2 (Fin n) → ℝ} (h1 : ∀ e, τ e ≤ rr n) :
    2 * ∑ e ∈ edgePairs n, τ e * hw n k p E e ≤ Real.exp (2 / 100 * v3L n) := by
  have hL := S.L_pos
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  have h5 : ∑ e ∈ edgePairs n, hw n k p E e ≤ 2 * Real.exp (101 / 100 * v3L n) :=
    (S.sum_hw hE _).trans (mul_le_mul_of_nonneg_left hP.1 (by norm_num))
  have h4 : ∑ e ∈ edgePairs n, τ e * hw n k p E e ≤ rr n * (2 * Real.exp (101 / 100 * v3L n)) := by
    refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h1 e) (S.hw_mem E e).1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h5 ρ0.le
  calc _ ≤ 2 * (rr n * (2 * Real.exp (101 / 100 * v3L n))) := by gcongr
    _ = 4 * (rr n * Real.exp (101 / 100 * v3L n)) := by ring
    _ ≤ Real.exp (1 / 1000 * v3L n) * (Real.exp (-(999 / 1000) * v3L n) * Real.exp (101 / 100 * v3L n)) := by
        gcongr; exact S.const_le (by norm_num) (by norm_num)
    _ = Real.exp (1 / 1000 * v3L n + (-(999 / 1000) * v3L n + 101 / 100 * v3L n)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The artificial reciprocal loses at most `exp(n^{0.02})` under independent deletions. -/
theorem bits_low (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    {τ : Sym2 (Fin n) → ℝ} (h0 : ∀ e, 0 ≤ τ e) (h1 : ∀ e, τ e ≤ rr n) {B : ℝ} (hB : 0 < B) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    Ka n k p E B i ∅ ≤ Real.exp (Real.exp (2 / 100 * v3L n)) * prodExp (edgePairs n) τ (Ka n k p E B i) := by
  have hK := S.Ka_mixed E hB hi1 hi2
  have h3 := S.bits_sum hE hP h1
  have h2 := pe_rate0 (D := edgePairs n) (τ := τ) (fun e _ => h0 e)
    (fun e _ => (h1 e).trans S.rr_half) hK
  have h4 : 0 ≤ prodExp (edgePairs n) τ (Ka n k p E B i) :=
    pe_nonneg (fun e _ => ⟨h0 e, (h1 e).trans S.rr_facts.2.1⟩) fun D _ => (hK.pos D).le
  exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3) h4)

end SZ

end ChiGnpE2E.Corr
