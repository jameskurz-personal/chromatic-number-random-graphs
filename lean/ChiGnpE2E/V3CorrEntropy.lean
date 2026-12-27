module

public import ChiGnpE2E.V3CorrTransfer
import Mathlib.Tactic

/-!
# Averaged Insertion and Concentration of Dense Layers (`V3CorrEntropy`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 16.2 of Paper 13 v4. `Dens` collects what the proof uses about a weighted matching sum: one
label changes a weight by at most a factor `η`, and the insertions of all labels together, weighted by
their probabilities, by at most a factor `K`. The variance proxy is `4 η K`; bounding each increment
separately would give `η² ∑ r`, which is larger by a power of `n`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- `W` can be added to `M`. -/
def Fits {n : ℕ} (m : ℕ) (M : Finset (Finset (Fin n))) (W : Finset (Fin n)) : Prop :=
  (∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m

/-- Abstract hypotheses on a weighted matching sum. The weight may vanish on nonempty matchings. -/
structure Dens {n : ℕ} (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ) (Λ : Finset (Finset (Fin n)))
    (r : Finset (Fin n) → ℝ) (η K : ℝ) : Prop where
  nn : ∀ M, 0 ≤ w M
  pos : 0 < w ∅
  hr : ∀ W ∈ Λ, 0 ≤ r W ∧ r W ≤ 1 / 2
  hη0 : 0 ≤ η
  hη1 : η ≤ 1
  one : ∀ M ∈ matchingsIn m Λ, ∀ W ∈ Λ, Fits m M W → w (insert W M) ≤ η * w M
  all : ∀ M ∈ matchingsIn m Λ, ∑ W ∈ Λ.filter (Fits m M), r W * w (insert W M) ≤ K * w M

section abstractDens

variable {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ : Finset (Finset (Fin n))}
  {r : Finset (Fin n) → ℝ} {η K : ℝ}

theorem flZ_pos' (hnn : ∀ M, 0 ≤ w M) (h0 : 0 < w ∅) (F : Finset (Finset (Fin n))) :
    0 < flZ m w F :=
  h0.trans_le (Finset.single_le_sum (f := w) (fun M _ => hnn M) (empty_mem_matchingsIn m F))

theorem Dens.Zpos (H : Dens m w Λ r η K) (F : Finset (Finset (Fin n))) : 0 < flZ m w F :=
  flZ_pos' H.nn H.pos F

theorem Dens.inc_le_one (H : Dens m w Λ r η K) {Y : Finset (Finset (Fin n))} (hY : Y ⊆ Λ)
    {W : Finset (Fin n)} (hW : W ∈ Λ) : inc m w Y W ≤ η * flZ m w Y := by
  unfold inc flZ
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun M hM => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ =>
      mul_nonneg H.hη0 (H.nn M))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hM
  exact H.one M (matchingsIn_mono_fl hY h1) W hW h2

/-- The averaged insertion bound: it holds for **every** list `Y`. -/
theorem sum_inc_le (hw : ∀ M, 0 ≤ w M) (hr : ∀ W ∈ Λ, 0 ≤ r W)
    (hall : ∀ M ∈ matchingsIn m Λ, ∑ W ∈ Λ.filter (Fits m M), r W * w (insert W M) ≤ K * w M)
    {Y : Finset (Finset (Fin n))} (hY : Y ⊆ Λ) :
    ∑ W ∈ Λ, r W * inc m w Y W ≤ K * flZ m w Y := by
  have e : ∑ W ∈ Λ, r W * inc m w Y W
      = ∑ M ∈ matchingsIn m Y, ∑ W ∈ Λ.filter (Fits m M), r W * w (insert W M) := by
    have h1 : ∀ W ∈ Λ, r W * inc m w Y W
        = ∑ M ∈ matchingsIn m Y, if Fits m M W then r W * w (insert W M) else 0 := by
      intro W _
      unfold inc
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ => ?_
      by_cases h : Fits m M W
      · rw [ite_eq_left (show (∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m from h), ite_eq_left h]
      · rw [ite_eq_right (show ¬ ((∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m) from h), ite_eq_right h]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun M _ => (Finset.sum_filter _ _).symm
  have := hr
  have := hw
  rw [e]
  unfold flZ
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun M hM => hall M (matchingsIn_mono_fl hY hM)

theorem Dens.log_step (H : Dens m w Λ r η K) (Y : Finset (Finset (Fin n))) {W : Finset (Fin n)}
    (hW : W ∉ Y) :
    0 ≤ Real.log (flZ m w (insert W Y)) - Real.log (flZ m w Y) ∧
    Real.log (flZ m w (insert W Y)) - Real.log (flZ m w Y) ≤ inc m w Y W / flZ m w Y := by
  have hZ := H.Zpos (m := m) Y
  have hi := inc_nonneg (m := m) H.nn Y W
  have e : flZ m w (insert W Y) = flZ m w Y + inc m w Y W := flZ_insert w hW
  rw [e]
  refine ⟨sub_nonneg.mpr (Real.log_le_log hZ (by linarith)), ?_⟩
  rw [← Real.log_div (by linarith) hZ.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

/-- **Lemma 16.2**, moment generating function: (186) with `v = 4 η K`. -/
theorem Dens.mgf (H : Dens m w Λ r η K) {t : ℝ} (ht : |t| ≤ 1) :
    Real.log (prodExp Λ r (fun Y => Real.exp (t * (Real.log (flZ m w Y)
      - prodExp Λ r (fun Y => Real.log (flZ m w Y)))))) ≤ 4 * (η * K) * t ^ 2 := by
  refine pe_mgf H.hr (X := fun Y => Real.log (flZ m w Y)) ?_ ?_ ht
  · intro Y hY W hW
    by_cases h : W ∈ Y
    · rw [Finset.insert_eq_of_mem h, sub_self, abs_zero]; exact zero_le_one
    · obtain ⟨h1, h2⟩ := H.log_step Y h
      rw [abs_of_nonneg h1]
      refine h2.trans ((div_le_iff₀ (H.Zpos Y)).mpr ?_)
      exact (H.inc_le_one hY hW).trans (mul_le_mul_of_nonneg_right H.hη1 (H.Zpos Y).le)
  · intro Y hY
    have hZ := H.Zpos (m := m) Y
    have h1 : ∀ W ∈ Λ \ Y, r W * (Real.log (flZ m w (insert W Y)) - Real.log (flZ m w Y)) ^ 2
        ≤ η / flZ m w Y * (r W * inc m w Y W) := by
      intro W hW
      obtain ⟨hWΛ, hWY⟩ := Finset.mem_sdiff.mp hW
      obtain ⟨h2, h3⟩ := H.log_step Y hWY
      have h4 : inc m w Y W / flZ m w Y ≤ η := (div_le_iff₀ hZ).mpr (H.inc_le_one hY hWΛ)
      have h5 : (Real.log (flZ m w (insert W Y)) - Real.log (flZ m w Y)) ^ 2
          ≤ η * (inc m w Y W / flZ m w Y) := by
        rw [sq]; exact mul_le_mul (h3.trans h4) h3 h2 H.hη0
      calc _ ≤ r W * (η * (inc m w Y W / flZ m w Y)) :=
            mul_le_mul_of_nonneg_left h5 (H.hr W hWΛ).1
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h6 : ∑ W ∈ Λ \ Y, r W * inc m w Y W ≤ K * flZ m w Y :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun W hW _ =>
        mul_nonneg (H.hr W hW).1 (inc_nonneg H.nn Y W)).trans
        (sum_inc_le H.nn (fun W hW => (H.hr W hW).1) H.all hY)
    calc _ ≤ η / flZ m w Y * (K * flZ m w Y) :=
          mul_le_mul_of_nonneg_left h6 (div_nonneg H.hη0 hZ.le)
      _ = _ := by field_simp

theorem Dens.K_nonneg (H : Dens m w Λ r η K) : 0 ≤ K := by
  have h := H.all ∅ (empty_mem_matchingsIn m Λ)
  have h1 : 0 ≤ ∑ W ∈ Λ.filter (Fits m ∅), r W * w (insert W ∅) :=
    Finset.sum_nonneg fun W hW => mul_nonneg (H.hr W (Finset.mem_filter.mp hW).1).1 (H.nn _)
  by_contra hc
  rw [not_le] at hc
  have := mul_neg_of_neg_of_pos hc H.pos
  linarith

/-- **Lemma 16.2**, tail bound around `log E[Z]`. -/
theorem Dens.tail (H : Dens m w Λ r η K) (h : ℝ) :
    prodExp Λ r (fun Y => if Real.log (prodExp Λ r (flZ m w)) - (2 * (4 * (η * K)) + h)
        ≤ Real.log (flZ m w Y) then (0 : ℝ) else 1) ≤ Real.exp (-h) ∧
    prodExp Λ r (fun Y => if Real.log (flZ m w Y) ≤ Real.log (prodExp Λ r (flZ m w))
        + (2 * (4 * (η * K)) + h) then (0 : ℝ) else 1) ≤ Real.exp (-h) := by
  have hr' : Prob01 Λ r := fun W hW => ⟨(H.hr W hW).1, by linarith [(H.hr W hW).2]⟩
  set X : Finset (Finset (Fin n)) → ℝ := fun Y => Real.log (flZ m w Y) with hX
  set μ := prodExp Λ r X with hμ
  set v := 4 * (η * K) with hv
  have hv0 : 0 ≤ v := by have := H.K_nonneg; have := H.hη0; positivity
  have hZ := pe_pos hr' (f := flZ m w) H.Zpos
  have m1 := H.mgf (t := 1) (by simp)
  have m2 := H.mgf (t := -1) (by simp)
  have p1 := pe_pos hr' (f := fun Y => Real.exp (1 * (X Y - μ))) fun Y => Real.exp_pos _
  have p2 := pe_pos hr' (f := fun Y => Real.exp (-1 * (X Y - μ))) fun Y => Real.exp_pos _
  have m1' : prodExp Λ r (fun Y => Real.exp (1 * (X Y - μ))) ≤ Real.exp v := by
    rw [← Real.log_le_iff_le_exp p1]; simpa using m1
  have m2' : prodExp Λ r (fun Y => Real.exp (-1 * (X Y - μ))) ≤ Real.exp v := by
    rw [← Real.log_le_iff_le_exp p2]; simpa using m2
  -- `log E Z` is between `μ` and `μ + v`
  have e1 : prodExp Λ r (fun Y => Real.exp (1 * (X Y - μ))) = Real.exp (-μ) * prodExp Λ r (flZ m w) := by
    rw [← pe_mul]
    refine pe_congr fun Y _ => ?_
    rw [one_mul, sub_eq_neg_add, Real.exp_add, hX, Real.exp_log (H.Zpos Y)]
  have hup : Real.log (prodExp Λ r (flZ m w)) ≤ μ + v := by
    rw [Real.log_le_iff_le_exp hZ, Real.exp_add]
    rw [e1, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at m1'
    exact m1'
  have hlo : μ ≤ Real.log (prodExp Λ r (flZ m w)) := by
    rw [Real.le_log_iff_exp_le hZ]
    have h1 := pe_mono hr' (f := fun Y => Real.exp μ * (X Y - μ + 1)) (g := flZ m w) fun Y _ => by
      have h2 := Real.add_one_le_exp (X Y - μ)
      have h3 : flZ m w Y = Real.exp μ * Real.exp (X Y - μ) := by
        rw [← Real.exp_add, add_sub_cancel, hX, Real.exp_log (H.Zpos Y)]
      rw [h3]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    rw [pe_mul] at h1
    have h4 : prodExp Λ r (fun Y => X Y - μ + 1) = 1 := by
      have : (fun Y => X Y - μ + 1) = fun Y => X Y + (1 - μ) := by funext Y; ring
      rw [this, pe_add, pe_const, ← hμ]; ring
    rw [h4, mul_one] at h1
    exact h1
  constructor
  · have h1 := pe_mono hr' (f := fun Y => if Real.log (prodExp Λ r (flZ m w)) - (2 * v + h)
        ≤ X Y then (0 : ℝ) else 1) (g := fun Y => Real.exp (-(v + h)) * Real.exp (-1 * (X Y - μ)))
        fun Y _ => by
      split_ifs with hc
      · positivity
      · rw [← Real.exp_add]; refine Real.one_le_exp ?_
        rw [not_le] at hc; linarith
    rw [pe_mul] at h1
    calc _ ≤ _ := h1
      _ ≤ Real.exp (-(v + h)) * Real.exp v := mul_le_mul_of_nonneg_left m2' (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · have h1 := pe_mono hr' (f := fun Y => if X Y ≤ Real.log (prodExp Λ r (flZ m w)) + (2 * v + h)
        then (0 : ℝ) else 1) (g := fun Y => Real.exp (-(v + h)) * Real.exp (1 * (X Y - μ)))
        fun Y _ => by
      split_ifs with hc
      · positivity
      · rw [← Real.exp_add]; refine Real.one_le_exp ?_
        rw [not_le] at hc; linarith
    rw [pe_mul] at h1
    calc _ ≤ _ := h1
      _ ≤ Real.exp (-(v + h)) * Real.exp v := mul_le_mul_of_nonneg_left m1' (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end abstractDens

/-! ### The corridor weights -/

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The label sizes. -/
noncomputable def sz (n : ℕ) (p : ℝ) : Finset ℕ := {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2}

/-- `k π_u`, the expected number of classes of size `u` at the initial tilt. -/
noncomputable def dem (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ :=
  (k : ℝ) * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) u

theorem dem_pos (S : SZ n k p) (u : ℕ) : 0 < dem n k p u := mul_pos S.k_pos (pi_pos _ _ _ _)

theorem rho_eq (n k : ℕ) (p : ℝ) (u : ℕ) : rho n k p u = dem n k p u / v3Mu n p u := rfl

theorem sz_le {u : ℕ} (hu : u ∈ sz n p) : u ≤ v3ACut n p := by
  simp only [sz, Finset.mem_insert, Finset.mem_singleton] at hu; omega

theorem setsOf_sub {U : Finset ℕ} (hU : U ⊆ sz n p) : setsOf n U ⊆ labels n (v3ACut n p) := by
  intro W hW
  rw [labels_eq_setsOf]
  exact mem_setsOf.mpr (hU (mem_setsOf.mp hW))

/-- All insertions of labels of one size: the factor `Q_u` cancels against the number of sets that
fit, and the total is at most `2 k π_u`. -/
theorem insert_layer (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) {u : ℕ} (hu : u ∈ sz n p) {m : ℕ}
    (hm : m ≤ mStar n p) :
    ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter (Fits m M),
        lr p W * wt n k p (insert W M) ≤ 2 * dem n k p u * wt n k p M := by
  have hwM := wt_pos n k p M
  have hun : u ≤ n := (sz_le hu).trans S.aCut_loc.2.2.2
  have hmun := S.mu_pos hun
  have hd := S.dem_pos u
  have hM0 : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hM ⊢
    exact ⟨hM.1, hM.2.1, hM.2.2.trans (Nat.le_succ _)⟩
  have F := S.mfacts hM0
  set v := n - (matchingVerts M).card with hv
  have huv : u ≤ v := by have := F.hv; have := sz_le hu; omega
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  have hQ : 0 < Qfit n v u := by
    unfold Qfit
    have h1 : 0 < v.descFactorial u := Nat.descFactorial_pos.mpr huv
    have h2 : 0 < n.descFactorial u := Nat.descFactorial_pos.mpr hun
    positivity
  have hterm : ∀ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter (Fits m M),
      lr p W * wt n k p (insert W M)
        ≤ (1 - p) ^ (u.choose 2) * (2 * rho n k p u / Qfit n v u * wt n k p M) := by
    intro W hW
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hW
    have hWc := (Finset.mem_powersetCard.mp h1).2
    have hWΛ : W ∈ labels n (v3ACut n p) := by
      rw [labels_eq_setsOf]; exact mem_setsOf.mpr (hWc ▸ hu)
    have h4 := (S.insert_two hM hWΛ h2 (h3.trans hm)).2
    rw [hWc] at h4
    unfold lr
    rw [hWc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hQ]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((((Finset.univ : Finset (Fin n)).powersetCard u).filter (Fits m M)).card : ℝ)
      ≤ (v.choose u : ℝ) := by
    have h1 : ((Finset.univ : Finset (Fin n)).powersetCard u).filter (Fits m M)
        ⊆ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun W => W.card = u ∧ ∀ U ∈ M, Disjoint U W) := by
      intro W hW
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hW
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp h1).2, h2⟩
    exact_mod_cast (Finset.card_le_card h1).trans (card_avoid M u).le
  have hch : (v.choose u : ℝ) * (1 - p) ^ (u.choose 2) = Qfit n v u * v3Mu n p u := by
    rw [Qfit_eq hun S.hp1, div_mul_cancel₀ _ hmun.ne']; rfl
  have hρ : 0 ≤ rho n k p u := by rw [rho_eq]; positivity
  calc _ ≤ (v.choose u : ℝ) * ((1 - p) ^ (u.choose 2) * (2 * rho n k p u / Qfit n v u * wt n k p M)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((v.choose u : ℝ) * (1 - p) ^ (u.choose 2)) * (2 * rho n k p u / Qfit n v u * wt n k p M) := by ring
    _ = _ := by rw [hch, rho_eq]; field_simp

theorem sum_sizes {U : Finset ℕ} (P : Finset (Fin n) → Prop) (g : Finset (Fin n) → ℝ) :
    ∑ W ∈ (setsOf n U).filter P, g W
      = ∑ u ∈ U, ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter P, g W := by
  have hmaps : ∀ W ∈ (setsOf n U).filter P, W.card ∈ U := fun W hW =>
    mem_setsOf.mp (Finset.mem_filter.mp hW).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
  ext W
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, mem_setsOf]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩; exact ⟨⟨h3 ▸ hu, h2⟩, h3⟩

/-- A label is available with probability at most `1/10^6`. -/
theorem lr_small (S : SZ n k p) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    0 < lr p W ∧ lr p W ≤ 1 / 10 ^ 6 := by
  refine ⟨(lr_mem S.hp0 S.hp1 W).1, ?_⟩
  have hc := (S.label_loc hW).1
  have hsb := S.s0_bigH
  have hsb' := S.s0_big
  have hH0 := S.H_pos
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  unfold lr
  have e : (1 - p) ^ (W.card.choose 2) = Real.exp (-((W.card.choose 2 : ℕ) / v3H p)) := by
    have h1 : 1 - p = Real.exp (-(1 / v3H p)) := by
      rw [← S.q_eq]; unfold v3q; rw [neg_neg, Real.exp_log h1p]
    rw [h1, ← Real.exp_natCast_mul]; congr 1; ring
  rw [e, Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have hch : ((W.card.choose 2 : ℕ) : ℝ) = (W.card : ℝ) * (W.card - 1) / 2 := Nat.cast_choose_two ℝ _
  have h2 : 10 ^ 6 ≤ ((W.card.choose 2 : ℕ) : ℝ) / v3H p := by
    rw [le_div_iff₀ hH0, hch]
    have := S.hH
    nlinarith
  linarith [Real.add_one_le_exp (((W.card.choose 2 : ℕ) : ℝ) / v3H p)]

/-- **Lemma 16.2 for the corridor**: the layers `U` have `Dens` with `η` the largest price factor and
`K = 2 ∑_{u ∈ U} k π_u`. -/
theorem dens (S : SZ n k p) {U : Finset ℕ} (hU : U ⊆ sz n p) {η : ℝ} (hη1 : η ≤ 1) (hη0 : 0 ≤ η)
    (hη : ∀ u ∈ U, Real.exp (price n k p u) - 1 ≤ η) {m : ℕ} (hm : m ≤ m0 n p) :
    Dens m (wt n k p) (setsOf n U) (lr p) η (2 * ∑ u ∈ U, dem n k p u) where
  nn M := (wt_pos n k p M).le
  pos := wt_pos n k p ∅
  hr W hW := by have := S.lr_small (setsOf_sub hU hW); exact ⟨this.1.le, by linarith [this.2]⟩
  hη0 := hη0
  hη1 := hη1
  one M hM W hW hf := by
    have hP := priced_wt S.saddleFacts S.m0_le_mStar'
    have hM' : M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)) := by
      rw [mem_matchingsIn_iff] at hM ⊢
      exact ⟨hM.1.trans (setsOf_sub hU), hM.2.1, hM.2.2.trans hm⟩
    exact (hP.ins M hM' W (setsOf_sub hU hW) hf.1 (hf.2.trans hm)).trans
      (mul_le_mul_of_nonneg_right (hη _ (mem_setsOf.mp hW)) (wt_pos n k p M).le)
  all M hM := by
    have hM' : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) := by
      rw [mem_matchingsIn_iff] at hM ⊢
      exact ⟨hM.1.trans (setsOf_sub hU), hM.2.1, (hM.2.2.trans hm).trans S.m0_le_mStar'⟩
    rw [sum_sizes, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have := S.insert_layer hM' (hU hu) (hm.trans S.m0_le_mStar')
    linarith

/-- The price of a dense layer: `e^{P_u} - 1 ≤ 2 n^{0.002} k π_u / μ_u`. -/
theorem price_factor (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    Real.exp (price n k p u) - 1 ≤ 2 * rho n k p u * Real.exp (v3L n / 500) ∧
      0 ≤ Real.exp (price n k p u) - 1 := by
  have hun : u ≤ n := (sz_le hu).trans S.aCut_loc.2.2.2
  obtain ⟨hQ0, hQ⟩ := S.Qinv_le (sz_le hu)
  have hρ : 0 < rho n k p u := by rw [rho_eq]; exact div_pos (S.dem_pos u) (S.mu_pos hun)
  have hQi : 0 < (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ := inv_pos.mpr hQ0
  have e : Real.exp (price n k p u) = 1 + 2 * rho n k p u * (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ := by
    unfold price; rw [Real.exp_log (by positivity)]
  rw [e]
  constructor
  · have := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2 * rho n k p u by positivity)
    linarith
  · have : 0 < 2 * rho n k p u * (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ := by positivity
    linarith

end SZ

end ChiGnpE2E.Corr
