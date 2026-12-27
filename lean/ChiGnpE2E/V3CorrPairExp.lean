module

public import ChiGnpE2E.V3CorrScale
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# The Overlap of Two Matchings (`V3CorrPairExp`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The exponential moment behind Lemma 16.3 of Paper 13 v4. Fix a matching `M₁` covering the set `C₁`. For a
matching `M` covering `C` and leaving `V` uncovered put `ψ(M) = (n |C₁ ∩ C| - |C₁| |C|) / |V|`. When a
uniformly random set is added inside `V`, the increment of `ψ` has mean exactly `0` (`psi_mean`) and is
at most eight times the size of the set. So `E e^{λψ}` grows by a factor `1 + O(λ² a²)` per label. This
replaces the conditioning on common labels and the bounded-difference step of the printed proof.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- Adding one label to every matching, as an identity. -/
theorem sum_mt_succ_eq {U : Finset ℕ} (t : ℕ) (g : Finset (Finset (Fin n)) → ℝ) :
    ((t : ℝ) + 1) * ∑ M ∈ mt n U (t + 1), g M
      = ∑ M ∈ mt n U t, ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
          g (insert W M) := by
  have h1 : ((t : ℝ) + 1) * ∑ M ∈ mt n U (t + 1), g M
      = ∑ x ∈ (mt n U (t + 1)).sigma (fun M => M), g x.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    simp only [Finset.sum_const, (mem_mt.mp hM).2.2, nsmul_eq_mul]; push_cast; ring
  rw [h1, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1.erase x.2, x.2⟩) (fun y => ⟨insert y.2 y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hM, hW⟩ := Finset.mem_sigma.mp hx
    obtain ⟨m1, m2, m3⟩ := mem_mt.mp hM
    refine Finset.mem_sigma.mpr ⟨mem_mt.mpr ⟨(Finset.erase_subset _ _).trans m1, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨m1 hW, Finset.notMem_erase _ _, fun V hV => ?_⟩⟩
    · exact m2.subset (by exact_mod_cast Finset.erase_subset _ _)
    · simp only; rw [Finset.card_erase_of_mem hW, m3, Nat.add_sub_cancel]
    · obtain ⟨hne, hV'⟩ := Finset.mem_erase.mp hV
      exact m2 hV' hW hne
  · intro y hy
    obtain ⟨hM, hW⟩ := Finset.mem_sigma.mp hy
    obtain ⟨m1, m2, m3⟩ := mem_mt.mp hM
    obtain ⟨w1, w2, w3⟩ := Finset.mem_filter.mp hW
    refine Finset.mem_sigma.mpr ⟨mem_mt.mpr ⟨Finset.insert_subset w1 m1, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · rw [Finset.coe_insert]; exact m2.insert fun V hV _ => (w3 V hV).symm
    · simp only; rw [Finset.card_insert_of_notMem w2, m3]
  · intro x hx
    simp only [Finset.insert_erase (Finset.mem_sigma.mp hx).2]
  · intro y hy
    have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2.1
    simp only [Finset.erase_insert this]
  · intro x hx
    simp only [Finset.insert_erase (Finset.mem_sigma.mp hx).2]

/-- First moment of the intersection of a random `u`-subset of `S` with `C`. -/
theorem sum_inter_card {α : Type*} [DecidableEq α] (S C : Finset α) {u : ℕ} (hu : 1 ≤ u) :
    (S.card : ℝ) * ∑ W ∈ S.powersetCard u, ((W ∩ C).card : ℝ)
      = u * (S.card.choose u : ℝ) * ((S ∩ C).card : ℝ) := by
  obtain ⟨r, rfl⟩ : ∃ r, u = r + 1 := ⟨u - 1, by omega⟩
  have h1 : ∑ W ∈ S.powersetCard (r + 1), ((W ∩ C).card : ℝ)
      = ∑ x ∈ S ∩ C, (((S.powersetCard (r + 1)).filter (fun W => x ∈ W)).card : ℝ) := by
    have h2 : ∀ W ∈ S.powersetCard (r + 1), ((W ∩ C).card : ℝ) = ∑ x ∈ S ∩ C, if x ∈ W then (1 : ℝ) else 0 := by
      intro W hW
      have hWS := (Finset.mem_powersetCard.mp hW).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨a, b⟩; exact ⟨⟨hWS a, b⟩, a⟩
      · rintro ⟨⟨-, b⟩, a⟩; exact ⟨a, b⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∀ x ∈ S ∩ C, ((S.powersetCard (r + 1)).filter (fun W => x ∈ W)).card = (S.card - 1).choose r := by
    intro x hx
    have hxS := (Finset.mem_inter.mp hx).1
    rw [← Finset.card_erase_of_mem hxS, ← Finset.card_powersetCard]
    refine Finset.card_nbij' (fun W => W.erase x) (fun W => insert x W) ?_ ?_ ?_ ?_
    · intro W hW
      obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hW
      obtain ⟨h6, h7⟩ := Finset.mem_powersetCard.mp h4
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ h6, by
        rw [Finset.card_erase_of_mem h5, h7, Nat.add_sub_cancel]⟩
    · intro W hW
      obtain ⟨h6, h7⟩ := Finset.mem_powersetCard.mp hW
      have h8 : x ∉ W := fun h => Finset.notMem_erase x S (h6 h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset hxS (h6.trans (Finset.erase_subset _ _))
      · rw [Finset.card_insert_of_notMem h8, h7]
    · intro W hW; exact Finset.insert_erase (Finset.mem_filter.mp hW).2
    · intro W hW
      exact Finset.erase_insert fun h => Finset.notMem_erase x S ((Finset.mem_powersetCard.mp hW).1 h)
  rw [h1, Finset.sum_congr rfl fun x hx => by rw [h3 x hx], Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · have : S = ∅ := Finset.card_eq_zero.mp h
    subst this; simp
  · have h4 : S.card * (S.card - 1).choose r = S.card.choose (r + 1) * (r + 1) := by
      have := Nat.add_one_mul_choose_eq (S.card - 1) r
      rwa [Nat.sub_add_cancel h] at this
    have h5 : (S.card : ℝ) * ((S.card - 1).choose r : ℝ) = (S.card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast h4
    calc _ = ((S ∩ C).card : ℝ) * ((S.card : ℝ) * ((S.card - 1).choose r : ℝ)) := by ring
      _ = _ := by rw [h5]; ring

/-- The normalised covered overlap. -/
noncomputable def psi (C₁ : Finset (Fin n)) (M : Finset (Finset (Fin n))) : ℝ :=
  ((n : ℝ) * ((C₁ ∩ matchingVerts M).card : ℝ) - (C₁.card : ℝ) * ((matchingVerts M).card : ℝ))
    / ((n : ℝ) - ((matchingVerts M).card : ℝ))

theorem verts_insert (W : Finset (Fin n)) (M : Finset (Finset (Fin n))) :
    matchingVerts (insert W M) = W ∪ matchingVerts M := by
  unfold matchingVerts; rw [Finset.biUnion_insert]; rfl

/-- The sets that can be added to `M`. -/
theorem fits_eq {M : Finset (Finset (Fin n))} {u : ℕ} (hu : 1 ≤ u) :
    (Finset.univ : Finset (Finset (Fin n))).filter
      (fun W => W.card = u ∧ W ∉ M ∧ ∀ V ∈ M, Disjoint V W) = (matchingVerts M)ᶜ.powersetCard u := by
  ext W
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  have : (∀ V ∈ M, Disjoint V W) ↔ W ⊆ (matchingVerts M)ᶜ := by
    unfold matchingVerts
    rw [Finset.subset_compl_iff_disjoint_left, Finset.disjoint_biUnion_left]; rfl
  rw [this]
  constructor
  · rintro ⟨-, h1, -, h3⟩; exact ⟨h3, h1⟩
  · rintro ⟨h3, h1⟩
    refine ⟨Finset.mem_univ _, h1, fun h => ?_, h3⟩
    have h4 := this.mpr h3 W h
    rw [Finset.disjoint_self_iff_empty] at h4
    rw [h4] at h1; simp at h1; omega

/-- Increment of `ψ`: its mean over the added set is `0` and it is at most `8u`. -/
theorem psi_step (C₁ : Finset (Fin n)) {M : Finset (Finset (Fin n))} {u : ℕ} (hu : 1 ≤ u)
    (hV : 2 * (matchingVerts M).card ≤ n) (hun : 20 * u ≤ n) :
    ∑ W ∈ (matchingVerts M)ᶜ.powersetCard u, (psi C₁ (insert W M) - psi C₁ M) = 0 ∧
    ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u, |psi C₁ (insert W M) - psi C₁ M| ≤ 8 * u := by
  set C := matchingVerts M with hC
  set v : ℝ := (n : ℝ) - (C.card : ℝ) with hv
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC2 : (2 : ℝ) * C.card ≤ n := by exact_mod_cast hV
  have hu2 : (20 : ℝ) * u ≤ n := by exact_mod_cast hun
  have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hv0 : 0 < v := by linarith
  have hvu : 0 < v - u := by linarith
  have hC1n : (C₁.card : ℝ) ≤ n := by
    have := Finset.card_le_univ C₁; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hh1 : ((C₁ ∩ C).card : ℝ) ≤ C₁.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  set A : ℝ := (n : ℝ) * ((C₁ ∩ C).card : ℝ) - (C₁.card : ℝ) * (C.card : ℝ) with hA
  have hSc : ((Cᶜ).card : ℝ) = v := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by omega)]
  have hstep : ∀ W ∈ Cᶜ.powersetCard u, psi C₁ (insert W M) - psi C₁ M
      = (v * ((n : ℝ) * ((W ∩ C₁).card : ℝ) - (C₁.card : ℝ) * u) + u * A) / (v * (v - u)) := by
    intro W hW
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hW
    have hdis : Disjoint W C := Finset.subset_compl_iff_disjoint_right.mp h1
    have e1 : ((W ∪ C).card : ℝ) = u + C.card := by
      rw [Finset.card_union_of_disjoint hdis, h2]; push_cast; ring
    have e2 : ((C₁ ∩ (W ∪ C)).card : ℝ) = ((W ∩ C₁).card : ℝ) + ((C₁ ∩ C).card : ℝ) := by
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint, Finset.inter_comm C₁ W]
      · push_cast; ring
      · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdis)
    unfold psi
    rw [verts_insert, ← hC, e1, e2]
    have e3 : (n : ℝ) - (u + (C.card : ℝ)) = v - u := by rw [hv]; ring
    rw [e3, ← hv, ← hA]
    have hv1 := hv0.ne'
    have hv2 := hvu.ne'
    rw [div_sub_div _ _ hv2 hv1, div_eq_div_iff (mul_ne_zero hv2 hv1) (mul_ne_zero hv1 hv2)]
    rw [hA]; ring
  constructor
  · rw [Finset.sum_congr rfl hstep, ← Finset.sum_div]
    have h1 := sum_inter_card Cᶜ C₁ hu
    rw [hSc] at h1
    have h2 : ((Cᶜ ∩ C₁).card : ℝ) = C₁.card - ((C₁ ∩ C).card : ℝ) := by
      have h3 : (Cᶜ ∩ C₁).card + (C₁ ∩ C).card = C₁.card := by
        rw [Finset.inter_comm, ← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_add_card_inter]
      have h4 : ((Cᶜ ∩ C₁).card : ℝ) + ((C₁ ∩ C).card : ℝ) = C₁.card := by exact_mod_cast h3
      linarith
    have hcc : ((Cᶜ).card.choose u : ℝ) = ((Cᶜ.powersetCard u).card : ℝ) := by rw [Finset.card_powersetCard]
    rw [h2] at h1
    have h5 : ∑ W ∈ Cᶜ.powersetCard u, (v * ((n : ℝ) * ((W ∩ C₁).card : ℝ) - (C₁.card : ℝ) * u) + u * A) = 0 := by
      have h6 : ∑ W ∈ Cᶜ.powersetCard u, (v * ((n : ℝ) * ((W ∩ C₁).card : ℝ) - (C₁.card : ℝ) * u) + u * A)
          = n * (v * ∑ W ∈ Cᶜ.powersetCard u, ((W ∩ C₁).card : ℝ))
            + ((Cᶜ).card.choose u : ℝ) * (u * A - v * ((C₁.card : ℝ) * u)) := by
        rw [hcc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [h6, h1, hA, hv]; ring
    rw [h5, zero_div]
  · intro W hW
    rw [hstep W hW, abs_div, abs_of_pos (mul_pos hv0 hvu), div_le_iff₀ (mul_pos hv0 hvu)]
    have hg : ((W ∩ C₁).card : ℝ) ≤ u := by
      rw [← (Finset.mem_powersetCard.mp hW).2]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hg0 : (0 : ℝ) ≤ ((W ∩ C₁).card : ℝ) := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ C₁.card := Nat.cast_nonneg _
    have hcc0 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
    have hh0 : (0 : ℝ) ≤ ((C₁ ∩ C).card : ℝ) := Nat.cast_nonneg _
    have a1 : |(n : ℝ) * ((W ∩ C₁).card : ℝ) - (C₁.card : ℝ) * u| ≤ n * u := by
      rw [abs_le]; constructor
      · have := mul_le_mul_of_nonneg_right hC1n (show (0 : ℝ) ≤ u by linarith)
        have := mul_nonneg hn.le hg0; linarith
      · have := mul_le_mul_of_nonneg_left hg hn.le
        have := mul_nonneg hc0 (show (0 : ℝ) ≤ u by linarith); linarith
    have a2 : |A| ≤ n * n := by
      rw [hA, abs_le]; constructor
      · have := mul_le_mul hC1n (show (C.card : ℝ) ≤ n by linarith) hcc0 hn.le
        have := mul_nonneg hn.le hh0; linarith
      · have := mul_le_mul_of_nonneg_left (hh1.trans hC1n) hn.le
        have := mul_nonneg hc0 hcc0; linarith
    have a3 : |v * ((n : ℝ) * ((W ∩ C₁).card : ℝ) - (C₁.card : ℝ) * u) + u * A| ≤ v * (n * u) + u * (n * n) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hv0, abs_of_pos (show (0 : ℝ) < u by linarith)]
      gcongr
    refine a3.trans ?_
    have b1 : (n : ℝ) ≤ 2 * v := by linarith
    have b2 : (n : ℝ) ≤ 9 / 4 * (v - u) := by linarith
    have b3 : (n : ℝ) * n ≤ 2 * v * (9 / 4 * (v - u)) := mul_le_mul b1 b2 hn.le (by positivity)
    have b4 : v * (n * u) ≤ v * (9 / 4 * (v - u) * u) := by gcongr
    have b5 : u * ((n : ℝ) * n) ≤ u * (2 * v * (9 / 4 * (v - u))) := by gcongr
    have b6 : 0 < v * (v - u) * u := by positivity
    calc _ ≤ v * (9 / 4 * (v - u) * u) + u * (2 * v * (9 / 4 * (v - u))) := add_le_add b4 b5
      _ = 27 / 4 * (v * (v - u) * u) := by ring
      _ ≤ 8 * (v * (v - u) * u) := by linarith
      _ = _ := by ring

theorem exp_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx; linarith [(abs_le.mp this).2]

/-- Exponential moment of one increment. -/
theorem psi_exp_step (C₁ : Finset (Fin n)) {M : Finset (Finset (Fin n))} {u : ℕ} (hu : 1 ≤ u)
    (hV : 2 * (matchingVerts M).card ≤ n) (hun : 20 * u ≤ n) {l : ℝ} (hl0 : 0 ≤ l) (hl : l * (8 * u) ≤ 1) :
    ∑ W ∈ (matchingVerts M)ᶜ.powersetCard u, Real.exp (l * (psi C₁ (insert W M) - psi C₁ M))
      ≤ ((n - (matchingVerts M).card).choose u : ℝ) * (1 + 64 * l ^ 2 * u ^ 2) := by
  obtain ⟨h1, h2⟩ := psi_step C₁ hu hV hun
  have h3 : ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u, Real.exp (l * (psi C₁ (insert W M) - psi C₁ M))
      ≤ (1 + 64 * l ^ 2 * u ^ 2) + l * (psi C₁ (insert W M) - psi C₁ M) := by
    intro W hW
    have h4 := h2 W hW
    have h5 : |l * (psi C₁ (insert W M) - psi C₁ M)| ≤ l * (8 * u) := by
      rw [abs_mul, abs_of_nonneg hl0]; gcongr
    have h6 := exp_quad (h5.trans hl)
    have h7 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at h7
    have h8 : (l * (8 * u)) ^ 2 = 64 * l ^ 2 * (u : ℝ) ^ 2 := by ring
    linarith
  refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_zero, add_zero, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]

/-! ### The two-copy sum -/

/-- The sizes of a matching, as a multiset. -/
def prof {n : ℕ} (M : Finset (Finset (Fin n))) : Multiset ℕ := M.val.map Finset.card

theorem prof_insert {M : Finset (Finset (Fin n))} {W : Finset (Fin n)} (h : W ∉ M) :
    prof (insert W M) = W.card ::ₘ prof M := by
  unfold prof; rw [Finset.insert_val_of_notMem h, Multiset.map_cons]

theorem prof_sum {M : Finset (Finset (Fin n))} (hM : (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (prof M).sum = (matchingVerts M).card := by rw [card_verts hM]; rfl

/-- The two-copy weight of `M` against `M₁`. -/
noncomputable def two (p l : ℝ) (M₁ M : Finset (Finset (Fin n))) : ℝ :=
  prM p M * (prM p (M ∩ M₁))⁻¹ * Real.exp (l * psi (matchingVerts M₁) M)

/-- **The two-copy bound.** For any weight that depends only on the sizes, the coincidences with `M₁` and
the exponential tilt cost at most a factor `Kf |W|` per label. -/
theorem two_copy (S : SZ n k p) {U : Finset ℕ} (hU : U ⊆ sz n p) (M₁ : Finset (Finset (Fin n))) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l * (8 * v3ACut n p) ≤ 1) {Kf : ℕ → ℝ} {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ u ∈ U, ∀ M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)),
      (Qfit n (n - (matchingVerts M).card) u)⁻¹ ≤ Q)
    (hK : ∀ u ∈ U, 1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2
      + 3 * ((M₁.filter fun W => W.card = u).card : ℝ) * Q / v3Mu n p u ≤ Kf u)
    {t : ℕ} (ht : t ≤ m0 n p) {ω : Multiset ℕ → ℝ} (hω : ∀ m, 0 ≤ ω m) :
    ∑ M ∈ mt n U t, ω (prof M) * two p l M₁ M
      ≤ ∑ M ∈ mt n U t, ω (prof M) * (prM p M * ∏ W ∈ M, Kf W.card) := by
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  have ha := S.a_nat
  have hroom := S.room
  have hUpos : ∀ u ∈ U, 1 ≤ u ∧ u ≤ v3ACut n p := fun u hu => by
    have := hU hu; simp only [sz, Finset.mem_insert, Finset.mem_singleton] at this; omega
  have hKnn : ∀ u ∈ U, 0 ≤ Kf u := fun u hu => by
    refine le_trans ?_ (hK u hu)
    have := v3Mu_nonneg n u S.hp1.le
    positivity
  induction t generalizing ω with
  | zero =>
    refine Finset.sum_le_sum fun M hM => ?_
    have hM0 : M = ∅ := Finset.card_eq_zero.mp (mem_mt.mp hM).2.2
    subst hM0
    have e : two p l M₁ (∅ : Finset (Finset (Fin n))) = 1 := by
      unfold two psi
      simp [prM, matchingVerts]
    rw [e]; simp [prM]
  | succ t ih =>
    have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ ht0
    rw [sum_mt_succ_eq, sum_mt_succ_eq]
    -- the profile function one level down
    let ω' : Multiset ℕ → ℝ := fun m => ∑ u ∈ U,
      ω (u ::ₘ m) * ((1 - p) ^ (u.choose 2) * ((n - m.sum).choose u : ℝ) * Kf u)
    have hω' : ∀ m, 0 ≤ ω' m := fun m => Finset.sum_nonneg fun u hu =>
      mul_nonneg (hω _) (mul_nonneg (by positivity) (hKnn u hu))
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
    have hR : ∑ M ∈ mt n U t, ω' (prof M) * (prM p M * ∏ W ∈ M, Kf W.card)
        = ∑ M ∈ mt n U t, ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
            ω (prof (insert W M)) * (prM p (insert W M) * ∏ V ∈ insert W M, Kf V.card) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      obtain ⟨-, m2, -⟩ := mem_mt.mp hM
      rw [hsplit]
      simp only [ω']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have h2 : ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u,
          ω (prof (insert W M)) * (prM p (insert W M) * ∏ V ∈ insert W M, Kf V.card)
            = ω (u ::ₘ prof M) * ((1 - p) ^ (u.choose 2) * prM p M * (Kf u * ∏ V ∈ M, Kf V.card)) := by
        intro W hW
        obtain ⟨h3, h4⟩ := hnotin M u hu W hW
        unfold prM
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
    have htwo : 0 ≤ two p l M₁ M := by
      unfold two
      have := (S.prM_pos M).le
      have := (S.prM_pos (M ∩ M₁)).le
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
    have hpu : 0 < (1 - p) ^ (u.choose 2) := by positivity
    -- the factor for one added set
    have h2 : ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u,
        ω (prof (insert W M)) * two p l M₁ (insert W M)
          ≤ ω (u ::ₘ prof M) * two p l M₁ M * ((1 - p) ^ (u.choose 2)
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
      have e2 : prM p (insert W M) = (1 - p) ^ (u.choose 2) * prM p M := by
        unfold prM; rw [Finset.prod_insert h3, h4]
      rw [prof_insert h3, h4, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hω _)
      unfold two at htwo ⊢
      rw [e1, e2]
      by_cases h7 : W ∈ M₁
      · have e3 : prM p (insert W M ∩ M₁) = (1 - p) ^ (u.choose 2) * prM p (M ∩ M₁) := by
          rw [Finset.insert_inter_of_mem h7]
          have : W ∉ M ∩ M₁ := fun h => h3 (Finset.mem_inter.mp h).1
          unfold prM; rw [Finset.prod_insert this, h4]
        rw [e3, ite_eq_left h7]
        have hq := (S.prM_pos (M ∩ M₁)).ne'
        calc _ = prM p M * (prM p (M ∩ M₁))⁻¹ * Real.exp (l * psi (matchingVerts M₁) M) * E := by
              field_simp
          _ ≤ prM p M * (prM p (M ∩ M₁))⁻¹ * Real.exp (l * psi (matchingVerts M₁) M)
              * ((1 - p) ^ (u.choose 2) * E + 3) := by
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
    have hrhs : ω (u ::ₘ prof M) * ((1 - p) ^ (u.choose 2) * ((n - (prof M).sum).choose u : ℝ) * Kf u)
          * two p l M₁ M
        = ω (u ::ₘ prof M) * two p l M₁ M
          * ((1 - p) ^ (u.choose 2) * ((n - (matchingVerts M).card).choose u : ℝ) * Kf u) := by
      rw [prof_sum m2]; ring
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hω _) htwo)
    -- `p_u C(v, u) = Q_u μ_u`
    obtain ⟨hq0, -, hun'⟩ := S.Q_pos hMΛ u2
    have hmu := S.mu_pos hun'
    have h5 : (1 - p) ^ (u.choose 2) * ((n - (matchingVerts M).card).choose u : ℝ)
        = Qfit n (n - (matchingVerts M).card) u * v3Mu n p u := by
      rw [Qfit_eq hun' S.hp1, div_mul_cancel₀ _ hmu.ne']; unfold v3Mu; ring
    set X := (1 - p) ^ (u.choose 2) * ((n - (matchingVerts M).card).choose u : ℝ) with hX
    have hX0 : 0 < X := by rw [h5]; positivity
    have h6 : 1 ≤ X * (Q / v3Mu n p u) := by
      have h7 := hQ u hu M hMΛ
      rw [h5, mul_div_assoc', le_div_iff₀ hmu]
      have h8 : 1 ≤ Qfit n (n - (matchingVerts M).card) u * Q := by
        have := mul_le_mul_of_nonneg_left h7 hq0.le
        rwa [mul_inv_cancel₀ hq0.ne'] at this
      nlinarith
    set c := ((M₁.filter fun W => W.card = u).card : ℝ) with hc
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hua : (u : ℝ) ^ 2 ≤ (v3ACut n p : ℝ) ^ 2 := by gcongr
    calc _ ≤ (1 - p) ^ (u.choose 2) * (((n - (matchingVerts M).card).choose u : ℝ) * (1 + 64 * l ^ 2 * u ^ 2))
          + 3 * c := by gcongr
      _ = X * (1 + 64 * l ^ 2 * u ^ 2) + 3 * c * 1 := by rw [hX]; ring
      _ ≤ X * (1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2) + 3 * c * (X * (Q / v3Mu n p u)) := by gcongr
      _ = X * (1 + 64 * l ^ 2 * (v3ACut n p : ℝ) ^ 2 + 3 * c * Q / v3Mu n p u) := by ring
      _ ≤ X * Kf u := mul_le_mul_of_nonneg_left (hK u hu) hX0.le

end SZ

end ChiGnpE2E.Corr
