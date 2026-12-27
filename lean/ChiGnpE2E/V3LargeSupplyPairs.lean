module

public import ChiGnpE2E.V3LargeSupplyBasic

/-!
# Large-Supply Regime: Peeling Common Top Classes from a Pair of Colourings

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For two colourings `σ, τ` with the same capped profile, the cells of size exactly `a` are the common
top classes.  Deleting them leaves a residual pair on `n - j a` vertices with no cell of size `a`.
Restriction to the residual vertex set is injective on each fibre, which yields the exact
`R^j / j!` series (`R = m² / μ`) needed for the `e^{-R}` cancellation of `139B` (21).
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-- The cells of size exactly `a`: common top classes of `σ` and `τ`. -/
noncomputable def v3LSTopCells {n k : ℕ} (a : ℕ) (σ τ : Fin n → Fin k) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun x => overlapMatrix σ τ x.1 x.2 = a)

theorem mem_v3LSTopCells {n k a : ℕ} {σ τ : Fin n → Fin k} {x : Fin k × Fin k} :
    x ∈ v3LSTopCells a σ τ ↔ overlapMatrix σ τ x.1 x.2 = a := by
  simp [v3LSTopCells]

theorem mem_mapsWithProfile_iff {n k : ℕ} {b : Fin k → ℕ} {σ : Fin n → Fin k} :
    σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)) ↔ ∀ i, (colorClassFinset σ i).card = b i := by
  simp [mapsWithProfile]

/-- A cell of size `a` is a full class on both sides. -/
theorem v3ls_topCell_class_eq {n k a : ℕ} {σ τ : Fin n → Fin k} {i j : Fin k}
    (hσ : (colorClassFinset σ i).card ≤ a) (hτ : (colorClassFinset τ j).card ≤ a)
    (h : overlapMatrix σ τ i j = a) : ∀ w, σ w = i ↔ τ w = j := by
  have h1 : Finset.univ.filter (fun v : Fin n => σ v = i ∧ τ v = j) = colorClassFinset σ i :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, colorClassFinset] at hw ⊢; exact hw.1)
      (by unfold overlapMatrix at h; rw [h]; exact hσ)
  have h2 : Finset.univ.filter (fun v : Fin n => σ v = i ∧ τ v = j) = colorClassFinset τ j :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, colorClassFinset] at hw ⊢; exact hw.2)
      (by unfold overlapMatrix at h; rw [h]; exact hτ)
  intro w
  have h3 := Finset.ext_iff.mp (h1.symm.trans h2) w
  simpa [colorClassFinset] using h3

/-- Counting through an injection with prescribed range. -/
private theorem card_filter_comp_eq {v n : ℕ} {ι : Fin v → Fin n} (hι : Function.Injective ι)
    {W : Finset (Fin n)} (hW : ∀ y, y ∈ W ↔ ∃ x, ι x = y) (P : Fin n → Prop) :
    (Finset.univ.filter (fun x : Fin v => P (ι x))).card
      = (Finset.univ.filter (fun y : Fin n => y ∈ W ∧ P y)).card := by
  refine Finset.card_bij (fun x _ => ι x) ?_ (fun _ _ _ _ h => hι h) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(hW _).mpr ⟨x, rfl⟩, hx⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨x, rfl⟩ := (hW y).mp hy.1
    exact ⟨x, by simpa using hy.2, rfl⟩

/-- **Peeling lemma.** Fix `σ` and a set `G` of top cells realised by some `τ₀`.  There is an
injection `ι` of the residual vertex set such that every `τ` with top cells `G` restricts to a
residual colouring, with all cells accounted for exactly, and `τ ↦ τ ∘ ι` is injective. -/
theorem v3ls_peel {n k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ} (hb : ∀ i, b i ≤ a)
    {σ τ₀ : Fin n → Fin k} (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    (hτ₀ : τ₀ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    {G : Finset (Fin k × Fin k)} (hG₀ : v3LSTopCells a σ τ₀ = G) :
    (∀ i ∈ G.image Prod.fst, b i = a) ∧ (∀ i ∈ G.image Prod.snd, b i = a)
    ∧ (G.image Prod.fst).card = G.card ∧ (G.image Prod.snd).card = G.card
    ∧ ∃ v : ℕ, v + G.card * a = n ∧ ∃ ι : Fin v → Fin n, Function.Injective ι
      ∧ (∀ i, (colorClassFinset (fun x => σ (ι x)) i).card = if i ∈ G.image Prod.fst then 0 else b i)
      ∧ (∀ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)), v3LSTopCells a σ τ = G →
          (∀ i, (colorClassFinset (fun x => τ (ι x)) i).card
              = if i ∈ G.image Prod.snd then 0 else b i)
          ∧ (∀ i j, overlapMatrix σ τ i j
              = (if (i, j) ∈ G then a else 0) + overlapMatrix (fun x => σ (ι x)) (fun x => τ (ι x)) i j)
          ∧ (∀ i j, overlapMatrix (fun x => σ (ι x)) (fun x => τ (ι x)) i j ≠ a)
          ∧ (∀ i j, (i, j) ∈ G → overlapMatrix (fun x => σ (ι x)) (fun x => τ (ι x)) i j = 0))
      ∧ (∀ τ₁ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)),
          ∀ τ₂ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)),
          v3LSTopCells a σ τ₁ = G → v3LSTopCells a σ τ₂ = G →
          (fun x => τ₁ (ι x)) = (fun x => τ₂ (ι x)) → τ₁ = τ₂) := by
  have hσb := mem_mapsWithProfile_iff.mp hσ
  have key : ∀ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)), v3LSTopCells a σ τ = G →
      ∀ i j, (i, j) ∈ G → ∀ w, σ w = i ↔ τ w = j := by
    intro τ hτ hG i j hij
    have hτb := mem_mapsWithProfile_iff.mp hτ
    rw [← hG, mem_v3LSTopCells] at hij
    exact v3ls_topCell_class_eq ((hσb i).le.trans (hb i)) ((hτb j).le.trans (hb j)) hij
  have hτ₀b := mem_mapsWithProfile_iff.mp hτ₀
  have hsize : ∀ i j, (i, j) ∈ G → b i = a ∧ b j = a := by
    intro i j hij
    have h1 := key τ₀ hτ₀ hG₀ i j hij
    have h2 : overlapMatrix σ τ₀ i j = a := by rw [← hG₀, mem_v3LSTopCells] at hij; exact hij
    have h3 : overlapMatrix σ τ₀ i j ≤ (colorClassFinset σ i).card := by
      unfold overlapMatrix colorClassFinset
      exact Finset.card_le_card (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1)
    have h4 : overlapMatrix σ τ₀ i j ≤ (colorClassFinset τ₀ j).card := by
      unfold overlapMatrix colorClassFinset
      exact Finset.card_le_card (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2)
    rw [hσb] at h3; rw [hτ₀b] at h4
    exact ⟨le_antisymm (hb i) (h2 ▸ h3), le_antisymm (hb j) (h2 ▸ h4)⟩
  have hne : ∀ i j, (i, j) ∈ G → ∃ w, σ w = i := by
    intro i j hij
    have h1 : 0 < (colorClassFinset σ i).card := by rw [hσb, (hsize i j hij).1]; exact ha
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
    exact ⟨w, by simpa [colorClassFinset] using hw⟩
  have hfst : Set.InjOn Prod.fst (G : Set (Fin k × Fin k)) := by
    rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 (rfl : i = i')
    obtain ⟨w, hw⟩ := hne i j h1
    have e1 := (key τ₀ hτ₀ hG₀ i j h1 w).mp hw
    have e2 := (key τ₀ hτ₀ hG₀ i j' h2 w).mp hw
    rw [← e1, ← e2]
  have hsnd : Set.InjOn Prod.snd (G : Set (Fin k × Fin k)) := by
    rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 (rfl : j = j')
    obtain ⟨w, hw⟩ := hne i j h1
    have e1 := (key τ₀ hτ₀ hG₀ i j h1 w).mp hw
    have e2 := (key τ₀ hτ₀ hG₀ i' j h2 w).mpr e1
    rw [← hw, ← e2]
  have hcard1 := Finset.card_image_of_injOn hfst
  have hcard2 := Finset.card_image_of_injOn hsnd
  set J₁ := G.image Prod.fst
  set J₂ := G.image Prod.snd
  have hJ₁ : ∀ i ∈ J₁, b i = a := by
    intro i hi
    obtain ⟨⟨i', j⟩, hij, rfl⟩ := Finset.mem_image.mp hi
    exact (hsize _ _ hij).1
  have hJ₂ : ∀ i ∈ J₂, b i = a := by
    intro i hi
    obtain ⟨⟨i', j⟩, hij, rfl⟩ := Finset.mem_image.mp hi
    exact (hsize _ _ hij).2
  set W : Finset (Fin n) := Finset.univ.filter (fun w => σ w ∉ J₁)
  have hWcard : W.card + G.card * a = n := by
    have h1 : (Finset.univ.filter (fun w : Fin n => σ w ∈ J₁)).card = G.card * a := by
      rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := J₁)
        (fun w hw => by simpa using hw), ← hcard1, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hJ₁ i hi, ← hσb i, Finset.filter_filter]
      unfold colorClassFinset
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun w : Fin n => σ w ∈ J₁)
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    have h3 : W.card = (Finset.univ.filter (fun w : Fin n => ¬ σ w ∈ J₁)).card := by
      simp only [W]
    rw [h3]; omega
  let ι : Fin W.card → Fin n := W.orderEmbOfFin rfl
  have hι : Function.Injective ι := (W.orderEmbOfFin rfl).injective
  have hrange : ∀ y, y ∈ W ↔ ∃ x, ι x = y := by
    intro y
    have := Finset.range_orderEmbOfFin W rfl
    rw [← Finset.mem_coe, ← this, Set.mem_range]
  refine ⟨hJ₁, hJ₂, hcard1, hcard2, W.card, hWcard, ι, hι, ?_, ?_, ?_⟩
  · intro i
    unfold colorClassFinset
    refine Eq.trans (b := (Finset.univ.filter (fun y : Fin n => y ∈ W ∧ σ y = i)).card)
      (by convert card_filter_comp_eq hι hrange (fun y => σ y = i)) ?_
    split_ifs with hi
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      rintro w - ⟨hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2 hi
    · rw [← hσb i]; unfold colorClassFinset
      congr 1; ext w; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
  · intro τ hτ hG
    have hτb := mem_mapsWithProfile_iff.mp hτ
    have hk := key τ hτ hG
    have hmemW : ∀ w, w ∈ W ↔ τ w ∉ J₂ := by
      intro w
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
      constructor
      · intro h
        obtain ⟨⟨i, j⟩, hij, hi⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨(i, j), hij, ((hk i j hij w).mp hi.symm).symm⟩
      · intro h
        obtain ⟨⟨i, j⟩, hij, hj⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨(i, j), hij, ((hk i j hij w).mpr hj.symm).symm⟩
    have hres : ∀ i j, overlapMatrix (fun x => σ (ι x)) (fun x => τ (ι x)) i j
        = (Finset.univ.filter (fun y : Fin n => y ∈ W ∧ (σ y = i ∧ τ y = j))).card := by
      intro i j; unfold overlapMatrix
      convert card_filter_comp_eq hι hrange (fun y => σ y = i ∧ τ y = j)
    have hcellG : ∀ i j, (i, j) ∈ G →
        overlapMatrix (fun x => σ (ι x)) (fun x => τ (ι x)) i j = 0 := by
      intro i j hij
      rw [hres]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      rintro w - ⟨hw, rfl, -⟩
      exact (Finset.mem_filter.mp hw).2 (Finset.mem_image.mpr ⟨_, hij, rfl⟩)
    have hcellN : ∀ i j, (i, j) ∉ G →
        overlapMatrix (fun x => σ (ι x)) (fun x => τ (ι x)) i j = overlapMatrix σ τ i j := by
      intro i j hij
      rw [hres]; unfold overlapMatrix
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hw => hij ?_⟩
      obtain ⟨⟨i', j'⟩, hij', hi'⟩ := Finset.mem_image.mp hw
      have h1 : i' = i := hi'.trans h.1
      have h2 : j' = j := ((hk i' j' hij' w).mp hi'.symm).symm.trans h.2
      rw [← h1, ← h2]; exact hij'
    refine ⟨?_, ?_, ?_, hcellG⟩
    · intro i
      unfold colorClassFinset
      refine Eq.trans (b := (Finset.univ.filter (fun y : Fin n => y ∈ W ∧ τ y = i)).card)
        (by convert card_filter_comp_eq hι hrange (fun y => τ y = i)) ?_
      split_ifs with hi
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
        rintro w - ⟨hw, rfl⟩
        exact (hmemW w).mp hw hi
      · rw [← hτb i]; unfold colorClassFinset
        congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨(hmemW w).mpr (h ▸ hi), h⟩⟩
    · intro i j
      split_ifs with hij
      · rw [hcellG i j hij, add_zero]
        rw [← hG, mem_v3LSTopCells] at hij; exact hij
      · rw [hcellN i j hij, zero_add]
    · intro i j
      by_cases hij : (i, j) ∈ G
      · rw [hcellG i j hij]; exact ha.ne
      · rw [hcellN i j hij]
        intro h; exact hij (by rw [← hG, mem_v3LSTopCells]; exact h)
  · intro τ₁ h1 τ₂ h2 hG1 hG2 heq
    funext w
    by_cases hw : w ∈ W
    · obtain ⟨x, rfl⟩ := (hrange w).mp hw
      exact congrFun heq x
    · have hw' : σ w ∈ J₁ := by
        by_contra h; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨⟨i, j⟩, hij, hi⟩ := Finset.mem_image.mp hw'
      rw [(key τ₁ h1 hG1 i j hij w).mp hi.symm, (key τ₂ h2 hG2 i j hij w).mp hi.symm]

/-- Bad-edge count splits as `|G| C(a,2)` plus the residual count. -/
theorem v3ls_badEdges_peel {n k a v : ℕ} {σ τ : Fin n → Fin k} {σ' τ' : Fin v → Fin k}
    {G : Finset (Fin k × Fin k)}
    (h : ∀ i j, overlapMatrix σ τ i j = (if (i, j) ∈ G then a else 0) + overlapMatrix σ' τ' i j)
    (h0 : ∀ i j, (i, j) ∈ G → overlapMatrix σ' τ' i j = 0) :
    overlapBadEdges σ τ = G.card * a.choose 2 + overlapBadEdges σ' τ' := by
  unfold overlapBadEdges
  have h1 : ∀ i j, (overlapMatrix σ τ i j).choose 2
      = (if (i, j) ∈ G then a.choose 2 else 0) + (overlapMatrix σ' τ' i j).choose 2 := by
    intro i j; rw [h]
    split_ifs with hij
    · rw [h0 i j hij]; simp
    · simp
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_product' Finset.univ Finset.univ (fun i j => if (i, j) ∈ G then a.choose 2 else 0),
    ← Finset.sum_filter]
  simp

/-- Same splitting for any per-cell statistic vanishing at `0` (used for the large-cell mass). -/
theorem v3ls_cellSum_peel {n k a v : ℕ} {σ τ : Fin n → Fin k} {σ' τ' : Fin v → Fin k}
    {G : Finset (Fin k × Fin k)} (g : ℕ → ℕ) (hg : g 0 = 0)
    (h : ∀ i j, overlapMatrix σ τ i j = (if (i, j) ∈ G then a else 0) + overlapMatrix σ' τ' i j)
    (h0 : ∀ i j, (i, j) ∈ G → overlapMatrix σ' τ' i j = 0) :
    ∑ i, ∑ j, g (overlapMatrix σ τ i j) = G.card * g a + ∑ i, ∑ j, g (overlapMatrix σ' τ' i j) := by
  have h1 : ∀ i j, g (overlapMatrix σ τ i j)
      = (if (i, j) ∈ G then g a else 0) + g (overlapMatrix σ' τ' i j) := by
    intro i j; rw [h]
    split_ifs with hij
    · rw [h0 i j hij]; simp [hg]
    · simp
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_product' Finset.univ Finset.univ (fun i j => if (i, j) ∈ G then g a else 0),
    ← Finset.sum_filter]
  simp

/-! ### Numerical cost of peeling -/

/-- Edge-density facts at a typical `M`. -/
theorem v3ls_typ_density {n M : ℕ} {p L₀ : ℝ} (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) (h : V3LSHyp n p L₀)
    (hM : V3LSTyp n M p) :
    (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) ∧ (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2
      ∧ |(M : ℝ) / (n.choose 2 : ℝ) - p| ≤ 4 / n
      ∧ 2 * M ≤ n.choose 2 ∧ (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 10 ^ 4
      ∧ |-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) - v3q p| ≤ 8 / n := by
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h.basic hL₀
  have hLpos : 0 < v3L n := by linarith
  have hnL : (10 ^ 6 : ℝ) ≤ n := by
    rw [← v3ls_exp_L hLpos]; linarith [Real.add_one_le_exp (v3L n)]
  have hnpos : (0 : ℝ) < n := by linarith
  have hN : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hN1 : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by rw [hN]; nlinarith
  have hN2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hN]; nlinarith
  set N : ℝ := (n.choose 2 : ℝ)
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN1
  have hLp : v3L n * p ≤ 4 := by rw [mul_comm]; exact h.p_hi
  have hdev : |(M : ℝ) / N - p| ≤ 4 / n := by
    have h1 : (M : ℝ) / N - p = ((M : ℝ) - p * N) / N := by field_simp
    rw [h1, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    refine hM.trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : v3L n * p * N ≤ 4 * N := mul_le_mul_of_nonneg_right hLp hNpos.le
    have h3 : (4 / (n : ℝ) * N) ^ 2 = 4 * N * (4 * N / (n : ℝ) ^ 2) := by ring
    have h4 : 1 ≤ 4 * N / (n : ℝ) ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [h3]; nlinarith
  have h4n : 4 / (n : ℝ) ≤ 4 / 10 ^ 6 := by gcongr
  have hMN : (M : ℝ) / N ≤ 1 / 10 ^ 4 := by
    have := (abs_le.mp hdev).2
    norm_num at hp5 h4n ⊢; linarith
  have h2M : 2 * M ≤ n.choose 2 := by
    have h1 : (M : ℝ) ≤ 1 / 10 ^ 4 * N := (div_le_iff₀ hNpos).mp hMN
    have h2 : (2 : ℝ) * M ≤ N := by linarith
    have h3 : (2 : ℝ) * M ≤ (n.choose 2 : ℝ) := h2
    exact_mod_cast h3
  refine ⟨hN1, hN2, hdev, h2M, hMN, ?_⟩
  unfold v3q
  have hx1 : (0 : ℝ) < 1 - (M : ℝ) / N := by linarith [show (1 : ℝ) / 10 ^ 4 < 1 by norm_num]
  have hx2 : (1 : ℝ) / 2 ≤ 1 - (M : ℝ) / N := by linarith [show (1 : ℝ) / 10 ^ 4 ≤ 1 / 2 by norm_num]
  have hy2 : (1 : ℝ) / 2 ≤ 1 - p := by linarith [show (1 : ℝ) / 10 ^ 5 ≤ 1 / 2 by norm_num]
  have hy1 : 0 < 1 - p := by linarith
  have e1 := Real.log_le_sub_one_of_pos (div_pos hx1 hy1)
  have e2 := Real.log_le_sub_one_of_pos (div_pos hy1 hx1)
  rw [Real.log_div hx1.ne' hy1.ne'] at e1
  rw [Real.log_div hy1.ne' hx1.ne'] at e2
  have f1 : (1 - (M : ℝ) / N) / (1 - p) - 1 ≤ 8 / n := by
    rw [div_sub_one hy1.ne', div_le_iff₀ hy1]
    have := (abs_le.mp hdev).1
    have h8 : 4 / (n : ℝ) ≤ 8 / n * (1 - p) := by
      have : 8 / (n : ℝ) = 2 * (4 / n) := by ring
      nlinarith [show 0 < 4 / (n : ℝ) by positivity]
    linarith
  have f2 : (1 - p) / (1 - (M : ℝ) / N) - 1 ≤ 8 / n := by
    rw [div_sub_one hx1.ne', div_le_iff₀ hx1]
    have := (abs_le.mp hdev).2
    have h8 : 4 / (n : ℝ) ≤ 8 / n * (1 - (M : ℝ) / N) := by
      have : 8 / (n : ℝ) = 2 * (4 / n) := by ring
      nlinarith [show 0 < 4 / (n : ℝ) by positivity]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Vertex factor: `v! (a!)^j / n! ≤ exp((j a)² / v) · C(n, a)^{-j}` for `v + j a = n`. -/
theorem v3ls_vertex_factor {n a j v : ℕ} (hv : v + j * a = n) (hv0 : 0 < v) (han : a ≤ n) :
    (v.factorial : ℝ) * (a.factorial : ℝ) ^ j / (n.factorial : ℝ)
      ≤ Real.exp (((j : ℝ) * a) ^ 2 / v) * ((n.choose a : ℝ) ^ j)⁻¹ := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv0
  set C := (n.choose a : ℝ)
  have hCpos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos han)
  have hvR : (n : ℝ) = v + (j : ℝ) * a := by exact_mod_cast hv.symm
  have hjan' : j * a ≤ n := by omega
  have h4 : (v : ℝ) ^ (j * a) * v.factorial ≤ n.factorial := by
    have e1 := pow_sub_le_descFactorial n (j * a) hjan'
    have e2 := Nat.factorial_mul_descFactorial hjan'
    have e3 : n - j * a = v := by omega
    rw [e3] at e1 e2
    have e4 : v ^ (j * a) * v.factorial ≤ n.factorial := by
      rw [← e2, mul_comm v.factorial]; exact Nat.mul_le_mul_right _ e1
    exact_mod_cast e4
  have h2 : C ^ j * (a.factorial : ℝ) ^ j ≤ (n : ℝ) ^ (j * a) := by
    have e1 : C ≤ (n : ℝ) ^ a / a.factorial := choose_le_pow_div_factorial n a
    rw [le_div_iff₀ (by positivity)] at e1
    rw [← mul_pow, mul_comm j a, pow_mul]
    exact pow_le_pow_left₀ (by positivity) e1 j
  have h3 : (n : ℝ) ^ (j * a) ≤ Real.exp (((j : ℝ) * a) ^ 2 / v) * (v : ℝ) ^ (j * a) := by
    have e1 : (n : ℝ) ≤ Real.exp ((j : ℝ) * a / v) * v := by
      have := Real.add_one_le_exp ((j : ℝ) * a / v)
      calc (n : ℝ) = ((j : ℝ) * a / v + 1) * v := by field_simp; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right this hvpos.le
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) e1 (j * a)).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (v.factorial : ℝ) * (a.factorial : ℝ) ^ j * C ^ j
      = v.factorial * (C ^ j * (a.factorial : ℝ) ^ j) := by ring
    _ ≤ v.factorial * (Real.exp (((j : ℝ) * a) ^ 2 / v) * (v : ℝ) ^ (j * a)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg _)
    _ = Real.exp (((j : ℝ) * a) ^ 2 / v) * ((v : ℝ) ^ (j * a) * v.factorial) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

/-- Edge factor: `C(N, M) / C(N - x, M) ≤ exp(q_M x + x² / N)`. -/
theorem v3ls_edge_factor {N M x : ℕ} (hN4 : 4 ≤ N) (h4x : 4 * x ≤ N) (h2M : 2 * M ≤ N)
    (hMN : (M : ℝ) / (N : ℝ) ≤ 1 / 10 ^ 4) :
    ((N.choose M : ℝ) / ((N - x).choose M : ℝ))
      ≤ Real.exp (-Real.log (1 - (M : ℝ) / (N : ℝ)) * x + (x : ℝ) ^ 2 / N) := by
  have hNn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e1 := (v3_log_fixedM_avoid_bounds hN4 h4x h2M).1
  have hc1 : (0 : ℝ) < (N - x).choose M := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < N.choose M := by exact_mod_cast Nat.choose_pos (by omega)
  have hx4 : 4 * (x : ℝ) ≤ N := by exact_mod_cast h4x
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  set pU := (M : ℝ) / (N : ℝ)
  have hpU0 : 0 ≤ pU := by positivity
  norm_num at hMN
  have hr : pU / (1 - pU) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hy : 0 ≤ (x : ℝ) ^ 2 / N := by positivity
  have t1 : pU / (1 - pU) * ((x : ℝ) ^ 2 / (2 * N)) ≤ (x : ℝ) ^ 2 / N / 2 := by
    calc pU / (1 - pU) * ((x : ℝ) ^ 2 / (2 * N)) ≤ 1 * ((x : ℝ) ^ 2 / (2 * N)) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by field_simp
  have t2 : 8 * pU * (x : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 / N / 2 := by
    have : 8 * pU * (x : ℝ) ^ 3 / (N : ℝ) ^ 2 = (8 * pU * ((x : ℝ) / N)) * ((x : ℝ) ^ 2 / N) := by
      field_simp
    rw [this]
    have u : (x : ℝ) / N ≤ 1 := by rw [div_le_one hNn]; linarith
    have u0 : 0 ≤ (x : ℝ) / N := by positivity
    have u1 : 8 * pU * ((x : ℝ) / N) ≤ 1 / 2 := by nlinarith
    calc _ ≤ 1 / 2 * ((x : ℝ) ^ 2 / N) := mul_le_mul_of_nonneg_right u1 hy
      _ = _ := by ring
  have e2 : -(-Real.log (1 - pU) * x + (x : ℝ) ^ 2 / N)
      ≤ Real.log (((N - x).choose M : ℝ) / (N.choose M : ℝ)) := by linarith
  have e3 := (Real.le_log_iff_exp_le (div_pos hc1 hc2)).mp e2
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hc2, one_mul] at e3
  rw [div_le_iff₀ hc1]; linarith

/-- Size bookkeeping for `j ≤ 10^10 √n / L^{5/2}` peeled classes (`s = √n`). -/
private theorem v3ls_peel_sizes {L s a B j ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hLε : 10 ^ 30 / ε ≤ L) (hs : 0 < s) (ha0 : 0 ≤ a) (hj0 : 0 ≤ j) (hB0 : 0 ≤ B)
    (ha : a ≤ 21 / 10 * L ^ 2) (hB : B ≤ a ^ 2 / 2)
    (hj : j * (L ^ 2 * Real.sqrt L) ≤ 10 ^ 10 * s) (hpoly : 10 ^ 13 * L ^ 4 ≤ ε / 8 * s) :
    (j * a) ^ 2 ≤ ε / 16 * s ^ 2 ∧ j * B ≤ ε / 2400 * s ^ 2 := by
  have hεL : 10 ^ 30 ≤ L * ε := (div_le_iff₀ hε).mp hLε
  have hL30 : (10 : ℝ) ^ 30 ≤ L := by
    have : (10 : ℝ) ^ 30 ≤ 10 ^ 30 / ε := by rw [le_div_iff₀ hε]; nlinarith
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL30
  have hsL1 : 1 ≤ Real.sqrt L := by
    rw [Real.one_le_sqrt]; exact le_trans (by norm_num) hL30
  have hsLsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have hja : (j * a) * Real.sqrt L ≤ 21 / 10 * 10 ^ 10 * s := by
    have h1 : (j * a) * Real.sqrt L ≤ (j * (21 / 10 * L ^ 2)) * Real.sqrt L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hj0) (Real.sqrt_nonneg _)
    linarith
  constructor
  · have h1 := pow_le_pow_left₀ (by positivity) hja 2
    have h2 : ((j * a) * Real.sqrt L) ^ 2 = (j * a) ^ 2 * L := by rw [mul_pow, hsLsq]
    have h3 : (21 / 10 * 10 ^ 10 * s) ^ 2 ≤ 5 * 10 ^ 20 * s ^ 2 := by
      have : (21 / 10 * 10 ^ 10 * s) ^ 2 = 441 / 100 * 10 ^ 20 * s ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg s]
    rw [h2] at h1
    have h4 : (j * a) ^ 2 * (10 ^ 30) ≤ (j * a) ^ 2 * (L * ε) :=
      mul_le_mul_of_nonneg_left hεL (sq_nonneg _)
    have h5 : (j * a) ^ 2 * (L * ε) ≤ 5 * 10 ^ 20 * s ^ 2 * ε := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h1.trans h3) hε.le
    have h6 : 0 ≤ s ^ 2 * ε := by positivity
    have h7 := h4.trans h5
    norm_num at h7
    linarith
  · have h0 : j * L ^ 2 ≤ 10 ^ 10 * s := by
      have h1 : j * L ^ 2 * 1 ≤ j * L ^ 2 * Real.sqrt L :=
        mul_le_mul_of_nonneg_left hsL1 (by positivity)
      linarith
    have hB3 : B ≤ 3 * L ^ 4 := by
      have h2 : a ^ 2 ≤ (21 / 10 * L ^ 2) ^ 2 := pow_le_pow_left₀ ha0 ha 2
      have h3 : (21 / 10 * L ^ 2) ^ 2 = 441 / 100 * L ^ 4 := by ring
      have h4 : 0 ≤ L ^ 4 := by positivity
      linarith
    have h1 : j * B ≤ 3 * L ^ 2 * (10 ^ 10 * s) := by
      calc j * B ≤ j * (3 * L ^ 4) := mul_le_mul_of_nonneg_left hB3 hj0
        _ = 3 * L ^ 2 * (j * L ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h0 (by positivity)
    have h2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (le_trans (by norm_num) hL30) (by norm_num)
    have h3 : L ^ 2 * s ≤ L ^ 4 * s := mul_le_mul_of_nonneg_right h2 hs.le
    have h4 : 10 ^ 13 * L ^ 4 * s ≤ ε / 8 * s * s := mul_le_mul_of_nonneg_right hpoly hs.le
    norm_num at h1 h4 ⊢
    nlinarith

private theorem v3ls_peel_coeff_aux {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M j v : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      (j : ℝ) ≤ 10 ^ 10 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n)) →
      v + j * v3ACut n p = n →
      ((v.factorial : ℝ) * ((v3ACut n p).factorial : ℝ) ^ j / (n.factorial : ℝ))
        * (((n.choose 2).choose M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2).choose M : ℝ))
        ≤ Real.exp ε * ((v3LSMu n p) ^ j)⁻¹ := by
  obtain ⟨X₁, hX₁⟩ := v3ls_poly_le_exp (10 ^ 13) 4 (c := 1 / 2) (ε := ε / 8) (by norm_num) (by positivity)
  refine ⟨max (max (10 ^ 6) X₁) (10 ^ 30 / ε), (le_max_left _ _).trans (le_max_left _ _),
    fun n M j v p h hM hj hv => ?_⟩
  have hL₀ : (10 ^ 6 : ℝ) ≤ max (max (10 ^ 6) X₁) (10 ^ 30 / ε) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hb := h.bounds hL₀
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h.basic hL₀
  obtain ⟨hN1, hN2, hdev, h2M, hMN, hqM⟩ := v3ls_typ_density hL₀ h hM
  have hLX : X₁ ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans h.L_ge
  have hLε : 10 ^ 30 / ε ≤ v3L n := (le_max_right _ _).trans h.L_ge
  have hpoly := hX₁ _ hLX
  have hLpos : 0 < v3L n := by linarith
  have hs : Real.exp (1 / 2 * v3L n) = Real.sqrt n := by rw [v3ls_sqrt_n hLpos]; congr 1; ring
  rw [hs] at hpoly
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnpos.le
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hBa : ((v3ACut n p).choose 2 : ℝ) ≤ (v3ACut n p : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [show (0 : ℝ) ≤ v3ACut n p from Nat.cast_nonneg _]
  obtain ⟨hz1, hz2⟩ := v3ls_peel_sizes hε hε1 hLε hspos (Nat.cast_nonneg (v3ACut n p))
    (Nat.cast_nonneg j) (Nat.cast_nonneg ((v3ACut n p).choose 2)) hb.a_nat_hi hBa
    ((le_div_iff₀ (by positivity)).mp hj) hpoly
  rw [hs2] at hz1 hz2
  have hn6 : (10 : ℝ) ^ 6 ≤ n := by
    rw [← v3ls_exp_L hLpos]; linarith [Real.add_one_le_exp (v3L n)]
  have hεn : ε * n ≤ n := mul_le_of_le_one_left hnpos.le hε1
  have hjan : (j : ℝ) * v3ACut n p ≤ n / 2 := by
    have h3 : ((j : ℝ) * v3ACut n p) ^ 2 ≤ (n / 2) ^ 2 := by nlinarith only [hz1, hεn, hn6]
    exact (abs_le_of_sq_le_sq' h3 (by positivity)).2
  have hvR : (v : ℝ) = n - (j : ℝ) * v3ACut n p := by
    have : ((v + j * v3ACut n p : ℕ) : ℝ) = n := by exact_mod_cast hv
    push_cast at this; linarith
  have hv2 : (n : ℝ) / 2 ≤ v := by rw [hvR]; linarith
  have hvpos : (0 : ℝ) < v := by linarith
  have han : v3ACut n p ≤ n := by
    unfold v3ACut
    refine Finset.sup_le fun i hi => ?_
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    simp only [id]; omega
  have hvert := v3ls_vertex_factor hv (by exact_mod_cast hvpos) han
  have hve : ((j : ℝ) * v3ACut n p) ^ 2 / v ≤ ε / 8 := by
    rw [div_le_iff₀ hvpos]; linarith only [hz1, mul_le_mul_of_nonneg_left hv2 hε.le]
  have hxc : ((j * (v3ACut n p).choose 2 : ℕ) : ℝ) = (j : ℝ) * ((v3ACut n p).choose 2 : ℝ) := by
    push_cast; ring
  have h4x : 4 * (j * (v3ACut n p).choose 2) ≤ n.choose 2 := by
    have : ((4 * (j * (v3ACut n p).choose 2) : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; nlinarith only [hz2, hεn, hN1, hn6]
    exact_mod_cast this
  have hN4 : 4 ≤ n.choose 2 := by
    have : (4 : ℝ) ≤ (n.choose 2 : ℝ) := by nlinarith only [hN1, hn6]
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hN1
  have hedge := v3ls_edge_factor hN4 h4x h2M hMN
  rw [hxc] at hedge
  set x := (j : ℝ) * ((v3ACut n p).choose 2 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hee : -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) * x + x ^ 2 / (n.choose 2 : ℝ)
      ≤ v3q p * x + ε / 2 := by
    have u1 : (-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) - v3q p) * x ≤ 8 / n * x :=
      mul_le_mul_of_nonneg_right (abs_le.mp hqM).2 hx0
    have u2 : 8 / n * x ≤ ε / 8 := by rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]; linarith
    have u3 : x ^ 2 / (n.choose 2 : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hNpos]
      have w1 : x ^ 2 ≤ (ε / 2400 * n) ^ 2 := pow_le_pow_left₀ hx0 hz2 2
      have w2 : (ε / 2400 * n) ^ 2 = ε * (ε * (n : ℝ) ^ 2) / 2400 ^ 2 := by ring
      have w3 : ε * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hε1
      have w4 : ε * (ε * (n : ℝ) ^ 2) ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left w3 hε.le
      have w5 : ε / 8 * ((n : ℝ) ^ 2 / 4) ≤ ε / 8 * (n.choose 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hN1 (by positivity)
      have w6 : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
      norm_num at w2
      linarith
    linarith
  have hμeq : v3LSMu n p ^ j = (n.choose (v3ACut n p) : ℝ) ^ j * Real.exp (-(v3q p * x)) := by
    have h1p : 0 < 1 - p := by linarith [show (1 : ℝ) / 10 ^ 5 < 1 by norm_num]
    have e1 : (1 - p) ^ ((v3ACut n p).choose 2)
        = Real.exp (-(v3q p * ((v3ACut n p).choose 2 : ℝ))) := by
      unfold v3q
      rw [show -(-Real.log (1 - p) * ((v3ACut n p).choose 2 : ℝ))
          = ((v3ACut n p).choose 2 : ℝ) * Real.log (1 - p) by ring,
        Real.exp_natCast_mul, Real.exp_log h1p]
    have e2 : v3LSMu n p = (n.choose (v3ACut n p) : ℝ) * (1 - p) ^ ((v3ACut n p).choose 2) := rfl
    rw [e2, e1, mul_pow, ← Real.exp_natCast_mul]; congr 2; simp only [x]; ring
  have hCn : (0 : ℝ) ≤ ((n.choose (v3ACut n p) : ℝ) ^ j)⁻¹ := by positivity
  rw [hμeq, mul_inv, ← Real.exp_neg, neg_neg]
  calc _ ≤ (Real.exp (ε / 8) * ((n.choose (v3ACut n p) : ℝ) ^ j)⁻¹)
          * Real.exp (v3q p * x + ε / 2) :=
        mul_le_mul (hvert.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hve) hCn))
          (hedge.trans (Real.exp_le_exp.mpr hee)) (by positivity) (by positivity)
    _ = Real.exp (ε / 8 + ε / 2) * (((n.choose (v3ACut n p) : ℝ) ^ j)⁻¹ * Real.exp (v3q p * x)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Peel coefficient: removing `j` top classes costs exactly `μ^{-j}` up to `1 + o(1)`. -/
theorem v3ls_peel_coeff {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M j v : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      (j : ℝ) ≤ 10 ^ 10 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n)) →
      v + j * v3ACut n p = n →
      ((v.factorial : ℝ) * ((v3ACut n p).factorial : ℝ) ^ j / (n.factorial : ℝ))
        * (((n.choose 2).choose M : ℝ) / ((n.choose 2 - j * (v3ACut n p).choose 2).choose M : ℝ))
        ≤ Real.exp ε * ((v3LSMu n p) ^ j)⁻¹ := by
  obtain ⟨L₀, h1, h2⟩ := v3ls_peel_coeff_aux (lt_min hε one_pos) (min_le_right ε 1)
  refine ⟨L₀, h1, fun n M j v p h hM hj hv => (h2 n M j v p h hM hj hv).trans ?_⟩
  have hμ := (h.basic h1).2.2.2.2.2.2.1
  have := Real.exp_le_exp.mpr (min_le_left ε 1)
  gcongr

end ChiGnpE2E
