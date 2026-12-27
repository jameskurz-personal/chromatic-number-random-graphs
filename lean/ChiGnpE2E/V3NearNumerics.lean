module

public import ChiGnpE2E.V3CoreSizes
import Mathlib.Tactic

/-!
# Nearly equal pairs on every core
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The threshold separating medium and large cells. -/
noncomputable def v3Cut (v l : ℕ) : ℕ := ⌈86 / 100 * ((v : ℝ) / l)⌉₊

theorem v3Cut_two {ζ : ℝ} {n : ℕ} {p : ℝ} {A₀ v l v' U M : ℕ} {b : Fin l → ℕ}
    (h : V3CoreB ζ n p A₀ v l v' U M b) : A₀ < 2 * v3Cut v l := by
  have h1 : 86 / 100 * ((v : ℝ) / l) ≤ v3Cut v l := Nat.le_ceil _
  have h2 := h.Ab
  have h3 := h.geo.s2
  have h4 := h.s4
  exact_mod_cast (show (A₀ : ℝ) < 2 * (v3Cut v l : ℝ) by linarith only [h1, h2, h3, h4])

/-- Moments and deviations of the core sizes of one admissible colouring. -/
theorem v3_core_class {ζ : ℝ} {n : ℕ} {p : ℝ} {A₀ v l v' U M : ℕ} {b : Fin l → ℕ} (hζ1 : ζ ≤ 1 / 1000)
    (hL6 : 10 ^ 6 ≤ v3L n) (hq5 : v3q p * v3L n ≤ 5) (hq0 : 0 < v3q p)
    (hb : V3Prof n p A₀ v l b) (h : V3CoreB ζ n p A₀ v l v' U M b) (u : Fin l → ℕ) (hu : ∀ i, u i ≤ b i)
    (hu2 : ∀ i, b i ≤ u i + 2) :
    (∀ i, (99 / 100 : ℝ) * ((v' : ℝ) / l) ≤ u i ∧ u i ≤ A₀) ∧
    (∑ i, Real.exp (20 * (-Real.log (1 - (M : ℝ) / U)) * |(u i : ℝ) - (v' : ℝ) / l|)) / (l : ℝ) ≤ 2 ∧
    (∀ i, (-Real.log (1 - (M : ℝ) / U)) * |(u i : ℝ) - (v' : ℝ) / l| ≤ 1 / 10000 * Real.log l) := by
  have hL : 0 < v3L n := by linarith only [hL6]
  set q := -Real.log (1 - (M : ℝ) / U)
  have hqU0 : 0 < q := h.q0
  have hq1 := h.q1
  have g := h.geo
  have hl0 : 0 < (l : ℝ) := by have := h.l2; positivity
  have hdev : ∀ i, |(u i : ℝ) - (v' : ℝ) / l| ≤ |(b i : ℝ) - (v : ℝ) / l| + 3 := by
    intro i
    have h1 : (u i : ℝ) ≤ b i := by exact_mod_cast hu i
    have h2 : (b i : ℝ) ≤ u i + 2 := by exact_mod_cast hu2 i
    have h3 : |((u i : ℝ) - (v' : ℝ) / l) - ((b i : ℝ) - (v : ℝ) / l)| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith only [h1, h2, g.s1, g.s2, hζ1]
    linarith only [abs_sub_abs_le_abs_sub ((u i : ℝ) - (v' : ℝ) / l) ((b i : ℝ) - (v : ℝ) / l), h3]
  have hbdev : ∀ i, |(b i : ℝ) - (v : ℝ) / l| ≤ 6 * v3L n := by
    intro i
    have h1 : (b i : ℝ) ≤ A₀ := by exact_mod_cast hb.hi i
    rw [abs_le]; constructor <;> linarith only [h1, hb.lo i, h.Ah, hL]
  have hL2 : 10 ^ 6 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL6]
  refine ⟨fun i => ⟨?_, (hu i).trans (hb.hi i)⟩, ?_, fun i => ?_⟩
  · have h2 : (b i : ℝ) ≤ u i + 2 := by exact_mod_cast hu2 i
    linarith only [h2, hb.lo i, g.s2, g.sL, hL2, hL6]
  · rw [div_le_iff₀ hl0]
    have h1 : ∀ i, Real.exp (20 * q * |(u i : ℝ) - (v' : ℝ) / l|) ≤
        4 / 3 * Real.exp (60 * v3q p * |(b i : ℝ) - (v : ℝ) / l|) := by
      intro i
      have h2 : 20 * q * |(u i : ℝ) - (v' : ℝ) / l| ≤ 61 * v3q p + 60 * v3q p * |(b i : ℝ) - (v : ℝ) / l| := by
        have h3 := mul_le_mul_of_nonneg_left (hdev i) (show 0 ≤ 20 * q by positivity)
        have h4 := mul_le_mul_of_nonneg_right hq1 (abs_nonneg ((b i : ℝ) - (v : ℝ) / l))
        have h5 := mul_nonneg hq0.le (abs_nonneg ((b i : ℝ) - (v : ℝ) / l))
        linarith only [h3, h4, h5, hq1, hq0]
      refine (Real.exp_le_exp.mpr h2).trans ?_
      rw [Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h3 : 61 * v3q p ≤ 1 / 4 := by nlinarith only [hq5, hL6, hq0]
      refine (exp_le_one_add_add_sq (by positivity) (by linarith only [h3])).trans ?_
      nlinarith only [h3, hq0]
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [← mul_sum]
    linarith only [hb.mom]
  · have h1 := (hdev i).trans (add_le_add (hbdev i) (le_refl (3 : ℝ)))
    have h2 := mul_le_mul hq1 h1 (abs_nonneg _) (by positivity)
    have h3 := g.ll
    have h4 : 0 ≤ v3q p := hq0.le
    have h5 : v3q p ≤ 1 := by nlinarith only [hq5, hL6, hq0]
    linarith only [h2, h3, hq5, h5, hL6]

/-- The hypothesis `hnear` of `v3_pair_sum`. -/
theorem v3_near_numerics {ζ : ℝ} {n : ℕ} {p : ℝ} {A₀ v l : ℕ} {b : Fin l → ℕ} (hζ1 : ζ ≤ 1 / 10000)
    (hL6 : 10 ^ 6 ≤ v3L n) (hq5 : v3q p * v3L n ≤ 5) (hq0 : 0 < v3q p) (i₀ : Fin l)
    (hb : V3Prof n p A₀ v l b) {U M : ℕ} {F : Finset (Finset (Fin n))} {r : ℕ}
    (hB : ∀ S₁ ∈ F.powersetCard r, ∀ S₂ ∈ F.powersetCard r,
      V3CoreB ζ n p A₀ v l (v3Rest S₁ ∩ v3Rest S₂).card U M b)
    {X₁ X₂ Y : Finset (Fin n)} {S₁ S₂ : Finset (Finset (Fin n))} (hS₁ : S₁ ∈ F.powersetCard r) (hS₂ : S₂ ∈ F.powersetCard r)
    (hX₁ : X₁ = v3Rest S₁) (hX₂ : X₂ = v3Rest S₂) (hY : Y = X₁ ∩ X₂)
    {g₁ : Fin n → Option (Fin l)} (hg₁ : g₁ ∈ v3PC X₁ b) (hg₁2 : ∀ i, (v3Cls g₁ i ∩ F.biUnion id).card ≤ 2)
    (A' : Finset (Fin n → Option (Fin l))) (hA' : A' ⊆ v3PC X₂ b)
    (hA2 : ∀ g ∈ A', ∀ i, (v3Cls g i ∩ F.biUnion id).card ≤ 2)
    (hnear : ∀ g₂ ∈ A', (1 - Real.exp (-100)) * (Y.card : ℝ) <
        (v3LargeMass (v3Cut v l) (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) : ℝ)) :
    ∑ g₂ ∈ A', Real.exp (-(-Real.log (1 - (M : ℝ) / U)) * ((v3PMono g₂ \ v3PMono g₁).card : ℝ)) ≤
      (profileStabilizer b).card * Real.exp (45 * ((v : ℝ) / l)) * (3 / (l : ℝ)) ^ (X₂ \ Y).card := by
  have hc : V3CoreB ζ n p A₀ v l Y.card U M b := by rw [hY, hX₁, hX₂]; exact hB S₁ hS₁ S₂ hS₂
  have hcore : ∀ {X : Finset (Fin n)}, Y ⊆ X → (X \ Y ⊆ F.biUnion id) → ∀ g ∈ v3PC X b,
      (∀ i, (v3Cls g i ∩ F.biUnion id).card ≤ 2) →
      (∀ i, (colorClassFinset (v3Pull Y i₀ (v3Off (X \ Y) g)) i).card ≤ b i) ∧
      (∀ i, b i ≤ (colorClassFinset (v3Pull Y i₀ (v3Off (X \ Y) g)) i).card + 2) := by
    intro X hYX hsub g hg h2
    have hcard : ∀ i, (colorClassFinset (v3Pull Y i₀ (v3Off (X \ Y) g)) i).card = (v3Cls g i \ (X \ Y)).card := fun i => by
      rw [v3Pull_card (v3Off_core hYX (mem_v3PC.mp hg).1) i₀, v3Off_cls]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [hcard, ← (mem_v3PC.mp hg).2 i]; exact card_le_card Finset.sdiff_subset
    · rw [hcard, ← (mem_v3PC.mp hg).2 i, ← card_sdiff_add_card_inter (v3Cls g i) (X \ Y)]
      exact Nat.add_le_add_left ((card_le_card (inter_subset_inter_left hsub)).trans (h2 i)) _
  have hdiff : ∀ S S' : Finset (Finset (Fin n)), S' ∈ F.powersetCard r → v3Rest S \ (v3Rest S ∩ v3Rest S') ⊆ F.biUnion id := by
    intro S S' hS' x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
    have h3 : x ∉ v3Rest S' := fun h => h2 (mem_inter.mpr ⟨h1, h⟩)
    rw [mem_v3Rest] at h3
    push Not at h3
    obtain ⟨L, hL, hxL⟩ := h3
    exact mem_biUnion.mpr ⟨L, (mem_powersetCard.mp hS').1 hL, hxL⟩
  have hYX₁ : Y ⊆ X₁ := hY ▸ inter_subset_left
  have hYX₂ : Y ⊆ X₂ := hY ▸ inter_subset_right
  have hsub₁ : X₁ \ Y ⊆ F.biUnion id := by rw [hY, hX₁, hX₂]; exact hdiff S₁ S₂ hS₂
  have hsub₂ : X₂ \ Y ⊆ F.biUnion id := by rw [hY, hX₁, hX₂, inter_comm]; exact hdiff S₂ S₁ hS₁
  have hζ' : ζ ≤ 1 / 1000 := hζ1.trans (by norm_num)
  obtain ⟨a1, a2⟩ := hcore hYX₁ hsub₁ g₁ hg₁ hg₁2
  obtain ⟨c1, c2, _⟩ := v3_core_class hζ' hL6 hq5 hq0 hb hc _ a1 a2
  have hτ := fun g₂ (hg₂ : g₂ ∈ A') => by
    obtain ⟨a1, a2⟩ := hcore hYX₂ hsub₂ g₂ (hA' hg₂) (hA2 g₂ hg₂)
    exact v3_core_class hζ' hL6 hq5 hq0 hb hc _ a1 a2
  obtain ⟨hq1, hq2⟩ := abs_le.mp hc.geo.qs
  have key := v3_near_pairs (mem_v3PC.mp hg₁).1 hY i₀ (m₂ := v3Cut v l) (q := -Real.log (1 - (M : ℝ) / U)) A' hA'
    (v3Cut_two hc) hc.l2 hc.l5 hc.s4 hc.Ab hc.Al hc.q0 (hc.qz.trans hζ1) (by linarith only [hq1, hζ1])
    (by linarith only [hq2, hζ1]) c1 c2 (fun g₂ hg₂ => (hτ g₂ hg₂).1) (fun g₂ hg₂ => (hτ g₂ hg₂).2.1)
    (fun g₂ hg₂ => (hτ g₂ hg₂).2.2) hnear
  refine key.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) (Nat.cast_nonneg _)
  linarith only [hc.geo.s2]

end ChiGnpE2E
