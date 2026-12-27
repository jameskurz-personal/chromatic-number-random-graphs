module

public import ChiGnpE2E.V3PairGeometry
public import ChiGnpE2E.V3CappedSecondMoment
import Mathlib.Tactic

/-!
# Nearly equal pairs with different removed vertices

The core estimate is `v3_regionII_oriented_sum_le`. Each vertex of the second
colouring outside the core contributes a further factor `3 / l`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

variable {n l : ℕ}

/-- Relabel the colours. -/
def v3Relabel (π : Equiv.Perm (Fin l)) (g : Fin n → Option (Fin l)) : Fin n → Option (Fin l) :=
  fun x => (g x).map π

theorem v3Relabel_none (π : Equiv.Perm (Fin l)) (g : Fin n → Option (Fin l)) (x : Fin n) :
    v3Relabel π g x = none ↔ g x = none := by simp [v3Relabel]

theorem v3Relabel_cls (π : Equiv.Perm (Fin l)) (g : Fin n → Option (Fin l)) (i : Fin l) :
    v3Cls (v3Relabel π g) i = v3Cls g (π.symm i) := by
  ext x
  simp only [mem_v3Cls, v3Relabel, Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, h1, rfl⟩; simpa using h1
  · intro h; exact ⟨_, h, by simp⟩

theorem v3Relabel_mono (π : Equiv.Perm (Fin l)) (g : Fin n → Option (Fin l)) :
    v3PMono (v3Relabel π g) = v3PMono g := by
  unfold v3PMono
  simp_rw [v3Relabel_cls]
  ext e
  simp only [mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨π i, by simpa using h⟩⟩

theorem v3Relabel_off (π : Equiv.Perm (Fin l)) (T : Finset (Fin n)) (g : Fin n → Option (Fin l)) :
    v3Off T (v3Relabel π g) = v3Relabel π (v3Off T g) := by
  funext x; by_cases h : x ∈ T <;> simp [v3Off, v3Relabel, h]

theorem v3Relabel_pull (π : Equiv.Perm (Fin l)) {X : Finset (Fin n)} {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (i₀ : Fin l) :
    v3Pull X i₀ (v3Relabel π g) = fun w => π (v3Pull X i₀ g w) := by
  funext w
  apply Option.some_injective
  rw [← v3Pull_some (fun x => (v3Relabel_none π g x).trans (hg x)), ← Option.map_some, ← v3Pull_some hg]
  rfl

/-- A colouring is determined by its two pull-backs. -/
theorem v3_pull_injective {X Y : Finset (Fin n)} (hY : Y ⊆ X) (i₀ : Fin l) {g g' : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (hg' : ∀ x, g' x = none ↔ x ∉ X)
    (h1 : v3Pull Y i₀ (v3Off (X \ Y) g) = v3Pull Y i₀ (v3Off (X \ Y) g'))
    (h2 : v3Pull (X \ Y) i₀ (v3Off Y g) = v3Pull (X \ Y) i₀ (v3Off Y g')) : g = g' := by
  have e1 : v3Off (X \ Y) g = v3Off (X \ Y) g' := by
    rw [← v3Push_pull (v3Off_core hY hg) i₀, h1, v3Push_pull (v3Off_core hY hg') i₀]
  have e2 : v3Off Y g = v3Off Y g' := by
    rw [← v3Push_pull (v3Off_none hg) i₀, h2, v3Push_pull (v3Off_none hg') i₀]
  funext x
  by_cases hx : x ∈ Y
  · have := congrFun e1 x
    simpa [v3Off, hx] using this
  · have := congrFun e2 x
    simpa [v3Off, hx] using this

/-- The column sum that controls one vertex outside the core. -/
theorem v3_column_sum_le {l : ℕ} {q s' : ℝ} (hl : 0 < l) (hq : 0 ≤ q) (w : Fin l → ℕ)
    (hmom : (∑ j, Real.exp (20 * q * |(w j : ℝ) - s'|)) / (l : ℝ) ≤ 2)
    (hqs : 2 * Real.log (l : ℝ) - 1 / 100 ≤ q * s') :
    ∑ j, Real.exp (-q * (w j : ℝ)) ≤ 3 / (l : ℝ) := by
  have hl0 : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  rw [div_le_iff₀ hl0] at hmom
  have h1 : ∀ j, Real.exp (-q * (w j : ℝ)) ≤ Real.exp (-(q * s')) * Real.exp (20 * q * |(w j : ℝ) - s'|) := by
    intro j
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le ((w j : ℝ) - s')) hq
    have h3 := mul_nonneg hq (abs_nonneg ((w j : ℝ) - s'))
    linarith only [h2, h3]
  have h4 : Real.exp (-(q * s')) ≤ (102 / 100) / (l : ℝ) ^ 2 := by
    calc Real.exp (-(q * s')) ≤ Real.exp (1 / 100 - 2 * Real.log l) := Real.exp_le_exp.mpr (by linarith only [hqs])
      _ = Real.exp (1 / 100) / (l : ℝ) ^ 2 := by
          rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hl0, sq]
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have := exp_le_one_add_add_sq (show (0 : ℝ) ≤ 1 / 100 by norm_num) (by norm_num)
          exact this.trans (by norm_num)
  calc ∑ j, Real.exp (-q * (w j : ℝ)) ≤ Real.exp (-(q * s')) * ∑ j, Real.exp (20 * q * |(w j : ℝ) - s'|) := by
        rw [mul_sum]; exact sum_le_sum fun j _ => h1 j
    _ ≤ (102 / 100) / (l : ℝ) ^ 2 * (2 * l) := mul_le_mul h4 hmom (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    _ ≤ 3 / l := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hl0]
        nlinarith only [sq_nonneg (l : ℝ)]

theorem v3_near_pairs {X₁ X₂ Y : Finset (Fin n)} {b : Fin l → ℕ} {g₁ : Fin n → Option (Fin l)}
    (h₁ : ∀ x, g₁ x = none ↔ x ∉ X₁) (hY : Y = X₁ ∩ X₂) (i₀ : Fin l) {A₀ m₂ : ℕ} {q : ℝ}
    (A : Finset (Fin n → Option (Fin l))) (hA : A ⊆ v3PC X₂ b)
    (h2m₂ : A₀ < 2 * m₂) (hl : 2 ≤ l) (hlogl : 10 ^ 5 ≤ Real.log (l : ℝ))
    (hs'_lo : 10 ^ 4 ≤ (Y.card : ℝ) / (l : ℝ))
    (hA₀_hi : (A₀ : ℝ) ≤ (1 + 1 / 10000 : ℝ) * ((Y.card : ℝ) / (l : ℝ)))
    (hA₀_l : (A₀ : ℝ) ≤ (l : ℝ) ^ (1 / 100 : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 10000)
    (hqs1 : 2 * Real.log (l : ℝ) - 1 / 100 ≤ q * ((Y.card : ℝ) / (l : ℝ)))
    (hqs2 : q * ((Y.card : ℝ) / (l : ℝ)) ≤ 2 * Real.log (l : ℝ) + 1 / 100)
    (hσ : ∀ i, (99 / 100 : ℝ) * ((Y.card : ℝ) / (l : ℝ)) ≤
        ((colorClassFinset (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) i).card : ℝ) ∧
      (colorClassFinset (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) i).card ≤ A₀)
    (hσm : (∑ i : Fin l, Real.exp (20 * q * |((colorClassFinset (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) i).card : ℝ)
      - (Y.card : ℝ) / (l : ℝ)|)) / (l : ℝ) ≤ 2)
    (hτ : ∀ g₂ ∈ A, ∀ i, (99 / 100 : ℝ) * ((Y.card : ℝ) / (l : ℝ)) ≤
        ((colorClassFinset (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) i).card : ℝ) ∧
      (colorClassFinset (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) i).card ≤ A₀)
    (hτm : ∀ g₂ ∈ A, (∑ i : Fin l, Real.exp (20 * q *
      |((colorClassFinset (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) i).card : ℝ) - (Y.card : ℝ) / (l : ℝ)|)) / (l : ℝ) ≤ 2)
    (hτd : ∀ g₂ ∈ A, ∀ i, q * |((colorClassFinset (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) i).card : ℝ)
      - (Y.card : ℝ) / (l : ℝ)| ≤ (1 / 10000 : ℝ) * Real.log (l : ℝ))
    (hnear : ∀ g₂ ∈ A, (1 - Real.exp (-100)) * (Y.card : ℝ) <
      (v3LargeMass m₂ (v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)) (v3Pull Y i₀ (v3Off (X₂ \ Y) g₂)) : ℝ)) :
    ∑ g₂ ∈ A, Real.exp (-q * ((v3PMono g₂ \ v3PMono g₁).card : ℝ)) ≤
      (profileStabilizer b).card * (Real.exp (45 * ((Y.card : ℝ) / (l : ℝ))) * (3 / (l : ℝ)) ^ (X₂ \ Y).card) := by
  have hYX₂ : Y ⊆ X₂ := hY ▸ inter_subset_right
  set σ := v3Pull Y i₀ (v3Off (X₁ \ Y) g₁)
  let T := fun g : Fin n → Option (Fin l) => v3Pull Y i₀ (v3Off (X₂ \ Y) g)
  let R := fun g : Fin n → Option (Fin l) => v3Pull (X₂ \ Y) i₀ (v3Off Y g)
  have hreg := v3_regionII_oriented_sum_le hl hlogl hs'_lo hA₀_hi hA₀_l hq0 hq1 hqs1 hqs2 σ
    (fun i => (hσ i).1) (fun i => (hσ i).2) hσm
  set GoodTau : Finset (Fin Y.card → Fin l) := Finset.univ.filter fun τ =>
      isOptimalOriented (Real.exp (-100)) σ τ ∧
      (∀ j : Fin l, (99 / 100 : ℝ) * ((Y.card : ℝ) / (l : ℝ)) ≤ ((colorClassFinset τ j).card : ℝ) ∧
        (colorClassFinset τ j).card ≤ A₀) ∧
      ((∑ j : Fin l, Real.exp (20 * q * |((colorClassFinset τ j).card : ℝ) - (Y.card : ℝ) / (l : ℝ)|)) / (l : ℝ) ≤ 2) ∧
      (∀ j : Fin l, q * |((colorClassFinset τ j).card : ℝ) - (Y.card : ℝ) / (l : ℝ)| ≤ (1 / 10000 : ℝ) * Real.log (l : ℝ))
    with hGood
  replace hreg : ∑ τ ∈ GoodTau, Real.exp (-q * ((monoEdges τ \ monoEdges σ).card : ℝ)) ≤
    Real.exp (45 * ((Y.card : ℝ) / (l : ℝ))) := hreg
  have hnone : ∀ g ∈ A, ∀ x, g x = none ↔ x ∉ X₂ := fun g hg => (mem_v3PC.mp (hA hg)).1
  have hpull : ∀ g ∈ A, ∀ π : Equiv.Perm (Fin l), T (v3Relabel π g) = fun w => π (T g w) := by
    intro g hg π
    change v3Pull Y i₀ (v3Off (X₂ \ Y) (v3Relabel π g)) = _
    rw [v3Relabel_off, v3Relabel_pull π (v3Off_core hYX₂ (hnone g hg)) i₀]
  -- orientation
  have hex : ∀ g ∈ A, ∃ π : Equiv.Perm (Fin l), T (v3Relabel π g) ∈ GoodTau := by
    intro g hg
    obtain ⟨π, hπ⟩ := exists_isOptimalOriented_of_largeMass_gt h2m₂ σ (T g)
      (fun i => (hσ i).2) (fun j => (hτ g hg j).2) (hnear g hg)
    refine ⟨π, ?_⟩
    rw [hpull g hg π]
    have hc : ∀ j : Fin l, (colorClassFinset (fun w => π (T g w)) j).card = (colorClassFinset (T g) (π.symm j)).card := fun j => by
      congr 1; ext w; simp [colorClassFinset, Equiv.eq_symm_apply]
    refine mem_filter.mpr ⟨mem_univ _, hπ, fun j => by rw [hc j]; exact hτ g hg _, ?_, fun j => by
      rw [hc j]; exact hτd g hg _⟩
    simp_rw [hc]
    rw [Equiv.sum_comp π.symm (fun j : Fin l => Real.exp (20 * q * |((colorClassFinset (T g) j).card : ℝ) -
      (Y.card : ℝ) / (l : ℝ)|))]
    exact hτm g hg
  let ch : (Fin n → Option (Fin l)) → Equiv.Perm (Fin l) := fun g =>
    if h : ∃ π : Equiv.Perm (Fin l), T (v3Relabel π g) ∈ GoodTau then h.choose else Equiv.refl _
  let O : (Fin n → Option (Fin l)) → (Fin n → Option (Fin l)) := fun g => v3Relabel (ch g) g
  have hO : ∀ g ∈ A, T (O g) ∈ GoodTau := by
    intro g hg
    have hch : ch g = (hex g hg).choose := by dsimp only [ch]; rw [dite_eq_left (hex g hg)]
    change T (v3Relabel (ch g) g) ∈ GoodTau
    rw [hch]; exact (hex g hg).choose_spec
  have hOnone : ∀ g ∈ A, ∀ x, O g x = none ↔ x ∉ X₂ := fun g hg x =>
    (v3Relabel_none _ _ _).trans (hnone g hg x)
  let Ψ : (Fin Y.card → Fin l) × (Fin (X₂ \ Y).card → Fin l) → ℝ := fun z =>
    Real.exp (-q * ((monoEdges z.1 \ monoEdges σ).card : ℝ)) *
      ∏ w, Real.exp (-q * ((colorClassFinset z.1 (z.2 w)).card : ℝ))
  have hterm : ∀ g ∈ A, Real.exp (-q * ((v3PMono g \ v3PMono g₁).card : ℝ)) ≤ Ψ (T (O g), R (O g)) := by
    intro g hg
    have h2 := v3PMono_new h₁ (hOnone g hg) hY i₀
    rw [show v3PMono (O g) = v3PMono g from v3Relabel_mono _ _] at h2
    dsimp only [Ψ]
    rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← mul_sum, ← mul_add]
    have h3 : ((monoEdges (T (O g)) \ monoEdges σ).card : ℝ) +
        ∑ w, ((colorClassFinset (T (O g)) (R (O g) w)).card : ℝ) ≤ ((v3PMono g \ v3PMono g₁).card : ℝ) := by
      exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_left h3 hq0.le]
  have hfib : ∀ g' ∈ A.image O, (A.filter (fun g => O g = g')).card ≤ (profileStabilizer b).card := by
    intro g' hg'
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg'
    have hsub : A.filter (fun g => O g = O g₀) ⊆ (profileStabilizer b).image (fun ρ => v3Relabel ρ g₀) := by
      intro g hg
      obtain ⟨hgA, hge⟩ := mem_filter.mp hg
      have hrel : v3Relabel ((ch g).symm * ch g₀) g₀ = g := by
        funext x
        have hx := congrFun hge x
        change (g x).map (ch g) = (g₀ x).map (ch g₀) at hx
        change (g₀ x).map ((ch g).symm * ch g₀) = g x
        rw [show (⇑((ch g).symm * ch g₀) : Fin l → Fin l) = (ch g).symm ∘ (ch g₀) from rfl, ← Option.map_map, ← hx,
          Option.map_map]
        simp
      refine Finset.mem_image.mpr ⟨(ch g).symm * ch g₀, mem_filter.mpr ⟨mem_univ _, fun c => ?_⟩, hrel⟩
      have h1 := (mem_v3PC.mp (hA hgA)).2 (((ch g).symm * ch g₀) c)
      have h2 := (mem_v3PC.mp (hA hg₀)).2 c
      rw [← h1, ← h2]
      have e := v3Relabel_cls ((ch g).symm * ch g₀) g₀ (((ch g).symm * ch g₀) c)
      rw [hrel, Equiv.symm_apply_apply] at e
      rw [e]
    exact (card_le_card hsub).trans card_image_le
  have hl0 : 0 < l := by omega
  calc ∑ g₂ ∈ A, Real.exp (-q * ((v3PMono g₂ \ v3PMono g₁).card : ℝ))
      ≤ ∑ g ∈ A, Ψ (T (O g), R (O g)) := sum_le_sum hterm
    _ = ∑ g' ∈ A.image O, ∑ g ∈ A.filter (fun g => O g = g'), Ψ (T (O g), R (O g)) :=
        (sum_fiberwise_of_maps_to (fun g hg => mem_image_of_mem _ hg) _).symm
    _ ≤ ∑ g' ∈ A.image O, ((profileStabilizer b).card : ℝ) * Ψ (T g', R g') := by
        refine sum_le_sum fun g' hg' => ?_
        rw [sum_congr rfl (fun g hg => by rw [(mem_filter.mp hg).2] :
          ∀ g ∈ A.filter (fun g => O g = g'), Ψ (T (O g), R (O g)) = Ψ (T g', R g')), sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib g' hg')
          (mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => (Real.exp_pos _).le))
    _ = (profileStabilizer b).card * ∑ g' ∈ A.image O, Ψ (T g', R g') := (mul_sum _ _ _).symm
    _ ≤ (profileStabilizer b).card * ∑ z ∈ GoodTau ×ˢ (univ : Finset (Fin (X₂ \ Y).card → Fin l)), Ψ z := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← sum_image (s := A.image O) (g := fun g' => (T g', R g')) (f := Ψ)]
        · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
            mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => (Real.exp_pos _).le))
          intro z hz
          obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
          exact mem_product.mpr ⟨hO g hg, mem_univ _⟩
        · intro g' hg' g'' hg'' h
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
          obtain ⟨g₃, hg₃, rfl⟩ := Finset.mem_image.mp hg''
          exact v3_pull_injective hYX₂ i₀ (hOnone g hg) (hOnone g₃ hg₃) (congrArg Prod.fst h) (congrArg Prod.snd h)
    _ ≤ (profileStabilizer b).card * (Real.exp (45 * ((Y.card : ℝ) / (l : ℝ))) * (3 / (l : ℝ)) ^ (X₂ \ Y).card) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [sum_product]
        refine le_trans (sum_le_sum fun τ hτG => ?_) ((sum_mul _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_right hreg (by positivity)))
        dsimp only [Ψ]
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hpow : ∑ α : Fin (X₂ \ Y).card → Fin l, ∏ w, Real.exp (-q * ((colorClassFinset τ (α w)).card : ℝ)) =
            (∑ i, Real.exp (-q * ((colorClassFinset τ i).card : ℝ))) ^ (X₂ \ Y).card := by
          rw [← Fin.prod_const, ← Fintype.piFinset_univ]
          exact (prod_univ_sum (fun _ => univ)
            (fun _ i => Real.exp (-q * ((colorClassFinset τ i).card : ℝ)))).symm
        rw [hpow]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (v3_column_sum_le hl0 hq0.le _ (mem_filter.mp hτG).2.2.2.1 hqs1) _

end ChiGnpE2E
