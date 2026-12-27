module

public import ChiGnpE2E.V3Window17
import Mathlib.Tactic

/-!
# Partial colourings and the hit expansion

`v3PC X c` is the set of colourings of `X` with prescribed class sizes `c`,
written as total maps to `Option`. For a uniform member and a family of
disjoint test sets we expand the product of overlap weights over the sets
that are hit at least twice. Averaging over colourings replaces the
enumeration of connected sets in the forced-pairs lemma of the paper.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### An abstract expansion -/

theorem v3_prod_mono {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (h i (mem_insert_self _ _))
      (ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h j (mem_insert_of_mem hj)))
      (prod_nonneg fun j hj => h0 j (mem_insert_of_mem hj))
      ((h0 i (mem_insert_self _ _)).trans (h i (mem_insert_self _ _)))

/-- If joint containments are at most a product, then products of weights that
are at most one on overlaps below two have the corresponding average bound. -/
theorem v3_hit_expansion {Ω ι β : Type*} [DecidableEq ι] [DecidableEq β] (S : Finset Ω) (J : Finset ι)
    (H : ι → Ω → Finset β) (X : ι → Finset β) (U b κ : ι → ℕ → ℝ)
    (hH : ∀ j ∈ J, ∀ ω ∈ S, H j ω ⊆ X j)
    (hU0 : ∀ j ∈ J, ∀ h, 0 ≤ U j h) (hU1 : ∀ j ∈ J, ∀ h, h < 2 → U j h ≤ 1)
    (hU : ∀ j ∈ J, ∀ h, 2 ≤ h → U j h ≤ b j h) (hb : ∀ j ∈ J, ∀ h, 0 ≤ b j h)
    (hκ0 : ∀ j ∈ J, κ j 0 = 1)
    (hcount : ∀ φ : ι → Finset β, (∀ j ∈ J, φ j ⊆ X j) → ∀ T ⊆ S,
      (∀ ω ∈ T, ∀ j ∈ J, φ j ⊆ H j ω) → (T.card : ℝ) ≤ S.card * ∏ j ∈ J, κ j (φ j).card) :
    ∑ ω ∈ S, ∏ j ∈ J, U j (H j ω).card ≤
      S.card * ∏ j ∈ J, (1 + ∑ h ∈ Icc 2 (X j).card, ((X j).card.choose h : ℝ) * (b j h * κ j h)) := by
  let O : ι → Finset (Finset β) := fun j => (X j).powerset.filter (fun Y => Y.card = 0 ∨ 2 ≤ Y.card)
  let w : ι → Finset β → ℝ := fun j Y => if Y.card = 0 then 1 else b j Y.card
  have hw : ∀ j ∈ J, ∀ Y, 0 ≤ w j Y := fun j hj Y => by
    unfold w; split_ifs; exacts [zero_le_one, hb j hj _]
  have hpt : ∀ ω ∈ S, ∏ j ∈ J, U j (H j ω).card ≤
      ∏ j ∈ J, ∑ Y ∈ O j, w j Y * (if Y ⊆ H j ω then 1 else 0) := by
    intro ω hω
    refine v3_prod_mono (fun j hj => hU0 j hj _) fun j hj => ?_
    have hnn : ∀ Y ∈ O j, 0 ≤ w j Y * (if Y ⊆ H j ω then (1 : ℝ) else 0) := fun Y _ =>
      mul_nonneg (hw j hj Y) (by split_ifs <;> norm_num)
    by_cases h2 : (H j ω).card < 2
    · refine (hU1 j hj _ h2).trans (le_trans ?_ (single_le_sum hnn
        (show (∅ : Finset β) ∈ O j by simp [O])))
      simp [w]
    · push Not at h2
      refine (hU j hj _ h2).trans (le_trans ?_ (single_le_sum hnn
        (show H j ω ∈ O j from mem_filter.mpr ⟨mem_powerset.mpr (hH j hj ω hω), Or.inr h2⟩)))
      have hne : H j ω ≠ ∅ := fun h => by simp [h] at h2
      simp [w, hne]
  refine (sum_le_sum hpt).trans ?_
  have hex : ∀ ω, ∏ j ∈ J, ∑ Y ∈ O j, w j Y * (if Y ⊆ H j ω then (1 : ℝ) else 0) =
      ∑ φ ∈ J.pi O, (∏ j ∈ J.attach, w j.1 (φ j.1 j.2)) *
        (if ∀ j ∈ J.attach, φ j.1 j.2 ⊆ H j.1 ω then (1 : ℝ) else 0) := by
    intro ω
    rw [prod_sum]
    refine sum_congr rfl fun φ _ => ?_
    rw [prod_mul_distrib, prod_ite_zero]
    simp
  simp_rw [hex]
  rw [sum_comm]
  have hκsum : ∀ j ∈ J, ∑ Y ∈ O j, w j Y * κ j Y.card =
      1 + ∑ h ∈ Icc 2 (X j).card, ((X j).card.choose h : ℝ) * (b j h * κ j h) := by
    intro j hj
    have hsplit : O j = insert ∅ ((Icc 2 (X j).card).biUnion fun h => (X j).powersetCard h) := by
      ext Y
      simp only [O, mem_filter, mem_powerset, mem_insert, mem_biUnion, mem_Icc, mem_powersetCard]
      constructor
      · rintro ⟨hY, h0 | h2⟩
        · exact Or.inl (card_eq_zero.mp h0)
        · exact Or.inr ⟨_, ⟨h2, card_le_card hY⟩, hY, rfl⟩
      · rintro (rfl | ⟨h, hh, hY, rfl⟩)
        · simp
        · exact ⟨hY, Or.inr hh.1⟩
    rw [hsplit, sum_insert (by simp), sum_biUnion]
    · congr 1
      · simp [w, hκ0 j hj]
      · refine sum_congr rfl fun h hh => ?_
        rw [sum_congr rfl (g := fun _ => b j h * κ j h), sum_const, card_powersetCard, nsmul_eq_mul]
        intro Y hY
        have hc := (mem_powersetCard.mp hY).2
        have h2 := (mem_Icc.mp hh).1
        simp only [w, hc]
        rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega))]
    · intro h _ h' _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro Y h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  rw [← prod_congr rfl hκsum, prod_sum, mul_sum]
  refine sum_le_sum fun φ hφ => ?_
  rw [← mul_sum, sum_boole]
  let ψ : ι → Finset β := fun j => if h : j ∈ J then φ j h else ∅
  have hψ : ∀ j (h : j ∈ J), ψ j = φ j h := fun j h => by simp [ψ, h]
  have hc := hcount ψ (fun j hj => by
    rw [hψ j hj]; exact mem_powerset.mp (mem_filter.mp (mem_pi.mp hφ j hj)).1)
    (S.filter (fun ω => ∀ j ∈ J.attach, φ j.1 j.2 ⊆ H j.1 ω)) (filter_subset _ _)
    (fun ω hω j hj => by rw [hψ j hj]; exact (mem_filter.mp hω).2 ⟨j, hj⟩ (mem_attach _ _))
  have e2 : ∏ j ∈ J, κ j (ψ j).card = ∏ j ∈ J.attach, κ j.1 (φ j.1 j.2).card := by
    rw [← prod_attach]
    exact prod_congr rfl fun j _ => by rw [hψ j.1 j.2]
  rw [e2] at hc
  rw [prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_left hc (prod_nonneg fun j _ => hw j.1 j.2 _)).trans_eq (by ring)

/-! ### Partial colourings with a given profile -/

variable {n l : ℕ}

/-- The class of colour `i` in a partial colouring. -/
def v3Cls (g : Fin n → Option (Fin l)) (i : Fin l) : Finset (Fin n) :=
  univ.filter (fun x => g x = some i)

/-- Colourings of `X` with class sizes `c`, equal to `none` off `X`. -/
noncomputable def v3PC (X : Finset (Fin n)) (c : Fin l → ℕ) : Finset (Fin n → Option (Fin l)) :=
  univ.filter (fun g => (∀ x, g x = none ↔ x ∉ X) ∧ ∀ i, (v3Cls g i).card = c i)

@[simp] theorem mem_v3Cls {g : Fin n → Option (Fin l)} {i : Fin l} {x : Fin n} :
    x ∈ v3Cls g i ↔ g x = some i := by simp [v3Cls]

theorem mem_v3PC {X : Finset (Fin n)} {c : Fin l → ℕ} {g : Fin n → Option (Fin l)} :
    g ∈ v3PC X c ↔ (∀ x, g x = none ↔ x ∉ X) ∧ ∀ i, (v3Cls g i).card = c i := by simp [v3PC]

theorem v3Cls_subset {X : Finset (Fin n)} {c : Fin l → ℕ} {g : Fin n → Option (Fin l)}
    (h : g ∈ v3PC X c) (i : Fin l) : v3Cls g i ⊆ X := by
  intro x hx
  by_contra hn
  have := ((mem_v3PC.mp h).1 x).mpr hn
  rw [mem_v3Cls.mp hx] at this
  cases this

theorem v3Cls_disjoint (g : Fin n → Option (Fin l)) {i j : Fin l} (h : i ≠ j) :
    Disjoint (v3Cls g i) (v3Cls g j) := by
  rw [disjoint_left]
  intro x hx hy
  exact h (Option.some_injective _ ((mem_v3Cls.mp hx).symm.trans (mem_v3Cls.mp hy)))

theorem v3Cls_cover {X : Finset (Fin n)} {c : Fin l → ℕ} {g : Fin n → Option (Fin l)}
    (h : g ∈ v3PC X c) : univ.biUnion (v3Cls g) = X := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_v3Cls]
  have hx := (mem_v3PC.mp h).1 x
  constructor
  · rintro ⟨i, hi⟩
    by_contra hn
    rw [hx.mpr hn] at hi
    cases hi
  · intro hX
    cases hg : g x with
    | none => exact absurd hX (hx.mp hg)
    | some i => exact ⟨i, rfl⟩

theorem v3PC_sum {X : Finset (Fin n)} {c : Fin l → ℕ} {g : Fin n → Option (Fin l)}
    (h : g ∈ v3PC X c) : ∑ i, c i = X.card := by
  rw [← v3Cls_cover h, card_biUnion (fun i _ j _ hij => v3Cls_disjoint g hij)]
  exact sum_congr rfl fun i _ => ((mem_v3PC.mp h).2 i).symm

/-- Pull a partial colouring of `X` back to `Fin X.card`. -/
noncomputable def v3Pull (X : Finset (Fin n)) (i₀ : Fin l) (g : Fin n → Option (Fin l)) :
    Fin X.card → Fin l := fun w => (g (X.equivFin.symm w).1).getD i₀

theorem v3Pull_some {X : Finset (Fin n)} {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (i₀ : Fin l) (w : Fin X.card) :
    g (X.equivFin.symm w).1 = some (v3Pull X i₀ g w) := by
  unfold v3Pull
  cases h : g (X.equivFin.symm w).1 with
  | none => exact absurd (X.equivFin.symm w).2 ((hg _).mp h)
  | some i => rfl

/-- The inclusion of `Fin X.card` onto `X`. -/
noncomputable def v3Emb (X : Finset (Fin n)) : Fin X.card ↪ Fin n :=
  X.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem v3Emb_mem (X : Finset (Fin n)) (w : Fin X.card) : v3Emb X w ∈ X :=
  (X.equivFin.symm w).2

theorem v3Emb_surj {X : Finset (Fin n)} {x : Fin n} (hx : x ∈ X) : ∃ w, v3Emb X w = x :=
  ⟨X.equivFin ⟨x, hx⟩, by simp [v3Emb]⟩

theorem v3Pull_cls {X : Finset (Fin n)} {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (i₀ i : Fin l) :
    (colorClassFinset (v3Pull X i₀ g) i).map (v3Emb X) = v3Cls g i := by
  ext x
  simp only [Finset.mem_map, colorClassFinset, mem_filter, mem_univ, true_and, mem_v3Cls]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← hw]; exact v3Pull_some hg i₀ w
  · intro hx
    have hX : x ∈ X := by
      by_contra hn
      rw [(hg x).mpr hn] at hx; cases hx
    obtain ⟨w, rfl⟩ := v3Emb_surj hX
    exact ⟨w, Option.some_injective _ ((v3Pull_some hg i₀ w).symm.trans hx), rfl⟩

theorem v3Pull_card {X : Finset (Fin n)} {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (i₀ i : Fin l) :
    (colorClassFinset (v3Pull X i₀ g) i).card = (v3Cls g i).card := by
  rw [← v3Pull_cls hg i₀ i, card_map]

/-- Push a colouring of `Fin X.card` to a partial colouring of `X`. -/
noncomputable def v3Push (X : Finset (Fin n)) (f : Fin X.card → Fin l) : Fin n → Option (Fin l) :=
  fun x => if h : x ∈ X then some (f (X.equivFin ⟨x, h⟩)) else none

theorem v3Push_none (X : Finset (Fin n)) (f : Fin X.card → Fin l) (x : Fin n) :
    v3Push X f x = none ↔ x ∉ X := by
  unfold v3Push; split_ifs with h <;> simp [h]

theorem v3Pull_push (X : Finset (Fin n)) (i₀ : Fin l) (f : Fin X.card → Fin l) :
    v3Pull X i₀ (v3Push X f) = f := by
  funext w
  apply Option.some_injective
  rw [← v3Pull_some (v3Push_none X f)]
  unfold v3Push
  rw [dite_eq_iff]
  exact Or.inl ⟨(X.equivFin.symm w).2, by simp⟩

theorem v3Push_pull {X : Finset (Fin n)} {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (i₀ : Fin l) : v3Push X (v3Pull X i₀ g) = g := by
  funext x
  by_cases h : x ∈ X
  · have := v3Pull_some hg i₀ (X.equivFin ⟨x, h⟩)
    simp only [Equiv.symm_apply_apply] at this
    simp [v3Push, h, this]
  · simp [v3Push, h, (hg x).mpr h]

theorem v3PC_bij (X : Finset (Fin n)) (i₀ : Fin l) (c : Fin l → ℕ) (Φ : (Fin X.card → Fin l) → ℝ) :
    ∑ g ∈ v3PC X c, Φ (v3Pull X i₀ g) = ∑ f ∈ mapsWithProfile (n := X.card) c, Φ f := by
  refine sum_bij' (fun g _ => v3Pull X i₀ g) (fun f _ => v3Push X f) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨h1, h2⟩ := mem_v3PC.mp hg
    exact mem_filter.mpr ⟨mem_univ _, fun i => (v3Pull_card h1 i₀ i).trans (h2 i)⟩
  · intro f hf
    refine mem_v3PC.mpr ⟨v3Push_none X f, fun i => ?_⟩
    rw [← v3Pull_card (v3Push_none X f) i₀, v3Pull_push]
    exact (mem_filter.mp hf).2 i
  · intro g hg; exact v3Push_pull (mem_v3PC.mp hg).1 i₀
  · intro f _; exact v3Pull_push X i₀ f
  · intro _ _; rfl

theorem v3PC_card_eq (X : Finset (Fin n)) (i₀ : Fin l) (c : Fin l → ℕ) :
    (v3PC X c).card = (mapsWithProfile (n := X.card) c).card := by
  have h := v3PC_bij X i₀ c (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem v3PC_card_mul (X : Finset (Fin n)) (i₀ : Fin l) (c : Fin l → ℕ) (h : ∑ i, c i = X.card) :
    (v3PC X c).card * ∏ i, (c i).factorial = X.card.factorial := by
  rw [v3PC_card_eq X i₀]
  exact card_maps_with_profile_mul_prod_factorial c h

/-- Forget the colours on `T`. -/
noncomputable def v3Off (T : Finset (Fin n)) (g : Fin n → Option (Fin l)) : Fin n → Option (Fin l) :=
  fun x => if x ∈ T then none else g x

theorem v3Off_cls (T : Finset (Fin n)) (g : Fin n → Option (Fin l)) (i : Fin l) :
    v3Cls (v3Off T g) i = v3Cls g i \ T := by
  ext x; simp only [mem_v3Cls, v3Off, Finset.mem_sdiff]
  split_ifs with h <;> simp [h]

theorem v3Off_none {X T : Finset (Fin n)} {g : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ X) (x : Fin n) : v3Off T g x = none ↔ x ∉ X \ T := by
  unfold v3Off
  split_ifs with h
  · simp [h]
  · simp [h, hg x]

/-- Exact probability that a random colouring with a given profile takes given values on `T`. -/
theorem v3PC_values {X T : Finset (Fin n)} (hT : T ⊆ X) (c : Fin l → ℕ) (α : Fin n → Fin l) :
    ((v3PC X c).filter (fun g => ∀ y ∈ T, g y = some (α y))).card * X.card.descFactorial T.card ≤
      (v3PC X c).card * ∏ i, (c i).descFactorial (T.filter (fun y => α y = i)).card := by
  let N := (v3PC X c).filter (fun g => ∀ y ∈ T, g y = some (α y))
  rcases N.eq_empty_or_nonempty with h0 | ⟨g₀, hg₀⟩
  · change N.card * _ ≤ _
    simp [h0]
  by_cases hl : l = 0
  · subst hl
    have hTe : T = ∅ := by
      by_contra hne
      obtain ⟨y, _⟩ := ne_empty_iff_nonempty.mp hne
      exact (α y).elim0
    subst hTe
    simp
  let i₀ : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
  obtain ⟨hg0, hv0⟩ := mem_filter.mp hg₀
  let x : Fin l → ℕ := fun i => (T.filter (fun y => α y = i)).card
  have hsum := v3PC_sum hg0
  have hsub : ∀ g ∈ N, ∀ i, T.filter (fun y => α y = i) ⊆ v3Cls g i := by
    intro g hg i y hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    exact mem_v3Cls.mpr (h2 ▸ (mem_filter.mp hg).2 y h1)
  have hinter : ∀ g ∈ N, ∀ i, v3Cls g i ∩ T = T.filter (fun y => α y = i) := by
    intro g hg i
    ext y
    simp only [mem_inter, mem_filter, mem_v3Cls]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, Option.some_injective _ (((mem_filter.mp hg).2 y h2).symm.trans h1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2 ▸ (mem_filter.mp hg).2 y h1, h1⟩
  have hxc : ∀ i, x i ≤ c i := fun i => by
    rw [← (mem_v3PC.mp hg0).2 i]; exact card_le_card (hsub g₀ hg₀ i)
  have hmap : N.card ≤ (v3PC (X \ T) (fun i => c i - x i)).card := by
    refine card_le_card_of_injOn (v3Off T) ?_ ?_
    · intro g hg
      obtain ⟨h1, h2⟩ := mem_v3PC.mp (mem_filter.mp hg).1
      refine mem_v3PC.mpr ⟨v3Off_none h1, fun i => ?_⟩
      rw [v3Off_cls, ← h2 i, show x i = (v3Cls g i ∩ T).card from by rw [hinter g hg i]]
      have := card_sdiff_add_card_inter (v3Cls g i) T
      omega
    · intro g hg g' hg' h
      funext y
      by_cases hy : y ∈ T
      · rw [(mem_filter.mp hg).2 y hy, (mem_filter.mp hg').2 y hy]
      · have := congrFun h y
        simpa [v3Off, hy] using this
  have hsumx : ∑ i, x i = T.card :=
    (card_eq_sum_card_fiberwise (f := α) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))).symm
  have hsum' : ∑ i, (c i - x i) = (X \ T).card := by
    rw [card_sdiff_of_subset hT, ← hsum, ← hsumx, sum_tsub_distrib _ (fun i _ => hxc i)]
  have h1 := v3PC_card_mul X i₀ c hsum
  have h2 := v3PC_card_mul (X \ T) i₀ _ hsum'
  have h3 : ∀ i, (c i - x i).factorial * (c i).descFactorial (x i) = (c i).factorial := fun i =>
    Nat.factorial_mul_descFactorial (hxc i)
  have h4 : (X \ T).card.factorial * X.card.descFactorial T.card = X.card.factorial := by
    rw [card_sdiff_of_subset hT]; exact Nat.factorial_mul_descFactorial (card_le_card hT)
  have hpos : 0 < ∏ i, (c i - x i).factorial := prod_pos fun i _ => Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc N.card * X.card.descFactorial T.card * ∏ i, (c i - x i).factorial
      ≤ (v3PC (X \ T) (fun i => c i - x i)).card * X.card.descFactorial T.card *
          ∏ i, (c i - x i).factorial := by gcongr
    _ = X.card.factorial := by rw [← h4, ← h2]; ring
    _ = (v3PC X c).card * ∏ i, (c i).factorial := h1.symm
    _ = (v3PC X c).card * (∏ i, (c i).descFactorial (x i)) * ∏ i, (c i - x i).factorial := by
        rw [mul_assoc, ← prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun i _ => by rw [← h3 i]; ring

theorem v3_descFactorial_sum_le {ι : Type*} (J : Finset ι) (c : ℕ) (x : ι → ℕ) :
    c.descFactorial (∑ j ∈ J, x j) ≤ ∏ j ∈ J, c.descFactorial (x j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [sum_insert hj, prod_insert hj]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    have h := Nat.descFactorial_mul_descFactorial (n := c) (k := x j) (m := x j + ∑ i ∈ J, x i) (by omega)
    rw [← h, mul_comm]
    exact Nat.mul_le_mul_left _ (by
      rw [Nat.add_sub_cancel_left]
      exact Nat.descFactorial_le _ (Nat.sub_le _ _))

/-- Joint containment bound for several disjoint sets with prescribed colours. -/
theorem v3PC_joint {ι : Type*} [DecidableEq ι] {X : Finset (Fin n)} {c : Fin l → ℕ} (J : Finset ι)
    (φ : ι → Finset (Fin n)) (col : ι → Fin l) {x : ℕ}
    (hφ : ∀ j ∈ J, φ j ⊆ X) (hx : (J.biUnion φ).card ≤ x) (hxX : x < X.card)
    (hd : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (φ j) (φ j') ∨ col j ≠ col j')
    (N : Finset (Fin n → Option (Fin l))) (hN : N ⊆ v3PC X c)
    (hNφ : ∀ g ∈ N, ∀ j ∈ J, φ j ⊆ v3Cls g (col j)) :
    (N.card : ℝ) ≤
      (v3PC X c).card * ∏ j ∈ J, (((c (col j)).descFactorial (φ j).card : ℝ) /
        ((X.card : ℝ) - x) ^ (φ j).card) := by
  have hv : 0 < (X.card : ℝ) - x := sub_pos.mpr (by exact_mod_cast hxX)
  rcases N.eq_empty_or_nonempty with h0 | ⟨g₀, hg₀⟩
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  have hdis : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (φ j) (φ j') := by
    intro j hj j' hj' hne
    rcases hd j hj j' hj' hne with h | h
    · exact h
    · exact (v3Cls_disjoint g₀ h).mono (hNφ g₀ hg₀ j hj) (hNφ g₀ hg₀ j' hj')
  let T := J.biUnion φ
  by_cases hl : l = 0
  · subst hl
    have hJ : J = ∅ := by
      by_contra hne
      obtain ⟨y, _⟩ := ne_empty_iff_nonempty.mp hne
      exact (col y).elim0
    subst hJ
    simpa using card_le_card hN
  let i₀ : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
  let α : Fin n → Fin l := fun y => (g₀ y).getD i₀
  have hα : ∀ j ∈ J, ∀ y ∈ φ j, α y = col j := fun j hj y hy => by
    simp [α, mem_v3Cls.mp (hNφ g₀ hg₀ j hj hy)]
  have hT : T ⊆ X := biUnion_subset.mpr hφ
  have hsubN : N ⊆ (v3PC X c).filter (fun g => ∀ y ∈ T, g y = some (α y)) := by
    intro g hg
    have h1 := hN hg
    have h2 := hNφ g hg
    refine mem_filter.mpr ⟨h1, fun y hy => ?_⟩
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
    rw [hα j hj y hyj]
    exact mem_v3Cls.mp (h2 j hj hyj)
  have hval := v3PC_values hT c α
  have hcT : T.card = ∑ j ∈ J, (φ j).card := card_biUnion hdis
  have hfib : ∀ i, (T.filter (fun y => α y = i)).card = ∑ j ∈ J.filter (fun j => col j = i), (φ j).card := by
    intro i
    rw [show T.filter (fun y => α y = i) = (J.filter (fun j => col j = i)).biUnion φ from ?_]
    · exact card_biUnion fun j hj j' hj' => hdis j (mem_filter.mp hj).1 j' (mem_filter.mp hj').1
    · ext y
      simp only [T, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hy⟩, h⟩
        exact ⟨j, ⟨hj, (hα j hj y hy).symm.trans h⟩, hy⟩
      · rintro ⟨j, ⟨hj, h⟩, hy⟩
        exact ⟨⟨j, hj, hy⟩, (hα j hj y hy).trans h⟩
  have hprod : ∏ i, (c i).descFactorial (T.filter (fun y => α y = i)).card ≤
      ∏ j ∈ J, (c (col j)).descFactorial (φ j).card := by
    rw [← prod_fiberwise_of_maps_to (s := J) (t := univ) (g := col) (fun _ _ => mem_univ _)]
    refine Finset.prod_le_prod fun i _ => ?_
    rw [hfib i]
    refine (v3_descFactorial_sum_le _ _ _).trans_eq (prod_congr rfl fun j hj => ?_)
    rw [(mem_filter.mp hj).2]
  have hlow : ((X.card : ℝ) - x) ^ T.card ≤ (X.card.descFactorial T.card : ℝ) := by
    have h := pow_sub_le_descFactorial X.card T.card (card_le_card hT)
    refine le_trans (pow_le_pow_left₀ hv.le (b := ((X.card - T.card : ℕ) : ℝ)) ?_ _) (by exact_mod_cast h)
    rw [Nat.cast_sub (card_le_card hT)]
    exact sub_le_sub_left (by exact_mod_cast hx) _
  rw [prod_div_distrib, prod_pow_eq_pow_sum, ← hcT, ← mul_div_assoc, le_div_iff₀ (pow_pos hv _)]
  calc (N.card : ℝ) * ((X.card : ℝ) - x) ^ T.card
      ≤ (((v3PC X c).filter (fun g => ∀ y ∈ T, g y = some (α y))).card : ℝ) *
          (X.card.descFactorial T.card : ℝ) :=
        mul_le_mul (by exact_mod_cast card_le_card hsubN) hlow (pow_nonneg hv.le _) (Nat.cast_nonneg _)
    _ ≤ (v3PC X c).card * ∏ i, ((c i).descFactorial (T.filter (fun y => α y = i)).card : ℝ) := by
        exact_mod_cast hval
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hprod) (Nat.cast_nonneg _)

/-- Average overlap weight of a random colouring against disjoint test sets. -/
theorem v3PC_exp_le {X : Finset (Fin n)} {c : Fin l → ℕ} {a x : ℕ} (E : Finset (Finset (Fin n)))
    (hEa : ∀ L ∈ E, L.card ≤ a) (hEd : Set.PairwiseDisjoint (E : Set (Finset (Fin n))) id)
    (hx : (E.biUnion id).card ≤ x) (hxX : x < X.card) (q : ℝ) :
    ∑ g ∈ v3PC X c, ∏ L ∈ E, ∏ i, Real.exp (q * ((L ∩ v3Cls g i).card.choose 2 : ℝ)) ≤
      (v3PC X c).card * Real.exp (E.card * ∑ i, ∑ h ∈ Icc 2 a, (a.choose h : ℝ) *
        (Real.exp (q * (h.choose 2 : ℝ)) * ((c i).descFactorial h / ((X.card : ℝ) - x) ^ h))) := by
  have hv : 0 < (X.card : ℝ) - x := sub_pos.mpr (by exact_mod_cast hxX)
  have key := v3_hit_expansion (v3PC X c) (E ×ˢ (univ : Finset (Fin l)))
    (fun j g => j.1 ∩ v3Cls g j.2) (fun j => j.1 ∩ X)
    (fun _ h => Real.exp (q * (h.choose 2 : ℝ))) (fun _ h => Real.exp (q * (h.choose 2 : ℝ)))
    (fun j h => (c j.2).descFactorial h / ((X.card : ℝ) - x) ^ h)
    (fun j _ g hg => inter_subset_inter_left (v3Cls_subset hg j.2))
    (fun _ _ _ => (Real.exp_pos _).le)
    (fun _ _ h hh => by interval_cases h <;> simp)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ => (Real.exp_pos _).le) (fun _ _ => by simp) ?_
  · rw [sum_congr rfl fun g _ => prod_product (s := E) (t := (univ : Finset (Fin l)))
      (f := fun j => Real.exp (q * ((j.1 ∩ v3Cls g j.2).card.choose 2 : ℝ)))] at key
    refine key.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← nsmul_eq_mul, ← sum_const, Real.exp_sum, prod_product]
    refine v3_prod_mono (fun L _ => prod_nonneg fun i _ => by positivity) fun L hL => ?_
    rw [Real.exp_sum]
    refine v3_prod_mono (fun i _ => by positivity) fun i _ => ?_
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [add_comm]
    apply add_le_add _ le_rfl
    have hc : (L ∩ X).card ≤ a := (card_le_card inter_subset_left).trans (hEa L hL)
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hc)
      (fun h _ _ => by positivity)).trans (sum_le_sum fun h _ => ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose h hc) (by positivity)
  · intro φ hφ T hTS hT
    have hφ' : ∀ j ∈ E ×ˢ (univ : Finset (Fin l)), φ j ⊆ j.1 := fun j hj => (hφ j hj).trans inter_subset_left
    refine (v3PC_joint (E ×ˢ (univ : Finset (Fin l))) φ Prod.snd (x := x)
      (fun j hj => (hφ j hj).trans inter_subset_right) ((card_le_card ?_).trans hx) hxX ?_
      T hTS (fun g hg j hj => (hT g hg j hj).trans inter_subset_right))
    · refine biUnion_subset.mpr fun j hj y hy => ?_
      exact mem_biUnion.mpr ⟨j.1, (mem_product.mp hj).1, hφ' j hj hy⟩
    · rintro ⟨L, i⟩ hj ⟨L', i'⟩ hj' hne
      by_cases hL : L = L'
      · right; rintro rfl; exact hne (by rw [hL])
      · left
        exact (hEd (mem_product.mp hj).1 (mem_product.mp hj').1 hL).mono (hφ' _ hj) (hφ' _ hj')

/-- Average overlap weight of a uniform `a`-set against disjoint `a`-sets,
excluding the sets themselves. -/
theorem v3_label_exp_le {a x : ℕ} (F : Finset (Finset (Fin n))) (hF : F ⊆ univ.powersetCard a)
    (hFd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id)
    (hx : (F.biUnion id).card ≤ x) (hxn : x < n) (han : a ≤ n) (q : ℝ) :
    ∑ W ∈ univ.powersetCard a \ F, Real.exp (q * ∑ L ∈ F, ((L ∩ W).card.choose 2 : ℝ)) ≤
      n.choose a * Real.exp (F.card * ∑ h ∈ Icc 2 (a-1), (a.choose h : ℝ) *
        (Real.exp (q * (h.choose 2 : ℝ)) * (a.descFactorial h / ((n : ℝ) - x) ^ h))) := by
  have hv : 0 < (n : ℝ) - x := sub_pos.mpr (by exact_mod_cast hxn)
  let U : ℕ → ℝ := fun h => if h ≤ a - 1 then Real.exp (q * (h.choose 2 : ℝ)) else 0
  let κ : ℕ → ℝ := fun h => a.descFactorial h / ((n : ℝ) - x) ^ h
  have key := v3_hit_expansion ((univ : Finset (Fin n)).powersetCard a) F
    (fun L W => L ∩ W) (fun L => L) (fun _ => fun h => if h < 2 then min 1 (U h) else U h) (fun _ => U) (fun _ => κ)
    (fun L _ W _ => inter_subset_left)
    (fun _ _ h => by dsimp only [U]; split_ifs <;> positivity)
    (fun _ _ h hh => by simp only [ite_eq_left hh]; exact min_le_left _ _)
    (fun _ _ h hh => by simp only [ite_eq_right (not_lt.mpr hh)]; exact le_rfl)
    (fun _ _ h => by dsimp only [U]; split_ifs <;> positivity) (fun _ _ => by simp [κ]) ?_
  · have hF' : ∀ L ∈ F, L.card = a := fun L hL => (mem_powersetCard.mp (hF hL)).2
    refine le_trans ?_ (key.trans ?_)
    · refine le_trans (sum_le_sum fun W hW => ?_) (sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun W _ _ => prod_nonneg fun _ _ => by dsimp only [U]; split_ifs <;> positivity)
      obtain ⟨hW1, hW2⟩ := Finset.mem_sdiff.mp hW
      rw [mul_sum, Real.exp_sum]
      refine le_of_eq (prod_congr rfl fun L hL => ?_)
      have hlt : (L ∩ W).card ≤ a - 1 := by
        have h1 : (L ∩ W).card ≤ a := (card_le_card inter_subset_left).trans_eq (hF' L hL)
        have h2 : (L ∩ W).card ≠ a := by
          intro h
          have e1 : L ∩ W = L := eq_of_subset_of_card_le inter_subset_left (by rw [hF' L hL, h])
          have e2 : L ∩ W = W := eq_of_subset_of_card_le inter_subset_right
            (by rw [(mem_powersetCard.mp hW1).2, h])
          exact hW2 (e2.symm.trans e1 ▸ hL)
        omega
      dsimp only [U]
      rw [ite_eq_left hlt]
      split_ifs with h2
      · have : (L ∩ W).card.choose 2 = 0 := Nat.choose_eq_zero_of_lt h2
        simp [this]
      · rfl
    · rw [card_powersetCard, card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← nsmul_eq_mul, ← sum_const, Real.exp_sum]
      refine v3_prod_mono (fun L _ => add_nonneg zero_le_one (sum_nonneg fun h _ => ?_)) fun L hL => ?_
      · dsimp only [U, κ]; split_ifs <;> positivity
      · rw [hF' L hL, add_comm]
        refine le_trans (add_le_add ?_ le_rfl) (Real.add_one_le_exp _)
        have hz : ∀ h ∈ Icc 2 a, h ∉ Icc 2 (a-1) → (a.choose h : ℝ) * (U h * κ h) = 0 := by
          intro h h1 h2
          have : ¬ h ≤ a - 1 := fun h' => h2 (mem_Icc.mpr ⟨(mem_Icc.mp h1).1, h'⟩)
          simp [U, this]
        rw [← sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le a 1)) hz]
        exact le_of_eq (sum_congr rfl fun h hh => by simp [U, κ, (mem_Icc.mp hh).2])
  · intro φ hφ S hSS hS
    let T := F.biUnion φ
    have hTc : T.card = ∑ L ∈ F, (φ L).card := card_biUnion fun L hL L' hL' hne =>
      (hFd hL hL' hne).mono (hφ L hL) (hφ L' hL')
    have hTx : T.card ≤ x := (card_le_card (biUnion_subset.mpr fun L hL y hy =>
      mem_biUnion.mpr ⟨L, hL, hφ L hL hy⟩)).trans hx
    have hset : S ⊆ ((univ : Finset (Fin n)).powersetCard a).filter (fun W => T ⊆ W) := fun W hW =>
      mem_filter.mpr ⟨hSS hW, biUnion_subset.mpr fun L hL => (hS W hW L hL).trans inter_subset_right⟩
    have hcnt : ((((univ : Finset (Fin n)).powersetCard a).filter (fun W => T ⊆ W)).card : ℝ) *
        ((n : ℝ) - x) ^ T.card ≤ n.choose a * a.descFactorial T.card := by
      by_cases hTa : T.card ≤ a
      · have h1 : (((univ : Finset (Fin n)).powersetCard a).filter (fun W => T ⊆ W)).card ≤
            (n - T.card).choose (a - T.card) := by
          have h2 : ((univ \ T).powersetCard (a - T.card)).card = (n - T.card).choose (a - T.card) := by
            rw [card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
          rw [← h2]
          refine card_le_card_of_injOn (fun W => W \ T) ?_ ?_
          · intro W hW
            obtain ⟨h3, h4⟩ := mem_filter.mp hW
            exact mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (subset_univ _) le_rfl, by
              rw [card_sdiff_of_subset h4, (mem_powersetCard.mp h3).2]⟩
          · intro W hW W' hW' h
            rw [← sdiff_union_of_subset (mem_filter.mp hW).2, ← sdiff_union_of_subset (mem_filter.mp hW').2]
            exact congrArg (· ∪ T) h
        have h3 : (n - T.card).choose (a - T.card) * n.descFactorial T.card =
            n.choose a * a.descFactorial T.card := by
          have e := Nat.choose_mul (n := n) (k := a) (s := T.card) hTa
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
          calc _ = T.card.factorial * (n.choose T.card * (n - T.card).choose (a - T.card)) := by ring
            _ = _ := by rw [← e]; ring
        have hlow : ((n : ℝ) - x) ^ T.card ≤ (n.descFactorial T.card : ℝ) := by
          refine le_trans (pow_le_pow_left₀ hv.le (b := ((n - T.card : ℕ) : ℝ)) ?_ _)
            (by exact_mod_cast pow_sub_le_descFactorial n T.card (hTa.trans han))
          rw [Nat.cast_sub (hTa.trans han)]
          exact sub_le_sub_left (by exact_mod_cast hTx) _
        calc _ ≤ ((n - T.card).choose (a - T.card) : ℝ) * (n.descFactorial T.card : ℝ) :=
              mul_le_mul (by exact_mod_cast h1) hlow (pow_nonneg hv.le _) (Nat.cast_nonneg _)
          _ = _ := by exact_mod_cast h3
      · have h0 : ((univ : Finset (Fin n)).powersetCard a).filter (fun W => T ⊆ W) = ∅ := by
          refine filter_eq_empty_iff.mpr fun W hW h => hTa ?_
          rw [← (mem_powersetCard.mp hW).2]; exact card_le_card h
        rw [h0, card_empty, Nat.cast_zero, zero_mul]; positivity
    have hprod : (a.descFactorial T.card : ℝ) ≤ ∏ L ∈ F, (a.descFactorial (φ L).card : ℝ) := by
      rw [hTc]; exact_mod_cast v3_descFactorial_sum_le F a (fun L => (φ L).card)
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    dsimp only [κ]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, ← hTc, ← mul_div_assoc, le_div_iff₀ (pow_pos hv _)]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hset)) (pow_nonneg hv.le _)).trans
      (hcnt.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)))

end ChiGnpE2E
