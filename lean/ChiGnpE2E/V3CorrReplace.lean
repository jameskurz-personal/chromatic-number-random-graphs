module

public import ChiGnpE2E.V3CorrDefs
import Mathlib.Tactic

/-!
# Replacing a Random Partition by Independent Deletions (`V3CorrReplace`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemmas 14.1 and 14.2 of Paper 13 v4.

* `pin_bound`, `pin_bound_printed`: Lemma 14.1(1). Pins are removed one at a time. A swap with a random
  unpinned name moves only two names, so the six cases of the paper reduce to two (`one_pin`), and the
  resulting factor implies the printed bound (155).
* `one_replace`: the one-replacement bound (157). The hit event is split according to the two slots of
  the pair, and each slot is pinned by a separate swap (`decr_pin`). The displaced names `w₁, w₂` of the
  paper never have to be treated together.
* `two_row_replace`, `two_row_replace_pinned`: Lemma 14.1(2) for two rows with arbitrary extra
  deletions, with explicit error `rowErr = O(a² n^{-2} Δ ∑ h_e)` (`rowErr_le`, `rowErr_le_rpow`).
* `link_le`, `recip_mixedHyp`, `seamMixed`: Lemma 14.2 with constant `8`, by the link
  `Δ_{eg} ≤ (e^{u_g} - 1) Δ_e`.
* `menu_two_row_replace`: the two lemmas combined.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {ι α κ : Type*}

/-! ### Part 1: Averages over pinned permutations -/

/-- Names of a set of pins. -/
noncomputable def pnames (P : Finset (α × α)) : Finset α := P.image Prod.fst

/-- Slots of a set of pins. -/
noncomputable def pslots (P : Finset (α × α)) : Finset α := P.image Prod.snd

theorem mem_pinned [Fintype α] {P : Finset (α × α)} {π : Equiv.Perm α} :
    π ∈ pinned P ↔ ∀ c ∈ P, π c.1 = c.2 := by simp [pinned]

theorem compat_insert {P : Finset (α × α)} (hP : Compat P) {x s : α} (hx : x ∉ pnames P)
    (hs : s ∉ pslots P) : Compat (insert (x, s) P) := by
  have hx' : ∀ c ∈ P, c.1 ≠ x := fun c hc h => hx (Finset.mem_image.mpr ⟨c, hc, h⟩)
  have hs' : ∀ c ∈ P, c.2 ≠ s := fun c hc h => hs (Finset.mem_image.mpr ⟨c, hc, h⟩)
  constructor
  · intro c hc d hd h
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hc hd
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
    · rfl
    · exact absurd h.symm (hx' d hd)
    · exact absurd h (hx' c hc)
    · exact hP.1 hc hd h
  · intro c hc d hd h
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hc hd
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
    · rfl
    · exact absurd h.symm (hs' d hd)
    · exact absurd h (hs' c hc)
    · exact hP.2 hc hd h

theorem compat_empty : Compat (∅ : Finset (α × α)) := by constructor <;> simp

theorem pnames_insert (P : Finset (α × α)) (x s : α) :
    pnames (insert (x, s) P) = insert x (pnames P) := by simp [pnames]

theorem pslots_insert (P : Finset (α × α)) (x s : α) :
    pslots (insert (x, s) P) = insert s (pslots P) := by simp [pslots]

theorem card_insert_pin {P : Finset (α × α)} {x s : α} (hx : x ∉ pnames P) :
    (insert (x, s) P).card = P.card + 1 :=
  Finset.card_insert_of_notMem fun h => hx (Finset.mem_image.mpr ⟨_, h, rfl⟩)

theorem card_compl_pnames [Fintype α] {P : Finset (α × α)} (hP : Compat P) :
    ((Finset.univ \ pnames P).card : ℝ) = (Fintype.card α : ℝ) - P.card := by
  have h1 : (pnames P).card = P.card := Finset.card_image_of_injOn hP.1
  have h2 : (pnames P).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h1,
    Nat.cast_sub (h1 ▸ h2)]

theorem card_compl_pslots [Fintype α] {P : Finset (α × α)} (hP : Compat P) :
    ((Finset.univ \ pslots P).card : ℝ) = (Fintype.card α : ℝ) - P.card := by
  have h1 : (pslots P).card = P.card := Finset.card_image_of_injOn hP.2
  have h2 : (pslots P).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h1,
    Nat.cast_sub (h1 ▸ h2)]

/-- Exchange of the contents of the slot `s` and the slot of `x`: a permutation compatible with `P`
is obtained exactly once from one that also has `x` in `s`, by swapping `x` with an unpinned name. -/
theorem sum_pinned_swap [Fintype α] {P : Finset (α × α)} {x s : α}
    (hx : x ∉ pnames P) (hs : s ∉ pslots P) (f : Equiv.Perm α → ℝ) :
    ∑ π ∈ pinned P, f π
      = ∑ w ∈ Finset.univ \ pnames P, ∑ π ∈ pinned (insert (x, s) P), f (π * Equiv.swap x w) := by
  have hx' : ∀ c ∈ P, c.1 ≠ x := fun c hc h => hx (Finset.mem_image.mpr ⟨c, hc, h⟩)
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun c => c.2 * Equiv.swap x c.1)
    (fun π => (π⁻¹ s, π * Equiv.swap x (π⁻¹ s))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨w, π⟩ h
    obtain ⟨hw, hπ⟩ := Finset.mem_product.mp h
    have hw' : w ∉ pnames P := (Finset.mem_sdiff.mp hw).2
    rw [mem_pinned] at hπ ⊢
    intro c hc
    have h1 : c.1 ≠ w := fun h => hw' (Finset.mem_image.mpr ⟨c, hc, h⟩)
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hx' c hc) h1]
    exact hπ c (Finset.mem_insert_of_mem hc)
  · intro π hπ
    rw [mem_pinned] at hπ
    have hw : ∀ c ∈ P, c.1 ≠ π⁻¹ s := by
      intro c hc h
      refine hs (Finset.mem_image.mpr ⟨c, hc, ?_⟩)
      rw [← hπ c hc, h]; simp
    refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro h
      obtain ⟨c, hc, h⟩ := Finset.mem_image.mp h
      exact hw c hc h
    · rw [mem_pinned]
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp
      · simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (hx' c hc) (hw c hc)]
        exact hπ c hc
  · rintro ⟨w, π⟩ h
    have hπ := mem_pinned.mp (Finset.mem_product.mp h).2 (x, s) (Finset.mem_insert_self _ _)
    have h1 : (π * Equiv.swap x w)⁻¹ s = w := by
      rw [Equiv.Perm.inv_eq_iff_eq]; simpa using hπ.symm
    simp only [h1, mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro π _
    simp [mul_assoc]
  · intro c _; rfl

/-- Conditioning on the slot of an unpinned name. -/
theorem sum_pinned_split [Fintype α] {P : Finset (α × α)} {x : α}
    (hx : x ∉ pnames P) (f : Equiv.Perm α → ℝ) :
    ∑ π ∈ pinned P, f π
      = ∑ s ∈ Finset.univ \ pslots P, ∑ π ∈ pinned (insert (x, s) P), f π := by
  have hmaps : ∀ π ∈ pinned P, π x ∈ Finset.univ \ pslots P := by
    intro π hπ
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    obtain ⟨c, hc, h⟩ := Finset.mem_image.mp h
    refine hx (Finset.mem_image.mpr ⟨c, hc, ?_⟩)
    exact π.injective ((mem_pinned.mp hπ c hc).trans h)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext π
  simp only [Finset.mem_filter, mem_pinned, Finset.mem_insert, forall_eq_or_imp]
  tauto

theorem card_pinned [Fintype α] {P : Finset (α × α)} (hP : Compat P) {x s : α}
    (hx : x ∉ pnames P) (hs : s ∉ pslots P) :
    ((pinned P).card : ℝ)
      = ((Fintype.card α : ℝ) - P.card) * ((pinned (insert (x, s) P)).card : ℝ) := by
  have h := sum_pinned_swap hx hs (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, card_compl_pnames hP]

theorem pinned_pos [Fintype α] {P : Finset (α × α)} (hP : Compat P) :
    0 < ((pinned P).card : ℝ) := by
  induction P using Finset.induction_on with
  | empty =>
    have : (1 : Equiv.Perm α) ∈ pinned (∅ : Finset (α × α)) := by simp [mem_pinned]
    exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
  | insert c P hc ih =>
    obtain ⟨x, s⟩ := c
    have hP' : Compat P := ⟨hP.1.mono (by simp), hP.2.mono (by simp)⟩
    have hx : x ∉ pnames P := by
      intro h
      obtain ⟨d, hd, h⟩ := Finset.mem_image.mp h
      have := hP.1 (by simp [hd] : d ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α)))
        (by simp : (x, s) ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α))) h
      exact hc (this ▸ hd)
    have hs : s ∉ pslots P := by
      intro h
      obtain ⟨d, hd, h⟩ := Finset.mem_image.mp h
      have := hP.2 (by simp [hd] : d ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α)))
        (by simp : (x, s) ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α))) h
      exact hc (this ▸ hd)
    have h1 := card_pinned hP' hx hs
    have h2 := ih hP'
    by_contra h3
    have h4 : ((pinned (insert (x, s) P)).card : ℝ) = 0 :=
      le_antisymm (not_lt.mp h3) (Nat.cast_nonneg _)
    rw [h4, mul_zero] at h1
    linarith

/-- The number of unpinned names is positive as long as one name is unpinned. -/
theorem room_pos [Fintype α] {P : Finset (α × α)} (hP : Compat P) {x : α} (hx : x ∉ pnames P) :
    0 < (Fintype.card α : ℝ) - P.card := by
  rw [← card_compl_pnames hP]
  exact_mod_cast Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩

theorem pavg_swap [Fintype α] {P : Finset (α × α)} (hP : Compat P) {x s : α}
    (hx : x ∉ pnames P) (hs : s ∉ pslots P) (f : Equiv.Perm α → ℝ) :
    pavg P f = (∑ w ∈ Finset.univ \ pnames P,
      pavg (insert (x, s) P) (fun π => f (π * Equiv.swap x w)))
        / ((Fintype.card α : ℝ) - P.card) := by
  unfold pavg
  rw [sum_pinned_swap hx hs, card_pinned hP hx hs, ← Finset.sum_div, div_div, mul_comm]

theorem pavg_split [Fintype α] {P : Finset (α × α)} (hP : Compat P) {x : α}
    (hx : x ∉ pnames P) (f : Equiv.Perm α → ℝ) :
    pavg P f = (∑ s ∈ Finset.univ \ pslots P, pavg (insert (x, s) P) f)
        / ((Fintype.card α : ℝ) - P.card) := by
  have hm := room_pos hP hx
  rw [eq_div_iff hm.ne']
  have h1 : ∀ s ∈ Finset.univ \ pslots P, pavg (insert (x, s) P) f
      = (∑ π ∈ pinned (insert (x, s) P), f π) * ((Fintype.card α : ℝ) - P.card)
        / ((pinned P).card : ℝ) := by
    intro s hs
    have hs' := (Finset.mem_sdiff.mp hs).2
    have hc := pinned_pos (compat_insert hP hx hs')
    unfold pavg
    rw [card_pinned hP hx hs', div_eq_div_iff hc.ne' (by positivity)]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Finset.sum_mul, ← sum_pinned_split hx]
  unfold pavg; ring

theorem pavg_mono [Fintype α] {P : Finset (α × α)} {f g : Equiv.Perm α → ℝ}
    (h : ∀ π ∈ pinned P, f π ≤ g π) : pavg P f ≤ pavg P g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem pavg_nonneg [Fintype α] {P : Finset (α × α)} {f : Equiv.Perm α → ℝ}
    (h : ∀ π ∈ pinned P, 0 ≤ f π) : 0 ≤ pavg P f :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

theorem pavg_congr [Fintype α] {P : Finset (α × α)} {f g : Equiv.Perm α → ℝ}
    (h : ∀ π ∈ pinned P, f π = g π) : pavg P f = pavg P g := by
  unfold pavg; rw [Finset.sum_congr rfl h]

theorem pavg_const_mul [Fintype α] (P : Finset (α × α)) (c : ℝ) (f : Equiv.Perm α → ℝ) :
    pavg P (fun π => c * f π) = c * pavg P f := by
  unfold pavg; rw [← Finset.mul_sum, mul_div_assoc]

theorem pavg_add [Fintype α] (P : Finset (α × α)) (f g : Equiv.Perm α → ℝ) :
    pavg P (fun π => f π + g π) = pavg P f + pavg P g := by
  unfold pavg; rw [Finset.sum_add_distrib, add_div]

theorem pavg_sub [Fintype α] (P : Finset (α × α)) (f g : Equiv.Perm α → ℝ) :
    pavg P (fun π => f π - g π) = pavg P f - pavg P g := by
  unfold pavg; rw [Finset.sum_sub_distrib, sub_div]

theorem pavg_sum [Fintype α] (P : Finset (α × α)) {β : Type*} (s : Finset β)
    (f : β → Equiv.Perm α → ℝ) :
    pavg P (fun π => ∑ b ∈ s, f b π) = ∑ b ∈ s, pavg P (f b) := by
  unfold pavg; rw [Finset.sum_comm, Finset.sum_div]

theorem pavg_const [Fintype α] {P : Finset (α × α)} (hP : Compat P) (c : ℝ) :
    pavg P (fun _ => c) = c := by
  unfold pavg; rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (pinned_pos hP).ne']

theorem abs_pavg_le [Fintype α] (P : Finset (α × α)) (f : Equiv.Perm α → ℝ) :
    |pavg P f| ≤ pavg P (fun π => |f π|) := by
  unfold pavg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((pinned P).card : ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-! ### Part 2: Telescoping for functionals with bounded relative decrement -/

namespace MixedHyp

variable {K : Finset ι → ℝ} {h : ι → ℝ} {C : ℝ}

theorem anti_union (H : MixedHyp K h C) (S T : Finset ι) : K (S ∪ T) ≤ K S := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert g T _ ih => rw [Finset.union_insert]; exact (H.anti _ g).trans ih

theorem anti_sub (H : MixedHyp K h C) {S T : Finset ι} (hST : S ⊆ T) : K T ≤ K S := by
  have := H.anti_union S T
  rwa [Finset.union_eq_right.mpr hST] at this

/-- `K(S ∪ T) ≥ K(S)(1 - ∑_{g ∈ T} h_g)`. -/
theorem lower_union (H : MixedHyp K h C) (S T : Finset ι) :
    K S * (1 - ∑ g ∈ T, h g) ≤ K (S ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert g T hg ih =>
    rw [Finset.union_insert, Finset.sum_insert hg]
    have h1 := H.step (S ∪ T) g
    have h2 := mul_le_mul_of_nonneg_left (H.anti_union S T) (H.h0 g)
    linarith

/-- The decrement of `e` changes by at most `C h_e K(S) ∑_{g ∈ T} h_g` when `T ∌ e` is deleted. -/
theorem mixed_union (H : MixedHyp K h C) (S T : Finset ι) {e : ι} (he : e ∉ T) :
    |(K (S ∪ T) - K (insert e (S ∪ T))) - (K S - K (insert e S))|
      ≤ C * h e * K S * ∑ g ∈ T, h g := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert g T hg ih =>
    have he1 : e ≠ g := fun h => he (h ▸ Finset.mem_insert_self _ _)
    have he2 : e ∉ T := fun h => he (Finset.mem_insert_of_mem h)
    rw [Finset.union_insert, Finset.sum_insert hg]
    have h1 := H.mixed (S ∪ T) e g he1
    have h2 := ih he2
    have h3 : C * h e * h g * K (S ∪ T) ≤ C * h e * h g * K S :=
      mul_le_mul_of_nonneg_left (H.anti_union S T)
        (mul_nonneg (mul_nonneg H.hC (H.h0 e)) (H.h0 g))
    have h4 := abs_sub_le (K (insert g (S ∪ T)) - K (insert e (insert g (S ∪ T))))
      (K (S ∪ T) - K (insert e (S ∪ T))) (K S - K (insert e S))
    nlinarith

/-- Deleting a fixed further set preserves the hypotheses. -/
theorem union_right (H : MixedHyp K h C) (T : Finset ι) :
    MixedHyp (fun S => K (S ∪ T)) h C where
  pos S := H.pos _
  h0 := H.h0
  h1 := H.h1
  hC := H.hC
  anti S e := by simpa only [Finset.insert_union] using H.anti (S ∪ T) e
  step S e := by simpa only [Finset.insert_union] using H.step (S ∪ T) e
  mixed S e g heg := by simpa only [Finset.insert_union] using H.mixed (S ∪ T) e g heg

end MixedHyp

/-! ### Part 3: Hits, touched names and the one-pin exchange -/

/-- The pair `g` involves the name `x`. -/
def Row.tch (R : Row ι α κ) (g : ι) (x : α) : Prop := R.fst g = x ∨ R.snd g = x

/-- The other name of `g`, seen from `x`. -/
noncomputable def Row.oth (R : Row ι α κ) (g : ι) (x : α) : α :=
  if R.fst g = x then R.snd g else R.fst g

namespace Row

variable {R : Row ι α κ}

theorem mem_hits {A : Finset ι} {π : Equiv.Perm α} {g : ι} :
    g ∈ R.hits A π ↔ g ∈ A ∧ R.cls (π (R.fst g)) = R.cls (π (R.snd g)) := by
  simp [Row.hits]

theorem mem_omit {A : Finset ι} {X : Finset α} {g : ι} :
    g ∈ R.omit X A ↔ g ∈ A ∧ R.fst g ∉ X ∧ R.snd g ∉ X := by simp [Row.omit]

theorem hits_sub (A : Finset ι) (π : Equiv.Perm α) : R.hits A π ⊆ A := Finset.filter_subset _ _

theorem omit_sub (X : Finset α) (A : Finset ι) : R.omit X A ⊆ A := Finset.filter_subset _ _

theorem hits_mono {A B : Finset ι} (h : A ⊆ B) (π : Equiv.Perm α) : R.hits A π ⊆ R.hits B π :=
  Finset.filter_subset_filter _ h

theorem omit_anti {X Y : Finset α} (h : X ⊆ Y) (A : Finset ι) : R.omit Y A ⊆ R.omit X A := by
  intro g hg
  rw [mem_omit] at hg ⊢
  exact ⟨hg.1, fun h' => hg.2.1 (h h'), fun h' => hg.2.2 (h h')⟩

theorem omit_empty (A : Finset ι) : R.omit ∅ A = A := by ext g; simp [mem_omit]

theorem hit_iff_oth {g : ι} {x : α} (hx : R.tch g x) (π : Equiv.Perm α) :
    R.cls (π (R.fst g)) = R.cls (π (R.snd g)) ↔ R.cls (π x) = R.cls (π (R.oth g x)) := by
  unfold Row.oth
  rcases hx with h | h
  · simp [h]
  · by_cases h' : R.fst g = x
    · simp [h']
    · simp only [h', ite_false, h]; exact eq_comm

theorem oth_ne {g : ι} {x : α} (hg : R.fst g ≠ R.snd g) (hx : R.tch g x) : R.oth g x ≠ x := by
  unfold Row.oth
  rcases hx with h | h
  · simp only [h, ite_true]; exact fun h' => hg (h.trans h'.symm)
  · by_cases h' : R.fst g = x
    · exact absurd (h'.trans h.symm) hg
    · simp [h']

theorem tch_oth (R : Row ι α κ) (g : ι) (x : α) : R.tch g (R.oth g x) := by
  unfold Row.oth Row.tch
  by_cases h' : R.fst g = x
  · simp [h']
  · simp [h']

theorem tch_iff {g : ι} {x y : α} (hx : R.tch g x) : R.tch g y ↔ y = x ∨ y = R.oth g x := by
  unfold Row.oth Row.tch
  rcases hx with h | h
  · simp only [h, ite_true]; constructor <;> rintro (h' | h') <;> simp [h']
  · by_cases h' : R.fst g = x
    · simp only [h', ite_true, h]; constructor <;> rintro (h' | h') <;> simp [h']
    · simp only [h', ite_false, h]; constructor <;> rintro (h' | h') <;> simp [h']

/-- Summing a function of the other end over the ends equals summing over the ends. -/
theorem sum_tch_oth [Fintype α] {g : ι} (hg : R.fst g ≠ R.snd g) (f : α → ℝ) :
    ∑ w, (if R.tch g w then f (R.oth g w) else 0) = ∑ z, if R.tch g z then f z else 0 := by
  have h1 : ∀ w, (if R.tch g w then f (R.oth g w) else 0)
      = (if w = R.fst g then f (R.snd g) else 0) + if w = R.snd g then f (R.fst g) else 0 := by
    intro w
    unfold Row.tch Row.oth
    by_cases h1 : w = R.fst g
    · subst h1; simp [hg]
    · by_cases h2 : w = R.snd g
      · subst h2; simp [hg, Ne.symm hg]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have h2 : ∀ z, (if R.tch g z then f z else 0)
      = (if z = R.fst g then f (R.fst g) else 0) + if z = R.snd g then f (R.snd g) else 0 := by
    intro w
    unfold Row.tch
    by_cases h1 : w = R.fst g
    · subst h1; simp [hg]
    · by_cases h2 : w = R.snd g
      · subst h2; simp [hg, Ne.symm hg]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Hits of `π ∘ (x w)` that avoid `x` and `w` are hits of `π`. -/
theorem hits_swap_sub {A : Finset ι} {π : Equiv.Perm α} {x w : α} {g : ι}
    (hg : g ∈ R.hits A (π * Equiv.swap x w)) (h1 : ¬ R.tch g x) (h2 : ¬ R.tch g w) :
    g ∈ R.hits A π := by
  rw [mem_hits] at hg ⊢
  simp only [Row.tch, not_or] at h1 h2
  refine ⟨hg.1, ?_⟩
  have := hg.2
  simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1.1 h2.1,
    Equiv.swap_apply_of_ne_of_ne h1.2 h2.2] using this

/-- On tests avoiding `x` and `w`, `π` and `π ∘ (x w)` have the same hits. -/
theorem hits_omit_swap {A : Finset ι} {X : Finset α} (π : Equiv.Perm α) {x w : α}
    (hx : x ∈ X) (hw : w ∈ X) :
    R.hits (R.omit X A) (π * Equiv.swap x w) = R.hits (R.omit X A) π := by
  ext g
  rw [mem_hits, mem_hits]
  refine and_congr_right fun hg => ?_
  obtain ⟨_, h1, h2⟩ := mem_omit.mp hg
  have e1 : R.fst g ≠ x := fun h => h1 (h ▸ hx)
  have e2 : R.fst g ≠ w := fun h => h1 (h ▸ hw)
  have e3 : R.snd g ≠ x := fun h => h2 (h ▸ hx)
  have e4 : R.snd g ≠ w := fun h => h2 (h ▸ hw)
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e1 e2,
    Equiv.swap_apply_of_ne_of_ne e3 e4]

/-- The number of names whose slot lies in a given class is at most `a`. -/
theorem Ok.names_le [Fintype α] {a : ℕ} {Δ : ℝ} {h : ι → ℝ} (H : R.Ok a Δ h) (π : Equiv.Perm α)
    (c : κ) : ((Finset.univ.filter fun w => R.cls (π w) = c).card : ℝ) ≤ a := by
  have h1 : (Finset.univ.filter fun w => R.cls (π w) = c).card
      = (Finset.univ.filter fun s => R.cls s = c).card :=
    Finset.card_bij (fun w _ => π w) (fun w hw => by simpa using hw)
      (fun _ _ _ _ h => π.injective h) (fun s hs => ⟨π⁻¹ s, by simpa using hs, by simp⟩)
  rw [h1]; exact_mod_cast H.size c

theorem Ok.deg_sub [Fintype α] {a : ℕ} {Δ : ℝ} {h : ι → ℝ} (H : R.Ok a Δ h) (h0 : ∀ g, 0 ≤ h g)
    {A : Finset ι} (hA : A ⊆ R.act) (x : α) : ∑ g ∈ A, (if R.tch g x then h g else 0) ≤ Δ := by
  rw [← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => h0 g) (H.deg x)
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hA hg.1, hg.2⟩

theorem Ok.delta_nonneg [Fintype α] [Nonempty α] {a : ℕ} {Δ : ℝ} {h : ι → ℝ} (H : R.Ok a Δ h)
    (h0 : ∀ g, 0 ≤ h g) : 0 ≤ Δ :=
  (Finset.sum_nonneg fun g _ => h0 g).trans (H.deg (Classical.arbitrary α))

end Row

/-- **One pin** (the exchange behind (155)). Compare permutations compatible with `P` and those
that also have `x` in the slot `s`. Swapping `x` with a random unpinned name creates, for each fixed
permutation, new hits of total weight at most `2 a Δ` in the sum over the choices: hits of `x`
(first case), and hits of the displaced name in the class of `s` (second case). -/
theorem one_pin [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}
    (HR : R.Ok a Δ h) (HK : MixedHyp K h C) {A : Finset ι} (hA : A ⊆ R.act)
    {P : Finset (α × α)} (hP : Compat P) {x s : α} (hx : x ∉ pnames P) (hs : s ∉ pslots P) :
    pavg (insert (x, s) P) (fun π => K (R.hits (R.omit (insert x (pnames P)) A) π))
        * (1 - 2 * a * Δ / ((Fintype.card α : ℝ) - P.card))
      ≤ pavg P (fun π => K (R.hits (R.omit (pnames P) A) π)) := by
  have hm := room_pos hP hx
  have hcard := card_compl_pnames hP
  set m : ℝ := (Fintype.card α : ℝ) - P.card
  have : Nonempty α := ⟨x⟩
  have hΔ := HR.delta_nonneg HK.h0
  rw [pavg_swap hP hx hs, le_div_iff₀ hm, ← pavg_sum, mul_assoc,
    mul_comm (pavg _ _), ← pavg_const_mul]
  refine pavg_mono fun π hπ => ?_
  have hπs : π x = s := mem_pinned.mp hπ (x, s) (Finset.mem_insert_self _ _)
  set S := R.hits (R.omit (insert x (pnames P)) A) π
  -- the new hits for the choice `w`
  let N : α → Finset ι := fun w => A.filter fun g =>
    (R.tch g x ∧ R.cls (π w) = R.cls (π (R.oth g x))) ∨
    (R.tch g w ∧ R.cls (π (R.oth g w)) = R.cls s)
  have hpt : ∀ w ∈ Finset.univ \ pnames P,
      K S * (1 - ∑ g ∈ N w, h g) ≤ K (R.hits (R.omit (pnames P) A) (π * Equiv.swap x w)) := by
    intro w _
    refine (HK.lower_union S (N w)).trans (HK.anti_sub ?_)
    intro g hg
    have hgo := Row.mem_omit.mp (Row.hits_sub _ _ hg)
    by_cases htx : R.tch g x
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgo.1, Or.inl ⟨htx, ?_⟩⟩)
      have h1 := (Row.hit_iff_oth htx _).mp (Row.mem_hits.mp hg).2
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
      by_cases hw : R.oth g x = w
      · rw [hw]
      · rwa [Equiv.swap_apply_of_ne_of_ne (Row.oth_ne (HR.ne g (hA hgo.1)) htx) hw] at h1
    · by_cases htw : R.tch g w
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgo.1, Or.inr ⟨htw, ?_⟩⟩)
        have h1 := (Row.hit_iff_oth htw _).mp (Row.mem_hits.mp hg).2
        have h2 : R.oth g w ≠ x := fun h => htx (h ▸ R.tch_oth g w)
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at h1
        rw [Equiv.swap_apply_of_ne_of_ne h2 (Row.oth_ne (HR.ne g (hA hgo.1)) htw), hπs] at h1
        exact h1.symm
      · refine Finset.mem_union_left _ ?_
        have h1 := Row.mem_hits.mp (Row.hits_swap_sub hg htx htw)
        refine Row.mem_hits.mpr ⟨Row.mem_omit.mpr ⟨hgo.1, ?_, ?_⟩, h1.2⟩
        · rw [Finset.mem_insert, not_or]; exact ⟨fun h => htx (Or.inl h), hgo.2.1⟩
        · rw [Finset.mem_insert, not_or]; exact ⟨fun h => htx (Or.inr h), hgo.2.2⟩
  have hcount : ∑ w, ∑ g ∈ N w, h g ≤ 2 * a * Δ := by
    have hsplit : ∀ w, ∑ g ∈ N w, h g
        ≤ ∑ g ∈ A, (if R.tch g x then h g else 0)
              * (if R.cls (π w) = R.cls (π (R.oth g x)) then 1 else 0)
          + ∑ g ∈ A, h g * (if R.tch g w then
              (if R.cls (π (R.oth g w)) = R.cls s then 1 else 0) else 0) := by
      intro w
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g _ => ?_
      have := HK.h0 g
      by_cases h1 : R.tch g x <;> by_cases h2 : R.cls (π w) = R.cls (π (R.oth g x)) <;>
        by_cases h3 : R.tch g w <;> by_cases h4 : R.cls (π (R.oth g w)) = R.cls s <;>
        simp only [h1, h2, h3, h4, ite_true, ite_false, or_true, or_false,
          and_true, and_false, mul_one, mul_zero, add_zero, zero_add] <;> linarith
    refine (Finset.sum_le_sum fun w _ => hsplit w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm (t := A), Finset.sum_comm (t := A)]
    have hI : ∑ g ∈ A, ∑ w, (if R.tch g x then h g else 0)
        * (if R.cls (π w) = R.cls (π (R.oth g x)) then (1 : ℝ) else 0) ≤ a * Δ := by
      calc _ ≤ ∑ g ∈ A, (if R.tch g x then h g else 0) * (a : ℝ) := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [← Finset.mul_sum, Finset.sum_boole]
            exact mul_le_mul_of_nonneg_left (HR.names_le π _) (by split_ifs; exacts [HK.h0 g, le_rfl])
        _ ≤ a * Δ := by
            rw [← Finset.sum_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (HR.deg_sub HK.h0 hA x) (Nat.cast_nonneg _)
    have hII : ∑ g ∈ A, ∑ w, h g * (if R.tch g w then
        (if R.cls (π (R.oth g w)) = R.cls s then (1 : ℝ) else 0) else 0) ≤ a * Δ := by
      have e1 : ∀ g ∈ A, ∑ w, h g * (if R.tch g w then
          (if R.cls (π (R.oth g w)) = R.cls s then (1 : ℝ) else 0) else 0)
          = ∑ z, (if R.cls (π z) = R.cls s then 1 else 0) * (if R.tch g z then h g else 0) := by
        intro g hg
        rw [← Finset.mul_sum, Row.sum_tch_oth (HR.ne g (hA hg))
          (fun z => if R.cls (π z) = R.cls s then (1 : ℝ) else 0), Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      calc _ ≤ ∑ z, (if R.cls (π z) = R.cls s then (1 : ℝ) else 0) * Δ := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (HR.deg_sub HK.h0 hA z) (by split_ifs <;> norm_num)
        _ ≤ a * Δ := by
            rw [← Finset.sum_mul, Finset.sum_boole]
            exact mul_le_mul_of_nonneg_right (HR.names_le π _) hΔ
    linarith
  calc (1 - 2 * a * Δ / m) * m * K S = K S * (m - 2 * a * Δ) := by field_simp
    _ ≤ K S * (m - ∑ w ∈ Finset.univ \ pnames P, ∑ g ∈ N w, h g) := by
        refine mul_le_mul_of_nonneg_left ?_ (HK.pos _).le
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ \ pnames P))
          (fun w _ _ => Finset.sum_nonneg fun g (_ : g ∈ N w) => HK.h0 g)
        linarith
    _ = ∑ w ∈ Finset.univ \ pnames P, K S * (1 - ∑ g ∈ N w, h g) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hcard]
    _ ≤ _ := Finset.sum_le_sum hpt

/-- **Lemma 14.1(1), product form.** Removing `r = |P|` compatible pins one at a time. The factor is
`1 - 2 r a Δ / (v - r)`, which is better than the printed `1 - r²/v - 10 r a Δ / (v - 2r - 1)`. -/
theorem pin_bound [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}
    (HR : R.Ok a Δ h) (HK : MixedHyp K h C) {A : Finset ι} (hA : A ⊆ R.act)
    (P : Finset (α × α)) (hP : Compat P) (hr : (P.card : ℝ) < Fintype.card α)
    (hsm : 2 * P.card * a * Δ ≤ (Fintype.card α : ℝ) - P.card) :
    pavg P (fun π => K (R.hits (R.omit (pnames P) A) π))
        * (1 - 2 * P.card * a * Δ / ((Fintype.card α : ℝ) - P.card))
      ≤ pavg ∅ (fun π => K (R.hits A π)) := by
  have hv : 0 < Fintype.card α := by
    have : (0 : ℝ) < Fintype.card α := lt_of_le_of_lt (Nat.cast_nonneg _) hr
    exact_mod_cast this
  have : Nonempty α := Fintype.card_pos_iff.mp hv
  have hΔ := HR.delta_nonneg HK.h0
  have haΔ : 0 ≤ (a : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ
  induction P using Finset.induction_on with
  | empty => simp [pnames, Row.omit_empty]
  | insert c P hc ih =>
    obtain ⟨x, s⟩ := c
    have hP' : Compat P := ⟨hP.1.mono (by simp), hP.2.mono (by simp)⟩
    have hx : x ∉ pnames P := by
      intro h
      obtain ⟨d, hd, h⟩ := Finset.mem_image.mp h
      have := hP.1 (by simp [hd] : d ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α)))
        (by simp : (x, s) ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α))) h
      exact hc (this ▸ hd)
    have hs : s ∉ pslots P := by
      intro h
      obtain ⟨d, hd, h⟩ := Finset.mem_image.mp h
      have := hP.2 (by simp [hd] : d ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α)))
        (by simp : (x, s) ∈ ((insert (x, s) P : Finset (α × α)) : Set (α × α))) h
      exact hc (this ▸ hd)
    rw [Finset.card_insert_of_notMem hc] at hr hsm ⊢
    push_cast at hr hsm ⊢
    set r : ℝ := (P.card : ℝ)
    set v : ℝ := (Fintype.card α : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hvr : 0 < v - (r + 1) := by linarith
    have hvr' : 0 < v - r := by linarith
    have ih' := ih hP' (by linarith) (by nlinarith)
    have h1 := one_pin HR HK hA hP' hx hs
    rw [← pnames_insert P x s] at h1
    set X := pavg (insert (x, s) P) (fun π => K (R.hits (R.omit (pnames (insert (x, s) P)) A) π))
    have hX : 0 ≤ X := pavg_nonneg fun _ _ => (HK.pos _).le
    set ε : ℝ := a * Δ / (v - (r + 1))
    have hε : 0 ≤ ε := div_nonneg haΔ hvr.le
    have e1 : 2 * a * Δ / (v - r) ≤ 2 * ε := by
      rw [show 2 * (a : ℝ) * Δ / (v - r) = 2 * (a * Δ / (v - r)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left haΔ hvr (by linarith)) (by norm_num)
    have e2 : 2 * r * a * Δ / (v - r) ≤ 2 * r * ε := by
      rw [show 2 * r * a * Δ / (v - r) = 2 * r * (a * Δ / (v - r)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left haΔ hvr (by linarith))
        (by linarith)
    have e3 : 2 * (r + 1) * a * Δ / (v - (r + 1)) = 2 * (r + 1) * ε := by ring
    have e4 : 2 * (r + 1) * ε ≤ 1 := by
      rw [← e3, div_le_one hvr]; exact hsm
    rw [e3]
    have f1 : 0 ≤ 1 - 2 * r * a * Δ / (v - r) := by nlinarith
    calc X * (1 - 2 * (r + 1) * ε)
        ≤ X * ((1 - 2 * ε) * (1 - 2 * r * ε)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hr0 (mul_nonneg hε hε)]) hX
      _ ≤ X * ((1 - 2 * a * Δ / (v - r)) * (1 - 2 * r * a * Δ / (v - r))) := by
          refine mul_le_mul_of_nonneg_left ?_ hX
          exact mul_le_mul (by linarith) (by linarith) (by nlinarith) (by nlinarith)
      _ = X * (1 - 2 * a * Δ / (v - r)) * (1 - 2 * r * a * Δ / (v - r)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h1 f1).trans ih'

/-- **Lemma 14.1(1) as printed**, (155), with `r² / v` and the constant `10`. -/
theorem pin_bound_printed [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C : ℝ} {h : ι → ℝ}
    {K : Finset ι → ℝ} (HR : R.Ok a Δ h) (HK : MixedHyp K h C) {A : Finset ι} (hA : A ⊆ R.act)
    (P : Finset (α × α)) (hP : Compat P)
    (hr : 2 * (P.card : ℝ) + 1 < Fintype.card α)
    (hsm : 0 < 1 - (P.card : ℝ) ^ 2 / Fintype.card α
      - 10 * P.card * a * Δ / ((Fintype.card α : ℝ) - 2 * P.card - 1)) :
    pavg P (fun π => K (R.hits (R.omit (pnames P) A) π))
      ≤ (1 - (P.card : ℝ) ^ 2 / Fintype.card α
          - 10 * P.card * a * Δ / ((Fintype.card α : ℝ) - 2 * P.card - 1))⁻¹
        * pavg ∅ (fun π => K (R.hits A π)) := by
  have hr0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hv : 0 < Fintype.card α := by
    have : (0 : ℝ) < Fintype.card α := by linarith
    exact_mod_cast this
  have : Nonempty α := Fintype.card_pos_iff.mp hv
  have hΔ := HR.delta_nonneg HK.h0
  set r : ℝ := (P.card : ℝ)
  set v : ℝ := (Fintype.card α : ℝ)
  have hra : 0 ≤ r * a * Δ := mul_nonneg (mul_nonneg hr0 (Nat.cast_nonneg _)) hΔ
  have h1 : 0 < v - 2 * r - 1 := by linarith
  have h2 : 0 < v - r := by linarith
  have h3 : 2 * r * a * Δ / (v - r) ≤ 10 * r * a * Δ / (v - 2 * r - 1) :=
    div_le_div₀ (by nlinarith) (by nlinarith) h1 (by linarith)
  have h4 : 0 ≤ r ^ 2 / v := by positivity
  have h5 : 2 * r * a * Δ / (v - r) ≤ 1 := by linarith
  have h6 := pin_bound HR HK hA P hP (by linarith) ((div_le_one h2).mp h5)
  have hX : 0 ≤ pavg P (fun π => K (R.hits (R.omit (pnames P) A) π)) :=
    pavg_nonneg fun _ _ => (HK.pos _).le
  rw [← div_eq_inv_mul, le_div_iff₀ hsm]
  exact (mul_le_mul_of_nonneg_left (by linarith) hX).trans h6

/-! ### Part 4: Averages with omitted tests and prescribed coincidences -/

/-- Averages over permutations with at most four pins, all tests of the pinned names omitted, are
at most `Q`. -/
def PinQ [Fintype α] (R : Row ι α κ) (K : Finset ι → ℝ) (A : Finset ι) (Q : ℝ) : Prop :=
  ∀ P : Finset (α × α), Compat P → P.card ≤ 4 →
    pavg P (fun π => K (R.hits (R.omit (pnames P) A) π)) ≤ Q

section PinAverages

variable [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C Q : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}
  {A : Finset ι}

theorem PinQ.nonneg (hQ : PinQ R K A Q) (HK : MixedHyp K h C) : 0 ≤ Q :=
  (pavg_nonneg fun _ _ => (HK.pos _).le).trans (hQ ∅ compat_empty (by simp))

theorem sum_unpinned_const {P : Finset (α × α)} (hP : Compat P) (c : ℝ) :
    ∑ _s ∈ Finset.univ \ pslots P, c = ((Fintype.card α : ℝ) - P.card) * c := by
  rw [Finset.sum_const, nsmul_eq_mul, card_compl_pslots hP]

/-- Further names may be omitted without pinning them. -/
theorem omit_avg_le (hQ : PinQ R K A Q) (N : ℕ) :
    ∀ (P : Finset (α × α)) (Y : Finset α), Compat P → pnames P ⊆ Y → Y.card ≤ 4 →
      (Y \ pnames P).card = N → pavg P (fun π => K (R.hits (R.omit Y A) π)) ≤ Q := by
  induction N with
  | zero =>
    intro P Y hP hPY hY h0
    have h1 : Y = pnames P :=
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)).antisymm hPY
    subst h1
    refine hQ P hP ?_
    rwa [show (pnames P).card = P.card from Finset.card_image_of_injOn hP.1] at hY
  | succ N ih =>
    intro P Y hP hPY hY hN
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Y \ pnames P).card)
    obtain ⟨hxY, hxP⟩ := Finset.mem_sdiff.mp hx
    rw [pavg_split hP hxP, div_le_iff₀ (room_pos hP hxP), mul_comm Q, ← sum_unpinned_const hP]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' := (Finset.mem_sdiff.mp hs).2
    refine ih _ Y (compat_insert hP hxP hs') ?_ hY ?_
    · rw [pnames_insert]; exact Finset.insert_subset hxY hPY
    · rw [pnames_insert, Finset.sdiff_insert, Finset.card_erase_of_mem hx, hN]; rfl

/-- The slot of an unpinned name lies in a given class with probability at most `a / (v - |P|)`,
also after weighting with `K`. -/
theorem class_avg_le (HR : R.Ok a Δ h) (HK : MixedHyp K h C) (hQ : PinQ R K A Q)
    {P : Finset (α × α)} {Y : Finset α} (hP : Compat P) (hPY : pnames P ⊆ Y) (hY : Y.card ≤ 4)
    {z : α} (hz : z ∉ pnames P) (hzY : z ∈ Y) (c : κ) :
    pavg P (fun π => K (R.hits (R.omit Y A) π) * (if R.cls (π z) = c then 1 else 0))
      ≤ a / ((Fintype.card α : ℝ) - P.card) * Q := by
  have hm := room_pos hP hz
  have hQ0 := hQ.nonneg HK
  rw [pavg_split hP hz, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hm.le
  calc _ ≤ ∑ s ∈ Finset.univ \ pslots P, (if R.cls s = c then (1 : ℝ) else 0) * Q := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs' := (Finset.mem_sdiff.mp hs).2
        have e1 : pavg (insert (z, s) P) (fun π => K (R.hits (R.omit Y A) π)
            * (if R.cls (π z) = c then 1 else 0))
            = pavg (insert (z, s) P) (fun π => (if R.cls s = c then (1 : ℝ) else 0)
              * K (R.hits (R.omit Y A) π)) := by
          refine pavg_congr fun π hπ => ?_
          rw [show π z = s from mem_pinned.mp hπ (z, s) (Finset.mem_insert_self _ _), mul_comm]
        rw [e1, pavg_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
        refine omit_avg_le hQ _ _ Y (compat_insert hP hz hs') ?_ hY rfl
        rw [pnames_insert]; exact Finset.insert_subset hzY hPY
    _ ≤ ∑ s, (if R.cls s = c then (1 : ℝ) else 0) * Q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun s _ _ => mul_nonneg (by split_ifs <;> norm_num) hQ0
    _ ≤ a * Q := by
        rw [← Finset.sum_mul, Finset.sum_boole]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast HR.size c) hQ0

/-- Two names share a class with probability at most `a / (v - |P| - 1)`, also after weighting. -/
theorem pair_avg_le (HR : R.Ok a Δ h) (HK : MixedHyp K h C) (hQ : PinQ R K A Q)
    {P : Finset (α × α)} {Y : Finset α} (hP : Compat P) (hPY : pnames P ⊆ Y) (hY : Y.card ≤ 4)
    {w z : α} (hw : w ∉ pnames P) (hwz : w ≠ z) (hwY : w ∈ Y) (hzY : z ∈ Y)
    (hm : 0 < (Fintype.card α : ℝ) - P.card - 1) :
    pavg P (fun π => K (R.hits (R.omit Y A) π)
        * (if R.cls (π w) = R.cls (π z) then 1 else 0))
      ≤ a / ((Fintype.card α : ℝ) - P.card - 1) * Q := by
  have hQ0 := hQ.nonneg HK
  by_cases hz : z ∈ pnames P
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    have e1 : pavg P (fun π => K (R.hits (R.omit Y A) π)
        * (if R.cls (π w) = R.cls (π c.1) then 1 else 0))
        = pavg P (fun π => K (R.hits (R.omit Y A) π)
          * (if R.cls (π w) = R.cls c.2 then 1 else 0)) :=
      pavg_congr fun π hπ => by rw [mem_pinned.mp hπ c hc]
    rw [e1]
    refine (class_avg_le HR HK hQ hP hPY hY hw hwY _).trans (mul_le_mul_of_nonneg_right ?_ hQ0)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm (by linarith)
  · rw [pavg_split hP hz, div_le_iff₀ (room_pos hP hz), mul_comm (_ * Q),
      ← sum_unpinned_const hP]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' := (Finset.mem_sdiff.mp hs).2
    have e1 : pavg (insert (z, s) P) (fun π => K (R.hits (R.omit Y A) π)
        * (if R.cls (π w) = R.cls (π z) then 1 else 0))
        = pavg (insert (z, s) P) (fun π => K (R.hits (R.omit Y A) π)
          * (if R.cls (π w) = R.cls s then 1 else 0)) :=
      pavg_congr fun π hπ => by
        rw [show π z = s from mem_pinned.mp hπ (z, s) (Finset.mem_insert_self _ _)]
    rw [e1]
    have hw' : w ∉ pnames (insert (z, s) P) := by
      rw [pnames_insert, Finset.mem_insert, not_or]; exact ⟨hwz, hw⟩
    have h1 := class_avg_le HR HK hQ (compat_insert hP hz hs')
      (by rw [pnames_insert]; exact Finset.insert_subset hzY hPY) hY hw' hwY (R.cls s)
    rw [card_insert_pin hz] at h1
    push_cast at h1
    rwa [← sub_sub] at h1

end PinAverages

/-! ### Part 5: The one-replacement bound -/

/-- The decrement of `e` at the hits of `π`. -/
noncomputable def decr (R : Row ι α κ) (K : Finset ι → ℝ) (A : Finset ι) (e : ι)
    (π : Equiv.Perm α) : ℝ := K (R.hits A π) - K (insert e (R.hits A π))

/-- Pointwise comparison of the decrements at `π` and at `π ∘ (x w)` with the common background. -/
theorem decr_swap_le {R : Row ι α κ} {C : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}
    (HK : MixedHyp K h C) {A : Finset ι} {e : ι} (he : e ∉ A) (π : Equiv.Perm α) (x w : α) :
    |decr R K A e π - decr R K A e (π * Equiv.swap x w)|
      ≤ C * h e * ∑ g ∈ A, h g * (K (R.hits (R.omit {x, w} A) π)
          * ((if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π then 1 else 0)
            + if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w) then 1 else 0)) := by
  set S₀ := R.hits (R.omit {x, w} A) π
  have hS₀ : R.hits (R.omit {x, w} A) (π * Equiv.swap x w) = S₀ :=
    Row.hits_omit_swap π (by simp) (by simp)
  have key : ∀ σ : Equiv.Perm α, R.hits (R.omit {x, w} A) σ = S₀ →
      |decr R K A e σ - (K S₀ - K (insert e S₀))|
        ≤ C * h e * K S₀ * ∑ g ∈ A,
            h g * (if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A σ then 1 else 0) := by
    intro σ hσ
    set T := A.filter fun g => (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A σ
    have hU : R.hits A σ = S₀ ∪ T := by
      rw [← hσ]
      ext g
      simp only [Finset.mem_union, Row.mem_hits, Row.mem_omit, T, Finset.mem_filter, Row.tch,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hT : e ∉ T := fun h => he (Finset.mem_filter.mp h).1
    have h1 := HK.mixed_union S₀ T hT
    have h2 : ∑ g ∈ T, h g
        = ∑ g ∈ A, h g * (if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A σ then 1 else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun g _ => by rw [mul_ite, mul_one, mul_zero]
    have h3 : decr R K A e σ = K (S₀ ∪ T) - K (insert e (S₀ ∪ T)) := by unfold decr; rw [hU]
    rw [h3, ← h2]; exact h1
  have h1 := key π rfl
  have h2 := key _ hS₀
  have h3 := abs_sub_le (decr R K A e π) (K S₀ - K (insert e S₀))
    (decr R K A e (π * Equiv.swap x w))
  rw [abs_sub_comm (K S₀ - K (insert e S₀))] at h3
  refine (h3.trans (add_le_add h1 h2)).trans (le_of_eq ?_)
  rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by ring

/-- **Pinning one name changes the mean decrement little.** `X = names P` has at most one element,
`x` is a new name, and no test of `A` joins `x` to a pinned name. -/
theorem decr_pin [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C Q : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}
    (HR : R.Ok a Δ h) (HK : MixedHyp K h C) {A : Finset ι} (hA : A ⊆ R.act) (hQ : PinQ R K A Q)
    (ha : 1 ≤ a) {e : ι} (he : e ∉ A) {P : Finset (α × α)} (hP : Compat P) (hP1 : P.card ≤ 1)
    {x s : α} (hx : x ∉ pnames P) (hs : s ∉ pslots P)
    (hjoin : ∀ g ∈ A, R.tch g x → R.oth g x ∉ pnames P)
    (hm : 0 < (Fintype.card α : ℝ) - P.card - 2) :
    |pavg (insert (x, s) P) (decr R K A e) - pavg P (decr R K A e)|
      ≤ 6 * C * h e * (a * Δ / ((Fintype.card α : ℝ) - P.card - 2)) * Q := by
  have hQ0 := hQ.nonneg HK
  have : Nonempty α := ⟨x⟩
  have hΔ := HR.delta_nonneg HK.h0
  have hCe : 0 ≤ C * h e := mul_nonneg HK.hC (HK.h0 e)
  have hcardP := card_compl_pnames hP
  have hP' := compat_insert hP hx hs
  have hcP' : ((insert (x, s) P).card : ℝ) = P.card + 1 := by
    rw [card_insert_pin hx]; push_cast; ring
  have hnP' : pnames (insert (x, s) P) = insert x (pnames P) := pnames_insert P x s
  have hXc : (pnames P).card = P.card := Finset.card_image_of_injOn hP.1
  set X := pnames P
  set P' := insert (x, s) P
  set m : ℝ := (Fintype.card α : ℝ) - P.card
  have hm0 : 0 < m := by linarith
  set β : ℝ := a / (m - 2)
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hm.le
  have hx' : ∀ π ∈ pinned P', π x = s := fun π hπ =>
    mem_pinned.mp hπ (x, s) (Finset.mem_insert_self _ _)
  -- the four families of coincidences
  let B : α → ι → ℝ := fun w g =>
    (if R.tch g x then h g * (2 * β) + (if R.oth g x = w then h g else 0) else 0)
      + (if R.tch g w then h g * (2 * β) + (if R.oth g w ∈ X then h g else 0) else 0)
  have hB1 : ∀ w ∈ Finset.univ \ X, w ≠ x → ∀ g ∈ A,
      pavg P' (fun π => h g * (K (R.hits (R.omit {x, w} A) π)
          * ((if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π then 1 else 0)
            + if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w) then 1 else 0)))
        ≤ B w g * Q := by
    intro w hw hwx g hg
    have hwX := (Finset.mem_sdiff.mp hw).2
    have hhg := HK.h0 g
    have hgne := HR.ne g (hA hg)
    -- general reduction to the lemmas of Part 4
    have hroom : (Fintype.card α : ℝ) - (P'.card : ℝ) - 1 = m - 2 := by rw [hcP']; ring
    have hroom1 : (Fintype.card α : ℝ) - (P'.card : ℝ) = m - 1 := by rw [hcP']; ring
    have hwP' : w ∉ pnames P' := by
      rw [hnP', Finset.mem_insert, not_or]; exact ⟨hwx, hwX⟩
    have hYcard : ∀ z : α, (insert x (insert w (insert z X))).card ≤ 4 := by
      intro z
      have h1 := Finset.card_insert_le x (insert w (insert z X))
      have h2 := Finset.card_insert_le w (insert z X)
      have h3 := Finset.card_insert_le z X
      omega
    have hYsub : ∀ z : α, pnames P' ⊆ insert x (insert w (insert z X)) := by
      intro z; rw [hnP']; intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · simp [hy]
    have hKY : ∀ (z : α) (π : Equiv.Perm α), K (R.hits (R.omit {x, w} A) π)
        ≤ K (R.hits (R.omit (insert x (insert w (insert z X))) A) π) := by
      intro z π
      refine HK.anti_sub (Row.hits_mono (Row.omit_anti ?_ A) π)
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · rw [Finset.mem_singleton.mp hy]; simp
    have hE0 : ∀ z : α, pavg P' (fun π =>
        K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)) ≤ Q := fun z =>
      omit_avg_le hQ _ P' _ hP' (hYsub z) (hYcard z) rfl
    have hE1 : ∀ z : α, z ∉ X → z ≠ x → ∀ c : κ, pavg P' (fun π =>
        K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
          * (if R.cls (π z) = c then 1 else 0)) ≤ β * Q := by
      intro z hz hzx c
      have h1 := class_avg_le HR HK hQ hP' (hYsub z) (hYcard z)
        (z := z) (by rw [hnP', Finset.mem_insert, not_or]; exact ⟨hzx, hz⟩) (by simp) c
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hQ0)
      rw [hroom1]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm (by linarith)
    have hE2 : ∀ z : α, w ≠ z → pavg P' (fun π =>
        K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
          * (if R.cls (π w) = R.cls (π z) then 1 else 0)) ≤ β * Q := by
      intro z hwz
      have h1 := pair_avg_le HR HK hQ hP' (hYsub z) (hYcard z) hwP' hwz (by simp) (by simp)
        (by rw [hroom]; exact hm)
      rwa [hroom] at h1
    have hKn : ∀ (Y : Finset α) (π : Equiv.Perm α), 0 ≤ K (R.hits (R.omit Y A) π) :=
      fun Y π => (HK.pos _).le
    rw [pavg_const_mul]
    by_cases htx : R.tch g x
    · -- a pair at `x`
      have hz1 := hjoin g hg htx
      have hz2 := Row.oth_ne hgne htx
      set z := R.oth g x
      have h1 : pavg P' (fun π => K (R.hits (R.omit {x, w} A) π)
          * ((if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π then 1 else 0)
            + if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w) then 1 else 0))
          ≤ (2 * β + if z = w then 1 else 0) * Q := by
        have hpt : ∀ π ∈ pinned P', K (R.hits (R.omit {x, w} A) π)
            * ((if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π then 1 else 0)
              + if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w) then 1 else 0)
            ≤ K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
                * (if R.cls (π z) = R.cls s then 1 else 0)
              + (if z = w then K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
                else K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
                  * (if R.cls (π w) = R.cls (π z) then 1 else 0)) := by
          intro π hπ
          rw [mul_add]
          refine add_le_add ?_ ?_
          · refine mul_le_mul (hKY z π) ?_ (by split_ifs <;> norm_num) (hKn _ π)
            by_cases hhit : (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π
            · have := (Row.hit_iff_oth htx π).mp (Row.mem_hits.mp hhit.2).2
              rw [hx' π hπ] at this
              rw [ite_eq_left hhit, ite_eq_left this.symm]
            · rw [ite_eq_right hhit]; split_ifs <;> norm_num
          · by_cases hzw : z = w
            · rw [ite_eq_left hzw]
              refine (mul_le_of_le_one_right (hKn _ π) (by split_ifs <;> norm_num)).trans (hKY z π)
            · rw [ite_eq_right hzw]
              refine mul_le_mul (hKY z π) ?_ (by split_ifs <;> norm_num) (hKn _ π)
              by_cases hhit : (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w)
              · have := (Row.hit_iff_oth htx _).mp (Row.mem_hits.mp hhit.2).2
                simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
                rw [Equiv.swap_apply_of_ne_of_ne hz2 hzw] at this
                rw [ite_eq_left hhit, ite_eq_left this]
              · rw [ite_eq_right hhit]; split_ifs <;> norm_num
        refine (pavg_mono hpt).trans ?_
        rw [pavg_add]
        have h2 := hE1 z hz1 hz2 (R.cls s)
        by_cases hzw : z = w
        · simp only [hzw, ite_true] at h2 ⊢
          have h3 := hE0 w
          nlinarith [mul_nonneg hβ hQ0]
        · simp only [hzw, ite_false, add_zero]
          have h3 := hE2 z (Ne.symm hzw)
          linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hhg
      refine h2.trans ?_
      have h3 : h g * (2 * β + if z = w then 1 else 0) ≤ B w g := by
        have e1 : (0 : ℝ) ≤ (if R.tch g w then
            h g * (2 * β) + (if R.oth g w ∈ X then h g else 0) else 0) := by
          split_ifs <;> nlinarith [mul_nonneg hhg hβ]
        have e2 : B w g = (h g * (2 * β) + (if z = w then h g else 0))
            + (if R.tch g w then
              h g * (2 * β) + (if R.oth g w ∈ X then h g else 0) else 0) := by
          simp only [B, htx, ite_true]; rfl
        rw [e2, mul_add, mul_ite, mul_one, mul_zero]
        linarith
      calc _ = h g * (2 * β + if z = w then 1 else 0) * Q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 hQ0
    · by_cases htw : R.tch g w
      · -- a pair at the displaced name `w`, not at `x`
        have hz2 := Row.oth_ne hgne htw
        have hzx : R.oth g w ≠ x := fun h' => htx (h' ▸ R.tch_oth g w)
        set z := R.oth g w
        have h1 : pavg P' (fun π => K (R.hits (R.omit {x, w} A) π)
            * ((if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π then 1 else 0)
              + if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w) then 1 else 0))
            ≤ (2 * β + if z ∈ X then 1 else 0) * Q := by
          have hpt : ∀ π ∈ pinned P', K (R.hits (R.omit {x, w} A) π)
              * ((if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π then 1 else 0)
                + if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w) then 1 else 0)
              ≤ K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
                  * (if R.cls (π w) = R.cls (π z) then 1 else 0)
                + (if z ∈ X then K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
                  else K (R.hits (R.omit (insert x (insert w (insert z X))) A) π)
                    * (if R.cls (π z) = R.cls s then 1 else 0)) := by
            intro π hπ
            rw [mul_add]
            refine add_le_add ?_ ?_
            · refine mul_le_mul (hKY z π) ?_ (by split_ifs <;> norm_num) (hKn _ π)
              by_cases hhit : (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π
              · have := (Row.hit_iff_oth htw π).mp (Row.mem_hits.mp hhit.2).2
                rw [ite_eq_left hhit, ite_eq_left this]
              · rw [ite_eq_right hhit]; split_ifs <;> norm_num
            · by_cases hzX : z ∈ X
              · rw [ite_eq_left hzX]
                refine (mul_le_of_le_one_right (hKn _ π) (by split_ifs <;> norm_num)).trans
                  (hKY z π)
              · rw [ite_eq_right hzX]
                refine mul_le_mul (hKY z π) ?_ (by split_ifs <;> norm_num) (hKn _ π)
                by_cases hhit : (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w)
                · have := (Row.hit_iff_oth htw _).mp (Row.mem_hits.mp hhit.2).2
                  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
                  rw [Equiv.swap_apply_of_ne_of_ne hzx hz2, hx' π hπ] at this
                  rw [ite_eq_left hhit, ite_eq_left this.symm]
                · rw [ite_eq_right hhit]; split_ifs <;> norm_num
          refine (pavg_mono hpt).trans ?_
          rw [pavg_add]
          have h2 := hE2 z (Ne.symm hz2)
          by_cases hzX : z ∈ X
          · simp only [hzX, ite_true]
            have h3 := hE0 z
            nlinarith [mul_nonneg hβ hQ0]
          · simp only [hzX, ite_false, add_zero]
            have h3 := hE1 z hzX hzx (R.cls s)
            linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hhg
        refine h2.trans (le_of_eq ?_)
        have e2 : B w g = h g * (2 * β) + (if z ∈ X then h g else 0) := by
          simp only [B, htx, htw, ite_true, ite_false, zero_add]; rfl
        rw [e2]; split_ifs <;> ring
      · have e1 : pavg P' (fun π => K (R.hits (R.omit {x, w} A) π)
            * ((if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A π then 1 else 0)
              + if (R.tch g x ∨ R.tch g w) ∧ g ∈ R.hits A (π * Equiv.swap x w) then 1 else 0))
            = 0 :=
          (pavg_congr (g := fun _ => 0) fun π _ => by simp [htx, htw]).trans (pavg_const hP' 0)
        rw [e1]
        simp [B, htx, htw]
  -- sum over the displaced names
  have hsumB : ∑ w ∈ Finset.univ \ X, ∑ g ∈ A, B w g ≤ m * (6 * β * Δ) := by
    have hX1 : (X.card : ℝ) ≤ 1 := by rw [hXc]; exact_mod_cast hP1
    have e0 : ∀ w, ∑ g ∈ A, B w g
        = 2 * β * ∑ g ∈ A, (if R.tch g x then h g else 0)
          + ∑ g ∈ A, (if R.tch g x then h g else 0) * (if R.oth g x = w then 1 else 0)
          + 2 * β * ∑ g ∈ A, (if R.tch g w then h g else 0)
          + ∑ g ∈ A, h g * (if R.tch g w then (if R.oth g w ∈ X then 1 else 0) else 0) := by
      intro w
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [B]
      split_ifs <;> ring
    have hdx := HR.deg_sub HK.h0 hA x
    have h2 : ∑ w ∈ Finset.univ \ X, ∑ g ∈ A,
        (if R.tch g x then h g else 0) * (if R.oth g x = w then (1 : ℝ) else 0) ≤ Δ := by
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum fun g _ => ?_) hdx
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right (by split_ifs; exacts [HK.h0 g, le_rfl]) ?_
      rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
    have h4 : ∑ w ∈ Finset.univ \ X, ∑ g ∈ A,
        h g * (if R.tch g w then (if R.oth g w ∈ X then (1 : ℝ) else 0) else 0) ≤ Δ := by
      calc _ ≤ ∑ w, ∑ g ∈ A,
            h g * (if R.tch g w then (if R.oth g w ∈ X then (1 : ℝ) else 0) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ =>
              Finset.sum_nonneg fun g _ => mul_nonneg (HK.h0 g) (by split_ifs <;> norm_num)
        _ = ∑ z, ∑ g ∈ A, (if z ∈ X then (1 : ℝ) else 0) * (if R.tch g z then h g else 0) := by
            rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := A)]
            refine Finset.sum_congr rfl fun g hg => ?_
            rw [← Finset.mul_sum, Row.sum_tch_oth (HR.ne g (hA hg))
              (fun z => if z ∈ X then (1 : ℝ) else 0), Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
        _ ≤ ∑ z, (if z ∈ X then (1 : ℝ) else 0) * Δ := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (HR.deg_sub HK.h0 hA z) (by split_ifs <;> norm_num)
        _ = X.card * Δ := by rw [← Finset.sum_mul, Finset.sum_boole]; simp
        _ ≤ Δ := by nlinarith
    have h1 : ∑ w ∈ Finset.univ \ X, 2 * β * ∑ g ∈ A, (if R.tch g x then h g else 0)
        ≤ m * (2 * β * Δ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardP]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdx (by linarith)) hm0.le
    have h3 : ∑ w ∈ Finset.univ \ X, 2 * β * ∑ g ∈ A, (if R.tch g w then h g else 0)
        ≤ m * (2 * β * Δ) := by
      calc _ ≤ ∑ _w ∈ Finset.univ \ X, 2 * β * Δ := Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (HR.deg_sub HK.h0 hA w) (by linarith)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcardP]
    have h5 : 1 ≤ m * β := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have h6 : m * β = m * a / (m - 2) := by simp only [β]; ring
      rw [h6, le_div_iff₀ hm]; nlinarith
    simp only [e0, Finset.sum_add_distrib]
    have h6 : Δ ≤ m * β * Δ := le_mul_of_one_le_left hΔ h5
    linarith
  -- assemble
  have hmain : |pavg P' (decr R K A e) - pavg P (decr R K A e)| * m
      ≤ C * h e * (m * (6 * β * Δ)) * Q := by
    have e1 : (pavg P' (decr R K A e) - pavg P (decr R K A e)) * m
        = ∑ w ∈ Finset.univ \ X, pavg P' (fun π =>
            decr R K A e π - decr R K A e (π * Equiv.swap x w)) := by
      rw [pavg_swap hP hx hs, sub_mul, div_mul_cancel₀ _ hm0.ne']
      simp_rw [pavg_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardP, mul_comm m]
    rw [← abs_of_pos hm0, ← abs_mul, abs_of_pos hm0, e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ w ∈ Finset.univ \ X, C * h e * ((∑ g ∈ A, B w g) * Q) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hBn : ∀ g ∈ A, 0 ≤ B w g := fun g _ => by
            have := HK.h0 g
            have := mul_nonneg this hβ
            simp only [B]; split_ifs <;> nlinarith
          by_cases hwx : w = x
          · subst hwx
            simp only [Equiv.swap_self]
            have : pavg P' (fun π => decr R K A e π - decr R K A e (π * Equiv.refl α)) = 0 := by
              refine (pavg_congr (g := fun _ => 0) fun π _ => ?_).trans (pavg_const hP' 0)
              rw [show π * Equiv.refl α = π from mul_one π, sub_self]
            rw [this, abs_zero]
            exact mul_nonneg hCe (mul_nonneg (Finset.sum_nonneg hBn) hQ0)
          · refine (abs_pavg_le _ _).trans ((pavg_mono fun π _ =>
              decr_swap_le HK he π x w).trans ?_)
            rw [pavg_const_mul, pavg_sum, Finset.sum_mul]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hB1 w hw hwx)) hCe
      _ = C * h e * (∑ w ∈ Finset.univ \ X, ∑ g ∈ A, B w g) * Q := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumB hCe) hQ0
  have h1 : C * h e * (m * (6 * β * Δ)) * Q = 6 * C * h e * (a * Δ / (m - 2)) * Q * m := by
    simp only [β]; ring
  rw [h1] at hmain
  exact le_of_mul_le_mul_right hmain hm0

/-! ### Part 6: Replacing one hit by an independent bit -/

section Replace

variable [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C Q : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}

/-- `v(v-1) f` as a double sum over slots. -/
theorem marg_eq (R : Row ι α κ) :
    R.marg = (∑ s₁, ∑ s₂ ∈ Finset.univ \ {s₁}, if R.cls s₁ = R.cls s₂ then (1 : ℝ) else 0)
      / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  unfold Row.marg
  congr 1
  rw [← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.sdiff_singleton_eq_erase, ← Finset.filter_ne, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  by_cases h1 : s₁ = s₂ <;> simp [h1]

theorem marg_nonneg (hv : 1 ≤ (Fintype.card α : ℝ)) (R : Row ι α κ) : 0 ≤ R.marg :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))

/-- `f ≤ a / (v - 1)`. -/
theorem marg_le (HR : R.Ok a Δ h) (hv : 1 < (Fintype.card α : ℝ)) :
    R.marg ≤ a / ((Fintype.card α : ℝ) - 1) := by
  have h1 : 0 < (Fintype.card α : ℝ) - 1 := by linarith
  have h0 : 0 < (Fintype.card α : ℝ) := by linarith
  rw [marg_eq, div_le_div_iff₀ (mul_pos h0 h1) h1]
  have h2 : ∑ s₁, ∑ s₂ ∈ Finset.univ \ {s₁}, (if R.cls s₁ = R.cls s₂ then (1 : ℝ) else 0)
      ≤ (Fintype.card α : ℝ) * a := by
    calc _ ≤ ∑ _s₁ : α, (a : ℝ) := by
          refine Finset.sum_le_sum fun s₁ _ => ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by split_ifs <;> norm_num).trans ?_
          rw [Finset.sum_boole]
          have h3 := HR.size (R.cls s₁)
          have h4 : (Finset.univ.filter fun s₂ => R.cls s₁ = R.cls s₂)
              = Finset.univ.filter fun s₂ => R.cls s₂ = R.cls s₁ := by
            ext y; simp [eq_comm]
          rw [h4]; exact_mod_cast h3
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  calc _ ≤ (Fintype.card α : ℝ) * a * ((Fintype.card α : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right h2 h1.le
    _ = _ := by ring

/-- Conditioning on the slots of two names. -/
theorem pavg_two {x y : α} (hxy : x ≠ y) (f : Equiv.Perm α → ℝ) :
    pavg ∅ f = (∑ s₁ : α, ∑ s₂ ∈ Finset.univ \ {s₁}, pavg {(y, s₂), (x, s₁)} f)
      / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  have hx : x ∉ pnames (∅ : Finset (α × α)) := by simp [pnames]
  have h1 := pavg_split compat_empty hx f
  have hs0 : pslots (∅ : Finset (α × α)) = ∅ := by simp [pslots]
  rw [hs0, Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at h1
  have e0 : ∀ X : ℝ, X / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
      = X / ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := fun X => by
    rw [div_div, mul_comm]
  rw [h1, e0]
  refine congrArg (· / (Fintype.card α : ℝ)) ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  have hc : Compat (insert (x, s₁) (∅ : Finset (α × α))) :=
    compat_insert compat_empty hx (by simp [pslots])
  have hy : y ∉ pnames (insert (x, s₁) (∅ : Finset (α × α))) := by
    simp [pnames, Ne.symm hxy]
  have h2 := pavg_split hc hy f
  have hs1 : pslots (insert (x, s₁) (∅ : Finset (α × α))) = {s₁} := by simp [pslots]
  rw [hs1] at h2
  simpa using h2

/-- **One replacement**, (157): exchanging the hit test of `e` for an independent bit with the
same marginal `f` changes the mean by at most `12 C f h_e a Δ Q / (v - 3)`. -/
theorem one_replace (HR : R.Ok a Δ h) (HK : MixedHyp K h C) {A : Finset ι} (hA : A ⊆ R.act)
    (hQ : PinQ R K A Q) (ha : 1 ≤ a) {e : ι} (heR : e ∈ R.act) (he : e ∉ A)
    (hv : 3 < (Fintype.card α : ℝ)) :
    |pavg ∅ (fun π => K (R.hits (insert e A) π))
        - ((1 - R.marg) * pavg ∅ (fun π => K (R.hits A π))
          + R.marg * pavg ∅ (fun π => K (insert e (R.hits A π))))|
      ≤ R.marg * (12 * C * h e * (a * Δ / ((Fintype.card α : ℝ) - 3)) * Q) := by
  set x := R.fst e
  set y := R.snd e
  have hxy : x ≠ y := HR.ne e heR
  have : Nonempty α := ⟨x⟩
  have hQ0 := hQ.nonneg HK
  have hΔ := HR.delta_nonneg HK.h0
  have haΔ : 0 ≤ (a : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ
  have hCe : 0 ≤ C * h e := mul_nonneg HK.hC (HK.h0 e)
  set v : ℝ := (Fintype.card α : ℝ)
  set E : ℝ := 12 * C * h e * (a * Δ / (v - 3)) * Q
  -- the difference is `f E[∇_e K] - E[1_hit ∇_e K]`
  have hpt : ∀ π : Equiv.Perm α, K (R.hits (insert e A) π)
      = K (R.hits A π) - (if R.cls (π x) = R.cls (π y) then 1 else 0) * decr R K A e π := by
    intro π
    unfold Row.hits decr Row.hits
    rw [Finset.filter_insert]
    by_cases hh : R.cls (π x) = R.cls (π y)
    · rw [ite_eq_left hh, ite_eq_left hh]; ring
    · rw [ite_eq_right hh, ite_eq_right hh]; ring
  have e1 : pavg ∅ (fun π => K (R.hits (insert e A) π))
      - ((1 - R.marg) * pavg ∅ (fun π => K (R.hits A π))
        + R.marg * pavg ∅ (fun π => K (insert e (R.hits A π))))
      = R.marg * pavg ∅ (decr R K A e)
        - pavg ∅ (fun π => (if R.cls (π x) = R.cls (π y) then 1 else 0) * decr R K A e π) := by
    simp only [hpt]
    rw [pavg_sub]
    have : pavg ∅ (decr R K A e) = pavg ∅ (fun π => K (R.hits A π))
        - pavg ∅ (fun π => K (insert e (R.hits A π))) := by
      rw [← pavg_sub]; rfl
    rw [this]; ring
  -- pinning `x` and `y` changes `E[∇_e K]` by at most `E`
  have hpin : ∀ s₁ s₂, s₂ ≠ s₁ →
      |pavg {(y, s₂), (x, s₁)} (decr R K A e) - pavg ∅ (decr R K A e)| ≤ E := by
    intro s₁ s₂ hs
    have hx : x ∉ pnames (∅ : Finset (α × α)) := by simp [pnames]
    have hc : Compat (insert (x, s₁) (∅ : Finset (α × α))) :=
      compat_insert compat_empty hx (by simp [pslots])
    have hc1 : (insert (x, s₁) (∅ : Finset (α × α))).card = 1 := by simp
    have h1 := decr_pin HR HK hA hQ ha he compat_empty (by simp) hx (s := s₁) (by simp [pslots])
      (fun g _ _ => by simp [pnames]) (by simp only [Finset.card_empty, Nat.cast_zero]; linarith)
    have h2 := decr_pin HR HK hA hQ ha he hc (by rw [hc1]) (x := y) (s := s₂)
      (by simp [pnames, Ne.symm hxy]) (by simp [pslots, hs]) (by
        intro g hg hgy hgx
        have hox : R.oth g y = x := by simpa [pnames] using hgx
        have hgR := hA hg
        have hsym : s(R.fst g, R.snd g) = s(R.fst e, R.snd e) := by
          rw [Sym2.eq_iff]
          have htx : R.tch g x := hox ▸ R.tch_oth g y
          have hgn := HR.ne g hgR
          rcases htx with h1 | h1 <;> rcases hgy with h2 | h2
          · exact absurd (h1.symm.trans h2) hxy
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact absurd (h1.symm.trans h2) hxy
        exact he (HR.inj g hgR e heR hsym ▸ hg))
      (by rw [hc1]; push_cast; linarith)
    rw [hc1] at h2
    rw [Finset.card_empty] at h1
    push_cast at h1 h2
    rw [show v - 1 - 2 = v - 3 by ring] at h2
    have h3 : a * Δ / (v - 0 - 2) ≤ a * Δ / (v - 3) :=
      div_le_div_of_nonneg_left haΔ (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
      (by linarith : 0 ≤ 6 * C * h e)) hQ0
    have h5 := abs_sub_le (pavg {(y, s₂), (x, s₁)} (decr R K A e))
      (pavg (insert (x, s₁) ∅) (decr R K A e)) (pavg ∅ (decr R K A e))
    have h6 : pavg (insert (y, s₂) (insert (x, s₁) ∅)) (decr R K A e)
        = pavg {(y, s₂), (x, s₁)} (decr R K A e) := by simp
    rw [h6] at h2
    have h7 : E = 6 * C * h e * (a * Δ / (v - 3)) * Q + 6 * C * h e * (a * Δ / (v - 3)) * Q := by
      simp only [E]; ring
    rw [h7]
    linarith
  have hvv : 0 < v * (v - 1) := mul_pos (by linarith) (by linarith)
  have e2 : pavg ∅ (fun π => (if R.cls (π x) = R.cls (π y) then 1 else 0) * decr R K A e π)
      = (∑ s₁, ∑ s₂ ∈ Finset.univ \ {s₁}, (if R.cls s₁ = R.cls s₂ then (1 : ℝ) else 0)
          * pavg {(y, s₂), (x, s₁)} (decr R K A e)) / (v * (v - 1)) := by
    rw [pavg_two hxy]
    congr 1
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
    rw [← pavg_const_mul]
    refine pavg_congr fun π hπ => ?_
    have h1 : π y = s₂ := mem_pinned.mp hπ (y, s₂) (by simp)
    have h2 : π x = s₁ := mem_pinned.mp hπ (x, s₁) (by simp)
    rw [h1, h2]
  rw [e1, e2, marg_eq, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hvv, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hvv.le
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s₁ _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s₂ hs₂ => ?_)
  have hs : s₂ ≠ s₁ := fun h => (Finset.mem_sdiff.mp hs₂).2 (Finset.mem_singleton.mpr h)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by split_ifs <;> norm_num : (0 : ℝ) ≤
    if R.cls s₁ = R.cls s₂ then (1 : ℝ) else 0), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (hpin s₁ s₂ hs) (by split_ifs <;> norm_num)

/-! ### Part 7: Replacing one row, and two rows -/

/-- Size conditions on a row, all satisfied with room by `v ≥ n / 2`, `a = L^{O(1)}`,
`Δ ≤ n^{0.61}`. -/
structure Row.Small (R : Row ι α κ) (a : ℕ) (Δ : ℝ) (h : ι → ℝ) : Prop extends R.Ok a Δ h where
  one_le : 1 ≤ a
  room : 2 * (a : ℝ) + 4 < Fintype.card α
  small : 16 * (a * Δ) ≤ (Fintype.card α : ℝ) - 4

/-- Relative error of the replacement of one row. -/
noncomputable def rowErr (R : Row ι α κ) (a : ℕ) (Δ C : ℝ) (h : ι → ℝ) (B : Finset ι) : ℝ :=
  48 * C * (a * Δ / ((Fintype.card α : ℝ) - 3)) * R.marg * ∑ e ∈ B, h e

theorem Row.Small.pinQ (HR : R.Small a Δ h) (HK : MixedHyp K h C) {A : Finset ι}
    (hA : A ⊆ R.act) : PinQ R K A (2 * pavg ∅ (fun π => K (R.hits A π))) := by
  intro P hP hP4
  have hroom := HR.room
  have hsmall := HR.small
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have : Nonempty α := by
    refine Fintype.card_pos_iff.mp ?_
    have : (0 : ℝ) < Fintype.card α := by linarith
    exact_mod_cast this
  have haΔ : 0 ≤ (a : ℝ) * Δ := mul_nonneg ha0 (HR.toOk.delta_nonneg HK.h0)
  have hr : (P.card : ℝ) ≤ 4 := by exact_mod_cast hP4
  have hr0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hd : 0 < (Fintype.card α : ℝ) - P.card := by linarith
  have h2 : 2 * P.card * a * Δ ≤ ((Fintype.card α : ℝ) - P.card) / 2 := by
    have : 2 * P.card * a * Δ = 2 * P.card * (a * Δ) := by ring
    rw [this]; nlinarith
  have h1 := pin_bound HR.toOk HK hA P hP (by linarith) (by linarith)
  have h3 : 2 * P.card * a * Δ / ((Fintype.card α : ℝ) - P.card) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]; linarith
  have h4 : 0 ≤ pavg P (fun π => K (R.hits (R.omit (pnames P) A) π)) :=
    pavg_nonneg fun _ _ => (HK.pos _).le
  nlinarith

/-- One replacement in relative form. -/
theorem one_replace_rel (HR : R.Small a Δ h) (HK : MixedHyp K h C) {A : Finset ι}
    (hA : A ⊆ R.act) {e : ι} (heR : e ∈ R.act) (he : e ∉ A) :
    |pavg ∅ (fun π => K (R.hits (insert e A) π))
        - ((1 - R.marg) * pavg ∅ (fun π => K (R.hits A π))
          + R.marg * pavg ∅ (fun π => K (insert e (R.hits A π))))|
      ≤ rowErr R a Δ C h {e} * ((1 - R.marg) * pavg ∅ (fun π => K (R.hits A π))
          + R.marg * pavg ∅ (fun π => K (insert e (R.hits A π)))) := by
  have hroom := HR.room
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast HR.one_le
  have h1 := one_replace HR.toOk HK hA (HR.pinQ HK hA) HR.one_le heR he (by linarith)
  have : Nonempty α := ⟨R.fst e⟩
  have haΔ : 0 ≤ (a : ℝ) * Δ :=
    mul_nonneg (Nat.cast_nonneg _) (HR.toOk.delta_nonneg HK.h0)
  have hf0 := marg_nonneg (by linarith : (1 : ℝ) ≤ Fintype.card α) R
  have hf1 : R.marg ≤ 1 / 2 := by
    refine (marg_le HR.toOk (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  set X := pavg ∅ (fun π => K (R.hits A π))
  set Y := pavg ∅ (fun π => K (insert e (R.hits A π)))
  have hX : 0 ≤ X := pavg_nonneg fun _ _ => (HK.pos _).le
  have hY : 0 ≤ Y := pavg_nonneg fun _ _ => (HK.pos _).le
  have hd : 0 ≤ a * Δ / ((Fintype.card α : ℝ) - 3) := div_nonneg haΔ (by linarith)
  refine h1.trans ?_
  unfold rowErr
  rw [Finset.sum_singleton]
  have h2 : X ≤ 2 * ((1 - R.marg) * X + R.marg * Y) := by nlinarith [mul_nonneg hf0 hY]
  have h3 : 0 ≤ 24 * (C * h e) * (a * Δ / ((Fintype.card α : ℝ) - 3)) * R.marg :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg HK.hC (HK.h0 e))) hd) hf0
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  calc _ = 24 * (C * h e) * (a * Δ / ((Fintype.card α : ℝ) - 3)) * R.marg * X := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- Hybrid: the tests in `B` are replaced by bits, the others are hits. -/
noncomputable def hybrid (R : Row ι α κ) (K : Finset ι → ℝ) (B : Finset ι) : ℝ :=
  powersetExp B R.marg fun b => pavg ∅ fun π => K (R.hits (R.act \ B) π ∪ b)

theorem powersetExp_nonneg' {S : Finset ι} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Finset ι → ℝ} (hf : ∀ T, 0 ≤ f T) : 0 ≤ powersetExp S p f :=
  Finset.sum_nonneg fun T _ => mul_nonneg (bernoulliWeight_nonneg S hp0 hp1 T) (hf T)

theorem Row.Small.marg01 (HR : R.Small a Δ h) : 0 ≤ R.marg ∧ R.marg ≤ 1 := by
  have hroom := HR.room
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast HR.one_le
  refine ⟨marg_nonneg (by linarith) R, (marg_le HR.toOk (by linarith)).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

theorem hybrid_step (HR : R.Small a Δ h) (HK : MixedHyp K h C) {B : Finset ι} {e : ι}
    (heR : e ∈ R.act) (he : e ∉ B) :
    |hybrid R K B - hybrid R K (insert e B)| ≤ rowErr R a Δ C h {e} * hybrid R K (insert e B) := by
  obtain ⟨hf0, hf1⟩ := HR.marg01
  set A := R.act \ insert e B
  have hAe : insert e A = R.act \ B := by
    ext g
    simp only [A, Finset.mem_insert, Finset.mem_sdiff, not_or]
    constructor
    · rintro (rfl | ⟨h1, _, h2⟩)
      · exact ⟨heR, he⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : g = e
      · exact Or.inl h3
      · exact Or.inr ⟨h1, h3, h2⟩
  have heA : e ∉ A := by simp [A]
  have hhyb : hybrid R K (insert e B) = powersetExp B R.marg fun b =>
      (1 - R.marg) * pavg ∅ (fun π => K (R.hits A π ∪ b))
        + R.marg * pavg ∅ (fun π => K (insert e (R.hits A π) ∪ b)) := by
    unfold hybrid
    rw [powersetExp_insert he, fl_exp_add, fl_exp_const_mul, fl_exp_const_mul]
    simp only [Finset.union_insert, Finset.insert_union, A]
  have hB : hybrid R K B = powersetExp B R.marg fun b =>
      pavg ∅ fun π => K (R.hits (insert e A) π ∪ b) := by unfold hybrid; rw [hAe]
  rw [hB, hhyb, ← fl_exp_const_mul]
  unfold powersetExp
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (bernoulliWeight_nonneg B hf0 hf1 b)]
  refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg B hf0 hf1 b)
  exact one_replace_rel HR (HK.union_right b) Finset.sdiff_subset heR heA

theorem rowErr_nonneg (HR : R.Small a Δ h) (HK : MixedHyp K h C) (B : Finset ι) :
    0 ≤ rowErr R a Δ C h B := by
  have hroom := HR.room
  have : Nonempty α := by
    refine Fintype.card_pos_iff.mp ?_
    have : (0 : ℝ) < Fintype.card α := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    exact_mod_cast this
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast HR.one_le
  have hΔ := HR.toOk.delta_nonneg HK.h0
  have h1 : 0 ≤ a * Δ / ((Fintype.card α : ℝ) - 3) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ) (by linarith)
  unfold rowErr
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) HK.hC) h1) HR.marg01.1)
    (Finset.sum_nonneg fun e _ => HK.h0 e)

/-- **Lemma 14.1(2) for one row.** With `η = 48 C a Δ f ∑ h_e / (v - 3)`,
`(1 - η) E_bits[K] ≤ E_hits[K] ≤ e^η E_bits[K]`. -/
theorem row_replace (HR : R.Small a Δ h) (HK : MixedHyp K h C) :
    (1 - rowErr R a Δ C h R.act) * powersetExp R.act R.marg K
        ≤ pavg ∅ (fun π => K (R.hits R.act π)) ∧
    pavg ∅ (fun π => K (R.hits R.act π))
        ≤ Real.exp (rowErr R a Δ C h R.act) * powersetExp R.act R.marg K := by
  obtain ⟨hf0, hf1⟩ := HR.marg01
  have key : ∀ B ⊆ R.act,
      (1 - rowErr R a Δ C h B) * hybrid R K B ≤ hybrid R K ∅ ∧
      hybrid R K ∅ ≤ Real.exp (rowErr R a Δ C h B) * hybrid R K B := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _; simp [rowErr]
    | insert e B he ih =>
      intro hB
      obtain ⟨h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hB)
      have h3 := hybrid_step HR HK (hB (Finset.mem_insert_self _ _)) he
      have hn : ∀ B, 0 ≤ hybrid R K B := fun B =>
        powersetExp_nonneg' hf0 hf1 fun b => pavg_nonneg fun _ _ => (HK.pos _).le
      have hs : rowErr R a Δ C h (insert e B) = rowErr R a Δ C h {e} + rowErr R a Δ C h B := by
        unfold rowErr; rw [Finset.sum_insert he, Finset.sum_singleton]; ring
      have hε := rowErr_nonneg HR HK {e}
      have hη := rowErr_nonneg HR HK B
      set ε := rowErr R a Δ C h {e}
      set η := rowErr R a Δ C h B
      have h4 := hn (insert e B)
      have h5 := hn B
      obtain ⟨h6, h7⟩ := abs_le.mp h3
      rw [hs]
      constructor
      · by_cases hc : 1 - η ≤ 0
        · have : (1 - (ε + η)) * hybrid R K (insert e B) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) h4
          exact this.trans (hn ∅)
        · rw [not_le] at hc
          refine le_trans ?_ h1
          calc (1 - (ε + η)) * hybrid R K (insert e B)
              ≤ (1 - η) * (1 - ε) * hybrid R K (insert e B) :=
                mul_le_mul_of_nonneg_right (by nlinarith) h4
            _ = (1 - η) * (hybrid R K (insert e B) - ε * hybrid R K (insert e B)) := by ring
            _ ≤ (1 - η) * hybrid R K B := mul_le_mul_of_nonneg_left (by linarith) hc.le
      · refine h2.trans ?_
        have h8 : hybrid R K B ≤ Real.exp ε * hybrid R K (insert e B) := by
          have := Real.add_one_le_exp ε
          nlinarith
        rw [Real.exp_add, mul_comm (Real.exp ε), mul_assoc]
        exact mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
  have h0 : hybrid R K ∅ = pavg ∅ (fun π => K (R.hits R.act π)) := by
    unfold hybrid powersetExp bernoulliWeight; simp
  have h1 : hybrid R K R.act = powersetExp R.act R.marg K := by
    unfold hybrid
    refine fl_exp_congr _ _ fun b _ => ?_
    simp only [Finset.sdiff_self]
    have : ∀ π : Equiv.Perm α, R.hits ∅ π ∪ b = b := fun π => by simp [Row.hits]
    simp only [this]
    exact pavg_const compat_empty _
  have := key R.act subset_rfl
  rwa [h0, h1] at this

end Replace

section TwoRows

variable {β κ' : Type*} [Fintype α] [Fintype β] {R₁ : Row ι α κ} {R₂ : Row ι β κ'}
  {a₁ a₂ : ℕ} {Δ₁ Δ₂ C : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}

/-- Expectation over two independent rows and the extra deletions `T` with weights `μ`. The
deletion set is the union, and a pair may be hit in both rows. -/
noncomputable def hitExp (R₁ : Row ι α κ) (R₂ : Row ι β κ') (P₁ : Finset (α × α))
    (P₂ : Finset (β × β)) (𝒯 : Finset (Finset ι)) (μ : Finset ι → ℝ) (K : Finset ι → ℝ) : ℝ :=
  ∑ T ∈ 𝒯, μ T * pavg P₂ fun π₂ => pavg P₁ fun π₁ =>
    K (R₁.hits R₁.act π₁ ∪ (R₂.hits R₂.act π₂ ∪ T))

/-- The same with every hit replaced by a separate independent bit. -/
noncomputable def bitExp (R₁ : Row ι α κ) (R₂ : Row ι β κ') (𝒯 : Finset (Finset ι))
    (μ : Finset ι → ℝ) (K : Finset ι → ℝ) : ℝ :=
  ∑ T ∈ 𝒯, μ T * powersetExp R₂.act R₂.marg fun b₂ => powersetExp R₁.act R₁.marg fun b₁ =>
    K (b₁ ∪ (b₂ ∪ T))

theorem powersetExp_swap_pavg (S : Finset ι) (p : ℝ) (P : Finset (β × β))
    (f : Finset ι → Equiv.Perm β → ℝ) :
    pavg P (fun π => powersetExp S p fun b => f b π)
      = powersetExp S p fun b => pavg P (f b) := by
  unfold powersetExp
  rw [pavg_sum]
  exact Finset.sum_congr rfl fun b _ => pavg_const_mul _ _ _

/-- **Lemma 14.1(2)**: two rows, with arbitrary extra deletions independent of the rows. The
relative error is `η₁ + η₂`, where `η = 48 C a Δ f ∑ h_e / (v - 3)`. -/
theorem two_row_replace (H₁ : R₁.Small a₁ Δ₁ h) (H₂ : R₂.Small a₂ Δ₂ h) (HK : MixedHyp K h C)
    (𝒯 : Finset (Finset ι)) (μ : Finset ι → ℝ) (hμ : ∀ T ∈ 𝒯, 0 ≤ μ T) :
    (1 - (rowErr R₁ a₁ Δ₁ C h R₁.act + rowErr R₂ a₂ Δ₂ C h R₂.act)) * bitExp R₁ R₂ 𝒯 μ K
        ≤ hitExp R₁ R₂ ∅ ∅ 𝒯 μ K ∧
    hitExp R₁ R₂ ∅ ∅ 𝒯 μ K
        ≤ Real.exp (rowErr R₁ a₁ Δ₁ C h R₁.act + rowErr R₂ a₂ Δ₂ C h R₂.act)
          * bitExp R₁ R₂ 𝒯 μ K := by
  obtain ⟨hf0, hf1⟩ := H₁.marg01
  obtain ⟨hg0, hg1⟩ := H₂.marg01
  have hη₁ := rowErr_nonneg H₁ HK R₁.act
  have hη₂ := rowErr_nonneg H₂ HK R₂.act
  set η₁ := rowErr R₁ a₁ Δ₁ C h R₁.act
  set η₂ := rowErr R₂ a₂ Δ₂ C h R₂.act
  -- first row, for a fixed second row
  let M : Finset ι → ℝ := fun T => pavg ∅ fun π₂ => powersetExp R₁.act R₁.marg fun b₁ =>
    K (b₁ ∪ (R₂.hits R₂.act π₂ ∪ T))
  let X : Finset ι → ℝ := fun T => pavg ∅ fun π₂ => pavg ∅ fun π₁ =>
    K (R₁.hits R₁.act π₁ ∪ (R₂.hits R₂.act π₂ ∪ T))
  let Y : Finset ι → ℝ := fun T => powersetExp R₂.act R₂.marg fun b₂ =>
    powersetExp R₁.act R₁.marg fun b₁ => K (b₁ ∪ (b₂ ∪ T))
  have hXM : ∀ T, (1 - η₁) * M T ≤ X T ∧ X T ≤ Real.exp η₁ * M T := by
    intro T
    simp only [M, X]
    rw [← pavg_const_mul, ← pavg_const_mul]
    exact ⟨pavg_mono fun π₂ _ =>
        (row_replace H₁ (HK.union_right (R₂.hits R₂.act π₂ ∪ T))).1,
      pavg_mono fun π₂ _ => (row_replace H₁ (HK.union_right (R₂.hits R₂.act π₂ ∪ T))).2⟩
  -- second row, for fixed bits
  have hMY : ∀ T, (1 - η₂) * Y T ≤ M T ∧ M T ≤ Real.exp η₂ * Y T := by
    intro T
    have e1 : M T = powersetExp R₁.act R₁.marg fun b₁ => pavg ∅ fun π₂ =>
        K (R₂.hits R₂.act π₂ ∪ (T ∪ b₁)) := by
      simp only [M]
      rw [powersetExp_swap_pavg]
      refine fl_exp_congr _ _ fun b₁ _ => pavg_congr fun π₂ _ => ?_
      rw [Finset.union_comm b₁, Finset.union_assoc]
    have e2 : Y T = powersetExp R₁.act R₁.marg fun b₁ => powersetExp R₂.act R₂.marg fun b₂ =>
        K (b₂ ∪ (T ∪ b₁)) := by
      simp only [Y]
      unfold powersetExp
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.union_comm b₁, Finset.union_assoc]; ring
    rw [e1, e2, ← fl_exp_const_mul, ← fl_exp_const_mul]
    exact ⟨fl_exp_mono _ hf0 hf1 fun b₁ _ => (row_replace H₂ (HK.union_right (T ∪ b₁))).1,
      fl_exp_mono _ hf0 hf1 fun b₁ _ => (row_replace H₂ (HK.union_right (T ∪ b₁))).2⟩
  have hY0 : ∀ T, 0 ≤ Y T := fun T =>
    powersetExp_nonneg' hg0 hg1 fun _ => powersetExp_nonneg' hf0 hf1 fun _ => (HK.pos _).le
  have hX0 : ∀ T, 0 ≤ X T := fun T =>
    pavg_nonneg fun _ _ => pavg_nonneg fun _ _ => (HK.pos _).le
  have hM0 : ∀ T, 0 ≤ M T := fun T =>
    pavg_nonneg fun _ _ => powersetExp_nonneg' hf0 hf1 fun _ => (HK.pos _).le
  have hXY : ∀ T, (1 - (η₁ + η₂)) * Y T ≤ X T ∧ X T ≤ Real.exp (η₁ + η₂) * Y T := by
    intro T
    obtain ⟨h1, h2⟩ := hXM T
    obtain ⟨h3, h4⟩ := hMY T
    have h5 := hY0 T
    constructor
    · by_cases hc : 1 - η₁ ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h5).trans (hX0 T)
      · rw [not_le] at hc
        refine le_trans ?_ ((mul_le_mul_of_nonneg_left h3 hc.le).trans h1)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) h5
    · rw [Real.exp_add, mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
  unfold hitExp bitExp
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun T hT => ?_
    have := mul_le_mul_of_nonneg_left (hXY T).1 (hμ T hT)
    calc _ = μ T * ((1 - (η₁ + η₂)) * Y T) := by ring
      _ ≤ _ := this
  · refine Finset.sum_le_sum fun T hT => ?_
    have := mul_le_mul_of_nonneg_left (hXY T).2 (hμ T hT)
    calc _ ≤ μ T * (Real.exp (η₁ + η₂) * Y T) := this
      _ = _ := by ring

/-- Removal of the pins of one row, with all hits (also those of pinned names) on the left. -/
theorem pin_removal {R : Row ι α κ} {a : ℕ} {Δ : ℝ} (HR : R.Small a Δ h) (HK : MixedHyp K h C)
    (P : Finset (α × α)) (hP : Compat P) (hr : (P.card : ℝ) < Fintype.card α)
    (hsm : 4 * (P.card * (a * Δ)) ≤ (Fintype.card α : ℝ) - P.card) :
    pavg P (fun π => K (R.hits R.act π))
      ≤ (1 + 4 * (P.card * (a * Δ)) / ((Fintype.card α : ℝ) - P.card))
        * pavg ∅ (fun π => K (R.hits R.act π)) := by
  have hroom := HR.room
  have : Nonempty α := by
    refine Fintype.card_pos_iff.mp ?_
    have : (0 : ℝ) < Fintype.card α := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    exact_mod_cast this
  have hd : 0 < (Fintype.card α : ℝ) - P.card := by linarith
  have h0 : 0 ≤ (P.card : ℝ) * (a * Δ) := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (HR.toOk.delta_nonneg HK.h0))
  have h1 := pin_bound HR.toOk HK subset_rfl P hP hr (by nlinarith)
  have h2 : pavg P (fun π => K (R.hits R.act π))
      ≤ pavg P (fun π => K (R.hits (R.omit (pnames P) R.act) π)) :=
    pavg_mono fun π _ => HK.anti_sub (Row.hits_mono (Row.omit_sub _ _) π)
  refine h2.trans ?_
  set X := pavg P (fun π => K (R.hits (R.omit (pnames P) R.act) π))
  have hX : 0 ≤ X := pavg_nonneg fun _ _ => (HK.pos _).le
  set δ : ℝ := (P.card : ℝ) * (a * Δ) / ((Fintype.card α : ℝ) - P.card)
  have hδ0 : 0 ≤ δ := div_nonneg h0 hd.le
  have hδ1 : 4 * δ ≤ 1 := by
    have : 4 * δ = 4 * (P.card * (a * Δ)) / ((Fintype.card α : ℝ) - P.card) := by
      simp only [δ]; ring
    rw [this, div_le_one hd]; exact hsm
  have e1 : 2 * P.card * a * Δ / ((Fintype.card α : ℝ) - P.card) = 2 * δ := by
    simp only [δ]; ring
  have e2 : 4 * (P.card * (a * Δ)) / ((Fintype.card α : ℝ) - P.card) = 4 * δ := by
    simp only [δ]; ring
  rw [e1] at h1
  rw [e2]
  calc X ≤ (1 + 4 * δ) * (X * (1 - 2 * δ)) := by nlinarith [mul_nonneg hX hδ0]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

/-- **Last claim of Lemma 14.1**: with compatible pins in both rows, the conditional mean is at most
`(1 + δ₁)(1 + δ₂) e^{η₁ + η₂}` times the unrestricted mean with independent bits. -/
theorem two_row_replace_pinned (H₁ : R₁.Small a₁ Δ₁ h) (H₂ : R₂.Small a₂ Δ₂ h)
    (HK : MixedHyp K h C) (𝒯 : Finset (Finset ι)) (μ : Finset ι → ℝ) (hμ : ∀ T ∈ 𝒯, 0 ≤ μ T)
    {P₁ : Finset (α × α)} {P₂ : Finset (β × β)} (hP₁ : Compat P₁) (hP₂ : Compat P₂)
    (hr₁ : (P₁.card : ℝ) < Fintype.card α) (hr₂ : (P₂.card : ℝ) < Fintype.card β)
    (hs₁ : 4 * (P₁.card * (a₁ * Δ₁)) ≤ (Fintype.card α : ℝ) - P₁.card)
    (hs₂ : 4 * (P₂.card * (a₂ * Δ₂)) ≤ (Fintype.card β : ℝ) - P₂.card) :
    hitExp R₁ R₂ P₁ P₂ 𝒯 μ K
      ≤ (1 + 4 * (P₁.card * (a₁ * Δ₁)) / ((Fintype.card α : ℝ) - P₁.card))
        * (1 + 4 * (P₂.card * (a₂ * Δ₂)) / ((Fintype.card β : ℝ) - P₂.card))
        * Real.exp (rowErr R₁ a₁ Δ₁ C h R₁.act + rowErr R₂ a₂ Δ₂ C h R₂.act)
        * bitExp R₁ R₂ 𝒯 μ K := by
  set c₁ := 1 + 4 * (P₁.card * (a₁ * Δ₁)) / ((Fintype.card α : ℝ) - P₁.card)
  set c₂ := 1 + 4 * (P₂.card * (a₂ * Δ₂)) / ((Fintype.card β : ℝ) - P₂.card)
  have hN₁ : Nonempty α := by
    refine Fintype.card_pos_iff.mp ?_
    have : (0 : ℝ) < Fintype.card α := lt_of_le_of_lt (Nat.cast_nonneg _) hr₁
    exact_mod_cast this
  have hN₂ : Nonempty β := by
    refine Fintype.card_pos_iff.mp ?_
    have : (0 : ℝ) < Fintype.card β := lt_of_le_of_lt (Nat.cast_nonneg _) hr₂
    exact_mod_cast this
  have hc₁ : 0 ≤ c₁ := by
    have : 0 ≤ 4 * (P₁.card * (a₁ * Δ₁)) / ((Fintype.card α : ℝ) - P₁.card) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (H₁.toOk.delta_nonneg HK.h0)))) (by linarith)
    simp only [c₁]; linarith
  have hc₂ : 0 ≤ c₂ := by
    have : 0 ≤ 4 * (P₂.card * (a₂ * Δ₂)) / ((Fintype.card β : ℝ) - P₂.card) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (H₂.toOk.delta_nonneg HK.h0)))) (by linarith)
    simp only [c₂]; linarith
  have hswap : ∀ (P : Finset (α × α)) (P' : Finset (β × β)) (f : Equiv.Perm α → Equiv.Perm β → ℝ),
      pavg P' (fun π₂ => pavg P fun π₁ => f π₁ π₂)
        = pavg P fun π₁ => pavg P' fun π₂ => f π₁ π₂ := by
    intro P P' f
    unfold pavg
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm, div_right_comm]
  have hT : ∀ T, pavg P₂ (fun π₂ => pavg P₁ fun π₁ =>
        K (R₁.hits R₁.act π₁ ∪ (R₂.hits R₂.act π₂ ∪ T)))
      ≤ c₁ * c₂ * pavg ∅ (fun π₂ => pavg ∅ fun π₁ =>
        K (R₁.hits R₁.act π₁ ∪ (R₂.hits R₂.act π₂ ∪ T))) := by
    intro T
    calc _ ≤ pavg P₂ (fun π₂ => c₁ * pavg ∅ fun π₁ =>
            K (R₁.hits R₁.act π₁ ∪ (R₂.hits R₂.act π₂ ∪ T))) :=
          pavg_mono fun π₂ _ => pin_removal H₁ (HK.union_right _) P₁ hP₁ hr₁ hs₁
      _ = c₁ * pavg ∅ (fun π₁ => pavg P₂ fun π₂ =>
            K (R₁.hits R₁.act π₁ ∪ (R₂.hits R₂.act π₂ ∪ T))) := by
          rw [pavg_const_mul, hswap]
      _ ≤ c₁ * pavg ∅ (fun π₁ => c₂ * pavg ∅ fun π₂ =>
            K (R₁.hits R₁.act π₁ ∪ (R₂.hits R₂.act π₂ ∪ T))) := by
          refine mul_le_mul_of_nonneg_left (pavg_mono fun π₁ _ => ?_) hc₁
          have h1 := pin_removal H₂ (HK.union_right (T ∪ R₁.hits R₁.act π₁)) P₂ hP₂ hr₂ hs₂
          have e : ∀ S : Finset ι, S ∪ (T ∪ R₁.hits R₁.act π₁)
              = R₁.hits R₁.act π₁ ∪ (S ∪ T) := fun S => by
            rw [← Finset.union_assoc, Finset.union_comm]
          simpa only [e] using h1
      _ = _ := by rw [pavg_const_mul, hswap ∅ ∅, mul_assoc]
  have h1 := (two_row_replace H₁ H₂ HK 𝒯 μ hμ).2
  calc _ ≤ c₁ * c₂ * hitExp R₁ R₂ ∅ ∅ 𝒯 μ K := by
        unfold hitExp
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun T hT' => ?_
        calc _ ≤ _ := mul_le_mul_of_nonneg_left (hT T) (hμ T hT')
          _ = _ := by ring
    _ ≤ _ := by
        rw [mul_assoc (c₁ * c₂)]
        exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hc₁ hc₂)

end TwoRows

/-- **The summed error is `O(a² n^{-2} Δ ∑ h_e)`**: for a row on `v ≥ n / 2` names, `n ≥ 100`. -/
theorem rowErr_le [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C : ℝ} {h : ι → ℝ} {K : Finset ι → ℝ}
    (HR : R.Small a Δ h) (HK : MixedHyp K h C) {n : ℕ} (hn : 100 ≤ n)
    (hv : (n : ℝ) / 2 ≤ Fintype.card α) :
    rowErr R a Δ C h R.act ≤ 220 * C * ((a : ℝ) ^ 2 / (n : ℝ) ^ 2 * (Δ * ∑ e ∈ R.act, h e)) := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have : Nonempty α := by
    refine Fintype.card_pos_iff.mp ?_
    have : (0 : ℝ) < Fintype.card α := by linarith
    exact_mod_cast this
  have hΔ := HR.toOk.delta_nonneg HK.h0
  have hS : 0 ≤ ∑ e ∈ R.act, h e := Finset.sum_nonneg fun e _ => HK.h0 e
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd : 0 < (47 / 100 : ℝ) * n := by linarith
  have h1 : a * Δ / ((Fintype.card α : ℝ) - 3) ≤ a * Δ / (47 / 100 * n) :=
    div_le_div_of_nonneg_left (mul_nonneg ha0 hΔ) hd (by linarith)
  have h2 : R.marg ≤ a / (47 / 100 * n) :=
    (marg_le HR.toOk (by linarith)).trans (div_le_div_of_nonneg_left ha0 hd (by linarith))
  have h3 := mul_le_mul h1 h2 HR.marg01.1 (div_nonneg (mul_nonneg ha0 hΔ) hd.le)
  have h4 : a * Δ / (47 / 100 * n) * (a / (47 / 100 * n))
      = 10000 / 2209 * ((a : ℝ) ^ 2 / (n : ℝ) ^ 2 * Δ) := by
    field_simp; ring
  rw [h4] at h3
  have hX : 0 ≤ (a : ℝ) ^ 2 / (n : ℝ) ^ 2 * Δ := mul_nonneg (by positivity) hΔ
  unfold rowErr
  calc _ = 48 * C * (a * Δ / ((Fintype.card α : ℝ) - 3) * R.marg) * ∑ e ∈ R.act, h e := by ring
    _ ≤ 48 * C * (10000 / 2209 * ((a : ℝ) ^ 2 / (n : ℝ) ^ 2 * Δ)) * ∑ e ∈ R.act, h e :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) HK.hC)) hS
    _ ≤ 48 * C * (220 / 48 * ((a : ℝ) ^ 2 / (n : ℝ) ^ 2 * Δ)) * ∑ e ∈ R.act, h e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by norm_num) hX) (mul_nonneg (by norm_num) HK.hC)) hS
    _ = _ := by ring

/-- **The error exponent of Lemma 14.1**: under (153), `∑ h_e ≤ n^{1.06}` and `Δ ≤ n^{0.61}`, the
error is at most `n^{-0.33}` times `220 C a²`. -/
theorem rowErr_le_rpow [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C : ℝ} {h : ι → ℝ}
    {K : Finset ι → ℝ} (HR : R.Small a Δ h) (HK : MixedHyp K h C) {n : ℕ} (hn : 100 ≤ n)
    (hv : (n : ℝ) / 2 ≤ Fintype.card α) (hΔ : Δ ≤ (n : ℝ) ^ (61 / 100 : ℝ))
    (hS : ∑ e ∈ R.act, h e ≤ (n : ℝ) ^ (106 / 100 : ℝ)) :
    rowErr R a Δ C h R.act ≤ 220 * C * (a : ℝ) ^ 2 * (n : ℝ) ^ (-(33 / 100) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS0 : 0 ≤ ∑ e ∈ R.act, h e := Finset.sum_nonneg fun e _ => HK.h0 e
  have h1 := mul_le_mul hΔ hS hS0 (by positivity)
  rw [← Real.rpow_add hn0] at h1
  refine (rowErr_le HR HK hn hv).trans ?_
  have h2 : (a : ℝ) ^ 2 / (n : ℝ) ^ 2 * (n : ℝ) ^ (61 / 100 + 106 / 100 : ℝ)
      = (a : ℝ) ^ 2 * (n : ℝ) ^ (-(33 / 100) : ℝ) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn0]
    norm_num
  calc _ ≤ 220 * C * ((a : ℝ) ^ 2 / (n : ℝ) ^ 2 * (n : ℝ) ^ (61 / 100 + 106 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_nonneg (by norm_num) HK.hC)
    _ = _ := by rw [h2]; ring

/-! ### Part 8: The reciprocal of the matching sum (Lemma 14.2) -/

section Menu

variable {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ : Finset (Finset (Fin n))}

/-- Matchings `M` of `𝓜` into which `W` can be inserted without exceeding the cutoff `m`. -/
noncomputable def insb (m : ℕ) (𝓜 : Finset (Finset (Finset (Fin n)))) (W : Finset (Fin n)) :
    Finset (Finset (Finset (Fin n))) :=
  𝓜.filter fun M => (∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m

/-- Adding a group of pairwise intersecting labels: a matching uses at most one of them. -/
theorem flZ_group (w : Finset (Finset (Fin n)) → ℝ) (F 𝒢 : Finset (Finset (Fin n)))
    (hd : Disjoint F 𝒢) (hint : ∀ W ∈ 𝒢, ∀ W' ∈ 𝒢, W ≠ W' → ¬ Disjoint W W') :
    flZ m w (F ∪ 𝒢) = flZ m w F + ∑ W ∈ 𝒢, ∑ M ∈ insb m (matchingsIn m F) W, w (insert W M) := by
  induction 𝒢 using Finset.induction_on with
  | empty => simp
  | insert W 𝒢 hW ih =>
    have hWF : W ∉ F := fun h => (Finset.disjoint_left.mp hd h) (Finset.mem_insert_self _ _)
    have hd' : Disjoint F 𝒢 := hd.mono_right (Finset.subset_insert _ _)
    have hint' : ∀ U ∈ 𝒢, ∀ U' ∈ 𝒢, U ≠ U' → ¬ Disjoint U U' := fun U hU U' hU' =>
      hint U (Finset.mem_insert_of_mem hU) U' (Finset.mem_insert_of_mem hU')
    have hWu : W ∉ F ∪ 𝒢 := by rw [Finset.mem_union, not_or]; exact ⟨hWF, hW⟩
    rw [Finset.union_insert, flZ_insert w hWu, ih hd' hint', Finset.sum_insert hW]
    have e1 : (matchingsIn m (F ∪ 𝒢)).filter (fun M => (∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m)
        = insb m (matchingsIn m F) W := by
      ext M
      simp only [insb, Finset.mem_filter, mem_matchingsIn_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨fun U hU => ?_, h2⟩, h3, h4⟩
        rcases Finset.mem_union.mp (h1 hU) with h | h
        · exact h
        · refine absurd (h3 U hU) (hint U (Finset.mem_insert_of_mem h) W
            (Finset.mem_insert_self _ _) ?_)
          rintro rfl; exact hW h
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨h1.trans Finset.subset_union_left, h2⟩, h3, h4⟩
    rw [e1]; ring

/-- Labels with unique defect `e`. -/
noncomputable def grp (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n))
    (e : Sym2 (Fin n)) : Finset (Finset (Fin n)) := Λ.filter fun W => edgesIn G W = {e}

theorem menu_insert (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n))
    (S : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    menu Λ G (insert e S) = menu Λ G S ∪ grp Λ G e := by
  ext W
  simp only [menu, grp, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, exists_eq_or_imp]
  rw [← and_or_left, or_assoc]
  exact and_congr_right fun _ => or_congr_right or_comm

theorem menu_disj (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n))
    {S : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∉ S) :
    Disjoint (menu Λ G S) (grp Λ G e) := by
  rw [Finset.disjoint_left]
  intro W h1 h2
  have h2' := (Finset.mem_filter.mp h2).2
  rcases (Finset.mem_filter.mp h1).2 with h | ⟨g, hg, h⟩
  · rw [h] at h2'; exact (Finset.singleton_nonempty e).ne_empty h2'.symm
  · rw [h] at h2'; exact he (Finset.singleton_inj.mp h2' ▸ hg)

/-- Two labels with the same unique defect share the two ends of that edge. -/
theorem grp_inter {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} {W W' : Finset (Fin n)}
    (hW : W ∈ grp Λ G e) (hW' : W' ∈ grp Λ G e) : ¬ Disjoint W W' := by
  have h1 : e ∈ edgesIn G W := by rw [(Finset.mem_filter.mp hW).2]; simp
  have h2 : e ∈ edgesIn G W' := by rw [(Finset.mem_filter.mp hW').2]; simp
  have h1' := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
  have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
  intro hd
  induction e with
  | mk x y => exact Finset.disjoint_left.mp hd (h1' x (by simp)) (h2' x (by simp))

theorem menu_sub (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n))
    (S : Finset (Sym2 (Fin n))) : menu Λ G S ⊆ Λ := Finset.filter_subset _ _

/-- Weights with prices: inserting `W` multiplies the weight by at most `e^{P_W} - 1`. -/
structure Priced (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ) (Λ : Finset (Finset (Fin n)))
    (P : Finset (Fin n) → ℝ) : Prop where
  pos : ∀ M, 0 < w M
  nonneg : ∀ W ∈ Λ, 0 ≤ P W
  ins : ∀ M ∈ matchingsIn m Λ, ∀ W ∈ Λ, (∀ U ∈ M, Disjoint U W) → M.card + 1 ≤ m →
    w (insert W M) ≤ (Real.exp (P W) - 1) * w M

theorem sum_exp_sub_one_le {β : Type*} (s : Finset β) (P : β → ℝ) (hP : ∀ b ∈ s, 0 ≤ P b) :
    ∑ b ∈ s, (Real.exp (P b) - 1) ≤ Real.exp (∑ b ∈ s, P b) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Real.exp_add]
    have h1 := ih fun c hc => hP c (Finset.mem_insert_of_mem hc)
    have h2 := Real.one_le_exp (hP b (Finset.mem_insert_self _ _))
    have h3 := Real.one_le_exp (Finset.sum_nonneg fun c hc => hP c (Finset.mem_insert_of_mem hc))
    nlinarith

/-- The many-to-one removal behind (160): inserting labels of defect `g` into the matchings of `𝓜`
gives total weight at most `(e^{u_g} - 1) ∑_{M ∈ 𝓜} w_M`. -/
theorem grp_sum_le {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) (G : SimpleGraph (Fin n))
    (g : Sym2 (Fin n)) {𝓜 : Finset (Finset (Finset (Fin n)))} (h𝓜 : 𝓜 ⊆ matchingsIn m Λ) :
    ∑ W ∈ grp Λ G g, ∑ M ∈ insb m 𝓜 W, w (insert W M)
      ≤ (Real.exp (defectPrice Λ G P g) - 1) * ∑ M ∈ 𝓜, w M := by
  have h0 : 0 ≤ ∑ M ∈ 𝓜, w M := Finset.sum_nonneg fun M _ => (H.pos M).le
  calc _ ≤ ∑ W ∈ grp Λ G g, (Real.exp (P W) - 1) * ∑ M ∈ 𝓜, w M := by
        refine Finset.sum_le_sum fun W hW => ?_
        have hWΛ := (Finset.mem_filter.mp hW).1
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun M hM => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => ?_)
        · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hM
          exact H.ins M (h𝓜 h1) W hWΛ h2 h3
        · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (H.nonneg W hWΛ))) (H.pos M).le
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (sum_exp_sub_one_le _ _ fun W hW => H.nonneg W (Finset.mem_filter.mp hW).1) h0

/-- `R₁(S)`, the matching sum over the artificial menu. -/
noncomputable def menuZ (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ) (Λ : Finset (Finset (Fin n)))
    (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n))) : ℝ := flZ m w (menu Λ G S)

theorem menuZ_insert (w : Finset (Finset (Fin n)) → ℝ) (G : SimpleGraph (Fin n))
    {S : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∉ S) :
    menuZ m w Λ G (insert e S) = menuZ m w Λ G S
      + ∑ W ∈ grp Λ G e, ∑ M ∈ insb m (matchingsIn m (menu Λ G S)) W, w (insert W M) := by
  unfold menuZ
  rw [menu_insert, flZ_group w _ _ (menu_disj Λ G he)
    fun W hW W' hW' _ => grp_inter hW hW']

/-- `0 ≤ Δ_e ≤ e^{u_e} - 1`, before division by `R₁(S) + B`. -/
theorem incr_le {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) (G : SimpleGraph (Fin n))
    {S : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∉ S) :
    0 ≤ menuZ m w Λ G (insert e S) - menuZ m w Λ G S ∧
    menuZ m w Λ G (insert e S) - menuZ m w Λ G S
      ≤ (Real.exp (defectPrice Λ G P e) - 1) * menuZ m w Λ G S := by
  rw [menuZ_insert w G he, add_sub_cancel_left]
  exact ⟨Finset.sum_nonneg fun W _ => Finset.sum_nonneg fun M _ => (H.pos _).le,
    grp_sum_le H G e (matchingsIn_mono_fl (menu_sub Λ G S))⟩

/-- **The link (160)**: `0 ≤ Δ_{eg} ≤ (e^{u_g} - 1) Δ_e`, before division by `R₁(S) + B`. -/
theorem link_le {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) (G : SimpleGraph (Fin n))
    {S : Finset (Sym2 (Fin n))} {e g : Sym2 (Fin n)} (hg : g ∉ S) (heg : e ≠ g) :
    0 ≤ menuZ m w Λ G (insert g (insert e S)) - menuZ m w Λ G (insert e S)
        - menuZ m w Λ G (insert g S) + menuZ m w Λ G S ∧
    menuZ m w Λ G (insert g (insert e S)) - menuZ m w Λ G (insert e S)
        - menuZ m w Λ G (insert g S) + menuZ m w Λ G S
      ≤ (Real.exp (defectPrice Λ G P g) - 1)
          * (menuZ m w Λ G (insert e S) - menuZ m w Λ G S) := by
  have hg' : g ∉ insert e S := by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => heg h.symm, hg⟩
  have hsub : matchingsIn m (menu Λ G S) ⊆ matchingsIn m (menu Λ G (insert e S)) :=
    matchingsIn_mono_fl (by rw [menu_insert]; exact Finset.subset_union_left)
  set 𝓢 := matchingsIn m (menu Λ G S)
  set 𝓑 := matchingsIn m (menu Λ G (insert e S))
  have e1 : ∀ W, ∑ M ∈ insb m 𝓑 W, w (insert W M)
      = ∑ M ∈ insb m (𝓑 \ 𝓢) W, w (insert W M) + ∑ M ∈ insb m 𝓢 W, w (insert W M) := by
    intro W
    rw [← Finset.sum_union]
    · congr 1
      unfold insb
      rw [← Finset.filter_union, Finset.sdiff_union_of_subset hsub]
    · exact Finset.disjoint_filter_filter Finset.sdiff_disjoint
  have e2 : ∑ M ∈ 𝓑 \ 𝓢, w M = menuZ m w Λ G (insert e S) - menuZ m w Λ G S := by
    rw [eq_sub_iff_add_eq]; exact Finset.sum_sdiff hsub
  have e3 : menuZ m w Λ G (insert g (insert e S)) - menuZ m w Λ G (insert e S)
        - menuZ m w Λ G (insert g S) + menuZ m w Λ G S
      = ∑ W ∈ grp Λ G g, ∑ M ∈ insb m (𝓑 \ 𝓢) W, w (insert W M) := by
    rw [menuZ_insert w G hg', menuZ_insert w G hg]
    have : ∑ W ∈ grp Λ G g, ∑ M ∈ insb m 𝓑 W, w (insert W M)
        = ∑ W ∈ grp Λ G g, ∑ M ∈ insb m (𝓑 \ 𝓢) W, w (insert W M)
          + ∑ W ∈ grp Λ G g, ∑ M ∈ insb m 𝓢 W, w (insert W M) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun W _ => e1 W
    rw [this]; ring
  rw [e3, ← e2]
  exact ⟨Finset.sum_nonneg fun W _ => Finset.sum_nonneg fun M _ => (H.pos _).le,
    grp_sum_le H G g (Finset.sdiff_subset.trans (matchingsIn_mono_fl (menu_sub Λ G _)))⟩

end Menu

/-! ### Part 9: The scalar inequality with constant `8` -/

/-- `|φ(0) - φ(x) - φ(y) + φ(x + y + z)| ≤ 6xy + 2z` for `φ(t) = (1 + t)^{-i}`, `i ∈ {1, 2}`. -/
theorem phi_mixed {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2) :
    |(((1 + y) ^ i)⁻¹ - ((1 + x + y + z) ^ i)⁻¹) - (1 - ((1 + x) ^ i)⁻¹)| ≤ 6 * (x * y) + 2 * z := by
  have hxy := mul_nonneg hx hy
  set p := (1 + x)⁻¹
  set q := (1 + y)⁻¹
  set r := (1 + x + y)⁻¹
  set t := (1 + x + y + z)⁻¹
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hr0 : 0 < r := by positivity
  have ht0 : 0 < t := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have htr : t ≤ r := inv_anti₀ (by positivity) (by linarith)
  have hpx : 1 - p = x * p := by simp only [p]; field_simp; ring
  have hqy : 1 - q = y * q := by simp only [q]; field_simp; ring
  have hrt : r - t = z * (r * t) := by simp only [r, t]; field_simp; ring
  have hrt1 : r - t ≤ z := by
    rw [hrt]; exact mul_le_of_le_one_right hz ((mul_le_of_le_one_right hr0.le (htr.trans hr1)).trans hr1)
  have hd : 1 - p - q + r = x * y * ((p * q) * (1 + r)) := by
    simp only [p, q, r]; field_simp; ring
  set δ := 1 - p - q + r
  have hδ0 : 0 ≤ δ := by rw [hd]; positivity
  have hpq : p * q ≤ 1 := (mul_le_of_le_one_right hp0.le hq1).trans hp1
  have hδ1 : δ ≤ 2 * (x * y) := by
    rw [hd]
    have : p * q * (1 + r) ≤ 1 * 2 := mul_le_mul hpq (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hpq2 : (1 - p) * (1 - q) ≤ x * y := by
    rw [hpx, hqy]
    calc x * p * (y * q) = x * y * (p * q) := by ring
      _ ≤ x * y := mul_le_of_le_one_right hxy hpq
  have hpq3 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  interval_cases i
  · simp only [pow_one]
    change |(q - t) - (1 - p)| ≤ _
    rw [abs_le]; constructor <;> linarith
  · have e : ∀ s : ℝ, (s ^ 2)⁻¹ = s⁻¹ ^ 2 := fun s => (inv_pow s 2).symm
    simp only [e]
    change |(q ^ 2 - t ^ 2) - (1 - p ^ 2)| ≤ _
    have h1 : 1 - p ^ 2 - q ^ 2 + r ^ 2 = 2 * ((1 - p) * (1 - q)) + δ * (r + (p + q - 1)) := by
      simp only [δ]; ring
    have h2 : 0 ≤ r ^ 2 - t ^ 2 ∧ r ^ 2 - t ^ 2 ≤ 2 * z := by
      have : r ^ 2 - t ^ 2 = (r - t) * (r + t) := by ring
      rw [this]
      exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
    have h3 : δ * (r + (p + q - 1)) ≤ δ * 2 := mul_le_mul_of_nonneg_left (by linarith) hδ0
    have h4 : -δ ≤ δ * (r + (p + q - 1)) := by nlinarith
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]

theorem exp_sub_one_le_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : Real.exp u - 1 ≤ 2 * u := by
  have h2 := Real.add_one_le_exp (-u)
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos u
  nlinarith

/-- `MixedHyp` from its clauses, stated with any decidable equality on the index type. -/
theorem MixedHyp.of_dec {ι : Type*} [inst : DecidableEq ι] {K : Finset ι → ℝ} {h : ι → ℝ} {C : ℝ}
    (pos : ∀ S, 0 < K S) (h0 : ∀ e, 0 ≤ h e) (h1 : ∀ e, h e ≤ 1) (hC : 0 ≤ C)
    (anti : ∀ S e, K (insert e S) ≤ K S) (step : ∀ S e, K S - K (insert e S) ≤ h e * K S)
    (mixed : ∀ S e g, e ≠ g →
      |(K (insert g S) - K (insert e (insert g S))) - (K S - K (insert e S))|
        ≤ C * h e * h g * K S) : MixedHyp K h C := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact ⟨pos, h0, h1, hC, anti, step, mixed⟩

/-- **Lemma 14.2, abstract form.** For a priced weight, the reciprocal `(R₁(S) + B)^{-i}`,
`i ∈ {1, 2}`, satisfies (154) and (156) with `h_e = min(1, 2u_e)` and constant `8`. -/
theorem recip_mixedHyp {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ : Finset (Finset (Fin n))}
    {P : Finset (Fin n) → ℝ} (H : Priced m w Λ P) (G : SimpleGraph (Fin n)) {B : ℝ} (hB : 0 < B)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    MixedHyp (recip m w Λ G B i) (hwt Λ G P) 8 := by
  have hu0 : ∀ e, 0 ≤ defectPrice Λ G P e := fun e =>
    Finset.sum_nonneg fun W hW => H.nonneg W (Finset.mem_filter.mp hW).1
  have hZ : ∀ S, 0 < menuZ m w Λ G S := fun S => flZ_pos H.pos _
  have hh0 : ∀ e, 0 ≤ hwt Λ G P e := fun e => le_min zero_le_one (by linarith [hu0 e])
  have hh1 : ∀ e, hwt Λ G P e ≤ 1 := fun e => min_le_left _ _
  have hK : ∀ S, recip m w Λ G B i S = ((menuZ m w Λ G S + B) ^ i)⁻¹ := fun S => rfl
  have hpos : ∀ S, 0 < recip m w Λ G B i S := fun S => by
    rw [hK]; have := hZ S; positivity
  -- relative form
  have hrel : ∀ S T, recip m w Λ G B i T = recip m w Λ G B i S
      * ((1 + (menuZ m w Λ G T - menuZ m w Λ G S) / (menuZ m w Λ G S + B)) ^ i)⁻¹ := by
    intro S T
    have h1 : 0 < menuZ m w Λ G S + B := by linarith [hZ S]
    rw [hK, hK, ← mul_inv, ← mul_pow]
    congr 3; field_simp; ring
  have hincr : ∀ S e, e ∉ S →
      0 ≤ (menuZ m w Λ G (insert e S) - menuZ m w Λ G S) / (menuZ m w Λ G S + B) ∧
      (menuZ m w Λ G (insert e S) - menuZ m w Λ G S) / (menuZ m w Λ G S + B)
        ≤ Real.exp (defectPrice Λ G P e) - 1 := by
    intro S e he
    have h1 : 0 < menuZ m w Λ G S + B := by linarith [hZ S]
    obtain ⟨h2, h3⟩ := incr_le H G he
    refine ⟨div_nonneg h2 h1.le, (div_le_iff₀ h1).mpr (h3.trans ?_)⟩
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [Real.one_le_exp (hu0 e)])
  have hanti : ∀ S e, recip m w Λ G B i (insert e S) ≤ recip m w Λ G B i S := by
    intro S e
    by_cases he : e ∈ S
    · rw [Finset.insert_eq_of_mem he]
    · rw [hrel S (insert e S)]
      exact mul_le_of_le_one_right (hpos S).le
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [(hincr S e he).1])))
  have hstep : ∀ S e, recip m w Λ G B i S - recip m w Λ G B i (insert e S)
      ≤ hwt Λ G P e * recip m w Λ G B i S := by
    intro S e
    by_cases he : e ∈ S
    · rw [Finset.insert_eq_of_mem he, sub_self]
      exact mul_nonneg (hh0 e) (hpos S).le
    · obtain ⟨h1, h2⟩ := hincr S e he
      rw [hrel S (insert e S)]
      set d := (menuZ m w Λ G (insert e S) - menuZ m w Λ G S) / (menuZ m w Λ G S + B)
      have hd : 0 < (1 + d) ^ i := by positivity
      have h3 : 1 - ((1 + d) ^ i)⁻¹ ≤ hwt Λ G P e := by
        refine le_min (by linarith [inv_pos.mpr hd]) ?_
        have h4 : (1 + d) ^ i ≤ Real.exp (2 * defectPrice Λ G P e) := by
          calc (1 + d) ^ i ≤ (1 + d) ^ 2 := pow_le_pow_right₀ (by linarith) hi2
            _ ≤ (Real.exp (defectPrice Λ G P e)) ^ 2 :=
                pow_le_pow_left₀ (by linarith) (by linarith) 2
            _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
        have h5 := inv_anti₀ hd h4
        rw [← Real.exp_neg] at h5
        linarith [Real.add_one_le_exp (-(2 * defectPrice Λ G P e))]
      nlinarith [hpos S]
  refine MixedHyp.of_dec hpos hh0 hh1 (by norm_num) hanti hstep ?_
  intro S e g heg
  have hKS := hpos S
  have hprod := mul_nonneg (hh0 e) (hh0 g)
  have hrhs : 0 ≤ 8 * hwt Λ G P e * hwt Λ G P g * recip m w Λ G B i S := by
    have := mul_nonneg hprod hKS.le; nlinarith
  by_cases he : e ∈ S
  · rw [Finset.insert_eq_of_mem he, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem he)]
    simpa using hrhs
  by_cases hg : g ∈ S
  · rw [Finset.insert_eq_of_mem hg]; simpa using hrhs
  have hcomm : insert e (insert g S) = insert g (insert e S) := Finset.insert_comm _ _ _
  by_cases hbig : 1 / 2 ≤ defectPrice Λ G P e ∨ 1 / 2 ≤ defectPrice Λ G P g
  · -- one of the weights is `1`: the one-step bound for the other pair suffices
    have a1 := hanti S e
    have a2 := hanti S g
    have a3 := hanti (insert g S) e
    have a4 := hanti (insert e S) g
    have b1 := hstep S e
    have b2 := hstep S g
    have b3 := hstep (insert g S) e
    have b4 := hstep (insert e S) g
    rw [← hcomm] at a4 b4
    have c3 := mul_le_mul_of_nonneg_left a2 (hh0 e)
    have c4 := mul_le_mul_of_nonneg_left a1 (hh0 g)
    rcases hbig with h | h
    · have h1 : hwt Λ G P e = 1 := min_eq_left (by linarith)
      rw [h1] at hrhs ⊢
      have := mul_nonneg (hh0 g) hKS.le
      rw [abs_le]; constructor <;> nlinarith
    · have h1 : hwt Λ G P g = 1 := min_eq_left (by linarith)
      rw [h1] at hrhs ⊢
      have := mul_nonneg (hh0 e) hKS.le
      rw [abs_le]; constructor <;> nlinarith
  · -- both prices are at most `1 / 2`: use the link
    rw [not_or, not_le, not_le] at hbig
    obtain ⟨hue, hug⟩ := hbig
    have hwe : hwt Λ G P e = 2 * defectPrice Λ G P e := min_eq_right (by linarith)
    have hwg : hwt Λ G P g = 2 * defectPrice Λ G P g := min_eq_right (by linarith)
    have hR : 0 < menuZ m w Λ G S + B := by linarith [hZ S]
    obtain ⟨x0, x1⟩ := hincr S e he
    obtain ⟨y0, y1⟩ := hincr S g hg
    obtain ⟨z0, z1⟩ := link_le H G hg heg
    have hx2 := x1.trans (exp_sub_one_le_two_mul (hu0 e) hue.le)
    have hy2 := y1.trans (exp_sub_one_le_two_mul (hu0 g) hug.le)
    have hg2 := exp_sub_one_le_two_mul (hu0 g) hug.le
    rw [← hwe] at hx2
    rw [← hwg] at hy2 hg2
    set x := (menuZ m w Λ G (insert e S) - menuZ m w Λ G S) / (menuZ m w Λ G S + B) with hxdef
    set y := (menuZ m w Λ G (insert g S) - menuZ m w Λ G S) / (menuZ m w Λ G S + B) with hydef
    set z := (menuZ m w Λ G (insert g (insert e S)) - menuZ m w Λ G (insert e S)
        - menuZ m w Λ G (insert g S) + menuZ m w Λ G S) / (menuZ m w Λ G S + B) with hzdef
    have hz0 : 0 ≤ z := div_nonneg z0 hR.le
    have hz1 : z ≤ hwt Λ G P e * hwt Λ G P g := by
      calc z ≤ (Real.exp (defectPrice Λ G P g) - 1) * x := by
            rw [hzdef, hxdef, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right z1 hR.le
        _ ≤ hwt Λ G P g * hwt Λ G P e := mul_le_mul hg2 hx2 x0 (hh0 g)
        _ = _ := mul_comm _ _
    have hxyz : 1 + (menuZ m w Λ G (insert e (insert g S)) - menuZ m w Λ G S)
        / (menuZ m w Λ G S + B) = 1 + x + y + z := by
      rw [hcomm, hxdef, hydef, hzdef]; field_simp; ring
    rw [hrel S (insert g S), hrel S (insert e S), hrel S (insert e (insert g S)), hxyz]
    have h1 := phi_mixed x0 y0 hz0 hi1 hi2
    have h2 : 6 * (x * y) + 2 * z ≤ 8 * (hwt Λ G P e * hwt Λ G P g) := by
      have := mul_le_mul hx2 hy2 y0 (hh0 e)
      linarith
    have e1 : ∀ k a b c : ℝ, k * a - k * b - (k - k * c) = k * (a - b - (1 - c)) :=
      fun k a b c => by ring
    rw [e1, abs_mul, abs_of_pos hKS]
    calc _ ≤ recip m w Λ G B i S * (8 * (hwt Λ G P e * hwt Λ G P g)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hKS.le
      _ = _ := by ring

/-! ### Part 10: The corridor weights are priced -/

theorem matchingVerts_card_le {n a : ℕ} {M : Finset (Finset (Fin n))} (hM : ∀ W ∈ M, W.card ≤ a) :
    (matchingVerts M).card ≤ a * M.card := by
  unfold matchingVerts
  refine Finset.card_biUnion_le.trans ?_
  calc _ ≤ ∑ _W ∈ M, a := Finset.sum_le_sum hM
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Lemma 13.2 in the form used here: the corridor weights are priced by `price`. -/
theorem priced_wt {n k : ℕ} {p : ℝ} (H : SaddleFacts n k p) (hm : m0 n p ≤ mStar n p) :
    Priced (m0 n p) (wt n k p) (labels n (v3ACut n p)) (fun W => price n k p W.card) where
  pos := wt_pos n k p
  nonneg W hW := by
    refine (H.priceL W.card ?_).1
    rcases mem_labels.mp hW with h | h | h <;> simp [h]
  ins M hM W hW hdis hcard := by
    obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
    have hM' : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) :=
      mem_matchingsIn_iff.mpr ⟨hMΛ, hMd, hMc.trans hm⟩
    obtain ⟨h1, h2⟩ := H.insert M hM' W hW hdis (hcard.trans hm)
    set a := v3ACut n p
    set u := W.card
    have hua : u ≤ a := card_le_of_mem_labels hW
    have hwM := wt_pos n k p M
    have hρ : 0 ≤ rho n k p u := by
      have h3 := h1.trans h2
      by_contra h
      rw [not_le] at h
      nlinarith
    have hroom : 2 * (a * (m0 n p + 1)) ≤ n := H.room.1
    have hVM : (matchingVerts M).card ≤ a * m0 n p :=
      (matchingVerts_card_le fun W hW => card_le_of_mem_labels (hMΛ hW)).trans
        (Nat.mul_le_mul_left _ hMc)
    have hsz : u ≤ n - a * m0 n p := by
      have : a * (m0 n p + 1) = a * m0 n p + a := by ring
      omega
    have hd1 : (0 : ℝ) < ((n - a * m0 n p).descFactorial u : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hsz
    have hd2 : (0 : ℝ) < (n.descFactorial u : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (hsz.trans (Nat.sub_le _ _))
    have hQ0 : 0 < Qfit n (n - a * m0 n p) u := div_pos hd1 hd2
    have hQle : Qfit n (n - a * m0 n p) u ≤ Qfit n (n - (matchingVerts M).card) u := by
      refine div_le_div_of_nonneg_right ?_ hd2.le
      exact_mod_cast Nat.descFactorial_le u (by omega)
    have hexp : Real.exp (price n k p u) - 1
        = 2 * rho n k p u * (Qfit n (n - a * m0 n p) u)⁻¹ := by
      unfold price
      rw [Real.exp_log (by positivity)]; ring
    change wt n k p (insert W M) ≤ (Real.exp (price n k p u) - 1) * wt n k p M
    rw [hexp]
    have h3 : Qfit n (n - a * m0 n p) u * wt n k p (insert W M)
        ≤ 2 * rho n k p u * wt n k p M :=
      (mul_le_mul_of_nonneg_right hQle (wt_pos n k p _).le).trans h2
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hQ0, mul_comm]
    exact h3

/-- **Seam of module 2** (Lemma 14.2). -/
theorem seamMixed : SeamMixed := fun _ _ _ H hm G _ _ hB hi1 hi2 =>
  recip_mixedHyp (priced_wt H hm) G hB hi1 hi2

/-- **Lemmas 14.1 and 14.2 together**: the replacement applied to `(R₁(S) + B)^{-i}` for the
corridor weights, with the constant `C_mix = 8`. -/
theorem menu_two_row_replace {n k : ℕ} {p : ℝ} (H : SaddleFacts n k p) (hm : m0 n p ≤ mStar n p)
    (G : SimpleGraph (Fin n)) {B : ℝ} (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    {β κ' : Type*} [Fintype α] [Fintype β] {R₁ : Row (Sym2 (Fin n)) α κ}
    {R₂ : Row (Sym2 (Fin n)) β κ'} {a₁ a₂ : ℕ} {Δ₁ Δ₂ : ℝ}
    (H₁ : R₁.Small a₁ Δ₁ (hwt (labels n (v3ACut n p)) G fun W => price n k p W.card))
    (H₂ : R₂.Small a₂ Δ₂ (hwt (labels n (v3ACut n p)) G fun W => price n k p W.card))
    (𝒯 : Finset (Finset (Sym2 (Fin n)))) (μ : Finset (Sym2 (Fin n)) → ℝ)
    (hμ : ∀ T ∈ 𝒯, 0 ≤ μ T) :
    let K := recip (m0 n p) (wt n k p) (labels n (v3ACut n p)) G B i
    let h := hwt (labels n (v3ACut n p)) G fun W => price n k p W.card
    (1 - (rowErr R₁ a₁ Δ₁ 8 h R₁.act + rowErr R₂ a₂ Δ₂ 8 h R₂.act)) * bitExp R₁ R₂ 𝒯 μ K
        ≤ hitExp R₁ R₂ ∅ ∅ 𝒯 μ K ∧
    hitExp R₁ R₂ ∅ ∅ 𝒯 μ K
        ≤ Real.exp (rowErr R₁ a₁ Δ₁ 8 h R₁.act + rowErr R₂ a₂ Δ₂ 8 h R₂.act)
          * bitExp R₁ R₂ 𝒯 μ K :=
  two_row_replace H₁ H₂ (seamMixed n k p H hm G B i hB hi1 hi2) 𝒯 μ hμ

end ChiGnpE2E.Corr
