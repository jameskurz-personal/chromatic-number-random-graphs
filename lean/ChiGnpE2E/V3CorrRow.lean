module

public import ChiGnpE2E.V3CorrOverlap
public import ChiGnpE2E.V3TwoLayerPairs
import Mathlib.Tactic

/-!
# Random Colorings as Rows (`V3CorrRow`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

A uniform coloring of a vertex set `V` with given class sizes is a fixed coloring `f` composed with a
uniform permutation `π` of `V`. In the terms of Section 14.1 of Paper 13 v4, `π` is a row whose names
are the vertices of `V`, whose slots are the vertices in the classes of `f`, and whose hits are the
pairs inside the classes `Cl f π`.

* `hits_eq`, `marg_eq'`: hits and their marginal probability.
* `avgHC_perm`: averaging over all colorings is the same as averaging over permutations.
* `real_prob`: the probability that given disjoint sets lie in given classes.
* `event_pin`: an event that depends on few names is nearly independent of a functional with small
  decrements.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: The row of a coloring -/

/-- The matchings with at most `m₀` labels. -/
noncomputable abbrev Mt (n : ℕ) (p : ℝ) : Finset (Finset (Finset (Fin n))) :=
  matchingsIn (m0 n p) (labels n (v3ACut n p))

/-- `f` colors `V`: disjoint classes that cover `V`. -/
structure Blk {n l : ℕ} (V : Finset (Fin n)) (f : Fin l → Finset (Fin n)) : Prop where
  sub : ∀ c, f c ⊆ V
  dis : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)
  cov : ∀ x ∈ V, ∃ c, x ∈ f c

variable {n l : ℕ} {V : Finset (Fin n)} {f : Fin l → Finset (Fin n)}

/-- The names and slots of a row: the vertices of `V`. -/
@[ext] structure Nm {n : ℕ} (V : Finset (Fin n)) where
  /-- the vertex -/
  val : Fin n
  /-- it lies in `V` -/
  mem : val ∈ V

/-- `Nm V` is the subtype of `V`. -/
def Nm.eqv {n : ℕ} (V : Finset (Fin n)) : Nm V ≃ ↥V where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance {n : ℕ} (V : Finset (Fin n)) : Fintype (Nm V) := Fintype.ofEquiv _ (Nm.eqv V).symm

theorem card_Nm {n : ℕ} (V : Finset (Fin n)) : Fintype.card (Nm V) = V.card := by
  rw [Fintype.card_congr (Nm.eqv V), Fintype.card_coe]

/-- Names of classes: the set of indices of the classes that contain a slot (a singleton). -/
@[ext] structure Kl (l : ℕ) where
  /-- the indices -/
  idx : Finset (Fin l)

/-- The row of `f`: tests are the pairs inside `V`. -/
noncomputable def prow (V : Finset (Fin n)) (hV : V.Nonempty) (f : Fin l → Finset (Fin n)) :
    Row (Sym2 (Fin n)) (Nm V) (Kl l) where
  act := indepEdges V
  fst e := if h : (Quot.out e).1 ∈ V then ⟨_, h⟩ else ⟨hV.choose, hV.choose_spec⟩
  snd e := if h : (Quot.out e).2 ∈ V then ⟨_, h⟩ else ⟨hV.choose, hV.choose_spec⟩
  cls s := ⟨Finset.univ.filter fun c => s.val ∈ f c⟩

/-- The class `c` after the permutation: names whose slot lies in `f c`. -/
noncomputable def Cl (f : Fin l → Finset (Fin n)) (π : Equiv.Perm (Nm V)) (c : Fin l) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ h : x ∈ V, (π ⟨x, h⟩).val ∈ f c

theorem mem_Cl {π : Equiv.Perm (Nm V)} {c : Fin l} {x : Fin n} :
    x ∈ Cl f π c ↔ ∃ h : x ∈ V, (π ⟨x, h⟩).val ∈ f c := by simp [Cl]

theorem prow_names (hV : V.Nonempty) (f : Fin l → Finset (Fin n)) {e : Sym2 (Fin n)}
    (he : e ∈ indepEdges V) :
    s(((prow V hV f).fst e).val, ((prow V hV f).snd e).val) = e ∧
      (prow V hV f).fst e ≠ (prow V hV f).snd e := by
  have h1 : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
  have h2 := h1.symm ▸ he
  obtain ⟨h3, h4, h5⟩ := mem_iE.mp h2
  have e1 : (prow V hV f).fst e = ⟨(Quot.out e).1, h4⟩ := by simp [prow, h4]
  have e2 : (prow V hV f).snd e = ⟨(Quot.out e).2, h5⟩ := by simp [prow, h5]
  rw [e1, e2]
  exact ⟨h1, fun h => h3 (congrArg Nm.val h)⟩

theorem cls_eq (B : Blk V f) (hV : V.Nonempty) (s t : Nm V) :
    (prow V hV f).cls s = (prow V hV f).cls t ↔ ∃ c, s.val ∈ f c ∧ t.val ∈ f c := by
  simp only [prow, Kl.mk.injEq]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := B.cov s.val s.mem
    have : c ∈ Finset.univ.filter fun c => t.val ∈ f c := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    exact ⟨c, hc, (Finset.mem_filter.mp this).2⟩
  · rintro ⟨c, h1, h2⟩
    have key : ∀ (u : Fin n), u ∈ f c → (Finset.univ.filter fun d => u ∈ f d) = {c} := fun u hu => by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => ?_, fun h => h ▸ hu⟩
      by_contra hne
      exact Finset.disjoint_left.mp (B.dis d c hne) h hu
    rw [key s.val h1, key t.val h2]

theorem mem_cE {g : Fin l → Finset (Fin n)} {u v : Fin n} :
    s(u, v) ∈ coloringEdges g ↔ ∃ c, u ≠ v ∧ u ∈ g c ∧ v ∈ g c := by
  simp [coloringEdges, mem_iE]

/-- The hits are the pairs inside the permuted classes. -/
theorem hits_eq (B : Blk V f) (hV : V.Nonempty) (π : Equiv.Perm (Nm V)) :
    (prow V hV f).hits (prow V hV f).act π = coloringEdges (Cl f π) := by
  ext e
  rw [Row.mem_hits]
  constructor
  · rintro ⟨he, h⟩
    obtain ⟨h1, h2⟩ := prow_names hV f he
    obtain ⟨c, h3, h4⟩ := (cls_eq B hV _ _).mp h
    rw [← h1]
    exact mem_cE.mpr ⟨c, fun h => h2 (Nm.ext h), mem_Cl.mpr ⟨Nm.mem _, h3⟩,
      mem_Cl.mpr ⟨Nm.mem _, h4⟩⟩
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨c, h1, h2, h3⟩ := mem_cE.mp he
      obtain ⟨hu, h2⟩ := mem_Cl.mp h2
      obtain ⟨hv, h3⟩ := mem_Cl.mp h3
      have he : s(u, v) ∈ indepEdges V := mem_iE.mpr ⟨h1, hu, hv⟩
      refine ⟨he, (cls_eq B hV _ _).mpr ⟨c, ?_⟩⟩
      obtain ⟨h4, -⟩ := prow_names hV f he
      rcases Sym2.eq_iff.mp h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · have e1 : (prow V hV f).fst s(u, v) = ⟨u, hu⟩ := Nm.ext h5
        have e2 : (prow V hV f).snd s(u, v) = ⟨v, hv⟩ := Nm.ext h6
        rw [e1, e2]; exact ⟨h2, h3⟩
      · have e1 : (prow V hV f).fst s(u, v) = ⟨v, hv⟩ := Nm.ext h5
        have e2 : (prow V hV f).snd s(u, v) = ⟨u, hu⟩ := Nm.ext h6
        rw [e1, e2]; exact ⟨h3, h2⟩

theorem card_Cl (B : Blk V f) (π : Equiv.Perm (Nm V)) (c : Fin l) : (Cl f π c).card = (f c).card := by
  refine Finset.card_bij (fun x hx => (π ⟨x, (mem_Cl.mp hx).choose⟩).val) ?_ ?_ ?_
  · intro x hx; exact (mem_Cl.mp hx).choose_spec
  · intro x hx y hy h
    exact congrArg Nm.val (π.injective (Nm.ext h))
  · intro y hy
    have hyV := B.sub c hy
    have e0 : (⟨(π.symm ⟨y, hyV⟩).val, (π.symm ⟨y, hyV⟩).mem⟩ : Nm V) = π.symm ⟨y, hyV⟩ := rfl
    exact ⟨(π.symm ⟨y, hyV⟩).val, mem_Cl.mpr ⟨Nm.mem _, by rw [e0, Equiv.apply_symm_apply]; exact hy⟩,
      by rw [e0, Equiv.apply_symm_apply]⟩

theorem blk_Cl (B : Blk V f) (π : Equiv.Perm (Nm V)) : Blk V (Cl f π) where
  sub c x hx := (mem_Cl.mp hx).choose
  dis c₁ c₂ h := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨a1, b1⟩ := mem_Cl.mp h1
    obtain ⟨a2, b2⟩ := mem_Cl.mp h2
    exact Finset.disjoint_left.mp (B.dis c₁ c₂ h) b1 b2
  cov x hx := by
    obtain ⟨c, hc⟩ := B.cov _ (π ⟨x, hx⟩).mem
    exact ⟨c, mem_Cl.mpr ⟨hx, hc⟩⟩

theorem card_cE (B : Blk V f) : (coloringEdges f).card = ∑ c, (f c).card.choose 2 := by
  unfold coloringEdges
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun c _ => card_indepEdges _
  · intro c _ d _ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ u v => exact Finset.disjoint_left.mp (B.dis c d hne) (mem_iE.mp he1).2.1 (mem_iE.mp he2).2.1

theorem card_cE_Cl (B : Blk V f) (π : Equiv.Perm (Nm V)) :
    (coloringEdges (Cl f π)).card = (coloringEdges f).card := by
  rw [card_cE (blk_Cl B π), card_cE B]; exact Finset.sum_congr rfl fun c _ => by rw [card_Cl B]

/-- The marginal probability of a hit, times the number of ordered pairs. -/
theorem marg_eq' (B : Blk V f) (hV : V.Nonempty) :
    (prow V hV f).marg = 2 * ((coloringEdges f).card : ℝ) / ((V.card : ℝ) * ((V.card : ℝ) - 1)) := by
  unfold Row.marg
  rw [card_Nm]
  congr 1
  have h1 : (Finset.univ.filter fun s : Nm V × Nm V =>
      s.1 ≠ s.2 ∧ (prow V hV f).cls s.1 = (prow V hV f).cls s.2).card
      = (Finset.univ.biUnion fun c => (f c).offDiag).card := by
    refine Finset.card_bij (fun s _ => (s.1.val, s.2.val)) ?_ ?_ ?_
    · intro s hs
      obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hs
      obtain ⟨c, h4, h5⟩ := (cls_eq B hV _ _).mp h3
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_offDiag.mpr
        ⟨h4, h5, fun h => h2 (Nm.ext h)⟩⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext (Nm.ext h1) (Nm.ext h2)
    · rintro ⟨x, y⟩ h
      obtain ⟨c, -, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp h
      exact ⟨(⟨x, B.sub c h1⟩, ⟨y, B.sub c h2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => h3 (congrArg Nm.val h), (cls_eq B hV _ _).mpr ⟨c, h1, h2⟩⟩, rfl⟩
  rw [h1, Finset.card_biUnion]
  · rw [card_cE B]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_choose_two]; push_cast; ring
  · intro c _ d _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨x, y⟩ h1 h2
    exact Finset.disjoint_left.mp (B.dis c d hne) (Finset.mem_offDiag.mp h1).1 (Finset.mem_offDiag.mp h2).1

/-- Admissibility of the row of a coloring. -/
theorem prow_ok (B : Blk V f) (hV : V.Nonempty) {a : ℕ} (ha : ∀ c, (f c).card ≤ a) {Δ : ℝ}
    {h : Sym2 (Fin n) → ℝ}
    (hd : ∀ v ∈ V, ∑ e ∈ (indepEdges V).filter (fun e => v ∈ e), h e ≤ Δ) :
    (prow V hV f).Ok a Δ h where
  ne g hg := (prow_names hV f hg).2
  inj g hg g' hg' h := by
    rw [← (prow_names hV f hg).1, ← (prow_names hV f hg').1]
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact Sym2.eq_swap
  size C := by
    by_cases hne : (Finset.univ.filter fun s => (prow V hV f).cls s = C).Nonempty
    · obtain ⟨s, hs⟩ := hne
      have hs := (Finset.mem_filter.mp hs).2
      obtain ⟨c, hc⟩ := B.cov s.val s.mem
      refine le_trans ?_ (ha c)
      refine Finset.card_le_card_of_injOn (fun t : Nm V => t.val) ?_ fun _ _ _ _ h => Nm.ext h
      intro t ht
      have ht := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      obtain ⟨d, h1, h2⟩ := (cls_eq B hV s t).mp (hs.trans ht.symm)
      have : d = c := by
        by_contra hne; exact Finset.disjoint_left.mp (B.dis d c hne) h1 hc
      exact Finset.mem_coe.mpr (this ▸ h2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  deg x := by
    refine le_trans (le_of_eq ?_) (hd x.val x.mem)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter]
    refine and_congr_right fun he => ?_
    obtain ⟨h1, -⟩ := prow_names hV f he
    constructor
    · rintro (h | h)
      · rw [← h1, ← h]; exact Sym2.mem_mk_left _ _
      · rw [← h1, ← h]; exact Sym2.mem_mk_right _ _
    · intro h
      rw [← h1] at h
      rcases Sym2.mem_iff.mp h with h | h
      · exact Or.inl (Nm.ext h.symm)
      · exact Or.inr (Nm.ext h.symm)

/-! ### Part 2: Averages over colorings and over permutations -/

theorem Cl_perm (B : Blk V f) (π : Equiv.Perm (Nm V)) :
    Cl f π = permActHist (Equiv.Perm.ofSubtype ((Nm.eqv V).permCongr π))⁻¹ f := by
  set ρ := (Nm.eqv V).permCongr π with hρ
  funext c; ext x
  rw [mem_Cl]
  have h0 : x ∈ permActHist (Equiv.Perm.ofSubtype ρ)⁻¹ f c ↔ Equiv.Perm.ofSubtype ρ x ∈ f c := by
    unfold permActHist
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, h⟩
      have : Equiv.Perm.ofSubtype ρ x = y := by rw [← h]; simp
      rw [this]; exact hy
    · intro h; exact ⟨_, h, by simp⟩
  rw [h0]
  by_cases hx : x ∈ V
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
    exact ⟨fun ⟨h, _⟩ => absurd h hx, fun h => absurd (B.sub c h) hx⟩

theorem pinned_empty {α : Type*} [Fintype α] : pinned (∅ : Finset (α × α)) = Finset.univ := by
  ext π; simp [mem_pinned]

/-- Averages over permutations of `V` as sums over permutations of `[n]` fixing the complement. -/
theorem pavg_sym (B : Blk V f) (Φ : (Fin l → Finset (Fin n)) → ℝ) :
    ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ x ∉ V, g x = x),
        Φ (permActHist g f) = (V.card.factorial : ℝ) * pavg ∅ (fun π : Equiv.Perm (Nm V) => Φ (Cl f π)) := by
  have h1 : ((pinned (∅ : Finset (Nm V × Nm V))).card : ℝ) = V.card.factorial := by
    rw [pinned_empty, Finset.card_univ, Fintype.card_perm, card_Nm]
  unfold pavg
  rw [h1, mul_div_cancel₀ _ (by exact_mod_cast V.card.factorial_ne_zero), pinned_empty]
  symm
  refine Finset.sum_bij (fun π _ => (Equiv.Perm.ofSubtype ((Nm.eqv V).permCongr π))⁻¹) ?_ ?_ ?_ ?_
  · intro π _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
  · intro π _ σ _ h
    exact (Nm.eqv V).permCongr.injective (Equiv.Perm.ofSubtype_injective (inv_injective h))
  · intro g hg
    have hg := (Finset.mem_filter.mp hg).2
    have h2 : ∀ x, x ∈ V ↔ g⁻¹ x ∈ V := by
      intro x
      constructor
      · intro hx; by_contra h
        have := hg _ h
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
        exact h (this ▸ hx)
      · intro hx; by_contra h
        have : g⁻¹ x = x := by rw [Equiv.Perm.inv_eq_iff_eq, hg x h]
        exact h (this ▸ hx)
    refine ⟨(Nm.eqv V).permCongr.symm ((g⁻¹).subtypePerm fun x => (h2 x).symm), Finset.mem_univ _, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.Perm.ofSubtype_subtypePerm, inv_inv]
    intro x hx; by_contra h
    exact hx (by rw [Equiv.Perm.inv_eq_iff_eq, hg x h])
  · intro π _; rw [Cl_perm B]

theorem hc_blk {supp : Finset ℕ} {m : ℕ → ℕ} (hf : f ∈ histColorings V l supp m) : Blk V f := by
  obtain ⟨h1, h2, h3, -, -⟩ := (Finset.mem_filter.mp hf).2
  refine ⟨h1, h2, fun x hx => ?_⟩
  rw [← h3] at hx
  obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hx
  exact ⟨c, hc⟩

/-- Average over all colorings of `V` with histogram `m`. -/
noncomputable def avgHC (V : Finset (Fin n)) (l : ℕ) (supp : Finset ℕ) (m : ℕ → ℕ)
    (Φ : (Fin l → Finset (Fin n)) → ℝ) : ℝ :=
  (∑ f ∈ histColorings V l supp m, Φ f) / ((histColorings V l supp m).card : ℝ)

theorem avgHC_perm (supp : Finset ℕ) (m : ℕ → ℕ) (Φ : (Fin l → Finset (Fin n)) → ℝ) :
    avgHC V l supp m Φ
      = avgHC V l supp m (fun f => pavg ∅ (fun π : Equiv.Perm (Nm V) => Φ (Cl f π))) := by
  have h := avg_histColorings_eq_avg_sym (l := l) V supp m Φ
  dsimp only at h
  rw [card_symV_eq_factorial, Finset.sum_congr rfl fun f hf => pavg_sym (hc_blk hf) Φ, ← Finset.mul_sum] at h
  have h2 := mul_left_cancel₀ (by exact_mod_cast V.card.factorial_ne_zero) h
  unfold avgHC; rw [h2]

theorem avgHC_mono {supp : Finset ℕ} {m : ℕ → ℕ} {Φ Ψ : (Fin l → Finset (Fin n)) → ℝ}
    (h : ∀ f ∈ histColorings V l supp m, Φ f ≤ Ψ f) : avgHC V l supp m Φ ≤ avgHC V l supp m Ψ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem avgHC_congr {supp : Finset ℕ} {m : ℕ → ℕ} {Φ Ψ : (Fin l → Finset (Fin n)) → ℝ}
    (h : ∀ f ∈ histColorings V l supp m, Φ f = Ψ f) : avgHC V l supp m Φ = avgHC V l supp m Ψ := by
  unfold avgHC; rw [Finset.sum_congr rfl h]

theorem avgHC_const {supp : Finset ℕ} {m : ℕ → ℕ} (hne : (histColorings V l supp m).Nonempty) (c : ℝ) :
    avgHC V l supp m (fun _ => c) = c := by
  unfold avgHC
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast hne.card_pos.ne'

theorem avgHC_mul {supp : Finset ℕ} {m : ℕ → ℕ} (c : ℝ) (Φ : (Fin l → Finset (Fin n)) → ℝ) :
    avgHC V l supp m (fun f => c * Φ f) = c * avgHC V l supp m Φ := by
  unfold avgHC; rw [← Finset.mul_sum, mul_div_assoc]

theorem avgHC_nonneg {supp : Finset ℕ} {m : ℕ → ℕ} {Φ : (Fin l → Finset (Fin n)) → ℝ}
    (h : ∀ f ∈ histColorings V l supp m, 0 ≤ Φ f) : 0 ≤ avgHC V l supp m Φ :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

/-! ### Part 3: Realisation probabilities -/

/-- The probability that the disjoint sets `T x` lie in the classes `y x`. -/
theorem real_prob (B : Blk V f) {κ : Type} [Fintype κ] (y : κ → Fin l) (T : κ → Finset (Fin n))
    (hT : ∀ x x', x ≠ x' → Disjoint (T x) (T x')) :
    pavg ∅ (fun π : Equiv.Perm (Nm V) => if ∀ x, T x ⊆ Cl f π (y x) then (1 : ℝ) else 0)
      ≤ (∏ x, ((f (y x)).card.descFactorial (T x).card : ℝ)) / (V.card.descFactorial (∑ x, (T x).card) : ℝ) := by
  have h := pavg_sym B (fun g => if ∀ x, T x ⊆ g (y x) then (1 : ℝ) else 0)
  obtain ⟨h1, h2⟩ := pairs_spec_count_le B.sub y T hT
  set F := ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π => ∀ u ∉ V, π u = u).filter
        fun π => ∀ x, T x ⊆ permActHist π f (y x) with hF
  have h3 : ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ x ∉ V, g x = x),
      (if ∀ x, T x ⊆ permActHist g f (y x) then (1 : ℝ) else 0) = F.card := by
    rw [← Finset.sum_filter]; simp [hF]
  rw [h3] at h
  have hfac : (0 : ℝ) < V.card.factorial := by exact_mod_cast V.card.factorial_pos
  have h4 : pavg ∅ (fun π : Equiv.Perm (Nm V) => if ∀ x, T x ⊆ Cl f π (y x) then (1 : ℝ) else 0)
      = F.card / V.card.factorial := by
    rw [eq_div_iff hfac.ne', mul_comm]; exact h.symm
  rw [h4]
  by_cases hne : F.Nonempty
  · have h5 := h2 hne
    have h6 := Nat.factorial_mul_descFactorial h5
    have h7 : (0 : ℝ) < (V.card.descFactorial (∑ x, (T x).card) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at h6; exact V.card.factorial_ne_zero h6.symm
    rw [div_le_div_iff₀ hfac h7]
    have h8 : (F.card : ℝ) ≤ (∏ x, ((f (y x)).card.descFactorial (T x).card : ℝ))
        * ((V.card - ∑ x, (T x).card).factorial : ℝ) := by exact_mod_cast h1
    have h9 : ((V.card - ∑ x, (T x).card).factorial : ℝ) * (V.card.descFactorial (∑ x, (T x).card) : ℝ)
        = V.card.factorial := by exact_mod_cast h6
    calc _ ≤ (∏ x, ((f (y x)).card.descFactorial (T x).card : ℝ))
        * ((V.card - ∑ x, (T x).card).factorial : ℝ) * (V.card.descFactorial (∑ x, (T x).card) : ℝ) := by
          gcongr
      _ = _ := by rw [mul_assoc, h9]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-! ### Part 4: Events on few names -/

/-- If `F` has pinned averages at most `Cst` once all names of `X` are pinned, then `F` averages to at
most `Cst` against any nonnegative function of the slots of `X`. -/
theorem event_avg {α : Type*} [Fintype α] {X : Finset α} {F g : Equiv.Perm α → ℝ} {Cst : ℝ}
    (hg : ∀ π, 0 ≤ g π) (hmeas : ∀ π π' : Equiv.Perm α, (∀ x ∈ X, π x = π' x) → g π = g π')
    (hF : ∀ P : Finset (α × α), Compat P → pnames P = X → pavg P F ≤ Cst) :
    pavg ∅ (fun π => g π * F π) ≤ Cst * pavg ∅ g := by
  have key : ∀ N : ℕ, ∀ P : Finset (α × α), Compat P → pnames P ⊆ X → (X \ pnames P).card = N →
      pavg P (fun π => g π * F π) ≤ Cst * pavg P g := by
    intro N
    induction N with
    | zero =>
      intro P hP hPX h0
      have hPX' : pnames P = X := Finset.Subset.antisymm hPX
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
      obtain ⟨π₀, hπ₀⟩ := Finset.card_pos.mp (by exact_mod_cast pinned_pos hP : 0 < (pinned P).card)
      have hconst : ∀ π ∈ pinned P, g π = g π₀ := fun π hπ => hmeas _ _ fun x hx => by
        rw [← hPX'] at hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        rw [mem_pinned.mp hπ c hc, mem_pinned.mp hπ₀ c hc]
      rw [pavg_congr (g := fun π => g π₀ * F π) fun π hπ => by rw [hconst π hπ], pavg_const_mul,
        pavg_congr hconst, pavg_const hP, mul_comm]
      exact mul_le_mul_of_nonneg_right (hF P hP hPX') (hg _)
    | succ N ih =>
      intro P hP hPX hc
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (X \ pnames P).card)
      obtain ⟨hxX, hxP⟩ := Finset.mem_sdiff.mp hx
      rw [pavg_split hP hxP, pavg_split hP hxP, mul_div_assoc', Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s hs => ?_) (room_pos hP hxP).le
      have hs := (Finset.mem_sdiff.mp hs).2
      refine ih _ (compat_insert hP hxP hs) ?_ ?_
      · rw [pnames_insert]; exact Finset.insert_subset hxX hPX
      · rw [pnames_insert, Finset.sdiff_insert, Finset.card_erase_of_mem hx, hc]; rfl
  exact key _ ∅ compat_empty (by simp [pnames]) rfl

/-- Events on few names are nearly independent of `K` along one row. -/
theorem event_pin {ι α κ : Type*} [Fintype α] {R : Row ι α κ} {a : ℕ} {Δ C : ℝ}
    {h : ι → ℝ} {K : Finset ι → ℝ} (HR : R.Small a Δ h) (HK : MixedHyp K h C) {X : Finset α} {r : ℝ}
    (hr0 : (X.card : ℝ) ≤ r) (hr1 : r < Fintype.card α) (hr2 : 4 * (r * (a * Δ)) ≤ (Fintype.card α : ℝ) - r)
    {g : Equiv.Perm α → ℝ} (hg : ∀ π, 0 ≤ g π)
    (hmeas : ∀ π π' : Equiv.Perm α, (∀ x ∈ X, π x = π' x) → g π = g π') :
    pavg ∅ (fun π => g π * K (R.hits R.act π))
      ≤ (1 + 4 * (r * (a * Δ)) / ((Fintype.card α : ℝ) - r)) * pavg ∅ (fun π => K (R.hits R.act π))
        * pavg ∅ g := by
  have hroom := HR.room
  have : Nonempty α := by
    refine Fintype.card_pos_iff.mp ?_
    have : (0 : ℝ) < Fintype.card α := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    exact_mod_cast this
  have h0 : 0 ≤ (a * Δ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (HR.toOk.delta_nonneg HK.h0)
  refine event_avg hg hmeas fun P hP hPX => ?_
  have hc : (P.card : ℝ) = X.card := by
    rw [← hPX]; unfold pnames; rw [Finset.card_image_of_injOn hP.1]
  have hc' : (P.card : ℝ) ≤ r := hc ▸ hr0
  refine (pin_removal HR HK P hP (hc'.trans_lt hr1) (by nlinarith)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pavg_nonneg fun π _ => (HK.pos _).le)
  have h1 : (P.card : ℝ) * (a * Δ) ≤ r * (a * Δ) := by gcongr
  have h2 : 0 < (Fintype.card α : ℝ) - r := by linarith
  have h3 : 0 ≤ r * (a * Δ) := mul_nonneg ((Nat.cast_nonneg _).trans hr0) h0
  gcongr

end ChiGnpE2E.Corr
