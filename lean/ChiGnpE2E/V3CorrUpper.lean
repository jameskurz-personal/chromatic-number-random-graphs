module

public import ChiGnpE2E.V3CorrSaddle
import Mathlib.Tactic

/-!
# Exclusion Below the Centre I: Coloring Counts by Labels (`V3CorrUpper`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Section 13.5 of Paper 13 v4. The colorings with nonempty classes are sorted by the matching of
their classes of size larger than `b`. The expected number with a given matching is bounded by the
truncated count on the remaining vertices and colors (`fiber_bound`), and the ratio of the count
to the matching sum has mean at most `1` (`ratio_le_one`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k : ℕ} {p : ℝ}

/-- The colors with more than `b` vertices. -/
noncomputable def labC (b : ℕ) (σ : Fin n → Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun c : Fin k => b + 1 ≤ (colorClassFinset σ c).card

/-- The classes with more than `b` vertices. -/
noncomputable def sofC (b : ℕ) (σ : Fin n → Fin k) : Finset (Finset (Fin n)) :=
  (labC b σ).image (colorClassFinset σ)

/-- The pairs inside the classes with at most `b` vertices. -/
noncomputable def restE (b : ℕ) (σ : Fin n → Fin k) : Finset (Sym2 (Fin n)) :=
  (Finset.univ \ labC b σ).biUnion fun c => indepEdges (colorClassFinset σ c)

/-- The colorings whose large classes form the matching `𝒮`. -/
theorem fiber_bound (hp1 : p < 1) (b : ℕ) (T : Finset (Fin n → Fin k))
    (hT : ∀ σ ∈ T, ∀ c, 1 ≤ (colorClassFinset σ c).card) (𝒮 : Finset (Finset (Fin n))) :
    (1 / (k.factorial : ℝ)) * ∑ σ ∈ T.filter (fun σ => sofC b σ = 𝒮), (1 - p) ^ (restE b σ).card
      ≤ gnpExp (n - (matchingVerts 𝒮).card) p
          (fun H => (truncatedColoringCount H (k - 𝒮.card) b : ℝ)) / ((k - 𝒮.card).factorial : ℝ) := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  by_cases hrk : 𝒮.card ≤ k
  swap
  · have : T.filter (fun σ => sofC b σ = 𝒮) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun σ _ h => hrk ?_
      rw [← h]
      refine Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_)
      rw [Fintype.card_fin]
    rw [this, Finset.sum_empty, mul_zero]
    have h0 : gnpExp (n - (matchingVerts 𝒮).card) p
        (fun H => (truncatedColoringCount H (k - 𝒮.card) b : ℝ))
        = ∑ τ ∈ boundedColorings (n - (matchingVerts 𝒮).card) (k - 𝒮.card) b,
            (1 - p) ^ (monoEdges τ).card := by
      simpa only [truncatedColoringCount, card_monoEdges] using
        gnpExp_coloringSubsetCount p (boundedColorings (n - (matchingVerts 𝒮).card) (k - 𝒮.card) b)
    rw [h0]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg h1p _) (by positivity)
  set r := 𝒮.card
  set V_S := matchingVerts 𝒮
  set v_S := n - V_S.card
  set l_S := k - r
  -- Decompose `T.filter (sofC b σ = 𝒮)` by the ordered assignment of `𝒮` to colors in `Fin k`.
  -- Specifically, let `Emb` be the set of injective maps `ι : 𝒮 → Fin k` (cardinality `k.descFactorial r`).
  -- For each `σ` with `sofC b σ = 𝒮`, the map `W ↦ (unique c with colorClassFinset σ c = W)` is an injection `𝒮 ↪ Fin k`,
  -- and the restriction of `σ` to `V \ V_S` maps into `Fin k \ range ι` (size `l_S`) with classes `≤ b`.
  let Emb := (Finset.univ : Finset (𝒮 ↪ Fin k))
  have hEmb_card : Emb.card = k.descFactorial r := by
    have hcard_emb : ∀ (A : Finset (Finset (Fin n))),
        Fintype.card (A ↪ Fin k) = k.descFactorial A.card := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        have hsub : Subsingleton (({} : Finset (Finset (Fin n))) ↪ Fin k) :=
          ⟨fun f g => by ext x; exact (Finset.notMem_empty x.1 x.2).elim⟩
        have hne : Nonempty (({} : Finset (Finset (Fin n))) ↪ Fin k) :=
          ⟨⟨fun x => (Finset.notMem_empty x.1 x.2).elim, fun x => (Finset.notMem_empty x.1 x.2).elim⟩⟩
        simp [Fintype.card_unique]
      | @insert W A hWA ih =>
        rw [Finset.card_insert_of_notMem hWA, Nat.descFactorial_succ]
        -- Bijection `(insert W A ↪ Fin k) ≃ Σ f : (A ↪ Fin k), {c : Fin k // c ∉ range f}`!
        have hsigma_eq : ∀ (f₁ f₂ : ↥A ↪ Fin k) (hf : f₁ = f₂)
            (c₁ : {c : Fin k // c ∉ Finset.univ.image f₁})
            (c₂ : {c : Fin k // c ∉ Finset.univ.image f₂}),
            c₁.1 = c₂.1 →
            (⟨f₁, c₁⟩ : Σ f : (↥A ↪ Fin k), {c : Fin k // c ∉ Finset.univ.image f}) = ⟨f₂, c₂⟩ := by
          rintro f₁ _ rfl ⟨c₁, h1⟩ ⟨_, h2⟩ rfl; rfl
        let eEmb : (↥(insert W A) ↪ Fin k) ≃ Σ f : (↥A ↪ Fin k), {c : Fin k // c ∉ Finset.univ.image f} :=
          { toFun := fun g =>
              let f : ↥A ↪ Fin k := ⟨fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
                fun x y h => Subtype.ext (Subtype.mk.inj (g.injective h))⟩
              ⟨f, ⟨g ⟨W, Finset.mem_insert_self W A⟩, fun hm => by
                rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
                have hxeq : x.1 = W := Subtype.mk.inj (g.injective hx)
                exact hWA (hxeq ▸ x.2)⟩⟩
            invFun := fun ⟨f, ⟨c, hc⟩⟩ =>
              ⟨fun x => if h : x.1 ∈ A then f ⟨x.1, h⟩ else c, fun x y hxy => by
                dsimp only at hxy
                by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
                · simp only [hx, hy, ↓reduceDIte] at hxy
                  exact Subtype.ext (Subtype.mk.inj (f.injective hxy))
                · simp only [hx, hy, ↓reduceDIte] at hxy
                  exact (hc (Finset.mem_image.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, hxy⟩)).elim
                · simp only [hx, hy, ↓reduceDIte] at hxy
                  exact (hc (Finset.mem_image.mpr ⟨⟨y.1, hy⟩, Finset.mem_univ _, hxy.symm⟩)).elim
                · rcases Finset.mem_insert.mp x.2 with hxW | hxA
                  · rcases Finset.mem_insert.mp y.2 with hyW | hyA
                    · exact Subtype.ext (hxW.trans hyW.symm)
                    · exact (hy hyA).elim
                  · exact (hx hxA).elim⟩
            left_inv := fun g => by
              apply Function.Embedding.ext; intro x
              change (if h : x.1 ∈ A then g ⟨x.1, Finset.mem_insert_of_mem h⟩
                else g ⟨W, Finset.mem_insert_self W A⟩) = g x
              by_cases hx : x.1 ∈ A
              · simp only [hx, ↓reduceDIte]
              · rcases Finset.mem_insert.mp x.2 with hxW | hxA
                · simp only [hx, ↓reduceDIte]
                  exact congrArg g (Subtype.ext hxW.symm)
                · exact (hx hxA).elim
            right_inv := fun ⟨f, ⟨c, hc⟩⟩ => by
              dsimp only
              refine hsigma_eq _ f ?_ _ ⟨c, hc⟩ ?_
              · apply Function.Embedding.ext; intro x
                change (if h : x.1 ∈ A then f ⟨x.1, h⟩ else c) = f x
                simp only [x.2, ↓reduceDIte]
              · change (if h : W ∈ A then f ⟨W, h⟩ else c) = c
                simp only [hWA, ↓reduceDIte] }
        rw [Fintype.card_congr eEmb, Fintype.card_sigma]
        have hfiber : ∀ f : A ↪ Fin k, Fintype.card {c : Fin k // c ∉ Finset.univ.image f} = k - A.card := by
          intro f
          rw [show Fintype.card {c : Fin k // c ∉ Finset.univ.image f}
              = (Finset.univ \ Finset.univ.image f).card by
                rw [← Fintype.card_coe]; refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
                  fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ => rfl, fun _ => rfl⟩]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_coe]
        simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih]
        ring
    simpa [Emb, r] using hcard_emb 𝒮
  -- Fix a canonical bijection `eV : (Finset.univ \ V_S : Finset (Fin n)) ≃ Fin v_S`!
  let V_rem : Finset (Fin n) := Finset.univ \ V_S
  have hV_rem_card : V_rem.card = v_S := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let eV : Fin v_S ≃ V_rem := (Fintype.equivFinOfCardEq (by simp [hV_rem_card])).symm
  -- For each `ι : 𝒮 ↪ Fin k`, fix a canonical bijection `eC ι : (Finset.univ \ range ι) ≃ Fin l_S`!
  let C_rem : (𝒮 ↪ Fin k) → Finset (Fin k) := fun ι => Finset.univ \ (Finset.univ.image ι)
  have hC_rem_card : ∀ ι : 𝒮 ↪ Fin k, (C_rem ι).card = l_S := by
    intro ι
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_coe]
  let eC : (ι : 𝒮 ↪ Fin k) → C_rem ι ≃ Fin l_S := fun ι =>
    Fintype.equivFinOfCardEq (by simp [hC_rem_card ι])
  -- Build an injective map from `T.filter (sofC b σ = 𝒮)` into `Emb ×ˢ boundedColorings v_S l_S (b)`
  -- that preserves `(restE b σ).card = (monoEdges τ).card`!
  have hcol_inj : ∀ σ ∈ T.filter (fun σ => sofC b σ = 𝒮),
      ∀ W : 𝒮, ∃! c : Fin k, c ∈ labC b σ ∧ colorClassFinset σ c = W.1 := by
    intro σ hσ W
    have hS_eq : sofC b σ = 𝒮 := (Finset.mem_filter.mp hσ).2
    have hW_mem : W.1 ∈ sofC b σ := hS_eq.symm ▸ W.2
    rcases Finset.mem_image.mp hW_mem with ⟨c, hc, hcW⟩
    refine ⟨c, ⟨hc, hcW⟩, ?_⟩
    rintro c' ⟨hc', hc'W⟩
    have hne_W : W.1.Nonempty := by
      have h1 : 1 ≤ (colorClassFinset σ c).card := hT σ (Finset.mem_filter.mp hσ).1 c
      rw [hcW] at h1
      exact Finset.card_pos.mp (by omega)
    rcases hne_W with ⟨v, hv⟩
    have hv1 : σ v = c := by
      have hv_c : v ∈ colorClassFinset σ c := hcW.symm ▸ hv
      exact (Finset.mem_filter.mp hv_c).2
    have hv2 : σ v = c' := by
      have hv_c' : v ∈ colorClassFinset σ c' := hc'W.symm ▸ hv
      exact (Finset.mem_filter.mp hv_c').2
    exact hv2.symm.trans hv1
  let toPair : (σ : Fin n → Fin k) → (hσ : σ ∈ T.filter (fun σ => sofC b σ = 𝒮)) →
      (𝒮 ↪ Fin k) × (Fin v_S → Fin l_S) := fun σ hσ =>
    let ι : 𝒮 ↪ Fin k :=
      ⟨fun W => (hcol_inj σ hσ W).choose, by
        intro W₁ W₂ hEq
        dsimp only at hEq
        have h1 := (hcol_inj σ hσ W₁).choose_spec.1.2
        have h2 := (hcol_inj σ hσ W₂).choose_spec.1.2
        rw [hEq] at h1
        exact Subtype.ext (h1.symm.trans h2)⟩
    let τ : Fin v_S → Fin l_S := fun i =>
      let v := (eV i).1
      have hv_mem : σ v ∈ C_rem ι := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun him => ?_⟩
        rcases Finset.mem_image.mp him with ⟨W, _, hWι⟩
        have hclass : colorClassFinset σ (ι W) = W.1 := (hcol_inj σ hσ W).choose_spec.1.2
        have hvW : v ∈ W.1 := by
          rw [← hclass]; simp [colorClassFinset, hWι]
        have hv_not : v ∉ V_S := (Finset.mem_sdiff.mp (eV i).2).2
        exact hv_not (Finset.mem_biUnion.mpr ⟨W.1, W.2, hvW⟩)
      eC ι ⟨σ v, hv_mem⟩
    (ι, τ)
  -- Verify `toPair` lands in `Emb ×ˢ boundedColorings v_S l_S (b)`, is injective, and preserves monoEdges card!
  have htoPair_mem : ∀ (σ : Fin n → Fin k) (hσ : σ ∈ T.filter (fun σ => sofC b σ = 𝒮)),
      toPair σ hσ ∈ Emb ×ˢ boundedColorings v_S l_S (b) := by
    intro σ hσ
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [boundedColorings, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun d => ?_⟩
    dsimp only [toPair]
    set ι : ↥𝒮 ↪ Fin k := (toPair σ hσ).1
    set c : Fin k := ((eC ι).symm d).1
    have hc_not_large : c ∉ labC b σ := by
      intro hcL
      have hWmem : colorClassFinset σ c ∈ 𝒮 := by
        have hS_eq : sofC b σ = 𝒮 := (Finset.mem_filter.mp hσ).2
        rw [← hS_eq]; exact Finset.mem_image.mpr ⟨c, hcL, rfl⟩
      have huniq := (hcol_inj σ hσ ⟨colorClassFinset σ c, hWmem⟩).choose_spec.2 c ⟨hcL, rfl⟩
      have hnot_img : c ∉ Finset.univ.image ι := (Finset.mem_sdiff.mp ((eC ι).symm d).2).2
      exact hnot_img (Finset.mem_image.mpr ⟨⟨colorClassFinset σ c, hWmem⟩, Finset.mem_univ _, huniq.symm⟩)
    have hcard_c : (colorClassFinset σ c).card ≤ b := by
      have hnot : ¬ (b + 1 ≤ (colorClassFinset σ c).card) := fun h =>
        hc_not_large (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
      omega
    have hcard_eq : (colorClassFinset (toPair σ hσ).2 d).card ≤ (colorClassFinset σ c).card := by
      refine Finset.card_le_card_of_injOn (fun i => (eV i).1) ?_ ?_
      · intro i hi
        have hdi : (toPair σ hσ).2 i = d := (Finset.mem_filter.mp hi).2
        have hv_mem : σ (eV i).1 ∈ C_rem ι := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
          rcases Finset.mem_image.mp hmem with ⟨W, _, hWι⟩
          have hclass : colorClassFinset σ (ι W) = W.1 := (hcol_inj σ hσ W).choose_spec.1.2
          have hvW : (eV i).1 ∈ W.1 := by
            rw [← hclass]; simp [colorClassFinset, hWι]
          exact (Finset.mem_sdiff.mp (eV i).2).2 (Finset.mem_biUnion.mpr ⟨W.1, W.2, hvW⟩)
        have hsub_eq : (⟨σ (eV i).1, hv_mem⟩ : C_rem ι) = (eC ι).symm d :=
          (eC ι).injective (by simpa [toPair, ι] using hdi)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hsub_eq⟩
      · intro i₁ _ i₂ _ heq
        exact eV.injective (Subtype.ext heq)
    exact hcard_eq.trans hcard_c
  have htoPair_edges : ∀ (σ : Fin n → Fin k) (hσ : σ ∈ T.filter (fun σ => sofC b σ = 𝒮)),
      (restE b σ).card = (monoEdges (toPair σ hσ).2).card := by
    intro σ hσ
    set ι := (toPair σ hσ).1
    set τ := (toPair σ hσ).2
    have hC_eq : C_rem ι = Finset.univ \ labC b σ := by
      ext c
      simp only [C_rem, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hnot hcL
        have hWmem : colorClassFinset σ c ∈ 𝒮 := by
          rw [← (Finset.mem_filter.mp hσ).2]; exact Finset.mem_image.mpr ⟨c, hcL, rfl⟩
        have huniq := (hcol_inj σ hσ ⟨colorClassFinset σ c, hWmem⟩).choose_spec.2 c ⟨hcL, rfl⟩
        exact hnot ⟨⟨colorClassFinset σ c, hWmem⟩, huniq.symm⟩
      · rintro hnot ⟨W, hW⟩
        have hmemL : ι W ∈ labC b σ := (hcol_inj σ hσ W).choose_spec.1.1
        exact hnot (hW ▸ hmemL)
    have hrest_card : (restE b σ).card
        = ∑ c ∈ C_rem ι, (colorClassFinset σ c).card.choose 2 := by
      rw [hC_eq]
      unfold restE
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => card_indepEdges _
      · intro c₁ _ c₂ _ hne
        change Disjoint (indepEdges (colorClassFinset σ c₁)) (indepEdges (colorClassFinset σ c₂))
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [mem_indepEdges_iff] at he1 he2
        induction e using Sym2.ind with
        | _ u v =>
          have h1 : σ u = c₁ := (Finset.mem_filter.mp (he1.2 u (Sym2.mem_mk_left u v))).2
          have h2 : σ u = c₂ := (Finset.mem_filter.mp (he2.2 u (Sym2.mem_mk_left u v))).2
          exact hne (h1.symm.trans h2)
    rw [hrest_card, card_monoEdges]
    rw [← Finset.sum_attach (C_rem ι)]
    refine (Fintype.sum_equiv (eC ι) _ _ fun c => ?_)
    congr 1
    -- Show `(colorClassFinset σ c.1).card = (colorClassFinset τ (eC ι c)).card`.
    refine Finset.card_bij (fun v hv => eV.symm ⟨v, ?_⟩) ?_ ?_ ?_
    · rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hvS => ?_⟩
      change v ∈ 𝒮.biUnion id at hvS
      rcases Finset.mem_biUnion.mp hvS with ⟨W, hW, hvW⟩
      have hclass : colorClassFinset σ (ι ⟨W, hW⟩) = W := (hcol_inj σ hσ ⟨W, hW⟩).choose_spec.1.2
      have hv_col : σ v = ι ⟨W, hW⟩ := by
        have hv' : v ∈ colorClassFinset σ (ι ⟨W, hW⟩) := hclass.symm ▸ hvW
        exact (Finset.mem_filter.mp hv').2
      have hvc : σ v = c.1 := (Finset.mem_filter.mp hv).2
      have hnot_im : c.1 ∉ Finset.univ.image ι := (Finset.mem_sdiff.mp c.2).2
      exact hnot_im (Finset.mem_image.mpr ⟨⟨W, hW⟩, Finset.mem_univ _, by rw [← hv_col, hvc]⟩)
    · intro v hv
      unfold colorClassFinset
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [τ, toPair]
      congr 1
      apply Subtype.ext
      simpa [eV.apply_symm_apply] using (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ heq
      have := congrArg (fun i => (eV i).1) heq
      simpa using this
    · intro i hi
      have hdi : τ i = eC ι c := (Finset.mem_filter.mp hi).2
      have hsub : (⟨σ (eV i).1, _⟩ : C_rem ι) = c := (eC ι).injective hdi
      refine ⟨(eV i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hsub⟩, ?_⟩
      simp
  have htoPair_inj : ∀ σ₁ (h₁ : σ₁ ∈ T.filter (fun σ => sofC b σ = 𝒮))
      σ₂ (h₂ : σ₂ ∈ T.filter (fun σ => sofC b σ = 𝒮)),
      toPair σ₁ h₁ = toPair σ₂ h₂ → σ₁ = σ₂ := by
    intro σ₁ h₁ σ₂ h₂ heq
    have hι : (toPair σ₁ h₁).1 = (toPair σ₂ h₂).1 := congrArg Prod.fst heq
    have hτ : (toPair σ₁ h₁).2 = (toPair σ₂ h₂).2 := congrArg Prod.snd heq
    funext v
    by_cases hv : v ∈ V_S
    · rcases Finset.mem_biUnion.mp hv with ⟨W, hW, hvW⟩
      have hc1 : colorClassFinset σ₁ ((toPair σ₁ h₁).1 ⟨W, hW⟩) = W :=
        (hcol_inj σ₁ h₁ ⟨W, hW⟩).choose_spec.1.2
      have hc2 : colorClassFinset σ₂ ((toPair σ₂ h₂).1 ⟨W, hW⟩) = W :=
        (hcol_inj σ₂ h₂ ⟨W, hW⟩).choose_spec.1.2
      have hv1 : σ₁ v = (toPair σ₁ h₁).1 ⟨W, hW⟩ := by
        have hv' : v ∈ colorClassFinset σ₁ ((toPair σ₁ h₁).1 ⟨W, hW⟩) := hc1.symm ▸ hvW
        exact (Finset.mem_filter.mp hv').2
      have hv2 : σ₂ v = (toPair σ₂ h₂).1 ⟨W, hW⟩ := by
        have hv' : v ∈ colorClassFinset σ₂ ((toPair σ₂ h₂).1 ⟨W, hW⟩) := hc2.symm ▸ hvW
        exact (Finset.mem_filter.mp hv').2
      rw [hv1, hv2, hι]
    · have hv_rem : v ∈ V_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      set i := eV.symm ⟨v, hv_rem⟩
      have hi_eq := congrFun hτ i
      dsimp only [toPair] at hi_eq
      have hcast : ∀ (ι₁ ι₂ : ↥𝒮 ↪ Fin k) (h : ι₁ = ι₂) (x₁ : ↥(C_rem ι₁)) (x₂ : ↥(C_rem ι₂)),
          eC ι₁ x₁ = eC ι₂ x₂ → x₁.1 = x₂.1 := by
        rintro ι₁ _ rfl x₁ x₂ hce
        exact congrArg Subtype.val ((eC ι₁).injective hce)
      have hv_eq : σ₁ (eV i).1 = σ₂ (eV i).1 := hcast _ _ hι _ _ hi_eq
      have hevi : (eV i).1 = v := by simp [i]
      rwa [hevi] at hv_eq
  -- Sum `(1 - p)^(restE b σ).card` via the injection `toPair`!
  have hsum_le :
      ∑ σ ∈ T.filter (fun σ => sofC b σ = 𝒮), (1 - p) ^ (restE b σ).card
        ≤ (k.descFactorial r : ℝ)
            * gnpExp v_S p (fun H => (truncatedColoringCount H l_S (b) : ℝ)) := by
    rw [show gnpExp v_S p (fun H => (truncatedColoringCount H l_S (b) : ℝ))
        = ∑ τ ∈ boundedColorings v_S l_S (b), (1 - p) ^ (monoEdges τ).card by
          simpa only [truncatedColoringCount, card_monoEdges] using
            gnpExp_coloringSubsetCount p (boundedColorings v_S l_S (b))]
    have hprod_sum :
        (k.descFactorial r : ℝ) * ∑ τ ∈ boundedColorings v_S l_S (b), (1 - p) ^ (monoEdges τ).card
          = ∑ p_pair ∈ Emb ×ˢ boundedColorings v_S l_S (b), (1 - p) ^ (monoEdges p_pair.2).card := by
      rw [Finset.sum_product]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, hEmb_card]
    rw [hprod_sum]
    rw [← Finset.sum_attach (T.filter (fun σ => sofC b σ = 𝒮))]
    let φ : {σ // σ ∈ T.filter (fun σ => sofC b σ = 𝒮)} → (𝒮 ↪ Fin k) × (Fin v_S → Fin l_S) :=
      fun x => toPair x.1 x.2
    have hφ_inj : Function.Injective φ := fun x y h => Subtype.ext (htoPair_inj x.1 x.2 y.1 y.2 h)
    have hrew_im :
        ∑ x ∈ (T.filter (fun σ => sofC b σ = 𝒮)).attach, (1 - p) ^ (restE b x.1).card
          = ∑ y ∈ (T.filter (fun σ => sofC b σ = 𝒮)).attach.image φ, (1 - p) ^ (monoEdges y.2).card := by
      rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun x _ => by rw [htoPair_edges x.1 x.2]
    rw [hrew_im]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg (by linarith) _
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact htoPair_mem x.1 x.2
  -- Divide by `k!` using `k.descFactorial r * l_S! = k!` and apply `gnpExp_unordered_truncated_le_exp_v3SInt`!
  have hdesc_eq : (k.descFactorial r : ℝ) / (k.factorial : ℝ) = 1 / (l_S.factorial : ℝ) := by
    have hnat : k.descFactorial r * (k - r).factorial = k.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ k)
      calc r.factorial * k.choose r * (k - r).factorial
          = k.choose r * r.factorial * (k - r).factorial := by ring
        _ = k.factorial := h
    have hR : (k.descFactorial r : ℝ) * (l_S.factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast hnat
    have hl_ne : (l_S.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    field_simp [hfac_k_pos.ne', hl_ne]
    linarith
  calc
    (1 / (k.factorial : ℝ)) * ∑ σ ∈ T.filter (fun σ => sofC b σ = 𝒮), (1 - p) ^ (restE b σ).card
        ≤ (1 / (k.factorial : ℝ)) * ((k.descFactorial r : ℝ)
            * gnpExp v_S p (fun H => (truncatedColoringCount H l_S b : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((k.descFactorial r : ℝ) / (k.factorial : ℝ))
            * gnpExp v_S p (fun H => (truncatedColoringCount H l_S b : ℝ)) := by ring
    _ = gnpExp v_S p (fun H => (truncatedColoringCount H l_S b : ℝ)) / (l_S.factorial : ℝ) := by
          rw [hdesc_eq]; ring

/-- The large classes form a matching. -/
theorem sofC_mem {b m : ℕ} {Λ : Finset (Finset (Fin n))} {σ : Fin n → Fin k}
    (hΛ : ∀ c, b + 1 ≤ (colorClassFinset σ c).card → colorClassFinset σ c ∈ Λ)
    (hm : (sofC b σ).card ≤ m) : sofC b σ ∈ matchingsIn m Λ := by
  rw [mem_matchingsIn_iff]
  refine ⟨?_, ?_, hm⟩
  · intro W hW
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    exact hΛ c (Finset.mem_filter.mp hc).2
  · intro W₁ hW₁ W₂ hW₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₁) with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₂) with ⟨c₂, _, rfl⟩
    have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
    change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hcne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

theorem sofC_disj (b : ℕ) (σ : Fin n → Fin k) : Disjoint (matchingEdges (sofC b σ)) (restE b σ) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_biUnion.mp he1 with ⟨W, hW, heW⟩
  rcases Finset.mem_image.mp hW with ⟨c₁, hc₁, rfl⟩
  rcases Finset.mem_biUnion.mp he2 with ⟨c₂, hc₂, heC₂⟩
  have hcne : c₁ ≠ c₂ := fun h => (Finset.mem_sdiff.mp hc₂).2 (h ▸ hc₁)
  rw [mem_indepEdges_iff] at heW heC₂
  induction e using Sym2.ind with
  | _ u v =>
    have hu1 : σ u = c₁ := (Finset.mem_filter.mp (heW.2 u (Sym2.mem_mk_left u v))).2
    have hu2 : σ u = c₂ := (Finset.mem_filter.mp (heC₂.2 u (Sym2.mem_mk_left u v))).2
    exact hcne (hu1.symm.trans hu2)

theorem restE_sub (b : ℕ) (σ : Fin n → Fin k) : restE b σ ⊆ edgePairs n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨c, _, hc⟩
  exact indepEdges_subset_edgePairs _ hc

theorem monoEdges_split (b : ℕ) (σ : Fin n → Fin k) :
    monoEdges σ = matchingEdges (sofC b σ) ∪ restE b σ := by
  ext e
  simp only [monoEdges, matchingEdges, restE, sofC, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨c, hec⟩
    by_cases hc : c ∈ labC b σ
    · exact Or.inl ⟨colorClassFinset σ c, ⟨c, hc, rfl⟩, hec⟩
    · exact Or.inr ⟨c, hc, hec⟩
  · rintro (⟨_, ⟨c, _, rfl⟩, hec⟩ | ⟨c, _, hec⟩)
    · exact ⟨c, hec⟩
    · exact ⟨c, hec⟩

theorem proper_iff (b : ℕ) (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) :
    isProperMap G σ ↔ matchingIndep G (sofC b σ) ∧ Disjoint (restE b σ) G.edgeFinset := by
  rw [isProperMap_iff_disjoint_monoEdges, matchingIndep_iff_disjoint_edgeFinset, monoEdges_split b,
    Finset.disjoint_union_left]

/-- The matching sum over the available labels as a sum over all matchings. -/
theorem flZ_filter (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ) (Λ : Finset (Finset (Fin n)))
    (G : SimpleGraph (Fin n)) :
    flZ m w (Λ.filter (isIndepSet G)) = ∑ 𝒮 ∈ (matchingsIn m Λ).filter (matchingIndep G), w 𝒮 := by
  unfold flZ
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext 𝒮
  simp only [matchingsIn, matchingIndep, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hpd, hcard⟩
    exact ⟨⟨fun W hW => (Finset.mem_filter.mp (hsub hW)).1, hpd, hcard⟩,
      fun W hW => (Finset.mem_filter.mp (hsub hW)).2⟩
  · rintro ⟨⟨hsub, hpd, hcard⟩, hind⟩
    exact ⟨fun W hW => Finset.mem_filter.mpr ⟨hsub hW, hind W hW⟩, hpd, hcard⟩

/-- **The generated count divided by the matching sum has mean at most `1`.** -/
theorem ratio_le_one (hp0 : 0 ≤ p) (hp1 : p < 1) (b m : ℕ) (Λ : Finset (Finset (Fin n)))
    (w : Finset (Finset (Fin n)) → ℝ) (hw : ∀ M, 0 < w M) (T : Finset (Fin n → Fin k))
    (hT : ∀ σ ∈ T, ∀ c, 1 ≤ (colorClassFinset σ c).card)
    (hS : ∀ σ ∈ T, sofC b σ ∈ matchingsIn m Λ)
    (hb : ∀ M ∈ matchingsIn m Λ, gnpExp (n - (matchingVerts M).card) p
          (fun H => (truncatedColoringCount H (k - M.card) b : ℝ)) / ((k - M.card).factorial : ℝ) ≤ w M) :
    gnpExp n p (fun G => (coloringSubsetCount T G : ℝ) / (k.factorial : ℝ)
        / flZ m w (Λ.filter (isIndepSet G))) ≤ 1 := by
  have h1p : 0 ≤ 1 - p := by linarith
  set R : SimpleGraph (Fin n) → ℝ := fun G => flZ m w (Λ.filter (isIndepSet G)) with hRdef
  have hRpos : ∀ G, 0 < R G := fun G => flZ_pos hw _
  have hanti : ∀ G' G : SimpleGraph (Fin n), G' ≤ G → R G ≤ R G' := by
    intro G' G h
    simp only [hRdef]
    unfold flZ
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (hw _).le
    intro M hM
    rw [mem_matchingsIn_iff] at hM ⊢
    refine ⟨fun W hW => ?_, hM.2⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (hM.1 hW)
    exact Finset.mem_filter.mpr ⟨h1, fun u hu v hv hadj => h2 u hu v hv (h hadj)⟩
  have hstep1 :
      gnpExp n p (fun G => (coloringSubsetCount T G : ℝ) / (k.factorial : ℝ) / R G)
        ≤ (1 / (k.factorial : ℝ)) *
            ∑ σ ∈ T, (1 - p) ^ (restE b σ).card *
              gnpExp n p (fun G => if matchingIndep G (sofC b σ) then 1 / R G else 0) := by
    have hrew :
        gnpExp n p (fun G => (coloringSubsetCount T G : ℝ) / (k.factorial : ℝ) / R G)
          = (1 / (k.factorial : ℝ)) *
              ∑ σ ∈ T, gnpExp n p (fun G => if isProperMap G σ then 1 / R G else 0) := by
      unfold gnpExp
      simp_rw [coloringSubsetCount_eq_sum_indicator, div_div, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases h : isProperMap G σ
      · simp only [h, ↓reduceIte]; ring
      · simp [h]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
    have heq1 :
        gnpExp n p (fun G => if isProperMap G σ then 1 / R G else 0)
          = gnpExp n p (fun G => if Disjoint (restE b σ) G.edgeFinset
              then (if matchingIndep G (sofC b σ) then 1 / R G else 0) else 0) := by
      unfold gnpExp
      refine Finset.sum_congr rfl fun G _ => ?_
      dsimp only
      rw [proper_iff b G σ]
      by_cases h1 : matchingIndep G (sofC b σ) <;> by_cases h2 : Disjoint (restE b σ) G.edgeFinset <;>
        simp [h1, h2]
    rw [heq1, gnpExp_indicator_disjoint_eq n p (restE b σ) (restE_sub b σ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1p _)
    refine gnpExp_mono hp0 hp1.le fun G => ?_
    let G' := graphOfFinset (G.edgeFinset \ restE b σ)
    have hG'_le : G' ≤ G := by
      intro u v hadj
      have hmem : s(u, v) ∈ G'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [edgeFinset_graphOfFinset (Finset.sdiff_subset.trans (edgeFinset_subset_edgePairs G))] at hmem
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp hmem).1
    have hind_iff : matchingIndep G' (sofC b σ) ↔ matchingIndep G (sofC b σ) := by
      rw [matchingIndep_iff_disjoint_edgeFinset, matchingIndep_iff_disjoint_edgeFinset,
        edgeFinset_graphOfFinset (Finset.sdiff_subset.trans (edgeFinset_subset_edgePairs G))]
      constructor
      · intro hd
        rw [Finset.disjoint_left]
        intro e heS heG
        have hneR : e ∉ restE b σ := Finset.disjoint_left.mp (sofC_disj b σ) heS
        exact Finset.disjoint_left.mp hd heS (Finset.mem_sdiff.mpr ⟨heG, hneR⟩)
      · intro hd; exact hd.mono_right Finset.sdiff_subset
    dsimp only [G'] at hG'_le hind_iff ⊢
    rw [hind_iff]
    by_cases h : matchingIndep G (sofC b σ)
    · simp only [h, ↓reduceIte]
      exact one_div_le_one_div_of_le (hRpos G) (hanti _ _ hG'_le)
    · simp [h]
  have hfiber_sum :
      (1 / (k.factorial : ℝ)) *
          ∑ σ ∈ T, (1 - p) ^ (restE b σ).card *
            gnpExp n p (fun G => if matchingIndep G (sofC b σ) then 1 / R G else 0)
        ≤ ∑ 𝒮 ∈ matchingsIn m Λ,
            w 𝒮 * gnpExp n p (fun G => if matchingIndep G 𝒮 then 1 / R G else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := sofC b) (t := matchingsIn m Λ) hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun 𝒮 h𝒮 => ?_
    have hconst :
        ∑ σ ∈ T.filter (fun σ => sofC b σ = 𝒮),
            (1 - p) ^ (restE b σ).card *
              gnpExp n p (fun G => if matchingIndep G (sofC b σ) then 1 / R G else 0)
          = (∑ σ ∈ T.filter (fun σ => sofC b σ = 𝒮), (1 - p) ^ (restE b σ).card)
              * gnpExp n p (fun G => if matchingIndep G 𝒮 then 1 / R G else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((fiber_bound hp1 b T hT 𝒮).trans (hb 𝒮 h𝒮)) ?_
    refine gnpExp_nonneg hp0 hp1.le fun G => ?_
    split_ifs
    · exact div_nonneg zero_le_one (hRpos G).le
    · exact le_rfl
  have htot_eq_one :
      ∑ 𝒮 ∈ matchingsIn m Λ, w 𝒮 * gnpExp n p (fun G => if matchingIndep G 𝒮 then 1 / R G else 0) = 1 := by
    unfold gnpExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ G : SimpleGraph (Fin n),
        ∑ 𝒮 ∈ matchingsIn m Λ, w 𝒮 * (gnpWeight n p G * if matchingIndep G 𝒮 then 1 / R G else 0)
          = gnpWeight n p G := by
      intro G
      have h1 :
          ∑ 𝒮 ∈ matchingsIn m Λ, w 𝒮 * (gnpWeight n p G * if matchingIndep G 𝒮 then 1 / R G else 0)
            = gnpWeight n p G * (1 / R G) *
                ∑ 𝒮 ∈ (matchingsIn m Λ).filter (matchingIndep G), w 𝒮 := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun 𝒮 _ => ?_
        by_cases h : matchingIndep G 𝒮
        · simp only [h, ↓reduceIte]; ring
        · simp [h]
      rw [h1, ← flZ_filter m w Λ G]
      have hR_ne : R G ≠ 0 := (hRpos G).ne'
      change _ * (1 / R G) * R G = _
      field_simp
    rw [Finset.sum_congr rfl fun G _ => hpt G, sum_gnpWeight]
  exact hstep1.trans (hfiber_sum.trans htot_eq_one.le)

/-- Colorings with many labels: the expected number is an annealed sum. -/
theorem count_le_fibers (hp0 : 0 ≤ p) (hp1 : p < 1) (b : ℕ) (𝒰 : Finset (Finset (Finset (Fin n))))
    (T : Finset (Fin n → Fin k)) (hT : ∀ σ ∈ T, ∀ c, 1 ≤ (colorClassFinset σ c).card)
    (hS : ∀ σ ∈ T, sofC b σ ∈ 𝒰) :
    gnpExp n p (fun G => (coloringSubsetCount T G : ℝ) / (k.factorial : ℝ))
      ≤ ∑ M ∈ 𝒰, (1 - p) ^ (matchingEdges M).card * (gnpExp (n - (matchingVerts M).card) p
          (fun H => (truncatedColoringCount H (k - M.card) b : ℝ)) / ((k - M.card).factorial : ℝ)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  have _ := hp0
  have h1 : gnpExp n p (fun G => (coloringSubsetCount T G : ℝ) / (k.factorial : ℝ))
      = 1 / (k.factorial : ℝ) * ∑ σ ∈ T, (1 - p) ^ (monoEdges σ).card := by
    have h2 : gnpExp n p (fun G => (coloringSubsetCount T G : ℝ))
        = ∑ σ ∈ T, (1 - p) ^ (monoEdges σ).card := by
      simpa only [card_monoEdges] using gnpExp_coloringSubsetCount p T
    rw [← h2]
    unfold gnpExp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun G _ => by ring
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := sofC b) (t := 𝒰) hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  have h3 : ∑ σ ∈ T.filter (fun σ => sofC b σ = M), (1 - p) ^ (monoEdges σ).card
      = (1 - p) ^ (matchingEdges M).card
        * ∑ σ ∈ T.filter (fun σ => sofC b σ = M), (1 - p) ^ (restE b σ).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [monoEdges_split b, Finset.card_union_of_disjoint (sofC_disj b σ), pow_add,
      (Finset.mem_filter.mp hσ).2]
  rw [h3]
  calc _ = (1 - p) ^ (matchingEdges M).card * ((1 / (k.factorial : ℝ))
        * ∑ σ ∈ T.filter (fun σ => sofC b σ = M), (1 - p) ^ (restE b σ).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (fiber_bound hp1 b T hT M) (pow_nonneg h1p _)

end ChiGnpE2E.Corr
