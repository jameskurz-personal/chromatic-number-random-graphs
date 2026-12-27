module

public import ChiGnpE2E.V3Admissible
import Mathlib.Tactic

/-!
# Colourings assembled from a removed family and a partial colouring
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

variable {n l r : ℕ}

/-- Colour the sets of `S` with the last `r` colours and the remaining vertices by `g`. -/
noncomputable def v3Join {S : Finset (Finset (Fin n))} (e : S ≃ Fin r) (i₀ : Fin (l + r)) (g : Fin n → Option (Fin l)) :
    Fin n → Fin (l + r) := fun x =>
  match g x with
  | some i => Fin.castAdd r i
  | none => if h : ∃ L : S, x ∈ L.1 then Fin.natAdd l (e h.choose) else i₀

theorem v3Join_some {S : Finset (Finset (Fin n))} (e : S ≃ Fin r) (i₀ : Fin (l + r)) {g : Fin n → Option (Fin l)}
    {x : Fin n} {i : Fin l} (h : g x = some i) : v3Join e i₀ g x = Fin.castAdd r i := by
  unfold v3Join; rw [h]

theorem v3Join_none {S : Finset (Finset (Fin n))} (hd : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id)
    (e : S ≃ Fin r) (i₀ : Fin (l + r)) {g : Fin n → Option (Fin l)} {x : Fin n} (h : g x = none) (L : S) (hx : x ∈ L.1) :
    v3Join e i₀ g x = Fin.natAdd l (e L) := by
  unfold v3Join; rw [h]
  have hex : ∃ L : S, x ∈ L.1 := ⟨L, hx⟩
  dsimp only
  rw [dite_eq_left hex]
  congr 2
  have h1 := hex.choose_spec
  by_contra hne
  exact Finset.disjoint_left.mp (hd hex.choose.2 L.2 (fun h => hne (Subtype.ext h))) h1 hx

theorem v3_castAdd_ne_natAdd (i : Fin l) (t : Fin r) : Fin.castAdd r i ≠ Fin.natAdd l t := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := i.isLt
  omega

/-- The mask of an assembled colouring. -/
theorem v3Join_mono {S : Finset (Finset (Fin n))} (hd : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id)
    (e : S ≃ Fin r) (i₀ : Fin (l + r)) {g : Fin n → Option (Fin l)} (hg : ∀ x, g x = none ↔ x ∉ v3Rest S) :
    monoEdges (v3Join e i₀ g) = S.biUnion indepEdges ∪ v3PMono g := by
  have hval : ∀ x, (∃ i, g x = some i ∧ v3Join e i₀ g x = Fin.castAdd r i) ∨
      (∃ L : S, x ∈ L.1 ∧ g x = none ∧ v3Join e i₀ g x = Fin.natAdd l (e L)) := by
    intro x
    cases hx : g x with
    | some i => exact Or.inl ⟨i, rfl, v3Join_some e i₀ hx⟩
    | none =>
      have h1 := (hg x).mp hx
      rw [mem_v3Rest] at h1
      push Not at h1
      obtain ⟨L, hL, hxL⟩ := h1
      exact Or.inr ⟨⟨L, hL⟩, hxL, rfl, v3Join_none hd e i₀ hx ⟨L, hL⟩ hxL⟩
  ext z
  induction z with
  | _ x y =>
    have hm : s(x, y) ∈ monoEdges (v3Join e i₀ g) ↔ x ≠ y ∧ v3Join e i₀ g x = v3Join e i₀ g y := by
      simp only [monoEdges, mem_biUnion, mem_univ, true_and, mem_indepEdges_iff, Sym2.mk_isDiag_iff, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, colorClassFinset, mem_filter]
      constructor
      · rintro ⟨c, h1, h2, h3⟩; exact ⟨h1, h2.trans h3.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨_, h1, rfl, h2.symm⟩
    rw [hm, mem_union, mem_v3PMono]
    constructor
    · rintro ⟨hxy, heq⟩
      rcases hval x with ⟨i, hi, hi'⟩ | ⟨L, hL, hx, hL'⟩ <;> rcases hval y with ⟨i₂, hi₂, hi₂'⟩ | ⟨L₂, hL₂, hy, hL₂'⟩
      · right
        rw [hi', hi₂'] at heq
        have : i = i₂ := Fin.castAdd_injective _ _ heq
        exact ⟨hxy, i, hi, this ▸ hi₂⟩
      · rw [hi', hL₂'] at heq; exact absurd heq (v3_castAdd_ne_natAdd _ _)
      · rw [hL', hi₂'] at heq; exact absurd heq.symm (v3_castAdd_ne_natAdd _ _)
      · left
        rw [hL', hL₂'] at heq
        have h1 : L = L₂ := e.injective (Fin.natAdd_injective _ _ heq)
        refine mem_biUnion.mpr ⟨L.1, L.2, mem_indepEdges_iff.mpr ⟨by rwa [Sym2.mk_isDiag_iff], fun v hv => ?_⟩⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hL
        · exact h1 ▸ hL₂
    · rintro (h | ⟨hxy, i, hx, hy⟩)
      · obtain ⟨L, hL, h2⟩ := mem_biUnion.mp h
        obtain ⟨h3, h4⟩ := mem_indepEdges_iff.mp h2
        have hx := h4 x (Sym2.mem_mk_left _ _)
        have hy := h4 y (Sym2.mem_mk_right _ _)
        have hgn : ∀ z ∈ L, g z = none := fun z hz => (hg z).mpr fun hr => mem_v3Rest.mp hr L hL hz
        exact ⟨by rwa [Sym2.mk_isDiag_iff] at h3, (v3Join_none hd e i₀ (hgn x hx) ⟨L, hL⟩ hx).trans
          (v3Join_none hd e i₀ (hgn y hy) ⟨L, hL⟩ hy).symm⟩
      · exact ⟨hxy, (v3Join_some e i₀ hx).trans (v3Join_some e i₀ hy).symm⟩

/-- Assembled colourings determine the removed family and the partial colouring. -/
theorem v3Join_injective {S S' : Finset (Finset (Fin n))}
    (hd : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id) (hd' : Set.PairwiseDisjoint (S' : Set (Finset (Fin n))) id)
    (hne : ∀ L ∈ S, L.Nonempty) (hne' : ∀ L ∈ S', L.Nonempty)
    (e : S ≃ Fin r) (e' : S' ≃ Fin r) (i₀ : Fin (l + r)) {g g' : Fin n → Option (Fin l)}
    (hg : ∀ x, g x = none ↔ x ∉ v3Rest S) (hg' : ∀ x, g' x = none ↔ x ∉ v3Rest S')
    (h : v3Join e i₀ g = v3Join e' i₀ g') : S = S' ∧ g = g' := by
  have key : ∀ {S S' : Finset (Finset (Fin n))} (_ : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id)
      (_ : Set.PairwiseDisjoint (S' : Set (Finset (Fin n))) id) (e : S ≃ Fin r) (e' : S' ≃ Fin r)
      {g g' : Fin n → Option (Fin l)} (_ : ∀ x, g x = none ↔ x ∉ v3Rest S) (_ : ∀ x, g' x = none ↔ x ∉ v3Rest S')
      (_ : v3Join e i₀ g = v3Join e' i₀ g'), ∀ x i, g x = some i → g' x = some i := by
    intro S S' hd hd' e e' g g' hg hg' h x i hx
    have h1 := congrFun h x
    rw [v3Join_some e i₀ hx] at h1
    cases hx' : g' x with
    | some i' =>
      rw [v3Join_some e' i₀ hx'] at h1
      rw [Fin.castAdd_injective _ _ h1]
    | none =>
      have h2 := (hg' x).mp hx'
      rw [mem_v3Rest] at h2
      push Not at h2
      obtain ⟨L, hL, hxL⟩ := h2
      rw [v3Join_none hd' e' i₀ hx' ⟨L, hL⟩ hxL] at h1
      exact absurd h1 (v3_castAdd_ne_natAdd _ _)
  have hgg : g = g' := by
    funext x
    cases hx : g x with
    | some i => exact (key hd hd' e e' hg hg' h x i hx).symm
    | none =>
      cases hx' : g' x with
      | some i => rw [key hd' hd e' e hg' hg h.symm x i hx'] at hx; cases hx
      | none => rfl
  refine ⟨?_, hgg⟩
  have hsub : ∀ {S S' : Finset (Finset (Fin n))} (_ : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id)
      (_ : Set.PairwiseDisjoint (S' : Set (Finset (Fin n))) id) (_ : ∀ L ∈ S, L.Nonempty) (e : S ≃ Fin r) (e' : S' ≃ Fin r)
      {g g' : Fin n → Option (Fin l)} (_ : ∀ x, g x = none ↔ x ∉ v3Rest S) (_ : ∀ x, g' x = none ↔ x ∉ v3Rest S')
      (_ : v3Join e i₀ g = v3Join e' i₀ g') (_ : g = g'), S ⊆ S' := by
    intro S S' hd hd' hne e e' g g' hg hg' h hgg L hL
    have hn : ∀ z ∈ L, g z = none := fun z hz => (hg z).mpr fun hr => mem_v3Rest.mp hr L hL hz
    -- the set of `S'` with the same colour
    let L' : S' := e'.symm (e ⟨L, hL⟩)
    have hcol : ∀ z, z ∈ L ↔ g z = none ∧ v3Join e i₀ g z = Fin.natAdd l (e ⟨L, hL⟩) := by
      intro z
      constructor
      · intro hz; exact ⟨hn z hz, v3Join_none hd e i₀ (hn z hz) ⟨L, hL⟩ hz⟩
      · rintro ⟨h1, h2⟩
        have h3 := (hg z).mp h1
        rw [mem_v3Rest] at h3
        push Not at h3
        obtain ⟨L₂, hL₂, hz₂⟩ := h3
        rw [v3Join_none hd e i₀ h1 ⟨L₂, hL₂⟩ hz₂] at h2
        have h4 := e.injective (Fin.natAdd_injective _ _ h2)
        have h5 : L₂ = L := congrArg Subtype.val h4
        exact h5 ▸ hz₂
    have hcol' : ∀ z, z ∈ L'.1 ↔ g' z = none ∧ v3Join e' i₀ g' z = Fin.natAdd l (e ⟨L, hL⟩) := by
      intro z
      have hn' : ∀ z ∈ L'.1, g' z = none := fun z hz => (hg' z).mpr fun hr => mem_v3Rest.mp hr L'.1 L'.2 hz
      constructor
      · intro hz
        refine ⟨hn' z hz, ?_⟩
        rw [v3Join_none hd' e' i₀ (hn' z hz) L' hz]; simp [L']
      · rintro ⟨h1, h2⟩
        have h3 := (hg' z).mp h1
        rw [mem_v3Rest] at h3
        push Not at h3
        obtain ⟨L₂, hL₂, hz₂⟩ := h3
        rw [v3Join_none hd' e' i₀ h1 ⟨L₂, hL₂⟩ hz₂] at h2
        have h4 := Fin.natAdd_injective _ _ h2
        have h5 : (⟨L₂, hL₂⟩ : S') = L' := by
          change _ = e'.symm (e ⟨L, hL⟩)
          rw [← h4, Equiv.symm_apply_apply]
        exact h5 ▸ hz₂
    have : L = L'.1 := by
      ext z; rw [hcol, hcol', ← h, ← hgg]
    rw [this]; exact L'.2
  exact Subset.antisymm (hsub hd hd' hne e e' hg hg' h hgg) (hsub hd' hd hne' e' e hg' hg h.symm hgg.symm)

/-- Sums over assembled colourings, for functions of the mask only. -/
theorem v3_assemble {F : Finset (Finset (Fin n))} (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id)
    (hne : ∀ L ∈ F, L.Nonempty) (hlr : 0 < l + r) (A : Finset (Finset (Fin n)) → Finset (Fin n → Option (Fin l)))
    (hA : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, ∀ x, g x = none ↔ x ∉ v3Rest S) :
    ∃ 𝒜 : Finset (Fin n → Fin (l + r)), ∀ Φ : Finset (Sym2 (Fin n)) → ℝ,
      ∑ f ∈ 𝒜, Φ (monoEdges f) = ∑ S ∈ F.powersetCard r, ∑ g ∈ A S, Φ (S.biUnion indepEdges ∪ v3PMono g) := by
  let i₀ : Fin (l + r) := ⟨0, hlr⟩
  let E : ∀ S : Finset (Finset (Fin n)), S ∈ F.powersetCard r → (S ≃ Fin r) := fun S hS =>
    S.equivFinOfCardEq (mem_powersetCard.mp hS).2
  let J : (Σ _ : Finset (Finset (Fin n)), (Fin n → Option (Fin l))) → (Fin n → Fin (l + r)) := fun z =>
    if h : z.1 ∈ F.powersetCard r then v3Join (E z.1 h) i₀ z.2 else fun _ => i₀
  let D := (F.powersetCard r).sigma A
  have hsub : ∀ S ∈ F.powersetCard r, Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id := fun S hS L hL L' hL' h =>
    hd ((mem_powersetCard.mp hS).1 hL) ((mem_powersetCard.mp hS).1 hL') h
  refine ⟨D.image J, fun Φ => ?_⟩
  rw [sum_image, sum_sigma]
  · refine sum_congr rfl fun S hS => sum_congr rfl fun g hg => ?_
    dsimp only [J]
    rw [dite_eq_left hS, v3Join_mono (hsub S hS) _ _ (hA S hS g hg)]
  · rintro ⟨S, g⟩ hz ⟨S', g'⟩ hz' h
    obtain ⟨h1, h2⟩ := mem_sigma.mp hz
    obtain ⟨h1', h2'⟩ := mem_sigma.mp hz'
    dsimp only [J] at h h1 h1' h2 h2'
    rw [dite_eq_left h1, dite_eq_left h1'] at h
    obtain ⟨e1, e2⟩ := v3Join_injective (hsub S h1) (hsub S' h1') (fun L hL => hne L ((mem_powersetCard.mp h1).1 hL))
      (fun L hL => hne L ((mem_powersetCard.mp h1').1 hL)) _ _ i₀ (hA S h1 g h2) (hA S' h1' g' h2') h
    subst e1; subst e2; rfl

/-- The expected number of classes of size `a - 1` is small against the supply of such sets. -/
theorem v3_Rb_small {ρ₀ : ℝ} (hρ : 0 < ρ₀) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ v l : ℕ, v ≤ n → n ≤ 2 * v → 1 ≤ l →
    |(v : ℝ) / l - v3S0 n p| ≤ 1 →
    (l * v3PiExtrap (v3ACut n p - 1) (v3q p) ((v : ℝ) / l) (v3ACut n p - 1)) ^ 2 ≤ ρ₀ * v3Mu n p (v3ACut n p - 1) := by
  obtain ⟨Λ₀, h0, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  refine ⟨max Λ₀ (10 ^ 4 * Real.exp 100 / ρ₀), h0.trans (le_max_left _ _), fun n p h v l hvn hnv hl hs => ?_⟩
  obtain ⟨hs0, hsH, hA1, _, _, hπ⟩ := hwin n p (h.mono (le_max_left _ _)) (v3ACut n p - 1) (Or.inr rfl) _ (hs.trans (by norm_num))
  have hLρ : 10 ^ 4 * Real.exp 100 / ρ₀ ≤ v3L n := (le_max_right _ _).trans h.big
  rw [div_le_iff₀ hρ] at hLρ
  have hL := h.L0
  have hL4 := h.L4
  have hH0 := h.H0
  have hq0 := h.q0
  have hn := h.n0
  have ha100 := h.a100
  have hp0 := h.p0
  have hs1' := h.s1
  have hs2' := h.s2
  have hm1 := h.muL
  have hm3 := h.m3
  have hmu := h.mu0
  obtain ⟨hν, _⟩ := v3SaddleNu_spec hA1 (v3q p) hs0 (by linarith only [hsH, hH0])
  have hbr : ((v3ACut n p - 1 : ℕ) : ℝ) = v3ACut n p - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set b := v3ACut n p - 1
  set q := v3q p
  set s := (v : ℝ) / l
  have hl0 : 0 < (l : ℝ) := by positivity
  have hπ0 : 0 < v3PiExtrap b q s b := div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)
  obtain ⟨u1, u2⟩ := abs_le.mp hs
  -- `4 H ≥ ln n - 4`
  have hH4 : v3L n - 4 ≤ 4 * v3H p := by
    have h1 : q ≤ p + p ^ 2 := v3q_le_p_add_sq hp0.le h.ph
    have h2 : (1 - p) * q ≤ p := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - p by linarith only [h.ph])
      nlinarith only [this, pow_pos hp0 3, show (1 - p) * (p + p ^ 2) = p - p ^ 3 by ring]
    have h3 := mul_le_mul_of_nonneg_right h2 hH0.le
    have h4 : (1 - p) ≤ p * v3H p := by
      have : (1 - p) * q * v3H p = 1 - p := by rw [mul_assoc, h.qH, mul_one]
      linarith only [this, h3]
    have h5 := mul_le_mul_of_nonneg_right h4 hL.le
    have h6 := mul_le_mul_of_nonneg_right h.p4 hH0.le
    linarith only [h5, h6, h.p4, show p * v3H p * v3L n = p * v3L n * v3H p by ring, show (1 - p) * v3L n = v3L n - p * v3L n by ring]
  have hπb : v3PiExtrap b q s b ^ 2 ≤ Real.exp (80 - 4 * v3H p) * (1 / v3L n) := by
    have h2 := (abs_le.mp (hπ b (by rw [hbr, abs_le]; constructor <;> linarith only [h.a1, h.a2, u1, u2, h.H2, hL4, hH0]))).2
    have h4 : (2 * v3H p - 14) ^ 2 ≤ ((b : ℝ) - s) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [h.H1, hL4]) (by rw [hbr]; linarith only [h.a1, u2]) 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ q / 2 by positivity)
    have h6 : q / 2 * (2 * v3H p - 14) ^ 2 = 2 * v3H p - 28 + 98 * q := by
      linear_combination (2 * v3H p - 28) * h.qH
    have h7 : 0 ≤ 1 / s / 2 * ((b : ℝ) - s) ^ 2 := by positivity
    have h8 : Real.log (v3L n) ≤ Real.log (2 * Real.pi / q) + 2 := by
      have h9 : v3L n ≤ 2 * Real.pi / q * Real.exp 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
        have h10 := Real.pi_gt_three
        have h11 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        have h12 := mul_le_mul h10.le h11 (by norm_num) (by linarith only [h10])
        linarith only [h12, h.q5]
      have h10 := Real.log_le_log hL h9
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h10
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      one_div, Real.log_inv]
    push_cast
    linarith only [h2, h5, h6, h7, h8, hq0, show -((q + 1 / s) / 2) * ((b : ℝ) - s) ^ 2 = -(q / 2 * ((b : ℝ) - s) ^ 2) - 1 / s / 2 * ((b : ℝ) - s) ^ 2 by ring]
  -- the number of colours
  have hls : (l : ℝ) * v3L n ^ 2 ≤ 4 * n := by
    have h1 : (v : ℝ) = l * s := by change (v : ℝ) = l * ((v : ℝ) / l); field_simp
    have h2 : (v : ℝ) ≤ n := by exact_mod_cast hvn
    have h3 := mul_le_mul_of_nonneg_left (show v3L n ^ 2 ≤ 4 * s by nlinarith only [hs1', u1, hL4]) hl0.le
    linarith only [h1, h2, h3]
  have hmub : n ≤ 2 * v3L n ^ 3 * v3Mu n p b := by
    have h1 : n / (2 * v3L n ^ 2) * v3Mu n p (v3ACut n p) ≤ v3Mu n p b := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hmu.le) hm3
      exact div_le_div_of_nonneg_left hn.le h.s0 hs2'
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * v3L n ^ 3 by positivity)
    have h3 : 2 * v3L n ^ 3 * (n / (2 * v3L n ^ 2) * v3Mu n p (v3ACut n p)) = n * (v3L n * v3Mu n p (v3ACut n p)) := by field_simp
    have h4 := mul_le_mul_of_nonneg_left hm1 hn.le
    linarith only [h2, h3, h4]
  have he : (n : ℝ) * Real.exp (80 - 4 * v3H p) ≤ Real.exp 100 := by
    conv_lhs => rw [h.nexp]
    rw [← Real.exp_add, Real.exp_le_exp]; linarith only [hH4]
  rw [mul_pow]
  have h1 : (l : ℝ) ^ 2 * v3PiExtrap b q s b ^ 2 ≤ (l : ℝ) ^ 2 * (Real.exp (80 - 4 * v3H p) * (1 / v3L n)) := mul_le_mul_of_nonneg_left hπb (sq_nonneg _)
  refine h1.trans ?_
  have h2 := pow_le_pow_left₀ (by positivity) hls 2
  have h3 : v3L n ^ 5 * ((l : ℝ) ^ 2 * (Real.exp (80 - 4 * v3H p) * (1 / v3L n))) = ((l : ℝ) * v3L n ^ 2) ^ 2 * Real.exp (80 - 4 * v3H p) := by field_simp
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (80 - 4 * v3H p)).le
  have h5 := mul_le_mul_of_nonneg_left he (show 0 ≤ 16 * (n : ℝ) by positivity)
  have h6 := mul_le_mul_of_nonneg_left hmub (show 0 ≤ 16 * Real.exp 100 by positivity)
  have hmub0 : 0 ≤ v3Mu n p b := v3Mu_nonneg _ _ h.pl1.le
  have h7 := mul_le_mul_of_nonneg_right hLρ (show 0 ≤ v3L n ^ 4 * v3Mu n p b by positivity)
  have h8 : v3L n ^ 3 ≤ v3L n ^ 4 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
  have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ Real.exp 100 * v3Mu n p b by positivity)
  have h10 : v3L n ^ 5 * ((l : ℝ) ^ 2 * (Real.exp (80 - 4 * v3H p) * (1 / v3L n))) ≤ v3L n ^ 5 * (ρ₀ * v3Mu n p b) := by
    rw [h3]
    have h11 : 0 ≤ Real.exp 100 * v3L n ^ 4 * v3Mu n p b := by positivity
    linarith only [h4, h5, h6, h7, h9, h11]
  exact le_of_mul_le_mul_left h10 (by positivity)

end ChiGnpE2E
