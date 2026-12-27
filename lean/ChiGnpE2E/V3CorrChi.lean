module

public import ChiGnpE2E.V3CorrLoc
public import ChiGnpE2E.V3CorrInterior
public import ChiGnpE2E.V3CorrRealize
import Mathlib.Tactic

/-!
# Limit Laws for the Chromatic Number (`V3CorrChi`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The limit laws of Wave 2 for `𝔉_k`, transferred to `χ(G(n, p))` by Theorem A and the centre `z_n`:
* `chi_interior`: Theorem 1.11(a), the normal limit at interior phases;
* `chi_cheap`: Theorem 1.11(b), the normal limit at every phase when packing is cheap;
* `chi_collapse`: Theorem 1.12(a), collapse at the scale `σ_n` in the window (15);
* `chi_normal_fixed_c0`, `chi_crowding_fixed_c0`: the change at `c₀ = 2` for `p = c₀ / log log n`.

The scale is `σ_n = A / D`, with `A` evaluated at `⌊z_n⌋`. All statements are for `G(n, p)`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: From `𝔉_k` to `χ` along a sequence -/

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ}

theorem T_div_AA (Q : CSeq N K P) :
    Tendsto (fun j => v3L (N j) ^ 12 / SZ.AA (N j) (K j) (P j)) atTop (𝓝 0) :=
  Q.div_AA (fun j => by have := (Q.S j).L_pos; positivity) fun j =>
    ((Q.S j).Lpow (i := 12) (by norm_num)).trans
      (Real.exp_le_exp.mpr (by have := (Q.S j).L_pos; linarith))

theorem errs (Q : CSeq N K P) :
    Tendsto (fun j => 5 * Real.exp (-(1 / 1000) * v3L (N j))) atTop (𝓝 0) ∧
      Tendsto (fun j => 3 / Real.log (v3L (N j))) atTop (𝓝 0) := by
  constructor
  · have := (Q.exp_neg_L (show (0 : ℝ) < 1 / 1000 by norm_num)).const_mul 5
    rw [mul_zero] at this
    exact this.congr fun j => by ring_nf
  · exact (Real.tendsto_log_atTop.comp Q.hL).const_div_atTop 3

/-- **Transfer.** If `(𝔉_K - E 𝔉_K) / A` has the limit function `Ψ` at all `y ≠ 0`, `Ψ` is continuous at `-t`,
and `E 𝔉_K / A → t`, then `P(χ ≤ K) → 1 - Ψ(-t)`. -/
theorem chi_limit (Q : CSeq N K P) {Ψ : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt Ψ (-t))
    (hF : ∀ y : ℝ, y ≠ 0 → Tendsto (fun j => gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ y * SZ.AA (N j) (K j) (P j))) atTop (𝓝 (Ψ y)))
    (ht : Tendsto (fun j => gnpExp (N j) (P j) (F (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j)) atTop (𝓝 t)) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => G.chromaticNumber ≤ (K j : ℕ∞))) atTop
      (𝓝 (1 - Ψ (-t))) := by
  have hT := Q.T_div_AA
  obtain ⟨e1, e2⟩ := Q.errs
  have hne : ∀ᶠ y : ℝ in 𝓝[≠] (-t), y ≠ 0 := by
    by_cases h : -t = 0
    · rw [h]; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
  rw [tendsto_order]
  constructor
  · intro c hc1
    -- choose `y > -t` with `1 - Ψ y > c`
    have g1 : ∀ᶠ y in 𝓝 (-t), Ψ y < 1 - c :=
      hc.eventually (gt_mem_nhds (show Ψ (-t) < 1 - c by linarith))
    have g2 : ∀ᶠ y in 𝓝[>] (-t), y ≠ 0 :=
      nhdsWithin_mono _ (show Set.Ioi (-t) ⊆ {-t}ᶜ from fun _ hy => ne_of_gt hy) hne
    have h1 : ∀ᶠ y in 𝓝[>] (-t), Ψ y < 1 - c ∧ y ≠ 0 := (eventually_nhdsWithin_of_eventually_nhds g1).and g2
    obtain ⟨y, ⟨hy1, hy0⟩, hy2⟩ := (h1.and self_mem_nhdsWithin).exists
    have hy2' : -t < y := hy2
    have h2 : ∀ᶠ j in atTop, v3L (N j) ^ 12 / SZ.AA (N j) (K j) (P j)
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j) < y :=
      (hT.sub ht).eventually (gt_mem_nhds (by linarith))
    have h3 : Tendsto (fun j => 1 - gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ y * SZ.AA (N j) (K j) (P j))
        - 5 * Real.exp (-(1 / 1000) * v3L (N j))) atTop (𝓝 (1 - Ψ y - 0)) := ((hF y hy0).const_sub 1).sub e1
    filter_upwards [h2, h3.eventually (lt_mem_nhds (show c < 1 - Ψ y - 0 by linarith))] with j h4 h5
    have S := Q.S j
    refine h5.trans_le (le_trans ?_ S.chi_prob_ge)
    have h6 := gnpProb_mono (n := N j) S.hp0.le S.hp1.le
      (E₁ := fun G => F (N j) (K j) (P j) G < v3L (N j) ^ 12)
      (E₂ := fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ y * SZ.AA (N j) (K j) (P j)) (fun G hG => by
        rw [← sub_div, div_lt_iff₀ S.AA_pos] at h4
        linarith)
    linarith
  · intro c hc1
    have g1 : ∀ᶠ y in 𝓝 (-t), 1 - c < Ψ y :=
      hc.eventually (lt_mem_nhds (show 1 - c < Ψ (-t) by linarith))
    have g2 : ∀ᶠ y in 𝓝[<] (-t), y ≠ 0 :=
      nhdsWithin_mono _ (show Set.Iio (-t) ⊆ {-t}ᶜ from fun _ hy => ne_of_lt hy) hne
    have h1 : ∀ᶠ y in 𝓝[<] (-t), 1 - c < Ψ y ∧ y ≠ 0 := (eventually_nhdsWithin_of_eventually_nhds g1).and g2
    obtain ⟨y, ⟨hy1, hy0⟩, hy2⟩ := (h1.and self_mem_nhdsWithin).exists
    have hy2' : y < -t := hy2
    have h2 : ∀ᶠ j in atTop, y < -(v3L (N j) ^ 12 / SZ.AA (N j) (K j) (P j))
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j) :=
      (hT.neg.sub ht).eventually (lt_mem_nhds (by linarith))
    have h3 : Tendsto (fun j => 1 - gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ y * SZ.AA (N j) (K j) (P j))
        + 3 / Real.log (v3L (N j))) atTop (𝓝 (1 - Ψ y + 0)) := ((hF y hy0).const_sub 1).add e2
    filter_upwards [h2, h3.eventually (gt_mem_nhds (show 1 - Ψ y + 0 < c by linarith))] with j h4 h5
    have S := Q.S j
    refine lt_of_le_of_lt (S.chi_prob_le.trans ?_) h5
    have h6 := gnpProb_mono (n := N j) S.hp0.le S.hp1.le
      (E₁ := fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ y * SZ.AA (N j) (K j) (P j))
      (E₂ := fun G => F (N j) (K j) (P j) G < -v3L (N j) ^ 12) (fun G hG => by
        rw [← neg_div, ← sub_div, lt_div_iff₀ S.AA_pos] at h4
        linarith)
    linarith

end CSeq

/-! ### Part 2: Centring at `z_n` and scaling by `σ_n` -/

/-- A sequence `(n_j, p_j)` in the corridor with `n_j → ∞`. -/
structure RSeq (N : ℕ → ℕ) (P : ℕ → ℝ) : Prop where
  R : ∀ j, RG 3000 (N j) (P j)
  hL : Tendsto (fun j => v3L (N j)) atTop atTop

/-- `χ(G)` as a real number. -/
noncomputable def chiR {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := (G.chromaticNumber.toNat : ℝ)

theorem chiR_le {n : ℕ} (G : SimpleGraph (Fin n)) {x : ℝ} (hx : 0 ≤ x) :
    chiR G ≤ x ↔ G.chromaticNumber ≤ (⌊x⌋₊ : ℕ∞) := by
  have hfin : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (by simpa using G.colorable_of_fintype.chromaticNumber_le)
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
  unfold chiR
  rw [← hc, ENat.toNat_natCast, ← Nat.le_floor_iff hx, Nat.cast_le]

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

theorem base (Q : RSeq N P) : CSeq N (fun j => RG.k0 (N j) (P j)) P := ⟨fun j => (Q.R j).sz_k0, Q.hL⟩

/-- `σ_n → ∞`. -/
theorem inv_sig (Q : RSeq N P) : Tendsto (fun j => 1 / RG.sig (N j) (P j)) atTop (𝓝 0) := by
  have h := Q.base.div_AA (f := fun j => v3D (N j) (P j)) (fun j => (Q.R j).sig_facts.1.le) fun j => by
    have S := (Q.R j).sz_k0
    refine S.D_bounds.2.trans ((S.Lpow (i := 6) (by norm_num)).trans (Real.exp_le_exp.mpr ?_))
    have := S.L_pos; linarith
  refine h.congr fun j => ?_
  unfold RG.sig
  rw [one_div_div]

/-- A bounded multiple of `σ_n` is below `n / (2 L^{10})`. -/
theorem small_shift (Q : RSeq N P) (x : ℝ) :
    ∀ᶠ j in atTop, |x * RG.sig (N j) (P j)| ≤ N j / v3L (N j) ^ 10 / 2 := by
  have h1 := (Q.base.exp_neg_L (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul (18 * |x|)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (Iic_mem_nhds one_pos)] with j hj
  have S := (Q.R j).sz_k0
  have hL := S.L_pos
  obtain ⟨-, -, h3, h4, -⟩ := (Q.R j).sig_facts
  have hsq : Real.sqrt (N j) = Real.exp (v3L (N j) / 2) := by
    rw [← S.exp_L, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  have h5 := S.Lpow (i := 10) (by norm_num)
  have h6 : v3L (N j) ^ 10 ≤ Real.exp (1 / 4 * v3L (N j)) := h5.trans (Real.exp_le_exp.mpr (by linarith))
  rw [abs_mul, abs_of_pos h3, div_div, le_div_iff₀ (by positivity)]
  have hj' : 18 * |x| * Real.exp (-(1 / 4 * v3L (N j))) ≤ 1 := hj
  calc |x| * RG.sig (N j) (P j) * (v3L (N j) ^ 10 * 2)
      ≤ |x| * (9 * Real.exp (v3L (N j) / 2)) * (Real.exp (1 / 4 * v3L (N j)) * 2) := by
        rw [← hsq]; gcongr
    _ = 18 * |x| * Real.exp (-(1 / 4 * v3L (N j))) * Real.exp (v3L (N j)) := by
        have e : Real.exp (v3L (N j)) = Real.exp (v3L (N j) / 2) * Real.exp (1 / 4 * v3L (N j))
            * Real.exp (1 / 4 * v3L (N j)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-(1 / 4 * v3L (N j))) * Real.exp (1 / 4 * v3L (N j)) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [e]
        linear_combination (-(18 * |x| * Real.exp (v3L (N j) / 2) * Real.exp (1 / 4 * v3L (N j)))) * e2
    _ ≤ 1 * Real.exp (v3L (N j)) := by gcongr
    _ = _ := by rw [one_mul, S.exp_L]

/-- **The limit law for `χ` around `z_n`**, from limit laws for `𝔉_K` along all sequences `K` in the band.
The shift `d` is asymptotic to `x σ_n`. -/
theorem chi_shift (Q : RSeq N P) {Ψ : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt Ψ (-x)) {d : ℕ → ℝ}
    (hd : Tendsto (fun j => d j / RG.sig (N j) (P j)) atTop (𝓝 x))
    (hF : ∀ K : ℕ → ℕ, CSeq N K P → ∀ y : ℝ, y ≠ 0 → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
        F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))
          ≤ y * SZ.AA (N j) (K j) (P j))) atTop (𝓝 (Ψ y))) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      chiR G ≤ center 3000 (N j) (P j) + d j)) atTop (𝓝 (1 - Ψ (-x))) := by
  set σ := fun j => RG.sig (N j) (P j) with hσ
  set k := fun j => ⌊center 3000 (N j) (P j) + d j⌋₊ with hk
  set K : ℕ → ℕ := fun j => if SZ (N j) (k j) (P j) then k j else RG.k0 (N j) (P j) with hK
  have QK : CSeq N K P := ⟨fun j => by
    simp only [hK]; split_ifs with h
    · exact h
    · exact (Q.R j).sz_k0, Q.hL⟩
  have hsm : ∀ᶠ j in atTop, |d j| ≤ N j / v3L (N j) ^ 10 / 2 := by
    filter_upwards [Q.small_shift (|x| + 1),
      hd.abs.eventually (Iic_mem_nhds (show |x| < |x| + 1 by linarith))] with j h1 h2
    have h3 : |d j / RG.sig (N j) (P j)| ≤ |x| + 1 := h2
    have h4 := (Q.R j).sig_facts.2.2.1
    rw [abs_div, abs_of_pos h4, div_le_iff₀ h4] at h3
    rw [abs_mul, abs_of_pos h4, abs_of_nonneg (by positivity : 0 ≤ |x| + 1)] at h1
    exact h3.trans h1
  have hKk : ∀ᶠ j in atTop, K j = k j := by
    filter_upwards [hsm] with j hj
    simp only [hK]
    exact ite_eq_left ((Q.R j).at_shift hj).1
  -- the mean divided by the scale
  have hmean : Tendsto (fun j => gnpExp (N j) (P j) (F (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j))
      atTop (𝓝 x) := by
    have hL1 := QK.one_div_L
    have hs1 := Q.inv_sig
    have hE : Tendsto (fun j => Real.exp (60 * (1 / v3L (N j)))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto _).comp (hL1.const_mul 60)
      rw [mul_zero, Real.exp_zero] at this
      exact this
    -- at the fixed scale
    have hE2 : Tendsto (fun j => 1 / σ j + 11 * (1 / v3L (N j)) * (|d j / σ j| + 4 * (1 / σ j))) atTop (𝓝 0) := by
      have := hs1.add ((hL1.const_mul 11).mul (hd.abs.add (hs1.const_mul 4)))
      simpa using this
    have h0 : Tendsto (fun j => gnpExp (N j) (P j) (F (N j) (K j) (P j))
        / SZ.AA (N j) (RG.k0 (N j) (P j)) (P j)) atTop (𝓝 x) := by
      have h00 : Tendsto (fun j => gnpExp (N j) (P j) (F (N j) (K j) (P j))
          / SZ.AA (N j) (RG.k0 (N j) (P j)) (P j) - d j / σ j) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hE2
        filter_upwards [hsm, hKk] with j h1 h2
        obtain ⟨d1, d2, d3, -, -⟩ := (Q.R j).sig_facts
        have h3 := ((Q.R j).at_shift h1).2.1
        rw [Real.norm_eq_abs, h2, d2]
        change |gnpExp (N j) (P j) (F (N j) (k j) (P j)) / (σ j * v3D (N j) (P j)) - d j / σ j| ≤ _
        have d3' : 0 < σ j := d3
        have e : gnpExp (N j) (P j) (F (N j) (k j) (P j)) / (σ j * v3D (N j) (P j)) - d j / σ j
            = (gnpExp (N j) (P j) (F (N j) (k j) (P j)) - d j * v3D (N j) (P j))
                / (σ j * v3D (N j) (P j)) := by field_simp
        rw [e, abs_div, abs_of_pos (mul_pos d3' d1), div_le_iff₀ (mul_pos d3' d1), abs_div, abs_of_pos d3']
        refine h3.trans (le_of_eq ?_)
        field_simp
      have := h00.add hd
      rw [zero_add] at this
      exact this.congr fun j => by ring
    have hratio : Tendsto (fun j => SZ.AA (N j) (RG.k0 (N j) (P j)) (P j) / SZ.AA (N j) (K j) (P j))
        atTop (𝓝 1) := by
      have hE' : Tendsto (fun j => (Real.exp (60 * (1 / v3L (N j))))⁻¹) atTop (𝓝 1) := by
        simpa using hE.inv₀ one_ne_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE' hE ?_ ?_
      · filter_upwards [hsm, hKk] with j h1 h2
        have h3 := ((Q.R j).at_shift h1).2.2.1
        have hA := (QK.S j).AA_pos
        rw [le_div_iff₀ hA, inv_mul_le_iff₀ (Real.exp_pos _), mul_one_div, h2]
        exact h3
      · filter_upwards [hsm, hKk] with j h1 h2
        have h3 := ((Q.R j).at_shift h1).2.2.2
        have hA := (QK.S j).AA_pos
        rw [div_le_iff₀ hA, mul_one_div, h2]
        exact h3
    have h1 := h0.mul hratio
    rw [mul_one] at h1
    refine h1.congr fun j => ?_
    have := (Q.R j).sz_k0.AA_pos
    field_simp
  have hlim := QK.chi_limit hc (hF K QK) hmean
  refine hlim.congr' ?_
  filter_upwards [hsm, hKk] with j h1 h2
  have h3 : 0 ≤ center 3000 (N j) (P j) + d j := by
    by_contra h
    have S := ((Q.R j).at_shift h1).1.hk
    have h4 : ⌊center 3000 (N j) (P j) + d j⌋₊ = 0 :=
      Nat.floor_of_nonpos (not_le.mp h).le
    omega
  rw [h2]
  congr 1
  funext G
  exact propext (chiR_le G h3).symm

/-- The case `d = x σ_n`. -/
theorem chi_scaled (Q : RSeq N P) {Ψ : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt Ψ (-x))
    (hF : ∀ K : ℕ → ℕ, CSeq N K P → ∀ y : ℝ, y ≠ 0 → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
        F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))
          ≤ y * SZ.AA (N j) (K j) (P j))) atTop (𝓝 (Ψ y))) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      chiR G ≤ center 3000 (N j) (P j) + x * RG.sig (N j) (P j))) atTop (𝓝 (1 - Ψ (-x))) := by
  refine Q.chi_shift hc ((tendsto_const_nhds (x := x)).congr fun j => ?_) hF
  have := (Q.R j).sig_facts.2.2.1
  field_simp

/-! ### Part 3: Theorems 1.11 and 1.12 for `χ(G(n, p))` -/

/-- **Theorem 1.11(a) for `G(n, p)`**: at interior phases `(χ - z_n) / σ_n → N(0, 1)` in distribution. -/
theorem chi_interior (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {c₀ : ℝ} (hc : 0 < c₀)
    (hlo : ∀ᶠ j in atTop, c₀ * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c₀) * v3L (N j)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      chiR G ≤ center 3000 (N j) (P j) + x * RG.sig (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  have h := Q.chi_scaled (Ψ := stdNormalCDF) (x := x) continuous_stdNormalCDF.continuousAt
    fun K QK y _ => QK.clt_interior hH hc hlo hhi y
  rwa [show 1 - stdNormalCDF (-x) = stdNormalCDF x by linarith [stdNormalCDF_symm x]] at h

/-- **Theorem 1.11(b) for `G(n, p)`**: if `H → ∞` and `P_∘ = T s₀² / n → 0`, then `(χ - z_n) / σ_n → N(0, 1)` in
distribution, with no condition on the phase. -/
theorem chi_cheap (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop)
    (hP : Tendsto (fun j => Pcirc (N j) (P j)) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      chiR G ≤ center 3000 (N j) (P j) + x * RG.sig (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  have h := Q.chi_scaled (Ψ := stdNormalCDF) (x := x) continuous_stdNormalCDF.continuousAt
    fun K QK y _ => QK.clt_cheap hH hP y
  rwa [show 1 - stdNormalCDF (-x) = stdNormalCDF x by linarith [stdNormalCDF_symm x]] at h

/-- Collapse of `𝔉_K` along all `K` gives collapse of `χ`. -/
theorem chi_collapse_of (Q : RSeq N P)
    (hcol : ∀ K : ℕ → ℕ, CSeq N K P → ∀ η : ℝ, 0 < η → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * SZ.AA (N j) (K j) (P j)
        < |F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))|)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * RG.sig (N j) (P j) < |chiR G - center 3000 (N j) (P j)|)) atTop (𝓝 0) := by
  set Ψ : ℝ → ℝ := fun y => if 0 < y then 1 else 0 with hΨ
  have hF : ∀ K : ℕ → ℕ, CSeq N K P → ∀ y : ℝ, y ≠ 0 → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
        F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))
          ≤ y * SZ.AA (N j) (K j) (P j))) atTop (𝓝 (Ψ y)) := by
    intro K QK y hy
    rcases hy.lt_or_gt with h | h
    · have e : Ψ y = 0 := by simp only [hΨ]; exact ite_eq_right (not_lt.mpr h.le)
      rw [e]
      refine squeeze_zero (fun j => gnpProb_nonneg (QK.S j).hp0.le (QK.S j).hp1.le _) (fun j => ?_)
        (hcol K QK (-y / 2) (by linarith))
      refine gnpProb_mono (QK.S j).hp0.le (QK.S j).hp1.le fun G hG => ?_
      have hA := (QK.S j).AA_pos
      have h1 := neg_abs_le (F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j)))
      have h2 : y / 2 * SZ.AA (N j) (K j) (P j) < 0 := mul_neg_of_neg_of_pos (by linarith) hA
      linarith
    · have e : Ψ y = 1 - 0 := by simp only [hΨ]; rw [ite_eq_left h, sub_zero]
      rw [e]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((hcol K QK y h).const_sub 1)
        (by rw [sub_zero]; exact tendsto_const_nhds) (fun j => ?_)
        (fun j => gnpProb_le_one (QK.S j).hp0.le (QK.S j).hp1.le _)
      change 1 - gnpProb _ _ _ ≤ _
      rw [← gnpProb_compl]
      refine gnpProb_mono (QK.S j).hp0.le (QK.S j).hp1.le fun G hG => ?_
      exact (le_abs_self _).trans (not_lt.mp hG)
  have hcont : ∀ y : ℝ, y ≠ 0 → ContinuousAt Ψ y := by
    intro y hy
    rcases hy.lt_or_gt with h | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with u hu
      simp only [hΨ]; exact (ite_eq_right (not_lt.mpr (le_of_lt hu))).symm
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [lt_mem_nhds h] with u hu
      simp only [hΨ]; exact (ite_eq_left hu).symm
  have up := Q.chi_scaled (x := η) (hcont (-η) (by linarith)) hF
  have lo := Q.chi_scaled (x := -η) (hcont (- -η) (by linarith)) hF
  have e1 : Ψ (-η) = 0 := by simp only [hΨ]; exact ite_eq_right (by linarith)
  have e2 : Ψ (- -η) = 1 := by simp only [hΨ]; exact ite_eq_left (by linarith)
  rw [e1, sub_zero] at up
  rw [e2, sub_self] at lo
  have h := (up.const_sub 1).add lo
  rw [sub_self, zero_add] at h
  refine squeeze_zero (fun j => gnpProb_nonneg (Q.R j).hp0.le (Q.R j).hp1.le _) (fun j => ?_) h
  have hp0 := (Q.R j).hp0.le
  have hp1 := (Q.R j).hp1.le
  rw [← gnpProb_compl]
  refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ?_) (gnpProb_union_le hp0 hp1 _ _)
  by_contra h1
  push Not at h1
  have : |chiR G - center 3000 (N j) (P j)| ≤ η * RG.sig (N j) (P j) := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  linarith

/-- **Theorem 1.12(a) for `G(n, p)`**: in the window (15), `(χ - z_n) / σ_n → 0` in probability. -/
theorem chi_collapse (Q : RSeq N P) {u : ℕ → ℕ}
    (hu : ∀ j, u j = v3ACut (N j) (P j) ∨ u j = v3ACut (N j) (P j) - 1)
    (h1 : Tendsto (fun j => SZ.PPu (N j) (P j) (u j)) atTop atTop)
    (h2 : Tendsto (fun j => v3Mu (N j) (P j) (u j) / (v3TwoLayerT (N j) (P j) * SZ.hPu (N j) (P j) (u j)))
      atTop atTop)
    (h3 : Tendsto (fun j => v3Mu (N j) (P j) (u j) * Real.sqrt (SZ.hPu (N j) (P j) (u j))
      / v3TwoLayerT (N j) (P j)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      η * RG.sig (N j) (P j) < |chiR G - center 3000 (N j) (P j)|)) atTop (𝓝 0) :=
  Q.chi_collapse_of (fun _ QK _ h => QK.collapse hu h1 h2 h3 h) hη

end RSeq

end ChiGnpE2E.Corr
