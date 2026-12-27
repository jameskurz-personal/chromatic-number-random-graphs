module

public import ChiGnpE2E.V3LargeSupplyBasic
public import ChiGnpE2E.V3CappedSecondMoment

/-!
# Large-Supply Regime: Pairs of Partitions Agreeing on Almost All Vertices

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Paper 13 v3, Section 11.4 (`139B` §§8, 13.3): for the rounded large-supply profile `b` and a fixed
partition `σ` with profile `b`, the conditional properness probabilities of all partitions `τ` with
profile `b` sharing more than `(1 - e^{-100}) n` vertices with `σ` in large cells sum to at most
`|Stab b| · exp (46 s₀)`. Each such `τ` is relabelled to its optimal orientation relative to `σ`;
the fibres of this relabelling have at most `|Stab b|` elements.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-- The conditional avoidance probability in `G(n, M)` as a power of `1 - M / N`. -/
theorem v3ls_near_cond_le {n M k : ℕ} (σ τ : Fin n → Fin k)
    (hMU : M + (monoEdges σ ∪ monoEdges τ).card ≤ n.choose 2)
    (hpM : (M : ℝ) / (n.choose 2 : ℝ) < 1) :
    gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ))
        / gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ))
      ≤ Real.exp (-(-Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)))
          * ((monoEdges τ \ monoEdges σ).card : ℝ)) := by
  have hconv : ∀ F : Finset (Sym2 (Fin n)),
      gnmProb n M (fun G => Disjoint G.edgeFinset F)
        = fixedCardProb (edgePairs n) M (fun E => Disjoint E F) := by
    intro F
    rw [← fixedCardProb_edgePairs_eq_gnmProb]
    refine fixedCardProb_congr _ _ fun T hT => ?_
    rw [edgeFinset_graphOfFinset (Finset.mem_powersetCard.mp hT).1]
  have h := v3_fixedCardProb_cond_new_le (edgePairs n) (monoEdges σ) (monoEdges τ)
    (monoEdges_subset_edgePairs σ) (monoEdges_subset_edgePairs τ) (M := M)
    (by rw [card_edgePairs]; exact hMU)
  rw [card_edgePairs] at h
  rw [hconv, hconv]
  refine h.trans (le_of_eq ?_)
  rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith)]

/-- Relabelling colours does not change the monochromatic pairs. -/
theorem v3ls_near_monoEdges_perm {n k : ℕ} (π : Equiv.Perm (Fin k)) (τ : Fin n → Fin k) :
    monoEdges (fun v => π (τ v)) = monoEdges τ := by
  have hclass : ∀ c, colorClassFinset (fun v => π (τ v)) c = colorClassFinset τ (π.symm c) := by
    intro c; ext v; simp [colorClassFinset, ← Equiv.eq_symm_apply]
  unfold monoEdges
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hclass]
  exact ⟨fun ⟨c, hc⟩ => ⟨_, hc⟩, fun ⟨c, hc⟩ => ⟨π c, by simpa using hc⟩⟩

theorem v3ls_near_class_perm {n k : ℕ} (π : Equiv.Perm (Fin k)) (τ : Fin n → Fin k) (c : Fin k) :
    colorClassFinset (fun v => π (τ v)) c = colorClassFinset τ (π.symm c) := by
  ext v; simp [colorClassFinset, ← Equiv.eq_symm_apply]

/-- **Orientation reduction with stabiliser fibres.** -/
theorem v3ls_near_fiber_sum {n k : ℕ} (b : Fin k → ℕ) (S T : Finset (Fin n → Fin k))
    (hS : S ⊆ mapsWithProfile b) (π : (Fin n → Fin k) → Equiv.Perm (Fin k))
    (hT : ∀ τ ∈ S, (fun v => π τ (τ v)) ∈ T) (g : (Fin n → Fin k) → ℝ) (hg : ∀ τ, 0 ≤ g τ) :
    ∑ τ ∈ S, g (fun v => π τ (τ v)) ≤ (v3LSStab b : ℝ) * ∑ τ ∈ T, g τ := by
  let φ : (Fin n → Fin k) → (Fin n → Fin k) := fun τ v => π τ (τ v)
  have hmaps : ∀ τ ∈ S, φ τ ∈ T := hT
  have hprof : ∀ τ ∈ S, ∀ c, (colorClassFinset τ c).card = b c := fun τ hτ =>
    (Finset.mem_filter.mp (hS hτ)).2
  have hfib : ∀ τ' ∈ T, (S.filter (fun τ => φ τ = τ')).card ≤ v3LSStab b := by
    intro τ' _
    rcases (S.filter (fun τ => φ τ = τ')).eq_empty_or_nonempty with h0 | ⟨τ₁, h1⟩
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨h1S, h1φ⟩ := Finset.mem_filter.mp h1
    have hrel : ∀ τ₂ ∈ S.filter (fun τ => φ τ = τ'),
        ∀ v, τ₂ v = (π τ₂).symm (π τ₁ (τ₁ v)) := by
      intro τ₂ h2 v
      have h2φ := (Finset.mem_filter.mp h2).2
      have hv : π τ₂ (τ₂ v) = π τ₁ (τ₁ v) := congrFun (h2φ.trans h1φ.symm) v
      rw [← hv, Equiv.symm_apply_apply]
    refine Finset.card_le_card_of_injOn (fun τ₂ => (π τ₂).trans (π τ₁).symm) ?_ ?_
    · intro τ₂ h2
      have h2S := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩)
      rw [← hprof τ₂ h2S c, ← hprof τ₁ h1S]
      congr 1; ext v
      simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hrel τ₂ h2 v, Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.eq_symm_apply]
    · intro τ₂ h2 τ₃ h3 heq
      funext v
      have hπ : π τ₂ = π τ₃ := by
        ext c
        have := congrArg (fun e : Equiv.Perm (Fin k) => e c) heq
        simp only [Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq] at this
        rw [this]
      rw [hrel τ₂ h2 v, hrel τ₃ h3 v, hπ]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ' hτ' => ?_
  have hc : ∑ τ ∈ S.filter (fun τ => φ τ = τ'), g (fun v => π τ (τ v))
      = ((S.filter (fun τ => φ τ = τ')).card : ℝ) * g τ' := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    exact congrArg g (Finset.mem_filter.mp hτ).2
  rw [hc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib τ' hτ') (hg τ')

/-- Numerical facts used in the near-pair bound. -/
theorem v3ls_near_numerics {n M k : ℕ} {p L₀ : ℝ} (hL₀ : (10 ^ 7 : ℝ) ≤ L₀) (h : V3LSHyp n p L₀)
    (hM : V3LSTyp n M p) (hkz : |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60) :
    let s' : ℝ := (n : ℝ) / (k : ℝ)
    let qU : ℝ := -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ))
    2 ≤ k ∧ v3L n / 2 ≤ Real.log (k : ℝ) ∧ |s' - v3S0 n p| ≤ 1 ∧ |qU - v3q p| ≤ 16 / n
      ∧ (10 ^ 10 : ℝ) * (v3L n) ^ 2 ≤ n
      ∧ (M : ℝ) / (n.choose 2 : ℝ) ≤ 1 / 10 ^ 4
      ∧ (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ)
      ∧ |v3q p * s' - 2 * Real.log (k : ℝ)| ≤ 1 / 1000 := by
  intro s' qU
  have hL6 : (10 ^ 6 : ℝ) ≤ L₀ := le_trans (by norm_num) hL₀
  have hb := h.bounds hL6
  obtain ⟨hn1, -, hp0, hp5, -, -, -, -⟩ := h.basic hL6
  have hL : (10 ^ 7 : ℝ) ≤ v3L n := hL₀.trans h.L_ge
  obtain ⟨-, -, -, -, -, hspec⟩ := v3ZCenter_spec_large_supply hb hp0 h.p_hi h.mu_lo
  obtain ⟨hk_lo, -, hs_sharp⟩ := hspec k hkz
  have hk1000 : 1000 ≤ k := (v3Band_basic hb).1.trans hk_lo
  have hs0lo : (v3L n) ^ 2 / 3 ≤ v3S0 n p := hb.s0_range_lo
  have hs0hi : v3S0 n p ≤ 2 * (v3L n) ^ 2 := hb.s0_range_hi
  have hqhi := hb.q_hi
  have hp1 : p < 1 := by linarith
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 1 := by omega
    rw [this] at hL; simp [v3L] at hL; linarith
  obtain ⟨hs0pos, hs0n, hs0eq⟩ := v3S0_spec hn2 hp0 hp1
  have hqpos : 0 < v3q p := v3q_pos hp0 hp1
  have hphi := h.p_hi
  set L := v3L n
  set s0 := v3S0 n p
  set q := v3q p
  have hLpos : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlogL : Real.log L ≤ L / 500 := log_le_div_500 (by linarith)
  have hs2 : |s' - s0| ≤ 1 / 50 := by
    refine hs_sharp.trans ?_
    rw [div_le_iff₀ hLpos]; linarith only [hlogL]
  have hs1 : |s' - s0| ≤ 1 := hs2.trans (by norm_num)
  have hn_big : (10 ^ 10 : ℝ) * L ^ 2 ≤ n := by
    have h5 := Real.pow_div_factorial_le_exp L hLpos.le 5
    rw [v3ls_exp_L hLpos] at h5
    norm_num [Nat.factorial] at h5
    have h3 : (10 ^ 21 : ℝ) ≤ L ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hL 3
      refine le_trans (by norm_num) this
    nlinarith only [h5, mul_le_mul_of_nonneg_right h3 (sq_nonneg L), sq_nonneg L]
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hN_hi : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hch]; nlinarith only [hn2R]
  have hN_lo : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by rw [hch]; nlinarith only [hn2R]
  have hNpos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith only [hN_lo, hnpos]
  have hsqrt : Real.sqrt (L * p * (n.choose 2 : ℝ)) ≤ 2 * n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hN_hi, mul_le_mul_of_nonneg_right hphi hNpos.le]
  set pM : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
  have hpM : |pM - p| ≤ 8 / n := by
    have h1 : pM - p = ((M : ℝ) - p * (n.choose 2 : ℝ)) / (n.choose 2 : ℝ) := by
      dsimp only [pM]; field_simp
    rw [h1, abs_div, abs_of_pos hNpos]
    refine (div_le_div_of_nonneg_right (hM.trans hsqrt) hNpos.le).trans ?_
    rw [div_le_div_iff₀ hNpos hnpos]; nlinarith only [hN_lo]
  have hn9 : (10 ^ 9 : ℝ) ≤ n := by nlinarith only [hn_big, hL]
  have h8n : 8 / (n : ℝ) ≤ 1 / 10 ^ 6 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
  have hpM_hi : pM ≤ 1 / 10 ^ 4 := by linarith [(abs_le.mp hpM).2]
  have hqU : |qU - q| ≤ 16 / n := by
    have h1p : 0 < 1 - p := by linarith
    have h1pM : 0 < 1 - pM := by linarith
    have heq : qU - q = Real.log (1 - p) - Real.log (1 - pM) := by
      dsimp only [qU, q, v3q]; ring
    have h16 : 2 * (8 / (n : ℝ)) = 16 / n := by ring
    have h8pos : 0 < 8 / (n : ℝ) := by positivity
    rw [heq, abs_le]
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (div_pos h1pM h1p)
      rw [Real.log_div h1pM.ne' h1p.ne'] at h1
      have h2 : (1 - pM) / (1 - p) - 1 = (p - pM) / (1 - p) := by field_simp; ring
      have h3 : (p - pM) / (1 - p) ≤ 2 * (8 / n) := by
        rw [div_le_iff₀ h1p]; nlinarith only [(abs_le.mp hpM).1, h8pos, hp5]
      linarith only [h1, h2, h3, h16]
    · have h1 := Real.log_le_sub_one_of_pos (div_pos h1p h1pM)
      rw [Real.log_div h1p.ne' h1pM.ne'] at h1
      have h2 : (1 - p) / (1 - pM) - 1 = (pM - p) / (1 - pM) := by field_simp; ring
      have h3 : (pM - p) / (1 - pM) ≤ 2 * (8 / n) := by
        rw [div_le_iff₀ h1pM]; nlinarith only [(abs_le.mp hpM).2, h8pos, hpM_hi]
      linarith only [h1, h2, h3, h16]
  have hs'pos : 0 < s' := div_pos hnpos hkpos
  have hs0big : (10 ^ 13 : ℝ) ≤ s0 := by nlinarith only [hs0lo, hL]
  have hk_eq : (k : ℝ) = (n : ℝ) / s' := by dsimp only [s']; field_simp
  have hlogk : Real.log (k : ℝ) = L - Real.log s' := by
    rw [hk_eq, Real.log_div hnpos.ne' hs'pos.ne']; rfl
  have hlogk_lo : L / 2 ≤ Real.log (k : ℝ) := by
    have h1 : s' ≤ L ^ 3 := by nlinarith only [(abs_le.mp hs1).2, hs0hi, hL, sq_nonneg L]
    have h2 : Real.log s' ≤ 3 * Real.log L := by
      have := Real.log_le_log hs'pos h1
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    rw [hlogk]; linarith only [h2, hlogL, hLpos]
  have hqs : |q * s' - 2 * Real.log (k : ℝ)| ≤ 1 / 1000 := by
    have hq_s0 : q * s0 = 2 * (L - Real.log s0) := by
      have h1 : Real.log ((n : ℝ) / s0) = L - Real.log s0 := Real.log_div hnpos.ne' hs0pos.ne'
      have h2 : q * v3H p = 1 := by unfold v3H; exact mul_one_div_cancel hqpos.ne'
      calc q * s0 = q * (2 * v3H p * Real.log ((n : ℝ) / s0)) := by rw [← hs0eq]
        _ = (q * v3H p) * (2 * Real.log ((n : ℝ) / s0)) := by ring
        _ = _ := by rw [h2, h1, one_mul]
    have hr : |Real.log s' - Real.log s0| ≤ 1 / 10 ^ 6 := by
      rw [abs_le]
      constructor
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hs0pos hs'pos)
        rw [Real.log_div hs0pos.ne' hs'pos.ne'] at h1
        have h2 : s0 / s' - 1 ≤ 1 / 10 ^ 6 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hs'pos]
          nlinarith only [(abs_le.mp hs1).1, hs0big]
        linarith only [h1, h2]
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hs'pos hs0pos)
        rw [Real.log_div hs'pos.ne' hs0pos.ne'] at h1
        have h2 : s' / s0 - 1 ≤ 1 / 10 ^ 6 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hs0pos]
          nlinarith only [(abs_le.mp hs1).2, hs0big]
        linarith only [h1, h2]
    have hq6 : q ≤ 1 / 10 ^ 6 := by
      refine hqhi.trans ?_
      rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    have h3 : |q * (s' - s0)| ≤ 1 / 10 ^ 6 := by
      rw [abs_mul, abs_of_pos hqpos]
      calc q * |s' - s0| ≤ 1 / 10 ^ 6 * 1 := mul_le_mul hq6 hs1 (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    rw [show q * s' - 2 * Real.log (k : ℝ)
        = q * (s' - s0) + 2 * (Real.log s' - Real.log s0) by rw [hlogk]; linarith only [hq_s0]]
    rw [abs_le] at h3 hr ⊢
    constructor <;> linarith only [h3.1, h3.2, hr.1, hr.2]
  exact ⟨by omega, hlogk_lo, hs1, hqU, hn_big, hpM_hi, hN_lo, hqs⟩

/-- **Near-equality pairs (`139B` §§8, 13.3).** -/
theorem v3ls_near_sum : ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧
    ∀ (n M k : ℕ) (p ε' : ℝ) (b : Fin k → ℕ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 → V3LSProfile ε' n p k b →
      ∀ σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)),
        ∑ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)).filter (fun τ =>
            (1 - Real.exp (-100)) * (n : ℝ) < (v3LargeMass (v3LSM2 n p) σ τ : ℝ)),
          gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ))
            / gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ))
        ≤ (v3LSStab b : ℝ) * Real.exp (46 * v3S0 n p) := by
  refine ⟨10 ^ 7, by norm_num, ?_⟩
  intro n M k p ε' b h hM hkz hP σ hσ
  have hb := h.bounds (by norm_num)
  obtain ⟨hn1, -, hp0, hp5, hplo, -, -, -⟩ := h.basic (by norm_num)
  obtain ⟨hk2, hlogk, hs1, hqU, hn_big, hpM_hi, hN_lo, hqs⟩ := v3ls_near_numerics le_rfl h hM hkz
  have hL : (10 ^ 7 : ℝ) ≤ v3L n := h.L_ge
  have hs0lo : (v3L n) ^ 2 / 3 ≤ v3S0 n p := hb.s0_range_lo
  have hs0hi : v3S0 n p ≤ 2 * (v3L n) ^ 2 := hb.s0_range_hi
  have ha_hi := hb.a_hi
  have ha_nat := hb.a_nat_hi
  have hH := hb.H_hi
  have hqhi := hb.q_hi
  have hqlo := hb.q_lo
  have hbge := hP.ge_lo
  have hbcap := hP.le_cap
  have hmom := hP.mom_le
  set a := v3ACut n p
  set L := v3L n
  set s0 := v3S0 n p
  set q := v3q p
  set s' : ℝ := (n : ℝ) / (k : ℝ)
  set qU : ℝ := -Real.log (1 - (M : ℝ) / (n.choose 2 : ℝ)) with hqU_def
  have hLpos : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hσb : ∀ i, (colorClassFinset σ i).card = b i := (Finset.mem_filter.mp hσ).2
  -- scale facts
  have h16 : 16 / (n : ℝ) ≤ 1 / 10 ^ 8 * (1 / L ^ 2) := by
    rw [one_div_mul_one_div, div_le_div_iff₀ hnpos (by positivity)]
    nlinarith only [hn_big, sq_nonneg L]
  have hs0big : (10 ^ 6 : ℝ) * L ≤ s0 := by nlinarith only [hs0lo, hL]
  have hs'lo : s0 - 1 ≤ s' := by linarith only [(abs_le.mp hs1).1]
  have hs'hi : s' ≤ s0 + 1 := by linarith only [(abs_le.mp hs1).2]
  have hqU_abs := abs_le.mp hqU
  have hLL : 1 / L ^ 2 ≤ 1 / 10 ^ 7 * (1 / L) := by
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hL, hLpos]
  have h1L : 0 < 1 / L := by positivity
  have hqU_pos : 0 < qU := by linarith only [hqU_abs.1, hqlo, h16, hLL, h1L]
  have hq5 : q ≤ 401 / 100 * (1 / L) := by rw [mul_one_div]; exact hqhi
  have hqU5 : qU ≤ 5 * (1 / L) := by linarith only [hqU_abs.2, hq5, h16, hLL, h1L]
  have h1L7 : 1 / L ≤ 1 / 10 ^ 7 := one_div_le_one_div_of_le (by norm_num) hL
  have hbdev : ∀ i, |(b i : ℝ) - s'| ≤ 13 * L := by
    intro i
    have h1 := hbge i
    have h2 : (b i : ℝ) ≤ a := by exact_mod_cast hbcap i
    rw [abs_le]; constructor <;> linarith only [h1, h2, ha_hi, hH, hs'lo, hs'hi, hL]
  have hb99 : ∀ i, (99 / 100 : ℝ) * s' ≤ (b i : ℝ) := fun i => by
    linarith only [hbge i, hs'hi, hs0big, hL]
  have hbmom : (∑ i : Fin k, Real.exp (20 * qU * |(b i : ℝ) - s'|)) / (k : ℝ) ≤ 2 := by
    have hterm : ∀ i, Real.exp (20 * qU * |(b i : ℝ) - s'|)
        ≤ Real.exp (1 / 10) * Real.exp (20 * q * |(b i : ℝ) - s'|) := fun i => by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (qU - q) * |(b i : ℝ) - s'| ≤ (1 / 10 ^ 8 * (1 / L ^ 2)) * (13 * L) :=
        mul_le_mul (hqU_abs.2.trans h16) (hbdev i) (abs_nonneg _) (by positivity)
      have h2 : (1 / 10 ^ 8 * (1 / L ^ 2)) * (13 * L) = 13 / 10 ^ 8 * (1 / L) := by field_simp
      nlinarith only [h1, h2, h1L7]
    have he : Real.exp (1 / 10 : ℝ) ≤ 8 / 7 := by
      have h1 := exp_le_one_add_add_sq (θ := 1 / 10) (by norm_num) (by norm_num)
      norm_num at h1 ⊢; linarith
    calc _ ≤ (∑ i : Fin k, Real.exp (1 / 10) * Real.exp (20 * q * |(b i : ℝ) - s'|)) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hkpos.le
      _ = Real.exp (1 / 10) * ((∑ i : Fin k, Real.exp (20 * q * |(b i : ℝ) - s'|)) / (k : ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ 8 / 7 * (7 / 4) := mul_le_mul he hmom (by positivity) (by norm_num)
      _ = 2 := by norm_num
  have hbq : ∀ i, qU * |(b i : ℝ) - s'| ≤ (1 / 10000 : ℝ) * Real.log (k : ℝ) := fun i => by
    have h1 : qU * |(b i : ℝ) - s'| ≤ (5 * (1 / L)) * (13 * L) :=
      mul_le_mul hqU5 (hbdev i) (abs_nonneg _) (by positivity)
    have h2 : (5 * (1 / L)) * (13 * L) = 65 := by field_simp; norm_num
    linarith only [h1, h2, hlogk, hL]
  have ha_s' : (a : ℝ) ≤ (1 + 1 / 10000 : ℝ) * s' := by
    linarith only [ha_hi, hH, hs'lo, hs0big, hL]
  have ha_k : (a : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by
    rw [Real.rpow_def_of_pos hkpos]
    have h1 : L / 200 ≤ Real.log (k : ℝ) * (1 / 100) := by linarith only [hlogk]
    refine le_trans ?_ (Real.exp_le_exp.mpr h1)
    have h2 := Real.pow_div_factorial_le_exp (L / 200) (by positivity) 4
    norm_num [Nat.factorial] at h2
    have h3 : (10 ^ 14 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
    have h4 : (L / 200) ^ 4 / 24 = L ^ 2 * L ^ 2 / 38400000000 := by ring
    rw [h4] at h2
    nlinarith only [ha_nat, h2, mul_le_mul_of_nonneg_right h3 (sq_nonneg L), sq_nonneg L]
  have hqUs : |qU * s' - 2 * Real.log (k : ℝ)| ≤ 1 / 100 := by
    have h1 : |(qU - q) * s'| ≤ 1 / 10 ^ 7 := by
      have hs'nn : 0 ≤ s' := by positivity
      rw [abs_mul, abs_of_nonneg hs'nn]
      have h2 : s' ≤ 3 * L ^ 2 := by nlinarith only [hs'hi, hs0hi, hL]
      calc |qU - q| * s' ≤ (1 / 10 ^ 8 * (1 / L ^ 2)) * (3 * L ^ 2) :=
            mul_le_mul (hqU.trans h16) h2 hs'nn (by positivity)
        _ = 3 / 10 ^ 8 := by field_simp
        _ ≤ _ := by norm_num
    rw [show qU * s' - 2 * Real.log (k : ℝ) = (qU - q) * s' + (q * s' - 2 * Real.log (k : ℝ)) by ring]
    have := abs_add_le ((qU - q) * s') (q * s' - 2 * Real.log (k : ℝ))
    linarith only [this, h1, hqs]
  have hmain := v3_regionII_oriented_sum_le (v := n) (l := k) (A₀ := a) (qU := qU) hk2
    (by linarith only [hlogk, hL]) (by change _ ≤ s'; linarith only [hs'lo, hs0big, hL])
    ha_s' ha_k hqU_pos (by linarith only [hqU5, h1L7])
    (by linarith only [(abs_le.mp hqUs).1]) (by linarith only [(abs_le.mp hqUs).2]) σ
    (fun i => by rw [hσb i]; exact hb99 i) (fun i => by rw [hσb i]; exact hbcap i)
    (by simp_rw [hσb]; exact hbmom)
  dsimp only at hmain
  set S := (mapsWithProfile b : Finset (Fin n → Fin k)).filter (fun τ =>
      (1 - Real.exp (-100)) * (n : ℝ) < (v3LargeMass (v3LSM2 n p) σ τ : ℝ)) with hS_def
  set T : Finset (Fin n → Fin k) := Finset.univ.filter fun τ =>
      isOptimalOriented (Real.exp (-100)) σ τ ∧
      (∀ j : Fin k, (99 / 100 : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ ((colorClassFinset τ j).card : ℝ)
        ∧ (colorClassFinset τ j).card ≤ a) ∧
      ((∑ j : Fin k, Real.exp (20 * qU * |((colorClassFinset τ j).card : ℝ) - (n : ℝ) / (k : ℝ)|))
        / (k : ℝ) ≤ 2) ∧
      (∀ j : Fin k, qU * |((colorClassFinset τ j).card : ℝ) - (n : ℝ) / (k : ℝ)|
        ≤ (1 / 10000 : ℝ) * Real.log (k : ℝ)) with hT_def
  have h2m₂ : a < 2 * v3LSM2 n p := by
    have h1 : (86 / 100 : ℝ) * s0 ≤ (v3LSM2 n p : ℝ) := Nat.le_ceil _
    have h2 : (a : ℝ) < 2 * (v3LSM2 n p : ℝ) := by linarith only [h1, ha_hi, hH, hs0big, hL]
    exact_mod_cast h2
  have hexist : ∀ τ : Fin n → Fin k, ∃ π : Equiv.Perm (Fin k), τ ∈ S →
      isOptimalOriented (Real.exp (-100)) σ (fun w => π (τ w)) := by
    intro τ
    by_cases hτ : τ ∈ S
    · obtain ⟨hτm, hτl⟩ := Finset.mem_filter.mp hτ
      have hτb : ∀ i, (colorClassFinset τ i).card = b i := (Finset.mem_filter.mp hτm).2
      obtain ⟨π, hπ⟩ := exists_isOptimalOriented_of_largeMass_gt h2m₂ σ τ
        (fun i => by rw [hσb i]; exact hbcap i) (fun i => by rw [hτb i]; exact hbcap i) hτl
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨1, fun h' => absurd h' hτ⟩
  choose π hπ using hexist
  have hmapsT : ∀ τ ∈ S, (fun v => π τ (τ v)) ∈ T := by
    intro τ hτ
    have hτb : ∀ i, (colorClassFinset τ i).card = b i :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
    have hcl : ∀ c, (colorClassFinset (fun v => π τ (τ v)) c).card = b ((π τ).symm c) := fun c => by
      rw [v3ls_near_class_perm, hτb]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ τ hτ, fun j => ?_, ?_, fun j => ?_⟩
    · rw [hcl]; exact ⟨hb99 _, hbcap _⟩
    · simp_rw [hcl]
      rw [Equiv.sum_comp (π τ).symm (fun j => Real.exp (20 * qU * |(b j : ℝ) - (n : ℝ) / (k : ℝ)|))]
      exact hbmom
    · rw [hcl]; exact hbq _
  -- termwise bound
  have hF : ∀ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)),
      ((monoEdges τ).card : ℝ) ≤ (n : ℝ) * (3 * L ^ 2) := by
    intro τ hτ
    have hτb : ∀ i, (colorClassFinset τ i).card = b i := (Finset.mem_filter.mp hτ).2
    have h2 : ((monoEdges τ).card : ℝ) ≤ ∑ c : Fin k, (b c : ℝ) * (a : ℝ) := by
      rw [card_monoEdges, Nat.cast_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [hτb, Nat.cast_choose_two]
      have h3 : (b c : ℝ) ≤ a := by exact_mod_cast hbcap c
      nlinarith only [h3, Nat.cast_nonneg (α := ℝ) (b c)]
    have h4 : ∑ c : Fin k, (b c : ℝ) = n := by exact_mod_cast hP.sum_eq
    rw [← Finset.sum_mul, h4] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith only [ha_nat, sq_nonneg L]) hnpos.le)
  have hNpos : (0 : ℝ) < (n.choose 2 : ℝ) := by nlinarith only [hN_lo, hnpos]
  have hterm : ∀ τ ∈ S,
      gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ))
          / gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ))
        ≤ Real.exp (-qU * ((monoEdges (fun v => π τ (τ v)) \ monoEdges σ).card : ℝ)) := by
    intro τ hτ
    have hτm := (Finset.mem_filter.mp hτ).1
    rw [v3ls_near_monoEdges_perm]
    refine v3ls_near_cond_le σ τ ?_ (by linarith only [hpM_hi])
    have h1 : (M : ℝ) ≤ 1 / 10 ^ 4 * (n.choose 2 : ℝ) := (div_le_iff₀ hNpos).mp hpM_hi
    have h2 : ((monoEdges σ ∪ monoEdges τ).card : ℝ) ≤ (n : ℝ) * (6 * L ^ 2) := by
      have h3 : ((monoEdges σ ∪ monoEdges τ).card : ℝ)
          ≤ ((monoEdges σ).card : ℝ) + ((monoEdges τ).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      linarith only [h3, hF σ hσ, hF τ hτm]
    have h3 : (M : ℝ) + ((monoEdges σ ∪ monoEdges τ).card : ℝ) ≤ (n.choose 2 : ℝ) := by
      nlinarith only [h1, h2, hN_lo, hn_big, hnpos, mul_le_mul_of_nonneg_left hn_big hnpos.le]
    exact_mod_cast h3
  calc _ ≤ ∑ τ ∈ S, Real.exp (-qU * ((monoEdges (fun v => π τ (τ v)) \ monoEdges σ).card : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ (v3LSStab b : ℝ) * ∑ τ ∈ T, Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ)) :=
        v3ls_near_fiber_sum b S T (Finset.filter_subset _ _) π hmapsT
          (fun τ => Real.exp (-qU * ((monoEdges τ \ monoEdges σ).card : ℝ)))
          (fun τ => (Real.exp_pos _).le)
    _ ≤ (v3LSStab b : ℝ) * Real.exp (46 * s0) := by
        refine mul_le_mul_of_nonneg_left (hmain.trans (Real.exp_le_exp.mpr ?_)) (Nat.cast_nonneg _)
        change 45 * s' ≤ 46 * s0
        linarith only [hs'hi, hs0big, hL]

end ChiGnpE2E
