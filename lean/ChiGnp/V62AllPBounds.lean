module

public import ChiGnp.PhaseDiagramAllP
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bounds for the jammed and packed phases of random graph colouring

Author: James Kurz
License: MIT

The parameter `A` is twice the entropy scale `H`. All logarithms are natural.
-/

@[expose] public section

namespace ChiGnp.V62AllPBounds

open Real Set ChiGnp.PhaseDiagramAllP

/-! ## A uniform upper bound on the jammed endpoint -/

private lemma positive_from_zero {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 < x → 0 < g x)
    (z : ℝ) (hz : 0 < z) : 0 < f z := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hz
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  rw [h0, sub_zero, sub_zero] at he
  have h := hg c hc.1
  rw [he, lt_div_iff₀ hz, zero_mul] at h
  exact h

/-- The third derivative of the cross-multiplied gap is `z sinh z`. -/
theorem sinh_div_lt {z : ℝ} (hz : 0 < z) :
    sinh z / z < (2 + cosh z) / 3 := by
  have h₂ : ∀ x : ℝ, 0 < x → 0 < x * cosh x - sinh x := by
    apply positive_from_zero (g := fun x => x * sinh x) (by simp)
    · intro x
      convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
        (Real.hasDerivAt_sinh x) using 1
      ring
    · exact fun x hx => mul_pos hx (sinh_pos_iff.mpr hx)
  have h₁ : ∀ x : ℝ, 0 < x → 0 < 2 - 2 * cosh x + x * sinh x := by
    refine positive_from_zero (by simp) ?_ h₂
    intro x
    convert ((hasDerivAt_const x (2 : ℝ)).sub
      ((Real.hasDerivAt_cosh x).const_mul 2)).add
        ((hasDerivAt_id' x).mul (Real.hasDerivAt_sinh x)) using 1
    ring
  have h : ∀ x : ℝ, 0 < x → 0 < x * (2 + cosh x) - 3 * sinh x := by
    refine positive_from_zero (by simp) ?_ h₁
    intro x
    convert ((hasDerivAt_id' x).mul ((Real.hasDerivAt_cosh x).const_add 2)).sub
      ((Real.hasDerivAt_sinh x).const_mul 3) using 1
    ring
  rw [div_lt_iff₀ hz]
  linarith [h z hz]

/-- Substitution of the positive root parameter in the endpoint equation. -/
theorem jammed_quadratic_bound {A z : ℝ} (hz : 0 < z)
    (he : 2 * z * A = 1 - exp (-z) ^ 2) :
    A - exp (-z) ^ 2 < (1 + 4 * exp (-z) - 5 * exp (-z) ^ 2) / 6 := by
  have hi : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hs : 2 * exp (-z) * sinh z / z = 2 * A := by
    rw [div_eq_iff hz.ne', sinh_eq]
    linarith
  have h := mul_lt_mul_of_pos_left (sinh_div_lt hz) (show 0 < 2 * exp (-z) by positivity)
  rw [← mul_div_assoc, hs, cosh_eq] at h
  linarith

theorem quadratic_le_three_tenths (r : ℝ) :
    (1 + 4 * r - 5 * r ^ 2) / 6 ≤ 3 / 10 := by
  nlinarith [sq_nonneg (5 * r - 2)]

/-- The endpoint has the parametrisation `r = exp (-z)`, `m = r²`. -/
theorem jamPhase_parametric {A : ℝ} (hA : 0 < A) (ha : A < 1) :
    ∃ z : ℝ, 0 < z ∧ exp (-z) ∈ Ioo (0 : ℝ) 1 ∧
      jamPhase A = A - exp (-z) ^ 2 ∧
      jamPhase A < (1 + 4 * exp (-z) - 5 * exp (-z) ^ 2) / 6 := by
  obtain ⟨hm, he⟩ := jamMean_spec hA ha
  unfold jamG at he
  let z := -log (jamMean A) / 2
  have hz : 0 < z := by
    unfold z
    linarith [Real.log_neg hm.1 (hm.2.trans ha)]
  have hr : exp (-z) ^ 2 = jamMean A := by
    rw [sq, ← exp_add, show -z + -z = log (jamMean A) by unfold z; ring, exp_log hm.1]
  have heq : jamPhase A = A - exp (-z) ^ 2 := by rw [hr]; rfl
  refine ⟨z, hz, ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)⟩, heq, ?_⟩
  rw [heq]
  apply jammed_quadratic_bound hz
  rw [hr]
  unfold z
  linarith

theorem jamPhase_lt_three_tenths {A : ℝ} (hA : 0 < A) (ha : A < 1) :
    jamPhase A < 3 / 10 := by
  obtain ⟨z, _, _, _, h⟩ := jamPhase_parametric hA ha
  exact h.trans_le (quadratic_le_three_tenths _)

theorem jammed_endpoint {H : ℝ} (hH : 0 < H) (hh : H < 1 / 2) :
    jamPhase (2 * H) < 3 / 10 ∧ (3 : ℝ) / 10 < 1 / 3 :=
  ⟨jamPhase_lt_three_tenths (by linarith) (by linarith), by norm_num⟩

/-! ## Phase margins and the exchange count -/

theorem price_ratio {A t : ℝ} (ht : 0 < t) :
    A + (priceK A t - packJ A t) = priceK A t / t := by
  have h := remMean_eq_priceK (u := A) ht
  unfold remMean remPhase at h
  linarith

/-- The sign change occurs exactly at the jammed endpoint. -/
theorem jammed_iff_price_lt {A t : ℝ} (hA : 0 < A) (ha : A < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    packJ A t < jamPhase A ↔ priceK A t < t := by
  have hm := jamMean_mem_Ioo hA ha
  have hb : 1 - jamMean A ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hr : remPhase A (1 - jamMean A) = A := by
    rw [remPhase, packJ_one_sub_jamMean hA ha, priceK_one_sub_jamMean hA ha]
    ring
  have hj := (packJ_strictMono hA).lt_iff_lt ht hb
  have hk := (remPhase_strictAntiOn hA).lt_iff_gt hb ht
  rw [packJ_one_sub_jamMean hA ha] at hj
  rw [hr] at hk
  rw [hj, ← hk, ← div_lt_one ht.1, ← price_ratio ht.1]
  unfold remPhase
  constructor <;> intro h <;> linarith

theorem jammed_margins {A t x γ : ℝ} (hA : 0 < A) (ha : A < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo 0 (jamPhase A))
    (hj : packJ A t = x) (hg : γ = priceK A t - x) :
    x < γ ∧ A + γ < 1 ∧ 3 * x < 1 ∧ 0 < 1 - 2 * x := by
  subst γ x
  have hk := (jammed_iff_price_lt hA ha ht).mp hx.2
  have hx' := hx.2.trans (jamPhase_lt_three_tenths hA ha)
  exact ⟨by linarith [two_mul_packJ_lt_priceK hA ht.1 ht.2],
    by rw [price_ratio ht.1]; exact (div_lt_one ht.1).mpr hk, by linarith, by linarith⟩

/-- The canonical root and the four strict margins require only the
interior phase assumptions. -/
theorem jammed_root_margins {A x : ℝ} (hA : 0 < A) (ha : A < 1)
    (hx : x ∈ Ioo 0 (jamPhase A)) :
    let t := packingRoot A x
    let γ := priceK A t - x
    t ∈ Ioo (0 : ℝ) (1 - jamMean A) ∧ packJ A t = x ∧
      x < γ ∧ A + γ < 1 ∧ 3 * x < 1 ∧ 0 < 1 - 2 * x := by
  have hxu := hx.2.trans (lt_min_iff.mp (jamPhase_bounds hA ha).2.1).1
  obtain ⟨ht, hj⟩ := packingRoot_spec hA hx.1 hxu
  have hm := jamMean_mem_Ioo hA ha
  have hb : 1 - jamMean A ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hm.2], by linarith [hm.1]⟩
  refine ⟨⟨ht.1, (packJ_strictMono hA |>.lt_iff_lt ht hb).mp ?_⟩, hj,
    jammed_margins hA ha ht hx hj rfl⟩
  rw [hj, packJ_one_sub_jamMean hA ha]
  exact hx.2

theorem exchange_loss (T v : ℝ) : T / 2 ≤ max T (2 * v) - v := by
  linarith [le_max_left T (2 * v), le_max_right T (2 * v)]

/-- The sharper bound retains the excess loss when the two counts differ. -/
theorem exchange_count {V exterior kept internal T v : ℝ}
    (hrecombine : internal + exterior ≤ V)
    (hdestroy : kept + T ≤ exterior) (hneighbors : kept + 2 * v ≤ exterior) :
    kept + internal + v ≤ V - (max T (2 * v) - v) ∧
    V - (max T (2 * v) - v) ≤ V - T / 2 := by
  have h : max T (2 * v) ≤ exterior - kept := max_le (by linarith) (by linarith)
  exact ⟨by linarith, sub_le_sub_left (exchange_loss T v) V⟩

/-- Internal blocks can be recombined with the full exterior. The two kinds
of exterior losses may overlap. The final bound rounds the loss upwards. -/
theorem exchange_recombination (V exterior kept internal T v : ℕ)
    (hrecombine : internal + exterior ≤ V)
    (hdestroy : kept + T ≤ exterior) (hneighbors : kept + 2 * v ≤ exterior) :
    kept + internal + v + max T (2 * v) ≤ V + v ∧
    kept + internal + v + (T + 1) / 2 ≤ V := by
  omega

/-- A set formulation for a surviving family. The original size bound applies
to the recombined family. Both forbidden sets lie among the omitted blocks. -/
theorem exchange_family {α : Type*} [DecidableEq α]
    (E I K N D F : Finset α) (V : ℕ)
    (hopt : (I ∪ E).card ≤ V) (hIE : Disjoint I E) (hK : K ⊆ E)
    (hD : D ⊆ E \ K) (hF : F ⊆ E \ K) (hN : 2 * N.card ≤ F.card) :
    (K ∪ I ∪ N).card + (D.card + 1) / 2 ≤ V := by
  rw [Finset.card_union_of_disjoint hIE] at hopt
  have hs := Finset.card_sdiff_add_card_eq_card hK
  have hd := Finset.card_le_card hD
  have hf := Finset.card_le_card hF
  have h := (exchange_recombination V E.card K.card I.card D.card N.card
    hopt (by omega) (by omega)).2
  have h₁ := Finset.card_union_le K I
  have h₂ := Finset.card_union_le (K ∪ I) N
  omega

/-! ## Strict comparison with the geometric law -/

/-- Decreasing successive ratios force every product on the diagonal
`i + j = n` to dominate the product at its endpoint. -/
theorem diagonal_product_le {p : ℕ → ℝ} (hp : ∀ i, 0 < p i)
    (hr : StrictAnti (fun i => p (i + 1) / p i)) (i j : ℕ) :
    p 0 * p (i + j) ≤ p i * p j := by
  have h : Antitone (fun k => p (i + k) / p k) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [← Nat.add_assoc, div_le_div_iff₀ (hp _) (hp _)]
    have h' := (div_le_div_iff₀ (hp (i + k)) (hp k)).mp
      (hr.antitone (show k ≤ i + k by omega))
    linarith
  have he := (div_le_div_iff₀ (hp j) (hp 0)).mp (h (Nat.zero_le j))
  rw [Nat.add_zero] at he
  linarith

/-- The total convolution mass is one, whereas the endpoint products
sum to `(1 + m) p(0)`. Strictness already holds on the second diagonal. -/
theorem zero_atom_lt_geometric {p : ℕ → ℝ} {m : ℝ}
    (hp : ∀ i, 0 < p i) (hr : StrictAnti (fun i => p (i + 1) / p i))
    (hs : HasSum p 1) (hm : HasSum (fun i : ℕ => (i : ℝ) * p i) m) (hm0 : 0 < m) :
    p 0 < 1 / (1 + m) := by
  let C (n : ℕ) := ∑ i ∈ Finset.range (n + 1), p i * p (n - i)
  let L (n : ℕ) := ∑ _i ∈ Finset.range (n + 1), p 0 * p n
  have hnn : 0 ≤ p := fun i => (hp i).le
  have hc : (∑' n, C n) = 1 := by
    unfold C
    rw [← hs.summable.tsum_mul_tsum_eq_tsum_sum_range hs.summable
      (hs.summable.mul_of_nonneg hs.summable hnn hnn), hs.tsum_eq, one_mul]
  have hcs : Summable C := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hc
    norm_num at hc
  have hl : HasSum L (p 0 * (1 + m)) := by
    refine ((hs.add hm).mul_left (p 0)).congr_fun ?_
    intro n
    simp [L]
    ring
  have hterm (n i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      p 0 * p n ≤ p i * p (n - i) := by
    have hij : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simpa only [Nat.add_sub_of_le hij] using diagonal_product_le hp hr i (n - i)
  have hle : L ≤ C := fun n => Finset.sum_le_sum (hterm n)
  have hlt : L 2 < C 2 := by
    refine Finset.sum_lt_sum (hterm 2) ⟨1, by simp, ?_⟩
    have h := (div_lt_div_iff₀ (hp 1) (hp 0)).mp (hr (show 0 < 1 by decide))
    change p 2 * p 0 < p 1 * p 1 at h
    rw [mul_comm (p 0)]
    exact h
  have h := hl.summable.tsum_lt_tsum hle hlt hcs
  rw [hl.tsum_eq, hc] at h
  exact (lt_div_iff₀ (by linarith : 0 < 1 + m)).mpr h

theorem gaussian_ratios {A : ℝ} (hA : 0 < A) (z : ℝ) :
    StrictAnti (fun i => dgProb A z (i + 1) / dgProb A z i) := by
  have he (i : ℕ) : dgProb A z (i + 1) / dgProb A z i =
      exp (z - (2 * i + 1) / A) := by
    unfold dgProb dgWeight
    rw [div_div_div_cancel_right₀ (dgZ_pos hA z).ne', ← exp_sub]
    congr 1
    push_cast
    ring
  intro i j hij
  dsimp only
  rw [he, he, exp_lt_exp]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (by gcongr) hA) _

theorem gaussian_zero_atom {A : ℝ} (hA : 0 < A) (z : ℝ) :
    dgProb A z 0 < 1 / (1 + dgMean A z) :=
  zero_atom_lt_geometric (dgProb_pos hA z) (gaussian_ratios hA z)
    ((summable_dgProb hA z).hasSum_iff.mpr (tsum_dgProb hA z))
    ((summable_mul_dgProb hA z).hasSum_iff.mpr (tsum_mul_dgProb A z)) (dgMean_pos hA z)

theorem geometric_ceiling {m B : ℝ} (hm : 0 < m) (hb : B < 1 / (1 + m)) :
    m * B / (1 - B) < 1 := by
  have hd : 0 < 1 + m := by linarith
  have h := (lt_div_iff₀ hd).mp hb
  have hb' := hb.trans ((div_lt_one hd).mpr (by linarith))
  rw [div_lt_one (by linarith : 0 < 1 - B)]
  linarith

/-- At any transition the critical packing equation removes the logarithm. -/
theorem critical_price_eq {A m B : ℝ} (hB : B ∈ Ioo (0 : ℝ) 1)
    (hc : packJ A B = A - m) :
    priceK A B = m * B / (1 - B) := by
  unfold packJ packI at hc
  rw [div_eq_iff hB.1.ne'] at hc
  rw [eq_div_iff (sub_pos.mpr hB.2).ne', priceK]
  linarith

/-- A transition governed by any strictly decreasing ratio law has
subunit price, independently of the particular tilt family. -/
theorem critical_price_of_ratios {A m : ℝ} {p : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hr : StrictAnti (fun i => p (i + 1) / p i))
    (hs : HasSum p 1) (hm : HasSum (fun i : ℕ => (i : ℝ) * p i) m) (hm0 : 0 < m)
    (hc : packJ A (p 0) = A - m) :
    priceK A (p 0) = m * p 0 / (1 - p 0) ∧ priceK A (p 0) < 1 := by
  have hb := zero_atom_lt_geometric hp hr hs hm hm0
  have hu : p 0 < 1 := hb.trans ((div_lt_one (by linarith : 0 < 1 + m)).mpr (by linarith))
  have he := critical_price_eq ⟨hp 0, hu⟩ hc
  exact ⟨he, he.trans_lt (geometric_ceiling hm0 hb)⟩

theorem critical_price_ceiling {A : ℝ} (hA : 0 < A) :
    let B := dgB A (critPhase A)
    B < 1 / (1 + critMean A) ∧
    priceK A B = critMean A * B / (1 - B) ∧ priceK A B < 1 := by
  intro B
  have hm := (critMean_mem_Ioo hA).1
  have hb : B < 1 / (1 + critMean A) := by
    have h := gaussian_zero_atom hA (dgTilt A (critMean A))
    rw [dgMean_dgTilt hA hm] at h
    unfold B dgB critPhase
    rw [sub_sub_cancel]
    exact h
  have he : priceK A B = critMean A * B / (1 - B) :=
    critical_price_eq (dgB_mem_Ioo hA) (critPhase_eq_packJ_dgB hA).symm
  exact ⟨hb, he, he.trans_lt (geometric_ceiling hm hb)⟩

theorem critical_price_all_p {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let A := -2 / log (1 - p)
    priceK A (dgB A (critPhase A)) < 1 := by
  have hA : 0 < -2 / log (1 - p) :=
    div_pos_of_neg_of_neg (by norm_num) (Real.log_neg (by linarith) (by linarith))
  exact (critical_price_ceiling hA).2.2

/-! ## Rounding margins and planting weights -/

/-- Natural division by two implements the lower integer part. -/
theorem record_exponents {κ : ℝ} (hκ : 0 < κ) :
    let r : ℕ := ⌈4 * κ⌉₊ + 200
    let R₀ := r / 2
    (2 - (R₀ : ℝ) + 2 * (7 + κ) ≤ -83 ∧ (-83 : ℝ) < 0) ∧
    (1 - ((r : ℝ) + 2 - R₀) ≤ -100 ∧ (-100 : ℝ) < 0) := by
  intro r R₀
  have hr : 4 * κ + 200 ≤ (r : ℝ) := by
    unfold r
    push_cast
    linarith [Nat.le_ceil (4 * κ)]
  have hl : (r : ℝ) ≤ 2 * R₀ + 1 := by
    exact_mod_cast (show r ≤ 2 * R₀ + 1 by unfold R₀; omega)
  have hu : 2 * (R₀ : ℝ) ≤ r := by
    exact_mod_cast (show 2 * R₀ ≤ r by unfold R₀; omega)
  exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by norm_num⟩⟩

theorem planting_cancel {f : ℝ} (hf : f < 1) : (1 - f) * (f / (1 - f)) = f := by
  field_simp [(sub_pos.mpr hf).ne']

theorem planting_weight_strictAnti {b₀ : ℝ} (hb : 0 < b₀) :
    StrictAntiOn (fun R : ℝ => (R + b₀)⁻¹) (Ici 0) := by
  intro x hx y _ hxy
  exact inv_strictAnti₀ (add_pos_of_nonneg_of_pos hx hb) (add_lt_add_left hxy _)

theorem planting_weight_le {R S b₀ : ℝ} (hb : 0 < b₀) (hR : 0 ≤ R) (h : R ≤ S) :
    (S + b₀)⁻¹ ≤ (R + b₀)⁻¹ :=
  inv_anti₀ (add_pos_of_nonneg_of_pos hR hb) (add_le_add_left h _)

/-! ## The group logarithm and its tangent -/

noncomputable def logSlope (c : ℝ) : ℝ := if c = 0 then 1 else log (1 + c) / c

noncomputable def tangentSlope (c : ℝ) : ℝ := 1 / (1 + c)

theorem logSlope_mul (c : ℝ) : logSlope c * c = log (1 + c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [logSlope, ite_eq_right hc, div_mul_cancel₀ _ hc]

/-- Upper tangent and quadratic remainder, valid also at zero. -/
theorem log_tangent_gap {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    let gap := log (1 + c) + (z - c) / (1 + c) - log (1 + z)
    0 ≤ gap ∧ gap ≤ (z - c) ^ 2 / (1 + c) := by
  have hz' : 0 < 1 + z := by linarith
  have hc' : 0 < 1 + c := by linarith
  have hu := log_le_sub_one_of_pos (div_pos hz' hc')
  have hl := log_le_sub_one_of_pos (div_pos hc' hz')
  rw [log_div hz'.ne' hc'.ne'] at hu
  rw [log_div hc'.ne' hz'.ne'] at hl
  dsimp only
  constructor
  · rw [show (z - c) / (1 + c) = (1 + z) / (1 + c) - 1 by field_simp; ring]
    linarith
  · calc
      _ ≤ (1 + c) / (1 + z) - 1 + (z - c) / (1 + c) := by linarith
      _ = (z - c) ^ 2 / (1 + c) / (1 + z) := by field_simp; ring
      _ ≤ _ := div_le_self (by positivity) (by linarith)

theorem tangent_coefficients {c : ℝ} (hc : 0 ≤ c) :
    0 < tangentSlope c ∧ 0 ≤ logSlope c - tangentSlope c := by
  unfold tangentSlope
  refine ⟨by positivity, ?_⟩
  rcases hc.eq_or_lt with h | h
  · simp [← h, logSlope]
  have ht := (log_tangent_gap (le_refl (0 : ℝ)) hc).1
  simp only [add_zero, log_one, sub_zero, zero_sub, neg_div] at ht
  rw [logSlope, ite_eq_right h.ne', sub_nonneg, le_div_iff₀ h, one_div, inv_mul_eq_div]
  linarith

noncomputable def groupLog (ε s g : ℝ) : ℝ := ε⁻¹ * log (1 + ε * s * g)

theorem groupLog_linear {ε s g : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (hg : 0 ≤ g) :
    groupLog ε s g ≤ s * g := by
  rw [groupLog, inv_mul_le_iff₀ he]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + ε * s * g by positivity)]

/-- On the representative pool, the density is `1 / Q`. -/
theorem tangent_on_pool {ε s g Q : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (hQ : 0 < Q) :
    let c := ε * s / Q
    groupLog ε s g ≤ s * (tangentSlope c * g +
      (logSlope c - tangentSlope c) * (1 / Q)) := by
  intro c
  have hc : 0 ≤ c := div_nonneg (mul_nonneg he.le hs) hQ.le
  have ht := (log_tangent_gap (show 0 ≤ ε * s * g by positivity) hc).1
  rw [groupLog, inv_mul_le_iff₀ he]
  calc
    _ ≤ log (1 + c) + (ε * s * g - c) / (1 + c) := by linarith
    _ = logSlope c * c + tangentSlope c * (ε * s * g - c) := by
      rw [logSlope_mul, tangentSlope, one_div, inv_mul_eq_div]
    _ = _ := by unfold c; ring

/-- Off the pool, the extra term pays the full linear bound. -/
theorem tangent_off_pool {ε s g c : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (hc : 0 ≤ c) :
    groupLog ε s g ≤ s * (tangentSlope c * g + g) :=
  (groupLog_linear he hs hg).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (tangent_coefficients hc).1.le hg)) hs)

/-- Equation (18). The proposition `fits` is the event that the probe
is contained in the representative pool. Zero group mass is allowed. -/
theorem group_tangent (fits : Prop) [Decidable fits] {ε s g Q : ℝ}
    (he : 0 < ε) (hs : 0 ≤ s) (hg : 0 ≤ g) (hQ : 0 < Q) :
    let c := ε * s / Q
    let fP := if fits then 1 / Q else 0
    groupLog ε s g ≤ s * (tangentSlope c * g +
      (logSlope c - tangentSlope c) * fP + (if fits then 0 else g)) ∧
    groupLog ε s g ≤ s * g := by
  refine ⟨?_, groupLog_linear he hs hg⟩
  by_cases h : fits
  · simpa only [ite_eq_left h, add_zero] using tangent_on_pool he hs hg hQ
  · simpa only [ite_eq_right h, mul_zero, add_zero] using
      tangent_off_pool he hs hg (div_nonneg (mul_nonneg he.le hs) hQ.le)

/-! ## The left boundary and the finite scale multiplier -/

theorem boundary_equation_iff {d y : ℝ} (hd : 0 < d) (hy : 0 < y) :
    y / 2 = log (exp 1 * d / y) ↔ y / 2 + log y = 1 + log d := by
  rw [log_div (mul_pos (exp_pos 1) hd).ne' hy.ne', log_mul (exp_pos 1).ne' hd.ne',
    log_exp, eq_sub_iff_add_eq]

/-- Inverting a strictly increasing function on the positive half-line. -/
theorem existsUnique_boundary {d : ℝ} (hd : 1 < d) :
    ∃! y : ℝ, 0 < y ∧ y / 2 = log (exp 1 * d / y) := by
  let F (y : ℝ) := y / 2 + log y
  let b := 2 * (1 + log d)
  have hd' : 0 < d := by linarith
  have hb : 1 < b := by unfold b; linarith [log_pos hd]
  have hmono : StrictMonoOn F (Ioi 0) := by
    intro x hx y _ hxy
    exact add_lt_add (by linarith : x / 2 < y / 2) (Real.log_lt_log hx hxy)
  have hcont : ContinuousOn F (Icc 1 b) := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    exact ((continuousAt_id.div_const (2 : ℝ)).add
      (Real.continuousAt_log hx'.ne')).continuousWithinAt
  have hl : F 1 ≤ 1 + log d := by
    unfold F
    rw [log_one]
    linarith [log_pos hd]
  have hu : 1 + log d ≤ F b := by
    have h := log_pos hb
    unfold F
    unfold b at *
    linarith
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hb.le hcont ⟨hl, hu⟩
  have hy' : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  refine ⟨y, ⟨hy', (boundary_equation_iff hd' hy').mpr he⟩, ?_⟩
  rintro x ⟨hx, hex⟩
  exact hmono.injOn hx hy' (((boundary_equation_iff hd' hx).mp hex).trans he.symm)

theorem boundary_bracket {d y : ℝ} (hd : 1 < d) (hy : 0 < y)
    (he : y / 2 = log (exp 1 * d / y)) :
    1 < y ∧ 2 * (1 + log d - log (2 * (1 + log d))) < y ∧
    y < 2 * (1 + log d) := by
  have h := (boundary_equation_iff (by linarith : 0 < d) hy).mp he
  have hl : 1 < y := by
    by_contra! hle
    linarith [log_nonpos hy.le hle, log_pos hd]
  have hu : y < 2 * (1 + log d) := by linarith [log_pos hl]
  exact ⟨hl, by linarith [Real.log_lt_log hy hu], hu⟩

noncomputable def boundaryMultiplier (P y : ℝ) : ℝ := 1 + log (P / y) / (1 + y / 2)

/-- The exact signed distance to two, including the finite correction. -/
theorem boundary_multiplier_identity {d y P : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hp : 0 < P) (he : y / 2 = log (exp 1 * d / y)) :
    boundaryMultiplier P y = 2 + log (P / (exp 2 * d)) / (1 + y / 2) := by
  have h := (boundary_equation_iff hd hy).mp he
  have hd' : 0 < 1 + y / 2 := by linarith
  rw [boundaryMultiplier, log_div hp.ne' hy.ne',
    log_div hp.ne' (mul_pos (exp_pos 2) hd).ne',
    log_mul (exp_pos 2).ne' hd.ne', log_exp]
  field_simp
  linarith

/-- With no restriction other than positivity on the scale parameter,
these are the exact thresholds for both weak and strict bounds. -/
theorem boundary_multiplier_bounds {d y P : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hp : 0 < P) (he : y / 2 = log (exp 1 * d / y)) :
    (1 ≤ boundaryMultiplier P y ↔ y ≤ P) ∧
    (boundaryMultiplier P y ≤ 2 ↔ P ≤ exp 2 * d) ∧
    (1 < boundaryMultiplier P y ↔ y < P) ∧
    (boundaryMultiplier P y < 2 ↔ P < exp 2 * d) := by
  have hg : 0 < 1 + y / 2 := by linarith
  have hd' := mul_pos (exp_pos 2) hd
  have h₁ : boundaryMultiplier P y = 1 + (log P - log y) / (1 + y / 2) := by
    rw [boundaryMultiplier, log_div hp.ne' hy.ne']
  have h₂ := boundary_multiplier_identity hd hy hp he
  rw [log_div hp.ne' hd'.ne'] at h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₁, le_add_iff_nonneg_right, le_div_iff₀ hg, zero_mul, sub_nonneg,
      log_le_log_iff hy hp]
  · rw [h₂, add_le_iff_nonpos_right, div_le_iff₀ hg, zero_mul, sub_nonpos,
      log_le_log_iff hp hd']
  · rw [h₁, lt_add_iff_pos_right, lt_div_iff₀ hg, zero_mul, sub_pos,
      log_lt_log_iff hy hp]
  · rw [h₂, add_lt_iff_neg_left, div_lt_iff₀ hg, zero_mul, sub_neg,
      log_lt_log_iff hp hd']

theorem capped_multiplier_bounds {d y P : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hp : 0 < P) (he : y / 2 = log (exp 1 * d / y)) (hu : P ≤ exp 2 * d) :
    boundaryMultiplier P (min y P) ∈ Icc (1 : ℝ) 2 := by
  rcases le_total y P with h | h
  · rw [min_eq_left h]
    have hb := boundary_multiplier_bounds hd hy hp he
    exact ⟨hb.1.mpr h, hb.2.1.mpr hu⟩
  · rw [min_eq_right h, boundaryMultiplier, div_self hp.ne', log_one, zero_div, add_zero]
    exact ⟨le_rfl, by norm_num⟩

end ChiGnp.V62AllPBounds
