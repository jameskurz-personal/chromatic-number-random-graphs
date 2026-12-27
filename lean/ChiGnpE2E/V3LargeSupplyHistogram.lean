module

public import ChiGnpE2E.V3LargeSupplyBand

/-!
# Large-Supply Regime: The Rounded Profile (`v3ls_exists_profile`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For every `k` within `L ^ 60` of the shared center `v3ZCenter n p`, we round the mean-matched tilted
law with cap `a = v3ACut n p` to an integer profile `b : Fin k → ℕ` satisfying `V3LSProfile ε n p k b`:
1. histograms, profiles, the profile stabiliser, and the multinomial log-likelihood of a rounded law;
2. Gaussian decay of the tilted law out to distance `11 L` from its mode (the band used here is
   `[x - 10 L, a]`, wide enough that the discarded mass times `k` is negligible);
3. comparison of the cap-`a` and cap-`(a - 1)` saddles (`v3ls_cap_compare`);
4. the fixed-`M` avoidance factor at the profile's edge count (`v3ls_fixedM_lower`);
5. assembly.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-! ### Part 1: From a histogram to a profile -/

/-- Every histogram `m` on a finite set `B` with total mass `k` is realised by some `b : Fin k → ℕ`. -/
theorem v3ls_exists_profile_of_histogram (B : Finset ℕ) (m : ℕ → ℕ) {k : ℕ}
    (hm : ∑ j ∈ B, m j = k) :
    ∃ b : Fin k → ℕ, (∀ i, b i ∈ B)
      ∧ ∀ j ∈ B, (Finset.univ.filter (fun i : Fin k => b i = j)).card = m j := by
  have hcard : Fintype.card (Σ j : B, Fin (m j)) = k := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [← hm]; exact Finset.sum_coe_sort B m
  let e : (Σ j : B, Fin (m j)) ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => ((e.symm i).1 : ℕ), fun i => (e.symm i).1.2, fun j hj => ?_⟩
  have h1 : (Finset.univ.filter (fun i : Fin k => ((e.symm i).1 : ℕ) = j)).card
      = (Finset.univ : Finset (Fin (m j))).card := by
    symm
    refine Finset.card_bij (fun x _ => e ⟨⟨j, hj⟩, x⟩) ?_ ?_ ?_
    · intro x _; simp
    · intro x _ y _ h
      have := e.injective h
      simpa using this
    · intro i hi
      have hi' : ((e.symm i).1 : ℕ) = j := (Finset.mem_filter.mp hi).2
      obtain ⟨⟨⟨j', hj'⟩, x⟩, hx⟩ : ∃ y, e y = i := ⟨e.symm i, e.apply_symm_apply i⟩
      subst hx
      simp only [Equiv.symm_apply_apply] at hi'
      subst hi'
      exact ⟨x, Finset.mem_univ _, rfl⟩
  rw [h1, Finset.card_univ, Fintype.card_fin]

/-- Transfer of a profile sum to a histogram sum. -/
theorem v3ls_sum_profile_eq (B : Finset ℕ) (m : ℕ → ℕ) {k : ℕ} (b : Fin k → ℕ)
    (hB : ∀ i, b i ∈ B)
    (hm : ∀ j ∈ B, (Finset.univ.filter (fun i : Fin k => b i = j)).card = m j) (f : ℕ → ℝ) :
    ∑ i : Fin k, f (b i) = ∑ j ∈ B, (m j : ℝ) * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := B) (fun i _ => hB i)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← hm j hj, Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2] :
    ∀ i ∈ Finset.univ.filter (fun i : Fin k => b i = j), f (b i) = f j),
    Finset.sum_const, nsmul_eq_mul]

/-- The profile stabiliser has at most `∏ m_j!` elements. -/
theorem v3ls_stab_le (B : Finset ℕ) (m : ℕ → ℕ) {k : ℕ} (b : Fin k → ℕ)
    (hB : ∀ i, b i ∈ B)
    (hm : ∀ j ∈ B, (Finset.univ.filter (fun i : Fin k => b i = j)).card = m j) :
    v3LSStab b ≤ ∏ j ∈ B, (m j).factorial := by
  let T := ∀ j : B, Equiv.Perm {i : Fin k // b i = j.1}
  have hT : Fintype.card T = ∏ j ∈ B, (m j).factorial := by
    rw [Fintype.card_pi, ← Finset.prod_coe_sort B (fun j => (m j).factorial)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype, hm j.1 j.2]
  rw [← hT, v3LSStab, ← Fintype.card_subtype]
  let Ψ : {π : Equiv.Perm (Fin k) // ∀ i, b (π i) = b i} → T := fun π j =>
    π.1.subtypePerm (fun i => by
      constructor
      · intro h; rw [← h]; exact (π.2 i).symm
      · intro h; rw [← h]; exact π.2 i)
  refine Fintype.card_le_of_injective Ψ fun π₁ π₂ h => ?_
  apply Subtype.ext; apply Equiv.ext; intro i
  have h1 := congrFun h ⟨b i, hB i⟩
  have h2 := congrArg (fun σ : Equiv.Perm {i' : Fin k // b i' = b i} => (σ ⟨i, rfl⟩).1) h1
  simpa [Ψ] using h2

theorem v3ls_stab_pos {k : ℕ} (b : Fin k → ℕ) : 0 < v3LSStab b :=
  Finset.card_pos.mpr ⟨1, by simp⟩

/-- Exact logarithm of the number of colourings with a given profile. -/
theorem v3ls_log_card_maps {n k : ℕ} (b : Fin k → ℕ) (hsum : ∑ i : Fin k, b i = n) :
    Real.log ((mapsWithProfile b : Finset (Fin n → Fin k)).card : ℝ)
      = Real.log (n.factorial : ℝ) - ∑ i : Fin k, Real.log ((b i).factorial : ℝ) := by
  have h : (mapsWithProfile b : Finset (Fin n → Fin k)).card * ∏ i : Fin k, (b i).factorial
      = n.factorial := card_maps_with_profile_mul_prod_factorial b hsum
  have hne : (mapsWithProfile b : Finset (Fin n → Fin k)).card ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact (Nat.factorial_ne_zero n) h.symm
  have hR : ((mapsWithProfile b : Finset (Fin n → Fin k)).card : ℝ)
      * ∏ i : Fin k, ((b i).factorial : ℝ) = (n.factorial : ℝ) := by exact_mod_cast h
  have hf : ∀ i : Fin k, ((b i).factorial : ℝ) ≠ 0 := fun i => by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [← hR, Real.log_mul (by exact_mod_cast hne) (Finset.prod_ne_zero_iff.mpr fun i _ => hf i),
    Real.log_prod (fun i _ => hf i)]
  ring

/-! ### Part 2: Multinomial log-likelihood of a rounded histogram -/

/-- Single-cell bound for a floored count. -/
theorem v3ls_cell_floor {lam : ℝ} {k : ℕ} (hk : 1 ≤ k) (hlam : 0 < lam) (hlamk : lam ≤ k) :
    lam - 2 - (1 / 2) * Real.log k
      ≤ (Nat.floor lam : ℝ) * Real.log lam - Real.log ((Nat.floor lam).factorial : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hkR
  rcases Nat.eq_zero_or_pos (Nat.floor lam) with h0 | hpos
  · have : lam < 1 := by
      have := Nat.lt_floor_add_one lam; rw [h0] at this; simpa using this
    rw [h0]; simp; linarith
  · set m := Nat.floor lam
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
    have hml : (m : ℝ) ≤ lam := Nat.floor_le hlam.le
    have hlm : lam < m + 1 := Nat.lt_floor_add_one lam
    have hst := (v3_log_factorial_stirling hpos).2
    have h1 : Real.log m ≤ Real.log lam := Real.log_le_log (by linarith) hml
    have h2 : Real.log m ≤ Real.log k := Real.log_le_log (by linarith) (hml.trans hlamk)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ m)]

/-- Single-cell bound for a count close to its mean. -/
theorem v3ls_cell_close {lam : ℝ} {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hlam : 0 < lam) :
    lam - ((m : ℝ) - lam) ^ 2 / lam - 1 - (1 / 2) * Real.log k
      ≤ (m : ℝ) * Real.log lam - Real.log (m.factorial : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hst := (v3_log_factorial_stirling hm).2
  have h2 : Real.log m ≤ Real.log k := Real.log_le_log (by linarith) (by exact_mod_cast hmk)
  have h3 : Real.log m - Real.log lam ≤ m / lam - 1 := by
    rw [← Real.log_div (by linarith) hlam.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have h4 : (m : ℝ) * (m / lam - 1) = (m - lam) + ((m : ℝ) - lam) ^ 2 / lam := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ m)]

/-- **Multinomial log-likelihood lower bound for a rounded histogram.** -/
theorem v3ls_loglik {k i_lo A c₀ : ℕ} {π : ℕ → ℝ} {m : ℕ → ℕ} {Δ lc tail : ℝ}
    (hk : 1 ≤ k) (hc0 : c₀ ∈ Finset.Icc i_lo A) (hc1 : c₀ + 1 ∈ Finset.Icc i_lo A)
    (hπ_pos : ∀ j ∈ Finset.Icc i_lo A, 0 < π j) (hπ_le : ∀ j ∈ Finset.Icc i_lo A, π j ≤ 1)
    (htail : 1 - tail ≤ ∑ j ∈ Finset.Icc i_lo A, π j)
    (hsum : ∑ j ∈ Finset.Icc i_lo A, m j = k)
    (hfl : ∀ i ∈ Finset.Icc i_lo A, i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((k : ℝ) * π i))
    (hΔ0 : |(m c₀ : ℝ) - k * π c₀| ≤ Δ) (hΔ1 : |(m (c₀ + 1) : ℝ) - k * π (c₀ + 1)| ≤ Δ)
    (hlc : 0 < lc) (hlc0 : lc ≤ k * π c₀) (hlc1 : lc ≤ k * π (c₀ + 1)) (hΔlc : Δ + 1 ≤ lc) :
    -(k : ℝ) * tail - ((Finset.Icc i_lo A).card : ℝ) * (2 + (1 / 2) * Real.log k + Δ ^ 2 / lc)
      ≤ Real.log (k.factorial : ℝ)
        + ∑ j ∈ Finset.Icc i_lo A, ((m j : ℝ) * Real.log (π j) - Real.log ((m j).factorial : ℝ)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hkR
  have hΔnn : 0 ≤ Δ := (abs_nonneg _).trans hΔ0
  have hq : 0 ≤ Δ ^ 2 / lc := by positivity
  have hcent : ∀ c ∈ Finset.Icc i_lo A, |(m c : ℝ) - k * π c| ≤ Δ → lc ≤ k * π c →
      (k : ℝ) * π c - (2 + (1 / 2) * Real.log k + Δ ^ 2 / lc)
        ≤ (m c : ℝ) * Real.log (k * π c) - Real.log ((m c).factorial : ℝ) := by
    intro c hc h1 h2
    have hm1 : 1 ≤ m c := by
      have : (1 : ℝ) ≤ m c := by linarith [(abs_le.mp h1).1]
      exact_mod_cast this
    have hmk : m c ≤ k := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
    have h3 := v3ls_cell_close hm1 hmk (lt_of_lt_of_le hlc h2)
    have h4 : ((m c : ℝ) - k * π c) ^ 2 / (k * π c) ≤ Δ ^ 2 / lc := by
      refine div_le_div₀ (by positivity) ?_ hlc h2
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hcell : ∀ j ∈ Finset.Icc i_lo A,
      (k : ℝ) * π j - (2 + (1 / 2) * Real.log k + Δ ^ 2 / lc)
        ≤ (m j : ℝ) * Real.log (k * π j) - Real.log ((m j).factorial : ℝ) := by
    intro j hj
    by_cases h0 : j = c₀
    · subst h0; exact hcent _ hj hΔ0 hlc0
    by_cases h1 : j = c₀ + 1
    · subst h1; exact hcent _ hj hΔ1 hlc1
    rw [hfl j hj h0 h1]
    have := v3ls_cell_floor hk (mul_pos hk0 (hπ_pos j hj))
      (by nlinarith [hπ_le j hj] : (k : ℝ) * π j ≤ k)
    linarith
  have hS := Finset.sum_le_sum hcell
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hS
  have hexp : ∑ j ∈ Finset.Icc i_lo A, ((m j : ℝ) * Real.log (k * π j) - Real.log ((m j).factorial : ℝ))
      = (k : ℝ) * Real.log k
        + ∑ j ∈ Finset.Icc i_lo A, ((m j : ℝ) * Real.log (π j) - Real.log ((m j).factorial : ℝ)) := by
    have hks : (k : ℝ) * Real.log k = ∑ j ∈ Finset.Icc i_lo A, (m j : ℝ) * Real.log k := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
    rw [hks, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Real.log_mul hk0.ne' (hπ_pos j hj).ne']; ring
  rw [hexp] at hS
  have hfac := (v3_log_factorial_stirling hk).1
  have hkt := mul_le_mul_of_nonneg_left htail hk0.le
  nlinarith

/-! ### Part 3: Pointwise bounds for the cap-`a` tilted law away from its mode -/

/-- Elementary size facts for a mode `x` within `10` of `s₀`. -/
theorem v3ls_mode_size {n : ℕ} {p x : ℝ} (hb : V3LargeSupplyBounds n p)
    (hx : |x - v3S0 n p| ≤ 10) :
    0 < v3L n ∧ 0 < v3q p ∧ 0 < v3H p ∧ v3q p = 1 / v3H p ∧ (v3L n) ^ 2 / 4 ≤ x
      ∧ v3q p ≤ 1 / 100 ∧ x + 1 ≤ (v3ACut n p : ℝ) := by
  have hL := hb.L_ge
  have hL0 : 0 < v3L n := by linarith
  have hH0 : 0 < v3H p := lt_of_lt_of_le (by positivity) hb.H_lo
  have hq0 : 0 < v3q p := lt_of_lt_of_le (by positivity) hb.q_lo
  have hH : (240000 : ℝ) ≤ v3H p := by linarith [hb.H_lo]
  have h1 := abs_le.mp hx
  refine ⟨hL0, hq0, hH0, ?_, ?_, ?_, ?_⟩
  · unfold v3H; rw [one_div_one_div]
  · nlinarith [hb.s0_range_lo]
  · refine hb.q_hi.trans ?_; rw [div_le_iff₀ hL0]; linarith
  · linarith [hb.a_lo]

/-- Gaussian decay of the tilted weight relative to the mode, out to distance `11 L`. -/
theorem v3ls_weight_far {n : ℕ} {p ν x : ℝ} (hb : V3LargeSupplyBounds n p) (hν : 0 < ν)
    (hx : |x - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (x - 1 / 2) + Real.log (x + 1 / 2))
    (i : ℕ) (hi : |(i : ℝ) - x| ≤ 11 * v3L n) :
    Real.log (tiltedWeight ν (v3q p) i) - Real.log (tiltedWeight ν (v3q p) (Nat.floor x))
      ≤ -(((i : ℝ) - x) ^ 2 / (2 * v3H p)) + 2 := by
  obtain ⟨hL0, hq0, hH0, hqH, hxL, hq1, -⟩ := v3ls_mode_size hb hx
  have hL := hb.L_ge
  set L := v3L n
  set q := v3q p
  have hx10 : 10 ≤ x := by nlinarith
  have hx4 : 11 * L ≤ (x + 1 / 2) / 4 := by nlinarith
  have h := log_tiltedWeight_ratio_quad_approx hν hq0 hx10 hmode i (hi.trans hx4)
  dsimp only at h
  have h1 := (abs_le.mp h).2
  set α := q + 1 / (x + 1 / 2)
  have hx12 : 0 < x + 1 / 2 := by linarith
  have hinv : 0 < 1 / (x + 1 / 2) := by positivity
  have hinv1 : 1 / (x + 1 / 2) ≤ 1 := by rw [div_le_one hx12]; linarith
  have hα1 : α ≤ 2 := by simp only [α]; linarith
  have hαq : q ≤ α := by simp only [α]; linarith
  have hfl : ((Nat.floor x : ℝ) - x) ^ 2 ≤ 1 := by
    have h2 := Nat.floor_le (by linarith : 0 ≤ x)
    have h3 := Nat.lt_floor_add_one x
    nlinarith
  have herr : (|(i : ℝ) - x| + 1) ^ 3 / (x + 1 / 2) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h4 : (|(i : ℝ) - x| + 1) ^ 3 ≤ (12 * L) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h5 : (L ^ 2 / 4) ^ 2 ≤ (x + 1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h6 : (12 * L) ^ 3 ≤ (L ^ 2 / 4) ^ 2 := by
      have : (12 * L) ^ 3 = 1728 * L ^ 3 := by ring
      rw [this, show (L ^ 2 / 4) ^ 2 = L / 16 * L ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hαd : q * ((i : ℝ) - x) ^ 2 ≤ α * ((i : ℝ) - x) ^ 2 :=
    mul_le_mul_of_nonneg_right hαq (sq_nonneg _)
  have hαf : α * ((Nat.floor x : ℝ) - x) ^ 2 ≤ 2 := by
    calc _ ≤ 2 * 1 := mul_le_mul hα1 hfl (sq_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hrew : ((i : ℝ) - x) ^ 2 / (2 * v3H p) = q * ((i : ℝ) - x) ^ 2 / 2 := by
    rw [hqH]; field_simp
  rw [hrew]
  linarith

/-- The same decay for the probability mass function. -/
theorem v3ls_pmf_far {n : ℕ} {p ν x : ℝ} (hb : V3LargeSupplyBounds n p) (hν : 0 < ν)
    (hx : |x - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (x - 1 / 2) + Real.log (x + 1 / 2))
    {i j : ℕ} (hi : |(i : ℝ) - x| ≤ 11 * v3L n)
    (hij : (x ≤ (i : ℝ) ∧ i ≤ j) ∨ ((i : ℝ) ≤ x ∧ j ≤ i)) :
    tiltedPMF (v3ACut n p) ν (v3q p) j ≤ Real.exp (-(((i : ℝ) - x) ^ 2 / (2 * v3H p)) + 2) := by
  obtain ⟨hL0, hq0, hH0, hqH, hxL, hq1, hxa⟩ := v3ls_mode_size hb hx
  have hL := hb.L_ge
  have hx1 : 1 ≤ x := by nlinarith
  unfold tiltedPMF
  split_ifs with hja
  · have hwi : tiltedWeight ν (v3q p) j ≤ tiltedWeight ν (v3q p) i := by
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact tiltedWeight_antitone_right hν hq0 hx1 hmode h1 h2
      · exact tiltedWeight_monotone_left hν hq0 hx1 hmode h1 h2
    have hfar := v3ls_weight_far hb hν hx hmode i hi
    have hw0 := tiltedWeight_pos hν (v3q p) (Nat.floor x)
    have hwi0 := tiltedWeight_pos hν (v3q p) i
    have hle : tiltedWeight ν (v3q p) i
        ≤ Real.exp (-(((i : ℝ) - x) ^ 2 / (2 * v3H p)) + 2) * tiltedWeight ν (v3q p) (Nat.floor x) := by
      rw [← Real.log_le_log_iff hwi0 (by positivity), Real.log_mul (Real.exp_pos _).ne' hw0.ne',
        Real.log_exp]
      linarith
    have hfloor : Nat.floor x ≤ v3ACut n p := by
      have h2 : ((Nat.floor x : ℕ) : ℝ) ≤ (v3ACut n p : ℝ) := by
        linarith [Nat.floor_le (by linarith : 0 ≤ x)]
      exact_mod_cast h2
    have hZ : tiltedWeight ν (v3q p) (Nat.floor x) ≤ tiltedZ (v3ACut n p) ν (v3q p) :=
      Finset.single_le_sum (f := fun j => tiltedWeight ν (v3q p) j)
        (fun j _ => (tiltedWeight_pos hν (v3q p) j).le) (Finset.mem_range.mpr (by omega))
    rw [div_le_iff₀ (tiltedZ_pos _ hν _)]
    exact (hwi.trans hle).trans (mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le)
  · positivity

/-- Left tail far below the mode. -/
theorem v3ls_pmf_left {n : ℕ} {p ν x : ℝ} (hb : V3LargeSupplyBounds n p) (hν : 0 < ν)
    (hx : |x - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (x - 1 / 2) + Real.log (x + 1 / 2))
    {j : ℕ} (hj : j < Nat.floor (x - 10 * v3L n)) :
    tiltedPMF (v3ACut n p) ν (v3q p) j ≤ Real.exp (-(45 * v3L n)) := by
  obtain ⟨hL0, hq0, hH0, hqH, hxL, hq1, hxa⟩ := v3ls_mode_size hb hx
  have hL := hb.L_ge
  have hy : 0 ≤ x - 10 * v3L n := by nlinarith
  have h1 := Nat.floor_le hy
  have h2 := Nat.lt_floor_add_one (x - 10 * v3L n)
  refine (v3ls_pmf_far hb hν hx hmode (i := Nat.floor (x - 10 * v3L n)) ?_
    (Or.inr ⟨by linarith, hj.le⟩)).trans (Real.exp_le_exp.mpr ?_)
  · rw [abs_le]; constructor <;> linarith
  · have h3 : (10 * v3L n) ^ 2 ≤ ((Nat.floor (x - 10 * v3L n) : ℝ) - x) ^ 2 := by nlinarith
    have h4 : 50 * v3L n ≤ ((Nat.floor (x - 10 * v3L n) : ℝ) - x) ^ 2 / (2 * v3H p) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [hb.H_hi]
    linarith

/-- Right tail beyond distance `T` above the mode. -/
theorem v3ls_pmf_right {n : ℕ} {p ν x T : ℝ} (hb : V3LargeSupplyBounds n p) (hν : 0 < ν)
    (hx : |x - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (x - 1 / 2) + Real.log (x + 1 / 2))
    (hT0 : 0 ≤ T) (hTL : T ≤ v3L n) {j : ℕ} (hj : x + T ≤ (j : ℝ)) :
    tiltedPMF (v3ACut n p) ν (v3q p) j ≤ Real.exp (-(T ^ 2 / (2 * v3H p)) + 2) := by
  obtain ⟨hL0, hq0, hH0, hqH, hxL, hq1, hxa⟩ := v3ls_mode_size hb hx
  have hL := hb.L_ge
  have hy : 0 ≤ x + T := by nlinarith
  have h1 := Nat.le_ceil (x + T)
  have h2 := Nat.ceil_lt_add_one hy
  refine (v3ls_pmf_far hb hν hx hmode (i := Nat.ceil (x + T)) ?_
    (Or.inl ⟨by linarith, Nat.ceil_le.mpr hj⟩)).trans (Real.exp_le_exp.mpr ?_)
  · rw [abs_le]; constructor <;> linarith
  · have h3 : T ^ 2 ≤ ((Nat.ceil (x + T) : ℝ) - x) ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ 2 * v3H p)
    linarith

/-- The second class from the top is at most `30` times as likely as the top one. -/
theorem v3ls_pmf_second {n : ℕ} {p ν x : ℝ} (hb : V3LargeSupplyBounds n p) (hν : 0 < ν)
    (hx : |x - v3S0 n p| ≤ 10)
    (hmode : Real.log ν = v3q p * (x - 1 / 2) + Real.log (x + 1 / 2)) :
    tiltedPMF (v3ACut n p) ν (v3q p) (v3ACut n p - 1)
      ≤ 30 * tiltedPMF (v3ACut n p) ν (v3q p) (v3ACut n p) := by
  obtain ⟨hL0, hq0, hH0, hqH, hxL, hq1, hxa⟩ := v3ls_mode_size hb hx
  have hL := hb.L_ge
  set a := v3ACut n p
  have ha1 : 1 ≤ a := by have := hb.a_nat_lo; omega
  have hstep := v3_log_tiltedWeight_step hν (v3q p) (a - 1)
  rw [Nat.sub_add_cancel ha1, hmode, Nat.cast_sub ha1, Nat.cast_one] at hstep
  have hw1 := tiltedWeight_pos hν (v3q p) (a - 1)
  have hw2 := tiltedWeight_pos hν (v3q p) a
  have hx12 : 0 < x + 1 / 2 := by nlinarith
  have haR : (0 : ℝ) < a := by exact_mod_cast ha1
  have hxs := abs_le.mp hx
  have ha2 : (a : ℝ) ≤ 2 * (x + 1 / 2) := by nlinarith [hb.a_hi, hb.H_hi]
  have hlog2 : Real.log a - Real.log (x + 1 / 2) ≤ 1 := by
    rw [← Real.log_div haR.ne' hx12.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : (a : ℝ) / (x + 1 / 2) ≤ 2 := by rw [div_le_iff₀ hx12]; linarith
    linarith
  have hqH1 : v3q p * v3H p = 1 := by rw [hqH]; field_simp
  have hq2 : v3q p * ((a : ℝ) - 1 - (x - 1 / 2)) ≤ 2 + 15 * (1 / 100) := by
    have h1 : (a : ℝ) - 1 - (x - 1 / 2) ≤ 2 * v3H p + 15 := by linarith [hb.a_hi]
    calc _ ≤ v3q p * (2 * v3H p + 15) := mul_le_mul_of_nonneg_left h1 hq0.le
      _ = 2 * (v3q p * v3H p) + 15 * v3q p := by ring
      _ ≤ _ := by rw [hqH1]; linarith
  have h30 : (32 / 10 : ℝ) ≤ Real.log 30 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp (32 / 10) = Real.exp 1 ^ 3 * Real.exp (1 / 5) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 5) ≤ 1 / (1 - 1 / 5) := by
      have := Real.one_sub_le_exp_neg (1 / 5 : ℝ)
      rw [Real.exp_neg] at this
      rw [le_div_iff₀ (by norm_num)]
      have h3 := mul_le_mul_of_nonneg_left this (Real.exp_pos (1 / 5)).le
      rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h3
    have h3 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
    rw [h1]
    calc _ ≤ (2.7182818286 : ℝ) ^ 3 * (1 / (1 - 1 / 5)) :=
          mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ 30 := by norm_num
  have hw : tiltedWeight ν (v3q p) (a - 1) ≤ 30 * tiltedWeight ν (v3q p) a := by
    rw [← Real.log_le_log_iff hw1 (by positivity), Real.log_mul (by norm_num) hw2.ne']
    have h5 : v3q p * ((a : ℝ) - 1 - (x - 1 / 2))
        = v3q p * ((a : ℝ) - 1) - v3q p * (x - 1 / 2) := by ring
    linarith
  unfold tiltedPMF
  rw [ite_eq_left (Nat.sub_le a 1), ite_eq_left (le_refl a), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hw (tiltedZ_pos _ hν _).le

/-! ### Part 4: Comparison of the cap-`a` and cap-`(a - 1)` saddles -/

theorem v3ls_tiltedZ_succ {a : ℕ} (ha : 1 ≤ a) (ν q : ℝ) :
    tiltedZ a ν q = tiltedZ (a - 1) ν q + tiltedWeight ν q a := by
  unfold tiltedZ
  rw [Finset.sum_range_succ, Nat.sub_add_cancel ha]

theorem v3ls_finMean_mul_Z (M : ℕ) {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    finMean M (tiltedPMF M ν q) * tiltedZ M ν q
      = ∑ j ∈ Finset.range (M + 1), (j : ℝ) * tiltedWeight ν q j := by
  unfold finMean
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hZ := (tiltedZ_pos M hν q).ne'
  simp only [tiltedPMF, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ite_true]
  field_simp

set_option maxHeartbeats 1000000 in
/-- **Cap comparison.** With `s = n / k` within `1` of `s₀` and `L ≥ 10^12`, the exact cap-`a` mean
top count `λ = k π_a` and the extrapolated cap-`(a-1)` demand `T₀` satisfy `λ ≤ T₀ ≤ λ + 1`, and the
saddle potentials satisfy `S_{a-1} + λ ≤ S_a`. -/
theorem v3ls_cap_compare {n k : ℕ} {p : ℝ} (hb : V3LargeSupplyBounds n p)
    (hL12 : (10 ^ 12 : ℝ) ≤ v3L n) (hk : 1 ≤ k) (hs : |(n : ℝ) / k - v3S0 n p| ≤ 1) :
    let a := v3ACut n p
    let q := v3q p
    let lam := (k : ℝ) * v3PiExtrap a q ((n : ℝ) / k) a
    let T₀ := (k : ℝ) * v3PiExtrap (a - 1) q ((n : ℝ) / k) a
    lam ≤ T₀ ∧ T₀ ≤ lam + 1 ∧ v3SInt (a - 1) q n k + lam ≤ v3SInt a q n k := by
  intro a q lam T₀
  have hL := hb.L_ge
  set L := v3L n
  set H := v3H p
  set s : ℝ := (n : ℝ) / k with hsdef
  have hL0 : 0 < L := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hb.H_lo
  have hHge : (10 ^ 11 : ℝ) ≤ H := by
    refine le_trans ?_ hb.H_lo; rw [le_div_iff₀ (by norm_num)]; linarith
  have ha1000 : 1000 ≤ a := hb.a_nat_lo
  have ha1 : 1 ≤ a := by omega
  have haa : 1 ≤ a - 1 := by omega
  have haR : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1, Nat.cast_one]
  have hs' := abs_le.mp hs
  have hs0 : 0 < s := by nlinarith only [hb.s0_range_lo, hs'.1, hL]
  have hsa : s + 10 ≤ a := by linarith [hb.a_lo]
  have has : (a : ℝ) - s ≤ 3 * H := by linarith [hb.a_hi]
  obtain ⟨hν, hmean⟩ := v3SaddleNu_spec ha1 q hs0 (by linarith : s < (a : ℝ))
  obtain ⟨hν', hmean'⟩ := v3SaddleNu_spec haa q hs0 (by rw [haR]; linarith : s < ((a - 1 : ℕ) : ℝ))
  set ν := v3SaddleNu a q s
  set ν' := v3SaddleNu (a - 1) q s
  set Z₁ := tiltedZ (a - 1) ν q
  set Z₁' := tiltedZ (a - 1) ν' q
  set w := tiltedWeight ν q a
  set w' := tiltedWeight ν' q a
  have hZ₁ : 0 < Z₁ := tiltedZ_pos _ hν _
  have hZ₁' : 0 < Z₁' := tiltedZ_pos _ hν' _
  have hw : 0 < w := tiltedWeight_pos hν _ _
  have hw' : 0 < w' := tiltedWeight_pos hν' _ _
  have hZa : tiltedZ a ν q = Z₁ + w := v3ls_tiltedZ_succ ha1 ν q
  set r := w / Z₁
  set r' := w' / Z₁'
  have hr0 : 0 < r := div_pos hw hZ₁
  have hr0' : 0 < r' := div_pos hw' hZ₁'
  have hlam : lam = k * (r / (1 + r)) := by
    have h1 : v3PiExtrap a q s a = w / (Z₁ + w) := by rw [← hZa]; rfl
    simp only [lam]; rw [h1]; congr 1; simp only [r]; field_simp
  have hT : T₀ = k * r' := rfl
  -- size of `lam`
  have hlam_le : lam ≤ 10 ^ 9 * Real.sqrt n / (L ^ 2 * Real.sqrt L) :=
    v3_top_pmf_upper_le hb (Nat.sub_le a 1) le_rfl hk (hs.trans (by norm_num))
  have hsqL : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by linarith)
  have hsqL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hsqn2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hnk : (n : ℝ) = k * s := by simp only [hsdef]; field_simp
  have hs3 : s ≤ 3 * L ^ 2 := by nlinarith only [hb.s0_range_hi, hs'.2, hL]
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam_sq : lam ^ 2 ≤ k * (3 * 10 ^ 18 / L ^ 3) := by
    have h1 := pow_le_pow_left₀ hlam0.le hlam_le 2
    have h2 : (10 ^ 9 * Real.sqrt n / (L ^ 2 * Real.sqrt L)) ^ 2 = 10 ^ 18 * n / L ^ 5 := by
      rw [div_pow, mul_pow, mul_pow, hsqL2, hsqn2]; ring
    rw [h2] at h1
    refine h1.trans ?_
    rw [hnk, div_le_iff₀ (by positivity)]
    calc 10 ^ 18 * ((k : ℝ) * s) ≤ 10 ^ 18 * (k * (3 * L ^ 2)) := by gcongr
      _ = k * (3 * 10 ^ 18 / L ^ 3) * L ^ 5 := by field_simp
  -- `lam / k` is small
  have hk_big : L ^ 2 ≤ k := by
    have hn : L ^ 5 ≤ n := by
      have h1 : L ^ 5 / 120 ≤ Real.exp L := by
        have := Real.pow_div_factorial_le_exp L hL0.le 5
        simpa [Nat.factorial] using this
      have h2 : L ^ 6 / 720 ≤ Real.exp L := by
        have := Real.pow_div_factorial_le_exp L hL0.le 6
        simpa [Nat.factorial] using this
      rw [v3ls_exp_L hL0] at h2
      have h3 : L ^ 5 ≤ L ^ 6 / 720 := by
        rw [le_div_iff₀ (by norm_num), show L ^ 6 = L * L ^ 5 by ring, mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h4 : L ^ 5 ≤ k * (3 * L ^ 2) := hn.trans (by rw [hnk]; gcongr)
    have h5 : L ^ 3 ≤ 3 * k := by
      have : L ^ 2 * L ^ 3 ≤ L ^ 2 * (3 * k) := by
        calc L ^ 2 * L ^ 3 = L ^ 5 := by ring
          _ ≤ _ := h4
          _ = _ := by ring
      exact le_of_mul_le_mul_left this (by positivity)
    have h6 : 3 * L ^ 2 ≤ L ^ 3 := by
      rw [show L ^ 3 = L * L ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hL12]) (by positivity)
    linarith only [h5, h6]
  have hratio : lam / k ≤ 1 / 2 := by
    rw [div_le_iff₀ hkR]
    have h1 : lam ^ 2 ≤ k * 1 := hlam_sq.trans (by
      gcongr; rw [div_le_one (by positivity)]
      calc (3 * 10 ^ 18 : ℝ) ≤ (10 ^ 12) ^ 3 := by norm_num
        _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL12 3)
    have h2 : (4 : ℝ) ≤ k := le_trans (by nlinarith only [hL12]) hk_big
    nlinarith only [h1, h2, hlam0]
  have hrr : r / (1 + r) ≤ 1 / 2 := by
    have : lam / k = r / (1 + r) := by rw [hlam]; field_simp
    rwa [this] at hratio
  have hr1 : r ≤ 1 := by rw [div_le_iff₀ (by linarith)] at hrr; linarith
  have hkr : k * r ≤ 2 * lam := by
    rw [hlam]
    have : r ≤ 2 * (r / (1 + r)) := by rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith only [hr0, hr1]
    calc (k : ℝ) * r ≤ k * (2 * (r / (1 + r))) := by gcongr
      _ = _ := by ring
  have hkr2 : (k : ℝ) * r ^ 2 ≤ 12 * 10 ^ 18 / L ^ 3 := by
    have h1 : (k * r) ^ 2 ≤ (2 * lam) ^ 2 := pow_le_pow_left₀ (by positivity) hkr 2
    have h2 : (k : ℝ) * (k * r ^ 2) ≤ k * (12 * 10 ^ 18 / L ^ 3) := by
      calc (k : ℝ) * (k * r ^ 2) = (k * r) ^ 2 := by ring
        _ ≤ (2 * lam) ^ 2 := h1
        _ = 4 * lam ^ 2 := by ring
        _ ≤ 4 * (k * (3 * 10 ^ 18 / L ^ 3)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hkR
  have hHr2 : (k : ℝ) * r ^ 2 * (4321 * H) ≤ 1 := by
    have hHL : H ≤ L := hb.H_hi
    calc (k : ℝ) * r ^ 2 * (4321 * H) ≤ 12 * 10 ^ 18 / L ^ 3 * (4321 * L) := by gcongr
      _ = 12 * 10 ^ 18 * 4321 / L ^ 2 := by field_simp
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc (12 * 10 ^ 18 * 4321 : ℝ) ≤ (10 ^ 12) ^ 2 := by norm_num
          _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL12 2
  have hHr : H * r ≤ 1 / 4320 := by
    -- from `k r² · 4321 H ≤ 1` and `k ≥ L² ≥ H²`
    have h1 : H ^ 2 ≤ k := le_trans (pow_le_pow_left₀ hH0.le hb.H_hi 2) hk_big
    have h2 : H ^ 2 * r ^ 2 * (4321 * H) ≤ 1 := le_trans (by gcongr) hHr2
    by_contra hcon
    push Not at hcon
    have h3 : (1 / 4320 : ℝ) ^ 2 < (H * r) ^ 2 := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
    have h4 : (1 / 4320 : ℝ) ^ 2 * (4321 * H) ≤ 1 := by
      refine le_trans ?_ h2
      rw [← mul_pow]; exact mul_le_mul_of_nonneg_right h3.le (by positivity)
    have h5 : (1 : ℝ) < (1 / 4320) ^ 2 * (4321 * 10 ^ 11) := by norm_num
    linarith only [h4, h5, hHge]
  -- the cap-`(a-1)` mean at `ν`
  set s'' := finMean (a - 1) (tiltedPMF (a - 1) ν q)
  have hs'' : s - s'' = (a - s) * r := by
    have h1 := v3ls_finMean_mul_Z a hν q
    have h2 := v3ls_finMean_mul_Z (a - 1) hν q
    rw [hmean, hZa, Finset.sum_range_succ] at h1
    rw [Nat.sub_add_cancel ha1] at h2
    rw [← h2] at h1
    have h3 : (s - s'') * Z₁ = (a - s) * w := by linear_combination h1
    rw [eq_comm]; simp only [r]; rw [← mul_div_assoc, div_eq_iff hZ₁.ne', h3]
  have has0 : 0 ≤ (a : ℝ) - s := by linarith
  have hss : 0 ≤ s - s'' := by rw [hs'']; positivity
  have hss1 : s - s'' ≤ 1 := by
    rw [hs'']; calc _ ≤ 3 * H * r := by gcongr
      _ = 3 * (H * r) := by ring
      _ ≤ 1 := by linarith
  have hs''close : |s'' - v3S0 n p| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hs''0 : 0 < s'' := by nlinarith only [hb.s0_range_lo, (abs_le.mp hs''close).1, hL]
  have hνeq : v3SaddleNu (a - 1) q s'' = ν := by
    obtain ⟨h1, h2⟩ := v3SaddleNu_spec haa q hs''0 (by rw [haR]; linarith : s'' < ((a - 1 : ℕ) : ℝ))
    have hmono : StrictMono fun t => finMean (a - 1) (tiltedPMF (a - 1) (Real.exp t) q) :=
      strictMono_of_deriv_pos fun t => by
        rw [(hasDerivAt_finMean_tiltedPMF_exp (a - 1) q t).deriv]
        exact finVariance_tiltedPMF_pos haa (Real.exp_pos t) q
    have h3 : Real.log (v3SaddleNu (a - 1) q s'') = Real.log ν := hmono.injective (by
      simp only [Real.exp_log h1, Real.exp_log hν]; exact h2)
    exact Real.log_injOn_pos h1 hν h3
  obtain ⟨hδ0, hδ1⟩ := v3_saddleNu_log_lip hb le_rfl (Nat.sub_le a 1) hs''close
    (hs.trans (by norm_num)) (by linarith : s'' ≤ s)
  change 0 ≤ Real.log ν' - Real.log (v3SaddleNu (a - 1) q s'') at hδ0
  change Real.log ν' - Real.log (v3SaddleNu (a - 1) q s'') ≤ _ at hδ1
  rw [hνeq] at hδ0 hδ1
  set δ := Real.log ν' - Real.log ν
  -- Legendre comparisons
  have hleg1 := tilted_legendre_min haa q (v := s) (l := 1) one_pos hν' hν (by rw [div_one]; exact hmean')
  have hleg2 := tilted_legendre_min haa q (v := s'') (l := 1) one_pos hν hν' (by rw [div_one])
  rw [one_mul, one_mul] at hleg1 hleg2
  have hww : Real.log w' - Real.log w = a * δ := by
    simp only [w, w', δ]; rw [log_tiltedWeight hν, log_tiltedWeight hν']; ring
  have hlr : Real.log r' - Real.log r = a * δ - (Real.log Z₁' - Real.log Z₁) := by
    simp only [r, r']; rw [Real.log_div hw'.ne' hZ₁'.ne', Real.log_div hw.ne' hZ₁.ne']; linarith
  have hup : Real.log r' - Real.log r ≤ 2160 * (H * r) := by
    have h1 : Real.log r' - Real.log r ≤ (a - s'') * δ := by
      rw [hlr]; simp only [δ]; linarith only [hleg2]
    have h2 : (a : ℝ) - s'' ≤ 6 * H := by linarith
    have h3 : δ ≤ 360 * r := by
      refine hδ1.trans ?_
      rw [hs'']
      calc 120 / H * ((a - s) * r) ≤ 120 / H * (3 * H * r) := by gcongr
        _ = _ := by field_simp; ring
    calc _ ≤ (a - s'') * δ := h1
      _ ≤ 6 * H * (360 * r) := mul_le_mul h2 h3 hδ0 (by positivity)
      _ = _ := by ring
  have hlo : Real.log r ≤ Real.log r' := by
    have h1 : 0 ≤ (a - s) * δ := mul_nonneg has0 hδ0
    have h2 : (a - s) * δ ≤ Real.log r' - Real.log r := by
      rw [hlr]; simp only [δ]; linarith only [hleg1]
    linarith
  have hrr' : r ≤ r' := (Real.log_le_log_iff hr0 hr0').mp hlo
  have hθ : 2160 * (H * r) ≤ 1 := by linarith
  have hr'up : r' ≤ r * (1 + 2 * (2160 * (H * r))) := by
    have h1 : r' ≤ r * Real.exp (2160 * (H * r)) := by
      rw [← Real.log_le_log_iff hr0' (by positivity), Real.log_mul hr0.ne' (Real.exp_pos _).ne',
        Real.log_exp]; linarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hr0.le)
    have h2 := exp_le_one_add_add_sq (by positivity) hθ
    have h3 : 0 ≤ 2160 * (H * r) := by positivity
    nlinarith only [h2, h3, hθ]
  have hdiff : r - r / (1 + r) ≤ r ^ 2 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]; nlinarith only [pow_pos hr0 3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlam, hT]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hrr') hkR.le
    exact div_le_self hr0.le (by linarith)
  · rw [hlam, hT]
    have h1 : (k : ℝ) * r' - k * (r / (1 + r)) ≤ k * r ^ 2 * (4321 * H) := by
      have h2 : r' - r / (1 + r) ≤ r ^ 2 * (4321 * H) := by
        have h3 : r ^ 2 ≤ r ^ 2 * H := le_mul_of_one_le_right (sq_nonneg r) (by linarith)
        nlinarith only [h3, hdiff, hr'up]
      calc _ = k * (r' - r / (1 + r)) := by ring
        _ ≤ k * (r ^ 2 * (4321 * H)) := by gcongr
        _ = _ := by ring
    linarith
  · have hdiv : (n : ℝ) / k = s := rfl
    have hleg := tilted_legendre_min haa q (v := (n : ℝ)) (l := (k : ℝ)) hkR hν' hν (by
      rw [hdiv]; exact hmean')
    have hS1 : v3SInt (a - 1) q n k = Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
        + ((k : ℝ) * Real.log Z₁' - n * Real.log ν') := rfl
    have hS2 : v3SInt a q n k = Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
        + ((k : ℝ) * Real.log (tiltedZ a ν q) - n * Real.log ν) := rfl
    have hlog : Real.log Z₁ + r / (1 + r) ≤ Real.log (tiltedZ a ν q) := by
      have h1 : tiltedZ a ν q = Z₁ * (1 + r) := by rw [hZa]; simp only [r]; field_simp
      have h2 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + r)
      rw [h1, Real.log_mul hZ₁.ne' (by linarith)]
      have h3 : r / (1 + r) = 1 - (1 + r)⁻¹ := by field_simp; ring
      linarith
    have hk2 := mul_le_mul_of_nonneg_left hlog hkR.le
    rw [hS1, hS2, hlam]
    linarith

/-! ### Part 5: The fixed-`M` avoidance factor and a cubic logarithm bound -/

theorem v3ls_log_one_add_cubic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + 2 * x ^ 3 := by
  have hx : |-x| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 2
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h2 := (abs_le.mp h).2
  have h3 : x ^ (2 + 1) / (1 - x) ≤ 2 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have h4 : 0 ≤ x ^ 3 * (1 / 2 - x) := mul_nonneg (pow_nonneg h0 3) (by linarith)
    calc x ^ (2 + 1) = 2 * x ^ 3 * (1 - x) - 2 * (x ^ 3 * (1 / 2 - x)) := by ring
      _ ≤ _ := by linarith
  have h5 : 0 + (-x) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) + (-x) ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1)
      = -x + x ^ 2 / 2 := by push_cast; ring
  rw [h5] at h2
  linarith

/-- Edge-count sizes: `n² / 4 ≤ C(n, 2) ≤ n² / 2` for `n ≥ 2`. -/
theorem v3ls_choose_two_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) ∧ (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [choose_two_cast]
  constructor <;> nlinarith

/-- **Fixed-`M` factor at the profile's edge count.** -/
theorem v3ls_fixedM_lower {n M F : ℕ} {p : ℝ} (hb : V3LargeSupplyBounds n p)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 10 ^ 5) (hpL : p * v3L n ≤ 4)
    (hnL : 10 ^ 6 * (v3L n) ^ 6 ≤ n) (hM : V3LSTyp n M p)
    (hF : |(F : ℝ) - (n : ℝ) * v3S0 n p / 2| ≤ n) :
    -(v3q p) * (F : ℝ) - v3J0 n p - 20 * (v3L n) ^ 2
      ≤ Real.log (((n.choose 2 - F).choose M : ℝ) / ((n.choose 2).choose M : ℝ)) := by
  have hL := hb.L_ge
  have hs0hi := hb.s0_range_hi
  have hs0lo := hb.s0_range_lo
  unfold V3LSTyp at hM
  unfold v3J0
  set L := v3L n
  set s₀ := v3S0 n p
  have hL0 : 0 < L := by linarith only [hL]
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hs0 : 0 ≤ s₀ := le_trans (by positivity) hs0lo
  have hL6 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ hL1
  have hL24 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL46 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hn6 : (10 ^ 6 : ℝ) ≤ n := by linarith only [hnL, hL6]
  have hn0 : (0 : ℝ) < n := by linarith only [hn6]
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith only [hn6]
    exact_mod_cast this
  obtain ⟨hN1, hN2⟩ := v3ls_choose_two_bounds hn2
  set N : ℕ := n.choose 2
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hNbig : (4 : ℝ) ≤ N := by nlinarith only [hN1, hn6]
  -- size of F
  have hFu : (F : ℝ) ≤ n * (s₀ / 2 + 1) := by linarith only [(abs_le.mp hF).2]
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
  have hF2 : (F : ℝ) ≤ 2 * n * L ^ 2 := by
    refine hFu.trans ?_
    have : s₀ / 2 + 1 ≤ 2 * L ^ 2 := by nlinarith only [hs0hi, hL]
    calc (n : ℝ) * (s₀ / 2 + 1) ≤ n * (2 * L ^ 2) := by gcongr
      _ = _ := by ring
  have h4F : 4 * F ≤ N := by
    have : (4 : ℝ) * F ≤ N := by
      have h1 : 8 * (n : ℝ) * L ^ 2 ≤ n ^ 2 / 4 := by
        have h2 : 32 * L ^ 2 ≤ n := by linarith only [hnL, hL24, hL6]
        nlinarith only [h2, hn0]
      linarith only [h1, hF2, hN1]
    exact_mod_cast this
  -- the edge density
  set pM : ℝ := (M : ℝ) / N
  have hdev : |(M : ℝ) - p * N| ≤ 2 * n := by
    refine hM.trans ?_
    rw [show 2 * (n : ℝ) = Real.sqrt ((2 * n) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    calc L * p * N = (p * L) * N := by ring
      _ ≤ 4 * (n ^ 2 / 2) := by gcongr
      _ ≤ (2 * n) ^ 2 := by nlinarith only [sq_nonneg (n : ℝ)]
  have hpM : |pM - p| ≤ 8 / n := by
    have h1 : pM - p = ((M : ℝ) - p * N) / N := by simp only [pM]; field_simp
    rw [h1, abs_div, abs_of_pos hN0, div_le_div_iff₀ hN0 hn0]
    calc |(M : ℝ) - p * N| * n ≤ 2 * n * n := by gcongr
      _ = 8 * (n ^ 2 / 4) := by ring
      _ ≤ 8 * N := by gcongr
  have h8n : 8 / (n : ℝ) ≤ 1 / 100 := by rw [div_le_iff₀ hn0]; linarith only [hn6]
  have hpM2 := (abs_le.mp hpM).2
  have hpM_hi : pM ≤ 1 / 10 := by linarith only [hpM2, h8n, hp1, show (1 : ℝ) / 10 ^ 5 ≤ 1 / 100 by norm_num]
  have hpM0 : 0 ≤ pM := by simp only [pM]; positivity
  have h2M : 2 * M ≤ N := by
    have h1 : (M : ℝ) = pM * N := by simp only [pM]; field_simp
    have : (2 : ℝ) * M ≤ N := by rw [h1]; nlinarith only [hpM_hi, hN0]
    exact_mod_cast this
  have hmain := (v3_log_fixedM_avoid_bounds (by exact_mod_cast hNbig) h4F h2M).1
  refine le_trans ?_ hmain
  change _ ≤ -(-Real.log (1 - pM)) * (F : ℝ) - pM / (1 - pM) * ((F : ℝ) ^ 2 / (2 * (N : ℝ)))
    - 8 * pM * (F : ℝ) ^ 3 / (N : ℝ) ^ 2
  have hp1' : p ≤ 1 / 10 := hp1.trans (by norm_num)
  have h1p : 0 < 1 - p := by linarith only [hp1']
  have h1pM : 0 < 1 - pM := by linarith only [hpM_hi]
  -- (1) linear term
  have hq : -Real.log (1 - pM) - v3q p ≤ 16 / n := by
    unfold v3q
    have h1 : Real.log (1 - p) - Real.log (1 - pM) ≤ (1 - p) / (1 - pM) - 1 := by
      rw [← Real.log_div h1p.ne' h1pM.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
    have h2 : (1 - p) / (1 - pM) - 1 ≤ 16 / n := by
      rw [div_sub_one h1pM.ne', div_le_iff₀ h1pM]
      have h3 : 16 / (n : ℝ) = 2 * (8 / n) := by ring
      rw [h3]
      have h4 : 0 ≤ 8 / (n : ℝ) := by positivity
      nlinarith only [hpM2, h4, hpM_hi]
    linarith only [h1, h2]
  have hT1' : (-Real.log (1 - pM) - v3q p) * F ≤ 16 / n * (n * (s₀ / 2 + 1)) := by
    calc _ ≤ 16 / n * (F : ℝ) := by gcongr
      _ ≤ _ := by gcongr
  have hT1'' : 16 / (n : ℝ) * (n * (s₀ / 2 + 1)) = 8 * s₀ + 16 := by
    field_simp; ring
  -- (2) quadratic term
  have hg : pM / (1 - pM) - p / (1 - p) ≤ 16 / n := by
    rw [div_sub_div _ _ h1pM.ne' h1p.ne', div_le_iff₀ (by positivity)]
    have h3 : (1 / 2 : ℝ) ≤ (1 - pM) * (1 - p) := by nlinarith only [hpM_hi, hp1', hpM0, hp0]
    have h4 : 0 ≤ 16 / (n : ℝ) := by positivity
    calc pM * (1 - p) - (1 - pM) * p = pM - p := by ring
      _ ≤ 8 / n := hpM2
      _ = 16 / n * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have hgp : p / (1 - p) ≤ 1 := by rw [div_le_one h1p]; linarith only [hp1']
  have hgp0 : 0 ≤ p / (1 - p) := by positivity
  have hgpL : p / (1 - p) * s₀ ≤ 16 * L := by
    have h1 : p / (1 - p) ≤ 2 * p := by rw [div_le_iff₀ h1p]; nlinarith only [hp1', hp0]
    calc _ ≤ 2 * p * (2 * L ^ 2) := by gcongr
      _ = 4 * (p * L) * L := by ring
      _ ≤ 4 * 4 * L := by gcongr
      _ = _ := by ring
  have hFsq : (F : ℝ) ^ 2 / (2 * N) ≤ 8 * L ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    calc (F : ℝ) ^ 2 ≤ (2 * n * L ^ 2) ^ 2 := by gcongr
      _ = 8 * L ^ 4 * (2 * (n ^ 2 / 4)) := by ring
      _ ≤ _ := by gcongr
  have hFsq' : (F : ℝ) ^ 2 / (2 * N) - ((n : ℝ) * s₀ / 2) ^ 2 / (2 * N) ≤ 2 * s₀ + 2 := by
    rw [← sub_div, div_le_iff₀ (by positivity)]
    calc (F : ℝ) ^ 2 - ((n : ℝ) * s₀ / 2) ^ 2 ≤ (n * (s₀ / 2 + 1)) ^ 2 - ((n : ℝ) * s₀ / 2) ^ 2 := by
          gcongr
      _ = (2 * s₀ + 2) * (2 * (n ^ 2 / 4)) := by ring
      _ ≤ _ := by gcongr
  have hT2 : pM / (1 - pM) * ((F : ℝ) ^ 2 / (2 * N))
      ≤ p / (1 - p) * (((n : ℝ) * s₀ / 2) ^ 2 / (2 * N)) + 32 * L + 3 := by
    have h1 : (pM / (1 - pM) - p / (1 - p)) * ((F : ℝ) ^ 2 / (2 * N)) ≤ 1 := by
      calc _ ≤ 16 / n * (8 * L ^ 4) := by gcongr
        _ = 128 * L ^ 4 / n := by ring
        _ ≤ 1 := by
          rw [div_le_one hn0]; linarith only [hnL, hL46, hL6]
    have h2 : p / (1 - p) * ((F : ℝ) ^ 2 / (2 * N) - ((n : ℝ) * s₀ / 2) ^ 2 / (2 * N))
        ≤ 32 * L + 2 := by
      calc _ ≤ p / (1 - p) * (2 * s₀ + 2) := by gcongr
        _ = 2 * (p / (1 - p) * s₀) + 2 * (p / (1 - p)) := by ring
        _ ≤ _ := by linarith only [hgpL, hgp]
    linarith only [h1, h2]
  -- (3) cubic term
  have hT3 : 8 * pM * (F : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc 8 * pM * (F : ℝ) ^ 3 ≤ 8 * (1 / 10) * (2 * n * L ^ 2) ^ 3 := by gcongr
      _ = (64 / 10 * L ^ 6) * n ^ 3 := by ring
      _ ≤ (n / 16) * n ^ 3 := by
        gcongr; linarith only [hnL, hL6]
      _ = ((n : ℝ) ^ 2 / 4) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 := by gcongr
  have hJ : p / (1 - p) * ((n : ℝ) * s₀ / 2) ^ 2 / (2 * (N : ℝ))
      = p / (1 - p) * (((n : ℝ) * s₀ / 2) ^ 2 / (2 * N)) := by ring
  rw [hJ]
  have hfin : 8 * s₀ + 16 + 32 * L + 3 + 1 ≤ 20 * L ^ 2 := by nlinarith only [hs0hi, hL]
  rw [hT1''] at hT1'
  linarith only [hT1', hT2, hT3, hfin]

/-! ### Part 6: The rounded histogram -/

/-- The mean-matched cap-`a` law at `s = n / k`. -/
noncomputable def v3LSPi (n k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  tiltedPMF (v3ACut n p) (v3SaddleNu (v3ACut n p) (v3q p) ((n : ℝ) / k)) (v3q p) j

/-- Rounded histogram `m` on `[i_lo, a]` with mode `x`. -/
structure V3LSHist (n k : ℕ) (p x : ℝ) (i_lo : ℕ) (m : ℕ → ℕ) : Prop where
  nu_pos : 0 < v3SaddleNu (v3ACut n p) (v3q p) ((n : ℝ) / k)
  mode_close : |x - (n : ℝ) / k| ≤ 2
  mode_eq : Real.log (v3SaddleNu (v3ACut n p) (v3q p) ((n : ℝ) / k))
    = v3q p * (x - 1 / 2) + Real.log (x + 1 / 2)
  lo_ge : x - 10 * v3L n - 1 ≤ (i_lo : ℝ)
  sum_one : ∑ j ∈ Finset.Icc i_lo (v3ACut n p), m j = k
  sum_mul : ∑ j ∈ Finset.Icc i_lo (v3ACut n p), j * m j = n
  floor : ∀ j ∈ Finset.Icc i_lo (v3ACut n p), x + 3 ≤ (j : ℝ) →
    m j = Nat.floor ((k : ℝ) * v3LSPi n k p j)
  cell : ∀ j ∈ Finset.Icc i_lo (v3ACut n p), (m j : ℝ) ≤ k * v3LSPi n k p j + 6 * (v3L n) ^ 4
  lik : -(7 * (v3L n) ^ 2) ≤ Real.log (k.factorial : ℝ)
    + ∑ j ∈ Finset.Icc i_lo (v3ACut n p),
        ((m j : ℝ) * Real.log (v3LSPi n k p j) - Real.log ((m j).factorial : ℝ))
  mom : ∑ j ∈ Finset.range (v3ACut n p + 1),
      v3LSPi n k p j * Real.exp (20 * v3q p * |(j : ℝ) - x|) ≤ 3 / 2

/-- `k` is at least `L ^ 17` when `L ^ 20 ≤ n` and `n / k` is near `s₀`. -/
theorem v3ls_k_large {n k : ℕ} {p : ℝ} (hb : V3LargeSupplyBounds n p) (hk : 1 ≤ k)
    (hn : (v3L n) ^ 20 ≤ n) (hs : |(n : ℝ) / k - v3S0 n p| ≤ 1) : (v3L n) ^ 17 ≤ k := by
  have hL := hb.L_ge
  have hhi := hb.s0_range_hi
  set L := v3L n
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs3 : (n : ℝ) / k ≤ 3 * L ^ 2 := by nlinarith only [(abs_le.mp hs).2, hhi, hL]
  rw [div_le_iff₀ hkR] at hs3
  have h1 : L ^ 3 * L ^ 17 ≤ L ^ 3 * k := by
    calc L ^ 3 * L ^ 17 = L ^ 20 := by ring
      _ ≤ 3 * L ^ 2 * k := hn.trans hs3
      _ ≤ L * L ^ 2 * k := by gcongr; linarith only [hL]
      _ = _ := by ring
  exact le_of_mul_le_mul_left h1 (by positivity)

theorem v3ls_exists_histogram {n k : ℕ} {p : ℝ} (hb : V3LargeSupplyBounds n p)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hn : (v3L n) ^ 20 ≤ n)
    (hs : |(n : ℝ) / k - v3S0 n p| ≤ 1) :
    ∃ (x : ℝ) (i_lo : ℕ) (m : ℕ → ℕ), V3LSHist n k p x i_lo m := by
  have hL := hb.L_ge
  have hkL := v3ls_k_large hb hk hn hs
  have hs' := abs_le.mp hs
  have hL0 : 0 < v3L n := by linarith only [hL]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith only [hkR]
  have ha1 : 1 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
  obtain ⟨x, hmode, hx⟩ := v3SaddleNu_mode_approx hb (Nat.sub_le _ 1) le_rfl (hs.trans (by norm_num))
  have hH0 : 0 < v3H p := lt_of_lt_of_le (by positivity) hb.H_lo
  have hsq : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH0
  have hx2 : |x - (n : ℝ) / k| ≤ 2 := by
    refine hx.trans ?_
    rw [div_le_iff₀ hsq]; linarith only [v3_logL_le_sqrtH_div_10 hb, hsq]
  have hx2' := abs_le.mp hx2
  have hxc : |x - v3S0 n p| ≤ 10 := by
    rw [abs_le]; constructor <;> linarith only [hx2'.1, hx2'.2, hs'.1, hs'.2]
  obtain ⟨-, hq0, -, -, hxL, hq1, hxa⟩ := v3ls_mode_size hb hxc
  have hs0 : 0 < (n : ℝ) / k := by nlinarith only [hs'.1, hb.s0_range_lo, hL]
  obtain ⟨hν, hmean⟩ := v3SaddleNu_spec ha1 (v3q p) hs0
    (by linarith only [hs'.2, hb.a_lo, hb.H_lo, hL, show (10 : ℝ) ^ 6 / (401 / 100) ≤ v3L n / (401 / 100) by gcongr,
      show (10 : ℝ) ≤ 10 ^ 6 / (401 / 100) by norm_num] : (n : ℝ) / k < (v3ACut n p : ℝ))
  obtain ⟨-, -, -, hcent, hmom⟩ := tilted_gaussian_Z_and_mean hb (Nat.sub_le _ 1) le_rfl hν hxc hmode
  set L := v3L n with hLdef
  set a := v3ACut n p
  set q := v3q p
  set ν := v3SaddleNu a q ((n : ℝ) / k)
  have hπ_def : ∀ j, v3LSPi n k p j = tiltedPMF a ν q j := fun _ => rfl
  have hπ_nn : ∀ j, 0 ≤ tiltedPMF a ν q j := tiltedPMF_nonneg a hν q
  have hπ_sum := tiltedPMF_sum_eq_one a hν q
  have hπ_pos : ∀ j ≤ a, 0 < tiltedPMF a ν q j := fun j hj => by
    unfold tiltedPMF; rw [ite_eq_left hj]
    exact div_pos (tiltedWeight_pos hν q j) (tiltedZ_pos a hν q)
  have hπ_le : ∀ j ≤ a, tiltedPMF a ν q j ≤ 1 := fun j hj => by
    rw [← hπ_sum]
    exact Finset.single_le_sum (f := fun j => tiltedPMF a ν q j) (fun j _ => hπ_nn j)
      (Finset.mem_range.mpr (by omega))
  have hx0 : 0 ≤ x := le_trans (by positivity) hxL
  have hy0 : 0 ≤ x - 10 * L := by nlinarith only [hxL, hL]
  set i_lo := Nat.floor (x - 10 * L)
  set c₀ := Nat.floor x
  have hc0x : (c₀ : ℝ) ≤ x := Nat.floor_le hx0
  have hc0x' : x < c₀ + 1 := Nat.lt_floor_add_one x
  have hilo_le : i_lo ≤ c₀ := Nat.floor_mono (by linarith only [hL0])
  have hilo : x - 10 * L - 1 ≤ (i_lo : ℝ) := by
    linarith only [Nat.lt_floor_add_one (x - 10 * L)]
  have hc1a : c₀ + 1 ≤ a := by
    have : ((c₀ + 1 : ℕ) : ℝ) ≤ a := by push_cast; linarith only [hc0x, hxa]
    exact_mod_cast this
  have haL : (a : ℝ) + 1 ≤ 22 / 10 * L ^ 2 := by nlinarith only [hb.a_nat_hi, hL]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
  have hsqH : Real.sqrt (v3H p) ≤ L := by
    refine (Real.sqrt_le_sqrt hb.H_hi).trans (Real.sqrt_le_left hL0.le |>.mpr ?_)
    nlinarith only [hL]
  have hc0m : 1 / (4 * L) ≤ tiltedPMF a ν q c₀ := by
    refine le_trans ?_ (hcent c₀ (by omega) (by rw [abs_le]; constructor <;> linarith only [hc0x, hc0x']))
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hsqH])
  have hc1m : 1 / (4 * L) ≤ tiltedPMF a ν q (c₀ + 1) := by
    refine le_trans ?_ (hcent (c₀ + 1) hc1a
      (by push_cast; rw [abs_le]; constructor <;> linarith only [hc0x, hc0x']))
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hsqH])
  -- the discarded mass
  have hout : ∀ j ∈ (Finset.range (a + 1)) \ Finset.Icc i_lo a,
      tiltedPMF a ν q j ≤ Real.exp (-(45 * L)) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hj
    exact v3ls_pmf_left hb hν hxc hmode (by change j < i_lo; omega)
  have hcardout : (((Finset.range (a + 1)) \ Finset.Icc i_lo a).card : ℝ) ≤ (a : ℝ) + 1 := by
    have := Finset.card_le_card (Finset.sdiff_subset (s := Finset.range (a + 1)) (t := Finset.Icc i_lo a))
    rw [Finset.card_range] at this; exact_mod_cast this
  have hE0 := Real.exp_pos (-(45 * L))
  have hnexp : Real.exp L = n := v3ls_exp_L hL0
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hkE : (k : ℝ) * Real.exp (-(45 * L)) * L ^ 4 ≤ 1 / 100 := by
    have h1 : L ^ 4 ≤ 1 / 100 * L ^ 20 := by
      have : (100 : ℝ) ≤ L ^ 16 := le_trans (by linarith only [hL]) (le_self_pow₀ (by linarith only [hL]) (by norm_num : 16 ≠ 0))
      nlinarith only [this, pow_pos hL0 4]
    have h2 : Real.exp (-(45 * L)) ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith only [hL0])
    have h3 : (n : ℝ) * Real.exp (-(2 * L)) * n = 1 := by
      rw [← hnexp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    calc _ ≤ (n : ℝ) * Real.exp (-(2 * L)) * (1 / 100 * n) := by gcongr; linarith only [h1, hn]
      _ = 1 / 100 * ((n : ℝ) * Real.exp (-(2 * L)) * n) := by ring
      _ = _ := by rw [h3]; ring
  have haL4 : ((a : ℝ) + 1) ^ 2 ≤ 484 / 100 * L ^ 4 := by
    calc _ ≤ (22 / 10 * L ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hL41 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL])
  have hΔ_ge : ((a + 1 : ℕ) : ℝ) ^ 2
      + (k : ℝ) * (∑ i ∈ (Finset.range (a + 1)) \ (Finset.Icc i_lo a), ((a + 1 : ℕ) : ℝ) * tiltedPMF a ν q i)
      ≤ 6 * L ^ 4 := by
    push_cast
    have h1 : ∑ i ∈ (Finset.range (a + 1)) \ (Finset.Icc i_lo a), ((a : ℝ) + 1) * tiltedPMF a ν q i
        ≤ ((a : ℝ) + 1) * (((a : ℝ) + 1) * Real.exp (-(45 * L))) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hout).trans ?_) ha0
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    have h2 : (k : ℝ) * (((a : ℝ) + 1) * (((a : ℝ) + 1) * Real.exp (-(45 * L)))) ≤ 1 := by
      calc _ = ((a : ℝ) + 1) ^ 2 * (k * Real.exp (-(45 * L))) := by ring
        _ ≤ 484 / 100 * L ^ 4 * (k * Real.exp (-(45 * L))) := by gcongr
        _ = 484 / 100 * (k * Real.exp (-(45 * L)) * L ^ 4) := by ring
        _ ≤ 484 / 100 * (1 / 100) := by gcongr
        _ ≤ 1 := by norm_num
    linarith only [haL4, hL41, h2, mul_le_mul_of_nonneg_left h1 hk0.le]
  have hkL2 : 1000 * L ^ 9 ≤ k := by
    refine le_trans ?_ hkL
    have h1 : (1000 : ℝ) ≤ L ^ 8 := le_trans (by linarith only [hL]) (le_self_pow₀ (by linarith only [hL]) (by norm_num : 8 ≠ 0))
    calc _ ≤ L ^ 8 * L ^ 9 := by gcongr
      _ = _ := by ring
  have hlcpos : 0 < (k : ℝ) / (4 * L) := by positivity
  have hΔlc : 6 * L ^ 4 + 1 ≤ (k : ℝ) / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]
    calc (6 * L ^ 4 + 1) * (4 * L) ≤ (6 * L ^ 4 + L ^ 4) * (4 * L) := by gcongr
      _ = 28 * L ^ 5 := by ring
      _ ≤ 1000 * L ^ 9 := by
        gcongr
        · norm_num
        · linarith only [hL]
        · norm_num
      _ ≤ k := hkL2
  have hlc0 : (k : ℝ) / (4 * L) ≤ k * tiltedPMF a ν q c₀ := by
    calc _ = (k : ℝ) * (1 / (4 * L)) := by ring
      _ ≤ _ := by gcongr
  have hlc1 : (k : ℝ) / (4 * L) ≤ k * tiltedPMF a ν q (c₀ + 1) := by
    calc _ = (k : ℝ) * (1 / (4 * L)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨m, -, hm1, hm2, hm3, hm4, hm5⟩ := exists_v3_rounded_histogram (v := n) (l := k)
    (i_lo := i_lo) (A₀ := a) (c₀ := c₀) (π := fun j => tiltedPMF a ν q j) hilo_le hc1a
    (fun j _ => hπ_nn j) hπ_sum hmean hk hΔ_ge (hΔlc.trans hlc0) (hΔlc.trans hlc1)
  have htail : 1 - ((a : ℝ) + 1) * Real.exp (-(45 * L)) ≤ ∑ j ∈ Finset.Icc i_lo a, tiltedPMF a ν q j := by
    have hsub : Finset.Icc i_lo a ⊆ Finset.range (a + 1) := fun j hj => by
      rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    have h1 := Finset.sum_sdiff hsub (f := fun j => tiltedPMF a ν q j)
    have h2 : ∑ j ∈ (Finset.range (a + 1)) \ Finset.Icc i_lo a, tiltedPMF a ν q j
        ≤ ((a : ℝ) + 1) * Real.exp (-(45 * L)) := by
      refine (Finset.sum_le_sum hout).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    linarith only [h1, h2, hπ_sum]
  have hlik := v3ls_loglik (tail := ((a : ℝ) + 1) * Real.exp (-(45 * L))) hk
    (Finset.mem_Icc.mpr ⟨hilo_le, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hc1a⟩)
    (fun j hj => hπ_pos j (Finset.mem_Icc.mp hj).2) (fun j hj => hπ_le j (Finset.mem_Icc.mp hj).2)
    htail hm1 hm3 hm4 hm5 hlcpos hlc0 hlc1 hΔlc
  refine ⟨x, i_lo, m, hν, hx2, hmode, hilo, hm1, hm2, ?_, ?_, ?_, hmom⟩
  · intro j hj hjx
    refine hm3 j hj ?_ ?_
    · rintro rfl; linarith only [hjx, hc0x]
    · rintro rfl; push_cast at hjx; linarith only [hjx, hc0x]
  · intro j hj
    have hL4 : 0 ≤ 6 * L ^ 4 := by positivity
    by_cases h0 : j = c₀
    · subst h0; have := (abs_le.mp hm4).2; rw [hπ_def]; linarith only [this]
    by_cases h1 : j = c₀ + 1
    · subst h1; have := (abs_le.mp hm5).2; rw [hπ_def]; linarith only [this]
    rw [hm3 j hj h0 h1, hπ_def]
    linarith only [hL4, Nat.floor_le (mul_nonneg hk0.le (hπ_nn j))]
  · refine le_trans ?_ hlik
    have hcard : ((Finset.Icc i_lo a).card : ℝ) ≤ 13 * L := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast
      linarith only [hilo, hb.a_hi, hb.H_hi, hx2'.1, hs'.1, hL]
    have hlogk : Real.log k ≤ L := Real.log_le_log hk0 hknR
    have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg hkR
    have hq9 : (6 * L ^ 4) ^ 2 / ((k : ℝ) / (4 * L)) ≤ 1 := by
      rw [div_le_one hlcpos, le_div_iff₀ (by positivity)]
      calc (6 * L ^ 4) ^ 2 * (4 * L) = 144 * L ^ 9 := by ring
        _ ≤ 1000 * L ^ 9 := by gcongr; norm_num
        _ ≤ k := hkL2
    have hq90 : 0 ≤ (6 * L ^ 4) ^ 2 / ((k : ℝ) / (4 * L)) := by positivity
    have h1 : ((Finset.Icc i_lo a).card : ℝ)
        * (2 + (1 / 2) * Real.log k + (6 * L ^ 4) ^ 2 / ((k : ℝ) / (4 * L)))
        ≤ 13 * L * (2 + (1 / 2) * L + 1) := by gcongr
    have h2 : (k : ℝ) * (((a : ℝ) + 1) * Real.exp (-(45 * L))) ≤ 1 := by
      have h3 : (a : ℝ) + 1 ≤ 5 * L ^ 4 := by
        have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL]) (by norm_num)
        nlinarith only [haL, this, hL41]
      calc _ ≤ (k : ℝ) * (5 * L ^ 4 * Real.exp (-(45 * L))) := by gcongr
        _ = 5 * (k * Real.exp (-(45 * L)) * L ^ 4) := by ring
        _ ≤ 5 * (1 / 100) := by gcongr
        _ ≤ 1 := by norm_num
    nlinarith only [h1, h2, hL]

/-! ### Part 7: The logarithmic count -/

/-- Exact Legendre rewriting of the profile count. -/
theorem v3ls_log_count_eq {n k : ℕ} {p x : ℝ} {i_lo : ℕ} {m : ℕ → ℕ}
    (h : V3LSHist n k p x i_lo m) {b : Fin k → ℕ}
    (hB : ∀ i, b i ∈ Finset.Icc i_lo (v3ACut n p))
    (hm : ∀ j ∈ Finset.Icc i_lo (v3ACut n p),
      (Finset.univ.filter (fun i : Fin k => b i = j)).card = m j)
    (hsum : ∑ i : Fin k, b i = n) :
    v3SInt (v3ACut n p) (v3q p) n k + v3q p * (v3LSEdges b : ℝ) - 7 * (v3L n) ^ 2
      ≤ Real.log ((mapsWithProfile b : Finset (Fin n → Fin k)).card : ℝ)
        - Real.log (v3LSStab b : ℝ) := by
  have hν := h.nu_pos
  have hlik := h.lik
  have hs1 := h.sum_one
  have hs2 := h.sum_mul
  set a := v3ACut n p
  set q := v3q p
  set ν := v3SaddleNu a q ((n : ℝ) / k)
  set I := Finset.Icc i_lo a
  have hstab : Real.log (v3LSStab b : ℝ) ≤ ∑ j ∈ I, Real.log ((m j).factorial : ℝ) := by
    rw [← Real.log_prod (fun j _ => by exact_mod_cast Nat.factorial_ne_zero _)]
    refine Real.log_le_log (by exact_mod_cast v3ls_stab_pos b) ?_
    exact_mod_cast v3ls_stab_le I m b hB hm
  have hmaps := v3ls_log_card_maps (n := n) b hsum
  rw [v3ls_sum_profile_eq I m b hB hm (fun j => Real.log (j.factorial : ℝ))] at hmaps
  have hF : (v3LSEdges b : ℝ) = ∑ j ∈ I, (m j : ℝ) * ((j.choose 2 : ℕ) : ℝ) := by
    unfold v3LSEdges; rw [Nat.cast_sum]
    exact v3ls_sum_profile_eq I m b hB hm (fun j => ((j.choose 2 : ℕ) : ℝ))
  have hlogπ : ∀ j ∈ I, (m j : ℝ) * Real.log (v3LSPi n k p j)
      = ((j * m j : ℕ) : ℝ) * Real.log ν - (m j : ℝ) * Real.log (j.factorial : ℝ)
        - q * ((m j : ℝ) * ((j.choose 2 : ℕ) : ℝ)) - (m j : ℝ) * Real.log (tiltedZ a ν q) := by
    intro j hj
    have h1 : v3LSPi n k p j = tiltedWeight ν q j / tiltedZ a ν q := by
      unfold v3LSPi tiltedPMF; exact ite_eq_left (Finset.mem_Icc.mp hj).2
    rw [h1, Real.log_div (tiltedWeight_pos hν q j).ne' (tiltedZ_pos a hν q).ne', log_tiltedWeight hν]
    push_cast; ring
  have hsumπ : ∑ j ∈ I, (m j : ℝ) * Real.log (v3LSPi n k p j)
      = (n : ℝ) * Real.log ν - ∑ j ∈ I, (m j : ℝ) * Real.log (j.factorial : ℝ)
        - q * (v3LSEdges b : ℝ) - (k : ℝ) * Real.log (tiltedZ a ν q) := by
    rw [Finset.sum_congr rfl hlogπ, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
      ← Nat.cast_sum, hs1, hs2, ← hF]
  rw [Finset.sum_sub_distrib, hsumπ] at hlik
  have hS : v3SInt a q n k = Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ)
      + ((k : ℝ) * Real.log (tiltedZ a ν q) - n * Real.log ν) := rfl
  rw [hS, hmaps]
  linarith only [hlik, hstab]

/-- **The rounded large-supply profile exists.** -/
theorem v3ls_exists_profile {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧
    ∀ (n k : ℕ) (p : ℝ), V3LSHyp n p L₀ → |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      ∃ b : Fin k → ℕ, V3LSProfile ε n p k b := by
  set c : ℝ := Real.exp (-100) / 64 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    have : Real.exp (-100) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [hc]; linarith
  obtain ⟨X1, hX1, hband⟩ := v3ls_band (η := 1) one_pos
  obtain ⟨X2, hX2⟩ := v3ls_poly_le_exp 1 20 (c := 1) (ε := 1) one_pos one_pos
  obtain ⟨X3, hX3⟩ := v3ls_poly_le_exp (10 ^ 40) 100 (c := 1 / 2) (ε := 1) (by norm_num) one_pos
  obtain ⟨X4, hX4⟩ := v3ls_poly_le_exp (3 * Real.exp 2) 12 (c := c ^ 2 / 40) (ε := 1) (by positivity) one_pos
  refine ⟨max (max (max X1 X2) (max X3 X4)) (max (max (10 ^ 12) (120 / ε)) (max (Real.exp 1000) (100 / c))),
    ?_, fun n k p hyp hkz => ?_⟩
  · exact le_trans (by norm_num) ((le_max_left (10 ^ 12 : ℝ) (120 / ε)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hbig := hyp.L_ge
  have hL1 : X1 ≤ v3L n := le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hbig
  have hL2 : X2 ≤ v3L n := le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hbig
  have hL3 : X3 ≤ v3L n := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hbig
  have hL4 : X4 ≤ v3L n := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hbig
  have hL12 : (10 ^ 12 : ℝ) ≤ v3L n :=
    le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hbig
  have hLε : 120 / ε ≤ v3L n :=
    le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hbig
  have hLe : Real.exp 1000 ≤ v3L n :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hbig
  have hLc : 100 / c ≤ v3L n :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hbig
  clear hbig
  obtain ⟨hk1, hkn, hsd, -, -⟩ := hband n k p ⟨hL1, hyp.p_lo, hyp.p_hi, hyp.mu_lo⟩ hkz
  have hyp6 : V3LSHyp n p (10 ^ 6) := ⟨le_trans (by norm_num) hL12, hyp.p_lo, hyp.p_hi, hyp.mu_lo⟩
  have hb := hyp6.bounds le_rfl
  obtain ⟨-, hL, hp0, hp1, -, -, hμ0, -⟩ := hyp6.basic le_rfl
  have hμlo := hyp.mu_lo
  have hpL := hyp.p_hi
  have hL0 : 0 < v3L n := by linarith only [hL]
  have hnexp : Real.exp (v3L n) = n := v3ls_exp_L hL0
  have hn20 : (v3L n) ^ 20 ≤ n := by
    have := hX2 _ hL2; rwa [one_mul, one_mul, one_mul, hnexp] at this
  have hsqn : 10 ^ 40 * (v3L n) ^ 100 ≤ Real.sqrt n := by
    have := hX3 _ hL3; rw [one_mul] at this
    rw [v3ls_sqrt_n hL0]; convert this using 2; ring
  have hs10 : |(n : ℝ) / k - v3S0 n p| ≤ 1 / 10 := by
    refine hsd.trans ?_
    rw [div_le_iff₀ hL0]
    linarith only [log_le_div_500 hL, show (0 : ℝ) ≤ v3L n by linarith only [hL0]]
  have hs1 : |(n : ℝ) / k - v3S0 n p| ≤ 1 := hs10.trans (by norm_num)
  obtain ⟨x, i_lo, m, h⟩ := v3ls_exists_histogram hb hk1 hkn hn20 hs1
  have hkL := v3ls_k_large hb hk1 hn20 hs1
  obtain ⟨hT1, hT2, hT3⟩ := v3ls_cap_compare hb hL12 hk1 hs1
  obtain ⟨b, hB, hbm⟩ := v3ls_exists_profile_of_histogram _ m h.sum_one
  have hs' := abs_le.mp hs10
  have hx' := abs_le.mp h.mode_close
  have hxc : |x - v3S0 n p| ≤ 10 := by
    rw [abs_le]; constructor <;> linarith only [hx'.1, hx'.2, hs'.1, hs'.2]
  obtain ⟨-, hq0, hH0, hqH, hxL, -, hxa⟩ := v3ls_mode_size hb hxc
  have ha1 : 1000 ≤ v3ACut n p := hb.a_nat_lo
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkR0 := hkR.ne'
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hkR hknR
  have hnk : (n : ℝ) = k * ((n : ℝ) / k) := by field_simp
  have hTu := v3_top_pmf_upper_le hb (Nat.sub_le (v3ACut n p) 1) le_rfl hk1 (hs1.trans (by norm_num))
  -- histogram value at the cap
  have hiloa : i_lo ≤ v3ACut n p := by
    by_contra hcon
    have h1 := h.sum_one
    rw [Finset.Icc_eq_empty hcon, Finset.sum_empty] at h1; omega
  have hiloa' : i_lo ≤ v3ACut n p - 1 := by
    by_contra hcon
    have h2 : i_lo = v3ACut n p := by omega
    have h1 := h.sum_one; have h3 := h.sum_mul
    rw [h2, Finset.Icc_self, Finset.sum_singleton] at h1 h3
    rw [h1] at h3
    have h3' : (v3ACut n p : ℝ) * k = n := by exact_mod_cast h3
    have h4 : (v3ACut n p : ℝ) = (n : ℝ) / k := by rw [eq_div_iff hkR0]; exact h3'
    linarith only [h4, hs'.2, hb.a_lo, hb.H_lo, hL12,
      show (10 : ℝ) ^ 12 / (401 / 100) ≤ v3L n / (401 / 100) by gcongr,
      show (10 : ℝ) ≤ 10 ^ 12 / (401 / 100) by norm_num]
  have hHL : (10 ^ 11 : ℝ) ≤ v3H p := by
    refine le_trans ?_ hb.H_lo; rw [le_div_iff₀ (by norm_num)]; linarith only [hL12]
  have hπa : v3LSPi n k p (v3ACut n p)
      = v3PiExtrap (v3ACut n p) (v3q p) ((n : ℝ) / k) (v3ACut n p) := by
    unfold v3LSPi v3PiExtrap tiltedPMF; exact ite_eq_left le_rfl
  have hπnn : ∀ j, 0 ≤ v3LSPi n k p j := fun j => tiltedPMF_nonneg _ h.nu_pos _ j
  have hma : m (v3ACut n p) = Nat.floor ((k : ℝ) * v3LSPi n k p (v3ACut n p)) :=
    h.floor _ (Finset.mem_Icc.mpr ⟨hiloa, le_rfl⟩) (by
      linarith only [hb.a_lo, hx'.2, hs'.2, hHL])
  have hma1 : m (v3ACut n p - 1) = Nat.floor ((k : ℝ) * v3LSPi n k p (v3ACut n p - 1)) :=
    h.floor _ (Finset.mem_Icc.mpr ⟨hiloa', Nat.sub_le _ _⟩) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith only [hb.a_lo, hx'.2, hs'.2, hHL])
  have htop : v3LSTop n p b = m (v3ACut n p) := hbm _ (Finset.mem_Icc.mpr ⟨hiloa, le_rfl⟩)
  have hT0 : v3LSMu n p * v3TildeRhoInt n p k
      = (k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / k) (v3ACut n p) := by
    unfold v3TildeRhoInt
    change v3LSMu n p * (_ / v3LSMu n p) = _
    field_simp
  set lam := (k : ℝ) * v3PiExtrap (v3ACut n p) (v3q p) ((n : ℝ) / k) (v3ACut n p) with hlam
  set T₀ := (k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / k) (v3ACut n p) with hT₀
  have hlam0 : 0 ≤ lam := by rw [hlam, ← hπa]; exact mul_nonneg hkR.le (hπnn _)
  have hmtop : (v3LSTop n p b : ℝ) ≤ lam ∧ lam < (v3LSTop n p b : ℝ) + 1 := by
    rw [htop, hma, hπa]
    exact ⟨Nat.floor_le hlam0, Nat.lt_floor_add_one _⟩
  have hsqL : 1 ≤ Real.sqrt (v3L n) := Real.one_le_sqrt.mpr (by linarith only [hL])
  have hden : 0 < (v3L n) ^ 2 * Real.sqrt (v3L n) := by positivity
  have hsqn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hsumn : ∑ i : Fin k, b i = n := by
    have h1 := v3ls_sum_profile_eq _ m b hB hbm (fun j => (j : ℝ))
    have h2 : ∑ j ∈ Finset.Icc i_lo (v3ACut n p), (m j : ℝ) * (j : ℝ) = n := by
      have h3 : ((∑ j ∈ Finset.Icc i_lo (v3ACut n p), j * m j : ℕ) : ℝ) = n := by rw [h.sum_mul]
      rw [← h3, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [h2] at h1; exact_mod_cast h1
  have hblo : ∀ i, x - 10 * v3L n - 1 ≤ (b i : ℝ) := fun i =>
    h.lo_ge.trans (by exact_mod_cast (Finset.mem_Icc.mp (hB i)).1)
  have haL3 : (v3ACut n p : ℝ) + 1 ≤ 3 * (v3L n) ^ 2 := by
    nlinarith only [hb.a_nat_hi, hL]
  have hcardI : ((Finset.Icc i_lo (v3ACut n p)).card : ℝ) ≤ 3 * (v3L n) ^ 2 := by
    refine le_trans ?_ haL3
    rw [Nat.card_Icc]; exact_mod_cast Nat.sub_le _ _
  -- the exponential moment
  have hmom : (∑ i : Fin k, Real.exp (20 * v3q p * |(b i : ℝ) - (n : ℝ) / (k : ℝ)|)) / (k : ℝ) ≤ 7 / 4 := by
    rw [v3ls_sum_profile_eq _ m b hB hbm
      (fun j => Real.exp (20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|)), div_le_iff₀ hkR]
    have hqL : v3q p * v3L n ≤ 401 / 100 := by
      have := hb.q_hi; rwa [le_div_iff₀ hL0] at this
    have hq6 : v3q p ≤ 1 / 10 ^ 5 := by
      refine hb.q_hi.trans ?_; rw [div_le_iff₀ hL0]; linarith only [hL]
    have hterm : ∀ j ∈ Finset.Icc i_lo (v3ACut n p),
        (m j : ℝ) * Real.exp (20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|)
          ≤ 11 / 10 * (k * (v3LSPi n k p j * Real.exp (20 * v3q p * |(j : ℝ) - x|)))
            + 6 * (v3L n) ^ 4 * v3L n := by
      intro j hj
      have hj1 : (i_lo : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hj2 : (j : ℝ) ≤ v3ACut n p := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      have he1 : Real.exp (20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|)
          ≤ 11 / 10 * Real.exp (20 * v3q p * |(j : ℝ) - x|) := by
        have h1 : |(j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ |(j : ℝ) - x| + 2 := by
          refine (abs_sub_le _ x _).trans ?_; linarith only [h.mode_close]
        have h2 : 20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|
            ≤ 1 / 100 + 20 * v3q p * |(j : ℝ) - x| := by
          calc _ ≤ 20 * v3q p * (|(j : ℝ) - x| + 2) := by gcongr
            _ = 40 * v3q p + 20 * v3q p * |(j : ℝ) - x| := by ring
            _ ≤ _ := by linarith only [hq6]
        refine (Real.exp_le_exp.mpr h2).trans ?_
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h3 := exp_le_one_add_add_sq (θ := 1 / 100) (by norm_num) (by norm_num)
        exact h3.trans (by norm_num)
      have he2 : Real.exp (20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|) ≤ v3L n := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hLe
        have h1 : |(j : ℝ) - (n : ℝ) / (k : ℝ)| ≤ 12 * v3L n := by
          rw [abs_le]
          constructor <;> linarith only [hj1, hj2, h.lo_ge, hx'.1, hx'.2, hs'.1, hs'.2, hb.a_hi, hb.H_hi, hL]
        calc _ ≤ 20 * v3q p * (12 * v3L n) := by gcongr
          _ = 240 * (v3q p * v3L n) := by ring
          _ ≤ 1000 := by linarith only [hqL]
      calc _ ≤ (k * v3LSPi n k p j + 6 * (v3L n) ^ 4)
              * Real.exp (20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|) :=
            mul_le_mul_of_nonneg_right (h.cell j hj) (Real.exp_pos _).le
        _ = k * v3LSPi n k p j * Real.exp (20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|)
            + 6 * (v3L n) ^ 4 * Real.exp (20 * v3q p * |(j : ℝ) - (n : ℝ) / (k : ℝ)|) := by ring
        _ ≤ k * v3LSPi n k p j * (11 / 10 * Real.exp (20 * v3q p * |(j : ℝ) - x|))
            + 6 * (v3L n) ^ 4 * v3L n := by
          have := hπnn j
          gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hsub : ∑ j ∈ Finset.Icc i_lo (v3ACut n p),
        v3LSPi n k p j * Real.exp (20 * v3q p * |(j : ℝ) - x|) ≤ 3 / 2 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
        (fun j _ _ => mul_nonneg (hπnn j) (Real.exp_pos _).le)) h.mom
      rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    have h1 : ((Finset.Icc i_lo (v3ACut n p)).card : ℝ) * (6 * (v3L n) ^ 4 * v3L n) ≤ k / 100 := by
      calc _ ≤ 3 * (v3L n) ^ 2 * (6 * (v3L n) ^ 4 * v3L n) := by gcongr
        _ = 18 * (v3L n) ^ 7 := by ring
        _ ≤ (v3L n) ^ 17 / 100 := by
          have h2 : (1800 : ℝ) ≤ (v3L n) ^ 10 :=
            le_trans (by linarith only [hL]) (le_self_pow₀ (by linarith only [hL]) (by norm_num : 10 ≠ 0))
          have h3 : (v3L n) ^ 17 = (v3L n) ^ 10 * (v3L n) ^ 7 := by ring
          rw [h3]; nlinarith only [h2, pow_pos hL0 7]
        _ ≤ k / 100 := by gcongr
    have h2 : (k : ℝ) * ∑ j ∈ Finset.Icc i_lo (v3ACut n p),
        v3LSPi n k p j * Real.exp (20 * v3q p * |(j : ℝ) - x|) ≤ k * (3 / 2) := by gcongr
    linarith only [h1, h2, hkR]
  -- number of monochromatic pairs
  have hedges : |(v3LSEdges b : ℝ) - (n : ℝ) * v3S0 n p / 2| ≤ n := by
    set s := (n : ℝ) / k with hsdef
    set V := ∑ i : Fin k, ((b i : ℝ) - s) ^ 2 with hV
    have hsumR : ∑ i : Fin k, (b i : ℝ) = n := by exact_mod_cast hsumn
    have hF : (v3LSEdges b : ℝ) = (V + n * s - n) / 2 := by
      unfold v3LSEdges
      have h1 : V = ∑ i : Fin k, (b i : ℝ) ^ 2 - n * s := by
        rw [hV]
        have : ∀ i : Fin k, ((b i : ℝ) - s) ^ 2 = (b i : ℝ) ^ 2 - 2 * s * b i + s ^ 2 := fun i => by ring
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hsumR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linear_combination (-s) * hnk
      have h2 : ((∑ i : Fin k, (b i).choose 2 : ℕ) : ℝ) = (∑ i : Fin k, (b i : ℝ) ^ 2 - n) / 2 := by
        rw [Nat.cast_sum, ← hsumR, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [choose_two_cast]; ring
      rw [h2, h1]; ring
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hVu : V ≤ k * (v3H p) ^ 2 / 100 := by
      have h1 : ∀ i : Fin k, ((b i : ℝ) - s) ^ 2
          ≤ (v3H p) ^ 2 / 200 * Real.exp (20 * v3q p * |(b i : ℝ) - s|) := by
        intro i
        have h2 := Real.quadratic_le_exp_of_nonneg
          (by positivity : 0 ≤ 20 * v3q p * |(b i : ℝ) - s|)
        have h3 : ((b i : ℝ) - s) ^ 2
            = (v3H p) ^ 2 / 200 * ((20 * v3q p * |(b i : ℝ) - s|) ^ 2 / 2) := by
          rw [mul_pow, mul_pow, sq_abs, hqH]; field_simp; ring
        rw [h3]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 20 * v3q p * |(b i : ℝ) - s| := by positivity
        linarith only [h2, this]
      rw [div_le_iff₀ hkR] at hmom
      calc V ≤ ∑ i : Fin k, (v3H p) ^ 2 / 200 * Real.exp (20 * v3q p * |(b i : ℝ) - s|) :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = (v3H p) ^ 2 / 200 * ∑ i : Fin k, Real.exp (20 * v3q p * |(b i : ℝ) - s|) := by
            rw [Finset.mul_sum]
        _ ≤ (v3H p) ^ 2 / 200 * (7 / 4 * k) := by gcongr
        _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (v3H p)) hkR.le]
    have hVn : V ≤ n / 20 := by
      have h1 : (v3H p) ^ 2 ≤ 5 * s := by
        have h2 : (v3H p) ^ 2 ≤ (v3L n) ^ 2 := pow_le_pow_left₀ hH0.le hb.H_hi 2
        nlinarith only [h2, hb.s0_range_lo, hs'.1, hL]
      calc V ≤ k * (v3H p) ^ 2 / 100 := hVu
        _ ≤ k * (5 * s) / 100 := by gcongr
        _ = n / 20 := by rw [hnk]; ring
    have hns : |(n : ℝ) * (s - v3S0 n p)| ≤ n * (1 / 10) := by
      rw [abs_mul, abs_of_pos hn0]; gcongr
    have hns' := abs_le.mp hns
    rw [hF, abs_le]
    constructor <;> linarith only [hV0, hVn, hns'.1, hns'.2, hn0]
  refine ⟨b, ⟨hsumn, fun i => (Finset.mem_Icc.mp (hB i)).2, fun i => ?_, ?_, ?_, ?_, ?_, hmom, hedges, ?_⟩⟩
  · linarith only [hblo i, hx'.1, hs'.1, hL]
  · rw [hT0, abs_le]
    constructor <;> linarith only [hmtop.1, hmtop.2, hT1, hT2]
  · refine hmtop.1.trans (hTu.trans ?_)
    gcongr <;> norm_num
  · rw [hbm _ (Finset.mem_Icc.mpr ⟨hiloa', Nat.sub_le _ _⟩), hma1]
    refine (Nat.floor_le (mul_nonneg hkR.le (hπnn _))).trans ?_
    have h1 : v3LSPi n k p (v3ACut n p - 1) ≤ 30 * v3LSPi n k p (v3ACut n p) :=
      v3ls_pmf_second hb h.nu_pos hxc h.mode_eq
    calc _ ≤ (k : ℝ) * (30 * v3LSPi n k p (v3ACut n p)) := by gcongr
      _ = 30 * lam := by rw [hπa, hlam]; ring
      _ ≤ 30 * (10 ^ 9 * Real.sqrt n / ((v3L n) ^ 2 * Real.sqrt (v3L n))) := by gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ hden]
        have h2 : 30 * 10 ^ 9 ≤ v3L n * ((v3L n) ^ 2 * Real.sqrt (v3L n)) := by
          have h3 : v3L n * ((v3L n) ^ 2 * 1) ≤ v3L n * ((v3L n) ^ 2 * Real.sqrt (v3L n)) := by gcongr
          refine le_trans ?_ h3
          nlinarith only [hL12, sq_nonneg (v3L n)]
        calc _ = Real.sqrt n * (30 * 10 ^ 9) := by ring
          _ ≤ Real.sqrt n * (v3L n * ((v3L n) ^ 2 * Real.sqrt (v3L n))) := by gcongr
          _ = _ := by ring
  · -- classes well above `s₀`
    have hcH : 100 ≤ c * v3H p * 5 := by
      rw [div_le_iff₀ hc0] at hLc
      have : v3L n ≤ 401 / 100 * v3H p := by
        have := hb.H_lo; rw [div_le_iff₀ (by norm_num)] at this; linarith only [this]
      nlinarith only [hLc, this, hc0]
    set J := (Finset.Icc i_lo (v3ACut n p)).filter
      (fun j : ℕ => v3S0 n p + c * v3H p ≤ (j : ℝ)) with hJ
    have hcard : (Finset.univ.filter (fun i : Fin k => v3S0 n p + c * v3H p ≤ (b i : ℝ))).card
        = ∑ j ∈ J, m j := by
      rw [Finset.card_eq_sum_card_fiberwise (f := b) (t := J)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hJ, Finset.mem_filter] at hj
        rw [← hbm j hj.1, Finset.filter_filter]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hj.2, h⟩⟩
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hB i, hi⟩)
    rw [hcard, Nat.cast_sum]
    have hcell : ∀ j ∈ J, (m j : ℝ) ≤ n * (Real.exp (-(c ^ 2 / 40 * v3L n)) * Real.exp 2) := by
      intro j hj
      rw [hJ, Finset.mem_filter] at hj
      have hjx : x + c * v3H p / 2 ≤ (j : ℝ) := by
        linarith only [hj.2, hcH, hx'.2, hs'.2]
      rw [h.floor j hj.1 (by linarith only [hjx, hcH])]
      refine (Nat.floor_le (mul_nonneg hkR.le (hπnn _))).trans ?_
      have h1 := v3ls_pmf_right hb h.nu_pos hxc h.mode_eq (T := c * v3H p / 2) (by positivity)
        (by nlinarith only [hb.H_hi, hc1, hH0, hc0]) hjx
      have h2 : v3LSPi n k p j ≤ Real.exp (-(c ^ 2 / 40 * v3L n)) * Real.exp 2 := by
        refine h1.trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h3 : (c * v3H p / 2) ^ 2 / (2 * v3H p) = c ^ 2 / 8 * v3H p := by field_simp; ring
        have h4 : v3L n ≤ 5 * v3H p := by
          have := hb.H_lo; rw [div_le_iff₀ (by norm_num)] at this; linarith only [this, hH0]
        rw [h3]
        nlinarith only [h4, sq_nonneg c, mul_le_mul_of_nonneg_left h4 (sq_nonneg c)]
      exact mul_le_mul hknR h2 (hπnn j) hn0.le
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hJc : (J.card : ℝ) ≤ 3 * (v3L n) ^ 2 := by
      refine le_trans ?_ hcardI
      exact_mod_cast Finset.card_filter_le _ _
    have h5 := hX4 _ hL4
    rw [one_mul] at h5
    rw [le_div_iff₀ (by positivity)]
    calc (J.card : ℝ) * (n * (Real.exp (-(c ^ 2 / 40 * v3L n)) * Real.exp 2)) * (v3L n) ^ 10
        ≤ 3 * (v3L n) ^ 2 * (n * (Real.exp (-(c ^ 2 / 40 * v3L n)) * Real.exp 2)) * (v3L n) ^ 10 := by
          gcongr
      _ = n * (3 * Real.exp 2 * (v3L n) ^ 12) * Real.exp (-(c ^ 2 / 40 * v3L n)) := by ring
      _ ≤ n * Real.exp (c ^ 2 / 40 * v3L n) * Real.exp (-(c ^ 2 / 40 * v3L n)) := by gcongr
      _ = n := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · -- the logarithmic count
    intro M hM
    have h1 := v3ls_log_count_eq h hB hbm hsumn
    have hn6 : 10 ^ 6 * (v3L n) ^ 6 ≤ n := by
      refine le_trans ?_ hn20
      have h2 : (10 ^ 6 : ℝ) ≤ (v3L n) ^ 14 :=
        hL.trans (le_self_pow₀ (by linarith only [hL]) (by norm_num : 14 ≠ 0))
      calc _ ≤ (v3L n) ^ 14 * (v3L n) ^ 6 := by gcongr
        _ = _ := by ring
    have h2 := v3ls_fixedM_lower hb hp0 hp1 hpL hn6 hM hedges
    have hT₀0 : 0 ≤ T₀ := hlam0.trans hT1
    have hρ : v3TildeRhoInt n p k = T₀ / v3LSMu n p := by rw [← hT0]; field_simp
    have hT₀u : T₀ ≤ 10 ^ 10 * Real.sqrt n := by
      have h3 : lam ≤ 10 ^ 9 * Real.sqrt n := by
        refine hTu.trans (div_le_self (by positivity) ?_)
        nlinarith only [hsqL, hL, sq_nonneg (v3L n)]
      have h4 : 1 ≤ Real.sqrt (n : ℝ) := by
        refine le_trans ?_ hsqn
        have : (1 : ℝ) ≤ (v3L n) ^ 100 := one_le_pow₀ (by linarith only [hL])
        linarith only [this]
      linarith only [h3, h4, hT2]
    -- `T₀³ / μ²` is negligible
    have hsqn2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
    have hsqnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hμlo' : (n : ℝ) ≤ v3LSMu n p * (v3L n) ^ 50 := by
      have := hμlo.le; rwa [div_le_iff₀ (by positivity)] at this
    have hcub : T₀ ^ 3 ≤ 1 / 4 * v3LSMu n p ^ 2 := by
      have h3 : T₀ ^ 3 * (v3L n) ^ 100 ≤ 1 / 4 * v3LSMu n p ^ 2 * (v3L n) ^ 100 := by
        calc T₀ ^ 3 * (v3L n) ^ 100 ≤ (10 ^ 10 * Real.sqrt n) ^ 3 * (v3L n) ^ 100 := by gcongr
          _ = 10 ^ 30 * (v3L n) ^ 100 * Real.sqrt n ^ 3 := by ring
          _ ≤ (1 / 4 * Real.sqrt n) * Real.sqrt n ^ 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ (v3L n) ^ 100 := by positivity
            linarith only [hsqn, this]
          _ = 1 / 4 * (Real.sqrt n ^ 2) ^ 2 := by ring
          _ = 1 / 4 * (n : ℝ) ^ 2 := by rw [hsqn2]
          _ ≤ 1 / 4 * (v3LSMu n p * (v3L n) ^ 50) ^ 2 := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hρ12 : T₀ / v3LSMu n p ≤ 1 / 2 := by
      rw [div_le_iff₀ hμ0]
      have h4 : T₀ * (v3L n) ^ 50 ≤ 1 / 2 * v3LSMu n p * (v3L n) ^ 50 := by
        have h5 : (v3L n) ^ 50 ≤ (v3L n) ^ 100 := pow_le_pow_right₀ (by linarith only [hL]) (by norm_num)
        calc T₀ * (v3L n) ^ 50 ≤ 10 ^ 10 * Real.sqrt n * (v3L n) ^ 100 := by gcongr
          _ = (10 ^ 10 * (v3L n) ^ 100) * Real.sqrt n := by ring
          _ ≤ (1 / 2 * Real.sqrt n) * Real.sqrt n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ (v3L n) ^ 100 := by positivity
            linarith only [hsqn, this]
          _ = 1 / 2 * n := by rw [mul_assoc, ← sq, hsqn2]
          _ ≤ 1 / 2 * (v3LSMu n p * (v3L n) ^ 50) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right h4 (by positivity)
    have hlog := v3ls_log_one_add_cubic (div_nonneg hT₀0 hμ0.le) hρ12
    have hμlog : v3LSMu n p * Real.log (1 + T₀ / v3LSMu n p)
        ≤ T₀ - T₀ ^ 2 / (2 * v3LSMu n p) + 1 := by
      refine (mul_le_mul_of_nonneg_left hlog hμ0.le).trans ?_
      have h5 : v3LSMu n p * (T₀ / v3LSMu n p - (T₀ / v3LSMu n p) ^ 2 / 2 + 2 * (T₀ / v3LSMu n p) ^ 3)
          = T₀ - T₀ ^ 2 / (2 * v3LSMu n p) + 2 * (T₀ ^ 3 / v3LSMu n p ^ 2) := by field_simp
      have h6 : T₀ ^ 3 / v3LSMu n p ^ 2 ≤ 1 / 4 := by rwa [div_le_iff₀ (by positivity)]
      rw [h5]; linarith only [h6]
    have hsq : (v3LSTop n p b : ℝ) ^ 2 / (2 * v3LSMu n p) ≤ T₀ ^ 2 / (2 * v3LSMu n p) := by
      have : (v3LSTop n p b : ℝ) ≤ T₀ := hmtop.1.trans hT1
      gcongr
    have hpot : v3TiltedPot n p k = v3SInt (v3ACut n p - 1) (v3q p) n k - v3J0 n p
        + v3LSMu n p * Real.log (1 + T₀ / v3LSMu n p) := by rw [← hρ]; rfl
    have hD : 30 * (v3L n) ^ 2 ≤ ε * v3D n p := by
      rw [div_le_iff₀ hε] at hLε
      calc 30 * (v3L n) ^ 2 = 120 * ((v3L n) ^ 2 / 4) := by ring
        _ ≤ v3L n * ε * ((v3L n) ^ 2 / 4) := by gcongr
        _ = ε * ((v3L n) ^ 3 / 4) := by ring
        _ ≤ _ := by gcongr; exact hb.D_lo
    rw [hpot]
    have hL2 : 2 ≤ (v3L n) ^ 2 := by nlinarith only [hL]
    linarith only [h1, h2, hT3, hT2, hμlog, hsq, hD, hL2]

end ChiGnpE2E
