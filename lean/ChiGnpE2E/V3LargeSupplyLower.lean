module

public import ChiGnpE2E.V3LargeSupplyPlanted

/-!
# Large-Supply Regime: the Lower Colouring Test

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Paper 13 v3, Section 11.4 (`139B` §13.2, eq. (20)): for a fixed typical edge count `M` and `k` near
the shared centre `v3ZCenter n p`, the probability that `χ ≤ k`, the normalised count of
independent `a`-sets is at most `z`, and there is no independent `(a+1)`-set, is at most
`exp (v3TiltedPot n p k + z · √μ ρ̃(k) + ε D)`.

The proof is a first-moment bound for all `a`-capped partitions weighted by
`exp (-t (I_a - μ))` at `t = ρ̃(k)`, using the planted Laplace upper bound and an exact
generating function with the `(a-1)`-capped saddle.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-- `(1 + t) e^{-t} + t - 1 ≤ log (1 + t) + t³ / 2` for `t ≥ 0`. -/
theorem v3ls_lower_scalar {t : ℝ} (ht : 0 ≤ t) :
    t * Real.exp (-t) + (t - (1 - Real.exp (-t))) ≤ Real.log (1 + t) + t ^ 3 / 2 := by
  have h1 := le_log_one_add_quad ht
  have h2 := exp_neg_le_one_sub_add_sq_div_two ht
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + t by linarith)
  nlinarith only [h1, h3]

/-- Monotonicity of `gnmExp`. -/
theorem v3ls_gnmExp_mono {n M : ℕ} {f g : SimpleGraph (Fin n) → ℝ} (h : ∀ G, f G ≤ g G) :
    gnmExp n M f ≤ gnmExp n M g := by
  unfold gnmExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => h G) (Nat.cast_nonneg _)

/-- Linearity of `gnmExp` over a finite sum with a common factor. -/
theorem v3ls_gnmExp_sum_mul {n M : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SimpleGraph (Fin n) → ℝ) (c : ℝ) :
    gnmExp n M (fun G => (∑ i ∈ s, f i G) * c) = (∑ i ∈ s, gnmExp n M (f i)) * c := by
  unfold gnmExp
  rw [← Finset.sum_mul, Finset.sum_comm, ← Finset.sum_div]
  ring

/-- Number of classes of size `a` of a map. -/
noncomputable def v3LSClasses {n k : ℕ} (σ : Fin n → Fin k) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin k => (colorClassFinset σ c).card = a)).card

/-- **Weighted generating function with the `(a-1)`-capped saddle.** -/
theorem v3ls_lower_gf {n k A : ℕ} {p t : ℝ} (hp1 : p < 1) (hA : 1 ≤ A) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hsA : (n : ℝ) / (k : ℝ) < (A : ℝ)) :
    (∑ σ ∈ boundedColorings n k (A + 1), Real.exp (-t * (v3LSClasses σ (A + 1) : ℝ))
        * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) / (k.factorial : ℝ)
      ≤ Real.exp (v3SInt A (v3q p) n k
          + (k : ℝ) * v3PiExtrap A (v3q p) ((n : ℝ) / (k : ℝ)) (A + 1) * Real.exp (-t)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hν : 0 < v3SaddleNu A (v3q p) ((n : ℝ) / (k : ℝ)) :=
    (v3SaddleNu_spec hA (v3q p) (div_pos hn_pos hk_pos) hsA).1
  set ν := v3SaddleNu A (v3q p) ((n : ℝ) / (k : ℝ)) with hνdef
  have hZ : 0 < tiltedZ A ν (v3q p) := tiltedZ_pos A hν (v3q p)
  have hZ1 : 0 < tiltedZ (A + 1) ν (v3q p) := tiltedZ_pos (A + 1) hν (v3q p)
  set Z := tiltedZ A ν (v3q p)
  set Z1 := tiltedZ (A + 1) ν (v3q p)
  set w := tiltedWeight ν (v3q p) (A + 1)
  have hw : 0 < w := tiltedWeight_pos hν _ _
  have hgf := sum_boundedColorings_profile_eq_tilted (n := n) (k := k) (M := A + 1) hp1 hν
    (fun f : Fin k → ℕ => ∏ c : Fin k, if f c = A + 1 then Real.exp (-t) else 1)
  have hpmf : ∀ j ≤ A + 1, tiltedPMF (A + 1) ν (v3q p) j = tiltedWeight ν (v3q p) j / Z1 := fun j hj => by
    unfold tiltedPMF; simp only [hj, ite_true]; rfl
  have hexp : ∀ σ : Fin n → Fin k,
      (∏ c : Fin k, if (colorClassFinset σ c).card = A + 1 then Real.exp (-t) else 1)
        = Real.exp (-t * (v3LSClasses σ (A + 1) : ℝ)) := fun σ => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_natCast_mul]
    unfold v3LSClasses; congr 1; ring
  simp only [hexp] at hgf
  change _ = (n.factorial : ℝ) / ν ^ n * Z1 ^ k * _ at hgf
  rw [hgf]
  have hsum_le : ∑ α ∈ (Finset.univ : Finset (Fin k → Fin (A + 1 + 1))).filter
        (fun α => ∑ c : Fin k, (α c : ℕ) = n),
      (∏ c : Fin k, if (α c : ℕ) = A + 1 then Real.exp (-t) else 1)
        * ∏ c : Fin k, tiltedPMF (A + 1) ν (v3q p) (α c : ℕ)
      ≤ ((Z + w * Real.exp (-t)) / Z1) ^ k := by
    have hnn : ∀ α : Fin k → Fin (A + 1 + 1),
        0 ≤ (∏ c : Fin k, if (α c : ℕ) = A + 1 then Real.exp (-t) else 1)
          * ∏ c : Fin k, tiltedPMF (A + 1) ν (v3q p) (α c : ℕ) := fun α =>
      mul_nonneg (Finset.prod_nonneg fun c _ => by split_ifs <;> positivity)
        (Finset.prod_nonneg fun c _ => tiltedPMF_nonneg _ hν _ _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun α _ _ => hnn α).trans ?_
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (j : Fin (A + 1 + 1)) =>
      (if (j : ℕ) = A + 1 then Real.exp (-t) else 1) * tiltedPMF (A + 1) ν (v3q p) (j : ℕ))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine le_of_eq (congrArg (· ^ k) ?_)
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (if j = A + 1 then Real.exp (-t) else 1) * tiltedPMF (A + 1) ν (v3q p) j) (A + 1 + 1),
      Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range (A + 1),
        (if j = A + 1 then Real.exp (-t) else 1) * tiltedPMF (A + 1) ν (v3q p) j = Z / Z1 := by
      change _ = (∑ j ∈ Finset.range (A + 1), tiltedWeight ν (v3q p) j) / Z1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ A + 1 := (Finset.mem_range.mp hj).ne
      rw [ite_eq_right hne, one_mul]; exact hpmf j (Finset.mem_range.mp hj).le
    rw [h1]
    rw [ite_eq_left rfl, hpmf (A + 1) le_rfl]
    ring
  have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hrhs : Real.exp (v3SInt A (v3q p) n k)
      = (n.factorial : ℝ) / (k.factorial : ℝ) * Z ^ k / ν ^ n := by
    unfold v3SInt v3Legendre
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hfac_n, Real.exp_log hfac_k,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hZ, Real.exp_log hν]
    ring
  have hπ : v3PiExtrap A (v3q p) ((n : ℝ) / (k : ℝ)) (A + 1) = w / Z := rfl
  rw [Real.exp_add, hrhs, hπ]
  have hpow : (1 + w / Z * Real.exp (-t)) ^ k ≤ Real.exp ((k : ℝ) * (w / Z) * Real.exp (-t)) := by
    rw [mul_assoc, Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    linarith [Real.add_one_le_exp (w / Z * Real.exp (-t))]
  have hfact : Z1 ^ k * ((Z + w * Real.exp (-t)) / Z1) ^ k
      = Z ^ k * (1 + w / Z * Real.exp (-t)) ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp
  calc _ ≤ (n.factorial : ℝ) / ν ^ n * Z1 ^ k * ((Z + w * Real.exp (-t)) / Z1) ^ k / (k.factorial : ℝ) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hfac_k.le
    _ = (n.factorial : ℝ) / (k.factorial : ℝ) * Z ^ k / ν ^ n * (1 + w / Z * Real.exp (-t)) ^ k := by
        rw [mul_assoc, hfact]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Elementary size facts: `n ≥ 1000 L²`, `n² / 4 ≤ N ≤ n² / 2`, `√(L p N) ≤ 2 n`. -/
theorem v3ls_size_facts {n : ℕ} {p : ℝ} (hL : (10 ^ 6 : ℝ) ≤ v3L n) (hp : p * v3L n ≤ 4) :
    1000 * (v3L n) ^ 2 ≤ n ∧ (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) ∧ (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2
      ∧ Real.sqrt (v3L n * p * (n.choose 2 : ℝ)) ≤ 2 * n := by
  have hLpos : 0 < v3L n := by linarith
  have h1 : 1000 * (v3L n) ^ 2 ≤ n := by
    have h := Real.pow_div_factorial_le_exp (v3L n) hLpos.le 3
    rw [v3ls_exp_L hLpos] at h
    norm_num [Nat.factorial] at h
    nlinarith only [h, hL, sq_nonneg (v3L n)]
  have hn2 : (2 : ℝ) ≤ n := by nlinarith only [h1, hL]
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have h3 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hch]; nlinarith only [hn2]
  refine ⟨h1, by rw [hch]; nlinarith only [hn2], h3, ?_⟩
  rw [Real.sqrt_le_left (by positivity)]
  have hN : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  nlinarith only [h3, mul_le_mul_of_nonneg_right hp hN]

/-- **Fixed-`M` avoidance probability of an `a`-capped partition** against the binomial weight and
the quadratic correction `J₀`. -/
theorem v3ls_avoid_upper {n M k : ℕ} {p L₀ : ℝ} (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) (h : V3LSHyp n p L₀)
    (hM : V3LSTyp n M p) (hk : 1 ≤ k) (hs : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1)
    (σ : Fin n → Fin k) (hσ : σ ∈ boundedColorings n k (v3ACut n p)) :
    gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ))
      ≤ (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
        * Real.exp (-v3J0 n p + 100 * (v3L n) ^ 2) := by
  have hb := h.bounds hL₀
  obtain ⟨hn1, hL, hp0, hp5, hplo, hphi, -, -⟩ := h.basic hL₀
  obtain ⟨hnL, hN_lo, hN_hi, hsqrt⟩ := v3ls_size_facts hL h.p_hi
  set L := v3L n
  set N : ℝ := (n.choose 2 : ℝ)
  set s0 := v3S0 n p
  have hLpos : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hNpos : 0 < N := by nlinarith only [hN_lo, hnpos]
  have hcard : ∀ c, (colorClassFinset σ c).card ≤ v3ACut n p := (Finset.mem_filter.mp hσ).2
  set F : ℕ := ∑ c : Fin k, (colorClassFinset σ c).card.choose 2
  have hsum : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = n := by
    exact_mod_cast sum_card_colorClassFinset σ
  have hF_eq : (F : ℝ) = ((∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2) - n) / 2 := by
    dsimp only [F]; rw [Nat.cast_sum]; simp_rw [Nat.cast_choose_two]
    rw [← hsum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  have ha : (v3ACut n p : ℝ) ≤ 21 / 10 * L ^ 2 := hb.a_nat_hi
  have hF_hi : (F : ℝ) ≤ 21 / 20 * n * L ^ 2 := by
    have h1 : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 ≤ n * (21 / 10 * L ^ 2) := by
      rw [← hsum, Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      have : ((colorClassFinset σ c).card : ℝ) ≤ v3ACut n p := by exact_mod_cast hcard c
      nlinarith only [this, ha, Nat.cast_nonneg (α := ℝ) (colorClassFinset σ c).card]
    rw [hF_eq]; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hF_lo : (n : ℝ) * (s0 - 3) / 2 ≤ (F : ℝ) - 1 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun c => ((colorClassFinset σ c).card : ℝ))
    rw [hsum, Finset.card_univ, Fintype.card_fin] at hcs
    have h1 : (n : ℝ) * ((n : ℝ) / k) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hkpos]; nlinarith only [hcs]
    have h2 : s0 - 1 ≤ (n : ℝ) / k := by linarith only [(abs_le.mp hs).1]
    have h3 := mul_le_mul_of_nonneg_left h2 hnpos.le
    have h4 : (2 : ℝ) ≤ n := by nlinarith only [hnL, hL]
    rw [hF_eq]; linarith only [h1, h3, h4]
  have hs0lo : L ^ 2 / 3 ≤ s0 := hb.s0_range_lo
  have hs0hi : s0 ≤ 2 * L ^ 2 := hb.s0_range_hi
  have hs03 : 3 ≤ s0 := by nlinarith only [hs0lo, hL]
  have hMdev : |(M : ℝ) - p * N| ≤ 2 * n := hM.trans hsqrt
  set pM : ℝ := (M : ℝ) / N
  have h8n : 2 * (n : ℝ) / N ≤ 8 / n := by
    rw [div_le_div_iff₀ hNpos hnpos]; nlinarith only [hN_lo]
  have hpM : |pM - p| ≤ 8 / n := by
    have h1 : pM - p = ((M : ℝ) - p * N) / N := by dsimp only [pM]; field_simp
    rw [h1, abs_div, abs_of_pos hNpos]
    exact (div_le_div_of_nonneg_right hMdev hNpos.le).trans h8n
  have hn_big : (10 ^ 9 : ℝ) ≤ n := by nlinarith only [hnL, hL]
  have h8n' : 8 / (n : ℝ) ≤ 1 / 10 ^ 5 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
  have hpM_hi : pM ≤ 1 / 10 ^ 4 := by linarith [(abs_le.mp hpM).2]
  have hM2 : 2 * M ≤ n.choose 2 := by
    have h1 : (M : ℝ) = pM * N := by dsimp only [pM]; field_simp
    have h2 : 2 * (M : ℝ) ≤ (n.choose 2 : ℝ) := by
      change _ ≤ N; rw [h1]; nlinarith only [hpM_hi, hNpos]
    exact_mod_cast h2
  have hF4 : 4 * F ≤ n.choose 2 := by
    have h2 : 4 * (F : ℝ) ≤ (n.choose 2 : ℝ) := by
      change _ ≤ N; nlinarith only [hF_hi, hN_lo, hnL, hnpos]
    exact_mod_cast h2
  have hN4 : 4 ≤ n.choose 2 := by
    have : (4 : ℝ) ≤ (n.choose 2 : ℝ) := by
      change _ ≤ N; nlinarith only [hN_lo, hn_big]
    exact_mod_cast this
  have hav := (v3_log_fixedM_avoid_bounds hN4 hF4 hM2).2
  change Real.log _ ≤ -(-Real.log (1 - pM)) * (F : ℝ)
    - (pM / (1 - pM)) * ((F : ℝ) * ((F : ℝ) - 1) / (2 * N)) at hav
  have hprob : gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ))
      = ((n.choose 2 - F).choose M : ℝ) / ((n.choose 2).choose M : ℝ) := by
    rw [← gnmProb_isProperMap (n := n) (m := M) σ]
    exact le_antisymm
      (gnmProb_mono n M fun G hG => (isProperMap_iff_disjoint_monoEdges G σ).mpr hG.symm)
      (gnmProb_mono n M fun G hG => ((isProperMap_iff_disjoint_monoEdges G σ).mp hG).symm)
  have hpos : 0 < ((n.choose 2 - F).choose M : ℝ) / ((n.choose 2).choose M : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have h1p : 0 < 1 - p := by linarith
  have h1pM : 0 < 1 - pM := by linarith
  have hpM0 : 0 ≤ pM := by positivity
  rw [hprob, ← Real.exp_log hpos,
    show (1 - p) ^ F = Real.exp ((F : ℝ) * Real.log (1 - p)) by
      rw [Real.exp_natCast_mul, Real.exp_log h1p], ← Real.exp_add]
  refine Real.exp_le_exp.mpr (hav.trans ?_)
  -- linear term
  have hlin : Real.log (1 - pM) - Real.log (1 - p) ≤ 16 / n := by
    rw [← Real.log_div h1pM.ne' h1p.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos h1pM h1p)
    have h2 : (1 - pM) / (1 - p) - 1 = (p - pM) / (1 - p) := by field_simp; ring
    have h3 : (p - pM) / (1 - p) ≤ 2 * (8 / n) := by
      rw [div_le_iff₀ h1p]
      have : 0 < 8 / (n : ℝ) := by positivity
      nlinarith only [(abs_le.mp hpM).1, this, hp5]
    rw [h2] at h1; linarith only [h1, h3, show 2 * (8 / (n : ℝ)) = 16 / n by ring]
  have hlinF : (F : ℝ) * (Real.log (1 - pM) - Real.log (1 - p)) ≤ 17 * L ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg (α := ℝ) F)
    have h2 : (F : ℝ) * (16 / n) ≤ 21 / 20 * n * L ^ 2 * (16 / n) :=
      mul_le_mul_of_nonneg_right hF_hi (by positivity)
    have h3 : 21 / 20 * (n : ℝ) * L ^ 2 * (16 / n) = 84 / 5 * L ^ 2 := by field_simp; ring
    nlinarith only [h1, h2, h3, sq_nonneg L]
  -- quadratic term
  have hquad : v3J0 n p - (pM / (1 - pM)) * ((F : ℝ) * ((F : ℝ) - 1) / (2 * N)) ≤ 71 * L ^ 2 := by
    set B : ℝ := (n : ℝ) * (s0 - 3) / 2
    have hB0 : 0 ≤ B := by dsimp only [B]; have : 0 ≤ s0 - 3 := by linarith
                           positivity
    have hBF : B ^ 2 ≤ (F : ℝ) * ((F : ℝ) - 1) := by nlinarith only [hF_lo, hB0]
    have h1 : pM * (B ^ 2 / (2 * N)) ≤ (pM / (1 - pM)) * ((F : ℝ) * ((F : ℝ) - 1) / (2 * N)) := by
      refine mul_le_mul ?_ (div_le_div_of_nonneg_right hBF (by positivity)) (by positivity) (by positivity)
      rw [le_div_iff₀ h1pM]; nlinarith only [hpM0]
    set r : ℝ := (n : ℝ) ^ 2 / (8 * N)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hN_lo]
    have hJ : v3J0 n p = r * (p / (1 - p) * s0 ^ 2) := by
      dsimp only [r, v3J0]; field_simp; ring
    have hB2 : pM * (B ^ 2 / (2 * N)) = r * (pM * (s0 - 3) ^ 2) := by
      dsimp only [r, B]; field_simp; ring
    have hodds : p / (1 - p) ≤ p + 2 * p ^ 2 := by
      rw [div_le_iff₀ h1p]; nlinarith only [hp0, hp5, sq_nonneg p, mul_pos hp0 hp0]
    have hp2 : p ^ 2 * L ^ 2 ≤ 16 := by
      have := h.p_hi; have h0 : 0 ≤ p * L := by positivity
      nlinarith only [this, h0]
    have hbr : p / (1 - p) * s0 ^ 2 - pM * (s0 - 3) ^ 2 ≤ 142 * L ^ 2 := by
      have e1 : p / (1 - p) - pM ≤ 2 * p ^ 2 + 8 / n := by linarith only [hodds, (abs_le.mp hpM).1]
      have e2 := mul_le_mul_of_nonneg_right e1 (sq_nonneg s0)
      have e3 : s0 ^ 2 ≤ 4 * L ^ 4 := by nlinarith only [hs0hi, hs03]
      have e4 : (2 * p ^ 2 + 8 / n) * s0 ^ 2 ≤ (2 * p ^ 2 + 8 / n) * (4 * L ^ 4) :=
        mul_le_mul_of_nonneg_left e3 (by positivity)
      have e5 : 8 / (n : ℝ) * (4 * L ^ 4) ≤ L ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]
        nlinarith only [mul_le_mul_of_nonneg_right hnL (sq_nonneg L), sq_nonneg (L ^ 2)]
      have e6 : 2 * p ^ 2 * (4 * L ^ 4) ≤ 128 * L ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hp2 (sq_nonneg L)]
      have e7 : pM * (6 * s0) ≤ 12 * L ^ 2 := by nlinarith only [hpM_hi, hpM0, hs0hi, hs03]
      have e8 : pM * (s0 - 3) ^ 2 = pM * s0 ^ 2 - pM * (6 * s0) + 9 * pM := by ring
      rw [e8]; nlinarith only [e2, e4, e5, e6, e7, hpM0]
    rw [hB2] at h1; rw [hJ]
    have h2 : r * (p / (1 - p) * s0 ^ 2 - pM * (s0 - 3) ^ 2) ≤ 1 / 2 * (142 * L ^ 2) := by
      refine (mul_le_mul_of_nonneg_left hbr hr0).trans ?_
      exact mul_le_mul_of_nonneg_right hr1 (by positivity)
    linarith only [h1, h2, mul_sub r (p / (1 - p) * s0 ^ 2) (pM * (s0 - 3) ^ 2)]
  nlinarith only [hlinF, hquad, sq_nonneg L]

/-- Size of the demand ratio: `0 ≤ ρ̃(k) ≤ L^60 / √n` near the band. -/
theorem v3ls_tildeRho_bounds {n k : ℕ} {p L₀ : ℝ} (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) (h : V3LSHyp n p L₀)
    (hk : 1 ≤ k) (hs : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1) :
    0 ≤ v3TildeRhoInt n p k ∧ v3TildeRhoInt n p k ≤ (v3L n) ^ 60 / Real.sqrt n
      ∧ v3LSMu n p * v3TildeRhoInt n p k
          = (k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p)
      ∧ (n : ℝ) / (k : ℝ) < ((v3ACut n p - 1 : ℕ) : ℝ) := by
  have hb := h.bounds hL₀
  obtain ⟨hn1, hL, hp0, hp5, -, -, hμ, hμn⟩ := h.basic hL₀
  set L := v3L n
  have hLpos : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha := hb.a_nat_lo
  have hsA : (n : ℝ) / (k : ℝ) < ((v3ACut n p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 := hb.a_lo
    have h2 : (100 : ℝ) ≤ v3H p := by
      refine le_trans ?_ hb.H_lo
      rw [le_div_iff₀ (by norm_num)]; change _ ≤ L; linarith
    linarith only [h1, h2, (abs_le.mp hs).2]
  have hν : 0 < v3SaddleNu (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ)) :=
    (v3SaddleNu_spec (by omega) (v3q p) (div_pos hnpos hkpos) hsA).1
  have hπ : 0 ≤ v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p) :=
    div_nonneg (tiltedWeight_pos hν _ _).le (tiltedZ_pos _ hν _).le
  have hdef : v3TildeRhoInt n p k = (k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p)
      ((n : ℝ) / (k : ℝ)) (v3ACut n p) / v3LSMu n p := rfl
  refine ⟨by rw [hdef]; positivity, ?_, by rw [hdef]; field_simp, hsA⟩
  have htop := v3_top_pmf_upper_le hb (A₀ := v3ACut n p - 1) le_rfl (Nat.sub_le _ _) hk
    (hs.trans (by norm_num))
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsqL : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr (by linarith)
  have htop2 : (k : ℝ) * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p)
      ≤ 10 ^ 9 * Real.sqrt (n : ℝ) := by
    refine htop.trans (div_le_self (by positivity) ?_)
    change 1 ≤ L ^ 2 * Real.sqrt L
    nlinarith only [hsqL, hL]
  have hμlo : (n : ℝ) / L ^ 50 ≤ v3LSMu n p := h.mu_lo.le
  rw [hdef, div_le_div_iff₀ hμ hsq]
  have hL10 : (10 ^ 9 : ℝ) ≤ L ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) hL 10
    refine le_trans (by norm_num) this
  calc _ ≤ 10 ^ 9 * Real.sqrt (n : ℝ) * Real.sqrt n := mul_le_mul_of_nonneg_right htop2 hsq.le
    _ = 10 ^ 9 * n := by rw [mul_assoc, Real.mul_self_sqrt hnpos.le]
    _ ≤ L ^ 10 * n := mul_le_mul_of_nonneg_right hL10 hnpos.le
    _ = L ^ 60 * (n / L ^ 50) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hμlo (by positivity)

/-- The family of top classes of a map. -/
noncomputable def v3LSTopFamily {n k : ℕ} (σ : Fin n → Fin k) (a : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter (fun c : Fin k => (colorClassFinset σ c).card = a)).image (colorClassFinset σ)

theorem card_v3LSTopFamily {n k a : ℕ} (ha : 1 ≤ a) (σ : Fin n → Fin k) :
    (v3LSTopFamily σ a).card = v3LSClasses σ a := by
  unfold v3LSTopFamily v3LSClasses
  refine Finset.card_image_of_injOn ?_
  intro c hc c' _ hcc
  have hc1 : (colorClassFinset σ c).card = a := (Finset.mem_filter.mp hc).2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (colorClassFinset σ c).card)
  have hv' : v ∈ colorClassFinset σ c' := by rw [← show colorClassFinset σ c = _ from hcc]; exact hv
  simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
  exact hv.symm.trans hv'

/-- **Lower colouring test (`139B` eq. (20)).** -/
theorem v3ls_lower_test {ε : ℝ} (hε : 0 < ε) : ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧
    ∀ (n M k : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 → ∀ z : ℝ,
      gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ v3LSV n p G ≤ z
          ∧ indepSetCount G (v3ACut n p + 1) = 0)
        ≤ Real.exp (v3TiltedPot n p k + z * v3LSRoot n p k + ε * v3D n p) := by
  obtain ⟨L₁, hL₁, hA1⟩ := v3ls_laplace_upper (ε := 1) one_pos
  obtain ⟨L₂, hL₂⟩ := v3ls_poly_le_exp 1 180 (c := 1 / 2) (ε := 1) (by norm_num) one_pos
  refine ⟨max (max L₁ L₂) (500 / ε), hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro n M k p h hM hkz z
  have h1 : V3LSHyp n p L₁ := h.mono ((le_max_left _ _).trans (le_max_left _ _))
  have hb := h1.bounds hL₁
  obtain ⟨hn1, hL, hp0, hp5, -, -, hμ, hμn⟩ := h1.basic hL₁
  obtain ⟨-, -, -, -, -, hspec⟩ := v3ZCenter_spec_large_supply hb hp0 h.p_hi h.mu_lo
  obtain ⟨hk_lo, hk_hi, hs_sharp⟩ := hspec k hkz
  have hk1 : 1 ≤ k := by have := (v3Band_basic hb).1; omega
  have hLL₂ : L₂ ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans h.L_ge
  have hLε : 500 / ε ≤ v3L n := (le_max_right _ _).trans h.L_ge
  obtain ⟨hnL, hN_lo, hN_hi, -⟩ := v3ls_size_facts hL h.p_hi
  have hs0lo : (v3L n) ^ 2 / 3 ≤ v3S0 n p := hb.s0_range_lo
  have hD : (v3L n) ^ 3 / 4 ≤ v3D n p := hb.D_lo
  have ha_hi := hb.a_nat_hi
  have ha_lo := hb.a_nat_lo
  set L := v3L n
  have hLpos : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hs : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ 1 := by
    refine hs_sharp.trans ?_
    rw [div_le_one hLpos]; linarith only [log_le_div_500 hL, hLpos]
  have hkn : k ≤ n := by
    have h2 : 1 ≤ (n : ℝ) / k := by nlinarith only [(abs_le.mp hs).1, hs0lo, hL]
    rw [one_le_div hkpos] at h2; exact_mod_cast h2
  obtain ⟨ht0, ht_hi, hμt, hsA⟩ := v3ls_tildeRho_bounds hL₁ h1 hk1 hs
  set a := v3ACut n p with ha_def
  set t := v3TildeRhoInt n p k
  set μ := v3LSMu n p
  have haA : a - 1 + 1 = a := by omega
  set B := boundedColorings n k a
  set C : ℝ := Real.exp (t * μ + z * v3LSRoot n p k) / (k.factorial : ℝ)
  have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hC : 0 < C := by positivity
  let f : (Fin n → Fin k) → SimpleGraph (Fin n) → ℝ := fun σ G =>
    if Disjoint G.edgeFinset (monoEdges σ) then Real.exp (-t * (indepSetCount G a : ℝ)) else 0
  -- Step 1: weighted Markov.
  have hmarkov : gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ v3LSV n p G ≤ z
        ∧ indepSetCount G (a + 1) = 0) ≤ (∑ σ ∈ B, gnmExp n M (f σ)) * C := by
    rw [gnmProb_eq_exp_indicator, ← v3ls_gnmExp_sum_mul]
    refine v3ls_gnmExp_mono fun G => ?_
    have hfnn : ∀ σ ∈ B, 0 ≤ f σ G := fun σ _ => by dsimp only [f]; split_ifs <;> positivity
    split_ifs with hE
    · obtain ⟨hχ, hV, hind⟩ := hE
      have hcount := factorial_le_truncatedColoringCount_of_no_large_indep hkn (by omega : 1 ≤ a)
        ((chromaticNumber_le_iff_colorable_bridge G).mp hχ) hind
      have hsum : ∑ σ ∈ B, f σ G
          = (truncatedColoringCount G k a : ℝ) * Real.exp (-t * (indepSetCount G a : ℝ)) := by
        unfold truncatedColoringCount
        rw [coloringSubsetCount_eq_sum_indicator, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hiff : isProperMap G σ ↔ Disjoint G.edgeFinset (monoEdges σ) := by
          rw [isProperMap_iff_disjoint_monoEdges, disjoint_comm]
        dsimp only [f]
        by_cases hd : Disjoint G.edgeFinset (monoEdges σ)
        · rw [ite_eq_left hd, ite_eq_left (hiff.mpr hd), one_mul]
        · rw [ite_eq_right hd, ite_eq_right (fun h' => hd (hiff.mp h')), zero_mul]
      have hV' : (indepSetCount G a : ℝ) - μ ≤ z * Real.sqrt μ := by
        have h2 : ((indepSetCount G a : ℝ) - μ) / Real.sqrt μ ≤ z := hV
        rwa [div_le_iff₀ (Real.sqrt_pos.mpr hμ)] at h2
      have hexp1 : 1 ≤ Real.exp (-t * (indepSetCount G a : ℝ)) * Real.exp (t * μ + z * v3LSRoot n p k) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have h3 : z * v3LSRoot n p k = t * (z * Real.sqrt μ) := by
          change z * (Real.sqrt μ * t) = _; ring
        rw [h3]; nlinarith only [mul_le_mul_of_nonneg_left hV' ht0]
      rw [hsum]
      have hc1 : (1 : ℝ) ≤ (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ) := by
        rw [one_le_div hfac_k]; exact_mod_cast hcount
      calc (1 : ℝ) ≤ (truncatedColoringCount G k a : ℝ) / (k.factorial : ℝ)
            * (Real.exp (-t * (indepSetCount G a : ℝ)) * Real.exp (t * μ + z * v3LSRoot n p k)) := by
              nlinarith only [hc1, hexp1]
        _ = _ := by dsimp only [C]; ring
    · exact mul_nonneg (Finset.sum_nonneg hfnn) hC.le
  -- Step 2: planted Laplace bound and avoidance for each partition.
  have hσ : ∀ σ ∈ B, gnmExp n M (f σ)
      ≤ Real.exp (1 - v3J0 n p + 100 * L ^ 2 - μ * (1 - Real.exp (-t)))
        * (Real.exp (-t * (v3LSClasses σ a : ℝ))
          * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) := by
    intro σ hσB
    have hcard : ∀ c, (colorClassFinset σ c).card ≤ a := (Finset.mem_filter.mp hσB).2
    have hF : ((monoEdges σ).card : ℝ) ≤ (n : ℝ) * L ^ 3 := by
      have h2 : ((monoEdges σ).card : ℝ) ≤ ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) * (a : ℝ) := by
        rw [card_monoEdges, Nat.cast_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Nat.cast_choose_two]
        have h3 : ((colorClassFinset σ c).card : ℝ) ≤ a := by exact_mod_cast hcard c
        nlinarith only [h3, Nat.cast_nonneg (α := ℝ) (colorClassFinset σ c).card]
      have h4 : ∑ c : Fin k, ((colorClassFinset σ c).card : ℝ) = n := by
        exact_mod_cast sum_card_colorClassFinset σ
      rw [← Finset.sum_mul, h4] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (ha_hi.trans ?_) hnpos.le)
      nlinarith only [hL, sq_nonneg L]
    have hHc : ((v3LSTopFamily σ a).card : ℝ) ≤ n := by
      rw [card_v3LSTopFamily (by omega : 1 ≤ a)]
      have h2 : v3LSClasses σ a ≤ k := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast h2.trans hkn
    have hlap := hA1 n M p h1 hM (monoEdges σ) (monoEdges_subset_edgePairs σ) hF
      (v3LSTopFamily σ a) (fun W hW => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hc).2⟩)
      (fun W hW => by
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hW
        exact Finset.subset_biUnion_of_mem (fun c => indepEdges (colorClassFinset σ c))
          (Finset.mem_univ c)) hHc t ht0 ht_hi
    refine hlap.trans ?_
    unfold v3LSPlant
    rw [card_v3LSTopFamily (by omega : 1 ≤ a)]
    have hav := v3ls_avoid_upper hL₁ h1 hM hk1 hs σ hσB
    calc _ ≤ Real.exp 1 * ((1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)
              * Real.exp (-v3J0 n p + 100 * L ^ 2)
            * Real.exp (-t * (v3LSClasses σ a : ℝ) - μ * (1 - Real.exp (-t)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hav (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = _ := by
          have e1 : Real.exp (1 - v3J0 n p + 100 * L ^ 2 - μ * (1 - Real.exp (-t)))
              = Real.exp 1 * Real.exp (-v3J0 n p + 100 * L ^ 2)
                * Real.exp (-(μ * (1 - Real.exp (-t)))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have e2 : Real.exp (-t * (v3LSClasses σ a : ℝ) - μ * (1 - Real.exp (-t)))
              = Real.exp (-t * (v3LSClasses σ a : ℝ)) * Real.exp (-(μ * (1 - Real.exp (-t)))) := by
            rw [← Real.exp_add]; congr 1
          rw [e1, e2]; ring
  -- Step 3: generating function.
  have hgf := v3ls_lower_gf (t := t) (show p < 1 by linarith) (show 1 ≤ a - 1 by omega) hk1 hn1 hsA
  rw [haA] at hgf
  have hsumB : (∑ σ ∈ B, gnmExp n M (f σ)) * C
      ≤ Real.exp (1 - v3J0 n p + 100 * L ^ 2 - μ * (1 - Real.exp (-t)))
        * Real.exp (t * μ + z * v3LSRoot n p k)
        * Real.exp (v3SInt (a - 1) (v3q p) n k + μ * t * Real.exp (-t)) := by
    rw [hμt]
    calc _ ≤ (Real.exp (1 - v3J0 n p + 100 * L ^ 2 - μ * (1 - Real.exp (-t)))
          * ∑ σ ∈ B, Real.exp (-t * (v3LSClasses σ a : ℝ))
            * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) * C := by
          rw [Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum hσ) hC.le
      _ = Real.exp (1 - v3J0 n p + 100 * L ^ 2 - μ * (1 - Real.exp (-t)))
          * Real.exp (t * μ + z * v3LSRoot n p k)
          * ((∑ σ ∈ B, Real.exp (-t * (v3LSClasses σ a : ℝ))
            * (1 - p) ^ (∑ c : Fin k, (colorClassFinset σ c).card.choose 2)) / (k.factorial : ℝ)) := by
          dsimp only [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgf (by positivity)
  refine (hmarkov.trans hsumB).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  -- Step 4: scalar bookkeeping.
  have hscal := mul_le_mul_of_nonneg_left (v3ls_lower_scalar ht0) hμ.le
  have hcube : μ * t ^ 3 ≤ 1 := by
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hpoly : L ^ 180 ≤ Real.sqrt n := by
      have := hL₂ L hLL₂
      rwa [one_mul, one_mul, show (1 : ℝ) / 2 * L = L / 2 by ring, ← v3ls_sqrt_n hLpos] at this
    have h2 : t ^ 3 ≤ (L ^ 60 / Real.sqrt n) ^ 3 := pow_le_pow_left₀ ht0 ht_hi 3
    have h3 : (L ^ 60 / Real.sqrt n) ^ 3 = L ^ 180 / (n * Real.sqrt n) := by
      rw [div_pow]; congr 1
      · ring
      · rw [pow_succ, Real.sq_sqrt hnpos.le]
    calc μ * t ^ 3 ≤ n * (L ^ 180 / (n * Real.sqrt n)) :=
          mul_le_mul hμn (h2.trans h3.le) (by positivity) hnpos.le
      _ = L ^ 180 / Real.sqrt n := by field_simp
      _ ≤ 1 := (div_le_one hsq).mpr hpoly
  have hεD : 102 * L ^ 2 ≤ ε * v3D n p := by
    have h2 : 500 ≤ ε * L := by rwa [div_le_iff₀' hε] at hLε
    have h3 := mul_le_mul_of_nonneg_left hD hε.le
    nlinarith only [h3, mul_le_mul_of_nonneg_right h2 (sq_nonneg L), sq_nonneg L]
  have hpot : v3TiltedPot n p k
      = v3SInt (a - 1) (v3q p) n k - v3J0 n p + μ * Real.log (1 + t) := rfl
  rw [hpot]
  nlinarith only [hscal, hcube, hεD, hL]

end ChiGnpE2E
