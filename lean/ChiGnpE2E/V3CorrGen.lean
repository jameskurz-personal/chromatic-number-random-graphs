module

public import ChiGnpE2E.V3CorrHat
import Mathlib.Tactic

/-!
# The Annealed Trinomial Law (`V3CorrGen`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The annealed comparison in the proof of Proposition 16.5 of Paper 13 v4. Put the tilt `ν̂` of cap
`α₊ - 1` into the saddle weights of the residual classes. Then the annealed weights of matchings have an
**exact** generating function in the numbers of labels of each size (`gen_fun`), namely that of a
multinomial law with parameters `π̂`. No Stirling formula is needed.
* `gen_le`: upper bound for exponential moments;
* `dense_mass`: the frozen weights of the two dense layers have total mass at least `(1 - e^{-0.4 m₀}) S`;
* `bad_mass`: deviations `δ k` of the numbers of labels cost `e^{-k δ² / 4}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- The weight of `v` vertices and `j` classes of size at most `d` at the tilt `ν`. -/
noncomputable def annT (n : ℕ) (p ν : ℝ) (v j : ℕ) : ℝ :=
  (v.factorial : ℝ) / (j.factorial : ℝ) * (tiltedZ (cap n p) ν (v3q p) ^ j / ν ^ v)

/-- The number of labels of size `u` in `M`. -/
noncomputable def cnu {n : ℕ} (u : ℕ) (M : Finset (Finset (Fin n))) : ℕ := (M.filter fun W => W.card = u).card

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- Matchings by the number of labels. -/
theorem sum_matchings {n m : ℕ} (U : Finset ℕ) (f : Finset (Finset (Fin n)) → ℝ) :
    ∑ M ∈ matchingsIn m (setsOf n U), f M = ∑ t ∈ Finset.range (m + 1), ∑ M ∈ mt n U t, f M := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := Finset.card)
    (fun M hM => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_matchingsIn_iff.mp hM).2.2))]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr ?_ fun _ _ => rfl
  ext M
  rw [Finset.mem_filter, mem_matchingsIn_iff, mem_mt]
  have := Finset.mem_range.mp ht
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩

theorem annT_pos {ν : ℝ} (hν : 0 < ν) (v j : ℕ) : 0 < annT n p ν v j := by
  have := tiltedZ_pos (cap n p) hν (v3q p)
  unfold annT; positivity

/-- The exact identity for one more label, at any tilt. -/
theorem annT_step (S : SZ n k p) {ν : ℝ} (hν : 0 < ν) {v j u : ℕ} (hu : u ≤ v) (hj : 1 ≤ j) :
    (v.choose u : ℝ) * (annT n p ν (v - u) (j - 1) * (1 - p) ^ (u.choose 2))
      = annT n p ν v j * ((j : ℝ) * (tiltedWeight ν (v3q p) u / tiltedZ (cap n p) ν (v3q p))) := by
  have hZ := tiltedZ_pos (cap n p) hν (v3q p)
  have hc : (v.choose u : ℝ) * (u.factorial : ℝ) * ((v - u).factorial : ℝ) = (v.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu
  have hjf : (j.factorial : ℝ) = j * ((j - 1).factorial : ℝ) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
  have hπ : tiltedWeight ν (v3q p) u = ν ^ u / (u.factorial : ℝ) * (1 - p) ^ (u.choose 2) := by
    unfold tiltedWeight; rw [S.q_exp]
  set Z := tiltedZ (cap n p) ν (v3q p)
  have hZj : Z ^ j = Z ^ (j - 1) * Z := by rw [← pow_succ]; congr 1; omega
  have hnv : ν ^ v = ν ^ (v - u) * ν ^ u := by rw [← pow_add]; congr 1; omega
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have h1 : (u.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hπ]
  unfold annT
  change (v.choose u : ℝ) * (((v - u).factorial : ℝ) / ((j - 1).factorial : ℝ) * (Z ^ (j - 1) / ν ^ (v - u))
    * (1 - p) ^ (u.choose 2)) = (v.factorial : ℝ) / (j.factorial : ℝ) * (Z ^ j / ν ^ v) * _
  rw [← hc, hjf, hZj, hnv]
  field_simp

/-- The saddle weight is at most the weight at any tilt. -/
theorem wt_le_annT (S : SZ n k p) {ν : ℝ} (hν : 0 < ν) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p))) :
    wt n k p M ≤ annT n p ν (n - (matchingVerts M).card) (k - M.card) := by
  have F := S.mfacts hM
  set v := n - (matchingVerts M).card
  set j := k - M.card
  have hj0 : 0 < j := by have := F.tle; change 0 < k - _; omega
  have hv0 : 0 < v := by have := F.hv; change 0 < n - _; omega
  have hj : (0 : ℝ) < j := by exact_mod_cast hj0
  have hv : (0 : ℝ) < v := by exact_mod_cast hv0
  obtain ⟨hν', hmean⟩ := v3SaddleNu_spec S.cap_pos (v3q p) (div_pos hv hj) (S.mean_lt_cap F.hi)
  have h1 := tilted_legendre_min S.cap_pos (v3q p) (v := (v : ℝ)) (l := (j : ℝ)) hj hν' hν hmean
  have hZ := tiltedZ_pos (cap n p) hν (v3q p)
  have hvf : (0 : ℝ) < (v.factorial : ℝ) := by positivity
  have hjf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  unfold wt
  rw [← Real.log_le_log_iff (Real.exp_pos _) (annT_pos hν _ _), Real.log_exp]
  unfold annT v3SInt v3Legendre
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hvf.ne' hjf.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  simp only
  linarith

/-- **The exact generating function** of the annealed weights at the tilt `ν`. -/
theorem gen_fun (S : SZ n k p) {ν : ℝ} (hν : 0 < ν) {U : Finset ℕ} (hU : U ⊆ sz n p) (g : ℕ → ℝ) {t : ℕ}
    (ht : t ≤ mStar n p + 1) :
    ∑ M ∈ mt n U t, annT n p ν (n - (matchingVerts M).card) (k - M.card) * prM p M * ∏ W ∈ M, g W.card
      = annT n p ν n k * ((k.choose t : ℝ)
        * (∑ u ∈ U, tiltedWeight ν (v3q p) u / tiltedZ (cap n p) ν (v3q p) * g u) ^ t) := by
  set ρ := ∑ u ∈ U, tiltedWeight ν (v3q p) u / tiltedZ (cap n p) ν (v3q p) * g u with hρ
  induction t with
  | zero =>
    have e : mt n U 0 = {∅} := by
      ext M
      rw [mem_mt, Finset.mem_singleton]
      constructor
      · rintro ⟨-, -, h⟩; exact Finset.card_eq_zero.mp h
      · rintro rfl; simp
    rw [e, Finset.sum_singleton]
    simp [matchingVerts, prM]
  | succ t ih =>
    have ih' := ih (by omega)
    have h1 := sum_mt_succ_eq (n := n) (U := U) t (fun M => annT n p ν (n - (matchingVerts M).card) (k - M.card)
      * prM p M * ∏ W ∈ M, g W.card)
    have h2 : ∀ M ∈ mt n U t, ∑ W ∈ (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W),
        annT n p ν (n - (matchingVerts (insert W M)).card) (k - (insert W M).card) * prM p (insert W M)
          * ∏ V ∈ insert W M, g V.card
        = ((k : ℝ) - t) * ρ * (annT n p ν (n - (matchingVerts M).card) (k - M.card) * prM p M
          * ∏ W ∈ M, g W.card) := by
      intro M hM
      have hM' := mt_sub (p := p) (n := n) (show U ⊆ {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} from hU)
        (show t ≤ mStar n p + 1 by omega) hM
      have F := S.mfacts hM'
      obtain ⟨-, hMd, hMt⟩ := mem_mt.mp hM
      have hvu : ∀ u ∈ U, u ≤ n - (matchingVerts M).card := fun u hu => by
        have := sz_le (hU hu); have := F.hv; omega
      have hu1 : ∀ u ∈ U, 1 ≤ u := fun u hu => by
        have h3 := hU hu
        have := S.a_nat
        unfold sz at h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3; omega
      have hj1 : 1 ≤ k - M.card := by have := F.tle; omega
      obtain ⟨Pr, hPr⟩ : ∃ Pr : Finset (Fin n) → Prop, ∀ W, Pr W ↔ (W ∉ M ∧ ∀ V ∈ M, Disjoint V W) :=
        ⟨_, fun _ => Iff.rfl⟩
      have hfil : (setsOf n U).filter (fun W => W ∉ M ∧ ∀ V ∈ M, Disjoint V W) = (setsOf n U).filter Pr :=
        Finset.filter_congr fun W _ => (hPr W).symm
      rw [hfil, sum_sizes Pr]
      have h3 : ∀ u ∈ U, ∑ W ∈ ((Finset.univ : Finset (Fin n)).powersetCard u).filter Pr,
          annT n p ν (n - (matchingVerts (insert W M)).card) (k - (insert W M).card) * prM p (insert W M)
            * ∏ V ∈ insert W M, g V.card
          = ((k : ℝ) - t) * (tiltedWeight ν (v3q p) u / tiltedZ (cap n p) ν (v3q p) * g u)
            * (annT n p ν (n - (matchingVerts M).card) (k - M.card) * prM p M * ∏ W ∈ M, g W.card) := by
        intro u hu
        have e1 : ((Finset.univ : Finset (Fin n)).powersetCard u).filter Pr
            = (matchingVerts M)ᶜ.powersetCard u := by
          rw [← fits_eq (hu1 u hu)]
          ext W
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_univ, hPr]
        rw [e1]
        have e2 : ∀ W ∈ (matchingVerts M)ᶜ.powersetCard u,
            annT n p ν (n - (matchingVerts (insert W M)).card) (k - (insert W M).card) * prM p (insert W M)
              * ∏ V ∈ insert W M, g V.card
            = annT n p ν (n - (matchingVerts M).card - u) (k - M.card - 1) * (1 - p) ^ (u.choose 2)
              * (g u * (prM p M * ∏ W ∈ M, g W.card)) := by
          intro W hW
          rw [← fits_eq (hu1 u hu)] at hW
          obtain ⟨-, hWu, hWM, hdis⟩ := Finset.mem_filter.mp hW
          have h1 : (matchingVerts (insert W M)).card = (matchingVerts M).card + W.card := by
            rw [card_verts, card_verts hMd, Finset.sum_insert hWM, add_comm]
            rw [Finset.coe_insert]
            exact hMd.insert fun V hV _ => (hdis V hV).symm
          unfold prM
          rw [h1, Finset.card_insert_of_notMem hWM, Finset.prod_insert hWM, Finset.prod_insert hWM,
            ← Nat.sub_sub, ← Nat.sub_sub, hWu]
          ring
        rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_powersetCard, Finset.card_compl,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, S.annT_step hν (hvu u hu) hj1]
        have e3 : ((k - M.card : ℕ) : ℝ) = (k : ℝ) - t := by rw [Nat.cast_sub (by omega), hMt]
        rw [e3]; ring
      rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ih'] at h1
    have hch : (k.choose (t + 1) : ℝ) * ((t : ℝ) + 1) = (k.choose t : ℝ) * ((k : ℝ) - t) := by
      by_cases htk : t ≤ k
      · have := Nat.choose_succ_right_eq k t
        have h5 : ((k.choose (t + 1) * (t + 1) : ℕ) : ℝ) = ((k.choose t * (k - t) : ℕ) : ℝ) := by rw [this]
        push_cast [Nat.cast_sub htk] at h5
        exact h5
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < t + 1), Nat.choose_eq_zero_of_lt (by omega : k < t)]; simp
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ ht1 (h1.trans ?_)
    rw [pow_succ]
    linear_combination (-(annT n p ν n k * ρ ^ t * ρ)) * hch

/-! ### Part 1: The tilt `ν̂` -/

/-- The total annealed mass `e^{S_b(n, k)}` at cap `b = α₊ - 1`. -/
noncomputable def Stot (n k : ℕ) (p : ℝ) : ℝ := annT n p (hnu n k p) n k * (1 / hth n k p) ^ k

theorem Stot_pos (S : SZ n k p) : 0 < Stot n k p := by
  have h1 := annT_pos (n := n) (p := p) S.hnu_spec.1 n k
  have h2 := S.hth_facts.1
  have h3 : 0 < hth n k p := by linarith
  unfold Stot; positivity

theorem mStar_le_k (S : SZ n k p) : mStar n p ≤ k := by
  have h1 := S.frac_labels (t := mStar n p) (by omega)
  have hH := S.hH
  have h2 : (1296 : ℝ) ≤ v3H p ^ 4 := by
    calc (1296 : ℝ) = 6 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have h3 : (mStar n p : ℝ) * 1296 ≤ mStar n p * v3H p ^ 4 := by gcongr
  have hk := S.k_pos
  have : (mStar n p : ℝ) ≤ k := by linarith
  exact_mod_cast this

theorem gen_hat (S : SZ n k p) {U : Finset ℕ} (hU : U ⊆ sz n p) (g : ℕ → ℝ) {m : ℕ} (hm : m ≤ mStar n p + 1) :
    ∑ M ∈ matchingsIn m (setsOf n U), annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) * prM p M
        * ∏ W ∈ M, g W.card
      = annT n p (hnu n k p) n k * ∑ t ∈ Finset.range (m + 1),
        (k.choose t : ℝ) * ((∑ u ∈ U, hpi n k p u * g u) / hth n k p) ^ t := by
  rw [sum_matchings, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [S.gen_fun S.hnu_spec.1 hU g (by have := Finset.mem_range.mp ht; omega)]
  congr 3
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := S.hZ_split.2.1 u
  unfold hZd at h
  rw [h]; ring

theorem binom_sum (k : ℕ) (x : ℝ) : ∑ t ∈ Finset.range (k + 1), (k.choose t : ℝ) * x ^ t = (1 + x) ^ k := by
  rw [add_comm (1 : ℝ) x, add_pow]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [one_pow]; ring

theorem binom_partial {k m : ℕ} (hm : m ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    ∑ t ∈ Finset.range (m + 1), (k.choose t : ℝ) * x ^ t ≤ (1 + x) ^ k := by
  rw [← binom_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun t _ _ => by positivity

/-- **Exponential moments** of the annealed weights at `ν̂`. -/
theorem gen_le (S : SZ n k p) {U : Finset ℕ} (hU : U ⊆ sz n p) {g : ℕ → ℝ} (hg : ∀ u, 0 ≤ g u) {m : ℕ}
    (hm : m ≤ mStar n p) :
    ∑ M ∈ matchingsIn m (setsOf n U), annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) * prM p M
        * ∏ W ∈ M, g W.card
      ≤ Stot n k p * Real.exp (k * (hth n k p - 1 + ∑ u ∈ U, hpi n k p u * g u)) := by
  have hθ : 0 < hth n k p := by linarith [S.hth_facts.1]
  have hA := annT_pos (n := n) (p := p) S.hnu_spec.1 n k
  set X := ∑ u ∈ U, hpi n k p u * g u with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun u _ => mul_nonneg (hpi_pos n k p u).le (hg u)
  rw [S.gen_hat hU g (by omega)]
  have h1 := binom_partial (hm.trans S.mStar_le_k) (show 0 ≤ X / hth n k p by positivity)
  have e : (1 + X / hth n k p) = 1 / hth n k p * (hth n k p + X) := by field_simp
  have h2 : (hth n k p + X) ^ k ≤ Real.exp (k * (hth n k p - 1 + X)) := by
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have := Real.add_one_le_exp (hth n k p - 1 + X); linarith
  calc _ ≤ annT n p (hnu n k p) n k * (1 + X / hth n k p) ^ k := by gcongr
    _ = annT n p (hnu n k p) n k * (1 / hth n k p) ^ k * (hth n k p + X) ^ k := by rw [e, mul_pow]; ring
    _ ≤ _ := by unfold Stot; gcongr

theorem szD_sum (S : SZ n k p) (f : ℕ → ℝ) :
    ∑ u ∈ szD n p, f u = f (v3ACut n p - 1) + f (v3ACut n p - 2) := by
  unfold szD
  rw [Finset.sum_insert (by simp [S.sizes_ne.2.2]), Finset.sum_singleton]

theorem sz_sum (S : SZ n k p) (f : ℕ → ℝ) :
    ∑ u ∈ sz n p, f u = f (v3ACut n p) + (f (v3ACut n p - 1) + f (v3ACut n p - 2)) := by
  obtain ⟨n1, n2, n3⟩ := S.sizes_ne
  unfold sz
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton]

/-- **The mass of the dense layers** at the frozen tilt. -/
theorem dense_mass (S : SZ n k p) :
    Stot n k p * (1 - Real.exp (-(4 / 10 * (m0 n p : ℝ))))
      ≤ ∑ M ∈ matchingsIn (m0 n p) (setsOf n (szD n p)),
        annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) * prM p M := by
  have hθ : 0 < hth n k p := by linarith [S.hth_facts.1]
  have hA := annT_pos (n := n) (p := p) S.hnu_spec.1 n k
  have hmk : m0 n p ≤ k := S.m0_le_mStar'.trans S.mStar_le_k
  have h0 := S.gen_hat (szD_sub n p) (fun _ => 1) (m := m0 n p) (by have := S.m0_le_mStar'; omega)
  simp only [Finset.prod_const_one, mul_one] at h0
  rw [h0]
  set π₁ := hpi n k p (v3ACut n p - 1)
  set π₂ := hpi n k p (v3ACut n p - 2)
  have p0 := hpi_pos n k p (v3ACut n p)
  have p1 : 0 < π₁ := hpi_pos _ _ _ _
  have p2 : 0 < π₂ := hpi_pos _ _ _ _
  have hs : ∑ u ∈ szD n p, hpi n k p u = π₁ + π₂ := S.szD_sum _
  rw [hs]
  set x := (π₁ + π₂) / hth n k p with hx
  have hx0 : 0 ≤ x := by positivity
  have hθe : hth n k p = 1 - π₁ - π₂ := rfl
  have e1 : 1 + x = 1 / hth n k p := by rw [hx]; field_simp; rw [hθe]; ring
  have hfull := binom_sum k x
  have hsplit : ∑ t ∈ Finset.range (k + 1), (k.choose t : ℝ) * x ^ t
      = ∑ t ∈ Finset.range (m0 n p + 1), (k.choose t : ℝ) * x ^ t
        + ∑ t ∈ Finset.Ico (m0 n p + 1) (k + 1), (k.choose t : ℝ) * x ^ t := (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  -- the tail
  have htail : ∑ t ∈ Finset.Ico (m0 n p + 1) (k + 1), (k.choose t : ℝ) * x ^ t
      ≤ (1 / hth n k p) ^ k * Real.exp (-(4 / 10 * (m0 n p : ℝ))) := by
    have h1 : ∀ t ∈ Finset.Ico (m0 n p + 1) (k + 1), (k.choose t : ℝ) * x ^ t
        ≤ Real.exp (-(m0 n p : ℝ)) * ((k.choose t : ℝ) * (Real.exp 1 * x) ^ t) := by
      intro t ht
      have ht1 : (m0 n p : ℝ) ≤ t := by
        have := (Finset.mem_Ico.mp ht).1; exact_mod_cast (show m0 n p ≤ t by omega)
      have h2 : 1 ≤ Real.exp (-(m0 n p : ℝ)) * Real.exp 1 ^ t := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have h3 : 0 ≤ (k.choose t : ℝ) * x ^ t := by positivity
      calc _ ≤ (k.choose t : ℝ) * x ^ t * (Real.exp (-(m0 n p : ℝ)) * Real.exp 1 ^ t) :=
            le_mul_of_one_le_right h3 h2
        _ = _ := by rw [mul_pow]; ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h4 : ∑ t ∈ Finset.Ico (m0 n p + 1) (k + 1), (k.choose t : ℝ) * (Real.exp 1 * x) ^ t
        ≤ (1 + Real.exp 1 * x) ^ k := by
      rw [← binom_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => by positivity
      have := Finset.mem_Ico.mp ht; exact Finset.mem_range.mpr this.2
    have e2 : 1 + Real.exp 1 * x = 1 / hth n k p * (hth n k p + Real.exp 1 * (π₁ + π₂)) := by
      rw [hx]; field_simp
    have h5 : (hth n k p + Real.exp 1 * (π₁ + π₂)) ^ k ≤ Real.exp (6 / 10 * (m0 n p : ℝ)) := by
      have h6 : hth n k p + Real.exp 1 * (π₁ + π₂) ≤ Real.exp (172 / 100 * (π₁ + π₂)) := by
        have h7 := Real.add_one_le_exp (172 / 100 * (π₁ + π₂))
        have h8 := Real.exp_one_lt_d9
        rw [hθe]; nlinarith
      refine (pow_le_pow_left₀ (by positivity) h6 k).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have h9 := S.hpi_sum.1
      have hk := S.k_pos
      have : 0 ≤ (k : ℝ) * hpi n k p (v3ACut n p) := by positivity
      have hm : (0 : ℝ) ≤ m0 n p := Nat.cast_nonneg _
      change (k : ℝ) * hpi n k p (v3ACut n p) + k * π₁ + k * π₂ ≤ _ at h9
      nlinarith
    calc _ ≤ Real.exp (-(m0 n p : ℝ)) * (1 + Real.exp 1 * x) ^ k := by gcongr
      _ = (1 / hth n k p) ^ k * (Real.exp (-(m0 n p : ℝ)) * (hth n k p + Real.exp 1 * (π₁ + π₂)) ^ k) := by
          rw [e2, mul_pow]; ring
      _ ≤ (1 / hth n k p) ^ k * (Real.exp (-(m0 n p : ℝ)) * Real.exp (6 / 10 * (m0 n p : ℝ))) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  rw [hsplit, e1] at hfull
  have h10 : (1 / hth n k p) ^ k * (1 - Real.exp (-(4 / 10 * (m0 n p : ℝ))))
      ≤ ∑ t ∈ Finset.range (m0 n p + 1), (k.choose t : ℝ) * x ^ t := by linarith
  have := mul_le_mul_of_nonneg_left h10 hA.le
  unfold Stot
  linarith

/-! ### Part 2: Deviations -/

/-- The numbers of labels of the sizes `α₊ - 1`, `α₊ - 2` deviate by more than `δ k` from `k π̂`. -/
def BadM (n k : ℕ) (p δ : ℝ) (M : Finset (Finset (Fin n))) : Prop :=
  δ * k < |(cnu (v3ACut n p - 1) M : ℝ) - k * hpi n k p (v3ACut n p - 1)| ∨
    δ * k < |(cnu (v3ACut n p - 2) M : ℝ) - k * hpi n k p (v3ACut n p - 2)|

/-- One exponential moment, with labels of size `α₊` damped. -/
theorem one_moment (S : SZ n k p) {s : ℕ} (hs : s = v3ACut n p - 1 ∨ s = v3ACut n p - 2) {l : ℝ} (hl : |l| ≤ 1) :
    ∑ M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)),
        annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) * prM p M
          * Real.exp (l * cnu s M - 10 * v3L n * cnu (v3ACut n p) M)
      ≤ Stot n k p * Real.exp (k * hpi n k p s * (l + l ^ 2) + 1) := by
  obtain ⟨n1, n2, n3⟩ := S.sizes_ne
  set g : ℕ → ℝ := fun u => Real.exp ((if u = s then l else 0) - if u = v3ACut n p then 10 * v3L n else 0) with hg
  have h1 := S.gen_le (Finset.Subset.refl (sz n p)) (g := g) (fun u => (Real.exp_pos _).le) S.m0_le_mStar'
  have e1 : ∀ M : Finset (Finset (Fin n)), ∏ W ∈ M, g W.card
      = Real.exp (l * cnu s M - 10 * v3L n * cnu (v3ACut n p) M) := by
    intro M
    rw [hg, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    unfold cnu; ring
  simp only [e1] at h1
  rw [labels_eq_setsOf]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S.Stot_pos.le)
  have hk := S.k_pos
  have q := exp_quad hl
  have p0 := hpi_pos n k p (v3ACut n p)
  have p1 := hpi_pos n k p (v3ACut n p - 1)
  have p2 := hpi_pos n k p (v3ACut n p - 2)
  have hθe : hth n k p = 1 - hpi n k p (v3ACut n p - 1) - hpi n k p (v3ACut n p - 2) := rfl
  -- the damped layer
  have hdamp : (k : ℝ) * (hpi n k p (v3ACut n p) * Real.exp (0 - 10 * v3L n)) ≤ 1 := by
    have h2 := S.hpi_sum.2
    have h3 : hpi n k p (v3ACut n p) ≤ 1 := by have := S.hH; nlinarith
    have h4 := S.k_bounds.2.2
    have h5 : (n : ℝ) * Real.exp (0 - 10 * v3L n) ≤ 1 := by
      rw [← S.exp_L, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by have := S.L_pos; linarith)
    calc _ ≤ (n : ℝ) * (1 * Real.exp (0 - 10 * v3L n)) := by gcongr
      _ ≤ 1 := by linarith
  have hsum : hth n k p - 1 + ∑ u ∈ sz n p, hpi n k p u * g u
      = hpi n k p (v3ACut n p) * Real.exp (0 - 10 * v3L n) + hpi n k p s * (Real.exp l - 1) := by
    rw [S.sz_sum, hθe]
    simp only [hg]
    rcases hs with rfl | rfl
    · simp only [n1, n1.symm, n2.symm, n3.symm, ite_true, ite_false, sub_zero, Real.exp_zero]
      ring
    · simp only [n2, n3, n1.symm, n2.symm, ite_true, ite_false, sub_zero, Real.exp_zero]
      ring
  rw [hsum]
  have hps := hpi_pos n k p s
  have h6 : (k : ℝ) * (hpi n k p s * (Real.exp l - 1)) ≤ k * hpi n k p s * (l + l ^ 2) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Deviations of the numbers of labels**, with at most `J` labels of size `α₊`. -/
theorem bad_mass (S : SZ n k p) {δ J : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 2) :
    ∑ M ∈ (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter
        (fun M => BadM n k p δ M ∧ (cnu (v3ACut n p) M : ℝ) ≤ J),
        annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) * prM p M
      ≤ 4 * (Stot n k p * Real.exp (10 * v3L n * J + 1 - k * δ ^ 2 / 4)) := by
  have hk := S.k_pos
  have hL := S.L_pos
  have hν := S.hnu_spec.1
  set Λ := labels n (v3ACut n p)
  set f : Finset (Finset (Fin n)) → ℝ := fun M =>
    annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) * prM p M with hf
  have hf0 : ∀ M, 0 ≤ f M := fun M => mul_nonneg (annT_pos hν _ _).le (S.prM_pos M).le
  set l := δ / 2 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hl]; linarith
  -- one of four cases
  let T : ℕ → ℝ → Finset (Finset (Fin n)) → ℝ := fun s σ M =>
    Real.exp (σ * l * cnu s M - 10 * v3L n * cnu (v3ACut n p) M)
      * Real.exp (10 * v3L n * J - l * (σ * (k * hpi n k p s) + δ * k))
  have hT0 : ∀ s σ M, 0 ≤ T s σ M := fun s σ M => by positivity
  have hone : ∀ s M, (cnu (v3ACut n p) M : ℝ) ≤ J → δ * k < |(cnu s M : ℝ) - k * hpi n k p s| →
      1 ≤ T s 1 M + T s (-1) M := by
    intro s M hJ hd
    have hJ' : 0 ≤ 10 * v3L n * (J - cnu (v3ACut n p) M) := by
      refine mul_nonneg (by positivity) (by linarith)
    rcases lt_abs.mp hd with h | h
    · have : 1 ≤ T s 1 M := by
        simp only [T]
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left h.le hl0.le
        linarith
      linarith [hT0 s (-1) M]
    · have : 1 ≤ T s (-1) M := by
        simp only [T]
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left h.le hl0.le
        linarith
      linarith [hT0 s 1 M]
  have hmom : ∀ s, s = v3ACut n p - 1 ∨ s = v3ACut n p - 2 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∑ M ∈ matchingsIn (m0 n p) Λ, f M * T s σ M
        ≤ Stot n k p * Real.exp (10 * v3L n * J + 1 - k * δ ^ 2 / 4) := by
    intro s hs σ hσ
    have hσl : |σ * l| ≤ 1 := by
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_pos hl0]; exact hl1
      · rw [neg_one_mul, abs_neg, abs_of_pos hl0]; exact hl1
    have hσ2 : (σ * l) ^ 2 = l ^ 2 := by rcases hσ with rfl | rfl <;> ring
    have h1 := S.one_moment hs hσl
    have hps := hpi_pos n k p s
    have hps1 : hpi n k p s ≤ 1 := by
      have h2 := S.hpi_sum.2
      have := hpi_pos n k p (v3ACut n p)
      have := hpi_pos n k p (v3ACut n p - 1)
      have := hpi_pos n k p (v3ACut n p - 2)
      have := S.hH
      rcases hs with rfl | rfl <;> nlinarith
    calc _ = (∑ M ∈ matchingsIn (m0 n p) Λ, f M * Real.exp (σ * l * cnu s M
              - 10 * v3L n * cnu (v3ACut n p) M))
            * Real.exp (10 * v3L n * J - l * (σ * (k * hpi n k p s) + δ * k)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun M _ => by simp only [T]; ring
      _ ≤ Stot n k p * Real.exp (k * hpi n k p s * (σ * l + (σ * l) ^ 2) + 1)
            * Real.exp (10 * v3L n * J - l * (σ * (k * hpi n k p s) + δ * k)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ _ := by
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S.Stot_pos.le
          rw [hσ2]
          have h3 : (k : ℝ) * hpi n k p s * l ^ 2 ≤ k * 1 * l ^ 2 := by gcongr
          have h4 : l * (δ * k) = k * δ ^ 2 / 2 := by rw [hl]; ring
          have h5 : (k : ℝ) * 1 * l ^ 2 = k * δ ^ 2 / 4 := by rw [hl]; ring
          nlinarith
  have hpt : ∑ M ∈ (matchingsIn (m0 n p) Λ).filter
        (fun M => BadM n k p δ M ∧ (cnu (v3ACut n p) M : ℝ) ≤ J), f M
      ≤ ∑ M ∈ matchingsIn (m0 n p) Λ, (f M * T (v3ACut n p - 1) 1 M + f M * T (v3ACut n p - 1) (-1) M
        + (f M * T (v3ACut n p - 2) 1 M + f M * T (v3ACut n p - 2) (-1) M)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun M _ => ?_
    have a1 := mul_nonneg (hf0 M) (hT0 (v3ACut n p - 1) 1 M)
    have a2 := mul_nonneg (hf0 M) (hT0 (v3ACut n p - 1) (-1) M)
    have a3 := mul_nonneg (hf0 M) (hT0 (v3ACut n p - 2) 1 M)
    have a4 := mul_nonneg (hf0 M) (hT0 (v3ACut n p - 2) (-1) M)
    split_ifs with h
    · obtain ⟨h1 | h1, h2⟩ := h
      · have := mul_le_mul_of_nonneg_left (hone _ M h2 h1) (hf0 M)
        linarith
      · have := mul_le_mul_of_nonneg_left (hone _ M h2 h1) (hf0 M)
        linarith
    · linarith
  refine hpt.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have b1 := hmom _ (Or.inl rfl) 1 (Or.inl rfl)
  have b2 := hmom _ (Or.inl rfl) (-1) (Or.inr rfl)
  have b3 := hmom _ (Or.inr rfl) 1 (Or.inl rfl)
  have b4 := hmom _ (Or.inr rfl) (-1) (Or.inr rfl)
  linarith

end SZ

end ChiGnpE2E.Corr
