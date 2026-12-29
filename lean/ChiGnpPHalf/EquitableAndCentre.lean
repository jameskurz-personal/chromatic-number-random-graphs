module

public import ChiGnpPHalf.CriticalPhase

/-!
# Equitable Separation, Certified Critical Slope Jump, and `r`-Layer Saddle Barriers

This module formalizes the core mathematical inequalities of `UPGRADES.md` §§3–4:
1. **KL-Divergence Positivity & Quantitative Equitable Coloring Gap (`UPGRADES.md` §3):**
   - Exact Gibbs inequality with strict positivity (`klDiv_nonneg`, `klDiv_pos_of_ne`);
   - Exact information-projection Pythagorean identity for the packed profile `f^t`
     relative to `P_{A, m}` (`klDiv_pythagorean_fNat`);
   - Strict monotonicity `D_* = D_KL(f^t ‖ P_{A, m}) ≤ D_KL(f^0 ‖ P_{A, m}) < D_KL(g ‖ P_{A, m})`
     for the equitable two-point law `g` on `{⌊m⌋₊, ⌊m⌋₊ + 1}` whenever `m = A - x > 1`,
     proving `D_KL(g ‖ P_{A, m}) - D_* > 0` (the positive constant driving `χ_eq - χ = Ω(n / L^3)`!);
2. **Certified Downward Slope Jump at `x_c(2 / log 2)` (`UPGRADES.md` §3):**
   - At the unique critical phase `x_c ∈ (0.02905439, 0.02905440)`, the transversality
     product satisfies `J_A'(B(x_c)) * B'(x_c) < 0.95` (in fact `< 0.51`), certifying the
     strict downward slope jump `B'(x_c) < 0.95 * t_p'(x_c) < t_p'(x_c)`;
3. **Exact `r`-Layer Saddle Density Barriers (`UPGRADES.md` §4):**
   - Exact equivalence `r < A(p) ↔ p < 1 - exp (-2 / r)` and uniform slack equivalence;
   - Exact barrier chain `1 - e^{-1/2} < 1 - e^{-2/3} < 1/2 < p_max < 1 - e^{-1} < 1 - e^{-2}`,
     plus the half-density failure of `r = 4` everywhere and exact `r = 3` slack cutoff
     `x < halfA - 2 ∈ (0.885, 0.886)`.

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher.
License: MIT.
-/

@[expose] public section

namespace ChiGnpPHalf

open Real Set Filter Topology

/-! ### Part 1: KL-Divergence, Pythagorean Identity, and Equitable Gap (`UPGRADES.md` §3) -/

/-- Kullback–Leibler divergence `D_KL(p ‖ q) = ∑_{j : ℕ} p j * log (p j / q j)`
(with the convention `0 * log 0 = 0`). -/
noncomputable def klDiv (p q : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, if p j = 0 then 0 else p j * Real.log (p j / q j)

/-- Pointwise Gibbs lower bound: `p - q ≤ (if p = 0 then 0 else p * log (p / q))` for `p ≥ 0, q > 0`,
with strict inequality whenever `p ≠ q`. -/
lemma kl_term_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ (if p = 0 then 0 else p * Real.log (p / q)) := by
  by_cases h0 : p = 0
  · subst h0; simp; linarith
  · simp only [h0, ↓reduceIte]
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm h0)
    have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hinv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul : p * (-Real.log (p / q)) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hrhs : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
    linarith

lemma kl_term_gt_sub_of_ne {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < (if p = 0 then 0 else p * Real.log (p / q)) := by
  by_cases h0 : p = 0
  · subst h0; simp; linarith
  · simp only [h0, ↓reduceIte]
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm h0)
    have hdiv_ne : q / p ≠ 1 := by
      intro h; exact hne ((div_eq_one_iff_eq hp_pos.ne').mp h).symm
    have hlog : Real.log (q / p) < q / p - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hq hp_pos) hdiv_ne
    have hinv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul : p * (-Real.log (p / q)) < p * (q / p - 1) :=
      mul_lt_mul_of_pos_left hlog hp_pos
    have hrhs : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
    linarith

/-- **Gibbs' Inequality (Nonnegativity and Strict Positivity of `klDiv`):**
For probability distributions `p, q : ℕ → ℝ` with `q j > 0` for all `j` (or whenever `p j > 0`
implies `q j > 0` and `q j ≥ 0` everywhere), `0 ≤ klDiv p q`, and if `∃ j, p j ≠ q j` with
`0 < q j` (or `p j > 0`), then `0 < klDiv p q`. -/
theorem klDiv_nonneg {p q : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (habs : ∀ j, p j ≠ 0 → 0 < q j)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hp_one : ∑' j : ℕ, p j = 1) (hq_one : ∑' j : ℕ, q j = 1)
    (hkl_sum : Summable (fun j : ℕ => if p j = 0 then 0 else p j * Real.log (p j / q j))) :
    0 ≤ klDiv p q := by
  have hpoint : ∀ j : ℕ, p j - q j ≤ (if p j = 0 then 0 else p j * Real.log (p j / q j)) := by
    intro j
    by_cases h0 : p j = 0
    · simp only [h0, ↓reduceIte]; linarith [hq j]
    · exact kl_term_ge_sub (hp j) (habs j h0)
  have hle := Summable.tsum_le_tsum hpoint (hp_sum.sub hq_sum) hkl_sum
  rw [Summable.tsum_sub hp_sum hq_sum, hp_one, hq_one, sub_self] at hle
  exact hle

theorem klDiv_pos_of_ne {p q : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (habs : ∀ j, p j ≠ 0 → 0 < q j)
    (hp_sum : Summable p) (hq_sum : Summable q)
    (hp_one : ∑' j : ℕ, p j = 1) (hq_one : ∑' j : ℕ, q j = 1)
    (hkl_sum : Summable (fun j : ℕ => if p j = 0 then 0 else p j * Real.log (p j / q j)))
    {j₀ : ℕ} (hq₀ : 0 < q j₀) (hne : p j₀ ≠ q j₀) :
    0 < klDiv p q := by
  set d : ℕ → ℝ := fun j => (if p j = 0 then 0 else p j * Real.log (p j / q j)) - (p j - q j)
  have hd_nn : ∀ j : ℕ, 0 ≤ d j := fun j => by
    dsimp [d]
    by_cases h0 : p j = 0
    · simp only [h0, ↓reduceIte]; linarith [hq j]
    · linarith [kl_term_ge_sub (hp j) (habs j h0)]
  have hd_pos : 0 < d j₀ := by
    dsimp [d]; linarith [kl_term_gt_sub_of_ne (hp j₀) hq₀ hne]
  have hd_sum : Summable d := hkl_sum.sub (hp_sum.sub hq_sum)
  have htsum_pos : 0 < ∑' j : ℕ, d j :=
    lt_of_lt_of_le hd_pos (hd_sum.le_tsum j₀ (fun j _ => hd_nn j))
  have hrew : ∑' j : ℕ, d j = klDiv p q := by
    dsimp [d, klDiv]
    rw [Summable.tsum_sub hkl_sum (hp_sum.sub hq_sum),
      Summable.tsum_sub hp_sum hq_sum, hp_one, hq_one, sub_self, sub_zero]
  linarith

/-- The packed-profile distribution `f_nat A m t` on `ℕ`:
mass `t` at `0`, and `(1 - t) * dgP A (m / (1 - t) - 1) (j - 1)` on `j ≥ 1`. -/
noncomputable def fNat (A m t : ℝ) (j : ℕ) : ℝ :=
  match j with
  | 0 => t
  | k + 1 => (1 - t) * dgP A (m / (1 - t) - 1) k

theorem fNat_nonneg {A m t : ℝ} (hA : 0 < A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) :
    0 ≤ fNat A m t j := by
  cases j with
  | zero => exact ht0
  | succ k => exact mul_nonneg (by linarith) (dgProb_pos hA _ _).le

theorem summable_fNat {A m t : ℝ} (hA : 0 < A) : Summable (fNat A m t) := by
  rw [← summable_nat_add_iff 1]
  have hrew : (fun k : ℕ => fNat A m t (k + 1)) =
      fun k : ℕ => (1 - t) * (dgWeight A (dgTilt A (m / (1 - t) - 1)) k /
        dgZ A (dgTilt A (m / (1 - t) - 1))) := funext fun _ => rfl
  rw [hrew]
  exact ((summable_dgWeight hA _).div_const _).mul_left _

theorem tsum_fNat {A m t : ℝ} (hA : 0 < A) : ∑' j : ℕ, fNat A m t j = 1 := by
  rw [(summable_fNat (m := m) (t := t) hA).tsum_eq_zero_add]
  change t + ∑' k : ℕ, (1 - t) * dgP A (m / (1 - t) - 1) k = 1
  rw [tsum_mul_left]
  unfold dgP
  rw [tsum_dgProb hA]; ring

theorem summable_mul_fNat {A m t : ℝ} (hA : 0 < A) :
    Summable (fun j : ℕ => (j : ℝ) * fNat A m t j) := by
  rw [← summable_nat_add_iff 1]
  set z' := dgTilt A (m / (1 - t) - 1)
  have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * fNat A m t (k + 1)) =
      fun k : ℕ => ((1 - t) / dgZ A z') * ((k : ℝ) * dgWeight A z' k) +
        ((1 - t) / dgZ A z') * dgWeight A z' k := by
    funext k; unfold fNat dgP dgProb; push_cast; ring
  rw [hrew]
  exact ((summable_mul_dgWeight hA z').mul_left _).add ((summable_dgWeight hA z').mul_left _)

theorem tsum_mul_fNat {A m t : ℝ} (hA : 0 < A) (ht1 : t < 1)
    (hm' : 0 < m / (1 - t) - 1) :
    ∑' j : ℕ, (j : ℝ) * fNat A m t j = m := by
  rw [(summable_mul_fNat (m := m) (t := t) hA).tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) * fNat A m t 0 = 0 := by simp
  rw [h0, zero_add]
  set z' := dgTilt A (m / (1 - t) - 1)
  have hrew : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * fNat A m t (k + 1)) =
      fun k : ℕ => ((1 - t) / dgZ A z') * ((k : ℝ) * dgWeight A z' k) +
        ((1 - t) / dgZ A z') * dgWeight A z' k := by
    funext k; unfold fNat dgP dgProb; push_cast; ring
  rw [hrew,
    Summable.tsum_add ((summable_mul_dgWeight hA z').mul_left _) ((summable_dgWeight hA z').mul_left _),
    tsum_mul_left, tsum_mul_left]
  change (1 - t) / dgZ A z' * dgM1 A z' + (1 - t) / dgZ A z' * dgZ A z' = m
  have hZne : dgZ A z' ≠ 0 := (dgZ_pos hA z').ne'
  have hmean : dgM1 A z' = (m / (1 - t) - 1) * dgZ A z' := by
    have h := dgMean_dgTilt hA hm'
    unfold dgMean at h
    exact (div_eq_iff hZne).mp h
  rw [hmean]
  have h1t : 1 - t ≠ 0 := by linarith
  field_simp [hZne, h1t]; ring

/-- Log-ratio `log (fNat A m t (k + 1) / dgP A m (k + 1))` is affine in `k + 1`. -/
lemma log_fNat_div_dgP_succ {A m t : ℝ} (hA : 0 < A) (ht1 : t < 1) (k : ℕ) :
    Real.log (fNat A m t (k + 1) / dgP A m (k + 1)) =
      (dgTilt A (m / (1 - t) - 1) + 2 / A - dgTilt A m) * ((k + 1 : ℕ) : ℝ) +
        Real.log ((1 - t) * dgZ A (dgTilt A m) / dgZ A (dgTilt A (m / (1 - t) - 1))) -
        dgTilt A (m / (1 - t) - 1) - 1 / A := by
  set z' := dgTilt A (m / (1 - t) - 1)
  set z0 := dgTilt A m
  have h1t : 0 < 1 - t := by linarith
  have hZ0 := dgZ_pos hA z0
  have hZ' := dgZ_pos hA z'
  have hratio : fNat A m t (k + 1) / dgP A m (k + 1) =
      ((1 - t) * dgZ A z0 / dgZ A z') *
        Real.exp ((z' + 2 / A - z0) * ((k + 1 : ℕ) : ℝ) - z' - 1 / A) := by
    unfold fNat dgP dgProb dgWeight
    have hexp : Real.exp (z' * (k : ℝ) - (k : ℝ) ^ 2 / A) /
        Real.exp (z0 * ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) ^ 2 / A) =
        Real.exp ((z' + 2 / A - z0) * ((k + 1 : ℕ) : ℝ) - z' - 1 / A) := by
      rw [← Real.exp_sub]; congr 1; push_cast; ring
    calc
      (1 - t) * (Real.exp (z' * ↑k - ↑k ^ 2 / A) / dgZ A z') /
          (Real.exp (z0 * ↑(k + 1) - ↑(k + 1) ^ 2 / A) / dgZ A z0)
          = ((1 - t) * dgZ A z0 / dgZ A z') *
            (Real.exp (z' * ↑k - ↑k ^ 2 / A) / Real.exp (z0 * ↑(k + 1) - ↑(k + 1) ^ 2 / A)) := by
            field_simp [hZ0.ne', hZ'.ne']
      _ = ((1 - t) * dgZ A z0 / dgZ A z') *
            Real.exp ((z' + 2 / A - z0) * ((k + 1 : ℕ) : ℝ) - z' - 1 / A) := by rw [hexp]
  rw [hratio, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Summability of `klDiv (fNat A m t) (dgP A m)`. -/
lemma summable_kl_fNat_dgP {A m t : ℝ} (hA : 0 < A) (ht1 : t < 1) :
    Summable (fun j : ℕ => if fNat A m t j = 0 then 0 else
      fNat A m t j * Real.log (fNat A m t j / dgP A m j)) := by
  rw [← summable_nat_add_iff 1]
  set α : ℝ := dgTilt A (m / (1 - t) - 1) + 2 / A - dgTilt A m
  set β : ℝ := Real.log ((1 - t) * dgZ A (dgTilt A m) / dgZ A (dgTilt A (m / (1 - t) - 1))) -
    dgTilt A (m / (1 - t) - 1) - 1 / A
  have hrew : (fun k : ℕ => if fNat A m t (k + 1) = 0 then 0 else
      fNat A m t (k + 1) * Real.log (fNat A m t (k + 1) / dgP A m (k + 1))) =
      fun k : ℕ => α * (((k + 1 : ℕ) : ℝ) * fNat A m t (k + 1)) + β * fNat A m t (k + 1) := by
    funext k
    have hpos : 0 < fNat A m t (k + 1) := mul_pos (by linarith) (dgProb_pos hA _ k)
    simp only [hpos.ne', ↓reduceIte]
    rw [log_fNat_div_dgP_succ hA ht1 k]; dsimp [α, β]; ring
  rw [hrew]
  have h1 : Summable (fun k : ℕ => α * (((k + 1 : ℕ) : ℝ) * fNat A m t (k + 1))) :=
    ((summable_nat_add_iff 1).mpr (summable_mul_fNat (m := m) (t := t) hA)).mul_left α
  have h2 : Summable (fun k : ℕ => β * fNat A m t (k + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_fNat (m := m) (t := t) hA)).mul_left β
  exact h1.add h2

/-- **Exact Information-Projection Pythagorean Identity (`UPGRADES.md` §3):**
For ANY probability distribution `p` on `ℕ` with `p 0 = t` and mean `m` (assuming `0 ≤ t < 1`
and `m / (1 - t) > 1`),
`D_KL(p ‖ P_{A, m}) = D_KL(f^t ‖ P_{A, m}) + D_KL(p ‖ f^t)`. -/
theorem klDiv_pythagorean_fNat {A m t : ℝ} (hA : 0 < A) (_ht0 : 0 ≤ t) (ht1 : t < 1)
    (hm' : 0 < m / (1 - t) - 1)
    {p : ℕ → ℝ} (hp0 : p 0 = t)
    (hp_sum : Summable p) (hp_one : ∑' j : ℕ, p j = 1)
    (hp_m1 : Summable (fun j : ℕ => (j : ℝ) * p j)) (hp_mean : ∑' j : ℕ, (j : ℝ) * p j = m)
    (hp_kl_f : Summable (fun j : ℕ => if p j = 0 then 0 else p j * Real.log (p j / fNat A m t j))) :
    Summable (fun j : ℕ => if p j = 0 then 0 else p j * Real.log (p j / dgP A m j)) ∧
    klDiv p (dgP A m) = klDiv (fNat A m t) (dgP A m) + klDiv p (fNat A m t) := by
  set α : ℝ := dgTilt A (m / (1 - t) - 1) + 2 / A - dgTilt A m
  set β : ℝ := Real.log ((1 - t) * dgZ A (dgTilt A m) / dgZ A (dgTilt A (m / (1 - t) - 1))) -
    dgTilt A (m / (1 - t) - 1) - 1 / A
  -- On j = k + 1, p j * log(p j / dgP) = p j * log(p j / fNat) + α * j * p j + β * p j
  have hpoint_succ : ∀ k : ℕ,
      (if p (k + 1) = 0 then 0 else p (k + 1) * Real.log (p (k + 1) / dgP A m (k + 1))) =
      (if p (k + 1) = 0 then 0 else p (k + 1) * Real.log (p (k + 1) / fNat A m t (k + 1))) +
        (α * (((k + 1 : ℕ) : ℝ) * p (k + 1)) + β * p (k + 1)) := by
    intro k
    by_cases h0 : p (k + 1) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hfpos : 0 < fNat A m t (k + 1) := mul_pos (by linarith) (dgProb_pos hA _ k)
      have hqpos : 0 < dgP A m (k + 1) := dgProb_pos hA _ (k + 1)
      have hsplit : p (k + 1) / dgP A m (k + 1) =
          (p (k + 1) / fNat A m t (k + 1)) * (fNat A m t (k + 1) / dgP A m (k + 1)) := by
        field_simp [hfpos.ne', hqpos.ne']
      rw [hsplit, Real.log_mul (div_ne_zero h0 hfpos.ne') (div_pos hfpos hqpos).ne',
        log_fNat_div_dgP_succ hA ht1 k]
      dsimp [α, β]; ring
  have hsum_pq : Summable (fun j : ℕ => if p j = 0 then 0 else p j * Real.log (p j / dgP A m j)) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hpoint_succ]
    exact (hp_kl_f.comp_injective (add_left_injective 1)).add
      (((hp_m1.comp_injective (add_left_injective 1)).mul_left α).add
        ((hp_sum.comp_injective (add_left_injective 1)).mul_left β))
  refine ⟨hsum_pq, ?_⟩
  -- Compare both sides by splitting off j = 0!
  unfold klDiv
  rw [hsum_pq.tsum_eq_zero_add, (summable_kl_fNat_dgP (m := m) (t := t) hA ht1).tsum_eq_zero_add,
    hp_kl_f.tsum_eq_zero_add]
  -- At j = 0: p 0 = t = fNat 0, so p 0 * log(p 0 / fNat 0) = 0 and p 0 * log(p 0 / dgP 0) = fNat 0 * log(fNat 0 / dgP 0)!
  have h0_pf : (if p 0 = 0 then 0 else p 0 * Real.log (p 0 / fNat A m t 0)) = 0 := by
    have hf0 : fNat A m t 0 = t := rfl
    rw [hp0, hf0]
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht]
  have h0_eq : (if p 0 = 0 then 0 else p 0 * Real.log (p 0 / dgP A m 0)) =
      (if fNat A m t 0 = 0 then 0 else fNat A m t 0 * Real.log (fNat A m t 0 / dgP A m 0)) := by
    have hf0 : fNat A m t 0 = t := rfl
    rw [hp0, hf0]
  -- Compute ∑_{k ≥ 0} (α * (k+1) * p(k+1) + β * p(k+1)) = α * m + β * (1 - t)
  have hsum_p_tail : ∑' k : ℕ, p (k + 1) = 1 - t := by
    have hsp := hp_sum.tsum_eq_zero_add
    rw [hp_one, hp0] at hsp; linarith
  have hsum_mp_tail : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * p (k + 1) = m := by
    have hsp := hp_m1.tsum_eq_zero_add
    have hzero : ((0 : ℕ) : ℝ) * p 0 = 0 := by simp
    rw [hp_mean, hzero, zero_add] at hsp; exact hsp.symm
  have hsum_f_tail : ∑' k : ℕ, fNat A m t (k + 1) = 1 - t := by
    have hsp := (summable_fNat (m := m) (t := t) hA).tsum_eq_zero_add
    rw [tsum_fNat hA] at hsp
    change 1 = t + ∑' k : ℕ, fNat A m t (k + 1) at hsp
    linarith
  have hsum_mf_tail : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * fNat A m t (k + 1) = m := by
    have hsp := (summable_mul_fNat (m := m) (t := t) hA).tsum_eq_zero_add
    have hzero : ((0 : ℕ) : ℝ) * fNat A m t 0 = 0 := by simp
    rw [tsum_mul_fNat hA ht1 hm', hzero, zero_add] at hsp; exact hsp.symm
  have htail_f : ∑' k : ℕ, (if fNat A m t (k + 1) = 0 then 0 else
      fNat A m t (k + 1) * Real.log (fNat A m t (k + 1) / dgP A m (k + 1))) =
      α * m + β * (1 - t) := by
    have hrew : (fun k : ℕ => if fNat A m t (k + 1) = 0 then 0 else
        fNat A m t (k + 1) * Real.log (fNat A m t (k + 1) / dgP A m (k + 1))) =
        fun k : ℕ => α * (((k + 1 : ℕ) : ℝ) * fNat A m t (k + 1)) + β * fNat A m t (k + 1) := by
      funext k
      have hfpos : 0 < fNat A m t (k + 1) := mul_pos (by linarith) (dgProb_pos hA _ k)
      simp only [hfpos.ne', ↓reduceIte]
      rw [log_fNat_div_dgP_succ hA ht1 k]; dsimp [α, β]; ring
    have hs1 : Summable (fun k : ℕ => α * (((k + 1 : ℕ) : ℝ) * fNat A m t (k + 1))) :=
      ((summable_nat_add_iff 1).mpr (summable_mul_fNat (m := m) (t := t) hA)).mul_left α
    have hs2 : Summable (fun k : ℕ => β * fNat A m t (k + 1)) :=
      ((summable_nat_add_iff 1).mpr (summable_fNat (m := m) (t := t) hA)).mul_left β
    rw [hrew, Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left, hsum_mf_tail, hsum_f_tail]
  have htail_p : ∑' k : ℕ, (if p (k + 1) = 0 then 0 else p (k + 1) * Real.log (p (k + 1) / dgP A m (k + 1))) =
      (∑' k : ℕ, if p (k + 1) = 0 then 0 else p (k + 1) * Real.log (p (k + 1) / fNat A m t (k + 1))) +
        (α * m + β * (1 - t)) := by
    simp_rw [hpoint_succ]
    have hs0 : Summable (fun k : ℕ => if p (k + 1) = 0 then 0 else p (k + 1) * Real.log (p (k + 1) / fNat A m t (k + 1))) :=
      (summable_nat_add_iff 1).mpr hp_kl_f
    have hs1 : Summable (fun k : ℕ => α * (((k + 1 : ℕ) : ℝ) * p (k + 1))) :=
      ((summable_nat_add_iff 1).mpr hp_m1).mul_left α
    have hs2 : Summable (fun k : ℕ => β * p (k + 1)) :=
      ((summable_nat_add_iff 1).mpr hp_sum).mul_left β
    rw [Summable.tsum_add hs0 (hs1.add hs2), Summable.tsum_add hs1 hs2,
      tsum_mul_left, tsum_mul_left, hsum_mp_tail, hsum_p_tail]
  rw [h0_pf, h0_eq, htail_f, htail_p]
  ring

/-- Convexity of the single-term KL integrand `x ↦ x log (x / q)` on `[0, ∞)` for `q > 0`. -/
lemma kl_term_convex {q x y a b : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (if a * x + b * y = 0 then 0 else (a * x + b * y) * Real.log ((a * x + b * y) / q)) ≤
      a * (if x = 0 then 0 else x * Real.log (x / q)) +
        b * (if y = 0 then 0 else y * Real.log (y / q)) := by
  have hconv : ConvexOn ℝ (Ici 0) (fun u : ℝ => u * Real.log u) := Real.convexOn_mul_log
  have hstep := hconv.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hstep
  have hrew : ∀ u : ℝ, 0 ≤ u →
      (if u = 0 then 0 else u * Real.log (u / q)) = u * Real.log u - u * Real.log q := by
    intro u hu
    by_cases h0 : u = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [Real.log_div h0 hq.ne']; ring
  rw [hrew (a * x + b * y) (by positivity), hrew x hx, hrew y hy]
  linarith

/-- Monotonicity of `D_*(t) = klDiv (fNat A m t) (dgP A m)` on `[0, B]`:
`klDiv (fNat A m t) (dgP A m) ≤ klDiv (fNat A m 0) (dgP A m)` for all `0 ≤ t ≤ dgP A m 0`. -/
theorem klDiv_fNat_le_zero {A m t : ℝ} (hA : 0 < A) (hm1 : 1 < m)
    (ht0 : 0 ≤ t) (htB : t ≤ dgP A m 0) :
    klDiv (fNat A m t) (dgP A m) ≤ klDiv (fNat A m 0) (dgP A m) := by
  have hB_pos : 0 < dgP A m 0 := dgProb_pos hA _ 0
  have hB_lt1 : dgP A m 0 < 1 := by
    have h := (dgB_mem_Ioo (x := A - m) hA).2
    have heq : A - (A - m) = m := by ring
    unfold dgB at h; rwa [heq] at h
  have ht1 : t < 1 := lt_of_le_of_lt htB hB_lt1
  have hm' : 0 < m / (1 - t) - 1 := by
    have h1 : m ≤ m / (1 - t) := le_div_iff₀ (by linarith) |>.mpr (by nlinarith)
    linarith
  set lam : ℝ := t / dgP A m 0
  have hlam0 : 0 ≤ lam := div_nonneg ht0 hB_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hB_pos).mpr htB
  -- Mixture p_lam = (1 - lam) * fNat A m 0 + lam * dgP A m has p_lam 0 = t and mean m!
  let p : ℕ → ℝ := fun j => (1 - lam) * fNat A m 0 j + lam * dgP A m j
  have hdg_sum : Summable (dgP A m) := (summable_dgWeight hA _).div_const _
  have hdg_one : ∑' j : ℕ, dgP A m j = 1 := tsum_dgProb hA _
  have hp_nn : ∀ j, 0 ≤ p j := fun j =>
    add_nonneg (mul_nonneg (by linarith) (fNat_nonneg hA le_rfl zero_le_one j))
      (mul_nonneg hlam0 (dgProb_pos hA _ j).le)
  have hp0 : p 0 = t := by
    dsimp [p, fNat, lam]; field_simp [hB_pos.ne']; ring
  have hp_sum : Summable p := ((summable_fNat hA).mul_left _).add (hdg_sum.mul_left _)
  have hp_one : ∑' j : ℕ, p j = 1 := by
    dsimp [p]
    rw [Summable.tsum_add ((summable_fNat hA).mul_left _) (hdg_sum.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_fNat hA, hdg_one]; ring
  have hdg_m1 : Summable (fun j : ℕ => (j : ℝ) * dgP A m j) := by
    have hrew : (fun j : ℕ => (j : ℝ) * dgP A m j) =
        fun j : ℕ => ((j : ℝ) * dgWeight A (dgTilt A m) j) / dgZ A (dgTilt A m) := by
      funext j; unfold dgP dgProb; ring
    rw [hrew]; exact (summable_mul_dgWeight hA _).div_const _
  have hdg_mean : ∑' j : ℕ, (j : ℝ) * dgP A m j = m := by
    have hrew : (fun j : ℕ => (j : ℝ) * dgP A m j) =
        fun j : ℕ => ((j : ℝ) * dgWeight A (dgTilt A m) j) / dgZ A (dgTilt A m) := by
      funext j; unfold dgP dgProb; ring
    rw [hrew, tsum_div_const]
    exact dgMean_dgTilt hA (by linarith)
  have hp_m1 : Summable (fun j : ℕ => (j : ℝ) * p j) := by
    have hrew : (fun j : ℕ => (j : ℝ) * p j) =
        fun j : ℕ => (1 - lam) * ((j : ℝ) * fNat A m 0 j) + lam * ((j : ℝ) * dgP A m j) := by
      funext j; dsimp [p]; ring
    rw [hrew]; exact ((summable_mul_fNat hA).mul_left _).add (hdg_m1.mul_left _)
  have hp_mean : ∑' j : ℕ, (j : ℝ) * p j = m := by
    have hrew : (fun j : ℕ => (j : ℝ) * p j) =
        fun j : ℕ => (1 - lam) * ((j : ℝ) * fNat A m 0 j) + lam * ((j : ℝ) * dgP A m j) := by
      funext j; dsimp [p]; ring
    rw [hrew, Summable.tsum_add ((summable_mul_fNat hA).mul_left _) (hdg_m1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_fNat hA zero_lt_one (by linarith), hdg_mean]; ring
  -- Step 1: Convexity of KL gives klDiv p (dgP A m) ≤ (1 - lam) * klDiv (fNat A m 0) (dgP A m)
  -- First show summability of kl(p ‖ dgP) and kl(p ‖ fNat t)
  have hkl_p_dgP_le : ∀ j : ℕ,
      (if p j = 0 then 0 else p j * Real.log (p j / dgP A m j)) ≤
        (1 - lam) * (if fNat A m 0 j = 0 then 0 else fNat A m 0 j * Real.log (fNat A m 0 j / dgP A m j)) := by
    intro j
    have hcv := kl_term_convex (dgProb_pos hA (dgTilt A m) j)
      (fNat_nonneg (m := m) hA le_rfl zero_le_one j) (dgProb_pos hA (dgTilt A m) j).le
      (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
    have hself : (if dgProb A (dgTilt A m) j = 0 then 0
        else dgProb A (dgTilt A m) j * Real.log (dgProb A (dgTilt A m) j / dgProb A (dgTilt A m) j)) = 0 := by
      have hpos := dgProb_pos hA (dgTilt A m) j
      simp [hpos.ne']
    rw [hself, mul_zero, add_zero] at hcv
    exact hcv
  have hkl_p_dgP_ge : ∀ j : ℕ, p j - dgP A m j ≤
      (if p j = 0 then 0 else p j * Real.log (p j / dgP A m j)) :=
    fun j => kl_term_ge_sub (hp_nn j) (dgProb_pos hA _ j)
  have hsum_kl_p_dgP : Summable (fun j : ℕ => if p j = 0 then 0 else p j * Real.log (p j / dgP A m j)) := by
    -- Bounded below by p j - dgP j and above by (1 - lam) * kl_term(fNat 0, dgP), both summable!
    have hlow : Summable (fun j : ℕ => p j - dgP A m j) :=
      hp_sum.sub ((summable_dgWeight hA _).div_const _)
    have hup : Summable (fun j : ℕ => (1 - lam) *
        (if fNat A m 0 j = 0 then 0 else fNat A m 0 j * Real.log (fNat A m 0 j / dgP A m j))) :=
      (summable_kl_fNat_dgP hA zero_lt_one).mul_left _
    have hdiff_sum : Summable (fun j : ℕ =>
        (if p j = 0 then 0 else p j * Real.log (p j / dgP A m j)) - (p j - dgP A m j)) :=
      Summable.of_nonneg_of_le (fun j => by linarith [hkl_p_dgP_ge j])
        (fun j => by linarith [hkl_p_dgP_le j]) (hup.sub hlow)
    simpa using hdiff_sum.add hlow
  -- Deduce summability of kl(p ‖ fNat t) from hsum_kl_p_dgP and log_fNat_div_dgP_succ!
  have hsum_kl_p_f : Summable (fun j : ℕ => if p j = 0 then 0 else p j * Real.log (p j / fNat A m t j)) := by
    rw [← summable_nat_add_iff 1]
    set α : ℝ := dgTilt A (m / (1 - t) - 1) + 2 / A - dgTilt A m
    set β : ℝ := Real.log ((1 - t) * dgZ A (dgTilt A m) / dgZ A (dgTilt A (m / (1 - t) - 1))) -
      dgTilt A (m / (1 - t) - 1) - 1 / A
    have hrew : (fun k : ℕ => if p (k + 1) = 0 then 0 else p (k + 1) * Real.log (p (k + 1) / fNat A m t (k + 1))) =
        fun k : ℕ => (if p (k + 1) = 0 then 0 else p (k + 1) * Real.log (p (k + 1) / dgP A m (k + 1))) -
          (α * (((k + 1 : ℕ) : ℝ) * p (k + 1)) + β * p (k + 1)) := by
      funext k
      by_cases h0 : p (k + 1) = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hfpos : 0 < fNat A m t (k + 1) := mul_pos (by linarith) (dgProb_pos hA _ k)
        have hqpos : 0 < dgP A m (k + 1) := dgProb_pos hA _ (k + 1)
        have hsplit : p (k + 1) / dgP A m (k + 1) =
            (p (k + 1) / fNat A m t (k + 1)) * (fNat A m t (k + 1) / dgP A m (k + 1)) := by
          field_simp [hfpos.ne', hqpos.ne']
        rw [hsplit, Real.log_mul (div_ne_zero h0 hfpos.ne') (div_pos hfpos hqpos).ne',
          log_fNat_div_dgP_succ hA ht1 k]
        dsimp [α, β]; ring
    rw [hrew]
    exact (hsum_kl_p_dgP.comp_injective (add_left_injective 1)).sub
      (((hp_m1.comp_injective (add_left_injective 1)).mul_left α).add
        ((hp_sum.comp_injective (add_left_injective 1)).mul_left β))
  have hpyth := (klDiv_pythagorean_fNat hA ht0 ht1 hm' hp0 hp_sum hp_one hp_m1 hp_mean hsum_kl_p_f).2
  have hkl_pf_nn : 0 ≤ klDiv p (fNat A m t) := by
    apply klDiv_nonneg hp_nn (fNat_nonneg hA ht0 ht1.le) _ hp_sum (summable_fNat hA) hp_one (tsum_fNat hA) hsum_kl_p_f
    intro j hj
    cases j with
    | zero =>
      rw [hp0] at hj
      exact lt_of_le_of_ne ht0 (Ne.symm hj)
    | succ k => exact mul_pos (by linarith) (dgProb_pos hA _ k)
  have hconv_sum : klDiv p (dgP A m) ≤ (1 - lam) * klDiv (fNat A m 0) (dgP A m) := by
    unfold klDiv
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hkl_p_dgP_le hsum_kl_p_dgP ((summable_kl_fNat_dgP hA zero_lt_one).mul_left _)
  have hkl0_nn : 0 ≤ klDiv (fNat A m 0) (dgP A m) :=
    klDiv_nonneg (fNat_nonneg hA le_rfl zero_le_one) (fun j => (dgProb_pos hA _ j).le)
      (fun j _ => dgProb_pos hA _ j) (summable_fNat hA) hdg_sum
      (tsum_fNat hA) hdg_one (summable_kl_fNat_dgP hA zero_lt_one)
  nlinarith

/-- The equitable two-point probability law `eqDist m` supported on `{⌊m⌋₊, ⌊m⌋₊ + 1}` with mean `m`. -/
noncomputable def eqDist (m : ℝ) (j : ℕ) : ℝ :=
  if j = Nat.floor m then (Nat.floor m : ℝ) + 1 - m
  else if j = Nat.floor m + 1 then m - (Nat.floor m : ℝ)
  else 0

theorem eqDist_nonneg {m : ℝ} (hm : 0 ≤ m) (j : ℕ) : 0 ≤ eqDist m j := by
  unfold eqDist
  split_ifs
  · linarith [Nat.lt_floor_add_one m]
  · linarith [Nat.floor_le hm]
  · exact le_rfl

theorem eqDist_zero_of_ge_one {m : ℝ} (hm : 1 ≤ m) : eqDist m 0 = 0 := by
  unfold eqDist
  have hfl : 1 ≤ Nat.floor m := Nat.le_floor (by exact_mod_cast hm)
  have h1 : (0 : ℕ) ≠ Nat.floor m := by omega
  simp [h1]

theorem eqDist_support (m : ℝ) (j : ℕ) (hj : j ∉ ({Nat.floor m, Nat.floor m + 1} : Finset ℕ)) :
    eqDist m j = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  unfold eqDist
  simp [hj.1, hj.2]

theorem summable_eqDist (m : ℝ) : Summable (eqDist m) :=
  summable_of_ne_finset_zero (s := {Nat.floor m, Nat.floor m + 1}) (eqDist_support m)

theorem tsum_eqDist (m : ℝ) : ∑' j : ℕ, eqDist m j = 1 := by
  rw [tsum_eq_sum (s := {Nat.floor m, Nat.floor m + 1}) (eqDist_support m),
    Finset.sum_pair (by omega : Nat.floor m ≠ Nat.floor m + 1)]
  unfold eqDist
  have hne : Nat.floor m + 1 ≠ Nat.floor m := by omega
  simp only [↓reduceIte, hne]
  ring

theorem summable_mul_eqDist (m : ℝ) : Summable (fun j : ℕ => (j : ℝ) * eqDist m j) :=
  summable_of_ne_finset_zero (s := {Nat.floor m, Nat.floor m + 1}) fun j hj => by
    rw [eqDist_support m j hj, mul_zero]

theorem tsum_mul_eqDist (m : ℝ) : ∑' j : ℕ, (j : ℝ) * eqDist m j = m := by
  rw [tsum_eq_sum (s := {Nat.floor m, Nat.floor m + 1}) fun j hj => by
      rw [eqDist_support m j hj, mul_zero],
    Finset.sum_pair (by omega : Nat.floor m ≠ Nat.floor m + 1)]
  unfold eqDist
  have hne : Nat.floor m + 1 ≠ Nat.floor m := by omega
  simp only [↓reduceIte, hne]
  push_cast; ring

/-- **Quantitative Equitable Separation Positivity (`UPGRADES.md` §3):**
For EVERY `A > 0`, `m > 1`, and `0 ≤ t ≤ dgP A m 0`, the KL gap driving the equitable
chromatic separation `χ_eq - χ = Ω(n / L^3)` is strictly positive:
`klDiv (fNat A m t) (dgP A m) < klDiv (eqDist m) (dgP A m)`. -/
theorem equitable_kl_gap_pos {A m t : ℝ} (hA : 0 < A) (hm1 : 1 < m)
    (ht0 : 0 ≤ t) (htB : t ≤ dgP A m 0) :
    klDiv (fNat A m t) (dgP A m) < klDiv (eqDist m) (dgP A m) := by
  have hm0 : 0 ≤ m := by linarith
  have hkl_sum_ef : Summable (fun j : ℕ =>
      if eqDist m j = 0 then 0 else eqDist m j * Real.log (eqDist m j / fNat A m 0 j)) :=
    summable_of_ne_finset_zero (s := {Nat.floor m, Nat.floor m + 1}) fun j hj => by
      rw [eqDist_support m j hj]; simp
  have hpyth := (klDiv_pythagorean_fNat hA le_rfl zero_lt_one (by linarith)
    (eqDist_zero_of_ge_one hm1.le) (summable_eqDist m) (tsum_eqDist m)
    (summable_mul_eqDist m) (tsum_mul_eqDist m) hkl_sum_ef).2
  -- Show klDiv (eqDist m) (fNat A m 0) > 0 using witness j₀ = ⌊m⌋₊ + 2 where eqDist = 0 < fNat 0!
  set j₀ : ℕ := Nat.floor m + 2
  have heq_j0 : eqDist m j₀ = 0 := eqDist_support m j₀ (by simp [j₀])
  have hf_j0_pos : 0 < fNat A m 0 j₀ := by
    have hsucc : j₀ = (Nat.floor m + 1) + 1 := rfl
    rw [hsucc]
    change 0 < (1 - 0) * dgP A (m / (1 - 0) - 1) (Nat.floor m + 1)
    unfold dgP
    simpa using dgProb_pos hA _ (Nat.floor m + 1)
  have hpos_kl : 0 < klDiv (eqDist m) (fNat A m 0) := by
    apply klDiv_pos_of_ne (eqDist_nonneg hm0) (fNat_nonneg hA le_rfl zero_le_one) _
      (summable_eqDist m) (summable_fNat hA) (tsum_eqDist m) (tsum_fNat hA) hkl_sum_ef
      hf_j0_pos (by linarith)
    intro j hj
    cases j with
    | zero => exact absurd (eqDist_zero_of_ge_one hm1.le) hj
    | succ k =>
      change 0 < (1 - 0) * dgP A (m / (1 - 0) - 1) k
      unfold dgP
      simpa using dgProb_pos hA _ k
  have hmono := klDiv_fNat_le_zero hA hm1 ht0 htB
  linarith

/-! ### Part 2: Certified Downward Slope Jump at `x_c(2 / log 2)` (`UPGRADES.md` §3) -/

/-- **Certified Downward Slope Jump at `x_c(2 / log 2)` (`UPGRADES.md` §3):**
For every `x ∈ (0, 0.02905440)` (in particular at the unique critical phase `x_c(2 / log 2)`),
the transversality product satisfies `J_A'(B(x)) * B'(x) < 0.95` (hence `B'(x) < 0.95 / J_A'(B(x))`),
certifying the strict downward slope jump of `t(x) = min(B(x), t_p(x))` at `x_c`. -/
theorem critical_slope_jump_halfA {x : ℝ} (hx0 : 0 < x) (hx1 : x < 0.02905440) :
    let J' := deriv (packJ halfA) (dgB halfA x)
    let B' := dgB halfA x * (halfA - x) / dgVar halfA (dgTilt halfA (halfA - x))
    0 < J' ∧ 0 < B' ∧ J' * B' < 0.95 ∧ B' < 0.95 * (1 / J') := by
  have hA : 0 < halfA := by linarith [halfA_gt_2885]
  have hxA : x < halfA := by linarith [halfA_gt_2885]
  have hB := dgB_mem_Ioo (x := x) hA
  have hJ'_pos : 0 < deriv (packJ halfA) (dgB halfA x) := by
    rw [(hasDerivAt_packJ hB.1 hB.2).deriv]
    exact div_pos (mul_pos hA (neg_t_sub_log_one_sub_pos hB.1 hB.2)) (sq_pos_of_pos hB.1)
  have hB'_pos : 0 < dgB halfA x * (halfA - x) / dgVar halfA (dgTilt halfA (halfA - x)) :=
    div_pos (mul_pos hB.1 (by linarith)) (dgVar_pos hA _)
  -- Reuse the exact same bound as in packGap_strictAnti_halfA: J' * B' < 0.51 < 0.95!
  set α₂ : ℝ := 16441 / 2283
  set α₃ : ℝ := 184 / 25
  have hα₂_0 : 0 < α₂ := by positivity
  have hα₂_8 : α₂ ≤ 8 := by norm_num [α₂]
  have hα₃_0 : 0 < α₃ := by positivity
  have hα₃_8 : α₃ ≤ 8 := by norm_num [α₃]
  have ⟨hZ2_lo, _, _, hM2_hi⟩ := dgZ_dgM1_halfA_enclosure hα₂_0 hα₂_8
  have ⟨_, hZ3_hi, hM3_lo, _⟩ := dgZ_dgM1_halfA_enclosure hα₃_0 hα₃_8
  have hZ2_ge : (49.989424937 : ℝ) ≤ dgZ halfA (Real.log α₂) := by
    have hnum : (49.989424937 : ℝ) ≤ ∑ j ∈ Finset.range 12, halfATermLo α₂ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermLo, α₂]
      norm_num
    exact hnum.trans hZ2_lo
  have hM2_le : dgM1 halfA (Real.log α₂) ≤ 142.786577012 := by
    have hnum : (∑ j ∈ Finset.range 12, (j : ℝ) * halfATermHi α₂ j) +
        26 * (α₂ ^ 12 / (2 : ℝ) ^ 72) ≤ 142.786577012 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermHi, α₂]
      norm_num
    exact hM2_hi.trans hnum
  have hZ3_le : dgZ halfA (Real.log α₃) ≤ 53.22 := by
    have hnum : (∑ j ∈ Finset.range 12, halfATermHi α₃ j) + 2 * (α₃ ^ 12 / (2 : ℝ) ^ 72) ≤ 53.22 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermHi, α₃]
      norm_num
    exact hZ3_hi.trans hnum
  have hM3_ge : (153.63 : ℝ) ≤ dgM1 halfA (Real.log α₃) := by
    have hnum : (153.63 : ℝ) ≤ ∑ j ∈ Finset.range 12, (j : ℝ) * halfATermLo α₃ j := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, halfATermLo, α₃]
      norm_num
    exact hnum.trans hM3_lo
  have hmean2_lt : dgMean halfA (Real.log α₂) < halfA - 0.02905440 := by
    unfold dgMean
    have h1 : dgM1 halfA (Real.log α₂) / dgZ halfA (Real.log α₂) ≤
        142.786577012 / 49.989424937 := by
      calc
        dgM1 halfA (Real.log α₂) / dgZ halfA (Real.log α₂)
            ≤ 142.786577012 / dgZ halfA (Real.log α₂) :=
              div_le_div_of_nonneg_right hM2_le (dgZ_pos hA _).le
        _ ≤ 142.786577012 / 49.989424937 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hZ2_ge
    have hAlo := halfA_tight_bounds.1
    have hcmp : (142.786577012 : ℝ) / 49.989424937 <
        (2 : ℝ) / (6931471808 / 10 ^ 10) - 0.02905440 := by norm_num
    linarith
  have hmean3_gt : halfA < dgMean halfA (Real.log α₃) := by
    unfold dgMean
    have h1 : (153.63 : ℝ) / 53.22 ≤ dgM1 halfA (Real.log α₃) / dgZ halfA (Real.log α₃) := by
      calc
        (153.63 : ℝ) / 53.22 ≤ 153.63 / dgZ halfA (Real.log α₃) :=
          div_le_div_of_nonneg_left (by norm_num) (dgZ_pos hA _) hZ3_le
        _ ≤ dgM1 halfA (Real.log α₃) / dgZ halfA (Real.log α₃) :=
          div_le_div_of_nonneg_right hM3_ge (dgZ_pos hA _).le
    have hAhi := halfA_lt_2886
    have hcmp : (2.886 : ℝ) < 153.63 / 53.22 := by norm_num
    linarith
  set z := dgTilt halfA (halfA - x)
  have hz_lo : Real.log α₂ < z := by
    by_contra hc; push Not at hc
    have hle := (dgMean_strictMono_z hA).monotone hc
    rw [dgMean_dgTilt hA (by linarith)] at hle; linarith
  have hz_hi : z < Real.log α₃ := by
    by_contra hc; push Not at hc
    have hle := (dgMean_strictMono_z hA).monotone hc
    rw [dgMean_dgTilt hA (by linarith)] at hle; linarith
  have hZ_lo' : 49.98 < dgZ halfA z := by
    have := lt_of_le_of_lt hZ2_ge (dgZ_strictMono_z hA hz_lo); linarith
  have hZ_hi' : dgZ halfA z < 53.22 := lt_of_lt_of_le (dgZ_strictMono_z hA hz_hi) hZ3_le
  have hB_lt : dgB halfA x < 0.021 := by
    rw [dgB_eq_inv_dgZ]
    have h1 : (1 : ℝ) / dgZ halfA z < 1 / 49.98 := div_lt_div_of_pos_left one_pos (by norm_num) hZ_lo'
    have h2 : (1 : ℝ) / 49.98 < 0.021 := by norm_num
    linarith
  have hdJ_le : deriv (packJ halfA) (dgB halfA x) < 1.5 := by
    have h1 := packJ_deriv_le_inv hA hB.1 hB.2
    have h2 : halfA / (2 * (1 - dgB halfA x)) < 2.886 / (2 * (1 - 0.021)) := by
      calc
        halfA / (2 * (1 - dgB halfA x))
            < 2.886 / (2 * (1 - dgB halfA x)) :=
              div_lt_div_of_pos_right halfA_lt_2886 (by linarith [hB.2])
        _ < 2.886 / (2 * (1 - 0.021)) :=
              div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h3 : (2.886 : ℝ) / (2 * (1 - 0.021)) < 1.5 := by norm_num
    linarith
  have hvar_ge : (0.18 : ℝ) < dgVar halfA z := by
    have h2pt := dgVar_ge_two_point hA z (by decide : (2 : ℕ) ≠ 4)
    have hw2 : (12.9 : ℝ) < dgWeight halfA z 2 := by
      have hm : dgWeight halfA (Real.log α₂) 2 < dgWeight halfA z 2 := by
        unfold dgWeight; apply Real.exp_lt_exp.mpr; push_cast; linarith
      have hev := dgWeight_halfA_log_even hα₂_0 1
      norm_num [α₂] at hev; linarith
    have hw4 : (10.4 : ℝ) < dgWeight halfA z 4 := by
      have hm : dgWeight halfA (Real.log α₂) 4 < dgWeight halfA z 4 := by
        unfold dgWeight; apply Real.exp_lt_exp.mpr; push_cast; linarith
      have hev := dgWeight_halfA_log_even hα₂_0 2
      norm_num [α₂] at hev; linarith
    have hp2 : (12.9 : ℝ) / 53.22 < dgProb halfA z 2 := by
      unfold dgProb
      calc
        (12.9 : ℝ) / 53.22 < 12.9 / dgZ halfA z :=
          div_lt_div_of_pos_left (by norm_num) (dgZ_pos hA z) hZ_hi'
        _ < dgWeight halfA z 2 / dgZ halfA z := div_lt_div_of_pos_right hw2 (dgZ_pos hA z)
    have hp4 : (10.4 : ℝ) / 53.22 < dgProb halfA z 4 := by
      unfold dgProb
      calc
        (10.4 : ℝ) / 53.22 < 10.4 / dgZ halfA z :=
          div_lt_div_of_pos_left (by norm_num) (dgZ_pos hA z) hZ_hi'
        _ < dgWeight halfA z 4 / dgZ halfA z := div_lt_div_of_pos_right hw4 (dgZ_pos hA z)
    have hsq : (((2 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)) ^ 2 = 4 := by norm_num
    rw [hsq] at h2pt
    have hprod : (0.18 : ℝ) < 4 * ((12.9 : ℝ) / 53.22) * ((10.4 : ℝ) / 53.22) := by norm_num
    have hp2_nn : 0 ≤ (12.9 : ℝ) / 53.22 := by norm_num
    have hp4_nn : 0 ≤ (10.4 : ℝ) / 53.22 := by norm_num
    nlinarith
  have hB'_lt : dgB halfA x * (halfA - x) / dgVar halfA z < 0.021 * 2.886 / 0.18 := by
    have hnum : dgB halfA x * (halfA - x) < 0.021 * 2.886 := by
      have h1 : halfA - x < 2.886 := by linarith [halfA_lt_2886]
      nlinarith [hB.1]
    calc
      dgB halfA x * (halfA - x) / dgVar halfA z
          < (0.021 * 2.886) / dgVar halfA z := div_lt_div_of_pos_right hnum (by linarith)
      _ < (0.021 * 2.886) / 0.18 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hvar_ge
  have hprod_lt : deriv (packJ halfA) (dgB halfA x) *
      (dgB halfA x * (halfA - x) / dgVar halfA z) < 0.95 := by nlinarith
  refine ⟨hJ'_pos, hB'_pos, hprod_lt, ?_⟩
  rw [mul_one_div, lt_div_iff₀ hJ'_pos]
  linarith

/-! ### Part 3: Exact `r`-Layer Saddle Density Barriers (`UPGRADES.md` §4) -/

/-- The `r`-layer saddle density barrier `p_bar(r) = 1 - exp (-2 / r)`. -/
noncomputable def saddleBarrier (r : ℕ) : ℝ := 1 - Real.exp (-(2 : ℝ) / r)

/-- The density parameter `A(p) = -2 / log (1 - p)` for `p ∈ (0, 1)`. -/
noncomputable def densityA (p : ℝ) : ℝ := -2 / Real.log (1 - p)

theorem densityA_half : densityA (1 / 2) = halfA := by
  unfold densityA halfA
  have h1 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, Real.log_inv]
  ring

/-- **Exact `r`-Layer Saddle Barrier Equivalence (`UPGRADES.md` §4):**
For every `p ∈ (0, 1)` and `r ≥ 1`:
`r < A(p) ↔ p < 1 - exp (-2 / r)`, and equivalently
`(∀ x ∈ [0, 1], 0 < A(p) + 1 - r - x) ↔ p < 1 - exp (-2 / r)`. -/
theorem saddleBarrier_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) < densityA p ↔ p < saddleBarrier r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h1p : 0 < 1 - p := by linarith
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1p (by linarith)
  unfold densityA saddleBarrier
  have hstep1 : (r : ℝ) < -2 / Real.log (1 - p) ↔ -Real.log (1 - p) < 2 / (r : ℝ) := by
    rw [lt_div_iff_of_neg hlog_neg, lt_div_iff₀ hr_pos]
    constructor <;> intro h <;> linarith
  rw [hstep1]
  have hstep2 : -Real.log (1 - p) < 2 / (r : ℝ) ↔ -(2 : ℝ) / (r : ℝ) < Real.log (1 - p) := by
    rw [neg_div]
    constructor <;> intro h <;> linarith
  rw [hstep2, ← Real.exp_lt_exp, Real.exp_log h1p]
  constructor <;> intro h <;> linarith

theorem uniform_saddle_slack_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < densityA p + 1 - (r : ℝ) - x) ↔ p < saddleBarrier r := by
  rw [← saddleBarrier_iff hp0 hp1 hr]
  constructor
  · intro h
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    linarith
  · intro h x hx
    linarith [hx.2]

/-- Exact barrier ordering:
`1 - e^{-1/2} < 1 - e^{-2/3} < 1/2 < pMax < 1 - e^{-1} < 1 - e^{-2}`. -/
theorem saddleBarrier_ordering :
    saddleBarrier 4 < saddleBarrier 3 ∧
    saddleBarrier 3 < 1 / 2 ∧
    (1 : ℝ) / 2 < pMax ∧
    pMax < saddleBarrier 2 ∧
    saddleBarrier 2 < saddleBarrier 1 := by
  refine ⟨?_, ?_, pMax_gt_half, ?_, ?_⟩
  · unfold saddleBarrier; push_cast
    have h : Real.exp (-(2 : ℝ) / 3) < Real.exp (-(2 : ℝ) / 4) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  · unfold saddleBarrier; push_cast
    have hlog : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp : Real.exp (-Real.log 2) < Real.exp (-(2 : ℝ) / 3) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    linarith
  · unfold pMax saddleBarrier; push_cast
    have h : Real.exp (-(2 : ℝ) / 2) < Real.exp (-(100 : ℝ) / 143) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  · unfold saddleBarrier; push_cast
    have h : Real.exp (-(2 : ℝ) / 1) < Real.exp (-(2 : ℝ) / 2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith

/-- Explicit half-density saddle diagnostics (`UPGRADES.md` §4):
At `p = 1/2`, `r = 4` has strictly negative slack for EVERY `x ≥ 0`, while `r = 3`
has strictly positive slack iff `x < halfA - 2 ∈ (0.885, 0.886)`. -/
theorem half_density_saddle_diagnostics :
    (∀ x : ℝ, 0 ≤ x → halfA + 1 - 4 - x < 0) ∧
    (∀ x : ℝ, (0 < halfA + 1 - 3 - x ↔ x < halfA - 2)) ∧
    halfA - 2 ∈ Ioo (0.885 : ℝ) 0.886 := by
  refine ⟨fun x hx => by linarith [halfA_lt_2886], fun x => by constructor <;> intro h <;> linarith,
    ⟨by linarith [halfA_gt_2885], by linarith [halfA_lt_2886]⟩⟩

end ChiGnpPHalf
