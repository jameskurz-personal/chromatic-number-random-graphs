module

public import ChiGnpE2E.V3LargeSupplyBasic

/-!
# Large-Supply Regime: Planted Laplace Law, Tilted Normal Tail, and Count CLT

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Uniform asymptotic form of `V3LargeSupplyLaplace` in the regime `1 ≤ p log n ≤ 4`,
`μ_a > n / L^{50}`, at every typical edge count `M` (`V3LSTyp`):
* `v3ls_laplace_upper`, `v3ls_laplace_lower`: `139B` (18), up to a factor `exp (± ε)`;
* `v3ls_tilted_tail`: `139B` (19), the tilted planted normal law, uniformly over pairs of capped
  partitions whose distinct classes meet in at most two vertices;
* `v3ls_count_clt`: the central limit theorem for the number of independent `a`-sets;
* `v3ls_no_big_indep`: no independent set of size `a + 1`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical


/-! ### Part 1: Numeric Facts and Perturbation of `p` -/

/-- Numeric facts available once `L` is large. -/
structure V3LSNum (n : ℕ) (p : ℝ) : Prop where
  bd : V3LargeSupplyBounds n p
  p_pos : 0 < p
  p_ge : 1 / v3L n ≤ p
  p_le : p ≤ 4 / v3L n
  poly : (v3L n) ^ 200 ≤ Real.exp (v3L n / 100)
  small : (v3L n) ^ 3 ≤ Real.exp (v3L n / 1000)
  mu_pos : 0 < v3LSMu n p
  mu_le : v3LSMu n p ≤ n
  mu_lo : (n : ℝ) / (v3L n) ^ 50 < v3LSMu n p

theorem v3ls_num_exists : ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSNum n p := by
  obtain ⟨X, hX⟩ := v3ls_poly_le_exp 1 200 (c := 1 / 100) (ε := 1) (by norm_num) one_pos
  obtain ⟨Y, hY⟩ := v3ls_poly_le_exp 1 3 (c := 1 / 1000) (ε := 1) (by norm_num) one_pos
  refine ⟨max (10 ^ 6) (max X Y), le_max_left _ _, fun n p h => ?_⟩
  have h6 := h.basic (le_max_left _ _)
  have hx := hX (v3L n) (((le_max_left _ _).trans (le_max_right _ _)).trans h.L_ge)
  have hy := hY (v3L n) (((le_max_right _ _).trans (le_max_right _ _)).trans h.L_ge)
  rw [one_mul, one_mul] at hx hy
  exact ⟨h.bounds (le_max_left _ _), h6.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1,
    by rwa [show v3L n / 100 = 1 / 100 * v3L n by ring],
    by rwa [show v3L n / 1000 = 1 / 1000 * v3L n by ring],
    h6.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2, h.mu_lo⟩

theorem v3ls_one_sub_pow {p : ℝ} (hp : p < 1) (m : ℕ) :
    (1 - p) ^ m = Real.exp (-(v3q p) * (m : ℝ)) := by
  rw [v3q, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith)]

theorem V3LSNum.L_pos {n : ℕ} {p : ℝ} (h : V3LSNum n p) : 0 < v3L n := by
  linarith [h.bd.L_ge]

theorem V3LSNum.n_pos {n : ℕ} {p : ℝ} (h : V3LSNum n p) : (0 : ℝ) < n := by
  rw [← v3ls_exp_L h.L_pos]; exact Real.exp_pos _

theorem V3LSNum.a_facts {n : ℕ} {p : ℝ} (h : V3LSNum n p) :
    (1000 : ℝ) ≤ (v3ACut n p : ℝ) ∧ (v3L n) ^ 2 / 4 ≤ (v3ACut n p : ℝ)
      ∧ (v3ACut n p : ℝ) ≤ (v3L n) ^ 3
      ∧ (v3ACut n p : ℝ) ≤ Real.exp (v3L n / 1000)
      ∧ (199 / 100 : ℝ) * v3L n ≤ v3q p * (v3ACut n p : ℝ)
      ∧ v3q p * (v3ACut n p : ℝ) ≤ 2 * v3L n := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  have hq0 : 0 < v3q p := lt_of_lt_of_le (by positivity) h.bd.q_lo
  have ha3 : (v3ACut n p : ℝ) ≤ (v3L n) ^ 3 := by
    refine h.bd.a_nat_hi.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (v3L n))]
  have hH : 0 < v3H p := one_div_pos.mpr hq0
  have hqH : v3q p * v3H p = 1 := by unfold v3H; field_simp
  refine ⟨by exact_mod_cast h.bd.a_nat_lo, ?_, ha3, ha3.trans h.small, ?_, ?_⟩
  · have h1 := h.bd.a_lo
    have h2 := h.bd.s0_range_lo
    nlinarith
  · have h1 := h.bd.exp_neg_qa_le
    have h2 : 20 * (v3ACut n p : ℝ) * (v3L n) ^ 50 ≤ Real.exp (v3L n / 100) := by
      refine le_trans ?_ h.poly
      have h3 : 20 * (v3ACut n p : ℝ) * (v3L n) ^ 50 ≤ (v3L n) * (v3L n) ^ 3 * (v3L n) ^ 50 := by
        gcongr; linarith
      refine h3.trans ?_
      rw [show v3L n * v3L n ^ 3 * v3L n ^ 50 = v3L n ^ 54 by ring]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : Real.exp (-(v3q p) * (v3ACut n p : ℝ)) ≤ Real.exp (v3L n / 100 - 2 * v3L n) := by
      refine h1.trans ?_
      rw [Real.exp_sub, show 2 * v3L n = v3L n + v3L n by ring, Real.exp_add, v3ls_exp_L hLp, ← sq]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    have h5 := Real.exp_le_exp.mp h4
    linarith
  · have hlog : 2 ≤ Real.log (v3L n) := by
      rw [Real.le_log_iff_exp_le hLp]
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h10 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h10]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
      norm_num at this ⊢; linarith
    have h1 := h.bd.a_hi
    have h2 := h.bd.s0_hi
    have hq1 : v3q p ≤ 1 / 4 := h.bd.q_hi.trans (by rw [div_le_iff₀ hLp]; linarith)
    have h3 : v3q p * (v3ACut n p : ℝ)
        ≤ v3q p * (2 * v3H p * (v3L n - 2 * Real.log (v3L n) + 2) + 2 * v3H p + 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0.le
    have h4 : v3q p * (2 * v3H p * (v3L n - 2 * Real.log (v3L n) + 2) + 2 * v3H p + 4)
        = 2 * (v3q p * v3H p) * (v3L n - 2 * Real.log (v3L n) + 2) + 2 * (v3q p * v3H p) + 4 * v3q p := by ring
    rw [h4, hqH] at h3
    linarith

/-- `exp (-c L) ≤ 1 / L^10`-style smallness. -/
theorem V3LSNum.exp_small {n : ℕ} {p : ℝ} (h : V3LSNum n p) {c : ℝ} (hc : (1 / 100 : ℝ) ≤ c) :
    Real.exp (-c * v3L n) ≤ 1 / (v3L n) ^ 200 := by
  have hLp := h.L_pos
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (-c * v3L n) * v3L n ^ 200 ≤ Real.exp (-c * v3L n) * Real.exp (v3L n / 100) :=
        mul_le_mul_of_nonneg_left h.poly (Real.exp_pos _).le
    _ = Real.exp (-c * v3L n + v3L n / 100) := (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

theorem V3LSNum.near {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) :
    1 / (2 * v3L n) ≤ p' ∧ p' ≤ 5 / v3L n ∧ p' ≤ 1 / 1000
      ∧ |v3q p' - v3q p| ≤ 2 * Real.exp (-(7 / 10) * v3L n) := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  have hs := h.exp_small (c := 7 / 10) (by norm_num)
  have hs2 : 1 / (v3L n) ^ 200 ≤ 1 / (2 * v3L n) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h2 : (v3L n) ^ 2 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hab := abs_le.mp hp'
  have h1 : 1 / v3L n = 2 * (1 / (2 * v3L n)) := by field_simp
  have h4 : 4 / v3L n = 8 * (1 / (2 * v3L n)) := by field_simp; norm_num
  have h5 : 5 / v3L n = 10 * (1 / (2 * v3L n)) := by field_simp; norm_num
  have h0 : 0 < 1 / (2 * v3L n) := by positivity
  have hlo : 1 / (2 * v3L n) ≤ p' := by linarith [h.p_ge]
  have hhi : p' ≤ 5 / v3L n := by linarith [h.p_le]
  have hhi2 : p' ≤ 1 / 1000 := hhi.trans (by rw [div_le_div_iff₀ hLp (by norm_num)]; linarith)
  have hp2 : p ≤ 1 / 1000 := h.p_le.trans (by rw [div_le_div_iff₀ hLp (by norm_num)]; linarith)
  refine ⟨hlo, hhi, hhi2, ?_⟩
  have hx : 0 < 1 - p := by linarith
  have hy : 0 < 1 - p' := by linarith
  have key : ∀ x y : ℝ, x ≤ 1 / 1000 → y ≤ 1 / 1000 → |y - x| ≤ Real.exp (-(7 / 10) * v3L n) →
      Real.log (1 - x) - Real.log (1 - y) ≤ 2 * Real.exp (-(7 / 10) * v3L n) := by
    intro x y hx hy hxy
    have hx' : 0 < 1 - x := by linarith
    have hy' : 0 < 1 - y := by linarith
    rw [← Real.log_div hx'.ne' hy'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hy'.ne', div_le_iff₀ hy']
    nlinarith [(abs_le.mp hxy).2, Real.exp_pos (-(7 / 10) * v3L n)]
  unfold v3q
  rw [abs_le]
  constructor
  · have := key p' p hhi2 hp2 (by rwa [abs_sub_comm]); linarith
  · have := key p p' hp2 hhi2 hp'; linarith

theorem V3LSNum.near_q {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) :
    0 < v3q p' ∧ v3q p' ≤ 5 / v3L n ∧ v3q p' ≤ 1 / 1000
      ∧ (198 / 100 : ℝ) * v3L n ≤ v3q p' * (v3ACut n p : ℝ)
      ∧ v3q p' * (v3ACut n p : ℝ) ≤ (201 / 100 : ℝ) * v3L n
      ∧ |v3q p' * (v3ACut n p : ℝ) - v3q p * (v3ACut n p : ℝ)| ≤ 1 / 1000 := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near hp'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h.a_facts
  have hp0 : 0 < p' := lt_of_lt_of_le (by positivity) hlo
  have hq0 : 0 < v3q p' := v3q_pos hp0 (by linarith)
  have hs := h.exp_small (c := 7 / 10) (by norm_num)
  have hq5 : v3q p' ≤ 5 / v3L n := by
    have h1 : 1 / (v3L n) ^ 200 ≤ 1 / (1000 * v3L n) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h2 : (v3L n) ^ 2 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : (5 : ℝ) / v3L n = 401 / 100 / v3L n + 990 * (1 / (1000 * v3L n)) := by field_simp; norm_num
    have h3 : 0 < 1 / (1000 * v3L n) := by positivity
    linarith [(abs_le.mp hq).2, h.bd.q_hi]
  have hd : |v3q p' * (v3ACut n p : ℝ) - v3q p * (v3ACut n p : ℝ)| ≤ 1 / 1000 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (v3ACut n p : ℝ) by positivity)]
    calc |v3q p' - v3q p| * (v3ACut n p : ℝ)
        ≤ (2 * Real.exp (-(7 / 10) * v3L n)) * Real.exp (v3L n / 1000) := by gcongr
      _ = 2 * Real.exp (-(699 / 1000) * v3L n) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 2 * (1 / (v3L n) ^ 200) := by gcongr; exact h.exp_small (by norm_num)
      _ ≤ 1 / 1000 := by
        have h2 : (v3L n) ^ 1 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨hq0, hq5, hq5.trans (by rw [div_le_div_iff₀ hLp (by norm_num)]; linarith), ?_, ?_, hd⟩
  · linarith [(abs_le.mp hd).1]
  · linarith [(abs_le.mp hd).2]

theorem V3LSNum.mu_near {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) :
    |v3Mu n p' (v3ACut n p) - v3LSMu n p| ≤ Real.exp ((31 / 100) * v3L n)
      ∧ v3Mu n p' (v3ACut n p) ≤ 2 * n := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near hp'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h.a_facts
  have hp2 : p ≤ 1 / 1000 := h.p_le.trans (by rw [div_le_div_iff₀ hLp (by norm_num)]; linarith)
  set a := v3ACut n p
  set κ : ℝ := (v3q p - v3q p') * (a.choose 2 : ℝ)
  have hmu : v3Mu n p' a = v3LSMu n p * Real.exp κ := by
    unfold v3LSMu v3Mu
    rw [v3ls_one_sub_pow (by linarith) , v3ls_one_sub_pow (by linarith), mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [κ, a]; ring
  have hB : (a.choose 2 : ℝ) ≤ (a : ℝ) ^ 2 / 2 := by rw [choose_two_cast]; nlinarith
  have hκ : |κ| ≤ Real.exp (-(698 / 1000) * v3L n) := by
    dsimp only [κ]
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (a.choose 2 : ℝ) by positivity), abs_sub_comm]
    calc |v3q p' - v3q p| * (a.choose 2 : ℝ)
        ≤ (2 * Real.exp (-(7 / 10) * v3L n)) * ((Real.exp (v3L n / 1000)) ^ 2 / 2) := by
          have : (a.choose 2 : ℝ) ≤ (Real.exp (v3L n / 1000)) ^ 2 / 2 := hB.trans (by gcongr)
          gcongr
      _ = Real.exp (-(7 / 10) * v3L n) * (Real.exp (v3L n / 1000) * Real.exp (v3L n / 1000)) := by ring
      _ = Real.exp (-(698 / 1000) * v3L n) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hκ1 : Real.exp (-(698 / 1000) * v3L n) ≤ 1 / 2 := by
    refine (h.exp_small (by norm_num)).trans ?_
    have h2 : (v3L n) ^ 1 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp := Real.abs_exp_sub_one_le (x := κ) (by linarith)
  have hkey : |v3Mu n p' a - v3LSMu n p| ≤ v3LSMu n p * (2 * |κ|) := by
    rw [hmu, show v3LSMu n p * Real.exp κ - v3LSMu n p = v3LSMu n p * (Real.exp κ - 1) by ring,
      abs_mul, abs_of_pos h.mu_pos]
    exact mul_le_mul_of_nonneg_left hexp h.mu_pos.le
  constructor
  · refine hkey.trans ?_
    calc v3LSMu n p * (2 * |κ|) ≤ (n : ℝ) * (2 * Real.exp (-(698 / 1000) * v3L n)) :=
          mul_le_mul h.mu_le (by linarith) (by positivity) h.n_pos.le
      _ = 2 * Real.exp ((302 / 1000) * v3L n) := by
          rw [← v3ls_exp_L hLp, mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((8 / 1000) * v3L n) * Real.exp ((302 / 1000) * v3L n) := by
          gcongr
          have := Real.add_one_le_exp ((8 / 1000) * v3L n); linarith
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · have h1 := (abs_le.mp hkey).2
    have h2 : v3LSMu n p * (2 * |κ|) ≤ v3LSMu n p * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) h.mu_pos.le
    linarith [h.mu_le]


/-! ### Part 2: Janson Overlap Sum and Forced-Pair Excess Near `p` -/

/-- Size facts comparing `a` with `n`. -/
theorem V3LSNum.size {n : ℕ} {p : ℝ} (h : V3LSNum n p) :
    2 * v3ACut n p + 2 < n ∧ 4 * (v3ACut n p) ^ 4 ≤ n ∧ (n : ℝ) / 2 ≤ ((n - 2 * v3ACut n p : ℕ) : ℝ)
      ∧ (n : ℝ) / 2 ≤ ((n - v3ACut n p : ℕ) : ℝ) ∧ 16 * (v3ACut n p : ℝ) ≤ n := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h.a_facts
  have hbig : (v3ACut n p : ℝ) ^ 4 * 16 ≤ n := by
    rw [← v3ls_exp_L hLp]
    have h1 : (16 : ℝ) ≤ Real.exp (v3L n / 100) := by
      have := Real.add_one_le_exp (v3L n / 100); linarith
    calc (v3ACut n p : ℝ) ^ 4 * 16 ≤ (Real.exp (v3L n / 1000)) ^ 4 * Real.exp (v3L n / 100) := by gcongr
      _ = Real.exp ((4 : ℕ) * (v3L n / 1000) + v3L n / 100) := by rw [Real.exp_add, Real.exp_natCast_mul]
      _ ≤ Real.exp (v3L n) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h16 : 16 * (v3ACut n p : ℝ) ≤ n := by
    have : (v3ACut n p : ℝ) ^ 1 ≤ (v3ACut n p : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hnat : 16 * v3ACut n p ≤ n := by exact_mod_cast h16
  have ha1' : 1000 ≤ v3ACut n p := h.bd.a_nat_lo
  refine ⟨by omega, ?_, ?_, ?_, h16⟩
  · have : (4 : ℝ) * (v3ACut n p : ℝ) ^ 4 ≤ n := by nlinarith [show (0 : ℝ) ≤ (v3ACut n p : ℝ) ^ 4 by positivity]
    exact_mod_cast this
  · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  · rw [Nat.cast_sub (by omega)]; linarith

theorem V3LSNum.pow_a_le {n : ℕ} {p : ℝ} (h : V3LSNum n p) (c : ℝ) (k j : ℕ) (hc : c ≤ v3L n) :
    c * (v3ACut n p : ℝ) ^ k * (v3L n) ^ j ≤ (v3L n) ^ (1 + 3 * k + j) := by
  have hLp := h.L_pos
  have ha := h.a_facts.2.2.1
  calc c * (v3ACut n p : ℝ) ^ k * (v3L n) ^ j ≤ v3L n * ((v3L n) ^ 3) ^ k * (v3L n) ^ j := by gcongr
    _ = _ := by rw [← pow_mul, pow_add, pow_add, pow_one]

/-- `exp (-q' (a - 1)) ≤ 40 a L^50 / n²` near `p`. -/
theorem V3LSNum.top_decay {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) :
    Real.exp (-(v3q p') * ((v3ACut n p : ℝ) - 5)) ≤ 40 * (v3ACut n p : ℝ) * (v3L n) ^ 50 / (n : ℝ) ^ 2 := by
  obtain ⟨hq0, hq5, hq1, hqa, hqa', hd⟩ := h.near_q hp'
  have h2 : Real.exp (-(v3q p') * ((v3ACut n p : ℝ) - 5))
      = Real.exp (-(v3q p) * (v3ACut n p : ℝ))
        * Real.exp (-(v3q p' * (v3ACut n p : ℝ) - v3q p * (v3ACut n p : ℝ)) + 5 * v3q p') := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(v3q p' * (v3ACut n p : ℝ) - v3q p * (v3ACut n p : ℝ)) + 5 * v3q p') ≤ 2 := by
    refine (Real.exp_le_exp.mpr (show _ ≤ (1 / 2 : ℝ) by linarith [(abs_le.mp hd).1])).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  rw [h2]
  calc _ ≤ (20 * (v3ACut n p : ℝ) * (v3L n) ^ 50 / (n : ℝ) ^ 2) * 2 :=
        mul_le_mul h.bd.exp_neg_qa_le h3 (Real.exp_pos _).le (by have := h.L_pos; positivity)
    _ = _ := by ring

theorem V3LSNum.delta_le {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) (H₀ : Finset (Finset (Fin n))) :
    jansonDelta (extraIndepEdgeFamily n (v3ACut n p) H₀) p' ≤ (v3L n) ^ 60 := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  have hn := h.n_pos
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near hp'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h.a_facts
  obtain ⟨hq0, hq5, hq1, hqa, hqa', hd⟩ := h.near_q hp'
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := h.size
  have hmu := h.mu_near hp'
  have htop := h.top_decay hp'
  have hp0 : 0 < p' := lt_of_lt_of_le (by positivity) hlo
  set a := v3ACut n p
  have haN : 1000 ≤ a := h.bd.a_nat_lo
  have hnexp : (n : ℝ) = Real.exp (v3L n) := (v3ls_exp_L hLp).symm
  have hloga : Real.log (a : ℝ) ≤ v3L n / 1000 := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact ha4
  have hq' : -Real.log (1 - p') = v3q p' := rfl
  refine (jansonDelta_extraIndepEdgeFamily_le (by omega) hp0.le (by linarith) H₀).trans ?_
  have hn2a : (0 : ℝ) < ((n - 2 * a : ℕ) : ℝ) := by linarith
  have hB := indepSet_overlap_sum_bound (n := n) (a := a) (p := p') (by omega) (by omega) hp0 (by linarith)
    (by
      rw [hq']
      have he1 : Real.exp (v3q p' * ((a : ℝ) / 3)) ≤ Real.exp ((67 / 100) * v3L n) :=
        Real.exp_le_exp.mpr (by linarith)
      calc (a : ℝ) ^ 2 / ((n - 2 * a : ℕ) : ℝ) * Real.exp (v3q p' * ((a : ℝ) / 3))
          ≤ (Real.exp (v3L n / 1000)) ^ 2 / ((n : ℝ) / 2) * Real.exp ((67 / 100) * v3L n) := by
            gcongr
        _ = 2 * Real.exp (-(328 / 1000) * v3L n) := by
            rw [hnexp, ← Real.exp_natCast_mul, div_div_eq_mul_div, div_mul_eq_mul_div,
              mul_right_comm, ← Real.exp_add, mul_comm, mul_div_assoc, ← Real.exp_sub]
            congr 2; push_cast; ring
        _ ≤ 2 * (1 / (v3L n) ^ 200) := by gcongr; exact h.exp_small (by norm_num)
        _ ≤ 1 / 4 := by
            have h2 : (v3L n) ^ 1 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    (by
      rw [hq', ge_iff_le]
      have he1 : Real.exp ((1301 / 1000) * v3L n) ≤ Real.exp (v3q p' * (2 * (a : ℝ) / 3)) :=
        Real.exp_le_exp.mpr (by linarith)
      calc (4 : ℝ) ≤ Real.exp ((3 / 10) * v3L n) := by
            have := Real.add_one_le_exp ((3 / 10) * v3L n); linarith
        _ = 1 / (Real.exp (v3L n / 1000) * n) * Real.exp ((1301 / 1000) * v3L n) := by
            rw [hnexp, ← Real.exp_add, one_div, ← Real.exp_neg, ← Real.exp_add]; ring_nf
        _ ≤ 1 / ((a : ℝ) * (n : ℝ)) * Real.exp (v3q p' * (2 * (a : ℝ) / 3)) := by
            gcongr)
    (by
      intro r hr1 hr2
      rw [hq']
      have hr1' : (a : ℝ) / 3 - 1 ≤ r := by
        have : a ≤ 3 * r + 3 := by omega
        have : (a : ℝ) ≤ 3 * r + 3 := by exact_mod_cast this
        linarith
      have hr2' : (r : ℝ) ≤ 2 * a / 3 := by
        have : 3 * r ≤ 2 * a := by omega
        have : (3 : ℝ) * r ≤ 2 * a := by exact_mod_cast this
        linarith
      have hra : r ≤ a := by omega
      have h1 := choose_sub_div_choose_le (n := n) (a := a) (c := a) (s := r) hra (by omega)
      have h2 : (a.choose r : ℝ) ≤ Real.exp a := by
        calc (a.choose r : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast Nat.choose_le_two_pow a r
          _ ≤ (Real.exp 1) ^ a := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
          _ = Real.exp a := by rw [← Real.exp_natCast_mul, mul_one]
      have h3 : (a : ℝ) / ((n - a : ℕ) : ℝ) ≤ Real.exp (-(998 / 1000) * v3L n) := by
        calc (a : ℝ) / ((n - a : ℕ) : ℝ) ≤ Real.exp (v3L n / 1000) / ((n : ℝ) / 2) := by gcongr
          _ = 2 * Real.exp (-(999 / 1000) * v3L n) := by
            rw [hnexp, div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]; ring_nf
          _ ≤ Real.exp ((1 / 1000) * v3L n) * Real.exp (-(999 / 1000) * v3L n) := by
            gcongr; have := Real.add_one_le_exp ((1 / 1000) * v3L n); linarith
          _ = _ := by rw [← Real.exp_add]; ring_nf
      have h4 : (r.choose 2 : ℝ) ≤ (r : ℝ) * ((a : ℝ) / 3) := by
        rw [choose_two_cast]; nlinarith [show (0 : ℝ) ≤ r by positivity]
      have hr0 : (0 : ℝ) ≤ r := by positivity
      have hqr : v3q p' * (r.choose 2 : ℝ) ≤ (r : ℝ) * ((67 / 100) * v3L n) := by
        calc v3q p' * (r.choose 2 : ℝ) ≤ v3q p' * ((r : ℝ) * ((a : ℝ) / 3)) := by gcongr
          _ = (r : ℝ) * (v3q p' * a / 3) := by ring
          _ ≤ _ := by gcongr; linarith
      calc (a.choose r : ℝ) * ((n - a).choose (a - r) : ℝ) / (n.choose a : ℝ)
              * Real.exp (v3q p' * (r.choose 2 : ℝ))
          = (a.choose r : ℝ) * (((n - a).choose (a - r) : ℝ) / (n.choose a : ℝ))
              * Real.exp (v3q p' * (r.choose 2 : ℝ)) := by ring
        _ ≤ Real.exp a * (Real.exp (-(998 / 1000) * v3L n)) ^ r
              * Real.exp ((r : ℝ) * ((67 / 100) * v3L n)) := by
            gcongr
            exact h1.trans (pow_le_pow_left₀ (by positivity) h3 r)
        _ = Real.exp ((a : ℝ) - (328 / 1000) * (r * v3L n)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(2 * v3L n)) := by
            apply Real.exp_le_exp.mpr
            have h5 : ((a : ℝ) / 3 - 1) * v3L n ≤ r * v3L n := by gcongr
            have h6 : (a : ℝ) * 10 ^ 6 ≤ a * v3L n := by gcongr
            have h7 : 1000 * v3L n ≤ a * v3L n := by gcongr
            linarith
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [hnexp, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]; norm_num
        _ ≤ (a : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
            gcongr; exact one_le_pow₀ (by linarith))
  refine hB.trans ?_
  rw [hq']
  change 4 * (v3Mu n p' a) ^ 2 * _ * _ + 4 * (v3Mu n p' a) * _ * _ * _ + _ * (v3Mu n p' a) ^ 2 * _ ≤ _
  have hmu0 : 0 ≤ v3Mu n p' a := v3Mu_nonneg n a (by linarith)
  have hq2 : Real.exp (v3q p') ≤ 2 := by
    refine (Real.exp_le_exp.mpr (show _ ≤ (1 / 2 : ℝ) by linarith)).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have t1 : 4 * (v3Mu n p' a) ^ 2 * ((a : ℝ) ^ 4 / ((n - 2 * a : ℕ) : ℝ) ^ 2) * Real.exp (v3q p')
      ≤ 128 * (a : ℝ) ^ 4 := by
    calc _ ≤ 4 * (2 * (n : ℝ)) ^ 2 * ((a : ℝ) ^ 4 / ((n : ℝ) / 2) ^ 2) * 2 := by gcongr; exact hmu.2
      _ = _ := by field_simp; ring
  have hpw : (1 - p') ^ (a - 1) ≤ 40 * (a : ℝ) * (v3L n) ^ 50 / (n : ℝ) ^ 2 := by
    rw [v3ls_one_sub_pow (by linarith)]
    refine (Real.exp_le_exp.mpr ?_).trans htop
    rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
  have t2 : 4 * (v3Mu n p' a) * (a : ℝ) * (n : ℝ) * (1 - p') ^ (a - 1)
      ≤ 320 * (a : ℝ) ^ 2 * (v3L n) ^ 50 := by
    calc _ ≤ 4 * (2 * (n : ℝ)) * (a : ℝ) * (n : ℝ) * (40 * (a : ℝ) * (v3L n) ^ 50 / (n : ℝ) ^ 2) := by
          have : 0 ≤ (1 - p') ^ (a - 1) := pow_nonneg (by linarith) _
          gcongr; exact hmu.2
      _ = _ := by field_simp; ring
  have t3 : (a : ℝ) * (v3Mu n p' a) ^ 2 * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) ≤ 4 * (a : ℝ) ^ 5 := by
    calc _ ≤ (a : ℝ) * (2 * (n : ℝ)) ^ 2 * ((a : ℝ) ^ 4 / (n : ℝ) ^ 2) := by gcongr; exact hmu.2
      _ = _ := by field_simp; ring
  have p1 := h.pow_a_le 128 4 0 (by linarith)
  have p2 := h.pow_a_le 320 2 50 (by linarith)
  have p3 := h.pow_a_le 4 5 0 (by linarith)
  have mono : ∀ j : ℕ, j ≤ 57 → (v3L n) ^ j ≤ (v3L n) ^ 57 := fun j hj => pow_le_pow_right₀ (by linarith) hj
  have m1 := mono (1 + 3 * 4 + 0) (by norm_num)
  have m2 := mono (1 + 3 * 2 + 50) (by norm_num)
  have m3 := mono (1 + 3 * 5 + 0) (by norm_num)
  have m4 : 3 * (v3L n) ^ 57 ≤ (v3L n) ^ 60 := by
    calc 3 * (v3L n) ^ 57 ≤ (v3L n) ^ 1 * (v3L n) ^ 57 := by gcongr; linarith
      _ = (v3L n) ^ 58 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [pow_zero, mul_one] at p1 p3
  linarith


theorem V3LSNum.dom {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) :
    ∀ t : ℕ, 2 ≤ t → t ≤ (9 * v3ACut n p) / 20 →
      (((v3ACut n p : ℝ) ^ 2 / ((n - v3ACut n p : ℕ) : ℝ)) * Real.exp (-Real.log (1 - p') * ((t - 1 : ℕ) : ℝ))) ^ t
        ≤ 4 * (v3ACut n p : ℝ) ^ 4 / ((n - v3ACut n p : ℕ) : ℝ) ^ 2 := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  have hn := h.n_pos
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near hp'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h.a_facts
  obtain ⟨hq0, hq5, hq1, hqa, hqa', hd⟩ := h.near_q hp'
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := h.size
  have hp0 : 0 < p' := lt_of_lt_of_le (by positivity) hlo
  set a := v3ACut n p
  have haN : 1000 ≤ a := h.bd.a_nat_lo
  have hnexp : (n : ℝ) = Real.exp (v3L n) := (v3ls_exp_L hLp).symm
  have ha0 : (0 : ℝ) < a := by linarith
  have hloga : Real.log (a : ℝ) ≤ v3L n / 1000 := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact ha4
  have hlogan : Real.log ((a : ℝ) * n) ≤ (1001 / 1000) * v3L n := by
    rw [Real.log_mul ha0.ne' hn.ne']; change _ + v3L n ≤ _; linarith
  have hq' : -Real.log (1 - p') = v3q p' := rfl
  have hna : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by linarith
  have haL : 1000 * v3L n ≤ a * v3L n := by gcongr
  have _haM : (a : ℝ) * 10 ^ 6 ≤ a * v3L n := by gcongr
  have hbase : (a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ) ≤ Real.exp (-(997 / 1000) * v3L n) := by
    calc (a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ) ≤ (Real.exp (v3L n / 1000)) ^ 2 / ((n : ℝ) / 2) := by gcongr
      _ = 2 * Real.exp (-(998 / 1000) * v3L n) := by
        rw [hnexp, ← Real.exp_natCast_mul, div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
        congr 2; push_cast; ring
      _ ≤ Real.exp ((1 / 1000) * v3L n) * Real.exp (-(998 / 1000) * v3L n) := by
        gcongr; have := Real.add_one_le_exp ((1 / 1000) * v3L n); linarith
      _ = _ := by rw [← Real.exp_add]; ring_nf
  intro t ht1 ht2
  rw [hq']
  rcases eq_or_lt_of_le ht1 with rfl | ht3
  · have he : Real.exp (v3q p' * ((2 - 1 : ℕ) : ℝ)) ≤ 2 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ (1 / 2 : ℝ) by norm_num; linarith)).trans ?_
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    calc _ ≤ ((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ) * 2) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  · have hrhs : Real.exp (-(2 * v3L n)) ≤ 4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2 := by
      calc Real.exp (-(2 * v3L n)) = 1 / (n : ℝ) ^ 2 := by
            rw [hnexp, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]; norm_num
        _ ≤ 4 * (a : ℝ) ^ 4 / ((n - a : ℕ) : ℝ) ^ 2 := by
            have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 4 := one_le_pow₀ (by linarith)
            have h2 : ((n - a : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n a
            gcongr; linarith
    refine le_trans ?_ hrhs
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have htc : ((t - 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
    have htR : (t : ℝ) ≤ 9 * a / 20 := by
      have : 20 * t ≤ 9 * a := by omega
      have : (20 : ℝ) * t ≤ 9 * a := by exact_mod_cast this
      linarith
    have hx : ((a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ)) * Real.exp (v3q p' * ((t - 1 : ℕ) : ℝ))
        ≤ Real.exp (-(997 / 1000) * v3L n + v3q p' * t) := by
      rw [Real.exp_add]; gcongr
    calc _ ≤ (Real.exp (-(997 / 1000) * v3L n + v3q p' * t)) ^ t := by gcongr
      _ = Real.exp ((t : ℝ) * (-(997 / 1000) * v3L n + v3q p' * t)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (-(2 * v3L n)) := by
        apply Real.exp_le_exp.mpr
        rcases le_or_gt (v3q p' * t) ((3 / 10) * v3L n) with hc | hc
        · have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht3
          nlinarith
        · have h4 : v3q p' * t ≤ (905 / 1000) * v3L n := by
            calc v3q p' * t ≤ v3q p' * (9 * a / 20) := by gcongr
              _ = 9 / 20 * (v3q p' * a) := by ring
              _ ≤ _ := by linarith
          have h5 : (100 : ℝ) ≤ t := by
            by_contra hlt
            push Not at hlt
            have : v3q p' * t ≤ 1 / 1000 * 100 := by gcongr
            linarith
          nlinarith

set_option maxHeartbeats 1000000 in
theorem V3LSNum.excess_le {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) {PF₁ PF₂ : Finset (Finset (Fin n))}
    (hP : V3LSPair (v3ACut n p) PF₁ PF₂) :
    forcedPairExcess (v3ACut n p) (familyEdges (PF₁ ∪ PF₂))
      ((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)) p' ≤ (v3L n) ^ 60 := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  have hn := h.n_pos
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near hp'
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := h.a_facts
  obtain ⟨hq0, hq5, hq1, hqa, hqa', hd⟩ := h.near_q hp'
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := h.size
  have hmu := h.mu_near hp'
  have htop := h.top_decay hp'
  have hp0 : 0 < p' := lt_of_lt_of_le (by positivity) hlo
  set a := v3ACut n p
  have haN : 1000 ≤ a := h.bd.a_nat_lo
  have hnexp : (n : ℝ) = Real.exp (v3L n) := (v3ls_exp_L hLp).symm
  have ha0 : (0 : ℝ) < a := by linarith
  have hloga : Real.log (a : ℝ) ≤ v3L n / 1000 := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact ha4
  have hlogan : Real.log ((a : ℝ) * n) ≤ (1001 / 1000) * v3L n := by
    rw [Real.log_mul ha0.ne' hn.ne']; change _ + v3L n ≤ _; linarith
  have hq' : -Real.log (1 - p') = v3q p' := rfl
  have hna : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by linarith
  have haL : 1000 * v3L n ≤ a * v3L n := by gcongr
  have haM : (a : ℝ) * 10 ^ 6 ≤ a * v3L n := by gcongr
  have hbase : (a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ) ≤ Real.exp (-(997 / 1000) * v3L n) := by
    calc (a : ℝ) ^ 2 / ((n - a : ℕ) : ℝ) ≤ (Real.exp (v3L n / 1000)) ^ 2 / ((n : ℝ) / 2) := by gcongr
      _ = 2 * Real.exp (-(998 / 1000) * v3L n) := by
        rw [hnexp, ← Real.exp_natCast_mul, div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
        congr 2; push_cast; ring
      _ ≤ Real.exp ((1 / 1000) * v3L n) * Real.exp (-(998 / 1000) * v3L n) := by
        gcongr; have := Real.add_one_le_exp ((1 / 1000) * v3L n); linarith
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hdom := h.dom hp'
  have hB := forced_pair_excess_bound (n := n) (a := a) PF₁ PF₂ hP.disj₁ hP.disj₂ hP.cap₁ hP.cap₂ hP.inter
    (by omega) hs2 (by omega) hp0.le (by linarith) hdom
  dsimp only at hB
  refine hB.trans ?_
  rw [hq']
  set m₀ := (9 * a) / 20
  have hm1 : (9 * (a : ℝ) - 19) / 20 ≤ m₀ := by
    have : 9 * a ≤ 20 * m₀ + 19 := by omega
    have : 9 * (a : ℝ) ≤ 20 * m₀ + 19 := by exact_mod_cast this
    linarith
  have hm2 : (m₀ : ℝ) ≤ 9 * a / 20 := by
    have : 20 * m₀ ≤ 9 * a := by omega
    have : (20 : ℝ) * m₀ ≤ 9 * a := by exact_mod_cast this
    linarith
  have hRc : ((a - m₀ - 1 : ℕ) : ℝ) = (a : ℝ) - m₀ - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  change 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * (v3Mu n p' a) + _ + _ + _ ≤ _
  have t1 : 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * (v3Mu n p' a) ≤ 1600 * (a : ℝ) ^ 5 := by
    calc _ ≤ 800 * ((a : ℝ) ^ 5 / (n : ℝ)) * (2 * n) := by gcongr; exact hmu.2
      _ = _ := by field_simp; ring
  have t2 : 4 * (n : ℝ) ^ 2 * Real.exp (-(v3q p') * ((a : ℝ) - 5)) ≤ 160 * (a : ℝ) ^ 1 * (v3L n) ^ 50 := by
    calc _ ≤ 4 * (n : ℝ) ^ 2 * (40 * (a : ℝ) * (v3L n) ^ 50 / (n : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp; norm_num
  have t3 : 96 * (a : ℝ) ^ 2 * (n : ℝ)
      * max (Real.exp (2 * Real.log ((a : ℝ) * (n : ℝ)) - v3q p' * (2 * (a : ℝ) - 11)))
            (Real.exp (((a - m₀ - 1 : ℕ) : ℝ) * Real.log ((a : ℝ) * (n : ℝ))
                - v3q p' * (((a - m₀ - 1 : ℕ) : ℝ) * (a : ℝ)
                  - ((a - m₀ - 1 : ℕ) : ℝ) * (((a - m₀ - 1 : ℕ) : ℝ) + 1) / 2 - 4 * ((a - m₀ - 1 : ℕ) : ℝ)))) ≤ 1 := by
    have hmax : max (Real.exp (2 * Real.log ((a : ℝ) * (n : ℝ)) - v3q p' * (2 * (a : ℝ) - 11)))
            (Real.exp (((a - m₀ - 1 : ℕ) : ℝ) * Real.log ((a : ℝ) * (n : ℝ))
                - v3q p' * (((a - m₀ - 1 : ℕ) : ℝ) * (a : ℝ)
                  - ((a - m₀ - 1 : ℕ) : ℝ) * (((a - m₀ - 1 : ℕ) : ℝ) + 1) / 2 - 4 * ((a - m₀ - 1 : ℕ) : ℝ))))
        ≤ Real.exp (-(15 / 10) * v3L n) := by
      apply max_le <;> apply Real.exp_le_exp.mpr
      · have : v3q p' * (2 * (a : ℝ) - 11) = 2 * (v3q p' * a) - 11 * v3q p' := by ring
        linarith
      · rw [hRc]
        have hR0 : (100 : ℝ) ≤ (a : ℝ) - m₀ - 1 := by linarith
        have hin : Real.log ((a : ℝ) * n) - v3q p' * a + v3q p' * ((a : ℝ) - m₀) / 2 + 4 * v3q p' ≤ -(3 / 10) * v3L n := by
          have : v3q p' * ((a : ℝ) - m₀) ≤ v3q p' * ((11 / 20) * a + 1) := by gcongr; linarith
          have h2 : v3q p' * ((11 / 20) * a + 1) = 11 / 20 * (v3q p' * a) + v3q p' := by ring
          linarith
        have heq : ((a : ℝ) - m₀ - 1) * Real.log ((a : ℝ) * n)
            - v3q p' * (((a : ℝ) - m₀ - 1) * a - ((a : ℝ) - m₀ - 1) * (((a : ℝ) - m₀ - 1) + 1) / 2
              - 4 * ((a : ℝ) - m₀ - 1))
            = ((a : ℝ) - m₀ - 1) * (Real.log ((a : ℝ) * n) - v3q p' * a
              + v3q p' * ((a : ℝ) - m₀) / 2 + 4 * v3q p') := by ring
        rw [heq]
        calc _ ≤ ((a : ℝ) - m₀ - 1) * (-(3 / 10) * v3L n) := by gcongr
          _ ≤ -(15 / 10) * v3L n := by
            have := mul_le_mul_of_nonneg_right hR0 hLp.le
            linarith
    calc _ ≤ 96 * (Real.exp (v3L n / 1000)) ^ 2 * (n : ℝ) * Real.exp (-(15 / 10) * v3L n) := by gcongr
      _ = 96 * Real.exp (-(498 / 1000) * v3L n) := by
        rw [hnexp, ← Real.exp_natCast_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; push_cast; ring
      _ ≤ 96 * (1 / (v3L n) ^ 200) := by gcongr; exact h.exp_small (by norm_num)
      _ ≤ 1 := by
        have h2 : (v3L n) ^ 1 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
        rw [mul_one_div, div_le_one (by positivity)]; linarith
  have t4 : 4 * ((a : ℝ) + 1) * (n : ℝ) ^ 2 * (4 : ℝ) ^ a * (n : ℝ) ^ (a - 2 * m₀ + 2)
      * Real.exp (-(v3q p') * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) ≤ 1 := by
    have e1 : 4 * ((a : ℝ) + 1) ≤ Real.exp ((1 / 100) * v3L n) := by
      calc 4 * ((a : ℝ) + 1) ≤ 8 * Real.exp (v3L n / 1000) := by linarith
        _ ≤ Real.exp ((9 / 1000) * v3L n) * Real.exp (v3L n / 1000) := by
          gcongr; have := Real.add_one_le_exp ((9 / 1000) * v3L n); linarith
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have e2 : (4 : ℝ) ^ a ≤ Real.exp (2 * a) := by
      calc (4 : ℝ) ^ a ≤ ((Real.exp 1) ^ 2) ^ a := by
            gcongr; nlinarith [Real.add_one_le_exp (1 : ℝ)]
        _ = _ := by rw [← pow_mul, ← Real.exp_natCast_mul]; push_cast; ring_nf
    have e3 : (n : ℝ) ^ (a - 2 * m₀ + 2) = Real.exp (((a : ℝ) - 2 * m₀ + 2) * v3L n) := by
      rw [hnexp, ← Real.exp_natCast_mul, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring_nf
    have e4 : (n : ℝ) ^ 2 = Real.exp (2 * v3L n) := by
      rw [hnexp, ← Real.exp_natCast_mul]; norm_num
    have e5 : (19 / 100 : ℝ) * a * a ≤ (((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
      have h1 : (44 / 100 : ℝ) * a ≤ (m₀ : ℝ) - 5 := by linarith
      have h2 : (44 / 100 : ℝ) * a ≤ (m₀ : ℝ) - 1 := by linarith
      nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith)]
    have e6 : (37 / 100 : ℝ) * (a * v3L n) ≤ v3q p' * (((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ) := by
      calc (37 / 100 : ℝ) * (a * v3L n) ≤ (19 / 100 * a) * ((198 / 100) * v3L n) := by linarith
        _ ≤ (19 / 100 * a) * (v3q p' * a) := by gcongr
        _ = v3q p' * (19 / 100 * a * a) := by ring
        _ ≤ _ := by gcongr
    rw [e3, e4]
    calc _ ≤ Real.exp ((1 / 100) * v3L n) * Real.exp (2 * v3L n) * Real.exp (2 * a)
          * Real.exp (((a : ℝ) - 2 * m₀ + 2) * v3L n)
          * Real.exp (-(v3q p') * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) := by gcongr
      _ = Real.exp ((1 / 100) * v3L n + 2 * v3L n + 2 * a + ((a : ℝ) - 2 * m₀ + 2) * v3L n
          + -(v3q p') * ((((m₀ - 5) * (m₀ - 1) : ℕ) : ℝ))) := by simp only [Real.exp_add]
      _ ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have h1 : ((a : ℝ) - 2 * m₀ + 2) * v3L n ≤ ((1 / 10) * a + 4) * v3L n :=
          mul_le_mul_of_nonneg_right (by linarith) hLp.le
        linarith
  have p1 := h.pow_a_le 1600 5 0 (by linarith)
  have p2 := h.pow_a_le 160 1 50 (by linarith)
  have mono : ∀ j : ℕ, j ≤ 57 → (v3L n) ^ j ≤ (v3L n) ^ 57 := fun j hj => pow_le_pow_right₀ (by linarith) hj
  have m1 := mono (1 + 3 * 5 + 0) (by norm_num)
  have m2 := mono (1 + 3 * 1 + 50) (by norm_num)
  have m3 := mono 1 (by norm_num)
  have m4 : 4 * (v3L n) ^ 57 ≤ (v3L n) ^ 60 := by
    calc 4 * (v3L n) ^ 57 ≤ (v3L n) ^ 1 * (v3L n) ^ 57 := by gcongr; linarith
      _ = (v3L n) ^ 58 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [pow_zero, mul_one] at p1
  linarith


/-! ### Part 3: Uniform Planted Laplace Upper and Lower Bounds -/

theorem v3ls_sum_card_le {n : ℕ} {PF : Finset (Finset (Fin n))}
    (hd : (PF : Set (Finset (Fin n))).PairwiseDisjoint id) : ∑ C ∈ PF, C.card ≤ n := by
  have h := Finset.card_biUnion (s := PF) (t := id) (fun x hx y hy hxy => hd hx hy hxy)
  have h2 := Finset.card_le_univ (PF.biUnion id)
  rw [Fintype.card_fin] at h2
  simpa [h] using h2

theorem v3ls_familyEdges_card_le {n a : ℕ} {PF : Finset (Finset (Fin n))}
    (hd : (PF : Set (Finset (Fin n))).PairwiseDisjoint id) (hc : ∀ C ∈ PF, C.card ≤ a) :
    ((familyEdges PF).card : ℝ) ≤ (n : ℝ) * a / 2 := by
  have h1 : (familyEdges PF).card ≤ ∑ C ∈ PF, C.card.choose 2 := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun C _ => card_indepEdges C
  have h2 : ((∑ C ∈ PF, C.card.choose 2 : ℕ) : ℝ) ≤ ∑ C ∈ PF, (C.card : ℝ) * (a / 2) := by
    push_cast
    refine Finset.sum_le_sum fun C hC => ?_
    have h3 : (C.card : ℝ) ≤ a := by exact_mod_cast hc C hC
    rw [choose_two_cast]
    nlinarith [show (0 : ℝ) ≤ (C.card : ℝ) by positivity]
  rw [← Finset.sum_mul] at h2
  have h4 : (∑ C ∈ PF, (C.card : ℝ)) ≤ n := by exact_mod_cast v3ls_sum_card_le hd
  calc ((familyEdges PF).card : ℝ) ≤ ((∑ C ∈ PF, C.card.choose 2 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (∑ C ∈ PF, (C.card : ℝ)) * (a / 2) := h2
    _ ≤ (n : ℝ) * (a / 2) := by gcongr
    _ = _ := by ring

theorem v3ls_top_filter_card_le {n a : ℕ} (ha : 2 ≤ a) {PF : Finset (Finset (Fin n))}
    (hd : (PF : Set (Finset (Fin n))).PairwiseDisjoint id) :
    2 * (PF.filter (fun K => K.card = a)).card ≤ n := by
  have h1 : ∑ C ∈ PF.filter (fun K => K.card = a), C.card ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (v3ls_sum_card_le hd)
  rw [Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2), Finset.sum_const, smul_eq_mul] at h1
  nlinarith

/-- **Size bounds for the forced pairs and forced top classes of two capped partitions.** -/
theorem v3ls_pair_card {n : ℕ} {p L₀ : ℝ} (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) (h : V3LSHyp n p L₀)
    {PF₁ PF₂ : Finset (Finset (Fin n))} (hP : V3LSPair (v3ACut n p) PF₁ PF₂) :
    ((familyEdges (PF₁ ∪ PF₂)).card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3
      ∧ (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) ≤ n := by
  have hb := h.bounds hL₀
  have hL := hb.L_ge
  constructor
  · have h1 := v3ls_familyEdges_card_le hP.disj₁ hP.cap₁
    have h2 := v3ls_familyEdges_card_le hP.disj₂ hP.cap₂
    have h3 : ((familyEdges (PF₁ ∪ PF₂)).card : ℝ) ≤ (familyEdges PF₁).card + (familyEdges PF₂).card := by
      have : familyEdges (PF₁ ∪ PF₂) = familyEdges PF₁ ∪ familyEdges PF₂ := Finset.union_biUnion
      rw [this]; exact_mod_cast Finset.card_union_le _ _
    have h4 : (v3ACut n p : ℝ) ≤ (v3L n) ^ 3 := by
      refine hb.a_nat_hi.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (v3L n))]
    calc _ ≤ (n : ℝ) * v3ACut n p := by linarith
      _ ≤ _ := by gcongr
  · have ha : 2 ≤ v3ACut n p := by have := hb.a_nat_lo; omega
    have h1 := v3ls_top_filter_card_le ha hP.disj₁
    have h2 := v3ls_top_filter_card_le ha hP.disj₂
    have h3 := Finset.card_union_le (PF₁.filter (fun K => K.card = v3ACut n p))
      (PF₂.filter (fun K => K.card = v3ACut n p))
    rw [← Finset.filter_union] at h3
    have : ((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card ≤ n := by omega
    exact_mod_cast this

/-- Edge-count bookkeeping for a forced set of at most `n L³` pairs. -/
theorem V3LSNum.edge_facts {n M : ℕ} {p : ℝ} (h : V3LSNum n p) (hM : V3LSTyp n M p)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n) (_hF : (F₀.card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3) :
    ((edgePairs n \ F₀).card : ℝ) = (n.choose 2 : ℝ) - F₀.card
      ∧ (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 ∧ (n : ℝ) ^ 2 / 2 - n / 2 ≤ (n.choose 2 : ℝ)
      ∧ |(M : ℝ) - p * (n.choose 2 : ℝ)| ≤ 2 * n
      ∧ (n : ℝ) * (v3L n) ^ 10 ≤ Real.exp ((101 / 100) * v3L n) ∧ (10 ^ 6 : ℝ) ≤ n := by
  have hL := h.bd.L_ge
  have hLp := h.L_pos
  have hn := h.n_pos
  have hN : (n.choose 2 : ℝ) = (n : ℝ) ^ 2 / 2 - n / 2 := by rw [choose_two_cast]; ring
  refine ⟨?_, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hF₀, card_edgePairs,
      Nat.cast_sub (by rw [← card_edgePairs n]; exact Finset.card_le_card hF₀)]
  · refine hM.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have h1 : v3L n * p ≤ 4 := by
      have := h.p_le; rw [le_div_iff₀ hLp] at this; linarith
    have h2 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := by positivity
    calc v3L n * p * (n.choose 2 : ℝ) ≤ 4 * (n.choose 2 : ℝ) := by gcongr
      _ ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
  · calc (n : ℝ) * (v3L n) ^ 10 ≤ Real.exp (v3L n) * Real.exp (v3L n / 100) := by
          rw [v3ls_exp_L hLp]; gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h.poly
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · rw [← v3ls_exp_L hLp]; have := Real.add_one_le_exp (v3L n); linarith

theorem V3LSNum.near_poly {n : ℕ} {p : ℝ} (h : V3LSNum n p) :
    (v3L n) ^ 4 / n ≤ Real.exp (-(7 / 10) * v3L n) := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  calc (v3L n) ^ 4 / n ≤ Real.exp (v3L n / 100) / Real.exp (v3L n) := by
        rw [v3ls_exp_L hLp]; gcongr
        exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h.poly
    _ = Real.exp (v3L n / 100 - v3L n) := (Real.exp_sub _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Gaussian tail with deviation at least `n L`. -/
theorem V3LSNum.tail_le {n : ℕ} {p p' U t c : ℝ} (h : V3LSNum n p) (hp0 : 0 < p') (hp5 : p' ≤ 5 / v3L n)
    (hU0 : 0 < U) (hU : U ≤ (n : ℝ) ^ 2 / 2) (ht : (n : ℝ) * v3L n ≤ t) (hc0 : 0 < c) (hc : c ≤ 4) :
    Real.exp (-(t ^ 2) / (c * U * p')) ≤ Real.exp (-v3L n) := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  have hn := h.n_pos
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  calc v3L n * (c * U * p') ≤ v3L n * (4 * ((n : ℝ) ^ 2 / 2) * (5 / v3L n)) := by gcongr
    _ = 10 * (n : ℝ) ^ 2 := by field_simp; norm_num
    _ ≤ ((n : ℝ) * v3L n) ^ 2 := by
      rw [mul_pow, mul_comm]; gcongr; nlinarith
    _ ≤ t ^ 2 := by gcongr

theorem V3LSNum.eta {n : ℕ} {p u : ℝ} (h : V3LSNum n p) (hu : 0 ≤ u)
    (hu' : u ≤ (v3L n) ^ 60 / Real.sqrt n) :
    0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ Real.exp (-(49 / 100) * v3L n) ∧ u ≤ 1 / 2 := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  have h1 : u ≤ Real.exp (-(49 / 100) * v3L n) := by
    refine hu'.trans ?_
    rw [v3ls_sqrt_n hLp]
    calc _ ≤ Real.exp (v3L n / 100) / Real.exp (v3L n / 2) := by
          gcongr; exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h.poly
      _ = _ := by rw [← Real.exp_sub]; ring_nf
  refine ⟨by linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)], ?_, ?_⟩
  · linarith [Real.add_one_le_exp (-u)]
  · refine h1.trans ((h.exp_small (by norm_num)).trans ?_)
    have h2 : (v3L n) ^ 1 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem V3LSNum.pow_top_le {n : ℕ} {p p' : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) :
    0 ≤ (1 - p') ^ ((v3ACut n p).choose 2) ∧ (n : ℝ) * (1 - p') ^ ((v3ACut n p).choose 2) ≤ 1 := by
  have hLp := h.L_pos
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near hp'
  obtain ⟨ha1, -⟩ := h.a_facts
  obtain ⟨hq0, hq5, hq1, hqa, hqa', hd⟩ := h.near_q hp'
  refine ⟨pow_nonneg (by linarith) _, ?_⟩
  rw [v3ls_one_sub_pow (by linarith), ← v3ls_exp_L hLp, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have h1 : v3q p' * (((v3ACut n p).choose 2 : ℕ) : ℝ) = (v3q p' * v3ACut n p) * (((v3ACut n p : ℝ) - 1) / 2) := by
    rw [choose_two_cast]; ring
  have h2 : (v3q p' * v3ACut n p) * 1 ≤ (v3q p' * v3ACut n p) * (((v3ACut n p : ℝ) - 1) / 2) := by
    gcongr; linarith
  linarith

/-- Small-error arithmetic: `η (e^{0.31 L} + 1 + L^60) + η² (2 + 2 L^61) ≤ 1 / L`. -/
theorem V3LSNum.err_small {n : ℕ} {p η : ℝ} (h : V3LSNum n p) (h0 : 0 ≤ η)
    (h1 : η ≤ Real.exp (-(49 / 100) * v3L n)) :
    η * (Real.exp ((31 / 100) * v3L n) + 1 + (v3L n) ^ 60) + η ^ 2 * (2 + 2 * (v3L n) ^ 61) ≤ 1 / v3L n := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  have hP : ∀ j : ℕ, j ≤ 200 → (v3L n) ^ j ≤ Real.exp ((31 / 100) * v3L n) := fun j hj =>
    ((pow_le_pow_right₀ (by linarith) hj).trans h.poly).trans (Real.exp_le_exp.mpr (by linarith))
  have hE1 : 1 ≤ Real.exp ((31 / 100) * v3L n) := Real.one_le_exp (by linarith)
  have hη1 : η ≤ 1 := h1.trans (Real.exp_le_one_iff.mpr (by linarith))
  have h2 : η ^ 2 ≤ η := by nlinarith
  calc _ ≤ η * (3 * Real.exp ((31 / 100) * v3L n)) + η * (4 * Real.exp ((31 / 100) * v3L n)) := by
        have a1 := hP 60 (by norm_num)
        have a2 := hP 61 (by norm_num)
        gcongr <;> linarith
    _ = 7 * (η * Real.exp ((31 / 100) * v3L n)) := by ring
    _ ≤ 7 * (Real.exp (-(49 / 100) * v3L n) * Real.exp ((31 / 100) * v3L n)) := by gcongr
    _ = 7 * Real.exp (-(18 / 100) * v3L n) := by rw [← Real.exp_add]; ring_nf
    _ ≤ 7 * (1 / (v3L n) ^ 200) := by gcongr; exact h.exp_small (by norm_num)
    _ ≤ 1 / v3L n := by
      have h2 : (v3L n) ^ 2 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hLp]; nlinarith

theorem V3LSNum.inv_one_sub {n : ℕ} {p x : ℝ} (h : V3LSNum n p) (hx : x ≤ Real.exp (-v3L n)) :
    x < 1 ∧ (1 - x)⁻¹ ≤ Real.exp (1 / v3L n) := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  have h1 : x ≤ 1 / (2 * v3L n) := by
    refine hx.trans ?_
    have := h.exp_small (c := 1) (by norm_num)
    rw [neg_one_mul] at this
    refine this.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have h2 : (v3L n) ^ 2 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h2 : 1 / (2 * v3L n) = (1 / v3L n) / 2 := by field_simp
  have h3 : 1 / v3L n ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4 : 0 < 1 / v3L n := by positivity
  refine ⟨by linarith, ?_⟩
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have h5 := Real.add_one_le_exp (1 / v3L n)
  calc (1 : ℝ) ≤ (1 / v3L n + 1) * (1 - 1 / v3L n / 2) := by nlinarith
    _ ≤ Real.exp (1 / v3L n) * (1 - x) := by gcongr <;> linarith

/-- The marked-Janson upper factor near `p` is at most `exp (-η μ + 2 / L)`. -/
theorem V3LSNum.upper_factor {n : ℕ} {p p' u x : ℝ} (h : V3LSNum n p)
    (hp' : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n)) (H₀ : Finset (Finset (Fin n))) (hH : (H₀.card : ℝ) ≤ n)
    (hu : 0 ≤ u) (hu' : u ≤ (v3L n) ^ 60 / Real.sqrt n) (hx : x ≤ Real.exp (-v3L n)) :
    (1 - x)⁻¹ * Real.exp (-(1 - Real.exp (-u)) * (((n.choose (v3ACut n p) : ℝ) - (H₀.card : ℝ))
          * (1 - p') ^ ((v3ACut n p).choose 2))
        + ((1 - Real.exp (-u)) ^ 2 / 2) * jansonDelta (extraIndepEdgeFamily n (v3ACut n p) H₀) p')
      ≤ Real.exp (-(1 - Real.exp (-u)) * v3LSMu n p + 2 / v3L n) := by
  have hLp := h.L_pos
  obtain ⟨hη0, hη1, -⟩ := h.eta hu hu'
  set η := 1 - Real.exp (-u)
  have hmu := (abs_le.mp (h.mu_near hp').1).1
  have hpt := h.pow_top_le hp'
  have hD := h.delta_le hp' H₀
  have herr := h.err_small hη0 hη1
  set B := (v3ACut n p).choose 2
  have h1 : v3LSMu n p - Real.exp ((31 / 100) * v3L n) - 1
      ≤ ((n.choose (v3ACut n p) : ℝ) - (H₀.card : ℝ)) * (1 - p') ^ B := by
    have h2 : (H₀.card : ℝ) * (1 - p') ^ B ≤ n * (1 - p') ^ B := mul_le_mul_of_nonneg_right hH hpt.1
    have h3 : v3Mu n p' (v3ACut n p) = (n.choose (v3ACut n p) : ℝ) * (1 - p') ^ B := rfl
    rw [sub_mul, ← h3]; linarith [hpt.2]
  have h4 := mul_le_mul_of_nonneg_left h1 hη0
  have h5 : η ^ 2 / 2 * jansonDelta (extraIndepEdgeFamily n (v3ACut n p) H₀) p' ≤ η ^ 2 / 2 * (v3L n) ^ 60 := by
    gcongr
  have h6 : (v3L n) ^ 60 ≤ 2 * (v3L n) ^ 61 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ v3L n by linarith [h.bd.L_ge]) (show 60 ≤ 61 by norm_num)
    linarith [show (0 : ℝ) ≤ (v3L n) ^ 61 by positivity]
  have h7 : η ^ 2 * (v3L n) ^ 60 ≤ η ^ 2 * (2 * (v3L n) ^ 61) := by gcongr
  have h8 : 0 ≤ η * (v3L n) ^ 60 := by positivity
  have h9 : 0 ≤ η ^ 2 * (v3L n) ^ 60 := by positivity
  rw [show -η * v3LSMu n p + 2 / v3L n = 1 / v3L n + (-η * v3LSMu n p + 1 / v3L n) by ring,
    Real.exp_add (1 / v3L n)]
  refine mul_le_mul (h.inv_one_sub hx).2 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  nlinarith [sq_nonneg η]

/-- Finite form of the uniform planted Laplace upper bound. -/
theorem V3LSNum.laplace_upper {n M : ℕ} {p : ℝ} (h : V3LSNum n p) (hM : V3LSTyp n M p)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n) (hF : (F₀.card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3)
    {H₀ : Finset (Finset (Fin n))} (hH₀ : H₀ ⊆ Finset.univ.powersetCard (v3ACut n p))
    (hforced : ∀ W ∈ H₀, indepEdges W ⊆ F₀) (hH : (H₀.card : ℝ) ≤ n)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ (v3L n) ^ 60 / Real.sqrt n) :
    gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then
        Real.exp (-u * (indepSetCount G (v3ACut n p) : ℝ)) else 0)
      ≤ Real.exp (2 / v3L n) * v3LSPlant n M p F₀ (H₀.card : ℝ) u := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  have hn := h.n_pos
  obtain ⟨hU, hN1, hN2, hMt, hnL, hn6⟩ := h.edge_facts hM hF₀ hF
  set δ : ℝ := (v3L n) ^ 4 / n
  have hδ0 : 0 < δ := by positivity
  have hnear : |(p + δ) - p| ≤ Real.exp (-(7 / 10) * v3L n) := by
    rw [add_sub_cancel_left, abs_of_pos hδ0]; exact h.near_poly
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near hnear
  have hp0 := h.p_pos
  have hpH0 : 0 < p + δ := by linarith
  set U : ℝ := ((edgePairs n \ F₀).card : ℝ)
  have hδn : δ * n = (v3L n) ^ 4 := by dsimp only [δ]; field_simp
  have hL4 : (10 ^ 12 : ℝ) * (v3L n) ^ 2 ≤ (v3L n) ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2) (sq_nonneg (v3L n))]
  have hF0 : (0 : ℝ) ≤ F₀.card := by positivity
  have hFp : (F₀.card : ℝ) * (p + δ) ≤ 5 * n * (v3L n) ^ 2 := by
    calc _ ≤ ((n : ℝ) * (v3L n) ^ 3) * (5 / v3L n) := by gcongr
      _ = _ := by field_simp
  have ht : (n : ℝ) * v3L n ≤ U * (p + δ) - M := by
    have h1 := (abs_le.mp hMt).2
    have h2 : ((n : ℝ) ^ 2 / 2 - n / 2) * δ ≤ (n.choose 2 : ℝ) * δ := by gcongr
    have h3 : ((n : ℝ) ^ 2 / 2 - n / 2) * δ = (v3L n) ^ 4 * n / 2 - (v3L n) ^ 4 / 2 := by
      rw [← hδn]; ring
    have h4 : (v3L n) ^ 4 * 10 ^ 6 ≤ (v3L n) ^ 4 * n := by gcongr
    have h5 : (n : ℝ) * ((10 ^ 12 : ℝ) * (v3L n) ^ 2) ≤ n * (v3L n) ^ 4 := by gcongr
    have h6 : (n : ℝ) * v3L n ≤ n * (v3L n) ^ 2 := by gcongr; nlinarith
    have h7 : (n : ℝ) * 1 ≤ n * v3L n := by gcongr; linarith
    rw [hU]
    nlinarith
  have hU0 : 0 < U := by
    by_contra hneg
    push Not at hneg
    have : U * (p + δ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpH0.le
    have : 0 < (n : ℝ) * v3L n := by positivity
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  have hMU : (M : ℝ) ≤ U * (p + δ) := by
    have : 0 < (n : ℝ) * v3L n := by positivity
    linarith
  have htail := h.tail_le (U := U) (c := 2) hpH0 hhi hU0 (by rw [hU]; linarith) ht (by norm_num) (by norm_num)
  have hup := gnm_planted_laplace_upper (n := n) (M := M) (a := v3ACut n p) (by have := h.bd.a_nat_lo; omega)
    hF₀ H₀ hH₀ hforced hu hpH0 (by linarith)
    (by
      have : (M : ℝ) ≤ U := hMU.trans (by nlinarith)
      exact Nat.cast_le.mp this)
    (Nat.cast_pos.mp hU0) hMU (h.inv_one_sub htail).1
  dsimp only at hup
  refine hup.trans ?_
  have hfac := h.upper_factor hnear H₀ hH hu hu' htail
  have hP0 : 0 ≤ gnmProb n M (fun G => Disjoint G.edgeFinset F₀) := gnmProb_nonneg _ _ _
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hfac (by positivity)).trans (le_of_eq ?_)
  unfold v3LSPlant
  rw [mul_assoc, mul_left_comm (Real.exp (2 / v3L n)), ← Real.exp_add, ← Real.exp_add]
  ring_nf


/-- Room for the lower transfer: with `δ = L^4 / n` and `W = e^{1.26 L}`. -/
theorem V3LSNum.room {n M : ℕ} {p : ℝ} (h : V3LSNum n p) (hM : V3LSTyp n M p)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n) (hF : (F₀.card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3) :
    0 < ((edgePairs n \ F₀).card : ℝ)
      ∧ (n : ℝ) * v3L n ≤ M - ((edgePairs n \ F₀).card : ℝ) * (p - (v3L n) ^ 4 / n)
      ∧ (M : ℝ) + Real.exp ((126 / 100) * v3L n)
          ≤ 2 * (((edgePairs n \ F₀).card : ℝ) * (p - (v3L n) ^ 4 / n))
      ∧ (M : ℝ) + 2 * Real.exp ((126 / 100) * v3L n)
          ≤ ((edgePairs n \ F₀).card : ℝ) * (p + Real.exp (-(7 / 10) * v3L n))
      ∧ (M : ℝ) ≤ ((edgePairs n \ F₀).card : ℝ)
      ∧ (n : ℝ) * v3L n ≤ Real.exp ((126 / 100) * v3L n) := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  have hn := h.n_pos
  obtain ⟨hU, hN1, hN2, hMt, hnL, hn6⟩ := h.edge_facts hM hF₀ hF
  have hnearδ := h.near_poly
  have hp0 := h.p_pos
  set δ : ℝ := (v3L n) ^ 4 / n
  have hδ0 : 0 < δ := by positivity
  obtain ⟨hlo, hhi, hhi2, hq⟩ := h.near (p' := p - δ) (by
    rw [abs_sub_comm, sub_sub_cancel, abs_of_pos hδ0]; exact hnearδ)
  obtain ⟨-, hhi', hhi2', -⟩ := h.near (p' := p + Real.exp (-(7 / 10) * v3L n)) (by
    rw [add_sub_cancel_left, abs_of_pos (Real.exp_pos _)])
  set U : ℝ := ((edgePairs n \ F₀).card : ℝ)
  set N : ℝ := (n.choose 2 : ℝ)
  set W : ℝ := Real.exp ((126 / 100) * v3L n)
  set γ : ℝ := Real.exp (-(7 / 10) * v3L n)
  have hpd0 : 0 < p - δ := lt_of_lt_of_le (by positivity) hlo
  have hδn : δ * n = (v3L n) ^ 4 := by dsimp only [δ]; field_simp
  have hL4 : (10 ^ 12 : ℝ) * (v3L n) ^ 2 ≤ (v3L n) ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2) (sq_nonneg (v3L n))]
  have hF0 : (0 : ℝ) ≤ F₀.card := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hL2 : v3L n ≤ (v3L n) ^ 2 := by nlinarith
  have hWn : (n : ℝ) * (v3L n) ^ 10 ≤ W := hnL.trans (Real.exp_le_exp.mpr (by linarith))
  have hP10 : ∀ j : ℕ, j ≤ 9 → 10 ^ 6 * (v3L n) ^ j ≤ (v3L n) ^ 10 := fun j hj => by
    calc 10 ^ 6 * (v3L n) ^ j ≤ v3L n * (v3L n) ^ j := by gcongr
      _ = (v3L n) ^ (j + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hsm : ∀ j : ℕ, j ≤ 9 → 10 ^ 6 * ((n : ℝ) * (v3L n) ^ j) ≤ W := fun j hj => by
    calc _ = (n : ℝ) * (10 ^ 6 * (v3L n) ^ j) := by ring
      _ ≤ (n : ℝ) * (v3L n) ^ 10 := by gcongr; exact hP10 j hj
      _ ≤ W := hWn
  have hs0 := hsm 0 (by norm_num)
  have hs1 := hsm 1 (by norm_num)
  have hs2 := hsm 2 (by norm_num)
  have hs4 := hsm 4 (by norm_num)
  rw [pow_zero, mul_one] at hs0
  rw [pow_one] at hs1
  have hn2 : (n : ℝ) ^ 2 / 4 ≤ N := by nlinarith
  have hW0 : 0 < W := Real.exp_pos _
  -- `N p ≥ 10 W`
  have hNp : 10 * W ≤ N * p := by
    have h1 : 40 * v3L n ≤ Real.exp ((1 / 100) * v3L n) := by
      have := h.poly
      calc 40 * v3L n ≤ v3L n * v3L n := by gcongr; linarith
        _ = (v3L n) ^ 2 := by ring
        _ ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := this.trans (le_of_eq (by ring_nf))
    have h2 : 40 * v3L n * W ≤ (n : ℝ) ^ 2 := by
      calc _ ≤ Real.exp ((1 / 100) * v3L n) * W := by gcongr
        _ = Real.exp ((127 / 100) * v3L n) := by dsimp only [W]; rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((2 : ℕ) * v3L n) := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = _ := by rw [Real.exp_natCast_mul, v3ls_exp_L hLp]
    have h3 : N * (1 / v3L n) ≤ N * p := mul_le_mul_of_nonneg_left h.p_ge hN0
    refine le_trans ?_ h3
    rw [mul_one_div, le_div_iff₀ hLp]
    linarith
  have hNδ : N * δ ≤ n * (v3L n) ^ 4 := by
    calc N * δ ≤ (n : ℝ) ^ 2 * δ := by gcongr; nlinarith
      _ = n * (δ * n) := by ring
      _ = _ := by rw [hδn]
  have hNδ' : (n : ℝ) * (v3L n) ^ 4 / 4 ≤ N * δ := by
    calc _ = (n : ℝ) ^ 2 / 4 * δ := by rw [← hδn]; ring
      _ ≤ _ := by gcongr
  have hFp : (F₀.card : ℝ) * (p - δ) ≤ 5 * (n * (v3L n) ^ 2) := by
    calc _ ≤ ((n : ℝ) * (v3L n) ^ 3) * (5 / v3L n) := by gcongr
      _ = _ := by field_simp
  have hFp' : (F₀.card : ℝ) * (p + γ) ≤ 5 * (n * (v3L n) ^ 2) := by
    have : 0 < γ := Real.exp_pos _
    calc _ ≤ ((n : ℝ) * (v3L n) ^ 3) * (5 / v3L n) := by gcongr
      _ = _ := by field_simp
  have hFp0 : 0 ≤ (F₀.card : ℝ) * (p - δ) := by positivity
  have hM1 := (abs_le.mp hMt).1
  have hM2 := (abs_le.mp hMt).2
  have hUd : U * (p - δ) = N * p - N * δ - F₀.card * (p - δ) := by rw [hU]; ring
  have hUg : U * (p + γ) = N * p + N * γ - F₀.card * (p + γ) := by rw [hU]; ring
  have hNγ : 4 * W ≤ N * γ := by
    have h1 : (16 : ℝ) ≤ Real.exp ((4 / 100) * v3L n) := by
      have := Real.add_one_le_exp ((4 / 100) * v3L n); linarith
    calc 4 * W = 16 * W / 4 := by ring
      _ ≤ Real.exp ((4 / 100) * v3L n) * W / 4 := by gcongr
      _ = (Real.exp (v3L n)) ^ 2 * γ / 4 := by
        dsimp only [W, γ]
        rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 2; push_cast; ring
      _ = (Real.exp (v3L n)) ^ 2 / 4 * γ := by ring
      _ ≤ N * γ := by
        rw [v3ls_exp_L hLp]; have : 0 < γ := Real.exp_pos _
        gcongr
  have hnL4 : (n : ℝ) * ((10 ^ 12 : ℝ) * (v3L n) ^ 2) ≤ n * (v3L n) ^ 4 := by gcongr
  have hnL2 : (n : ℝ) * v3L n ≤ n * (v3L n) ^ 2 := by gcongr
  have hnL1 : (n : ℝ) * 1 ≤ n * v3L n := by gcongr; linarith
  have hnL0 : 0 < (n : ℝ) * v3L n := by positivity
  have hc2 : (M : ℝ) + W ≤ 2 * (U * (p - δ)) := by rw [hUd]; linarith
  have hU0 : 0 < U := by
    by_contra hneg
    push Not at hneg
    have : U * (p - δ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpd0.le
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  refine ⟨hU0, by rw [hUd]; linarith, hc2, by rw [hUg]; linarith, ?_, by linarith⟩
  have : U * (p - δ) ≤ U * (1 / 1000) := by gcongr
  linarith

/-- Forced absences have positive probability. -/
theorem V3LSNum.disjoint_pos {n M : ℕ} {p : ℝ} (h : V3LSNum n p) (hM : V3LSTyp n M p)
    {F₀ : Finset (Sym2 (Fin n))} (hF₀ : F₀ ⊆ edgePairs n) (hF : (F₀.card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3) :
    0 < gnmProb n M (fun G => Disjoint G.edgeFinset F₀) := by
  have hMU : M ≤ (edgePairs n \ F₀).card := Nat.cast_le.mp (h.room hM hF₀ hF).2.2.2.2.1
  have hc := Finset.card_le_card hF₀
  rw [Finset.card_sdiff_of_subset hF₀] at hMU
  rw [card_edgePairs] at hMU hc
  have heq := gnmProb_sub_edges (n := n) (m := M) ∅ F₀ (Finset.empty_subset _) hF₀
    (Finset.disjoint_empty_left _) (Nat.zero_le _)
  have hfun : (fun G : SimpleGraph (Fin n) => Disjoint G.edgeFinset F₀)
      = fun G => ∅ ⊆ G.edgeFinset ∧ Disjoint F₀ G.edgeFinset := by
    funext G; simp [disjoint_comm]
  rw [hfun, heq, Finset.card_empty, Nat.sub_zero, Nat.sub_zero]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hMU))
    (Nat.cast_pos.mpr (Nat.choose_pos (hMU.trans (Nat.sub_le _ _))))

set_option maxHeartbeats 1000000 in
/-- Finite form of the uniform planted Laplace lower bound. -/
theorem V3LSNum.laplace_lower {n M : ℕ} {p : ℝ} (h : V3LSNum n p) (hM : V3LSTyp n M p)
    {PF₁ PF₂ : Finset (Finset (Fin n))} (hP : V3LSPair (v3ACut n p) PF₁ PF₂)
    (hF : ((familyEdges (PF₁ ∪ PF₂)).card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3)
    (hH : (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) ≤ n)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ (v3L n) ^ 60 / Real.sqrt n) :
    Real.exp (-(3 / v3L n)) * v3LSPlant n M p (familyEdges (PF₁ ∪ PF₂))
        (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) u
      ≤ gnmExp n M (fun G => if Disjoint G.edgeFinset (familyEdges (PF₁ ∪ PF₂)) then
        Real.exp (-u * (indepSetCount G (v3ACut n p) : ℝ)) else 0) := by
  have hLp := h.L_pos
  have hL := h.bd.L_ge
  have hn := h.n_pos
  have hp0 := h.p_pos
  have hF₀ : familyEdges (PF₁ ∪ PF₂) ⊆ edgePairs n := familyEdges_subset_edgePairs _
  obtain ⟨hU0, hr1, hr2, hr3, hr4, hr5⟩ := h.room hM hF₀ hF
  obtain ⟨hU, hN1, hN2, hMt, hnL, hn6⟩ := h.edge_facts hM hF₀ hF
  have hnearδ := h.near_poly
  have hexc0 := h.excess_le (p' := p - (v3L n) ^ 4 / n) (by
    rw [abs_sub_comm, sub_sub_cancel, abs_of_nonneg (by positivity)]; exact hnearδ) hP
  set F₀ := familyEdges (PF₁ ∪ PF₂)
  set H₀ := (PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)
  have hH₀ : H₀ ⊆ Finset.univ.powersetCard (v3ACut n p) := fun K hK =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hK).2⟩
  have hforced : ∀ W ∈ H₀, indepEdges W ⊆ F₀ := fun W hW =>
    Finset.subset_biUnion_of_mem indepEdges (Finset.mem_filter.mp hW).1
  set δ : ℝ := (v3L n) ^ 4 / n
  have hδ0 : 0 < δ := by positivity
  set γ : ℝ := Real.exp (-(7 / 10) * v3L n)
  have hγ0 : 0 < γ := Real.exp_pos _
  have hn1 : |(p - δ) - p| ≤ γ := by
    rw [abs_sub_comm, sub_sub_cancel, abs_of_pos hδ0]; exact hnearδ
  have hn2 : |(p + γ) - p| ≤ γ := by rw [add_sub_cancel_left, abs_of_pos hγ0]
  obtain ⟨hlo, hhi, hhi2, -⟩ := h.near hn1
  obtain ⟨-, hhi', hhi2', -⟩ := h.near hn2
  have hpd0 : 0 < p - δ := lt_of_lt_of_le (by positivity) hlo
  have hpg0 : 0 < p + γ := by linarith
  set W : ℝ := Real.exp ((126 / 100) * v3L n)
  set Mc : ℕ := M + Nat.floor W
  have hW1 : (n : ℝ) * v3L n ≤ W := hr5
  have hnL1 : (1 : ℝ) ≤ n * v3L n := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hW0 : 0 < W := Real.exp_pos _
  have hMc1 : (M : ℝ) + W - 1 ≤ Mc := by
    dsimp only [Mc]; push_cast; linarith [Nat.lt_floor_add_one W]
  have hMc2 : (Mc : ℝ) ≤ M + W := by
    dsimp only [Mc]; push_cast; linarith [Nat.floor_le hW0.le]
  set U : ℝ := ((edgePairs n \ F₀).card : ℝ)
  obtain ⟨hη0, hη1, hu12⟩ := h.eta hu hu'
  have hUpd : U * (p - δ) ≤ U * (1 / 1000) := by gcongr
  have hroom2 : (Mc : ℝ) ≤ 2 * (U * (p - δ)) := by linarith
  have hMcU : Mc ≤ (edgePairs n \ F₀).card := by
    have : (Mc : ℝ) ≤ U := by linarith
    exact Nat.cast_le.mp this
  have htc : (n : ℝ) * v3L n ≤ U * (p + γ) - Mc := by linarith
  have hUn : U ≤ (n : ℝ) ^ 2 / 2 := by
    rw [hU]; linarith [show (0 : ℝ) ≤ F₀.card by positivity]
  have htailc := h.tail_le (U := U) (c := 2) hpg0 hhi' hU0 hUn htc (by norm_num) (by norm_num)
  have htailLo := h.tail_le (U := U) (c := 4) hpd0 hhi hU0 hUn hr1 (by norm_num) (by norm_num)
  have hlow := gnm_planted_laplace_lower (n := n) (M := M) (M_cut := Mc) (a := v3ACut n p)
    (by have := h.bd.a_nat_lo; omega) hF₀ H₀ hH₀ hforced hu hu12 hpd0 (by linarith) hpg0 (by linarith)
    (Nat.le_add_right _ _) hMcU (Nat.cast_pos.mp hU0) (by linarith) (by linarith) (by linarith)
    (by linarith) (h.inv_one_sub htailc).1
  dsimp only at hlow
  refine le_trans ?_ hlow
  have hfac := h.upper_factor hn2 H₀ hH hu hu' htailc
  have hpt := h.pow_top_le hn1
  have hmu := h.mu_near hn1
  have herr := h.err_small hη0 hη1
  have hP0 : 0 ≤ gnmProb n M (fun G => Disjoint G.edgeFinset F₀) := gnmProb_nonneg _ _ _
  set η := 1 - Real.exp (-u)
  set x := (1 - (p - δ)) ^ ((v3ACut n p).choose 2)
  have hmuE : v3Mu n (p - δ) (v3ACut n p) = (n.choose (v3ACut n p) : ℝ) * x := rfl
  rw [hmuE] at hmu
  set mL := (n.choose (v3ACut n p) : ℝ) * x
  set Exc := forcedPairExcess (v3ACut n p) F₀ H₀ (p - δ)
  have hmL0 : 0 ≤ mL := mul_nonneg (Nat.cast_nonneg _) hpt.1
  have hb1 : Real.exp (-η * v3LSMu n p - 1 / v3L n)
      ≤ Real.exp (-η * (mL - (H₀.card : ℝ) * x + Exc) - η ^ 2 * (mL * x + 1 / (p - δ) * Exc)) := by
    apply Real.exp_le_exp.mpr
    have h1 : mL - (H₀.card : ℝ) * x + Exc ≤ v3LSMu n p + Real.exp ((31 / 100) * v3L n) + (v3L n) ^ 60 := by
      have := (abs_le.mp hmu.1).2
      have h0 : 0 ≤ (H₀.card : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hpt.1
      linarith
    have h2 : mL * x + 1 / (p - δ) * Exc ≤ 2 + 2 * (v3L n) ^ 61 := by
      have h3 : mL * x ≤ 2 * n * x := mul_le_mul_of_nonneg_right hmu.2 hpt.1
      have h4 : 1 / (p - δ) ≤ 2 * v3L n := by
        rw [div_le_iff₀ hpd0]
        rw [div_le_iff₀ (by positivity)] at hlo
        linarith
      have h5 : 1 / (p - δ) * Exc ≤ 1 / (p - δ) * (v3L n) ^ 60 := by gcongr
      have h6 : 1 / (p - δ) * (v3L n) ^ 60 ≤ 2 * v3L n * (v3L n) ^ 60 := by gcongr
      have h7 : 2 * v3L n * (v3L n) ^ 60 = 2 * (v3L n) ^ 61 := by ring
      linarith [hpt.2]
    have h8 := mul_le_mul_of_nonneg_left h1 hη0
    have h9 := mul_le_mul_of_nonneg_left h2 (sq_nonneg η)
    linarith
  have hb4 : Real.exp (-(((Mc : ℝ) - U * (p - δ)) ^ 2) / (4 * U * (p - δ)))
      ≤ Real.exp (-η * v3LSMu n p - v3L n) := by
    apply Real.exp_le_exp.mpr
    have h1 : η * v3LSMu n p ≤ Real.exp ((52 / 100) * v3L n) := by
      calc η * v3LSMu n p ≤ Real.exp (-(49 / 100) * v3L n) * Real.exp (v3L n) := by
            rw [v3ls_exp_L hLp]
            exact mul_le_mul hη1 h.mu_le h.mu_pos.le (Real.exp_pos _).le
        _ = Real.exp ((51 / 100) * v3L n) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h2 : v3L n ≤ Real.exp ((52 / 100) * v3L n) := by
      calc v3L n = (v3L n) ^ 1 := (pow_one _).symm
        _ ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := h.poly.trans (Real.exp_le_exp.mpr (by linarith))
    have hUp0 : 0 < 4 * U * (p - δ) := by positivity
    have h3 : W ≤ (Mc : ℝ) - U * (p - δ) := by linarith
    have h4 : Real.exp ((52 / 100) * v3L n) * 2 * (4 * U * (p - δ)) ≤ W ^ 2 := by
      calc _ ≤ Real.exp ((52 / 100) * v3L n) * 2 * (4 * ((n : ℝ) ^ 2 / 2) * (5 / v3L n)) := by gcongr
        _ = (20 / v3L n) * (Real.exp ((52 / 100) * v3L n) * (n : ℝ) ^ 2) := by ring
        _ ≤ 1 * (Real.exp ((52 / 100) * v3L n) * (n : ℝ) ^ 2) := by
          gcongr; rw [div_le_one hLp]; linarith
        _ = W ^ 2 := by
          rw [← v3ls_exp_L hLp, one_mul]; dsimp only [W]
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1; push_cast; ring
    have h5 : Real.exp ((52 / 100) * v3L n) * 2 ≤ ((Mc : ℝ) - U * (p - δ)) ^ 2 / (4 * U * (p - δ)) := by
      rw [le_div_iff₀ hUp0]; exact h4.trans (by gcongr)
    rw [neg_div]; linarith
  have hb23 := mul_le_mul htailLo hfac (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr
    (h.inv_one_sub htailc).1.le)) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hkey : Real.exp (-(3 / v3L n)) * Real.exp (-η * v3LSMu n p)
      ≤ Real.exp (-η * v3LSMu n p - 1 / v3L n)
        - Real.exp (-v3L n) * Real.exp (-η * v3LSMu n p + 2 / v3L n)
        - Real.exp (-η * v3LSMu n p - v3L n) := by
    have hy1 : 1 / v3L n ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hy0 : 0 < 1 / v3L n := by positivity
    have e3 : 3 / v3L n = 3 * (1 / v3L n) := by ring
    have e2 : 2 / v3L n = 2 * (1 / v3L n) := by ring
    have hq1 : Real.exp (-v3L n) ≤ (1 / v3L n) / 100 := by
      have h1 := h.exp_small (c := 1) (by norm_num)
      rw [neg_one_mul] at h1
      refine h1.trans ?_
      have h2 : (v3L n) ^ 2 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hq2 : Real.exp (2 / v3L n) ≤ 2 := by
      rw [e2]
      refine (Real.exp_le_exp.mpr (show _ ≤ (1 / 2 : ℝ) by linarith)).trans ?_
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have hq3 : Real.exp (-(3 / v3L n)) ≤ 1 - 2 * (1 / v3L n) := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), e3]
      have := Real.add_one_le_exp (3 * (1 / v3L n))
      calc (1 : ℝ) ≤ (1 - 2 * (1 / v3L n)) * (3 * (1 / v3L n) + 1) := by nlinarith
        _ ≤ _ := by gcongr; linarith
    have hq4 := Real.add_one_le_exp (-(1 / v3L n))
    have hE : 0 < Real.exp (-η * v3LSMu n p) := Real.exp_pos _
    rw [sub_eq_add_neg (-η * v3LSMu n p) (1 / v3L n), sub_eq_add_neg (-η * v3LSMu n p) (v3L n),
      Real.exp_add, Real.exp_add, Real.exp_add]
    have hs : Real.exp (-(3 / v3L n)) ≤ Real.exp (-(1 / v3L n))
        - Real.exp (-v3L n) * Real.exp (2 / v3L n) - Real.exp (-v3L n) := by
      have : Real.exp (-v3L n) * Real.exp (2 / v3L n) ≤ (1 / v3L n) / 100 * 2 := by gcongr
      linarith
    have := mul_le_mul_of_nonneg_right hs hE.le
    linarith
  have hfin : Real.exp (-(3 / v3L n)) * v3LSPlant n M p F₀ (H₀.card : ℝ) u
      = gnmProb n M (fun G => Disjoint G.edgeFinset F₀) * Real.exp (-u * (H₀.card : ℝ))
        * (Real.exp (-(3 / v3L n)) * Real.exp (-η * v3LSMu n p)) := by
    unfold v3LSPlant
    rw [show -u * (H₀.card : ℝ) - v3LSMu n p * (1 - Real.exp (-u))
      = -u * (H₀.card : ℝ) + -η * v3LSMu n p by dsimp only [η]; ring, Real.exp_add]
    ring
  rw [hfin]
  refine mul_le_mul_of_nonneg_left (hkey.trans ?_) (by positivity)
  linarith


/-- A constant over `L` is eventually below `ε`. -/
theorem v3ls_num_exists_eps (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSNum n p ∧ C / v3L n ≤ ε := by
  obtain ⟨L₁, h6, h1⟩ := v3ls_num_exists
  refine ⟨max L₁ (C / ε), h6.trans (le_max_left _ _), fun n p h => ?_⟩
  have hN := h1 n p (h.mono (le_max_left _ _))
  refine ⟨hN, ?_⟩
  have h2 : C / ε ≤ v3L n := (le_max_right _ _).trans h.L_ge
  rw [div_le_iff₀ hN.L_pos]
  rw [div_le_iff₀ hε] at h2
  linarith

theorem v3LSPlant_nonneg (n M : ℕ) (p : ℝ) (F₀ : Finset (Sym2 (Fin n))) (h₀ u : ℝ) :
    0 ≤ v3LSPlant n M p F₀ h₀ u :=
  mul_nonneg (gnmProb_nonneg _ _ _) (Real.exp_pos _).le

/-- **(A1) Uniform planted Laplace upper bound**, for any forced-absent set of at most `n L³` pairs. -/
theorem v3ls_laplace_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      ∀ F₀ : Finset (Sym2 (Fin n)), F₀ ⊆ edgePairs n → (F₀.card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3 →
      ∀ H₀ : Finset (Finset (Fin n)), H₀ ⊆ Finset.univ.powersetCard (v3ACut n p) →
        (∀ W ∈ H₀, indepEdges W ⊆ F₀) → (H₀.card : ℝ) ≤ n →
      ∀ u : ℝ, 0 ≤ u → u ≤ (v3L n) ^ 60 / Real.sqrt n →
        gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then
            Real.exp (-u * (indepSetCount G (v3ACut n p) : ℝ)) else 0)
          ≤ Real.exp ε * v3LSPlant n M p F₀ (H₀.card : ℝ) u := by
  obtain ⟨L₀, h6, hL₀⟩ := v3ls_num_exists_eps 2 hε
  refine ⟨L₀, h6, fun n M p h hM F₀ hF₀ hF H₀ hH₀ hfor hH u hu hu' => ?_⟩
  obtain ⟨hN, he⟩ := hL₀ n p h
  exact (hN.laplace_upper hM hF₀ hF hH₀ hfor hH hu hu').trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (v3LSPlant_nonneg _ _ _ _ _ _))

/-- **(A2) Uniform planted Laplace lower bound** for two capped partitions whose distinct classes
meet in at most two vertices. -/
theorem v3ls_laplace_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      ∀ PF₁ PF₂ : Finset (Finset (Fin n)), V3LSPair (v3ACut n p) PF₁ PF₂ →
      ∀ u : ℝ, 0 ≤ u → u ≤ (v3L n) ^ 60 / Real.sqrt n →
        Real.exp (-ε) * v3LSPlant n M p (familyEdges (PF₁ ∪ PF₂))
            (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) u
          ≤ gnmExp n M (fun G => if Disjoint G.edgeFinset (familyEdges (PF₁ ∪ PF₂)) then
            Real.exp (-u * (indepSetCount G (v3ACut n p) : ℝ)) else 0) := by
  obtain ⟨L₀, h6, hL₀⟩ := v3ls_num_exists_eps 3 hε
  refine ⟨L₀, h6, fun n M p h hM PF₁ PF₂ hP u hu hu' => ?_⟩
  obtain ⟨hN, he⟩ := hL₀ n p h
  have hc := v3ls_pair_card h6 h hP
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (v3LSPlant_nonneg _ _ _ _ _ _)).trans
    (hN.laplace_lower hM hP hc.1 hc.2 hu hu')

/-- Forced absence of at most `n L³` pairs has positive probability in `G(n, M)`, `M` typical. -/
theorem v3ls_disjoint_pos :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      ∀ F₀ : Finset (Sym2 (Fin n)), F₀ ⊆ edgePairs n → (F₀.card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3 →
        0 < gnmProb n M (fun G => Disjoint G.edgeFinset F₀) := by
  obtain ⟨L₀, h6, hL₀⟩ := v3ls_num_exists
  exact ⟨L₀, h6, fun n M p h hM F₀ hF₀ hF => (hL₀ n p h).disjoint_pos hM hF₀ hF⟩

theorem v3StdNormalCDF_mem (z : ℝ) : 0 ≤ v3StdNormalCDF z ∧ v3StdNormalCDF z ≤ 1 := by
  unfold v3StdNormalCDF
  refine ⟨MeasureTheory.integral_nonneg fun x => v3StdNormalPDF_nonneg x, ?_⟩
  rw [← integral_v3StdNormalPDF_eq_one]
  exact MeasureTheory.setIntegral_le_integral integrable_v3StdNormalPDF
    (Filter.Eventually.of_forall fun x => v3StdNormalPDF_nonneg x)

/-- **(A3) Tilted planted normal law** (`139B` (19)), uniformly over pairs of capped partitions. -/
theorem v3ls_tilted_tail (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      ∀ PF₁ PF₂ : Finset (Finset (Fin n)), V3LSPair (v3ACut n p) PF₁ PF₂ →
      ∀ u : ℝ, 0 ≤ u → u ≤ (v3L n) ^ 59 / Real.sqrt n →
        |v3LSMu n p - (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ)
            - v3LSMu n p * Real.exp (-u)| ≤ Real.sqrt (v3LSMu n p) / v3L n →
        |gnmExp n M (fun G => if Disjoint G.edgeFinset (familyEdges (PF₁ ∪ PF₂)) ∧ z ≤ v3LSV n p G then
              Real.exp (-u * (indepSetCount G (v3ACut n p) : ℝ)) else 0)
            - (1 - v3StdNormalCDF z) * v3LSPlant n M p (familyEdges (PF₁ ∪ PF₂))
                (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) u|
          ≤ ε * v3LSPlant n M p (familyEdges (PF₁ ∪ PF₂))
                (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) u
        ∧ |gnmExp n M (fun G => if Disjoint G.edgeFinset (familyEdges (PF₁ ∪ PF₂)) ∧ v3LSV n p G ≤ z then
              Real.exp (-u * (indepSetCount G (v3ACut n p) : ℝ)) else 0)
            - v3StdNormalCDF z * v3LSPlant n M p (familyEdges (PF₁ ∪ PF₂))
                (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) u|
          ≤ ε * v3LSPlant n M p (familyEdges (PF₁ ∪ PF₂))
                (((PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)).card : ℝ) u := by
  obtain ⟨S, δ₀, hS, hδ₀, happ⟩ := gnm_tilted_normal_tail_approx z (ε := ε / 4) (by linarith)
  set ε₁ : ℝ := min δ₀ (min (1 / 2) (ε / 8))
  have hε₁ : 0 < ε₁ := lt_min hδ₀ (lt_min (by norm_num) (by linarith))
  have hε₁a : ε₁ ≤ δ₀ := min_le_left _ _
  have hε₁b : ε₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁c : ε₁ ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L₁, h61, hup⟩ := v3ls_laplace_upper hε₁
  obtain ⟨L₂, h62, hlo⟩ := v3ls_laplace_lower hε₁
  obtain ⟨L₃, h63, hpos⟩ := v3ls_disjoint_pos
  obtain ⟨L₄, h64, hnum⟩ := v3ls_num_exists_eps 1 hδ₀
  refine ⟨max (max L₁ L₂) (max L₃ L₄), h61.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n M p h hM PF₁ PF₂ hP u hu hu' hlin => ?_⟩
  have hh1 := h.mono ((le_max_left L₁ L₂).trans (le_max_left _ _))
  have hh2 := h.mono ((le_max_right L₁ L₂).trans (le_max_left _ _))
  have hh3 := h.mono ((le_max_left L₃ L₄).trans (le_max_right _ _))
  have hh4 := h.mono ((le_max_right L₃ L₄).trans (le_max_right _ _))
  obtain ⟨hN, hLδ⟩ := hnum n p hh4
  have hLp := hN.L_pos
  have hL := hN.bd.L_ge
  have hn := hN.n_pos
  have hc := v3ls_pair_card h61 hh1 hP
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn
  have hμ0 := hN.mu_pos
  have hsμ : 0 < Real.sqrt (v3LSMu n p) := Real.sqrt_pos.mpr hμ0
  have hP0 := hpos n M p hh3 hM _ (familyEdges_subset_edgePairs (PF₁ ∪ PF₂)) hc.1
  have hsub : (PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p) ⊆ Finset.univ.powersetCard (v3ACut n p) :=
    fun K hK => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hK).2⟩
  have hforced : ∀ W ∈ (PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p),
      indepEdges W ⊆ familyEdges (PF₁ ∪ PF₂) := fun W hW =>
    Finset.subset_biUnion_of_mem indepEdges (Finset.mem_filter.mp hW).1
  set F₀ := familyEdges (PF₁ ∪ PF₂)
  set H₀ := (PF₁ ∪ PF₂).filter (fun K => K.card = v3ACut n p)
  have hUp := hup n M p hh1 hM F₀ (familyEdges_subset_edgePairs _) hc.1 H₀ hsub hforced hc.2
  have hLo := hlo n M p hh2 hM PF₁ PF₂ hP
  -- `1 / √μ ≤ L^25 / √n`
  have hinv : 1 / Real.sqrt (v3LSMu n p) ≤ (v3L n) ^ 25 / Real.sqrt n := by
    rw [div_le_div_iff₀ hsμ hsn, one_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hμ0.le, ← pow_mul]
    have := hN.mu_lo.le
    rw [div_le_iff₀ (by positivity)] at this
    rw [show 25 * 2 = 50 by norm_num, mul_comm]
    exact this
  have hexpL : ∀ j : ℕ, j ≤ 100 → (v3L n) ^ j / Real.sqrt n ≤ 1 / v3L n := by
    intro j hj
    rw [div_le_div_iff₀ hsn hLp, one_mul, v3ls_sqrt_n hLp, ← pow_succ]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans (hN.poly.trans (Real.exp_le_exp.mpr (by linarith)))
  have hrange : ∀ y ∈ insert (0 : ℝ) S, 0 ≤ u + y / Real.sqrt (v3LSMu n p)
      ∧ u + y / Real.sqrt (v3LSMu n p) ≤ (v3L n) ^ 60 / Real.sqrt n := by
    intro y hy
    have hy2 : 0 ≤ y ∧ y ≤ 2 := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · norm_num
      · exact hS y hy
    refine ⟨add_nonneg hu (div_nonneg hy2.1 hsμ.le), ?_⟩
    have h1 : y / Real.sqrt (v3LSMu n p) ≤ 2 * ((v3L n) ^ 59 / Real.sqrt n) := by
      calc y / Real.sqrt (v3LSMu n p) ≤ 2 / Real.sqrt (v3LSMu n p) := by gcongr; exact hy2.2
        _ = 2 * (1 / Real.sqrt (v3LSMu n p)) := by ring
        _ ≤ 2 * ((v3L n) ^ 25 / Real.sqrt n) := by gcongr
        _ ≤ _ := by gcongr <;> linarith
    calc _ ≤ 3 * ((v3L n) ^ 59 / Real.sqrt n) := by linarith
      _ ≤ v3L n * ((v3L n) ^ 59 / Real.sqrt n) := by gcongr; linarith
      _ = _ := by ring
  have hmain := happ (n := n) (M := M) (a := v3ACut n p) F₀ (μ := v3LSMu n p) (u := u) (h₀ := (H₀.card : ℝ))
    hμ0 hu (hu'.trans ((hexpL 59 (by norm_num)).trans hLδ))
    (hinv.trans ((hexpL 25 (by norm_num)).trans hLδ))
    (by
      rw [div_le_iff₀ hsμ]
      refine hlin.trans ?_
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hLδ hsμ.le)
    hP0
    (by
      intro y hy
      obtain ⟨hr1, hr2⟩ := hrange y hy
      constructor
      · refine le_trans ?_ (hLo _ hr1 hr2)
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (v3LSPlant_nonneg _ _ _ _ _ _)
      · refine (hUp _ hr1 hr2).trans ?_
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε₁a) (v3LSPlant_nonneg _ _ _ _ _ _))
  dsimp only at hmain
  have hu60 : u ≤ (v3L n) ^ 60 / Real.sqrt n := by
    have := (hrange 0 (Finset.mem_insert_self _ _)).2
    simpa using this
  have hZ1 := hUp u hu hu60
  have hZ2 := hLo u hu hu60
  set E := v3LSPlant n M p F₀ (H₀.card : ℝ) u
  have hE : 0 < E := mul_pos hP0 (Real.exp_pos _)
  set Z := gnmExp n M (fun G => if Disjoint G.edgeFinset F₀ then
    Real.exp (-u * (indepSetCount G (v3ACut n p) : ℝ)) else 0)
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hE) hZ2
  have hexpU : Real.exp ε₁ ≤ 1 + 2 * ε₁ := by
    have := Real.abs_exp_sub_one_le (x := ε₁) (by rw [abs_of_pos hε₁]; linarith)
    rw [abs_of_pos hε₁] at this
    linarith [(abs_le.mp this).2]
  have hexpL' : 1 - ε₁ ≤ Real.exp (-ε₁) := by linarith [Real.add_one_le_exp (-ε₁)]
  have hZE : |Z - E| ≤ ε / 4 * E := by
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_right hexpL' hE.le
      have := mul_le_mul_of_nonneg_right hε₁c hE.le
      have h0 : 0 < ε * E := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_right hexpU hE.le
      have := mul_le_mul_of_nonneg_right hε₁c hE.le
      linarith
  have hZ2E : Z ≤ 2 * E := by
    have := mul_le_mul_of_nonneg_right hexpU hE.le
    have := mul_le_mul_of_nonneg_right hε₁b hE.le
    linarith
  have hfin : ∀ X c : ℝ, 0 ≤ c → c ≤ 1 → |X / Z - c| ≤ ε / 4 → |X - c * E| ≤ ε * E := by
    intro X c hc0 hc1 hX
    have h1 : |X - c * Z| ≤ ε / 4 * Z := by
      have : X - c * Z = (X / Z - c) * Z := by field_simp
      rw [this, abs_mul, abs_of_pos hZpos]
      gcongr
    have h2 : |c * (Z - E)| ≤ ε / 4 * E := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc c * |Z - E| ≤ 1 * |Z - E| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hZE
    calc |X - c * E| = |(X - c * Z) + c * (Z - E)| := by ring_nf
      _ ≤ |X - c * Z| + |c * (Z - E)| := abs_add_le _ _
      _ ≤ ε / 4 * (2 * E) + ε / 4 * E := by
        have : ε / 4 * Z ≤ ε / 4 * (2 * E) := by gcongr
        linarith
      _ ≤ ε * E := by nlinarith [mul_pos hε hE]
  have hΦ := v3StdNormalCDF_mem z
  exact ⟨hfin _ _ (by linarith) (by linarith) hmain.2, hfin _ _ hΦ.1 hΦ.2 hmain.1⟩

/-- **(A4) Count CLT at every typical `M`.** -/
theorem v3ls_count_clt (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |gnmProb n M (fun G => z ≤ v3LSV n p G) - (1 - v3StdNormalCDF z)| ≤ ε
        ∧ |gnmProb n M (fun G => v3LSV n p G ≤ z) - v3StdNormalCDF z| ≤ ε := by
  obtain ⟨L₀, h6, hT⟩ := v3ls_tilted_tail z hε
  obtain ⟨L₁, h61, hnum⟩ := v3ls_num_exists
  refine ⟨max L₀ L₁, h6.trans (le_max_left _ _), fun n M p h hM => ?_⟩
  have hN := hnum n p (h.mono (le_max_right _ _))
  have hLp := hN.L_pos
  have hP : V3LSPair (v3ACut n p) (∅ : Finset (Finset (Fin n))) ∅ :=
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  have h1 := hT n M p (h.mono (le_max_left _ _)) hM ∅ ∅ hP 0 le_rfl (by positivity)
    (by simp; positivity)
  have hFE : familyEdges ((∅ : Finset (Finset (Fin n))) ∪ ∅) = ∅ := by simp [familyEdges]
  have hMN : M ≤ n.choose 2 := by
    have h2 := (hN.room hM (Finset.empty_subset _) (by simp; positivity)).2.2.2.2.1
    rw [Finset.sdiff_empty, card_edgePairs] at h2
    exact Nat.cast_le.mp h2
  have hE : v3LSPlant n M p ∅ 0 0 = 1 := by
    unfold v3LSPlant
    simp [gnmProb_univ hMN]
  rw [hFE] at h1
  simp only [Finset.union_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, hE,
    Finset.disjoint_empty_right, true_and, neg_zero, zero_mul, Real.exp_zero, mul_one] at h1
  rw [gnmProb_eq_exp_indicator, gnmProb_eq_exp_indicator]
  exact h1

/-- `μ_{a+1} < 1 / log L` from the definition of the cutoff. -/
theorem v3ls_mu_succ_lt {n : ℕ} {p : ℝ} (ha : v3ACut n p + 1 ≤ n) :
    v3Mu n p (v3ACut n p + 1) < 1 / Real.log (Real.log (n : ℝ)) := by
  by_contra hge
  push Not at hge
  have hmem : v3ACut n p + 1 ∈ (Finset.range (n + 1)).filter
      (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
  have h1 : v3ACut n p + 1 ≤ v3ACut n p := Finset.le_sup (f := id) hmem
  omega

/-- **(A5) No independent set of size `a + 1`** in `G(n, M)`, `M` typical. -/
theorem v3ls_no_big_indep {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      gnmProb n M (fun G => 0 < indepSetCount G (v3ACut n p + 1)) ≤ ε := by
  obtain ⟨L₁, h61, hnum⟩ := v3ls_num_exists
  refine ⟨max L₁ (Real.exp (2 / ε)), h61.trans (le_max_left _ _), fun n M p h hM => ?_⟩
  have hN := hnum n p (h.mono (le_max_left _ _))
  have hLp := hN.L_pos
  have hL := hN.bd.L_ge
  have hn := hN.n_pos
  have hnexp : (n : ℝ) = Real.exp (v3L n) := (v3ls_exp_L hLp).symm
  obtain ⟨hU, hN1, hN2, hMt, hnL, hn6⟩ := hN.edge_facts hM (Finset.empty_subset _) (by simp; positivity)
  have hMN : M ≤ n.choose 2 := by
    have h2 := (hN.room hM (Finset.empty_subset _) (by simp; positivity)).2.2.2.2.1
    rw [Finset.sdiff_empty, card_edgePairs] at h2
    exact Nat.cast_le.mp h2
  obtain ⟨hs1, -⟩ := hN.size
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := hN.a_facts
  set N : ℝ := (n.choose 2 : ℝ)
  have hN4 : (n : ℝ) ^ 2 / 4 ≤ N := by nlinarith
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN4
  set p' : ℝ := (M : ℝ) / N
  have hnear : |p' - p| ≤ Real.exp (-(7 / 10) * v3L n) := by
    have h1 : p' - p = ((M : ℝ) - p * N) / N := by dsimp only [p']; field_simp
    rw [h1, abs_div, abs_of_pos hNpos]
    calc _ ≤ 2 * n / ((n : ℝ) ^ 2 / 4) := by gcongr
      _ = 8 / n := by field_simp; norm_num
      _ ≤ (v3L n) ^ 4 / n := by
        gcongr
        calc (8 : ℝ) ≤ v3L n ^ 1 := by linarith
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := hN.near_poly
  obtain ⟨hlo, hhi, hhi2, hq⟩ := hN.near hnear
  have hp2 : p ≤ 1 / 1000 := hN.p_le.trans (by rw [div_le_div_iff₀ hLp (by norm_num)]; linarith)
  set a := v3ACut n p
  set B := (a + 1).choose 2
  have hBle : (B : ℝ) ≤ (a : ℝ) ^ 2 := by
    dsimp only [B]; rw [choose_two_cast]; push_cast; nlinarith
  have hshift : (v3q p - v3q p') * (B : ℝ) ≤ 1 / 2 := by
    calc (v3q p - v3q p') * (B : ℝ) ≤ |v3q p' - v3q p| * (B : ℝ) := by
          gcongr; rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ (2 * Real.exp (-(7 / 10) * v3L n)) * (Real.exp (v3L n / 1000)) ^ 2 := by
          gcongr; exact hBle.trans (by gcongr)
      _ = 2 * Real.exp (-(698 / 1000) * v3L n) := by
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ 2 * (1 / (v3L n) ^ 200) := by gcongr; exact hN.exp_small (by norm_num)
      _ ≤ 1 / 2 := by
          have h2 : (v3L n) ^ 1 ≤ (v3L n) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexp12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have hmu1 := v3ls_mu_succ_lt (n := n) (p := p) (by omega)
  have hmark := gnmExp_markov (n := n) (m := M) (t := (1 : ℝ)) one_pos
    (fun G => (indepSetCount G (a + 1) : ℝ)) (fun G => Nat.cast_nonneg _)
  rw [div_one, gnmExp_indepSetCount] at hmark
  refine (gnmProb_mono n M fun G hG => ?_).trans (hmark.trans ?_)
  · exact_mod_cast hG
  have hlogL : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by change (1 : ℝ) < v3L n; linarith)
  have hmu0 : 0 ≤ v3Mu n p (a + 1) := v3Mu_nonneg n _ (by linarith)
  calc (n.choose (a + 1) : ℝ) * ((n.choose 2 - B).choose M : ℝ) / ((n.choose 2).choose M : ℝ)
      = (n.choose (a + 1) : ℝ) * (((n.choose 2 - B).choose M : ℝ) / ((n.choose 2).choose M : ℝ)) := by ring
    _ ≤ (n.choose (a + 1) : ℝ) * (1 - p') ^ B := by
        gcongr
        exact choose_sub_div_choose_le_pow hMN (Nat.cast_pos.mp hNpos) B
    _ = v3Mu n p (a + 1) * Real.exp ((v3q p - v3q p') * (B : ℝ)) := by
        unfold v3Mu
        rw [v3ls_one_sub_pow (by linarith), v3ls_one_sub_pow (by linarith), mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ (1 / Real.log (Real.log (n : ℝ))) * 2 := by
        gcongr
        exact (Real.exp_le_exp.mpr hshift).trans hexp12
    _ ≤ ε := by
        have h1 : 2 / ε ≤ Real.log (Real.log (n : ℝ)) := by
          rw [Real.le_log_iff_exp_le (by change 0 < v3L n; exact hLp)]
          exact (le_max_right _ _).trans h.L_ge
        rw [one_div_mul_eq_div, div_le_iff₀ hlogL]
        rw [div_le_iff₀ hε] at h1
        linarith

end ChiGnpE2E
