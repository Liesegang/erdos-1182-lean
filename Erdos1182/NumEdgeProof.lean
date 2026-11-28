/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.NumDefs

/-!
# The numerical facts about edge sets hold for all large `N`

`numEdge_eventually : ∃ A, 1 ≤ A ∧ ∀ᶠ N in atTop, NumEdge A N` (with `A = 1000`).

All auxiliary declarations are kept in the namespace `NumEdgeAux`, so that their names cannot
clash with declarations of other parts. Structure of the proof:

* `sc_*`: explicit inequalities between powers of a real number `n` with `log n ≥ 10000`
  (every power is written as an exponential of `log n`);
* `Scale N`: the elementary facts about the scale `N` that are used (`scale_of_log`);
* `IdxFacts N i`: the facts about the trajectory and the error sequences at the index `i`;
* one-step inequalities with abstract real variables (`abar_*`, `gW_step`, `bstep_le`,
  `var_first`, `eps_u_sq_le`);
* comparison of the normalisation `gW` with the trajectory, `(9/10) Q̂_i ≤ M gW_i ≤ Q̂_i` for
  `i ≤ hor N` (`gW_bounds`), by induction with the partial sums `dSum` of `abar - a`;
* one lemma per field of `NumEdge` (`gW_pos`, `numEdge_nS`, `numEdge_nW`, `CWn_nonneg`,
  `numEdge_f2a`, `numEdge_f2b`), collected in `numEdge_core`.
-/

@[expose] public section

namespace Erdos1182
namespace TFP

namespace NumEdgeAux

/- ## Explicit inequalities for large `n` -/

/-- `K * exp a ≤ exp b` when `K ≤ (b - a) + 1`. -/
theorem mul_exp_le_exp {a b K : ℝ} (hK : K ≤ b - a + 1) : K * Real.exp a ≤ Real.exp b := by
  have h1 := Real.add_one_le_exp (b - a)
  have h2 : Real.exp b = Real.exp (b - a) * Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem sc_eps {n : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n) :
    n ^ (-(1 / 20 : ℝ)) ≤ 1 / 100 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  rw [Real.log_exp] at hL
  rw [← Real.exp_mul]
  have h := mul_exp_le_exp (a := L * -(1 / 20)) (b := 0) (K := 100) (by linarith)
  rw [Real.exp_zero] at h
  linarith

theorem sc_epsL {n : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n) :
    n ^ (-(1 / 20 : ℝ)) * (Real.log n / 25 + 1) ≤ 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  rw [Real.log_exp] at hL ⊢
  rw [← Real.exp_mul]
  have h := mul_exp_le_exp (a := L * -(1 / 20)) (b := 0) (K := L / 25 + 1) (by linarith)
  rw [Real.exp_zero] at h
  linarith

theorem sc_K {n : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n) :
    1 + 2 * n ^ (51 / 100 : ℝ) + 2 * n ^ (9 / 10 : ℝ) * n ^ (1 / 40 : ℝ)
      ≤ 3 * n ^ (37 / 40 : ℝ) := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  rw [Real.log_exp] at hL
  simp only [← Real.exp_mul]
  have h1 : Real.exp (L * (9 / 10)) * Real.exp (L * (1 / 40)) = Real.exp (L * (37 / 40)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : (1 : ℝ) ≤ Real.exp (L * (51 / 100)) := Real.one_le_exp (by linarith)
  have h3 := mul_exp_le_exp (a := L * (51 / 100)) (b := L * (37 / 40)) (K := 3) (by linarith)
  have h4 : 2 * Real.exp (L * (9 / 10)) * Real.exp (L * (1 / 40))
      = 2 * Real.exp (L * (37 / 40)) := by
    rw [mul_assoc, h1]
  linarith

theorem sc_V1 {n : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n) :
    n ^ (37 / 40 : ℝ) ≤ n ^ (-(107 / 100 : ℝ)) * n ^ 2 * (n ^ (-(1 / 2000 : ℝ))) ^ 3 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  rw [Real.log_exp] at hL
  simp only [← Real.exp_mul]
  have e : Real.exp (L * -(107 / 100)) * Real.exp L ^ 2 * Real.exp (L * -(1 / 2000)) ^ 3
      = Real.exp (L * (1857 / 2000)) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [e]
  exact Real.exp_le_exp.mpr (by linarith)

theorem sc_V2a {n : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n) :
    8 * (n ^ (-(1 / 20 : ℝ)) * (n ^ (9 / 20 : ℝ)) ^ 2)
      ≤ (n ^ (-(1 / 2000 : ℝ))) ^ 4 * n ^ (-(304 / 100 : ℝ)) * n ^ 4 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  rw [Real.log_exp] at hL
  simp only [← Real.exp_mul]
  have e1 : Real.exp (L * -(1 / 20)) * Real.exp (L * (9 / 20)) ^ 2
      = Real.exp (L * (17 / 20)) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have e2 : Real.exp (L * -(1 / 2000)) ^ 4 * Real.exp (L * -(304 / 100)) * Real.exp L ^ 4
      = Real.exp (L * (479 / 500)) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [e1, e2]
  exact mul_exp_le_exp (by linarith)

theorem sc_V2b {n : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n) :
    9 / 1000 * Real.log n * n ^ (-(1 / 20 : ℝ))
      ≤ (n ^ (-(1 / 2000 : ℝ))) ^ 2 * n ^ (-(304 / 100 : ℝ)) * n ^ 3 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  rw [Real.log_exp] at hL ⊢
  simp only [← Real.exp_mul]
  have e2 : Real.exp (L * -(1 / 2000)) ^ 2 * Real.exp (L * -(304 / 100)) * Real.exp L ^ 3
      = Real.exp (L * -(41 / 1000)) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [e2]
  exact mul_exp_le_exp (by linarith)

theorem sc_F2 {n : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n) :
    Real.exp (Real.log n / 100)
        * (144 * n ^ (-(107 / 100 : ℝ)) + 400 * n ^ 2 * n ^ (-(304 / 100 : ℝ)))
        * (n * Real.log n / 1100) ≤ 1 / 4 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  rw [Real.log_exp] at hL ⊢
  simp only [← Real.exp_mul]
  have e1 : Real.exp (L / 100) * Real.exp (L * -(107 / 100)) * Real.exp L
      = Real.exp (L * -(6 / 100)) := by
    simp only [← Real.exp_add]
    congr 1; ring
  have e2 : Real.exp (L / 100) * (Real.exp L ^ 2 * Real.exp (L * -(304 / 100))) * Real.exp L
      = Real.exp (L * -(3 / 100)) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have h1 : Real.exp (L * -(6 / 100)) ≤ Real.exp (L * -(3 / 100)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : 2 * L * Real.exp (L * -(3 / 100)) ≤ 1 := by
    have q := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L * (3 / 100))
    have q2 : 2 * L ≤ Real.exp (L * (3 / 100)) := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ L - 10000)]
    have q3 : Real.exp (L * (3 / 100)) * Real.exp (L * -(3 / 100)) = 1 := by
      rw [← Real.exp_add]
      have e0 : L * (3 / 100) + L * -(3 / 100) = 0 := by ring
      rw [e0, Real.exp_zero]
    have q4 := mul_le_mul_of_nonneg_right q2 (Real.exp_pos (L * -(3 / 100))).le
    linarith
  have e3 : Real.exp (L / 100)
        * (144 * Real.exp (L * -(107 / 100)) + 400 * Real.exp L ^ 2 * Real.exp (L * -(304 / 100)))
        * (Real.exp L * L / 1100)
      = L / 1100 * (144 * (Real.exp (L / 100) * Real.exp (L * -(107 / 100)) * Real.exp L)
        + 400 * (Real.exp (L / 100) * (Real.exp L ^ 2 * Real.exp (L * -(304 / 100)))
          * Real.exp L)) := by ring
  rw [e3, e1, e2]
  have h3 : L / 1100 * (144 * Real.exp (L * -(6 / 100)) + 400 * Real.exp (L * -(3 / 100)))
      ≤ L / 1100 * (544 * Real.exp (L * -(3 / 100))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- The facts about `T = (√γ / 3) n^{3/2} √(log n)`, the real number whose floor is the
horizon. -/
theorem sc_T {n T : ℝ} (hn : 0 < n) (hL : 10000 ≤ Real.log n)
    (hT : T = Real.sqrt (1 / 2000) / 3 * n ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)) :
    4 ≤ T ∧
    n ^ (9 / 20 : ℝ) * n ≤ 3 / 4 * T * n ^ (-(1 / 2000 : ℝ)) ∧
    (∀ k m : ℝ, 0 ≤ k → 1000 * k * Real.sqrt (n * Real.log n) ≤ m → 8800 * k * T ≤ n * m) ∧
    (∀ k m : ℝ, 0 ≤ k → 1000 * k * Real.sqrt (n * Real.log n) ≤ m →
      5 * k * n ^ 2 * Real.log n ≤ 3 / 4 * T * m) := by
  obtain ⟨L, rfl⟩ : ∃ L, n = Real.exp L := ⟨Real.log n, (Real.exp_log hn).symm⟩
  simp only [Real.log_exp, ← Real.exp_mul] at hL hT ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 / 2000) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt L := ⟨_, rfl⟩
  rw [← hs, ← hr] at hT
  have hL0 : 0 ≤ L := by linarith
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = L := by rw [hr]; exact Real.sq_sqrt hL0
  have hslo : 1 / 50 ≤ s := by
    rw [hs]; exact (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  have hshi : s ≤ 1 / 40 := by
    rw [hs, Real.sqrt_le_iff]; constructor <;> norm_num
  have hr1 : 1 ≤ r := by
    rw [hr]; exact (Real.le_sqrt' one_pos).mpr (by rw [one_pow]; linarith)
  have hsqrt : Real.sqrt (Real.exp L * L) = Real.exp (L * (1 / 2)) * r := by
    rw [Real.sqrt_mul (Real.exp_pos L).le, Real.sqrt_eq_rpow (Real.exp L), ← Real.exp_mul, hr]
  have hW : Real.exp (L * (3 / 2)) = Real.exp L * Real.exp (L * (1 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hW2 : Real.exp (L * (1 / 2)) ^ 2 = Real.exp L := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE : 15001 ≤ Real.exp (L * (3 / 2)) := by
    linarith [Real.add_one_le_exp (L * (3 / 2))]
  have hT4 : 4 ≤ T := by
    have h1 : 1 / 50 / 3 * 15001 * 1 ≤ s / 3 * Real.exp (L * (3 / 2)) * r := by
      refine mul_le_mul ?_ hr1 (by norm_num)
        (mul_nonneg (div_nonneg hs0 (by norm_num)) (Real.exp_pos _).le)
      refine mul_le_mul ?_ hE (by norm_num) (div_nonneg hs0 (by norm_num))
      linarith
    rw [hT]; linarith
  refine ⟨hT4, ?_, ?_, ?_⟩
  · have e1 : Real.exp (L * (9 / 20)) * Real.exp L = Real.exp (L * (29 / 20)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (L * (3 / 2)) * Real.exp (L * -(1 / 2000))
        = Real.exp (L * (2999 / 2000)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := mul_exp_le_exp (a := L * (29 / 20)) (b := L * (2999 / 2000)) (K := 200)
      (by linarith)
    have hsr : 1 / 200 ≤ 3 / 4 * (s / 3) * r := by
      linarith [mul_le_mul hslo hr1 (by norm_num) hs0]
    have h3 : 1 / 200 * Real.exp (L * (2999 / 2000))
        ≤ 3 / 4 * (s / 3) * r * Real.exp (L * (2999 / 2000)) :=
      mul_le_mul_of_nonneg_right hsr (Real.exp_pos _).le
    have e3 : 3 / 4 * (s / 3 * Real.exp (L * (3 / 2)) * r) * Real.exp (L * -(1 / 2000))
        = 3 / 4 * (s / 3) * r * (Real.exp (L * (3 / 2)) * Real.exp (L * -(1 / 2000))) := by
      ring
    rw [e1, hT, e3, e2]
    linarith
  · intro k m hk hm
    rw [hsqrt] at hm
    have h1 : Real.exp L * (1000 * k * (Real.exp (L * (1 / 2)) * r)) ≤ Real.exp L * m :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos L).le
    have h2 : 0 ≤ Real.exp L * (k * (Real.exp (L * (1 / 2)) * r)) :=
      mul_nonneg (Real.exp_pos L).le (mul_nonneg hk (mul_nonneg (Real.exp_pos _).le hr0))
    have h3 : 8800 * (s / 3) * (Real.exp L * (k * (Real.exp (L * (1 / 2)) * r)))
        ≤ 1000 * (Real.exp L * (k * (Real.exp (L * (1 / 2)) * r))) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    rw [hT, hW]
    linarith
  · intro k m hk hm
    rw [hsqrt] at hm
    have hT0 : 0 ≤ 3 / 4 * T := by linarith
    have h1 : 3 / 4 * T * (1000 * k * (Real.exp (L * (1 / 2)) * r)) ≤ 3 / 4 * T * m :=
      mul_le_mul_of_nonneg_left hm hT0
    have e : 3 / 4 * T * (1000 * k * (Real.exp (L * (1 / 2)) * r))
        = 250 * s * (k * Real.exp L * Real.exp (L * (1 / 2)) ^ 2 * r ^ 2) := by
      rw [hT, hW]; ring
    rw [e, hW2, hr2] at h1
    have h2 : 0 ≤ k * Real.exp L * Real.exp L * L :=
      mul_nonneg (mul_nonneg (mul_nonneg hk (Real.exp_pos L).le) (Real.exp_pos L).le) hL0
    have h3 : 5 * (k * Real.exp L * Real.exp L * L)
        ≤ 250 * s * (k * Real.exp L * Real.exp L * L) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith

/- ## The scale -/

/-- Elementary facts about the scale `N` (they hold when `log N ≥ 10000`). -/
structure Scale (N : ℕ) : Prop where
  n64 : (64 : ℝ) ≤ N
  L0 : 10000 ≤ Real.log N
  Mlo : (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ)
  Mhi : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2
  eps0 : 0 < (N : ℝ) ^ (-(1 / 20 : ℝ))
  eps : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 100
  epsL : (N : ℝ) ^ (-(1 / 20 : ℝ)) * (Real.log N / 25 + 1) ≤ 1
  S1 : 1 ≤ (N : ℝ) ^ (9 / 20 : ℝ)
  gi0 : 0 < (N : ℝ) ^ (-(1 / 2000 : ℝ))
  H1 : 1 ≤ (hor N : ℝ)
  cH : 40 * (N : ℝ) ^ (9 / 20 : ℝ) * (hor N : ℝ)
    ≤ (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ))
  Hsq : (hor N : ℝ) ^ 2 ≤ 1 / 2000 / 9 * (N : ℝ) ^ 3 * Real.log N
  SgH : (N : ℝ) ^ (9 / 20 : ℝ) * N ≤ (hor N : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ))
  K : 1 + 2 * Dmx N + 2 * (N : ℝ) ^ (9 / 10 : ℝ) * Zmx N ≤ 3 * (N : ℝ) ^ (37 / 40 : ℝ)
  V1 : (N : ℝ) ^ (37 / 40 : ℝ)
    ≤ (N : ℝ) ^ (-(107 / 100 : ℝ)) * (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 3
  V2a : 8 * ((N : ℝ) ^ (-(1 / 20 : ℝ)) * ((N : ℝ) ^ (9 / 20 : ℝ)) ^ 2)
    ≤ ((N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 4 * (N : ℝ) ^ (-(304 / 100 : ℝ)) * (N : ℝ) ^ 4
  V2b : 9 / 1000 * Real.log N * (N : ℝ) ^ (-(1 / 20 : ℝ))
    ≤ ((N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)) * (N : ℝ) ^ 3
  F2 : Real.exp (B0 N)
      * (144 * (N : ℝ) ^ (-(107 / 100 : ℝ)) + 400 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)))
      * ((N : ℝ) * Real.log N / 1100) ≤ 1 / 4
  f2a : ∀ (k : ℕ) (m : ℝ), 1000 * (k : ℝ) * Real.sqrt (N * Real.log N) ≤ m →
    8800 * (k : ℝ) * (hor N : ℝ) ≤ N * m
  f2b : ∀ (k : ℕ) (m : ℝ), 1000 * (k : ℝ) * Real.sqrt (N * Real.log N) ≤ m →
    5 * (k : ℝ) * (N : ℝ) ^ 2 * Real.log N ≤ (hor N : ℝ) * m

theorem scale_of_log {N : ℕ} (hL : 10000 ≤ Real.log N) : Scale N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, Real.log_zero] at hL
    norm_num at hL
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hn1 : (10001 : ℝ) ≤ N := by
    have h := Real.add_one_le_exp (Real.log N)
    rw [Real.exp_log hn] at h
    linarith
  have hM1 : (N.choose 2 : ℝ) = N * (N - 1) / 2 := Nat.cast_choose_two ℝ N
  have hMlo : (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ) := by
    rw [hM1]; linarith [mul_nonneg hn.le (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2)]
  have hMhi : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    rw [hM1]; linarith
  have hMpos : (0 : ℝ) < (N.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hMlo
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt (1 / 2000) / 3 * (N : ℝ) ^ (3 / 2 : ℝ)
      * Real.sqrt (Real.log N) := ⟨_, rfl⟩
  obtain ⟨hT4, hTS, hTa, hTb⟩ := sc_T hn hL hT
  have hHle : (hor N : ℝ) ≤ T := by
    rw [hT]
    unfold hor horizon
    exact Nat.floor_le (by positivity)
  have hHgt : T < (hor N : ℝ) + 1 := by
    rw [hT]
    unfold hor horizon
    exact Nat.lt_floor_add_one _
  have hH34 : 3 / 4 * T ≤ (hor N : ℝ) := by linarith
  have hgi0 : 0 < (N : ℝ) ^ (-(1 / 2000 : ℝ)) := Real.rpow_pos_of_pos hn _
  have hg : 0 < (N : ℝ) ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos hn _
  have hcH : 40 * (N : ℝ) ^ (9 / 20 : ℝ) * (hor N : ℝ)
      ≤ (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) := by
    have h := err_c0 (N := N) (by linarith) (by linarith)
    have e : 40 * (N : ℝ) ^ (9 / 20 : ℝ) * ((N : ℝ) ^ (1 / 2000 : ℝ) / (N.choose 2 : ℝ))
          * (hor N : ℝ)
        = 40 * (N : ℝ) ^ (9 / 20 : ℝ) * (hor N : ℝ) * (N : ℝ) ^ (1 / 2000 : ℝ)
          / (N.choose 2 : ℝ) := by ring
    have h' : 40 * (N : ℝ) ^ (9 / 20 : ℝ) * (hor N : ℝ) * (N : ℝ) ^ (1 / 2000 : ℝ)
        / (N.choose 2 : ℝ) ≤ 1 := by
      rw [← e]; exact h
    rw [div_le_one hMpos] at h'
    rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, le_div_iff₀ hg]
    exact h'
  exact
    { n64 := by linarith
      L0 := hL
      Mlo := hMlo
      Mhi := hMhi
      eps0 := Real.rpow_pos_of_pos hn _
      eps := sc_eps hn hL
      epsL := sc_epsL hn hL
      S1 := Real.one_le_rpow (by linarith) (by norm_num)
      gi0 := hgi0
      H1 := by linarith
      cH := hcH
      Hsq := horizon_sq_le (γ := 1 / 2000) (by norm_num) N
      SgH := le_trans hTS (mul_le_mul_of_nonneg_right hH34 hgi0.le)
      K := sc_K hn hL
      V1 := sc_V1 hn hL
      V2a := sc_V2a hn hL
      V2b := sc_V2b hn hL
      F2 := sc_F2 hn hL
      f2a := by
        intro k m hm
        have h1 := hTa (k : ℝ) m (Nat.cast_nonneg k) hm
        have h2 : 8800 * (k : ℝ) * (hor N : ℝ) ≤ 8800 * (k : ℝ) * T :=
          mul_le_mul_of_nonneg_left hHle (by positivity)
        linarith
      f2b := by
        intro k m hm
        have h1 := hTb (k : ℝ) m (Nat.cast_nonneg k) hm
        have hm0 : 0 ≤ m := le_trans (by positivity) hm
        have h2 : 3 / 4 * T * m ≤ (hor N : ℝ) * m := mul_le_mul_of_nonneg_right hH34 hm0
        linarith }

/- ## One-step inequalities with abstract variables -/

/-- `a ≤ abar`. -/
theorem abar_ge_a {Q y eY eQ ε : ℝ} (hQ : 0 < Q) (hy : 0 ≤ y) (hY0 : 0 ≤ eY)
    (hQ0 : 0 ≤ eQ) (hQe : eQ ≤ ε * Q) (hε : ε ≤ 1 / 2) :
    (1 + y) / Q ≤ (1 + y + eY) / (Q - eQ) := by
  have hεQ : ε * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right hε hQ.le
  have hd : 0 < Q - eQ := by linarith
  rw [div_le_div_iff₀ hQ hd]
  have h1 : 0 ≤ (1 + y) * eQ := mul_nonneg (by linarith) hQ0
  have h2 : 0 ≤ eY * Q := mul_nonneg hY0 hQ.le
  linarith

/-- `abar ≤ 1`. -/
theorem abar_le_one {Q y eY eQ ε S : ℝ} (hQ : 0 < Q) (hy : 0 ≤ y)
    (hY : eY ≤ ε * (y + S)) (hQe : eQ ≤ ε * Q) (hε : ε ≤ 1 / 100) (hS : 0 ≤ S)
    (hyQ : 1 + y ≤ Q / 64) (hSQ : S ≤ Q / 40) :
    (1 + y + eY) / (Q - eQ) ≤ 1 := by
  have h1 : ε * (y + S) ≤ 1 / 100 * (y + S) := mul_le_mul_of_nonneg_right hε (by linarith)
  have h2 : ε * Q ≤ 1 / 100 * Q := mul_le_mul_of_nonneg_right hε hQ.le
  have hd : 0 < Q - eQ := by linarith
  rw [div_le_one hd]
  linarith

/-- `abar - a ≤ ε (4 a + 2 S / Q)`. -/
theorem abar_sub_a_le {Q y eY eQ ε S : ℝ} (hQ : 0 < Q) (hy : 0 ≤ y)
    (hY : eY ≤ ε * (y + S)) (hQe : eQ ≤ ε * Q) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hS : 0 ≤ S) :
    (1 + y + eY) / (Q - eQ) - (1 + y) / Q ≤ ε * (4 * ((1 + y) / Q) + 2 * (S / Q)) := by
  have hεQ : ε * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right hε hQ.le
  have hd : 0 < Q - eQ := by linarith
  have hW0 : 0 ≤ 4 * (1 + y) + 2 * S := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + y) + ε * (4 * (1 + y) + 2 * S) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    have h := mul_nonneg hε0 hW0
    rw [hX]; linarith
  have e : (1 + y) / Q + ε * (4 * ((1 + y) / Q) + 2 * (S / Q)) = X / Q := by
    rw [hX]; ring
  have key : (1 + y + eY) / (Q - eQ) ≤ X / Q := by
    rw [div_le_div_iff₀ hd hQ]
    have h1 : X * (Q * (1 - ε)) ≤ X * (Q - eQ) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0
    have h4 : ε * (1 / 2 * (4 * (1 + y) + 2 * S)) ≤ ε * ((1 - ε) * (4 * (1 + y) + 2 * S)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hW0) hε0
    have h2 : 1 + y + eY ≤ X * (1 - ε) := by
      rw [hX]; linarith
    have h3 : (1 + y + eY) * Q ≤ X * (1 - ε) * Q := mul_le_mul_of_nonneg_right h2 hQ.le
    linarith
  linarith

/-- One step of the comparison of `gW` with the trajectory. Here `G = M gW_i`, `a = a_i`,
`b = abar_i` and `D = ∑_{j<i} (abar_j - a_j)`. -/
theorem gW_step {G Q a b D : ℝ} (hlo : Q * (1 - 2 * D) ≤ G) (hhi : G ≤ Q) (hQ : 0 ≤ Q)
    (hD : 0 ≤ D) (hab : a ≤ b) (hb : b ≤ 1) (ha : a ≤ 1 / 2) :
    Q * (1 - a) * (1 - 2 * (D + (b - a))) ≤ G * (1 - b) ∧ G * (1 - b) ≤ Q * (1 - a) := by
  have hb' : 0 ≤ 1 - b := by linarith
  constructor
  · have h1 : Q * (1 - 2 * D) * (1 - b) ≤ G * (1 - b) := mul_le_mul_of_nonneg_right hlo hb'
    have h2 : 0 ≤ Q * ((b - a) * (1 + 2 * D - 2 * a)) :=
      mul_nonneg hQ (mul_nonneg (by linarith) (by linarith))
    linarith
  · have h1 : G * (1 - b) ≤ Q * (1 - b) := mul_le_mul_of_nonneg_right hhi hb'
    have h2 : Q * (1 - b) ≤ Q * (1 - a) := mul_le_mul_of_nonneg_left (by linarith) hQ
    linarith

/-- `abar (abar - alow) ≤ 18 ε u²` with `u = (1 + ŷ + S) / Q̂`. -/
theorem abar_alow_le {Q y eY eQ ε S : ℝ} (hQ : 0 < Q) (hy : 0 ≤ y) (hY0 : 0 ≤ eY)
    (hY : eY ≤ ε * (y + S)) (hQ0 : 0 ≤ eQ) (hQe : eQ ≤ ε * Q) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (hS : 0 ≤ S) :
    (1 + y + eY) / (Q - eQ)
        * ((1 + y + eY) / (Q - eQ) - (1 + max (y - eY) 0) / (Q + eQ))
      ≤ 18 * ε * ((1 + y + S) / Q) ^ 2 := by
  have hεQ : ε * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right hε hQ.le
  have hd1 : 0 < Q - eQ := by linarith
  have hd2 : 0 < Q + eQ := by linarith
  have hw : 0 ≤ 1 + y + S := by linarith
  have hεw : ε * (y + S) ≤ 1 / 2 * (y + S) := mul_le_mul_of_nonneg_right hε (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + y + S) / Q := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg hw hQ.le
  rw [← hu]
  -- `abar ≤ 3 u`
  have h1 : (1 + y + eY) / (Q - eQ) ≤ 3 * u := by
    rw [hu, ← mul_div_assoc, div_le_div_iff₀ hd1 hQ]
    have a1 : (1 + y + eY) * Q ≤ 3 / 2 * (1 + y + S) * Q :=
      mul_le_mul_of_nonneg_right (by linarith) hQ.le
    have a2 : 3 * (1 + y + S) * (Q / 2) ≤ 3 * (1 + y + S) * (Q - eQ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h0 : 0 ≤ (1 + y + eY) / (Q - eQ) := div_nonneg (by linarith) hd1.le
  -- `alow` from below
  have h2 : (1 + y - eY) / (Q + eQ) ≤ (1 + max (y - eY) 0) / (Q + eQ) :=
    div_le_div_of_nonneg_right (by linarith [le_max_left (y - eY) 0]) hd2.le
  -- `abar - alow ≤ 6 ε u`
  have h3 : (1 + y + eY) / (Q - eQ) - (1 + y - eY) / (Q + eQ) ≤ 6 * ε * u := by
    rw [div_sub_div _ _ hd1.ne' hd2.ne', hu, ← mul_div_assoc,
      div_le_div_iff₀ (mul_pos hd1 hd2) hQ]
    have b1 : (1 + y + eY) * (Q + eQ) - (Q - eQ) * (1 + y - eY)
        = 2 * eY * Q + 2 * (1 + y) * eQ := by ring
    have b2 : eY * Q ≤ ε * (y + S) * Q := mul_le_mul_of_nonneg_right hY hQ.le
    have b3 : (1 + y) * eQ ≤ (1 + y) * (ε * Q) := mul_le_mul_of_nonneg_left hQe (by linarith)
    have b0 : 0 ≤ ε * Q * (1 + S) := mul_nonneg (mul_nonneg hε0 hQ.le) (by linarith)
    have b4 : 2 * eY * Q + 2 * (1 + y) * eQ ≤ 4 * (ε * Q) * (1 + y + S) := by linarith
    have b5 : 3 / 4 * Q ^ 2 ≤ (Q - eQ) * (Q + eQ) := by
      linarith [mul_nonneg hQ0 (by linarith : 0 ≤ 1 / 2 * Q - eQ),
        mul_nonneg hQ.le (by linarith : 0 ≤ 1 / 2 * Q - eQ)]
    have b6 : (2 * eY * Q + 2 * (1 + y) * eQ) * Q ≤ 4 * (ε * Q) * (1 + y + S) * Q :=
      mul_le_mul_of_nonneg_right b4 hQ.le
    have b7 : 6 * ε * (1 + y + S) * (3 / 4 * Q ^ 2)
        ≤ 6 * ε * (1 + y + S) * ((Q - eQ) * (Q + eQ)) :=
      mul_le_mul_of_nonneg_left b5 (mul_nonneg (mul_nonneg (by norm_num) hε0) hw)
    have b8 : 0 ≤ ε * (1 + y + S) * Q ^ 2 := mul_nonneg (mul_nonneg hε0 hw) (sq_nonneg Q)
    rw [b1]
    linarith
  have h4 : (1 + y + eY) / (Q - eQ) - (1 + max (y - eY) 0) / (Q + eQ) ≤ 6 * ε * u := by
    linarith
  calc (1 + y + eY) / (Q - eQ)
        * ((1 + y + eY) / (Q - eQ) - (1 + max (y - eY) 0) / (Q + eQ))
      ≤ (1 + y + eY) / (Q - eQ) * (6 * ε * u) := mul_le_mul_of_nonneg_left h4 h0
    _ ≤ 3 * u * (6 * ε * u) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg (by norm_num) hε0) hu0)
    _ = 18 * ε * u ^ 2 := by ring

/-- The bound for the largest increment in the Bennett step:
`(1 + ŷ + eY) / gW_{i+1} ≤ 11 H / n`. -/
theorem bstep_le {Q y eY G n M H ε S gi : ℝ} (hQ : 0 < Q) (hM : 0 < M) (hn : 0 < n)
    (hH : 0 < H) (hG0 : 0 < G) (hG : 4 / 5 * Q ≤ G * M) (hy0 : 0 ≤ y)
    (hy : y ≤ 9 * H * Q / n ^ 3) (hY : eY ≤ ε * (y + S)) (hε : ε ≤ 1 / 100) (hS1 : 1 ≤ S)
    (hM2 : M ≤ n ^ 2 / 2) (hQlo : M * gi ≤ Q) (hsc : S * n ≤ H * gi) :
    (1 + y + eY) / G ≤ 11 * H / n := by
  rw [div_le_div_iff₀ hG0 hn]
  have h1 : eY ≤ 1 / 100 * (y + S) :=
    le_trans hY (mul_le_mul_of_nonneg_right hε (by linarith))
  have h2 : S * n * M ≤ H * Q := by
    calc S * n * M ≤ H * gi * M := mul_le_mul_of_nonneg_right hsc hM.le
      _ = H * (M * gi) := by ring
      _ ≤ H * Q := mul_le_mul_of_nonneg_left hQlo hH.le
  have h3 : y * n ^ 3 ≤ 9 * H * Q := by
    rwa [le_div_iff₀ (pow_pos hn 3)] at hy
  have h4 : y * n * M ≤ y * n * (n ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hM2 (mul_nonneg hy0 hn.le)
  have h5 : 0 ≤ H * Q := mul_nonneg hH.le hQ.le
  have h6 : 11 * H * (4 / 5 * Q) ≤ 11 * H * (G * M) :=
    mul_le_mul_of_nonneg_left hG (by linarith)
  have h7 : (1 + y + eY) * n * M ≤ (2 * S + 101 / 100 * y) * n * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hn.le) hM.le
  have key : (1 + y + eY) * n * M ≤ 11 * H * G * M := by linarith
  exact le_of_mul_le_mul_right key hM

/-- The first term of the variance bound. Here `K = 1 + 2 Dmx + 2 ΔW Zmx`, `p1 = n^{37/40}`,
`p2 = n^{-107/100}` and `gi = n^{-1/2000}`. -/
theorem var_first {m K G M n gi p1 p2 : ℝ} (hm : 0 ≤ m) (hK : K ≤ 3 * p1) (hp1 : 0 ≤ p1)
    (hG : 4 / 5 * gi ≤ G) (hgi : 0 < gi) (hMlo : n ^ 2 / 4 ≤ M) (hn : 0 < n)
    (hV1 : p1 ≤ p2 * n ^ 2 * gi ^ 3) (hp2 : 0 ≤ p2) :
    3 * m * K / (M * gi / 2 * G ^ 2) ≤ 144 * m * p2 := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hMlo
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hG2 : (4 / 5 * gi) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hG 2
  have hden : 0 < M * gi / 2 * G ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have h0 : n ^ 2 / 4 * gi / 2 ≤ M * gi / 2 := by
    have h := mul_le_mul_of_nonneg_right hMlo hgi.le
    linarith
  have h1 : n ^ 2 / 4 * gi / 2 * (4 / 5 * gi) ^ 2 ≤ M * gi / 2 * G ^ 2 :=
    mul_le_mul h0 hG2 (by positivity) (by positivity)
  have h2 : m * K ≤ m * (3 * p1) := mul_le_mul_of_nonneg_left hK hm
  have h3 : m * p1 ≤ m * (p2 * n ^ 2 * gi ^ 3) := mul_le_mul_of_nonneg_left hV1 hm
  have h4 : 144 * m * p2 * (n ^ 2 / 4 * gi / 2 * (4 / 5 * gi) ^ 2)
      ≤ 144 * m * p2 * (M * gi / 2 * G ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num) hm) hp2)
  have h5 : 0 ≤ m * p1 := mul_nonneg hm hp1
  linarith

/-- `ε u² ≤ 17 gi² p₃` for `u = (1 + ŷ + S) / Q̂`, where `t1 = 8 S / (n² gi)` and
`t2 = 9 H / n³`. -/
theorem eps_u_sq_le {u t1 t2 Q y S M n H gi ε p3 L : ℝ}
    (hQ : 0 < Q) (hu0 : 0 ≤ u) (ht10 : 0 ≤ t1)
    (hu : u * Q = 1 + y + S) (hy : y * n ^ 3 ≤ 9 * H * Q) (hS1 : 1 ≤ S)
    (hQlo : M * gi ≤ Q) (hgi : 0 < gi) (hMlo : n ^ 2 / 4 ≤ M) (hn : 0 < n)
    (hε0 : 0 ≤ ε) (ht1 : t1 * (n ^ 2 * gi) = 8 * S) (ht2 : t2 * n ^ 3 = 9 * H)
    (hHsq : H ^ 2 ≤ 1 / 2000 / 9 * n ^ 3 * L)
    (hV2a : 8 * (ε * S ^ 2) ≤ gi ^ 4 * p3 * n ^ 4)
    (hV2b : 9 / 1000 * L * ε ≤ gi ^ 2 * p3 * n ^ 3) :
    ε * u ^ 2 ≤ 17 * gi ^ 2 * p3 := by
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  -- `u ≤ t1 + t2`
  have h1 : y ≤ t2 * Q := by
    have h : y * n ^ 3 ≤ t2 * Q * n ^ 3 := by
      have e : t2 * Q * n ^ 3 = t2 * n ^ 3 * Q := by ring
      rw [e, ht2]; exact hy
    exact le_of_mul_le_mul_right h hn3
  have h2 : 2 * S ≤ t1 * Q := by
    have a1 : n ^ 2 / 4 * gi ≤ Q := le_trans (mul_le_mul_of_nonneg_right hMlo hgi.le) hQlo
    have a2 : t1 * (n ^ 2 / 4 * gi) ≤ t1 * Q := mul_le_mul_of_nonneg_left a1 ht10
    have a3 : t1 * (n ^ 2 / 4 * gi) = 2 * S := by
      have e : t1 * (n ^ 2 / 4 * gi) = t1 * (n ^ 2 * gi) / 4 := by ring
      rw [e, ht1]; ring
    linarith
  have h3 : u ≤ t1 + t2 := by
    have h : u * Q ≤ (t1 + t2) * Q := by rw [hu]; linarith
    exact le_of_mul_le_mul_right h hQ
  -- squares
  have h4 : u ^ 2 ≤ 2 * t1 ^ 2 + 2 * t2 ^ 2 := by
    have h := pow_le_pow_left₀ hu0 h3 2
    linarith [sq_nonneg (t1 - t2)]
  have h5 : ε * t1 ^ 2 ≤ 8 * gi ^ 2 * p3 := by
    have a : ε * t1 ^ 2 * (n ^ 4 * gi ^ 2) ≤ 8 * gi ^ 2 * p3 * (n ^ 4 * gi ^ 2) := by
      have e : ε * t1 ^ 2 * (n ^ 4 * gi ^ 2) = ε * (t1 * (n ^ 2 * gi)) ^ 2 := by ring
      rw [e, ht1]
      linarith
    exact le_of_mul_le_mul_right a (by positivity)
  have h6 : ε * t2 ^ 2 ≤ 1 / 2 * (gi ^ 2 * p3) := by
    have a : ε * t2 ^ 2 * n ^ 6 ≤ 1 / 2 * (gi ^ 2 * p3) * n ^ 6 := by
      have e : ε * t2 ^ 2 * n ^ 6 = ε * (t2 * n ^ 3) ^ 2 := by ring
      rw [e, ht2]
      have a1 : ε * H ^ 2 ≤ ε * (1 / 2000 / 9 * n ^ 3 * L) :=
        mul_le_mul_of_nonneg_left hHsq hε0
      have a2 : 9 / 1000 * L * ε * n ^ 3 ≤ gi ^ 2 * p3 * n ^ 3 * n ^ 3 :=
        mul_le_mul_of_nonneg_right hV2b hn3.le
      linarith
    exact le_of_mul_le_mul_right a (by positivity)
  calc ε * u ^ 2 ≤ ε * (2 * t1 ^ 2 + 2 * t2 ^ 2) := mul_le_mul_of_nonneg_left h4 hε0
    _ = 2 * (ε * t1 ^ 2) + 2 * (ε * t2 ^ 2) := by ring
    _ ≤ 17 * gi ^ 2 * p3 := by linarith

/- ## The facts about the trajectory and the errors -/

/-- The facts about the trajectory and the error sequences at the index `i`. -/
structure IdxFacts (N i : ℕ) : Prop where
  Qlo : (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) ≤ Qh N i
  Qhi : Qh N i ≤ (N.choose 2 : ℝ)
  y0 : 0 ≤ yh N i
  yhi : yh N i ≤ 9 * (i : ℝ) * Qh N i / (N : ℝ) ^ 3
  ale : (1 + yh N i) / Qh N i ≤ 1 / (N : ℝ)
  asum : aSum N i ≤ 1 / 2000 * Real.log N
  eYlo : (N : ℝ) ^ (7 / 20 : ℝ) ≤ eY N i
  eYhi : eY N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * (yh N i + (N : ℝ) ^ (9 / 20 : ℝ))
  eQ0 : 0 ≤ eQ N i
  eQhi : eQ N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * Qh N i

section Compare

variable {N : ℕ}

theorem Scale.npos (sc : Scale N) : (0 : ℝ) < N := by linarith [sc.n64]

theorem Scale.Mpos (sc : Scale N) : (0 : ℝ) < (N.choose 2 : ℝ) := by
  have hn := sc.npos
  exact lt_of_lt_of_le (by positivity) sc.Mlo

theorem Scale.Hpos (sc : Scale N) : (0 : ℝ) < (hor N : ℝ) := by linarith [sc.H1]

theorem Scale.Lnonneg (sc : Scale N) : 0 ≤ Real.log N := by linarith [sc.L0]

theorem Scale.eps_half (sc : Scale N) : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 2 := by
  linarith [sc.eps]

theorem Scale.S0 (sc : Scale N) : (0 : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) := by linarith [sc.S1]

theorem IdxFacts.Qpos (sc : Scale N) {i : ℕ} (h : IdxFacts N i) : 0 < Qh N i :=
  lt_of_lt_of_le (mul_pos sc.Mpos sc.gi0) h.Qlo

theorem IdxFacts.eY0 {i : ℕ} (h : IdxFacts N i) : 0 ≤ eY N i :=
  le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) h.eYlo

/-- `1 + ŷ ≤ Q̂ / 64`. -/
theorem IdxFacts.one_add_y_le (sc : Scale N) {i : ℕ} (h : IdxFacts N i) :
    1 + yh N i ≤ Qh N i / 64 := by
  have hQ := h.Qpos sc
  have h1 := h.ale
  rw [div_le_iff₀ hQ] at h1
  have h2 : 1 / (N : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) sc.n64
  have h3 : 1 / (N : ℝ) * Qh N i ≤ 1 / 64 * Qh N i := mul_le_mul_of_nonneg_right h2 hQ.le
  linarith

/-- `S₀ ≤ Q̂ / 40`. -/
theorem IdxFacts.S_le (sc : Scale N) {i : ℕ} (h : IdxFacts N i) :
    (N : ℝ) ^ (9 / 20 : ℝ) ≤ Qh N i / 40 := by
  have h1 := sc.cH
  have h2 := h.Qlo
  have h3 : 40 * (N : ℝ) ^ (9 / 20 : ℝ) * 1 ≤ 40 * (N : ℝ) ^ (9 / 20 : ℝ) * (hor N : ℝ) :=
    mul_le_mul_of_nonneg_left sc.H1 (mul_nonneg (by norm_num) sc.S0)
  linarith

/-- `ŷ ≤ 9 H Q̂ / N³`. -/
theorem IdxFacts.y_le (sc : Scale N) {i : ℕ} (hi : i ≤ hor N) (h : IdxFacts N i) :
    yh N i ≤ 9 * (hor N : ℝ) * Qh N i / (N : ℝ) ^ 3 := by
  have hQ := h.Qpos sc
  have hn := sc.npos
  have hi' : (i : ℝ) ≤ (hor N : ℝ) := Nat.cast_le.mpr hi
  refine le_trans h.yhi ?_
  refine div_le_div_of_nonneg_right ?_ (pow_pos hn 3).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (by norm_num)) hQ.le

/-- At one index: `a ≤ abar ≤ 1`, and `abar - a` is small. -/
theorem delta_bounds (sc : Scale N) {i : ℕ} (h : IdxFacts N i) :
    (1 + yh N i) / Qh N i ≤ abar N i ∧ abar N i ≤ 1 ∧
    abar N i - (1 + yh N i) / Qh N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ))
      * (4 * ((1 + yh N i) / Qh N i) + 2 * ((N : ℝ) ^ (9 / 20 : ℝ)
        / ((N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ))))) := by
  have hQ := h.Qpos sc
  have hε0 := sc.eps0.le
  have hMg : 0 < (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) := mul_pos sc.Mpos sc.gi0
  refine ⟨?_, ?_, ?_⟩
  · exact abar_ge_a hQ h.y0 h.eY0 h.eQ0 h.eQhi sc.eps_half
  · exact abar_le_one hQ h.y0 h.eYhi h.eQhi sc.eps sc.S0 (h.one_add_y_le sc) (h.S_le sc)
  · have h1 : abar N i - (1 + yh N i) / Qh N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ))
        * (4 * ((1 + yh N i) / Qh N i) + 2 * ((N : ℝ) ^ (9 / 20 : ℝ) / Qh N i)) :=
      abar_sub_a_le hQ h.y0 h.eYhi h.eQhi hε0 sc.eps_half sc.S0
    have h2 : (N : ℝ) ^ (9 / 20 : ℝ) / Qh N i
        ≤ (N : ℝ) ^ (9 / 20 : ℝ) / ((N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ))) :=
      div_le_div_of_nonneg_left sc.S0 hMg h.Qlo
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hε0)
    linarith

/-- Partial sums of `abar_j - a_j`. -/
noncomputable def dSum (N i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (abar N j - (1 + yh N j) / Qh N j)

theorem dSum_zero (N : ℕ) : dSum N 0 = 0 := by
  unfold dSum
  exact Finset.sum_range_zero _

theorem dSum_succ (N i : ℕ) :
    dSum N (i + 1) = dSum N i + (abar N i - (1 + yh N i) / Qh N i) := by
  unfold dSum
  exact Finset.sum_range_succ _ i

/-- The partial sums `dSum` are bounded by the partial sums of `a_j`. -/
theorem dSum_bounds {ε c : ℝ} {I : ℕ}
    (hδ : ∀ i < I, 0 ≤ abar N i - (1 + yh N i) / Qh N i ∧
      abar N i - (1 + yh N i) / Qh N i ≤ ε * (4 * ((1 + yh N i) / Qh N i) + c)) :
    ∀ i ≤ I, 0 ≤ dSum N i ∧ dSum N i ≤ ε * (4 * aSum N i + c * (i : ℝ)) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [dSum_zero, aSum_zero]
    constructor
    · exact le_refl _
    · simp
  | succ i ih =>
    intro hi
    obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨d0, d1⟩ := hδ i hi
    rw [dSum_succ, aSum_succ]
    refine ⟨by linarith, ?_⟩
    have e : ε * (4 * (aSum N i + (1 + yh N i) / Qh N i) + c * ((i + 1 : ℕ) : ℝ))
        = ε * (4 * aSum N i + c * (i : ℝ)) + ε * (4 * ((1 + yh N i) / Qh N i) + c) := by
      push_cast; ring
    rw [e]
    linarith

/-- `0 ≤ dSum ≤ 1/20` up to the horizon. -/
theorem dSum_le (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) :
    ∀ i ≤ hor N, 0 ≤ dSum N i ∧ dSum N i ≤ 1 / 20 := by
  intro i hi
  have hε0 := sc.eps0.le
  have hMg : 0 < (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) := mul_pos sc.Mpos sc.gi0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * ((N : ℝ) ^ (9 / 20 : ℝ)
      / ((N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]; exact mul_nonneg (by norm_num) (div_nonneg sc.S0 hMg.le)
  have hcH : c * (hor N : ℝ) ≤ 1 / 20 := by
    have h1 : (N : ℝ) ^ (9 / 20 : ℝ) / ((N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)))
        * (hor N : ℝ) ≤ 1 / 40 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hMg]
      linarith [sc.cH]
    rw [hc]; linarith
  have hδ : ∀ j < hor N, 0 ≤ abar N j - (1 + yh N j) / Qh N j ∧
      abar N j - (1 + yh N j) / Qh N j
        ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * (4 * ((1 + yh N j) / Qh N j) + c) := by
    intro j hj
    obtain ⟨d0, -, d1⟩ := delta_bounds sc (hF j hj.le)
    rw [hc]
    exact ⟨by linarith, d1⟩
  obtain ⟨h0, h1⟩ := dSum_bounds hδ i hi
  refine ⟨h0, le_trans h1 ?_⟩
  have ha : aSum N i ≤ 1 / 2000 * Real.log N := (hF i hi).asum
  have hci : c * (i : ℝ) ≤ 1 / 20 :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hc0) hcH
  have h2 : (N : ℝ) ^ (-(1 / 20 : ℝ)) * (4 * aSum N i + c * (i : ℝ))
      ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * (4 * (1 / 2000 * Real.log N) + 1 / 20) :=
    mul_le_mul_of_nonneg_left (by linarith) hε0
  have h3 := sc.epsL
  linarith

/-- The invariant of the comparison of `gW` with the trajectory. -/
theorem gW_inv (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) :
    ∀ i ≤ hor N, Qh N i * (1 - 2 * dSum N i) ≤ gW N i * (N.choose 2 : ℝ) ∧
      gW N i * (N.choose 2 : ℝ) ≤ Qh N i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [gW_zero, Qh_zero, dSum_zero]
    constructor <;> simp
  | succ i ih =>
    intro hi
    have hi' : i ≤ hor N := Nat.le_of_succ_le hi
    obtain ⟨h1, h2⟩ := ih hi'
    have hf := hF i hi'
    have hQ := hf.Qpos sc
    have hQne : Qh N i ≠ 0 := hQ.ne'
    obtain ⟨d0, d1, -⟩ := delta_bounds sc hf
    obtain ⟨D0, -⟩ := dSum_le sc hF i hi'
    have ha : (1 + yh N i) / Qh N i ≤ 1 / 2 := by
      have h3 := hf.one_add_y_le sc
      rw [div_le_iff₀ hQ]
      linarith
    have hQs : Qh N (i + 1) = Qh N i * (1 - (1 + yh N i) / Qh N i) := by
      rw [Qh_succ]
      field_simp
      ring
    obtain ⟨s1, s2⟩ := gW_step h1 h2 hQ.le D0 d0 d1 ha
    rw [gW_succ, dSum_succ, hQs]
    constructor
    · calc Qh N i * (1 - (1 + yh N i) / Qh N i)
            * (1 - 2 * (dSum N i + (abar N i - (1 + yh N i) / Qh N i)))
          ≤ gW N i * (N.choose 2 : ℝ) * (1 - abar N i) := s1
        _ = gW N i * (1 - abar N i) * (N.choose 2 : ℝ) := by ring
    · calc gW N i * (1 - abar N i) * (N.choose 2 : ℝ)
          = gW N i * (N.choose 2 : ℝ) * (1 - abar N i) := by ring
        _ ≤ Qh N i * (1 - (1 + yh N i) / Qh N i) := s2

/-- `(9/10) Q̂_i ≤ M gW_i ≤ Q̂_i` up to the horizon. -/
theorem gW_bounds (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) :
    ∀ i ≤ hor N, 9 / 10 * Qh N i ≤ gW N i * (N.choose 2 : ℝ) ∧
      gW N i * (N.choose 2 : ℝ) ≤ Qh N i := by
  intro i hi
  obtain ⟨h1, h2⟩ := gW_inv sc hF i hi
  obtain ⟨-, D1⟩ := dSum_le sc hF i hi
  have hQ := (hF i hi).Qpos sc
  refine ⟨?_, h2⟩
  have h3 : Qh N i * (9 / 10) ≤ Qh N i * (1 - 2 * dSum N i) :=
    mul_le_mul_of_nonneg_left (by linarith) hQ.le
  linarith

theorem gW_pos (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) :
    ∀ i ≤ hor N, 0 < gW N i := by
  intro i hi
  obtain ⟨h1, -⟩ := gW_bounds sc hF i hi
  have hQ := (hF i hi).Qpos sc
  have h2 : 0 < gW N i * (N.choose 2 : ℝ) := by linarith
  exact (mul_pos_iff_of_pos_right sc.Mpos).mp h2

/-- `(4/5) Q̂_i ≤ M gW_{i+1}` before the horizon. -/
theorem gW_succ_lower (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) :
    ∀ i < hor N, 4 / 5 * Qh N i ≤ gW N (i + 1) * (N.choose 2 : ℝ) := by
  intro i hi
  obtain ⟨h1, -⟩ := gW_bounds sc hF (i + 1) hi
  have hf := hF i hi.le
  have hQ := hf.Qpos sc
  have h2 := hf.one_add_y_le sc
  rw [Qh_succ] at h1
  linarith

/- ## The fields of `NumEdge` -/

theorem numEdge_nS (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) {i : ℕ} (hi : i < hor N) :
    2 * (Qh N i + eQ N i) ≤ 5 * (N.choose 2 : ℝ) * gW N i := by
  have hf := hF i hi.le
  have hQ := hf.Qpos sc
  obtain ⟨h1, -⟩ := gW_bounds sc hF i hi.le
  have h2 : (N : ℝ) ^ (-(1 / 20 : ℝ)) * Qh N i ≤ 1 / 100 * Qh N i :=
    mul_le_mul_of_nonneg_right sc.eps hQ.le
  have h3 := hf.eQhi
  linarith

theorem lamWn_nonneg (sc : Scale N) : 0 ≤ lamWn N := by
  unfold lamWn B0
  exact div_nonneg (div_nonneg sc.Lnonneg (by norm_num))
    (div_nonneg (mul_nonneg (by norm_num) sc.Hpos.le) sc.npos.le)

theorem B0_nonneg (sc : Scale N) : 0 ≤ B0 N := by
  unfold B0
  exact div_nonneg sc.Lnonneg (by norm_num)

/-- The increments in the Bennett step are bounded by `B0 / lamWn`. -/
theorem bennett_bound (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) {i : ℕ}
    (hi : i < hor N) :
    lamWn N * ((1 + yh N i + eY N i) / gW N (i + 1)) ≤ B0 N := by
  have hf := hF i hi.le
  have hQ := hf.Qpos sc
  have hn := sc.npos
  have hH := sc.Hpos
  have hG := gW_succ_lower sc hF i hi
  have hG0 := gW_pos sc hF (i + 1) hi
  have hX : (1 + yh N i + eY N i) / gW N (i + 1) ≤ 11 * (hor N : ℝ) / N :=
    bstep_le hQ sc.Mpos hn hH hG0 hG hf.y0 (hf.y_le sc hi.le) hf.eYhi sc.eps sc.S1 sc.Mhi
      hf.Qlo sc.SgH
  have hd : 0 < 11 * (hor N : ℝ) / N := div_pos (mul_pos (by norm_num) hH) hn
  have e : lamWn N * (11 * (hor N : ℝ) / N) = B0 N := by
    unfold lamWn
    exact div_mul_cancel₀ _ hd.ne'
  calc lamWn N * ((1 + yh N i + eY N i) / gW N (i + 1))
      ≤ lamWn N * (11 * (hor N : ℝ) / N) := mul_le_mul_of_nonneg_left hX (lamWn_nonneg sc)
    _ = B0 N := e

/-- The variance condition of `NumW`. -/
theorem var_bound (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) {i : ℕ} (hi : i < hor N)
    {m : ℝ} (hm : 0 ≤ m) :
    (3 * m * (1 + 2 * Dmx N + 2 * (N : ℝ) ^ (9 / 10 : ℝ) * Zmx N))
        / (Qmin N * gW N (i + 1) ^ 2)
      + abar N i * (abar N i - alow N i) * m ^ 2 / gW N (i + 1) ^ 2 ≤ vWn N m := by
  have hf := hF i hi.le
  have hQ := hf.Qpos sc
  have hn := sc.npos
  have hM := sc.Mpos
  have hgi := sc.gi0
  have hε0 := sc.eps0.le
  have hG := gW_succ_lower sc hF i hi
  have hG0 := gW_pos sc hF (i + 1) hi
  have hp1 : 0 ≤ (N : ℝ) ^ (37 / 40 : ℝ) := Real.rpow_nonneg hn.le _
  have hp2 : 0 ≤ (N : ℝ) ^ (-(107 / 100 : ℝ)) := Real.rpow_nonneg hn.le _
  have hp3 : 0 ≤ (N : ℝ) ^ (-(304 / 100 : ℝ)) := Real.rpow_nonneg hn.le _
  -- `gW ≥ (4/5) N^{-γ}`
  have hGgi : 4 / 5 * (N : ℝ) ^ (-(1 / 2000 : ℝ)) ≤ gW N (i + 1) := by
    have h1 : 4 / 5 * (N : ℝ) ^ (-(1 / 2000 : ℝ)) * (N.choose 2 : ℝ)
        ≤ gW N (i + 1) * (N.choose 2 : ℝ) := by
      have h := hf.Qlo
      linarith
    exact le_of_mul_le_mul_right h1 hM
  have hG2 : (4 / 5 * (N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 2 ≤ gW N (i + 1) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hgi.le) hGgi 2
  -- first term
  have hfirst : (3 * m * (1 + 2 * Dmx N + 2 * (N : ℝ) ^ (9 / 10 : ℝ) * Zmx N))
      / (Qmin N * gW N (i + 1) ^ 2) ≤ 144 * m * (N : ℝ) ^ (-(107 / 100 : ℝ)) := by
    unfold Qmin
    exact var_first hm sc.K hp1 hGgi hgi sc.Mlo hn sc.V1 hp2
  -- second term
  have h1 : abar N i * (abar N i - alow N i) ≤ 18 * (N : ℝ) ^ (-(1 / 20 : ℝ))
      * ((1 + yh N i + (N : ℝ) ^ (9 / 20 : ℝ)) / Qh N i) ^ 2 :=
    abar_alow_le hQ hf.y0 hf.eY0 hf.eYhi hf.eQ0 hf.eQhi hε0 sc.eps_half sc.S0
  have h2 : (N : ℝ) ^ (-(1 / 20 : ℝ)) * ((1 + yh N i + (N : ℝ) ^ (9 / 20 : ℝ)) / Qh N i) ^ 2
      ≤ 17 * ((N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)) := by
    have hy := hf.y_le sc hi.le
    rw [le_div_iff₀ (pow_pos hn 3)] at hy
    have hng : 0 < (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2000 : ℝ)) := mul_pos (pow_pos hn 2) hgi
    have hw : 0 ≤ 1 + yh N i + (N : ℝ) ^ (9 / 20 : ℝ) := by
      linarith [hf.y0, sc.S0]
    exact eps_u_sq_le (u := (1 + yh N i + (N : ℝ) ^ (9 / 20 : ℝ)) / Qh N i)
      (t1 := 8 * (N : ℝ) ^ (9 / 20 : ℝ) / ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2000 : ℝ))))
      (t2 := 9 * (hor N : ℝ) / (N : ℝ) ^ 3) (L := Real.log N)
      hQ (div_nonneg hw hQ.le)
      (div_nonneg (mul_nonneg (by norm_num) sc.S0) hng.le)
      (div_mul_cancel₀ _ hQ.ne') hy sc.S1 hf.Qlo hgi sc.Mlo hn hε0
      (div_mul_cancel₀ _ hng.ne') (div_mul_cancel₀ _ (pow_pos hn 3).ne')
      sc.Hsq sc.V2a sc.V2b
  have hsecond : abar N i * (abar N i - alow N i) * m ^ 2 / gW N (i + 1) ^ 2
      ≤ 800 * m ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)) := by
    rw [div_le_iff₀ (pow_pos hG0 2)]
    have h3 : abar N i * (abar N i - alow N i) * m ^ 2
        ≤ 18 * (17 * ((N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)))
          * m ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg m)
    have h4 : 800 * m ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ))
          * (4 / 5 * (N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 2
        ≤ 800 * m ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)) * gW N (i + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hG2
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m)) hp3)
    have h5 : 0 ≤ ((N : ℝ) ^ (-(1 / 2000 : ℝ))) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)) * m ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hp3) (sq_nonneg m)
    linarith
  unfold vWn
  linarith

theorem numEdge_nW (sc : Scale N) (hF : ∀ i ≤ hor N, IdxFacts N i) {m : ℝ} (hm : 0 ≤ m) :
    NumW N m ((N : ℝ) ^ (9 / 10 : ℝ)) (lamWn N) (B0 N) (vWn N m) := by
  unfold NumW
  refine ⟨lamWn_nonneg sc, B0_nonneg sc, fun i hi => ?_⟩
  exact ⟨gW_pos sc hF i hi.le, gW_pos sc hF (i + 1) hi, bennett_bound sc hF hi,
    var_bound sc hF hi hm⟩

theorem CWn_nonneg (N : ℕ) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ CWn N m := by
  unfold CWn vWn
  have h1 : 0 ≤ (N : ℝ) ^ (-(107 / 100 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h2 : 0 ≤ (N : ℝ) ^ (-(304 / 100 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h3 : 0 ≤ 144 * m * (N : ℝ) ^ (-(107 / 100 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hm) h1
  have h4 : 0 ≤ 800 * m ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m)) h2
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (by linarith))

/-- The potential threshold for an edge set with at least `1000 k √(N log N)` pairs. -/
theorem numEdge_f2a (sc : Scale N) {k : ℕ} {m : ℝ} (hk : 1 ≤ k)
    (hm : 1000 * (k : ℝ) * Real.sqrt (N * Real.log N) ≤ m) (hmM : m ≤ (N.choose 2 : ℝ)) :
    8 * (N : ℝ) ^ k ≤ LamW N m := by
  have hn := sc.npos
  have hH := sc.Hpos
  have hL0 := sc.Lnonneg
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have hlam := lamWn_nonneg sc
  have hp3 : 0 ≤ (N : ℝ) ^ (-(304 / 100 : ℝ)) := Real.rpow_nonneg hn.le _
  -- `lamWn * hor = N log N / 1100`
  have hd : 0 < 11 * (hor N : ℝ) / N := div_pos (mul_pos (by norm_num) hH) hn
  have e0 : 11 * (hor N : ℝ) / N * N = 11 * (hor N : ℝ) := div_mul_cancel₀ _ hn.ne'
  have e1 : lamWn N * (11 * (hor N : ℝ) / N) = B0 N := by
    unfold lamWn
    exact div_mul_cancel₀ _ hd.ne'
  have hlamH : lamWn N * (hor N : ℝ) = N * Real.log N / 1100 := by
    have e2 : lamWn N * (11 * (hor N : ℝ)) = B0 N * N := by
      calc lamWn N * (11 * (hor N : ℝ)) = lamWn N * (11 * (hor N : ℝ) / N * N) := by rw [e0]
        _ = lamWn N * (11 * (hor N : ℝ) / N) * N := by ring
        _ = B0 N * N := by rw [e1]
    unfold B0 at e2
    linarith
  -- the allowance `vWn`
  have h2m : 2 * m ≤ (N : ℝ) ^ 2 := by linarith [sc.Mhi]
  have hv : vWn N m ≤ m * (144 * (N : ℝ) ^ (-(107 / 100 : ℝ))
      + 400 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ))) := by
    unfold vWn
    have h := mul_le_mul_of_nonneg_left h2m (mul_nonneg hm0 hp3)
    linarith
  -- `CWn * hor ≤ lamWn * (m / 4)`
  have hC : CWn N m * (hor N : ℝ) ≤ lamWn N * (m / 4) := by
    have e : CWn N m * (hor N : ℝ)
        = lamWn N * (Real.exp (B0 N) * vWn N m * (lamWn N * (hor N : ℝ))) := by
      unfold CWn; ring
    rw [e, hlamH]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    have h2 := mul_le_mul_of_nonneg_left sc.F2 hm0
    calc Real.exp (B0 N) * vWn N m * ((N : ℝ) * Real.log N / 1100)
        ≤ Real.exp (B0 N) * (m * (144 * (N : ℝ) ^ (-(107 / 100 : ℝ))
          + 400 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ))))
            * ((N : ℝ) * Real.log N / 1100) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
            (div_nonneg (mul_nonneg hn.le hL0) (by norm_num))
      _ = m * (Real.exp (B0 N) * (144 * (N : ℝ) ^ (-(107 / 100 : ℝ))
          + 400 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ)))
            * ((N : ℝ) * Real.log N / 1100)) := by ring
      _ ≤ m * (1 / 4) := h2
      _ = m / 4 := by ring
  -- `2 k log N ≤ lamWn * (m / 4)`
  have hlamm : 2 * (k : ℝ) * Real.log N ≤ lamWn N * (m / 4) := by
    have h1 := sc.f2a k m hm
    have h2 := mul_le_mul_of_nonneg_left h1 hL0
    have h3 : 2 * (k : ℝ) * Real.log N * (hor N : ℝ) ≤ lamWn N * (m / 4) * (hor N : ℝ) := by
      have e : lamWn N * (m / 4) * (hor N : ℝ) = lamWn N * (hor N : ℝ) * (m / 4) := by ring
      rw [e, hlamH]
      linarith
    exact le_of_mul_le_mul_right h3 hH
  -- conclusion
  unfold LamW
  have hpow : (N : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log N) := by
    rw [Real.exp_nat_mul, Real.exp_log hn]
  have h8 : (8 : ℝ) ≤ Real.exp (Real.log N) := by
    rw [Real.exp_log hn]; linarith [sc.n64]
  have h9 : 8 * (N : ℝ) ^ k ≤ Real.exp (Real.log N + (k : ℝ) * Real.log N) := by
    rw [Real.exp_add, hpow]
    exact mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
  refine le_trans h9 (Real.exp_le_exp.mpr ?_)
  have h10 : Real.log N ≤ (k : ℝ) * Real.log N := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1) hL0]
  have e : lamWn N * (m / 2) = 2 * (lamWn N * (m / 4)) := by ring
  rw [e]
  linarith

/-- The survival probability of an edge set with at least `1000 k √(N log N)` pairs. -/
theorem numEdge_f2b (sc : Scale N) {k : ℕ} {m : ℝ} (hk : 1 ≤ k)
    (hm : 1000 * (k : ℝ) * Real.sqrt (N * Real.log N) ≤ m) (hmM : m ≤ (N.choose 2 : ℝ)) :
    (N : ℝ) ^ k * (1 - m / (5 * (N.choose 2 : ℝ))) ^ hor N ≤ 1 / 8 := by
  have hn := sc.npos
  have hM := sc.Mpos
  have hL0 := sc.Lnonneg
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5M : 0 < 5 * (N.choose 2 : ℝ) := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = m / (5 * (N.choose 2 : ℝ)) := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one h5M]; linarith
  have hHx : 2 * (k : ℝ) * Real.log N ≤ (hor N : ℝ) * x := by
    rw [hx, mul_div_assoc', le_div_iff₀ h5M]
    have h1 := sc.f2b k m hm
    have h2 : 2 * (k : ℝ) * Real.log N * (N.choose 2 : ℝ)
        ≤ 2 * (k : ℝ) * Real.log N * ((N : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left sc.Mhi (mul_nonneg (by linarith) hL0)
    linarith
  have h1 : (1 - x) ^ hor N ≤ Real.exp (-((hor N : ℝ) * x)) := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - x) (Real.one_sub_le_exp_neg x) (hor N)
    rw [← Real.exp_nat_mul] at h
    have e : (hor N : ℝ) * -x = -((hor N : ℝ) * x) := by ring
    rw [e] at h
    exact h
  have hpow : (N : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log N) := by
    rw [Real.exp_nat_mul, Real.exp_log hn]
  have h8 : (8 : ℝ) ≤ Real.exp (Real.log N) := by
    rw [Real.exp_log hn]; linarith [sc.n64]
  have h2 : (N : ℝ) ^ k * (1 - x) ^ hor N
      ≤ Real.exp ((k : ℝ) * Real.log N) * Real.exp (-((hor N : ℝ) * x)) := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h3 : Real.exp ((k : ℝ) * Real.log N) * Real.exp (-((hor N : ℝ) * x))
      ≤ Real.exp (-Real.log N) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h10 : Real.log N ≤ (k : ℝ) * Real.log N := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1) hL0]
    linarith
  have h4 : Real.exp (-Real.log N) * 8 ≤ 1 := by
    have h5 : Real.exp (-Real.log N) * Real.exp (Real.log N) = 1 := by
      rw [← Real.exp_add]; simp
    have h6 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (-Real.log N)).le
    linarith
  linarith

end Compare

/-- All fields of `NumEdge 1000 N` for one `N` with `log N ≥ 10000`, from the conclusions of
`traj_facts` and `err_facts`. -/
theorem numEdge_core {N : ℕ} (hL : 10000 ≤ Real.log N)
    (hT : ∀ i ≤ horizon (1 / 2000) N,
      (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) ≤ Qh N i ∧ Qh N i ≤ N.choose 2 ∧
      0 ≤ yh N i ∧ yh N i ≤ 9 * i * Qh N i / (N : ℝ) ^ 3 ∧
      0 < xh N i ∧ xh N i ≤ ((N : ℝ) - 2) * (Qh N i / N.choose 2) ^ 2 ∧
      (1 + yh N i) / Qh N i ≤ 1 / N ∧
      ∑ j ∈ Finset.range i, (1 + yh N j) / Qh N j ≤ 1 / 2000 * Real.log N)
    (hE : ∀ i ≤ horizon (1 / 2000) N,
      (N : ℝ) ^ (17 / 20 : ℝ) ≤ eX N i ∧ eX N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * xh N i ∧
      (N : ℝ) ^ (7 / 20 : ℝ) ≤ eY N i ∧
      eY N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * (yh N i + (N : ℝ) ^ (9 / 20 : ℝ)) ∧
      0 ≤ eQ N i ∧ eQ N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * Qh N i) :
    NumEdge 1000 N := by
  have sc := scale_of_log hL
  have hF : ∀ i ≤ hor N, IdxFacts N i := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hT i hi
    obtain ⟨-, -, e3, e4, e5, e6⟩ := hE i hi
    exact ⟨h1, h2, h3, h4, h7, h8, e3, e4, e5, e6⟩
  exact
    { gpos := fun i hi => gW_pos sc hF i hi
      nS := fun i hi => numEdge_nS sc hF hi
      nW := fun m hm0 _ => numEdge_nW sc hF hm0
      cW0 := fun m hm0 => CWn_nonneg N hm0
      f2 := fun k m hk _ hm hmM => ⟨numEdge_f2a sc hk hm hmM, numEdge_f2b sc hk hm hmM⟩ }

end NumEdgeAux

/-- **The numerical facts about edge sets hold for all large `N`** (with the density constant
`A = 1000`). -/
theorem numEdge_eventually : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ N : ℕ in Filter.atTop, NumEdge A N := by
  refine ⟨1000, by norm_num, ?_⟩
  have e2 : ∀ᶠ N : ℕ in Filter.atTop, (10000 : ℝ) ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      10000
  have e3 := traj_facts (γ := 1 / 2000) (by norm_num) (by norm_num)
  have e4 := err_facts
  filter_upwards [e2, e3, e4] with N h2 h3 h4
  exact NumEdgeAux.numEdge_core h2 h3 h4

end TFP
end Erdos1182

end
