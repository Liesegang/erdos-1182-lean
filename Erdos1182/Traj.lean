/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Summary

/-!
# Erdős Problem 1182: reference trajectory and error sequences

Pure real analysis on two recursively defined sequences, used for the analysis of the early
triangle-free process on `K_N`.

* `traj N i = (Q̂_i, x̂_i, ŷ_i)` is the reference trajectory (`Qh`, `xh`, `yh`), defined by the same
  one-step recursion as the expected changes of the process;
* `err N i = (eX_i, eY_i, eQ_i)` are the error sequences;
* `horizon γ N = ⌊(√γ / 3) N^{3/2} √(log N)⌋` is the number of steps.

Main results:

* `traj_facts`: for `0 < γ ≤ 1/100` and all large `N`, up to the horizon the trajectory satisfies
  `M N^{-γ} ≤ Q̂ ≤ M` (`M = N.choose 2`), `0 ≤ ŷ ≤ 9 i Q̂ / N³`, `0 < x̂ ≤ (N - 2) (Q̂ / M)²`,
  `(1 + ŷ) / Q̂ ≤ 1 / N` and `∑_{j < i} (1 + ŷ_j) / Q̂_j ≤ γ log N`;
* `err_facts`: for `γ = 1/2000` and all large `N`, up to the horizon
  `N^{17/20} ≤ eX ≤ N^{-1/20} x̂`, `N^{7/20} ≤ eY ≤ N^{-1/20} (ŷ + N^{9/20})`,
  `0 ≤ eQ ≤ N^{-1/20} Q̂`.

Structure of the proofs: one-step algebraic lemmas (`traj_step`, `err_step_X`, `err_step_Y`,
`err_step_Q`), inductions with abstract constants (`traj_inv`, `err_inv`), and the estimates for
large `N` (`traj_core`, `err_core`), which only need a lower bound for `N` and for `log N`.
-/

@[expose] public section

namespace Erdos1182
namespace TFP

/- ## Definitions -/

/-- Reference trajectory `(Q̂, x̂, ŷ)`. -/
noncomputable def traj (N : ℕ) : ℕ → ℝ × ℝ × ℝ
  | 0 => ((N.choose 2 : ℝ), (N : ℝ) - 2, 0)
  | i + 1 =>
    ((traj N i).1 - 1 - (traj N i).2.2,
     (traj N i).2.1 - (traj N i).2.1 * (2 + 2 * (traj N i).2.2) / (traj N i).1,
     (traj N i).2.2 + (2 * (traj N i).2.1 - (traj N i).2.2 * (1 + (traj N i).2.2)) / (traj N i).1)

/-- The trajectory of the number of open pairs. -/
noncomputable def Qh (N i : ℕ) : ℝ := (traj N i).1
/-- The trajectory of the open-open counts. -/
noncomputable def xh (N i : ℕ) : ℝ := (traj N i).2.1
/-- The trajectory of the closing counts. -/
noncomputable def yh (N i : ℕ) : ℝ := (traj N i).2.2

/-- The number of steps of the process that is analysed. -/
noncomputable def horizon (γ : ℝ) (N : ℕ) : ℕ :=
  ⌊Real.sqrt γ / 3 * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N)⌋₊

/-- Error sequences `(eX, eY, eQ)`. -/
noncomputable def err (N : ℕ) : ℕ → ℝ × ℝ × ℝ
  | 0 => ((N : ℝ) ^ (17 / 20 : ℝ), (N : ℝ) ^ (7 / 20 : ℝ), 0)
  | i + 1 =>
    ((err N i).1 + (2 * (2 + 2 * yh N i) * (err N i).1 + 8 * xh N i * (err N i).2.1
        + 8 * xh N i * (2 + 2 * yh N i) * ((err N i).2.2 / Qh N i)) / Qh N i,
     (err N i).2.1 + (2 * (err N i).1 + 8 * ((err N i).2.2 / Qh N i) * xh N i
        + (err N i).2.1 * (1 + 2 * yh N i + (err N i).2.1)
        + 2 * ((err N i).2.2 / Qh N i) * (yh N i + (err N i).2.1) * (1 + yh N i + (err N i).2.1)) / Qh N i,
     (err N i).2.2 + (err N i).2.1)

/-- The error allowed for the open-open counts. -/
noncomputable def eX (N i : ℕ) : ℝ := (err N i).1
/-- The error allowed for the closing counts. -/
noncomputable def eY (N i : ℕ) : ℝ := (err N i).2.1
/-- The error allowed for the number of open pairs. -/
noncomputable def eQ (N i : ℕ) : ℝ := (err N i).2.2

/- ## Unfolding lemmas -/

theorem Qh_zero (N : ℕ) : Qh N 0 = (N.choose 2 : ℝ) := rfl
theorem xh_zero (N : ℕ) : xh N 0 = (N : ℝ) - 2 := rfl
theorem yh_zero (N : ℕ) : yh N 0 = 0 := rfl

theorem Qh_succ (N i : ℕ) : Qh N (i + 1) = Qh N i - 1 - yh N i := rfl

theorem xh_succ (N i : ℕ) :
    xh N (i + 1) = xh N i - xh N i * (2 + 2 * yh N i) / Qh N i := rfl

theorem yh_succ (N i : ℕ) :
    yh N (i + 1) = yh N i + (2 * xh N i - yh N i * (1 + yh N i)) / Qh N i := rfl

theorem eX_zero (N : ℕ) : eX N 0 = (N : ℝ) ^ (17 / 20 : ℝ) := rfl
theorem eY_zero (N : ℕ) : eY N 0 = (N : ℝ) ^ (7 / 20 : ℝ) := rfl
theorem eQ_zero (N : ℕ) : eQ N 0 = 0 := rfl

theorem eX_succ (N i : ℕ) :
    eX N (i + 1) = eX N i + (2 * (2 + 2 * yh N i) * eX N i + 8 * xh N i * eY N i
        + 8 * xh N i * (2 + 2 * yh N i) * (eQ N i / Qh N i)) / Qh N i := rfl

theorem eY_succ (N i : ℕ) :
    eY N (i + 1) = eY N i + (2 * eX N i + 8 * (eQ N i / Qh N i) * xh N i
        + eY N i * (1 + 2 * yh N i + eY N i)
        + 2 * (eQ N i / Qh N i) * (yh N i + eY N i) * (1 + yh N i + eY N i)) / Qh N i := rfl

theorem eQ_succ (N i : ℕ) : eQ N (i + 1) = eQ N i + eY N i := rfl

/-- Partial sums of `a_j = (1 + ŷ_j) / Q̂_j`. -/
noncomputable def aSum (N i : ℕ) : ℝ := ∑ j ∈ Finset.range i, (1 + yh N j) / Qh N j

theorem aSum_zero (N : ℕ) : aSum N 0 = 0 := by
  unfold aSum
  exact Finset.sum_range_zero _

theorem aSum_succ (N i : ℕ) : aSum N (i + 1) = aSum N i + (1 + yh N i) / Qh N i := by
  unfold aSum
  exact Finset.sum_range_succ _ i

/- ## One step of the trajectory -/

/-- `exp (-(4/3) a) ≤ 1 - a` for `0 ≤ a ≤ 1/4`. -/
theorem exp_neg_le_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4) :
    Real.exp (-(4 / 3 * a)) ≤ 1 - a := by
  have h1 : 4 / 3 * a + 1 ≤ Real.exp (4 / 3 * a) := Real.add_one_le_exp _
  have h3 : (1 - a) * (4 / 3 * a + 1) ≤ (1 - a) * Real.exp (4 / 3 * a) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : 0 ≤ a * (1 / 4 - a) := mul_nonneg ha0 (sub_nonneg.mpr ha)
  have h2 : 1 ≤ (1 - a) * Real.exp (4 / 3 * a) := by nlinarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h2

/-- One step of the trajectory recursion. Here `u = N - 2`, `t = 9 i / N³`, `k = 9 / N³`. -/
theorem traj_step {Q x y M u t k : ℝ} (hQ : 0 < Q) (hM : 0 < M) (hx : 0 < x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (ha : (1 + y) / Q ≤ 1 / 9)
    (hxu : x ≤ u * (Q / M) ^ 2) (huk : 2 * u ≤ 8 / 9 * k * M ^ 2) (hyt : y ≤ t * Q) :
    0 < Q - 1 - y ∧ Q - 1 - y ≤ Q ∧
    0 < x - x * (2 + 2 * y) / Q ∧
    x - x * (2 + 2 * y) / Q ≤ u * ((Q - 1 - y) / M) ^ 2 ∧
    0 ≤ y + (2 * x - y * (1 + y)) / Q ∧
    y + (2 * x - y * (1 + y)) / Q ≤ (t + k) * (Q - 1 - y) := by
  have hQ0 : Q ≠ 0 := hQ.ne'
  have hM0 : M ≠ 0 := hM.ne'
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (1 + y) / Q := ⟨_, rfl⟩
  rw [← hadef] at ha
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  have hy' : 1 + y = a * Q := by rw [hadef]; field_simp
  have eQ' : Q - 1 - y = Q * (1 - a) := by linarith
  have eX' : x - x * (2 + 2 * y) / Q = x * (1 - 2 * a) := by rw [hadef]; ring
  have eY' : y + (2 * x - y * (1 + y)) / Q = y * (1 - a) + 2 * x / Q := by rw [hadef]; ring
  have h2x : 2 * x / Q ≤ 8 / 9 * k * Q := by
    have h1 : 2 * x ≤ 2 * u * (Q / M) ^ 2 := by linarith
    have h2 : 2 * u * (Q / M) ^ 2 ≤ 8 / 9 * k * M ^ 2 * (Q / M) ^ 2 :=
      mul_le_mul_of_nonneg_right huk (sq_nonneg _)
    have h3 : 8 / 9 * k * M ^ 2 * (Q / M) ^ 2 = 8 / 9 * k * Q * Q := by field_simp
    rw [div_le_iff₀ hQ]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eQ']; exact mul_pos hQ (by linarith)
  · linarith
  · rw [eX']; exact mul_pos hx (by linarith)
  · rw [eX', eQ']
    have h1 : x * (1 - 2 * a) ≤ x * (1 - a) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg a]) hx.le
    have h2 : x * (1 - a) ^ 2 ≤ u * (Q / M) ^ 2 * (1 - a) ^ 2 :=
      mul_le_mul_of_nonneg_right hxu (sq_nonneg _)
    have h3 : u * (Q / M) ^ 2 * (1 - a) ^ 2 = u * (Q * (1 - a) / M) ^ 2 := by ring
    linarith
  · rw [eY']
    have h1 : 0 ≤ y * (1 - a) := mul_nonneg hy (by linarith)
    have h2 : 0 ≤ 2 * x / Q := by positivity
    linarith
  · rw [eY', eQ']
    have h1 : y * (1 - a) ≤ t * Q * (1 - a) := mul_le_mul_of_nonneg_right hyt (by linarith)
    have h2 : 8 / 9 * (k * Q) ≤ (1 - a) * (k * Q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- The bound for `a = (1 + ŷ) / Q̂` that follows from the invariant. -/
theorem a_le_of_inv {Q y A m c : ℝ} (hQ : 0 < Q) (hA : 0 ≤ A) (h2 : 1 ≤ A * m) (hm : m ≤ Q)
    (hy : y ≤ c * Q) : (1 + y) / Q ≤ A + c := by
  rw [div_le_iff₀ hQ]
  have h : A * m ≤ A * Q := mul_le_mul_of_nonneg_left hm hA
  linarith

/- ## One step of the error sequences -/

theorem gron_poly_x {a s : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) (hs : 0 ≤ s) :
    1 + 40 * a + 32 * s ≤ (1 + 60 * a + 40 * s) * (1 - 2 * a) := by
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha), mul_nonneg hs (sub_nonneg.mpr ha)]

theorem gron_poly_q {a s : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) (hs : 0 ≤ s) :
    1 + 16 * a + 16 * s ≤ (1 + 60 * a + 40 * s) * (1 - a) := by
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha), mul_nonneg hs (sub_nonneg.mpr ha)]

/-- The errors `eX` do not decrease. -/
theorem err_mono_X {Q x y eX eY eQ : ℝ} (hQ : 0 < Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX0 : 0 ≤ eX) (hY0 : 0 ≤ eY) (hQ0 : 0 ≤ eQ) :
    eX ≤ eX + (2 * (2 + 2 * y) * eX + 8 * x * eY + 8 * x * (2 + 2 * y) * (eQ / Q)) / Q :=
  le_add_of_nonneg_right (by positivity)

/-- The errors `eY` do not decrease. -/
theorem err_mono_Y {Q x y eX eY eQ : ℝ} (hQ : 0 < Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX0 : 0 ≤ eX) (hY0 : 0 ≤ eY) (hQ0 : 0 ≤ eQ) :
    eY ≤ eY + (2 * eX + 8 * (eQ / Q) * x + eY * (1 + 2 * y + eY)
        + 2 * (eQ / Q) * (y + eY) * (1 + y + eY)) / Q :=
  le_add_of_nonneg_right (by positivity)

/-- One step of the Gronwall invariant for `eX`. -/
theorem err_step_X {Q x y eX eY eQ Φ Φ' S₀ : ℝ} (hQ : 0 < Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hS : 0 ≤ S₀) (ha : (1 + y) / Q ≤ 1 / 10) (hΦ : 0 ≤ Φ)
    (hX : eX ≤ Φ / 4 * x) (hY : eY ≤ Φ * (y + S₀)) (hQe : eQ ≤ Φ / 16 * Q)
    (hΦ' : Φ * (1 + 60 * ((1 + y) / Q) + 40 * (S₀ / Q)) ≤ Φ') :
    eX + (2 * (2 + 2 * y) * eX + 8 * x * eY + 8 * x * (2 + 2 * y) * (eQ / Q)) / Q
      ≤ Φ' / 4 * (x - x * (2 + 2 * y) / Q) := by
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (1 + y) / Q := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = S₀ / Q := ⟨_, rfl⟩
  rw [← hadef] at ha hΦ'
  rw [← hsdef] at hΦ'
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hyq : y / Q ≤ a := by
    rw [hadef]; exact div_le_div_of_nonneg_right (by linarith) hQ.le
  have hk : eQ / Q ≤ Φ / 16 := by rw [div_le_iff₀ hQ]; exact hQe
  have e1 : eX + (2 * (2 + 2 * y) * eX + 8 * x * eY + 8 * x * (2 + 2 * y) * (eQ / Q)) / Q
      = eX * (1 + 4 * a) + 8 * (x / Q) * eY + 16 * (x * a) * (eQ / Q) := by
    rw [hadef]; ring
  have e2 : x - x * (2 + 2 * y) / Q = x * (1 - 2 * a) := by rw [hadef]; ring
  rw [e1, e2]
  have t1 : eX * (1 + 4 * a) ≤ Φ / 4 * x * (1 + 4 * a) :=
    mul_le_mul_of_nonneg_right hX (by linarith)
  have t2 : 8 * (x / Q) * eY ≤ 8 * (x / Q) * (Φ * (y + S₀)) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have t2' : 8 * (x / Q) * (Φ * (y + S₀)) ≤ 8 * (Φ * x) * (a + s) := by
    have e : 8 * (x / Q) * (Φ * (y + S₀)) = 8 * (Φ * x) * (y / Q + s) := by
      rw [hsdef]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t3 : 16 * (x * a) * (eQ / Q) ≤ 16 * (x * a) * (Φ / 16) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have t4 : Φ / 4 * x * (1 + 40 * a + 32 * s)
      ≤ Φ / 4 * x * ((1 + 60 * a + 40 * s) * (1 - 2 * a)) :=
    mul_le_mul_of_nonneg_left (gron_poly_x ha0 ha hs0) (by positivity)
  have t5 : Φ * (1 + 60 * a + 40 * s) / 4 * (x * (1 - 2 * a)) ≤ Φ' / 4 * (x * (1 - 2 * a)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hx (by linarith))
  have e3 : Φ / 4 * x * (1 + 4 * a) + 8 * (Φ * x) * (a + s) + 16 * (x * a) * (Φ / 16)
      = Φ / 4 * x * (1 + 40 * a + 32 * s) := by ring
  have e4 : Φ / 4 * x * ((1 + 60 * a + 40 * s) * (1 - 2 * a))
      = Φ * (1 + 60 * a + 40 * s) / 4 * (x * (1 - 2 * a)) := by ring
  linarith

/-- One step of the Gronwall invariant for `eQ`. -/
theorem err_step_Q {Q y eY eQ Φ Φ' S₀ : ℝ} (hQ : 0 < Q) (hy : 0 ≤ y)
    (hS : 0 ≤ S₀) (ha : (1 + y) / Q ≤ 1 / 10) (hΦ : 0 ≤ Φ)
    (hY : eY ≤ Φ * (y + S₀)) (hQe : eQ ≤ Φ / 16 * Q)
    (hΦ' : Φ * (1 + 60 * ((1 + y) / Q) + 40 * (S₀ / Q)) ≤ Φ') :
    eQ + eY ≤ Φ' / 16 * (Q - 1 - y) := by
  have hQne : Q ≠ 0 := hQ.ne'
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (1 + y) / Q := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = S₀ / Q := ⟨_, rfl⟩
  rw [← hadef] at ha hΦ'
  rw [← hsdef] at hΦ'
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hy' : 1 + y = a * Q := by rw [hadef]; field_simp
  have hS' : S₀ = s * Q := by rw [hsdef]; field_simp
  have t1 : Φ * (y + S₀) ≤ Φ * ((a + s) * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) hΦ
  have t2 : Φ / 16 * Q * (1 + 16 * a + 16 * s)
      ≤ Φ / 16 * Q * ((1 + 60 * a + 40 * s) * (1 - a)) :=
    mul_le_mul_of_nonneg_left (gron_poly_q ha0 ha hs0) (by positivity)
  have t3 : Φ * (1 + 60 * a + 40 * s) / 16 * (Q * (1 - a)) ≤ Φ' / 16 * (Q * (1 - a)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hQ.le (by linarith))
  have e1 : Q - 1 - y = Q * (1 - a) := by linarith
  rw [e1]
  have e2 : Φ / 16 * Q + Φ * ((a + s) * Q) = Φ / 16 * Q * (1 + 16 * a + 16 * s) := by ring
  have e3 : Φ / 16 * Q * ((1 + 60 * a + 40 * s) * (1 - a))
      = Φ * (1 + 60 * a + 40 * s) / 16 * (Q * (1 - a)) := by ring
  linarith

/-- One step of the Gronwall invariant for `eY`. -/
theorem err_step_Y {Q x y eX eY eQ Φ Φ' S₀ : ℝ} (hQ : 0 < Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hS : 0 ≤ S₀) (ha : (1 + y) / Q ≤ 1 / 10) (hΦ : 0 ≤ Φ) (hΦ1 : Φ ≤ 1)
    (hY0 : 0 ≤ eY) (hQ0 : 0 ≤ eQ)
    (hX : eX ≤ Φ / 4 * x) (hY : eY ≤ Φ * (y + S₀)) (hQe : eQ ≤ Φ / 16 * Q)
    (hΦ' : Φ * (1 + 60 * ((1 + y) / Q) + 40 * (S₀ / Q)) ≤ Φ') :
    eY + (2 * eX + 8 * (eQ / Q) * x + eY * (1 + 2 * y + eY)
        + 2 * (eQ / Q) * (y + eY) * (1 + y + eY)) / Q
      ≤ Φ' * (y + (2 * x - y * (1 + y)) / Q + S₀) := by
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = (1 + y) / Q := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = S₀ / Q := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = eQ / Q := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = x / Q := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = eY / Q := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = y + S₀ := ⟨_, rfl⟩
  rw [← hadef] at ha hΦ'
  rw [← hsdef] at hΦ'
  rw [← hwdef] at hY
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hk0 : 0 ≤ k := by rw [hkdef]; positivity
  have hp0 : 0 ≤ p := by rw [hpdef]; positivity
  have hz0 : 0 ≤ z := by rw [hzdef]; positivity
  have hw0 : 0 ≤ w := by rw [hwdef]; positivity
  have hyw : y ≤ w := by rw [hwdef]; linarith
  have hk : k ≤ Φ / 16 := by rw [hkdef, div_le_iff₀ hQ]; exact hQe
  have hyq0 : 0 ≤ y / Q := by positivity
  have hyq : y / Q ≤ a := by
    rw [hadef]; exact div_le_div_of_nonneg_right (by linarith) hQ.le
  have hz : z ≤ a + s := by
    have h1 : z ≤ Φ * w / Q := by
      rw [hzdef]; exact div_le_div_of_nonneg_right hY hQ.le
    have h2 : Φ * w / Q = Φ * (y / Q + s) := by rw [hwdef, hsdef]; ring
    have h3 : Φ * (y / Q + s) ≤ 1 * (a + s) :=
      mul_le_mul hΦ1 (by linarith) (by positivity) (by norm_num)
    linarith
  have e1 : eY + (2 * eX + 8 * (eQ / Q) * x + eY * (1 + 2 * y + eY)
        + 2 * (eQ / Q) * (y + eY) * (1 + y + eY)) / Q
      = eY + 2 * (eX / Q) + 8 * k * p + eY * (a + y / Q + z)
        + 2 * k * (y + eY) * (a + z) := by
    rw [hadef, hkdef, hpdef, hzdef]; ring
  have e2 : y + (2 * x - y * (1 + y)) / Q + S₀ = w + 2 * p - y * a := by
    rw [hwdef, hpdef, hadef]; ring
  rw [e1, e2]
  have t1 : 2 * (eX / Q) ≤ Φ / 2 * p := by
    have h1 : eX / Q ≤ Φ / 4 * x / Q := div_le_div_of_nonneg_right hX hQ.le
    have h2 : Φ / 4 * x / Q = Φ / 4 * p := by rw [hpdef]; ring
    linarith
  have t2 : 8 * k * p ≤ Φ / 2 * p := by
    have h1 : k * p ≤ Φ / 16 * p := mul_le_mul_of_nonneg_right hk hp0
    linarith
  have t3 : eY * (a + y / Q + z) ≤ Φ * w * (3 * a + s) :=
    mul_le_mul hY (by linarith) (by positivity) (by positivity)
  have t4 : 2 * k * (y + eY) * (a + z) ≤ 2 * (Φ / 16) * (2 * w) * (2 * a + s) := by
    have hye : y + eY ≤ 2 * w := by
      have h1 : Φ * w ≤ 1 * w := mul_le_mul_of_nonneg_right hΦ1 hw0
      linarith
    have h1 : 2 * k * (y + eY) ≤ 2 * (Φ / 16) * (2 * w) :=
      mul_le_mul (by linarith) hye (by positivity) (by positivity)
    exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have hya : y * a ≤ w * a := mul_le_mul_of_nonneg_right hyw ha0
  have hwa : w * a ≤ w * (1 / 10) := mul_le_mul_of_nonneg_left ha hw0
  have r0 : 0 ≤ w + 2 * p - y * a := by linarith
  have r1 : Φ * (1 + 60 * a + 40 * s) * (w + 2 * p - y * a) ≤ Φ' * (w + 2 * p - y * a) :=
    mul_le_mul_of_nonneg_right hΦ' r0
  have r2 : Φ * (1 + 60 * a + 40 * s) * (w * (1 - a) + 2 * p)
      ≤ Φ * (1 + 60 * a + 40 * s) * (w + 2 * p - y * a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r3 : Φ * w * (1 + 16 * a + 16 * s) ≤ Φ * w * ((1 + 60 * a + 40 * s) * (1 - a)) :=
    mul_le_mul_of_nonneg_left (gron_poly_q ha0 ha hs0) (by positivity)
  have r4 : Φ * 1 * (2 * p) ≤ Φ * (1 + 60 * a + 40 * s) * (2 * p) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΦ) (by positivity)
  have n1 : 0 ≤ Φ * w * a := by positivity
  have n2 : 0 ≤ Φ * w * s := by positivity
  have n3 : 0 ≤ Φ * p := by positivity
  linarith

/- ## The induction for the trajectory -/

/-- Consequences of the invariant at one index. -/
theorem traj_inv_a {N : ℕ} {A T : ℝ} {i : ℕ} (hA : 0 ≤ A) (hM : 0 < (N.choose 2 : ℝ))
    (h2 : 1 ≤ A * ((N.choose 2 : ℝ) * Real.exp (-(4 / 3 * T))))
    (hQ : 0 < Qh N i) (hyt : yh N i ≤ 9 * (i : ℝ) / (N : ℝ) ^ 3 * Qh N i)
    (hST : aSum N i ≤ T)
    (hE : (N.choose 2 : ℝ) * Real.exp (-(4 / 3 * aSum N i)) ≤ Qh N i) :
    (N.choose 2 : ℝ) * Real.exp (-(4 / 3 * T)) ≤ Qh N i ∧
      (1 + yh N i) / Qh N i ≤ A + 9 * (i : ℝ) / (N : ℝ) ^ 3 := by
  have hmQ : (N.choose 2 : ℝ) * Real.exp (-(4 / 3 * T)) ≤ Qh N i :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM.le) hE
  exact ⟨hmQ, a_le_of_inv hQ hA h2 hmQ hyt⟩

/-- The invariant of the trajectory, with abstract constants `A` (a bound for `1 / Q̂`) and
`T` (a bound for the partial sums of `a_j`). -/
theorem traj_inv {N : ℕ} (hN : (9 : ℝ) ≤ N) {A T : ℝ} {I : ℕ} (hA : 0 ≤ A)
    (h1 : ∀ i : ℕ, i ≤ I → (i : ℝ) * A + 9 / 2 * (i : ℝ) ^ 2 / (N : ℝ) ^ 3 ≤ T)
    (h2 : 1 ≤ A * ((N.choose 2 : ℝ) * Real.exp (-(4 / 3 * T))))
    (h3 : ∀ i : ℕ, i ≤ I → A + 9 * (i : ℝ) / (N : ℝ) ^ 3 ≤ 1 / 9) :
    ∀ i : ℕ, i ≤ I →
      0 < Qh N i ∧ Qh N i ≤ (N.choose 2 : ℝ) ∧ 0 ≤ yh N i ∧
      yh N i ≤ 9 * (i : ℝ) / (N : ℝ) ^ 3 * Qh N i ∧
      0 < xh N i ∧ xh N i ≤ ((N : ℝ) - 2) * (Qh N i / (N.choose 2 : ℝ)) ^ 2 ∧
      aSum N i ≤ (i : ℝ) * A + 9 / 2 * (i : ℝ) ^ 2 / (N : ℝ) ^ 3 ∧
      (N.choose 2 : ℝ) * Real.exp (-(4 / 3 * aSum N i)) ≤ Qh N i := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hM1 : (N.choose 2 : ℝ) = N * (N - 1) / 2 := Nat.cast_choose_two ℝ N
  have hMpos : (0 : ℝ) < (N.choose 2 : ℝ) := by
    rw [hM1]; exact div_pos (mul_pos hNpos (by linarith)) (by norm_num)
  have h4M : 4 * (N.choose 2 : ℝ) ^ 2 = ((N : ℝ) - 2) * (N : ℝ) ^ 3 + (N : ℝ) ^ 2 := by
    rw [hM1]; ring
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  have huk : 2 * ((N : ℝ) - 2) ≤ 8 / 9 * (9 / (N : ℝ) ^ 3) * (N.choose 2 : ℝ) ^ 2 := by
    have e : 8 / 9 * (9 / (N : ℝ) ^ 3) * (N.choose 2 : ℝ) ^ 2
        = 8 * (N.choose 2 : ℝ) ^ 2 / (N : ℝ) ^ 3 := by ring
    rw [e, le_div_iff₀ hN3]
    nlinarith [sq_nonneg (N : ℝ)]
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Qh_zero]; exact hMpos
    · rw [Qh_zero]
    · rw [yh_zero]
    · rw [yh_zero]; simp
    · rw [xh_zero]; linarith
    · rw [xh_zero, Qh_zero, div_self hMpos.ne']; simp
    · rw [aSum_zero]; simp
    · rw [aSum_zero, Qh_zero]; simp
  | succ i ih =>
    intro hi
    have hi' : i ≤ I := Nat.le_of_succ_le hi
    obtain ⟨hQ, hQM, hy0, hyt, hx0, hxu, hS, hE⟩ := ih hi'
    have hQne : Qh N i ≠ 0 := hQ.ne'
    have hST : aSum N i ≤ T := le_trans hS (h1 i hi')
    obtain ⟨hmQ, ha⟩ := traj_inv_a hA hMpos h2 hQ hyt hST hE
    have ha9 : (1 + yh N i) / Qh N i ≤ 1 / 9 := le_trans ha (h3 i hi')
    have ha0 : 0 ≤ (1 + yh N i) / Qh N i := by positivity
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ :=
      traj_step (u := (N : ℝ) - 2) (t := 9 * (i : ℝ) / (N : ℝ) ^ 3) (k := 9 / (N : ℝ) ^ 3)
        hQ hMpos hx0 hy0 (by positivity) ha9 hxu huk hyt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Qh_succ]; exact s1
    · rw [Qh_succ]; linarith
    · rw [yh_succ]; exact s5
    · rw [yh_succ, Qh_succ]
      have e : 9 * ((i + 1 : ℕ) : ℝ) / (N : ℝ) ^ 3
          = 9 * (i : ℝ) / (N : ℝ) ^ 3 + 9 / (N : ℝ) ^ 3 := by
        push_cast; ring
      rw [e]; exact s6
    · rw [xh_succ]; exact s3
    · rw [xh_succ, Qh_succ]; exact s4
    · rw [aSum_succ]
      have e : ((i + 1 : ℕ) : ℝ) * A + 9 / 2 * ((i + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 3
          = (i : ℝ) * A + 9 / 2 * (i : ℝ) ^ 2 / (N : ℝ) ^ 3
            + (A + 9 * (i : ℝ) / (N : ℝ) ^ 3) + 9 / 2 / (N : ℝ) ^ 3 := by
        push_cast; ring
      have h : 0 ≤ 9 / 2 / (N : ℝ) ^ 3 := by positivity
      rw [e]; linarith
    · rw [aSum_succ, Qh_succ]
      have e1 : Qh N i - 1 - yh N i = Qh N i * (1 - (1 + yh N i) / Qh N i) := by
        field_simp
        ring
      have e2 : Real.exp (-(4 / 3 * (aSum N i + (1 + yh N i) / Qh N i)))
          = Real.exp (-(4 / 3 * aSum N i)) * Real.exp (-(4 / 3 * ((1 + yh N i) / Qh N i))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2, ← mul_assoc]
      exact mul_le_mul hE (exp_neg_le_one_sub ha0 (by linarith)) (Real.exp_pos _).le hQ.le

/- ## The trajectory for large `N` -/

theorem horizon_sq_le {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) :
    ((horizon γ N : ℕ) : ℝ) ^ 2 ≤ γ / 9 * (N : ℝ) ^ 3 * Real.log N := by
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hr : 0 ≤ Real.sqrt γ / 3 * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N) := by
    positivity
  have h1 : ((horizon γ N : ℕ) : ℝ)
      ≤ Real.sqrt γ / 3 * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N) := Nat.floor_le hr
  have h2 : ((N : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg N),
      ← Real.rpow_natCast (N : ℝ) 3]
    congr 1; norm_num
  calc ((horizon γ N : ℕ) : ℝ) ^ 2
      ≤ (Real.sqrt γ / 3 * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    _ = Real.sqrt γ ^ 2 / 9 * ((N : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * Real.sqrt (Real.log N) ^ 2 := by
        ring
    _ = γ / 9 * (N : ℝ) ^ 3 * Real.log N := by rw [Real.sq_sqrt hγ, Real.sq_sqrt hL, h2]

/-- The trajectory facts for one `N`, with explicit lower bounds for `N` and `log N`. -/
theorem traj_core {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 100) {N : ℕ}
    (hN : (64 : ℝ) ≤ N) (hL : 30 / γ ≤ Real.log N) :
    ∀ i ≤ horizon γ N,
      (N.choose 2 : ℝ) * (N : ℝ) ^ (-γ) ≤ Qh N i ∧ Qh N i ≤ N.choose 2 ∧
      0 ≤ yh N i ∧ yh N i ≤ 9 * i * Qh N i / (N : ℝ) ^ 3 ∧
      0 < xh N i ∧ xh N i ≤ ((N : ℝ) - 2) * (Qh N i / N.choose 2) ^ 2 ∧
      (1 + yh N i) / Qh N i ≤ 1 / N ∧
      ∑ j ∈ Finset.range i, (1 + yh N j) / Qh N j ≤ γ * Real.log N := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hL0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hLN : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hNpos]
  have hγL : 30 ≤ γ * Real.log N := by
    have h := (div_le_iff₀ hγ).mp hL
    linarith
  have hM1 : (N.choose 2 : ℝ) = N * (N - 1) / 2 := Nat.cast_choose_two ℝ N
  have hMlow : (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ) := by
    rw [hM1]; nlinarith [mul_nonneg hNpos.le (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2)]
  have hMpos : (0 : ℝ) < (N.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hMlow
  have hM0 : (N.choose 2 : ℝ) ≠ 0 := hMpos.ne'
  have hN3pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  have hI2 := horizon_sq_le hγ.le N
  have hg0 : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hNpos γ
  have hg0' : (N : ℝ) ^ γ ≠ 0 := hg0.ne'
  -- `r = √N`
  obtain ⟨r, hr0, hr2, hr8, hrγ⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = N ∧ 8 ≤ r ∧ (N : ℝ) ^ γ ≤ r := by
    refine ⟨Real.sqrt N, Real.sqrt_pos.mpr hNpos, Real.sq_sqrt hNpos.le, ?_, ?_⟩
    · refine (Real.le_sqrt' (by norm_num)).mpr ?_
      rw [show (8 : ℝ) ^ 2 = 64 by norm_num]; exact hN
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hr0' : r ≠ 0 := hr0.ne'
  have hN3 : (N : ℝ) ^ 3 = r ^ 6 := by rw [← hr2]; ring
  have hinvN : 1 / (N : ℝ) = 1 / r ^ 2 := by rw [hr2]
  -- the bound `A` for `1 / Q̂`
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (N : ℝ) ^ γ / (N.choose 2 : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hA : A ≤ 4 / r ^ 3 := by
    rw [hAdef, div_le_iff₀ hMpos]
    have t1 : 4 / r ^ 3 * ((N : ℝ) ^ 2 / 4) ≤ 4 / r ^ 3 * (N.choose 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hMlow (by positivity)
    have t2 : 4 / r ^ 3 * ((N : ℝ) ^ 2 / 4) = r := by
      rw [← hr2]; field_simp
    linarith
  have hA2 : A ≤ 1 / 2 * (1 / (N : ℝ)) := by
    refine le_trans hA ?_
    rw [hinvN]
    have e : 4 / r ^ 3 = 4 / r * (1 / r ^ 2) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hr0]; linarith
  -- the horizon is at most `N² / 30`
  have hI30 : ((horizon γ N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 / 30 := by
    have t1 : γ / 9 * (N : ℝ) ^ 3 ≤ 1 / 100 / 9 * (N : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) hN3pos.le
    have t2 : γ / 9 * (N : ℝ) ^ 3 * Real.log N ≤ 1 / 100 / 9 * (N : ℝ) ^ 3 * N :=
      mul_le_mul t1 hLN hL0 (by positivity)
    have t3 : ((horizon γ N : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) ^ 2 / 30) ^ 2 := by
      have e : ((N : ℝ) ^ 2 / 30) ^ 2 = 1 / 100 / 9 * (N : ℝ) ^ 3 * N := by ring
      rw [e]; linarith
    exact (abs_le_of_sq_le_sq' t3 (by positivity)).2
  have hAi : ∀ i : ℕ, i ≤ horizon γ N → A + 9 * (i : ℝ) / (N : ℝ) ^ 3 ≤ 1 / (N : ℝ) := by
    intro i hi
    have hi' : (i : ℝ) ≤ (N : ℝ) ^ 2 / 30 := le_trans (Nat.cast_le.mpr hi) hI30
    have t1 : 9 * (i : ℝ) / (N : ℝ) ^ 3 ≤ 3 / 10 * (1 / (N : ℝ)) := by
      rw [div_le_iff₀ hN3pos]
      have e : 3 / 10 * (1 / (N : ℝ)) * (N : ℝ) ^ 3 = 9 * ((N : ℝ) ^ 2 / 30) := by
        field_simp
        norm_num
      rw [e]; linarith
    have t2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  -- the two parts of the bound for the partial sums
  have hR1 : ((horizon γ N : ℕ) : ℝ) * A ≤ γ / 4 * Real.log N := by
    have hAsq : A ^ 2 ≤ 16 / r ^ 6 := by
      have t := pow_le_pow_left₀ hA0 hA 2
      have e : (4 / r ^ 3) ^ 2 = 16 / r ^ 6 := by ring
      rw [e] at t; exact t
    have t1 : (((horizon γ N : ℕ) : ℝ) * A) ^ 2
        ≤ (γ / 9 * (N : ℝ) ^ 3 * Real.log N) * (16 / r ^ 6) := by
      rw [mul_pow]; exact mul_le_mul hI2 hAsq (sq_nonneg _) (by positivity)
    have t2 : (γ / 9 * (N : ℝ) ^ 3 * Real.log N) * (16 / r ^ 6) = 16 / 9 * (γ * Real.log N) := by
      rw [hN3]; field_simp
    have t3 : 16 / 9 * (γ * Real.log N) ≤ (γ / 4 * Real.log N) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ γ * Real.log N)
        (by linarith : (0 : ℝ) ≤ γ * Real.log N - 30)]
    have t4 : (((horizon γ N : ℕ) : ℝ) * A) ^ 2 ≤ (γ / 4 * Real.log N) ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' t4 (by positivity)).2
  have hR5 : 9 / 2 * ((horizon γ N : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 3 ≤ γ / 2 * Real.log N := by
    rw [div_le_iff₀ hN3pos]; nlinarith
  have h1 : ∀ i : ℕ, i ≤ horizon γ N →
      (i : ℝ) * A + 9 / 2 * (i : ℝ) ^ 2 / (N : ℝ) ^ 3 ≤ 3 * γ / 4 * Real.log N := by
    intro i hi
    have hi' : (i : ℝ) ≤ ((horizon γ N : ℕ) : ℝ) := Nat.cast_le.mpr hi
    have t1 : (i : ℝ) * A ≤ ((horizon γ N : ℕ) : ℝ) * A := mul_le_mul_of_nonneg_right hi' hA0
    have t2 : 9 / 2 * (i : ℝ) ^ 2 / (N : ℝ) ^ 3
        ≤ 9 / 2 * ((horizon γ N : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 3 := by
      refine div_le_div_of_nonneg_right ?_ hN3pos.le
      have t := pow_le_pow_left₀ (Nat.cast_nonneg i) hi' 2
      linarith
    linarith
  have hexpT : Real.exp (-(4 / 3 * (3 * γ / 4 * Real.log N))) = ((N : ℝ) ^ γ)⁻¹ := by
    rw [Real.rpow_def_of_pos hNpos, ← Real.exp_neg]; congr 1; ring
  have h2 : 1 ≤ A * ((N.choose 2 : ℝ) * Real.exp (-(4 / 3 * (3 * γ / 4 * Real.log N)))) := by
    rw [hexpT, hAdef]; apply le_of_eq; field_simp
  have h3 : ∀ i : ℕ, i ≤ horizon γ N → A + 9 * (i : ℝ) / (N : ℝ) ^ 3 ≤ 1 / 9 := by
    intro i hi
    have t1 := hAi i hi
    have t2 : 1 / (N : ℝ) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  intro i hi
  obtain ⟨hQ, hQM, hy0, hyt, hx0, hxu, hS, hE⟩ :=
    traj_inv (by linarith : (9 : ℝ) ≤ N) hA0 h1 h2 h3 i hi
  have hST : aSum N i ≤ 3 * γ / 4 * Real.log N := le_trans hS (h1 i hi)
  obtain ⟨hmQ, ha⟩ := traj_inv_a hA0 hMpos h2 hQ hyt hST hE
  refine ⟨?_, hQM, hy0, ?_, hx0, hxu, le_trans ha (hAi i hi), ?_⟩
  · rw [Real.rpow_neg hNpos.le, ← hexpT]; exact hmQ
  · have e : 9 * (i : ℝ) * Qh N i / (N : ℝ) ^ 3 = 9 * (i : ℝ) / (N : ℝ) ^ 3 * Qh N i := by ring
    rw [e]; exact hyt
  · have t : aSum N i ≤ γ * Real.log N := by linarith
    exact t

theorem traj_facts {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 100) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i ≤ horizon γ N,
      (N.choose 2 : ℝ) * (N : ℝ) ^ (-γ) ≤ Qh N i ∧ Qh N i ≤ N.choose 2 ∧
      0 ≤ yh N i ∧ yh N i ≤ 9 * i * Qh N i / (N : ℝ) ^ 3 ∧
      0 < xh N i ∧ xh N i ≤ ((N : ℝ) - 2) * (Qh N i / N.choose 2) ^ 2 ∧
      (1 + yh N i) / Qh N i ≤ 1 / N ∧
      ∑ j ∈ Finset.range i, (1 + yh N j) / Qh N j ≤ γ * Real.log N := by
  have e1 : ∀ᶠ N : ℕ in Filter.atTop, (64 : ℝ) ≤ N :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 64
  have e2 : ∀ᶠ N : ℕ in Filter.atTop, 30 / γ ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (30 / γ)
  filter_upwards [e1, e2] with N h1 h2
  exact traj_core hγ hγ' h1 h2

/- ## The induction for the errors -/

/-- The Gronwall factor: `N^{-1/10} exp (60 ∑_{j<i} a_j + c i)`. -/
noncomputable def gron (N : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 10 : ℝ)) * Real.exp (60 * aSum N i + c * (i : ℝ))

theorem gron_nonneg (N : ℕ) (c : ℝ) (i : ℕ) : 0 ≤ gron N c i :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.exp_pos _).le

theorem gron_zero (N : ℕ) (c : ℝ) : gron N c 0 = (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
  simp [gron, aSum_zero]

theorem gron_succ_ge (N : ℕ) (c : ℝ) (i : ℕ) :
    gron N c i * (1 + 60 * ((1 + yh N i) / Qh N i) + c) ≤ gron N c (i + 1) := by
  have e : 60 * aSum N (i + 1) + c * ((i + 1 : ℕ) : ℝ)
      = (60 * aSum N i + c * (i : ℝ)) + (60 * ((1 + yh N i) / Qh N i) + c) := by
    rw [aSum_succ]; push_cast; ring
  have h := Real.add_one_le_exp (60 * ((1 + yh N i) / Qh N i) + c)
  have hB : 0 ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) * Real.exp (60 * aSum N i + c * (i : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.exp_pos _).le
  unfold gron
  rw [e, Real.exp_add (60 * aSum N i + c * (i : ℝ)) (60 * ((1 + yh N i) / Qh N i) + c),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hB

/-- The Gronwall invariant of the error sequences, with an abstract constant `c`
(a bound for `40 N^{9/20} / Q̂`). -/
theorem err_inv {N : ℕ} {c : ℝ} {I : ℕ}
    (hT : ∀ i : ℕ, i ≤ I → 0 < Qh N i ∧ 0 ≤ xh N i ∧ 0 ≤ yh N i ∧
        (1 + yh N i) / Qh N i ≤ 1 / 10 ∧ 40 * ((N : ℝ) ^ (9 / 20 : ℝ) / Qh N i) ≤ c ∧
        gron N c i ≤ 1)
    (h0 : (N : ℝ) ^ (17 / 20 : ℝ) ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) / 4 * ((N : ℝ) - 2))
    (h0' : (N : ℝ) ^ (7 / 20 : ℝ) ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) * (N : ℝ) ^ (9 / 20 : ℝ)) :
    ∀ i : ℕ, i ≤ I →
      (N : ℝ) ^ (17 / 20 : ℝ) ≤ eX N i ∧ eX N i ≤ gron N c i / 4 * xh N i ∧
      (N : ℝ) ^ (7 / 20 : ℝ) ≤ eY N i ∧
      eY N i ≤ gron N c i * (yh N i + (N : ℝ) ^ (9 / 20 : ℝ)) ∧
      0 ≤ eQ N i ∧ eQ N i ≤ gron N c i / 16 * Qh N i := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨hQ, -, -, -, -, -⟩ := hT 0 hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eX_zero]
    · rw [eX_zero, gron_zero, xh_zero]; exact h0
    · rw [eY_zero]
    · rw [eY_zero, gron_zero, yh_zero, zero_add]; exact h0'
    · rw [eQ_zero]
    · rw [eQ_zero]
      exact mul_nonneg (div_nonneg (gron_nonneg N c 0) (by norm_num)) hQ.le
  | succ i ih =>
    intro hi
    have hi' : i ≤ I := Nat.le_of_succ_le hi
    obtain ⟨hQ, hx, hy, ha, hc, hΦ1⟩ := hT i hi'
    obtain ⟨hX0, hX, hY0, hY, hQ0, hQe⟩ := ih hi'
    have hS : (0 : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hX0' : 0 ≤ eX N i := le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) hX0
    have hY0' : 0 ≤ eY N i := le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) hY0
    have hΦ : 0 ≤ gron N c i := gron_nonneg N c i
    have hΦ' : gron N c i * (1 + 60 * ((1 + yh N i) / Qh N i)
        + 40 * ((N : ℝ) ^ (9 / 20 : ℝ) / Qh N i)) ≤ gron N c (i + 1) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hΦ) (gron_succ_ge N c i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eX_succ]; exact le_trans hX0 (err_mono_X hQ hx hy hX0' hY0' hQ0)
    · rw [eX_succ, xh_succ]; exact err_step_X hQ hx hy hS ha hΦ hX hY hQe hΦ'
    · rw [eY_succ]; exact le_trans hY0 (err_mono_Y hQ hx hy hX0' hY0' hQ0)
    · rw [eY_succ, yh_succ]
      exact err_step_Y hQ hx hy hS ha hΦ hΦ1 hY0' hQ0 hX hY hQe hΦ'
    · rw [eQ_succ]; linarith
    · rw [eQ_succ, Qh_succ]; exact err_step_Q hQ hy hS ha hΦ hY hQe hΦ'

/- ## The errors for large `N` -/

/-- The elementary estimate behind `40 N^{9/20} N^{1/2000} I / M ≤ 1`. -/
theorem exp_bound_c0 {L t : ℝ} (hL : 600 ≤ L)
    (ht : t ^ 2 ≤ 1 / 2000 / 9 * Real.exp L ^ 3 * L) :
    160 * Real.exp (L * (9 / 20)) * Real.exp (L * (1 / 2000)) * t ≤ Real.exp L ^ 2 := by
  have hu : 64 / 45 * L ≤ Real.exp (99 / 1000 * L) := by
    have h := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 99 / 1000 * L)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ L - 600)]
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = Real.exp (L * (9 / 20)) ^ 2 * Real.exp (L * (1 / 2000)) ^ 2
      * Real.exp L ^ 3 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hP : Real.exp (99 / 1000 * L) * P = (Real.exp L ^ 2) ^ 2 := by
    rw [hPdef]
    simp only [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hb : 0 ≤ Real.exp L ^ 2 := by positivity
  have hsq : (160 * Real.exp (L * (9 / 20)) * Real.exp (L * (1 / 2000)) * t) ^ 2
      ≤ (Real.exp L ^ 2) ^ 2 :=
    calc (160 * Real.exp (L * (9 / 20)) * Real.exp (L * (1 / 2000)) * t) ^ 2
        = 25600 * (Real.exp (L * (9 / 20)) ^ 2 * Real.exp (L * (1 / 2000)) ^ 2) * t ^ 2 := by
          ring
      _ ≤ 25600 * (Real.exp (L * (9 / 20)) ^ 2 * Real.exp (L * (1 / 2000)) ^ 2)
            * (1 / 2000 / 9 * Real.exp L ^ 3 * L) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 64 / 45 * L * P := by rw [hPdef]; ring
      _ ≤ Real.exp (99 / 1000 * L) * P := mul_le_mul_of_nonneg_right hu hP0
      _ = (Real.exp L ^ 2) ^ 2 := hP
  exact (abs_le_of_sq_le_sq' hsq hb).2

/-- The constant `c = 40 N^{9/20} N^{1/2000} / M` satisfies `c I ≤ 1`. -/
theorem err_c0 {N : ℕ} (hN : (64 : ℝ) ≤ N) (hL : 600 ≤ Real.log N) :
    40 * (N : ℝ) ^ (9 / 20 : ℝ) * ((N : ℝ) ^ (1 / 2000 : ℝ) / (N.choose 2 : ℝ))
      * ((horizon (1 / 2000) N : ℕ) : ℝ) ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hM1 : (N.choose 2 : ℝ) = N * (N - 1) / 2 := Nat.cast_choose_two ℝ N
  have hMlow : (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ) := by
    rw [hM1]; nlinarith [mul_nonneg hNpos.le (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2)]
  have hMpos : (0 : ℝ) < (N.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hMlow
  have hI2 := horizon_sq_le (by norm_num : (0 : ℝ) ≤ 1 / 2000) N
  have hNL : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNpos).symm
  have key : 160 * Real.exp (Real.log N * (9 / 20)) * Real.exp (Real.log N * (1 / 2000))
      * ((horizon (1 / 2000) N : ℕ) : ℝ) ≤ Real.exp (Real.log N) ^ 2 := by
    refine exp_bound_c0 hL ?_
    rw [← hNL]; exact hI2
  rw [← hNL] at key
  rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos hNpos]
  have e : 40 * Real.exp (Real.log N * (9 / 20))
        * (Real.exp (Real.log N * (1 / 2000)) / (N.choose 2 : ℝ))
        * ((horizon (1 / 2000) N : ℕ) : ℝ)
      = 40 * Real.exp (Real.log N * (9 / 20)) * Real.exp (Real.log N * (1 / 2000))
        * ((horizon (1 / 2000) N : ℕ) : ℝ) / (N.choose 2 : ℝ) := by ring
  rw [e, div_le_one hMpos]
  linarith

/-- The initial error `eX_0 = N^{17/20}` is below `(N^{-1/10} / 4) x̂_0`. -/
theorem err_base {N : ℕ} (hN : (64 : ℝ) ≤ N) (hL : 600 ≤ Real.log N) :
    (N : ℝ) ^ (17 / 20 : ℝ) ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) / 4 * ((N : ℝ) - 2) := by
  have hNpos : (0 : ℝ) < N := by linarith
  rw [Real.rpow_def_of_pos hNpos, Real.rpow_def_of_pos hNpos]
  have h8 : 8 ≤ Real.exp (Real.log N * (1 / 20)) := by
    linarith [Real.add_one_le_exp (Real.log N * (1 / 20))]
  have hsplit : Real.exp (Real.log N * -(1 / 10)) * (N : ℝ)
      = Real.exp (Real.log N * (17 / 20)) * Real.exp (Real.log N * (1 / 20)) := by
    calc Real.exp (Real.log N * -(1 / 10)) * (N : ℝ)
        = Real.exp (Real.log N * -(1 / 10)) * Real.exp (Real.log N) := by
          rw [Real.exp_log hNpos]
      _ = Real.exp (Real.log N * (17 / 20)) * Real.exp (Real.log N * (1 / 20)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have t1 : Real.exp (Real.log N * -(1 / 10)) / 4 * ((N : ℝ) / 2)
      ≤ Real.exp (Real.log N * -(1 / 10)) / 4 * ((N : ℝ) - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t2 : Real.exp (Real.log N * (17 / 20)) * 8
      ≤ Real.exp (Real.log N * (17 / 20)) * Real.exp (Real.log N * (1 / 20)) :=
    mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
  linarith

/-- The error facts for one `N`, given the trajectory facts and lower bounds for `N`, `log N`. -/
theorem err_core {N : ℕ} (hN : (64 : ℝ) ≤ N) (hL : 600 ≤ Real.log N)
    (hT : ∀ i ≤ horizon (1 / 2000) N,
      (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) ≤ Qh N i ∧ Qh N i ≤ N.choose 2 ∧
      0 ≤ yh N i ∧ yh N i ≤ 9 * i * Qh N i / (N : ℝ) ^ 3 ∧
      0 < xh N i ∧ xh N i ≤ ((N : ℝ) - 2) * (Qh N i / N.choose 2) ^ 2 ∧
      (1 + yh N i) / Qh N i ≤ 1 / N ∧
      ∑ j ∈ Finset.range i, (1 + yh N j) / Qh N j ≤ 1 / 2000 * Real.log N) :
    ∀ i ≤ horizon (1 / 2000) N,
      (N : ℝ) ^ (17 / 20 : ℝ) ≤ eX N i ∧ eX N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * xh N i ∧
      (N : ℝ) ^ (7 / 20 : ℝ) ≤ eY N i ∧
      eY N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * (yh N i + (N : ℝ) ^ (9 / 20 : ℝ)) ∧
      0 ≤ eQ N i ∧ eQ N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * Qh N i := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hexp : ∀ p : ℝ, (N : ℝ) ^ p = Real.exp (Real.log N * p) :=
    fun p => Real.rpow_def_of_pos hNpos p
  have hM1 : (N.choose 2 : ℝ) = N * (N - 1) / 2 := Nat.cast_choose_two ℝ N
  have hMlow : (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ) := by
    rw [hM1]; nlinarith [mul_nonneg hNpos.le (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2)]
  have hMpos : (0 : ℝ) < (N.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) hMlow
  have hM0 : (N.choose 2 : ℝ) ≠ 0 := hMpos.ne'
  have hg : 0 < (N : ℝ) ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hg0 : (N : ℝ) ^ (1 / 2000 : ℝ) ≠ 0 := hg.ne'
  have hS : 0 < (N : ℝ) ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hNpos _
  -- the constant `c`
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 40 * (N : ℝ) ^ (9 / 20 : ℝ)
      * ((N : ℝ) ^ (1 / 2000 : ℝ) / (N.choose 2 : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hcI : c * ((horizon (1 / 2000) N : ℕ) : ℝ) ≤ 1 := by
    rw [hcdef]; exact err_c0 hN hL
  -- the Gronwall factor is at most `N^{-1/20}`
  have hgron : ∀ i : ℕ, i ≤ horizon (1 / 2000) N → gron N c i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, hSi⟩ := hT i hi
    have hci : c * (i : ℝ) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hc0) hcI
    have hSi' : aSum N i ≤ 1 / 2000 * Real.log N := hSi
    unfold gron
    rw [hexp, hexp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hle1 : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 := by
    rw [hexp]
    calc Real.exp (Real.log N * -(1 / 20)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hT' : ∀ i : ℕ, i ≤ horizon (1 / 2000) N → 0 < Qh N i ∧ 0 ≤ xh N i ∧ 0 ≤ yh N i ∧
      (1 + yh N i) / Qh N i ≤ 1 / 10 ∧ 40 * ((N : ℝ) ^ (9 / 20 : ℝ) / Qh N i) ≤ c ∧
      gron N c i ≤ 1 := by
    intro i hi
    obtain ⟨hQlow, -, hy, -, hx, -, ha, -⟩ := hT i hi
    have hQ : 0 < Qh N i :=
      lt_of_lt_of_le (mul_pos hMpos (Real.rpow_pos_of_pos hNpos _)) hQlow
    refine ⟨hQ, hx.le, hy, ?_, ?_, le_trans (hgron i hi) hle1⟩
    · exact le_trans ha (one_div_le_one_div_of_le (by norm_num) (by linarith))
    · rw [Real.rpow_neg hNpos.le] at hQlow
      have hgQ : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2000 : ℝ) * Qh N i := by
        have t := mul_le_mul_of_nonneg_left hQlow hg.le
        have e : (N : ℝ) ^ (1 / 2000 : ℝ)
            * ((N.choose 2 : ℝ) * ((N : ℝ) ^ (1 / 2000 : ℝ))⁻¹) = (N.choose 2 : ℝ) := by
          field_simp
        linarith
      have t1 : 1 ≤ (N : ℝ) ^ (1 / 2000 : ℝ) / (N.choose 2 : ℝ) * Qh N i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]; linarith
      have t2 : (N : ℝ) ^ (9 / 20 : ℝ) / Qh N i
          ≤ (N : ℝ) ^ (9 / 20 : ℝ) * ((N : ℝ) ^ (1 / 2000 : ℝ) / (N.choose 2 : ℝ)) := by
        rw [div_le_iff₀ hQ]
        have t3 := mul_le_mul_of_nonneg_left t1 hS.le
        linarith
      rw [hcdef]; linarith
  have h0 : (N : ℝ) ^ (17 / 20 : ℝ) ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) / 4 * ((N : ℝ) - 2) :=
    err_base hN hL
  have h0' : (N : ℝ) ^ (7 / 20 : ℝ) ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) * (N : ℝ) ^ (9 / 20 : ℝ) := by
    rw [← Real.rpow_add hNpos]; apply le_of_eq; congr 1; norm_num
  intro i hi
  obtain ⟨hX0, hX, hY0, hY, hQ0, hQe⟩ := err_inv hT' h0 h0' i hi
  obtain ⟨hQ, hx, hy, -, -, -⟩ := hT' i hi
  have hG := hgron i hi
  have hG0 := gron_nonneg N c i
  refine ⟨hX0, ?_, hY0, ?_, hQ0, ?_⟩
  · exact le_trans hX (mul_le_mul_of_nonneg_right (by linarith) hx)
  · exact le_trans hY (mul_le_mul_of_nonneg_right hG (by positivity))
  · exact le_trans hQe (mul_le_mul_of_nonneg_right (by linarith) hQ.le)

theorem err_facts :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i ≤ horizon (1 / 2000) N,
      (N : ℝ) ^ (17 / 20 : ℝ) ≤ eX N i ∧ eX N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * xh N i ∧
      (N : ℝ) ^ (7 / 20 : ℝ) ≤ eY N i ∧
      eY N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * (yh N i + (N : ℝ) ^ (9 / 20 : ℝ)) ∧
      0 ≤ eQ N i ∧ eQ N i ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * Qh N i := by
  have e1 : ∀ᶠ N : ℕ in Filter.atTop, (64 : ℝ) ≤ N :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 64
  have e2 : ∀ᶠ N : ℕ in Filter.atTop, (600 : ℝ) ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 600
  have e3 := traj_facts (γ := 1 / 2000) (by norm_num) (by norm_num)
  filter_upwards [e1, e2, e3] with N h1 h2 h3
  exact err_core h1 h2 h3

end TFP
end Erdos1182

end
