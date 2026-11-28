/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.NumDefs

/-!
# The numerical facts not involving edge sets hold for all large `N`

`numGlobal_eventually : ∀ᶠ N in atTop, NumGlobal N`.

All auxiliary declarations are kept in the namespace `NumGlobalAux`, so that their names cannot
clash with declarations of other parts. Structure of the proof:

* `rp_*`: products and comparisons of real powers of a number `n` with `10⁴ ≤ n^{1/200}`;
* `num_*`: the explicit inequalities between powers of `n` that are needed;
* `Pt`: the facts about one index of the trajectory and of the error sequences, in a form with
  three abstract bounds (`A` for `(1 + ŷ + eY) / Q̂`, `Y` for `ŷ + eY`, `J` for `x̂ / Q̂`), and the
  estimates for the five conditions of `NumB` in terms of these bounds (`Pt.numB`);
* `pt_of`: `Pt` follows from the conclusions of `traj_facts` and `err_facts`;
* `numGlobal_of`: all fields of `NumGlobal N` for one `N` with `10⁴ ≤ N` and `10⁴ ≤ N^{1/200}`.

The bounds used are `A = N^{-299/200}`, `Y = N^{101/200}`, `J = 2 / N` and
`hor N ≤ N^{301/200} / 100` (from `√(log N) ≤ N^{1/200}`).
-/

@[expose] public section

namespace Erdos1182
namespace TFP

namespace NumGlobalAux

/- ## Powers of a large real number -/

section Powers

variable {n : ℝ}

theorem rp_mul (hn : 0 < n) {a b c : ℝ} (h : a + b = c) : n ^ a * n ^ b = n ^ c := by
  rw [← Real.rpow_add hn, h]

theorem rp_self_mul (hn : 0 < n) {b c : ℝ} (h : 1 + b = c) : n * n ^ b = n ^ c := by
  rw [← h, Real.rpow_add hn, Real.rpow_one]

theorem rp_mul_self (hn : 0 < n) {a c : ℝ} (h : a + 1 = c) : n ^ a * n = n ^ c := by
  rw [← h, Real.rpow_add hn, Real.rpow_one]

theorem rp_mul_nat (hn : 0 < n) (k : ℕ) {a c : ℝ} (h : a + (k : ℝ) = c) :
    n ^ a * n ^ k = n ^ c := by
  rw [← h, Real.rpow_add hn, Real.rpow_natCast]

theorem rp_le (hn : 1 ≤ n) {a b : ℝ} (h : a ≤ b) : n ^ a ≤ n ^ b :=
  Real.rpow_le_rpow_of_exponent_le hn h

/-- `c n^a ≤ n^b` when `c ≤ 10⁴ ≤ n^{1/200}` and `a + 1/200 ≤ b`. -/
theorem rp_cle (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) {c a b : ℝ}
    (hc : c ≤ 10000) (hab : a + 1 / 200 ≤ b) : c * n ^ a ≤ n ^ b := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  calc c * n ^ a ≤ n ^ (1 / 200 : ℝ) * n ^ a :=
        mul_le_mul_of_nonneg_right (hc.trans hK) (Real.rpow_nonneg hn0.le a)
    _ = n ^ (1 / 200 + a) := (Real.rpow_add hn0 _ _).symm
    _ ≤ n ^ b := Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end Powers

/- ## Explicit inequalities between powers -/

section Numeric

variable {n : ℝ}

/-- The inequalities used to derive the bounds `A`, `Y` at one index. -/
theorem num_pt (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    n ^ (-(1 / 20) : ℝ) ≤ 1 / 2 ∧ 1 ≤ n ^ (9 / 20 : ℝ) ∧
    2 * n ^ (9 / 20 : ℝ)
      ≤ 82 / 100 * (n ^ (-(299 / 200) : ℝ) * (n ^ 2 / 4 * n ^ (-(1 / 2000) : ℝ))) ∧
    n ^ (-(299 / 200) : ℝ) * n ^ 2 ≤ n ^ (101 / 200 : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have e1 : n ^ (-(299 / 200) : ℝ) * n ^ 2 = n ^ (101 / 200 : ℝ) :=
    rp_mul_nat hn0 2 (by norm_num)
  have e2 : n ^ (101 / 200 : ℝ) * n ^ (-(1 / 2000) : ℝ) = n ^ (1009 / 2000 : ℝ) :=
    rp_mul hn0 (by norm_num)
  have a1 := rp_cle hn hK (c := 2) (a := -(1 / 20)) (b := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at a1
  have a2 := rp_cle hn hK (c := 10) (a := 9 / 20) (b := 1009 / 2000) (by norm_num) (by norm_num)
  have hpos : 0 ≤ n ^ (1009 / 2000 : ℝ) := Real.rpow_nonneg hn0.le _
  refine ⟨by linarith, Real.one_le_rpow hn (by norm_num), ?_, e1.le⟩
  have e3 : n ^ (-(299 / 200) : ℝ) * (n ^ 2 / 4 * n ^ (-(1 / 2000) : ℝ))
      = n ^ (1009 / 2000 : ℝ) / 4 := by
    rw [← e2, ← e1]; ring
  rw [e3]
  linarith

/-- `√(log n) ≤ n^{1/200}`. -/
theorem num_sqrt_log (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    Real.sqrt (Real.log n) ≤ n ^ (1 / 200 : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  rw [Real.sqrt_le_iff]
  refine ⟨Real.rpow_nonneg hn0.le _, ?_⟩
  have h1 : Real.log n ≤ n ^ (1 / 200 : ℝ) / (1 / 200) :=
    Real.log_le_rpow_div hn0.le (by norm_num)
  have h4 : n ^ (1 / 200 : ℝ) / (1 / 200) = 200 * n ^ (1 / 200 : ℝ) := by ring
  rw [h4] at h1
  have h2 := rp_cle hn hK (c := 200) (a := 1 / 200) (b := 1 / 100) (by norm_num) (by norm_num)
  have h3 : (n ^ (1 / 200 : ℝ)) ^ 2 = n ^ (1 / 100 : ℝ) := by
    rw [sq]; exact rp_mul hn0 (by norm_num)
  rw [h3]
  linarith

/-- First condition of `NumB`: `lamX * 2 n A ≤ 1`. -/
theorem num_B1 (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    n ^ (-(4 / 5) : ℝ) * (2 * (n * n ^ (-(299 / 200) : ℝ))) ≤ 1 := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have eP : n * n ^ (-(299 / 200) : ℝ) = n ^ (-(99 / 200) : ℝ) :=
    rp_self_mul hn0 (by norm_num)
  have e1 : n ^ (-(4 / 5) : ℝ) * n ^ (-(99 / 200) : ℝ) = n ^ (-(259 / 200) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have a1 := rp_cle hn hK (c := 2) (a := -(259 / 200)) (b := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at a1
  rw [eP]
  linarith

/-- Second condition of `NumB`: `lamX * (2 + 2 Dmx) ≤ 1`. -/
theorem num_B2 (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    n ^ (-(4 / 5) : ℝ) * (2 + 2 * n ^ (51 / 100 : ℝ)) ≤ 1 := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have e1 : n ^ (-(4 / 5) : ℝ) * n ^ (51 / 100 : ℝ) = n ^ (-(29 / 100) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have a1 := rp_cle hn hK (c := 4) (a := -(4 / 5)) (b := 0) (by norm_num) (by norm_num)
  have a2 := rp_cle hn hK (c := 4) (a := -(29 / 100)) (b := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at a1 a2
  linarith

/-- Third condition of `NumB`: the bound for the second moment of `X` is at most `vX`. -/
theorem num_B3 (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    16 * (2 + 2 * n ^ (51 / 100 : ℝ)) * (n * n ^ (-(299 / 200) : ℝ))
      + 2 * (30 * (n * n ^ (-(299 / 200) : ℝ))) ^ 2 ≤ n ^ (1 / 20 : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have eP : n * n ^ (-(299 / 200) : ℝ) = n ^ (-(99 / 200) : ℝ) :=
    rp_self_mul hn0 (by norm_num)
  have e1 : n ^ (51 / 100 : ℝ) * n ^ (-(99 / 200) : ℝ) = n ^ (3 / 200 : ℝ) :=
    rp_mul hn0 (by norm_num)
  have e2 : n ^ (-(99 / 200) : ℝ) * n ^ (-(99 / 200) : ℝ) = n ^ (-(99 / 100) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have a1 := rp_cle hn hK (c := 96) (a := -(99 / 200)) (b := 1 / 20) (by norm_num) (by norm_num)
  have a2 := rp_cle hn hK (c := 96) (a := 3 / 200) (b := 1 / 20) (by norm_num) (by norm_num)
  have a3 := rp_cle hn hK (c := 5400) (a := -(99 / 100)) (b := 1 / 20) (by norm_num)
    (by norm_num)
  rw [eP]
  linarith

/-- Fourth condition of `NumB`: `lamY * (2 + Zmx + 2 J + Y A) ≤ 1`. -/
theorem num_B4 (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    n ^ (-(3 / 10) : ℝ) * (2 + n ^ (1 / 40 : ℝ)
      + (2 * (2 / n) + n ^ (101 / 200 : ℝ) * n ^ (-(299 / 200) : ℝ))) ≤ 1 := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have eR : n ^ (101 / 200 : ℝ) * n ^ (-(299 / 200) : ℝ) = n ^ (-(99 / 100) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have eJ : 2 / n = 2 * n ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have e1 : n ^ (-(3 / 10) : ℝ) * n ^ (1 / 40 : ℝ) = n ^ (-(11 / 40) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have e2 : n ^ (-(3 / 10) : ℝ) * n ^ (-1 : ℝ) = n ^ (-(13 / 10) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have e3 : n ^ (-(3 / 10) : ℝ) * n ^ (-(99 / 100) : ℝ) = n ^ (-(129 / 100) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have a0 := rp_cle hn hK (c := 8) (a := -(3 / 10)) (b := 0) (by norm_num) (by norm_num)
  have a1 := rp_cle hn hK (c := 4) (a := -(11 / 40)) (b := 0) (by norm_num) (by norm_num)
  have a2 := rp_cle hn hK (c := 16) (a := -(13 / 10)) (b := 0) (by norm_num) (by norm_num)
  have a3 := rp_cle hn hK (c := 4) (a := -(129 / 100)) (b := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at a0 a1 a2 a3
  rw [eR, eJ]
  linarith

/-- Fifth condition of `NumB`: the bound for the second moment of `Y` is at most `vY`. -/
theorem num_B5 (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    48 * (2 / n) + 6 * (3 + n ^ (1 / 40 : ℝ)) * (n ^ (101 / 200 : ℝ) * n ^ (-(299 / 200) : ℝ))
      + 3 * (12 * (2 / n) + 5 * (n ^ (101 / 200 : ℝ) * n ^ (-(299 / 200) : ℝ))) ^ 2
      ≤ n ^ (-(19 / 20) : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have eR : n ^ (101 / 200 : ℝ) * n ^ (-(299 / 200) : ℝ) = n ^ (-(99 / 100) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have eJ : 2 / n = 2 * n ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hI0 : 0 ≤ n ^ (-1 : ℝ) := Real.rpow_nonneg hn0.le _
  have hR0 : 0 ≤ n ^ (-(99 / 100) : ℝ) := Real.rpow_nonneg hn0.le _
  have hIR : n ^ (-1 : ℝ) ≤ n ^ (-(99 / 100) : ℝ) := rp_le hn (by norm_num)
  have e1 : n ^ (1 / 40 : ℝ) * n ^ (-(99 / 100) : ℝ) = n ^ (-(193 / 200) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have e2 : n ^ (-(99 / 100) : ℝ) * n ^ (-(99 / 100) : ℝ) = n ^ (-(99 / 50) : ℝ) :=
    rp_mul hn0 (by norm_num)
  have a1 := rp_cle hn hK (c := 342) (a := -(99 / 100)) (b := -(19 / 20)) (by norm_num)
    (by norm_num)
  have a2 := rp_cle hn hK (c := 18) (a := -(193 / 200)) (b := -(19 / 20)) (by norm_num)
    (by norm_num)
  have a3 := rp_cle hn hK (c := 7569) (a := -(99 / 50)) (b := -(19 / 20)) (by norm_num)
    (by norm_num)
  rw [eR, eJ]
  have hsq : (12 * (2 * n ^ (-1 : ℝ)) + 5 * n ^ (-(99 / 100) : ℝ)) ^ 2
      ≤ (29 * n ^ (-(99 / 100) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-- The exponents of the potentials for `X` and `Y`. -/
theorem num_XY (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    n ^ (-(4 / 5) : ℝ) * n ^ (17 / 20 : ℝ) = n ^ (1 / 20 : ℝ) ∧
    (n ^ (-(4 / 5) : ℝ)) ^ 2 * n ^ (1 / 20 : ℝ) = n ^ (-(31 / 20) : ℝ) ∧
    n ^ (-(3 / 10) : ℝ) * n ^ (7 / 20 : ℝ) = n ^ (1 / 20 : ℝ) ∧
    (n ^ (-(3 / 10) : ℝ)) ^ 2 * n ^ (-(19 / 20) : ℝ) = n ^ (-(31 / 20) : ℝ) ∧
    n ^ (-(31 / 20) : ℝ) * (n ^ (301 / 200 : ℝ) / 100) ≤ 1 ∧
    n ^ (1 / 40 : ℝ) / 4 + 1 ≤ n ^ (1 / 20 : ℝ) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  refine ⟨rp_mul hn0 (by norm_num), ?_, rp_mul hn0 (by norm_num), ?_, ?_, ?_⟩
  · rw [sq, rp_mul hn0 (by norm_num : (-(4 / 5) : ℝ) + -(4 / 5) = -(8 / 5))]
    exact rp_mul hn0 (by norm_num)
  · rw [sq, rp_mul hn0 (by norm_num : (-(3 / 10) : ℝ) + -(3 / 10) = -(3 / 5))]
    exact rp_mul hn0 (by norm_num)
  · have e : n ^ (-(31 / 20) : ℝ) * n ^ (301 / 200 : ℝ) = n ^ (-(9 / 200) : ℝ) :=
      rp_mul hn0 (by norm_num)
    have h1 : n ^ (-(9 / 200) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
    linarith
  · have a := rp_cle hn hK (c := 2) (a := 0) (b := 1 / 40) (by norm_num) (by norm_num)
    rw [Real.rpow_zero] at a
    have b : n ^ (1 / 40 : ℝ) ≤ n ^ (1 / 20 : ℝ) := rp_le hn (by norm_num)
    linarith

/-- `40 n² ≤ exp (n^{1/40} / 4)`. -/
theorem num_exp (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    40 * n ^ 2 ≤ Real.exp (n ^ (1 / 40 : ℝ) / 4) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have h1 : Real.log n ≤ n ^ (1 / 200 : ℝ) / (1 / 200) :=
    Real.log_le_rpow_div hn0.le (by norm_num)
  have h4 : n ^ (1 / 200 : ℝ) / (1 / 200) = 200 * n ^ (1 / 200 : ℝ) := by ring
  rw [h4] at h1
  have h2 : n ^ 2 = Real.exp (Real.log n + Real.log n) := by
    rw [Real.exp_add, Real.exp_log hn0]; ring
  have h3 : (40 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
  have a1 := rp_cle hn hK (c := 320) (a := 0) (b := 1 / 40) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at a1
  have a2 := rp_cle hn hK (c := 3200) (a := 1 / 200) (b := 1 / 40) (by norm_num) (by norm_num)
  calc 40 * n ^ 2 ≤ Real.exp 40 * Real.exp (Real.log n + Real.log n) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (40 + (Real.log n + Real.log n)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (n ^ (1 / 40 : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)

/-- The exponent comparison for the degree potential. -/
theorem num_D (hn : 1 ≤ n) :
    n ^ (301 / 200 : ℝ) * n ≤ n ^ (51 / 100 : ℝ) * (n ^ 2 * n ^ (-(1 / 2000) : ℝ)) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have e1 : n ^ (301 / 200 : ℝ) * n = n ^ (501 / 200 : ℝ) := rp_mul_self hn0 (by norm_num)
  have e2 : n ^ (51 / 100 : ℝ) * n ^ 2 = n ^ (251 / 100 : ℝ) := rp_mul_nat hn0 2 (by norm_num)
  have e3 : n ^ (251 / 100 : ℝ) * n ^ (-(1 / 2000) : ℝ) = n ^ (5019 / 2000 : ℝ) :=
    rp_mul hn0 (by norm_num)
  have e4 : n ^ (51 / 100 : ℝ) * (n ^ 2 * n ^ (-(1 / 2000) : ℝ)) = n ^ (5019 / 2000 : ℝ) := by
    rw [← e3, ← e2]; ring
  rw [e1, e4]
  exact rp_le hn (by norm_num)

/-- The exponent comparison for the codegree potential. -/
theorem num_Z (hn : 1 ≤ n) (hK : (10000 : ℝ) ≤ n ^ (1 / 200 : ℝ)) :
    n ^ (301 / 200 : ℝ) * (2 * n ^ (51 / 100 : ℝ))
      ≤ n ^ (1 / 40 : ℝ) * (n ^ 2 * n ^ (-(1 / 2000) : ℝ)) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have e1 : n ^ (301 / 200 : ℝ) * n ^ (51 / 100 : ℝ) = n ^ (403 / 200 : ℝ) :=
    rp_mul hn0 (by norm_num)
  have e2 : n ^ (1 / 40 : ℝ) * n ^ 2 = n ^ (81 / 40 : ℝ) := rp_mul_nat hn0 2 (by norm_num)
  have e3 : n ^ (81 / 40 : ℝ) * n ^ (-(1 / 2000) : ℝ) = n ^ (4049 / 2000 : ℝ) :=
    rp_mul hn0 (by norm_num)
  have e4 : n ^ (1 / 40 : ℝ) * (n ^ 2 * n ^ (-(1 / 2000) : ℝ)) = n ^ (4049 / 2000 : ℝ) := by
    rw [← e3, ← e2]; ring
  have a1 := rp_cle hn hK (c := 2) (a := 403 / 200) (b := 4049 / 2000) (by norm_num)
    (by norm_num)
  rw [e4]
  linarith

end Numeric

/- ## One index: abstract estimates -/

/-- The facts about one index of the trajectory (`Q`, `x`, `y`) and of the error sequences
(`dx`, `dy`, `dq`) that are used for the supermartingale conditions: `A` bounds
`(1 + y + dy) / Q`, `Y` bounds `y + dy` and `J` bounds `x / Q`. -/
structure Pt (n Q x y dx dy dq A Y J : ℝ) : Prop where
  Q0 : 0 < Q
  x0 : 0 ≤ x
  xn : x ≤ n
  xJ : x ≤ J * Q
  y0 : 0 ≤ y
  dx0 : 0 ≤ dx
  dxx : dx ≤ x
  dy0 : 0 ≤ dy
  dq0 : 0 ≤ dq
  dqQ : dq ≤ Q
  yY : y + dy ≤ Y
  aA : 1 + y + dy ≤ A * Q

namespace Pt

variable {n Q x y dx dy dq A Y J : ℝ}

/-- The drift of the trajectory `x`. -/
theorem drift_x (h : Pt n Q x y dx dy dq A Y J) :
    0 ≤ x * (2 + 2 * y) / Q ∧ x * (2 + 2 * y) / Q ≤ 2 * (n * A) := by
  obtain ⟨hQ, hx0, hxn, hxJ, hy0, hdx0, hdxx, hdy0, hdq0, hdqQ, hyY, haA⟩ := h
  have hn0 : 0 ≤ n := hx0.trans hxn
  have hAQ : 0 ≤ A * Q := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hQ]
  have t : x * (2 + 2 * y) ≤ n * (2 * (A * Q)) :=
    mul_le_mul hxn (by linarith) (by linarith) hn0
  linarith

/-- The main term of the second moment of `X`. -/
theorem term_x (h : Pt n Q x y dx dy dq A Y J) {D : ℝ} (hD : 0 ≤ D) :
    4 * (2 + 2 * D) * ((x + dx) * (2 + 2 * (y + dy))) / Q ≤ 16 * (2 + 2 * D) * (n * A) := by
  obtain ⟨hQ, hx0, hxn, hxJ, hy0, hdx0, hdxx, hdy0, hdq0, hdqQ, hyY, haA⟩ := h
  have hn0 : 0 ≤ n := hx0.trans hxn
  have hAQ : 0 ≤ A * Q := by linarith
  rw [div_le_iff₀ hQ]
  have t : (x + dx) * (2 + 2 * (y + dy)) ≤ (2 * n) * (2 * (A * Q)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have t2 := mul_le_mul_of_nonneg_left t (by linarith : (0 : ℝ) ≤ 4 * (2 + 2 * D))
  linarith

/-- The drift allowance for `X`. -/
theorem DXr_le (h : Pt n Q x y dx dy dq A Y J) :
    0 ≤ DXr Q x y dx dy dq ∧ DXr Q x y dx dy dq ≤ 28 * (n * A) := by
  obtain ⟨hQ, hx0, hxn, hxJ, hy0, hdx0, hdxx, hdy0, hdq0, hdqQ, hyY, haA⟩ := h
  have hn0 : 0 ≤ n := hx0.trans hxn
  have hAQ : 0 ≤ A * Q := by linarith
  have hk0 : 0 ≤ dq / Q := div_nonneg hdq0 hQ.le
  have hk1 : dq / Q ≤ 1 := (div_le_one hQ).mpr hdqQ
  unfold DXr
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hQ]
  have t1 : (2 + 2 * y) * dx ≤ (2 * (A * Q)) * n :=
    mul_le_mul (by linarith) (hdxx.trans hxn) hdx0 (by linarith)
  have t2 : x * dy ≤ n * (A * Q) := mul_le_mul hxn (by linarith) hdy0 hn0
  have t3 : x * (2 + 2 * y) ≤ n * (2 * (A * Q)) :=
    mul_le_mul hxn (by linarith) (by linarith) hn0
  have t4 : x * (2 + 2 * y) * (dq / Q) ≤ n * (2 * (A * Q)) * 1 :=
    mul_le_mul t3 hk1 hk0 (mul_nonneg hn0 (by linarith))
  linarith

/-- The drift of the trajectory `y`. -/
theorem absY_le (h : Pt n Q x y dx dy dq A Y J) :
    |(2 * x - y * (1 + y)) / Q| ≤ 2 * J + Y * A := by
  obtain ⟨hQ, hx0, hxn, hxJ, hy0, hdx0, hdxx, hdy0, hdq0, hdqQ, hyY, haA⟩ := h
  have hAQ : 0 ≤ A * Q := by linarith
  have hY0 : 0 ≤ Y := by linarith
  rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
  have t1 : y * (1 + y) ≤ Y * (A * Q) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hY0
  have t0 : 0 ≤ y * (1 + y) := mul_nonneg hy0 (by linarith)
  have t2 : |2 * x - y * (1 + y)| ≤ 2 * x + y * (1 + y) := by
    rw [_root_.abs_le]; constructor <;> linarith
  linarith

/-- The main term of the second moment of `Y`. -/
theorem term_y (h : Pt n Q x y dx dy dq A Y J) {Z : ℝ} (hZ : 0 ≤ Z) :
    2 * (12 * (x + dx) + 3 * ((2 + Z) * ((y + dy) * (1 + y + dy)) + (y + dy) ^ 2)) / Q
      ≤ 48 * J + 6 * (3 + Z) * (Y * A) := by
  obtain ⟨hQ, hx0, hxn, hxJ, hy0, hdx0, hdxx, hdy0, hdq0, hdqQ, hyY, haA⟩ := h
  have hY0 : 0 ≤ Y := by linarith
  rw [div_le_iff₀ hQ]
  have t1 : (y + dy) * (1 + y + dy) ≤ Y * (A * Q) :=
    mul_le_mul hyY haA (by linarith) hY0
  have t2 : (y + dy) ^ 2 ≤ (y + dy) * (1 + y + dy) := by nlinarith
  have t3 : (2 + Z) * ((y + dy) * (1 + y + dy)) ≤ (2 + Z) * (Y * (A * Q)) :=
    mul_le_mul_of_nonneg_left t1 (by linarith)
  linarith

/-- The drift allowance for `Y`. -/
theorem DYr_le (h : Pt n Q x y dx dy dq A Y J) :
    0 ≤ DYr Q x y dx dy dq ∧ DYr Q x y dx dy dq ≤ 10 * J + 4 * (Y * A) := by
  obtain ⟨hQ, hx0, hxn, hxJ, hy0, hdx0, hdxx, hdy0, hdq0, hdqQ, hyY, haA⟩ := h
  have hY0 : 0 ≤ Y := by linarith
  have hk0 : 0 ≤ dq / Q := div_nonneg hdq0 hQ.le
  have hk1 : dq / Q ≤ 1 := (div_le_one hQ).mpr hdqQ
  unfold DYr
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hQ]
  have t0 : 0 ≤ (y + dy) * (1 + y + dy) := mul_nonneg (by linarith) (by linarith)
  have t1 : (y + dy) * (1 + y + dy) ≤ Y * (A * Q) :=
    mul_le_mul hyY haA (by linarith) hY0
  have t2 : dq / Q * x ≤ 1 * x := mul_le_mul_of_nonneg_right hk1 hx0
  have t3 : dy * (1 + 2 * y + dy) ≤ 2 * ((y + dy) * (1 + y + dy)) := by
    nlinarith [mul_nonneg hy0 hy0, mul_nonneg hy0 hdy0, mul_nonneg hdy0 hdy0]
  have t4 : dq / Q * ((y + dy) * (1 + y + dy)) ≤ 1 * ((y + dy) * (1 + y + dy)) :=
    mul_le_mul_of_nonneg_right hk1 t0
  linarith

/-- The five conditions of `NumB` at one index, from inequalities between the bounds. -/
theorem numB (h : Pt n Q x y dx dy dq A Y J) {D Z lX vX' lY vY' : ℝ}
    (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hlX : 0 ≤ lX) (hlY : 0 ≤ lY)
    (n1 : lX * (2 * (n * A)) ≤ 1)
    (n2 : lX * (2 + 2 * D) ≤ 1)
    (n3 : 16 * (2 + 2 * D) * (n * A) + 2 * (30 * (n * A)) ^ 2 ≤ vX')
    (n4 : lY * (2 + Z + (2 * J + Y * A)) ≤ 1)
    (n5 : 48 * J + 6 * (3 + Z) * (Y * A) + 3 * (12 * J + 5 * (Y * A)) ^ 2 ≤ vY') :
    lX * (x * (2 + 2 * y) / Q) ≤ 1 ∧
    lX * (2 + 2 * D) ≤ 1 ∧
    4 * (2 + 2 * D) * ((x + dx) * (2 + 2 * (y + dy))) / Q
      + 2 * (x * (2 + 2 * y) / Q + DXr Q x y dx dy dq) ^ 2 ≤ vX' ∧
    lY * (2 + Z + |(2 * x - y * (1 + y)) / Q|) ≤ 1 ∧
    2 * (12 * (x + dx) + 3 * ((2 + Z) * ((y + dy) * (1 + y + dy)) + (y + dy) ^ 2)) / Q
      + 3 * (|(2 * x - y * (1 + y)) / Q| + DYr Q x y dx dy dq) ^ 2 ≤ vY' := by
  obtain ⟨a0, a1⟩ := h.drift_x
  have a2 := h.term_x hD
  obtain ⟨a3, a4⟩ := h.DXr_le
  have a5 := h.absY_le
  have a6 := h.term_y hZ
  obtain ⟨a7, a8⟩ := h.DYr_le
  have a9 := abs_nonneg ((2 * x - y * (1 + y)) / Q)
  refine ⟨le_trans (mul_le_mul_of_nonneg_left a1 hlX) n1, n2, ?_, ?_, ?_⟩
  · have hsq : (x * (2 + 2 * y) / Q + DXr Q x y dx dy dq) ^ 2 ≤ (30 * (n * A)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hlY) n4
    linarith
  · have hsq : (|(2 * x - y * (1 + y)) / Q| + DYr Q x y dx dy dq) ^ 2
        ≤ (12 * J + 5 * (Y * A)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

end Pt

/-- The facts about one index follow from the conclusions of `traj_facts` and `err_facts`
(`M = N.choose 2`, `g = N^{-1/2000}`, `ε = N^{-1/20}`, `S = N^{9/20}`). -/
theorem pt_of {n M g Q x y dx dy dq i ε S A Y : ℝ}
    (hn : 2 ≤ n) (hM : M = n * (n - 1) / 2) (hg : 0 < g)
    (hQlow : M * g ≤ Q) (hQM : Q ≤ M)
    (hy0 : 0 ≤ y) (hy : y ≤ 9 * i * Q / n ^ 3)
    (hx0 : 0 < x) (hx : x ≤ (n - 2) * (Q / M) ^ 2)
    (hdx0 : 0 ≤ dx) (hdx : dx ≤ ε * x)
    (hdy0 : 0 ≤ dy) (hdy : dy ≤ ε * (y + S))
    (hdq0 : 0 ≤ dq) (hdq : dq ≤ ε * Q)
    (hε : ε ≤ 1 / 2)
    (hA : 0 ≤ A) (hi : i ≤ A * n ^ 3 / 100)
    (hS1 : 1 ≤ S)
    (h2 : 2 * S ≤ 82 / 100 * (A * (n ^ 2 / 4 * g)))
    (hY : A * n ^ 2 ≤ Y) :
    Pt n Q x y dx dy dq A Y (2 / n) ∧ 2 * dq ≤ Q := by
  have hn0 : 0 < n := by linarith
  have hM0 : 0 < M := by
    rw [hM]; exact div_pos (mul_pos hn0 (by linarith)) (by norm_num)
  have hMlow : n ^ 2 / 4 ≤ M := by
    rw [hM]; nlinarith [mul_nonneg hn0.le (by linarith : (0 : ℝ) ≤ n - 2)]
  have hMup : M ≤ n ^ 2 / 2 := by
    rw [hM]; nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (mul_pos hM0 hg) hQlow
  -- bounds for `x`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Q / M := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos hQ0 hM0
  have hr1 : r ≤ 1 := by rw [hr]; exact (div_le_one hM0).mpr hQM
  have hQr : Q = r * M := by rw [hr]; field_simp
  rw [← hr] at hx
  have hx1 : x ≤ (n - 2) * r := by
    have hr2 : r ^ 2 ≤ r := by nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr hr1)]
    exact hx.trans (mul_le_mul_of_nonneg_left hr2 (by linarith))
  have hxn : x ≤ n := by
    have h5 : (n - 2) * r ≤ (n - 2) * 1 := mul_le_mul_of_nonneg_left hr1 (by linarith)
    linarith
  have hxJ : x ≤ 2 / n * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
    have h5 : x * n ≤ (n - 2) * r * n := mul_le_mul_of_nonneg_right hx1 hn0.le
    have h6 : 0 ≤ r * n := mul_nonneg hr0.le hn0.le
    rw [hQr, hM]
    linarith
  -- the errors
  have hε1 : ε ≤ 1 := by linarith
  have hdxx : dx ≤ x := by
    have h5 : ε * x ≤ 1 * x := mul_le_mul_of_nonneg_right hε1 hx0.le
    linarith
  have hdq2 : 2 * dq ≤ Q := by
    have h5 : ε * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right hε hQ0.le
    linarith
  have hdyS : dy ≤ y + S := by
    have h5 : ε * (y + S) ≤ 1 * (y + S) := mul_le_mul_of_nonneg_right hε1 (by linarith)
    linarith
  -- the bounds `A` and `Y`
  have hn3 : (0 : ℝ) < n ^ 3 := pow_pos hn0 3
  have hy1 : y ≤ 9 / 100 * (A * Q) := by
    refine hy.trans ?_
    rw [div_le_iff₀ hn3]
    have h5 : i * Q ≤ A * n ^ 3 / 100 * Q := mul_le_mul_of_nonneg_right hi hQ0.le
    linarith
  have hAQ : A * Q ≤ Y / 2 := by
    have h5 : A * Q ≤ A * (n ^ 2 / 2) := mul_le_mul_of_nonneg_left (hQM.trans hMup) hA
    linarith
  have h2' : 2 * S ≤ 82 / 100 * (A * Q) := by
    have h5 : n ^ 2 / 4 * g ≤ M * g := mul_le_mul_of_nonneg_right hMlow hg.le
    have h6 : A * (n ^ 2 / 4 * g) ≤ A * Q := mul_le_mul_of_nonneg_left (h5.trans hQlow) hA
    linarith
  have haA : 1 + y + dy ≤ A * Q := by linarith
  have hyY : y + dy ≤ Y := by linarith
  exact ⟨⟨hQ0, hx0.le, hxn, hxJ, hy0, hdx0, hdxx, hdy0, hdq0, by linarith, hyY, haA⟩, hdq2⟩

/- ## The potentials at the horizon -/

/-- Lower bound for the threshold of an exponential potential. -/
theorem exp_pot_ge {G lam e0 v H T W Hb : ℝ} (h1 : lam * e0 = T) (h2 : lam ^ 2 * v = W)
    (hW : 0 ≤ W) (hH : H ≤ Hb) (h3 : W * Hb ≤ 1) (h4 : G ≤ Real.exp (T - 1)) :
    G ≤ Real.exp (lam * e0 - lam ^ 2 * v * H) := by
  refine h4.trans (Real.exp_le_exp.mpr ?_)
  rw [h1, h2]
  have h5 := mul_le_mul_of_nonneg_left hH hW
  linarith

/-- Lower bound for the threshold of a potential `2^B / (1 + c)^H`. -/
theorem two_rpow_div_pow_ge {G B c : ℝ} {H : ℕ} (hc : 0 ≤ c) (h1 : (H : ℝ) * c ≤ B / 4)
    (h3 : G ≤ Real.exp (B / 4)) : G ≤ (2 : ℝ) ^ B / (1 + c) ^ H := by
  have hB : 0 ≤ B := by
    have h5 : 0 ≤ (H : ℝ) * c := mul_nonneg (Nat.cast_nonneg H) hc
    linarith
  have hρ : 0 < 1 + c := by linarith
  have hpow : (1 + c) ^ H ≤ Real.exp ((H : ℝ) * c) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hρ.le (by linarith [Real.add_one_le_exp c]) H
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 :=
    (lt_trans (by norm_num : (1 : ℝ) / 2 < 0.6931471803) Real.log_two_gt_d9).le
  have h2 : Real.exp (B / 2) ≤ (2 : ℝ) ^ B := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have h5 := mul_nonneg (sub_nonneg.mpr hl) hB
    linarith
  calc G ≤ Real.exp (B / 4) := h3
    _ ≤ Real.exp (B / 2 - (H : ℝ) * c) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (B / 2) / Real.exp ((H : ℝ) * c) := Real.exp_sub _ _
    _ ≤ (2 : ℝ) ^ B / Real.exp ((H : ℝ) * c) :=
        div_le_div_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ (2 : ℝ) ^ B / (1 + c) ^ H :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) B) (pow_pos hρ H) hpow

/-- The exponent of the compensating factor at the horizon. -/
theorem hor_mul_le {H Hb c B W Qm : ℝ} (hHb : 0 ≤ Hb) (hH : H ≤ Hb / 100) (hc0 : 0 ≤ c)
    (hB : 0 ≤ B) (hQm : 0 < Qm) (hW : W / 8 ≤ Qm) (h : Hb * c ≤ B * W) :
    H * (c / Qm) ≤ B / 4 := by
  rw [← mul_div_assoc, div_le_iff₀ hQm]
  have h1 : H * c ≤ Hb / 100 * c := mul_le_mul_of_nonneg_right hH hc0
  have h2 : B / 4 * (W / 8) ≤ B / 4 * Qm := mul_le_mul_of_nonneg_left hW (by linarith)
  have h3 : 0 ≤ Hb * c := mul_nonneg hHb hc0
  linarith

/- ## The facts for one large `N` -/

/-- The horizon is at most `N^{301/200} / 100`. -/
theorem hor_le {N : ℕ} (hn : (1 : ℝ) ≤ N) (hK : (10000 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ)) :
    ((hor N : ℕ) : ℝ) ≤ (N : ℝ) ^ (301 / 200 : ℝ) / 100 := by
  have hn0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hn
  have hr : 0 ≤ Real.sqrt (1 / 2000) / 3 * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N) := by
    positivity
  have h1 : ((hor N : ℕ) : ℝ)
      ≤ Real.sqrt (1 / 2000) / 3 * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N) :=
    Nat.floor_le hr
  have h2 : Real.sqrt (1 / 2000) / 3 ≤ 1 / 100 := by
    have h5 : Real.sqrt (1 / 2000) ≤ 3 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have h3 := num_sqrt_log hn hK
  have h4 : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) = (N : ℝ) ^ (301 / 200 : ℝ) :=
    rp_mul hn0 (by norm_num)
  calc ((hor N : ℕ) : ℝ)
      ≤ Real.sqrt (1 / 2000) / 3 * (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log N) := h1
    _ ≤ 1 / 100 * (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)) h3
          (Real.sqrt_nonneg _) (by positivity)
    _ = (N : ℝ) ^ (301 / 200 : ℝ) / 100 := by rw [← h4]; ring

/-- The facts about every index up to the horizon. -/
theorem pt_idx {N : ℕ} (hN : (10000 : ℝ) ≤ N)
    (hK : (10000 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ))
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
    ∀ i ≤ hor N,
      Pt (N : ℝ) (Qh N i) (xh N i) (yh N i) (eX N i) (eY N i) (eQ N i)
        ((N : ℝ) ^ (-(299 / 200) : ℝ)) ((N : ℝ) ^ (101 / 200 : ℝ)) (2 / (N : ℝ)) ∧
      2 * eQ N i ≤ Qh N i ∧
      (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) ≤ Qh N i := by
  intro i hi
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn0 : (0 : ℝ) < N := by linarith
  obtain ⟨t1, t2, t3, t4, t5, t6, -, -⟩ := hT i hi
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hE i hi
  obtain ⟨p1, p2, p3, p4⟩ := num_pt hn1 hK
  have hH := hor_le hn1 hK
  have hi' : (i : ℝ) ≤ (N : ℝ) ^ (-(299 / 200) : ℝ) * (N : ℝ) ^ 3 / 100 := by
    have e : (N : ℝ) ^ (-(299 / 200) : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ (301 / 200 : ℝ) :=
      rp_mul_nat hn0 3 (by norm_num)
    rw [e]
    exact le_trans (Nat.cast_le.mpr hi) hH
  have hpt := pt_of (n := (N : ℝ)) (M := (N.choose 2 : ℝ)) (g := (N : ℝ) ^ (-(1 / 2000 : ℝ)))
    (ε := (N : ℝ) ^ (-(1 / 20 : ℝ))) (S := (N : ℝ) ^ (9 / 20 : ℝ))
    (A := (N : ℝ) ^ (-(299 / 200) : ℝ)) (Y := (N : ℝ) ^ (101 / 200 : ℝ))
    (by linarith) (Nat.cast_choose_two ℝ N) (Real.rpow_pos_of_pos hn0 _) t1 t2 t3 t4 t5 t6
    ((Real.rpow_nonneg hn0.le _).trans u1) u2 ((Real.rpow_nonneg hn0.le _).trans u3) u4 u5 u6
    p1 (Real.rpow_nonneg hn0.le _) hi' p2 p3 p4
  exact ⟨hpt.1, hpt.2, t1⟩

/-- All fields of `NumGlobal N` for one large `N`. -/
theorem numGlobal_of {N : ℕ} (hN : (10000 : ℝ) ≤ N)
    (hK : (10000 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ))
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
    NumGlobal N := by
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn0 : (0 : ℝ) < N := by linarith
  have hpt := pt_idx hN hK hT hE
  have hH := hor_le hn1 hK
  have hM : (N.choose 2 : ℝ) = N * (N - 1) / 2 := Nat.cast_choose_two ℝ N
  have hMlow : (N : ℝ) ^ 2 / 4 ≤ (N.choose 2 : ℝ) := by
    rw [hM]; nlinarith [mul_nonneg hn0.le (by linarith : (0 : ℝ) ≤ (N : ℝ) - 2)]
  have hg : 0 < (N : ℝ) ^ (-(1 / 2000 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hQmin : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2000 : ℝ)) / 8 ≤ Qmin N := by
    unfold Qmin
    have h5 := mul_le_mul_of_nonneg_right hMlow hg.le
    linarith
  have hQmin0 : 0 < Qmin N := by
    have h5 := mul_pos (pow_pos hn0 2) hg
    linarith
  have hexp := num_exp hn1 hK
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := num_XY hn1 hK
  have hW0 : 0 ≤ (N : ℝ) ^ (-(31 / 20) : ℝ) := Real.rpow_nonneg hn0.le _
  have hHb0 : 0 ≤ (N : ℝ) ^ (301 / 200 : ℝ) := Real.rpow_nonneg hn0.le _
  have hexp' : 40 * (N : ℝ) ^ 2 ≤ Real.exp ((N : ℝ) ^ (1 / 20 : ℝ) - 1) :=
    hexp.trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hN`
    exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  · -- `nA`
    intro i hi
    obtain ⟨h, h2, -⟩ := hpt i hi
    exact ⟨h.Q0, h.dq0, h2, h.dx0, h.dxx, h.dy0, h.y0⟩
  · -- `nB`
    intro i hi
    obtain ⟨h, -, -⟩ := hpt i hi.le
    exact h.numB (Dmx_nonneg N) (Zmx_nonneg N) (lamX_nonneg N) (lamY_nonneg N)
      (num_B1 hn1 hK) (num_B2 hn1 hK) (num_B3 hn1 hK) (num_B4 hn1 hK) (num_B5 hn1 hK)
  · -- `nC`
    refine ⟨hQmin0, fun i hi => ?_⟩
    obtain ⟨h, h2, h3⟩ := hpt i hi
    show (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) / 2 ≤ Qh N i - eQ N i
    linarith
  · -- `fX`
    have q1' : lamX N * eX N 0 = (N : ℝ) ^ (1 / 20 : ℝ) := by
      rw [eX_zero]; exact q1
    exact exp_pot_ge q1' q2 hW0 hH q5 hexp'
  · -- `fY`
    have q3' : lamY N * eY N 0 = (N : ℝ) ^ (1 / 20 : ℝ) := by
      rw [eY_zero]; exact q3
    exact exp_pot_ge q3' q4 hW0 hH q5 hexp'
  · -- `fD`
    unfold LamD rhoD
    refine two_rpow_div_pow_ge (div_nonneg hn0.le hQmin0.le) ?_ ?_
    · exact hor_mul_le hHb0 hH hn0.le (Dmx_nonneg N) hQmin0 hQmin (num_D hn1)
    · refine hexp.trans (Real.exp_le_exp.mpr ?_)
      have h5 : (N : ℝ) ^ (1 / 40 : ℝ) ≤ (N : ℝ) ^ (51 / 100 : ℝ) := rp_le hn1 (by norm_num)
      unfold Dmx
      linarith
  · -- `fZ`
    unfold LamZ rhoZ
    refine two_rpow_div_pow_ge
      (div_nonneg (mul_nonneg (by norm_num) (Dmx_nonneg N)) hQmin0.le) ?_ ?_
    · exact hor_mul_le hHb0 hH (mul_nonneg (by norm_num) (Dmx_nonneg N)) (Zmx_nonneg N)
        hQmin0 hQmin (num_Z hn1 hK)
    · exact hexp

end NumGlobalAux

/-- **The numerical facts not involving edge sets hold for all large `N`.** -/
theorem numGlobal_eventually : ∀ᶠ N : ℕ in Filter.atTop, NumGlobal N := by
  have e1 : ∀ᶠ N : ℕ in Filter.atTop, (10000 : ℝ) ≤ N :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 10000
  have e2 : ∀ᶠ N : ℕ in Filter.atTop, (10000 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 10000
  have e3 := traj_facts (γ := 1 / 2000) (by norm_num) (by norm_num)
  have e4 := err_facts
  filter_upwards [e1, e2, e3, e4] with N h1 h2 h3 h4
  exact NumGlobalAux.numGlobal_of h1 h2 h3 h4

end TFP
end Erdos1182

end
