/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Summary

/-!
# Real-number lemmas for the supermartingale estimates

* `sum_exp_le`: the basic exponential-moment inequality.
* `xdrift_up`, `xdrift_down`, `ydrift_up`, `ydrift_down`: the drift of `X` and `Y` at a state whose
  counts are within the allowed errors is within `DX`, `DY` of the drift of the trajectory.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

/-- `exp z ≤ 1 + z + z²` for `z ≤ 1`. -/
theorem exp_le_quad {z : ℝ} (hz : z ≤ 1) : Real.exp z ≤ 1 + z + z ^ 2 := by
  by_cases h : -1 ≤ z
  · have h1 : |z| ≤ 1 := abs_le.mpr ⟨h, hz⟩
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := (abs_le.mp h2).2
    linarith
  · push Not at h
    have h1 : Real.exp z ≤ Real.exp (-1) := Real.exp_le_exp.mpr h.le
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      have h3 := Real.add_one_le_exp 1
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith [sq_nonneg (z + 1 / 2)]

/-- Exponential-moment inequality: if the increments `z e` (over a set `O` of equally likely
outcomes) have nonpositive sum and second moment at most `V`, then the average of `exp (z e)`
over any subset `T` on which `z ≤ 1` is at most `exp V`. -/
theorem sum_exp_le {ι : Type*} (O T : Finset ι) (z : ι → ℝ) (V : ℝ) (hT : T ⊆ O)
    (hz : ∀ e ∈ T, z e ≤ 1) (hdrift : ∑ e ∈ O, z e ≤ 0)
    (hvar : ∑ e ∈ O, z e ^ 2 ≤ O.card * V) :
    ∑ e ∈ T, Real.exp (z e) ≤ O.card * Real.exp V := by
  have h1 : ∑ e ∈ T, Real.exp (z e) ≤ ∑ e ∈ T, (1 + z e + z e ^ 2) :=
    sum_le_sum fun e he => exp_le_quad (hz e he)
  have h2 : ∑ e ∈ T, (1 + z e + z e ^ 2) ≤ ∑ e ∈ O, (1 + z e + z e ^ 2) := by
    refine sum_le_sum_of_subset_of_nonneg hT fun e _ _ => ?_
    nlinarith [sq_nonneg (z e + 1 / 2)]
  have h3 : ∑ e ∈ O, (1 + z e + z e ^ 2) = O.card + ∑ e ∈ O, z e + ∑ e ∈ O, z e ^ 2 := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have h4 : (O.card : ℝ) * (1 + V) ≤ O.card * Real.exp V := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := Real.add_one_le_exp V
    linarith
  calc ∑ e ∈ T, Real.exp (z e) ≤ O.card + ∑ e ∈ O, z e + ∑ e ∈ O, z e ^ 2 := by
        rw [← h3]; exact h1.trans h2
    _ ≤ O.card * (1 + V) := by linarith
    _ ≤ O.card * Real.exp V := h4

/-- `exp z ≤ 1 + z + z² exp B` for `z ≤ B`, `0 ≤ B`. -/
theorem exp_le_quad' {z B : ℝ} (hB : 0 ≤ B) (hz : z ≤ B) :
    Real.exp z ≤ 1 + z + z ^ 2 * Real.exp B := by
  have hB1 : 1 ≤ Real.exp B := Real.one_le_exp hB
  by_cases h1 : z ≤ 1
  · have h2 := exp_le_quad h1
    have h3 : z ^ 2 * 1 ≤ z ^ 2 * Real.exp B := mul_le_mul_of_nonneg_left hB1 (sq_nonneg z)
    linarith
  · push Not at h1
    have h2 : Real.exp z ≤ Real.exp B := Real.exp_le_exp.mpr hz
    have h3 : 1 * Real.exp B ≤ z ^ 2 * Real.exp B :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos B).le
    linarith

/-- Exponential-moment inequality with a large upper bound `B` on the increments. -/
theorem sum_exp_le' {ι : Type*} (O T : Finset ι) (z : ι → ℝ) (V B : ℝ) (hT : T ⊆ O)
    (hB : 0 ≤ B) (hz : ∀ e ∈ T, z e ≤ B) (hdrift : ∑ e ∈ O, z e ≤ 0)
    (hvar : ∑ e ∈ O, z e ^ 2 ≤ O.card * V) :
    ∑ e ∈ T, Real.exp (z e) ≤ O.card * Real.exp (Real.exp B * V) := by
  have hB1 : 1 ≤ Real.exp B := Real.one_le_exp hB
  have h1 : ∑ e ∈ T, Real.exp (z e) ≤ ∑ e ∈ T, (1 + z e + z e ^ 2 * Real.exp B) :=
    sum_le_sum fun e he => exp_le_quad' hB (hz e he)
  have h2 : ∑ e ∈ T, (1 + z e + z e ^ 2 * Real.exp B)
      ≤ ∑ e ∈ O, (1 + z e + z e ^ 2 * Real.exp B) := by
    refine sum_le_sum_of_subset_of_nonneg hT fun e _ _ => ?_
    have h3 : z e ^ 2 * 1 ≤ z e ^ 2 * Real.exp B :=
      mul_le_mul_of_nonneg_left hB1 (sq_nonneg (z e))
    nlinarith [sq_nonneg (z e + 1 / 2)]
  have h3 : ∑ e ∈ O, (1 + z e + z e ^ 2 * Real.exp B)
      = O.card + ∑ e ∈ O, z e + (∑ e ∈ O, z e ^ 2) * Real.exp B := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_mul]
  have h4 : (∑ e ∈ O, z e ^ 2) * Real.exp B ≤ O.card * V * Real.exp B :=
    mul_le_mul_of_nonneg_right hvar (Real.exp_pos B).le
  have h5 : (O.card : ℝ) * (1 + Real.exp B * V) ≤ O.card * Real.exp (Real.exp B * V) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := Real.add_one_le_exp (Real.exp B * V)
    linarith
  calc ∑ e ∈ T, Real.exp (z e)
      ≤ O.card + ∑ e ∈ O, z e + (∑ e ∈ O, z e ^ 2) * Real.exp B := by
        rw [← h3]; exact h1.trans h2
    _ ≤ O.card * (1 + Real.exp B * V) := by nlinarith
    _ ≤ O.card * Real.exp (Real.exp B * V) := h5

/-- **Bennett-type step for a decreasing count.** `loss e ≥ 0` is the loss of the count `X` under
the outcome `e`; the mean loss is between `alow * X` and `abar * X`; `gp > 0` is the next
normalisation. -/
theorem bennett_step {ι : Type*} (O : Finset ι) (loss : ι → ℝ) {X abar alow gp lam B S2 V : ℝ}
    (hX : 0 ≤ X) (halow : 0 ≤ alow) (hab : alow ≤ abar) (hgp : 0 < gp) (hlam : 0 ≤ lam)
    (hB : 0 ≤ B)
    (hlo : O.card * alow * X ≤ ∑ e ∈ O, loss e) (hhi : ∑ e ∈ O, loss e ≤ O.card * abar * X)
    (hS2 : ∑ e ∈ O, loss e ^ 2 ≤ S2)
    (hb : ∀ e ∈ O, lam * (loss e / gp) ≤ B)
    (hV : (S2 + O.card * abar * (abar - alow) * X ^ 2) / gp ^ 2 ≤ O.card * V) :
    ∑ e ∈ O, Real.exp (lam * ((loss e - abar * X) / gp))
      ≤ O.card * Real.exp (Real.exp B * (lam ^ 2 * V)) := by
  have habar : 0 ≤ abar := le_trans halow hab
  refine sum_exp_le' O O (fun e => lam * ((loss e - abar * X) / gp)) (lam ^ 2 * V) B
    (Subset.refl _) hB ?_ ?_ ?_
  · intro e he
    have h1 : (loss e - abar * X) / gp ≤ loss e / gp := by
      apply div_le_div_of_nonneg_right _ hgp.le
      have := mul_nonneg habar hX
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 hlam) (hb e he)
  · rw [← mul_sum, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos hlam
    apply div_nonpos_of_nonpos_of_nonneg _ hgp.le
    linarith
  · have h1 : ∑ e ∈ O, (lam * ((loss e - abar * X) / gp)) ^ 2
        = lam ^ 2 / gp ^ 2 * ∑ e ∈ O, (loss e - abar * X) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      field_simp
    have h2 : ∑ e ∈ O, (loss e - abar * X) ^ 2
        = ∑ e ∈ O, loss e ^ 2 - 2 * (abar * X) * ∑ e ∈ O, loss e + O.card * (abar * X) ^ 2 := by
      have h3 : ∀ e ∈ O, (loss e - abar * X) ^ 2
          = loss e ^ 2 - 2 * (abar * X) * loss e + (abar * X) ^ 2 := fun e _ => by ring
      rw [sum_congr rfl h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h3 : ∑ e ∈ O, (loss e - abar * X) ^ 2
        ≤ S2 + O.card * abar * (abar - alow) * X ^ 2 := by
      rw [h2]
      have h4 : 2 * (abar * X) * (O.card * alow * X) ≤ 2 * (abar * X) * ∑ e ∈ O, loss e :=
        mul_le_mul_of_nonneg_left hlo (by have := mul_nonneg habar hX; linarith)
      have h5 : 0 ≤ (O.card : ℝ) * abar * alow * X ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) habar) halow) (sq_nonneg X)
      nlinarith
    have h4 : 0 ≤ lam ^ 2 / gp ^ 2 := div_nonneg (sq_nonneg lam) (sq_nonneg gp)
    calc ∑ e ∈ O, (lam * ((loss e - abar * X) / gp)) ^ 2
        = lam ^ 2 / gp ^ 2 * ∑ e ∈ O, (loss e - abar * X) ^ 2 := h1
      _ ≤ lam ^ 2 / gp ^ 2 * (S2 + O.card * abar * (abar - alow) * X ^ 2) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = lam ^ 2 * ((S2 + O.card * abar * (abar - alow) * X ^ 2) / gp ^ 2) := by
          field_simp
      _ ≤ lam ^ 2 * (O.card * V) := mul_le_mul_of_nonneg_left hV (sq_nonneg lam)
      _ = O.card * (lam ^ 2 * V) := by ring

/-- The drift allowance for `X`. -/
noncomputable def DXr (Qh xh yh eX eY eQ : ℝ) : ℝ :=
  (2 * (2 + 2 * yh) * eX + 8 * xh * eY + 8 * xh * (2 + 2 * yh) * (eQ / Qh)) / Qh

/-- The drift allowance for `Y`. -/
noncomputable def DYr (Qh xh yh eX eY eQ : ℝ) : ℝ :=
  (2 * eX + 8 * (eQ / Qh) * xh + eY * (1 + 2 * yh + eY)
    + 2 * (eQ / Qh) * (yh + eY) * (1 + yh + eY)) / Qh

section Drift

variable {Q Qh xh yh eX eY eQ : ℝ}

/-- Upper drift of `X`: `S` is the expected number of removed vertices times `Q`. -/
theorem xdrift_up (hQh : 0 < Qh) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Qh + eQ) (heQ : 0 ≤ eQ)
    (heX : 0 ≤ eX) (heXx : eX ≤ xh) (heY : 0 ≤ eY) (hyh : 0 ≤ yh)
    {S ym : ℝ} (hym0 : 0 ≤ ym) (hym : yh - eY ≤ ym) (hS : (xh - eX) * (2 + 2 * ym) ≤ S) :
    Q * (xh * (2 + 2 * yh) / Qh) - S ≤ Q * DXr Qh xh yh eX eY eQ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = eQ / Qh := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg heQ hQh.le
  have heQκ : eQ = κ * Qh := by rw [hκ]; field_simp
  obtain ⟨A, hA⟩ : ∃ A, A = 2 + 2 * yh := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hxh : 0 ≤ xh := le_trans heX heXx
  -- `S ≥ S₁ ≥ 0` and `S₁ ≥ xh A - 2 xh eY - eX A`
  have hS1 : 0 ≤ (xh - eX) * (2 + 2 * ym) := mul_nonneg (by linarith) (by linarith)
  have hS2 : xh * A - 2 * xh * eY - eX * A ≤ (xh - eX) * (2 + 2 * ym) := by
    have h1 : (xh - eX) * (A - 2 * eY) ≤ (xh - eX) * (2 + 2 * ym) :=
      mul_le_mul_of_nonneg_left (by rw [hA]; linarith) (by linarith)
    nlinarith [mul_nonneg heX heY]
  -- `P = xh A - Qh DX`
  have hDX : Qh * DXr Qh xh yh eX eY eQ = 2 * A * eX + 8 * xh * eY + 8 * xh * A * κ := by
    rw [DXr, ← hκ, ← hA]
    field_simp
  obtain ⟨P, hP⟩ : ∃ P, P = xh * A - (2 * A * eX + 8 * xh * eY + 8 * xh * A * κ) := ⟨_, rfl⟩
  have hgoal : Q * P ≤ Qh * S := by
    by_cases hP0 : P ≤ 0
    · have h1 : Q * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQ0 hP0
      have h2 : 0 ≤ Qh * S := mul_nonneg hQh.le (le_trans hS1 hS)
      linarith
    · push Not at hP0
      have h1 : Q * P ≤ (Qh + eQ) * P := mul_le_mul_of_nonneg_right hQ hP0.le
      have h2 : (Qh + eQ) * P = Qh * ((1 + κ) * P) := by rw [heQκ]; ring
      have h3 : (1 + κ) * P ≤ xh * A - 2 * xh * eY - eX * A := by
        have h4 : κ * P ≤ κ * (xh * A) := by
          apply mul_le_mul_of_nonneg_left _ hκ0
          rw [hP]
          have := mul_nonneg hA0 heX
          have := mul_nonneg hxh heY
          have := mul_nonneg (mul_nonneg hxh hA0) hκ0
          linarith
        have h5 := mul_nonneg hA0 heX
        have h6 := mul_nonneg hxh heY
        have h7 := mul_nonneg (mul_nonneg hxh hA0) hκ0
        rw [hP] at h4 ⊢
        nlinarith
      have h4 : Qh * ((1 + κ) * P) ≤ Qh * S :=
        mul_le_mul_of_nonneg_left (h3.trans (hS2.trans hS)) hQh.le
      linarith
  -- translate back
  have h1 : Q * (xh * (2 + 2 * yh) / Qh) - Q * DXr Qh xh yh eX eY eQ = Q * P / Qh := by
    have h2 : DXr Qh xh yh eX eY eQ = (2 * A * eX + 8 * xh * eY + 8 * xh * A * κ) / Qh := by
      rw [← hDX]; field_simp
    rw [h2, hP, ← hA]
    field_simp
  have h2 : Q * P / Qh ≤ S := by
    rw [div_le_iff₀ hQh]
    linarith
  linarith

/-- Lower drift of `X`. -/
theorem xdrift_down (hQh : 0 < Qh) (hQ : Qh - eQ ≤ Q) (heQ : 0 ≤ eQ) (heQ2 : 2 * eQ ≤ Qh)
    (heX : 0 ≤ eX) (heXx : eX ≤ xh) (heY : 0 ≤ eY) (hyh : 0 ≤ yh)
    {S : ℝ} (hS : S ≤ (xh + eX) * (2 + 2 * (yh + eY))) :
    S - Q * (xh * (2 + 2 * yh) / Qh) ≤ Q * DXr Qh xh yh eX eY eQ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = eQ / Qh := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg heQ hQh.le
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ, div_le_iff₀ hQh]; linarith
  have heQκ : eQ = κ * Qh := by rw [hκ]; field_simp
  obtain ⟨A, hA⟩ : ∃ A, A = 2 + 2 * yh := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hxh : 0 ≤ xh := le_trans heX heXx
  have hDX : Qh * DXr Qh xh yh eX eY eQ = 2 * A * eX + 8 * xh * eY + 8 * xh * A * κ := by
    rw [DXr, ← hκ, ← hA]
    field_simp
  obtain ⟨T, hT⟩ : ∃ T, T = xh * A + (2 * A * eX + 8 * xh * eY + 8 * xh * A * κ) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    have := mul_nonneg hxh hA0
    have := mul_nonneg hA0 heX
    have := mul_nonneg hxh heY
    have := mul_nonneg (mul_nonneg hxh hA0) hκ0
    linarith
  -- `S ≤ xh A + eX A + 4 xh eY ≤ (1 - κ) T`
  have hS' : S ≤ xh * A + eX * A + 4 * xh * eY := by
    have h1 : (xh + eX) * (2 + 2 * (yh + eY)) = xh * A + eX * A + 2 * xh * eY + 2 * eX * eY := by
      rw [hA]; ring
    have h2 : 2 * eX * eY ≤ 2 * xh * eY := by
      have := mul_le_mul_of_nonneg_right heXx heY
      linarith
    linarith
  have hκT : κ * T ≤ A * eX + 4 * xh * eY + 5 * (xh * A * κ) := by
    have h5 := mul_nonneg hA0 heX
    have h6 := mul_nonneg hxh heY
    have h7 := mul_nonneg (mul_nonneg hxh hA0) hκ0
    have h8 : κ * (2 * A * eX) ≤ A * eX := by nlinarith
    have h9 : κ * (8 * xh * eY) ≤ 4 * xh * eY := by nlinarith
    have h10 : κ * (8 * xh * A * κ) ≤ 4 * (xh * A * κ) := by nlinarith
    rw [hT]
    nlinarith
  have hgoal : Qh * S ≤ Q * T := by
    have h1 : (Qh - eQ) * T ≤ Q * T := mul_le_mul_of_nonneg_right hQ hT0
    have h2 : (Qh - eQ) * T = Qh * (T - κ * T) := by rw [heQκ]; ring
    have h3 : S ≤ T - κ * T := by
      have h7 := mul_nonneg (mul_nonneg hxh hA0) hκ0
      rw [hT] at hκT ⊢
      linarith
    have h4 : Qh * S ≤ Qh * (T - κ * T) := mul_le_mul_of_nonneg_left h3 hQh.le
    linarith
  have h1 : Q * (xh * (2 + 2 * yh) / Qh) + Q * DXr Qh xh yh eX eY eQ = Q * T / Qh := by
    have h2 : DXr Qh xh yh eX eY eQ = (2 * A * eX + 8 * xh * eY + 8 * xh * A * κ) / Qh := by
      rw [← hDX]; field_simp
    rw [h2, hT, ← hA]
    field_simp
  have h2 : S ≤ Q * T / Qh := by
    rw [le_div_iff₀ hQh]
    linarith
  linarith

/-- `ym (1 + ym) ≥ yh (1 + yh) - eY (1 + 2 yh)` when `ym ≥ max (yh - eY) 0`. -/
theorem ylow_aux (heY : 0 ≤ eY) (hyh : 0 ≤ yh) {ym : ℝ} (hym0 : 0 ≤ ym) (hym : yh - eY ≤ ym) :
    yh * (1 + yh) - eY * (1 + 2 * yh) ≤ ym * (1 + ym) := by
  by_cases h : eY ≤ yh
  · have h1 : (yh - eY) * (1 + (yh - eY)) ≤ ym * (1 + ym) := by
      have h2 : 0 ≤ yh - eY := by linarith
      nlinarith
    nlinarith [sq_nonneg eY]
  · push Not at h
    have h1 : 0 ≤ ym * (1 + ym) := mul_nonneg hym0 (by linarith)
    nlinarith

/-- Upper drift of `Y`: `G` is the expected gain times `Q`, `Lo` the expected loss times `Q`. -/
theorem ydrift_up (hQh : 0 < Qh) (hQlo : Qh - eQ ≤ Q) (hQ : Q ≤ Qh + eQ) (heQ : 0 ≤ eQ)
    (heQ2 : 2 * eQ ≤ Qh) (heX : 0 ≤ eX) (heXx : eX ≤ xh) (heY : 0 ≤ eY) (hyh : 0 ≤ yh)
    {G Lo ym : ℝ} (hG : G ≤ 2 * (xh + eX)) (hym0 : 0 ≤ ym) (hym : yh - eY ≤ ym)
    (hLo : ym * (1 + ym) ≤ Lo) :
    (G - Lo) - Q * ((2 * xh - yh * (1 + yh)) / Qh) ≤ Q * DYr Qh xh yh eX eY eQ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = eQ / Qh := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg heQ hQh.le
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ, div_le_iff₀ hQh]; linarith
  have heQκ : eQ = κ * Qh := by rw [hκ]; field_simp
  have hxh : 0 ≤ xh := le_trans heX heXx
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = (yh + eY) * (1 + yh + eY) := ⟨_, rfl⟩
  have hL00 : 0 ≤ L0 := by rw [hL0]; exact mul_nonneg (by linarith) (by linarith)
  have hL0y : yh * (1 + yh) ≤ L0 := by
    rw [hL0]; nlinarith [mul_nonneg heY hyh, sq_nonneg eY]
  obtain ⟨Rp, hRp⟩ : ∃ Rp, Rp = 2 * xh + 2 * eX + 8 * κ * xh := ⟨_, rfl⟩
  obtain ⟨Rm, hRm⟩ : ∃ Rm, Rm = yh * (1 + yh) - eY * (1 + 2 * yh + eY) - 2 * κ * L0 := ⟨_, rfl⟩
  have hLo0 : 0 ≤ Lo := le_trans (mul_nonneg hym0 (by linarith)) hLo
  have hLo' : yh * (1 + yh) - eY * (1 + 2 * yh) ≤ Lo := (ylow_aux heY hyh hym0 hym).trans hLo
  have hDY : Qh * DYr Qh xh yh eX eY eQ
      = 2 * eX + 8 * κ * xh + eY * (1 + 2 * yh + eY) + 2 * κ * L0 := by
    rw [DYr, ← hκ, hL0]
    field_simp
  -- step 1: `Qh G ≤ Q Rp`
  have hRp0 : 0 ≤ Rp := by
    rw [hRp]
    have := mul_nonneg hκ0 hxh
    linarith
  have h1 : Qh * G ≤ Q * Rp := by
    have h2 : (Qh - eQ) * Rp ≤ Q * Rp := mul_le_mul_of_nonneg_right hQlo hRp0
    have h3 : (Qh - eQ) * Rp = Qh * ((1 - κ) * Rp) := by rw [heQκ]; ring
    have h4 : 2 * xh + 2 * eX ≤ (1 - κ) * Rp := by
      rw [hRp]
      have h5 := mul_nonneg hκ0 hxh
      have h6 : κ * eX ≤ κ * xh := mul_le_mul_of_nonneg_left heXx hκ0
      have h7 : κ * (κ * xh) ≤ 1 / 2 * (κ * xh) := mul_le_mul_of_nonneg_right hκ2 h5
      nlinarith
    have h5 : Qh * G ≤ Qh * ((1 - κ) * Rp) := mul_le_mul_of_nonneg_left (hG.trans (by linarith)) hQh.le
    linarith
  -- step 2: `Q Rm ≤ Qh Lo`
  have h2 : Q * Rm ≤ Qh * Lo := by
    by_cases hRm0 : Rm ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos hQ0 hRm0
      have := mul_nonneg hQh.le hLo0
      linarith
    · push Not at hRm0
      have h3 : Q * Rm ≤ (Qh + eQ) * Rm := mul_le_mul_of_nonneg_right hQ hRm0.le
      have h4 : (Qh + eQ) * Rm = Qh * ((1 + κ) * Rm) := by rw [heQκ]; ring
      have h5 : (1 + κ) * Rm ≤ yh * (1 + yh) - eY * (1 + 2 * yh) := by
        have h6 : κ * Rm ≤ κ * L0 := by
          apply mul_le_mul_of_nonneg_left _ hκ0
          rw [hRm]
          have := mul_nonneg hκ0 hL00
          have := mul_nonneg heY (by linarith : 0 ≤ 1 + 2 * yh + eY)
          linarith
        have h7 := mul_nonneg hκ0 hL00
        have h8 : 0 ≤ eY * eY := mul_nonneg heY heY
        rw [hRm] at h6 ⊢
        nlinarith
      have h6 : Qh * ((1 + κ) * Rm) ≤ Qh * Lo := mul_le_mul_of_nonneg_left (h5.trans hLo') hQh.le
      linarith
  have h3 : Q * ((2 * xh - yh * (1 + yh)) / Qh) + Q * DYr Qh xh yh eX eY eQ = Q * (Rp - Rm) / Qh := by
    have h4 : DYr Qh xh yh eX eY eQ
        = (2 * eX + 8 * κ * xh + eY * (1 + 2 * yh + eY) + 2 * κ * L0) / Qh := by
      rw [← hDY]; field_simp
    rw [h4, hRp, hRm]
    field_simp
    ring
  have h4 : G - Lo ≤ Q * (Rp - Rm) / Qh := by
    rw [le_div_iff₀ hQh]
    nlinarith
  linarith

/-- Lower drift of `Y`. -/
theorem ydrift_down (hQh : 0 < Qh) (hQlo : Qh - eQ ≤ Q) (hQ : Q ≤ Qh + eQ) (heQ : 0 ≤ eQ)
    (heQ2 : 2 * eQ ≤ Qh) (heX : 0 ≤ eX) (heXx : eX ≤ xh) (heY : 0 ≤ eY) (hyh : 0 ≤ yh)
    {G Lo : ℝ} (hG : 2 * (xh - eX) ≤ G) (hLo : Lo ≤ (yh + eY) * (1 + yh + eY)) :
    Q * ((2 * xh - yh * (1 + yh)) / Qh) - (G - Lo) ≤ Q * DYr Qh xh yh eX eY eQ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = eQ / Qh := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg heQ hQh.le
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ, div_le_iff₀ hQh]; linarith
  have heQκ : eQ = κ * Qh := by rw [hκ]; field_simp
  have hxh : 0 ≤ xh := le_trans heX heXx
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = (yh + eY) * (1 + yh + eY) := ⟨_, rfl⟩
  have hL00 : 0 ≤ L0 := by rw [hL0]; exact mul_nonneg (by linarith) (by linarith)
  have hG0 : 0 ≤ G := le_trans (by linarith) hG
  rw [← hL0] at hLo
  have hDY : Qh * DYr Qh xh yh eX eY eQ
      = 2 * eX + 8 * κ * xh + eY * (1 + 2 * yh + eY) + 2 * κ * L0 := by
    rw [DYr, ← hκ, hL0]
    field_simp
  obtain ⟨Rp, hRp⟩ : ∃ Rp, Rp = 2 * xh - 2 * eX - 8 * κ * xh := ⟨_, rfl⟩
  -- step 1: `Q Rp ≤ Qh G`
  have h1 : Q * Rp ≤ Qh * G := by
    by_cases hRp0 : Rp ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos hQ0 hRp0
      have := mul_nonneg hQh.le hG0
      linarith
    · push Not at hRp0
      have h3 : Q * Rp ≤ (Qh + eQ) * Rp := mul_le_mul_of_nonneg_right hQ hRp0.le
      have h4 : (Qh + eQ) * Rp = Qh * ((1 + κ) * Rp) := by rw [heQκ]; ring
      have h5 : (1 + κ) * Rp ≤ 2 * (xh - eX) := by
        have h6 := mul_nonneg hκ0 hxh
        have h7 := mul_nonneg hκ0 heX
        have h8 : 0 ≤ κ * (κ * xh) := mul_nonneg hκ0 h6
        rw [hRp]
        nlinarith
      have h6 : Qh * ((1 + κ) * Rp) ≤ Qh * G := mul_le_mul_of_nonneg_left (h5.trans hG) hQh.le
      linarith
  -- step 2: `Qh Lo ≤ Q (L0 + 2 κ L0)`
  have h2 : Qh * Lo ≤ Q * (L0 + 2 * κ * L0) := by
    have hR0 : 0 ≤ L0 + 2 * κ * L0 := by
      have := mul_nonneg hκ0 hL00
      linarith
    have h3 : (Qh - eQ) * (L0 + 2 * κ * L0) ≤ Q * (L0 + 2 * κ * L0) :=
      mul_le_mul_of_nonneg_right hQlo hR0
    have h4 : (Qh - eQ) * (L0 + 2 * κ * L0) = Qh * ((1 - κ) * (1 + 2 * κ) * L0) := by
      rw [heQκ]; ring
    have h5 : L0 ≤ (1 - κ) * (1 + 2 * κ) * L0 := by
      have h6 : 1 ≤ (1 - κ) * (1 + 2 * κ) := by nlinarith
      nlinarith
    have h6 : Qh * Lo ≤ Qh * ((1 - κ) * (1 + 2 * κ) * L0) :=
      mul_le_mul_of_nonneg_left (hLo.trans h5) hQh.le
    linarith
  have h3 : Q * ((2 * xh - yh * (1 + yh)) / Qh) - Q * DYr Qh xh yh eX eY eQ
      = Q * (Rp - (L0 + 2 * κ * L0)) / Qh := by
    have h4 : DYr Qh xh yh eX eY eQ
        = (2 * eX + 8 * κ * xh + eY * (1 + 2 * yh + eY) + 2 * κ * L0) / Qh := by
      rw [← hDY]; field_simp
    rw [h4, hRp, hL0]
    field_simp
    ring
  have h4 : Q * (Rp - (L0 + 2 * κ * L0)) / Qh ≤ G - Lo := by
    rw [div_le_iff₀ hQh]
    nlinarith
  linarith

end Drift

end TFP
end Erdos1182

end
