/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Step
public import Erdos1182.MartReal

/-!
# One-step exponential supermartingale inequalities for `X` and `Y`

`GoodAt J …` bundles the bounds satisfied by a good state. For an open pair `uv` we bound the
exponential moments of the one-step change of `X(u,v)` and `Y(u,v)` (minus the change of the
trajectory and the drift allowance), in both directions.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

/-- The bounds satisfied by a good state `J` at a step where the trajectory is `(Qh, xh, yh)` and
the allowed errors are `(eX, eY, eQ)`. -/
structure GoodAt (J : Finset (Sym2 (Fin N))) (Qh xh yh eX eY eQ Dm Zm : ℝ) : Prop where
  tf : TF J
  hQ : |((openSet J).card : ℝ) - Qh| ≤ eQ
  hX : ∀ a b, Op J a b → |((Xset J a b).card : ℝ) - xh| ≤ eX
  hY : ∀ a b, Op J a b → |((Yset J a b).card : ℝ) - yh| ≤ eY
  hD : ∀ a, ((nb J a).card : ℝ) ≤ Dm
  hZ : ∀ a b, a ≠ b → ((cod J a b).card : ℝ) ≤ Zm
  Qh_pos : 0 < Qh
  eQ0 : 0 ≤ eQ
  eQ2 : 2 * eQ ≤ Qh
  eX0 : 0 ≤ eX
  eXx : eX ≤ xh
  eY0 : 0 ≤ eY
  yh0 : 0 ≤ yh

theorem mXset_iff {J : Finset (Sym2 (Fin N))} {u v w : Fin N} :
    w ∈ Xset J u v ↔ Op J u w ∧ Op J v w := by
  classical
  simp [Xset]

theorem mYset_iff {J : Finset (Sym2 (Fin N))} {u v w : Fin N} :
    w ∈ Yset J u v ↔ (s(u, w) ∈ J ∧ Op J v w) ∨ (Op J u w ∧ s(v, w) ∈ J) := by
  classical
  simp [Yset]

section

variable {J : Finset (Sym2 (Fin N))} {Qh xh yh eX eY eQ Dm Zm : ℝ}

theorem GoodAt.Q_lower (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) :
    Qh - eQ ≤ ((openSet J).card : ℝ) := by
  have := (abs_le.mp h.hQ).1
  linarith

theorem GoodAt.Q_upper (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) :
    ((openSet J).card : ℝ) ≤ Qh + eQ := by
  have := (abs_le.mp h.hQ).2
  linarith

theorem GoodAt.Q_pos (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) :
    0 < ((openSet J).card : ℝ) := by
  have h1 := h.Q_lower
  have h2 := h.eQ2
  have h3 := h.Qh_pos
  have h4 := h.eQ0
  linarith

theorem GoodAt.Q_ge_half (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) :
    Qh / 2 ≤ ((openSet J).card : ℝ) := by
  have h1 := h.Q_lower
  have h2 := h.eQ2
  linarith

theorem GoodAt.Y_lower (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {a b : Fin N} (hab : Op J a b) :
    max (yh - eY) 0 ≤ ((Yset J a b).card : ℝ) := by
  have := (abs_le.mp (h.hY a b hab)).1
  exact max_le (by linarith) (Nat.cast_nonneg _)

theorem GoodAt.Y_upper (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {a b : Fin N} (hab : Op J a b) :
    ((Yset J a b).card : ℝ) ≤ yh + eY := by
  have := (abs_le.mp (h.hY a b hab)).2
  linarith

theorem GoodAt.X_lower (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {a b : Fin N} (hab : Op J a b) :
    xh - eX ≤ ((Xset J a b).card : ℝ) := by
  have := (abs_le.mp (h.hX a b hab)).1
  linarith

theorem GoodAt.X_upper (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {a b : Fin N} (hab : Op J a b) :
    ((Xset J a b).card : ℝ) ≤ xh + eX := by
  have := (abs_le.mp (h.hX a b hab)).2
  linarith

/-- The total number of removals `S = ∑_e r_e` (as a real number). -/
noncomputable def sumR (J : Finset (Sym2 (Fin N))) (u v : Fin N) : ℝ :=
  ∑ e ∈ openSet J, ((Xset J u v \ Xset (insert e J) u v).card : ℝ)

theorem GoodAt.sumR_eq (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    sumR J u v = ∑ w ∈ Xset J u v, (2 + ((Yset J u w).card : ℝ) + (Yset J v w).card) := by
  have h1 := sum_Xset_removed h.tf huv
  unfold sumR
  exact_mod_cast h1

theorem GoodAt.sumR_ge (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    (xh - eX) * (2 + 2 * max (yh - eY) 0) ≤ sumR J u v := by
  rw [h.sumR_eq huv]
  have h1 : ∑ _w ∈ Xset J u v, (2 + 2 * max (yh - eY) 0)
      ≤ ∑ w ∈ Xset J u v, (2 + ((Yset J u w).card : ℝ) + (Yset J v w).card) := by
    refine sum_le_sum fun w hw => ?_
    obtain ⟨h1, h2⟩ := mXset_iff.mp hw
    have := h.Y_lower h1
    have := h.Y_lower h2
    linarith
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) ≤ 2 + 2 * max (yh - eY) 0 := by
    have := le_max_right (yh - eY) 0
    linarith
  have h3 := mul_le_mul_of_nonneg_right (h.X_lower huv) h2
  linarith

theorem GoodAt.sumR_le (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    sumR J u v ≤ (xh + eX) * (2 + 2 * (yh + eY)) := by
  rw [h.sumR_eq huv]
  have h1 : ∑ w ∈ Xset J u v, (2 + ((Yset J u w).card : ℝ) + (Yset J v w).card)
      ≤ ∑ _w ∈ Xset J u v, (2 + 2 * (yh + eY)) := by
    refine sum_le_sum fun w hw => ?_
    obtain ⟨h1, h2⟩ := mXset_iff.mp hw
    have := h.Y_upper h1
    have := h.Y_upper h2
    linarith
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) ≤ 2 + 2 * (yh + eY) := by
    have := h.yh0
    have := h.eY0
    linarith
  have h3 := mul_le_mul_of_nonneg_right (h.X_upper huv) h2
  linarith

/-- One removal count is at most `2 + 2 Dm`. -/
theorem GoodAt.removed_le (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) (u v : Fin N)
    {e : Sym2 (Fin N)} (he : e ∈ openSet J) :
    ((Xset J u v \ Xset (insert e J) u v).card : ℝ) ≤ 2 + 2 * Dm := by
  classical
  obtain ⟨a, b, rfl, hab⟩ := exists_of_mem_openSet he
  have h1 := card_le_card (Xset_removed_subset hab u v)
  have h2 : (insert a (insert b (nb J a ∪ nb J b))).card ≤ 2 + ((nb J a).card + (nb J b).card) := by
    calc (insert a (insert b (nb J a ∪ nb J b))).card
        ≤ (insert b (nb J a ∪ nb J b)).card + 1 := card_insert_le _ _
      _ ≤ ((nb J a ∪ nb J b).card + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ (((nb J a).card + (nb J b).card) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) 1) 1
      _ = 2 + ((nb J a).card + (nb J b).card) := by ring
  have h3 : ((Xset J u v \ Xset (insert s(a, b) J) u v).card : ℝ)
      ≤ 2 + (((nb J a).card : ℝ) + (nb J b).card) := by exact_mod_cast h1.trans h2
  have := h.hD a
  have := h.hD b
  linarith

theorem GoodAt.Dm_nonneg (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) (a : Fin N) : 0 ≤ Dm :=
  le_trans (Nat.cast_nonneg _) (h.hD a)

/-- Second moment of the removal counts. -/
theorem GoodAt.sum_removed_sq_le (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N}
    (huv : Op J u v) :
    ∑ e ∈ openSet J, ((Xset J u v \ Xset (insert e J) u v).card : ℝ) ^ 2
      ≤ (2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))) := by
  have h1 : ∑ e ∈ openSet J, ((Xset J u v \ Xset (insert e J) u v).card : ℝ) ^ 2
      ≤ ∑ e ∈ openSet J, (2 + 2 * Dm) * ((Xset J u v \ Xset (insert e J) u v).card : ℝ) := by
    refine sum_le_sum fun e he => ?_
    have h2 := h.removed_le u v he
    have h3 : (0 : ℝ) ≤ ((Xset J u v \ Xset (insert e J) u v).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [← mul_sum] at h1
  have h2 : (0 : ℝ) ≤ 2 + 2 * Dm := by
    have := h.Dm_nonneg u
    linarith
  have h3 := mul_le_mul_of_nonneg_left (h.sumR_le huv) h2
  unfold sumR at h3
  linarith

/-- The change of `X` in one step. -/
theorem card_Xset_insert (J : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) (u v : Fin N) :
    ((Xset (insert e J) u v).card : ℝ) - (Xset J u v).card
      = -((Xset J u v \ Xset (insert e J) u v).card : ℝ) := by
  have h1 := card_sdiff_add_card_eq_card (Xset_insert_subset J e u v)
  have h2 : (((Xset J u v \ Xset (insert e J) u v).card : ℝ)) + (Xset (insert e J) u v).card
      = (Xset J u v).card := by exact_mod_cast h1
  linarith

theorem GoodAt.xh_nonneg (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) : 0 ≤ xh :=
  le_trans h.eX0 h.eXx

theorem GoodAt.DXr_nonneg (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) :
    0 ≤ DXr Qh xh yh eX eY eQ := by
  unfold DXr
  have h1 := h.xh_nonneg
  have h2 := h.yh0
  have h3 := h.eX0
  have h4 := h.eY0
  have h5 : 0 ≤ eQ / Qh := div_nonneg h.eQ0 h.Qh_pos.le
  apply div_nonneg _ h.Qh_pos.le
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (2 + 2 * yh)) h3
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) h1) h4
  have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) h1)
    (by linarith : (0 : ℝ) ≤ 2 + 2 * yh)) h5
  linarith

theorem GoodAt.c0_nonneg (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) :
    0 ≤ xh * (2 + 2 * yh) / Qh := by
  have h1 := h.xh_nonneg
  have h2 := h.yh0
  exact div_nonneg (mul_nonneg h1 (by linarith)) h.Qh_pos.le

/-- Common bound for the second moment of the `X`-increments. -/
theorem GoodAt.X_var (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v)
    {vX c : ℝ} (hc : |c| ≤ xh * (2 + 2 * yh) / Qh + DXr Qh xh yh eX eY eQ)
    (hv : 4 * (2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))) / Qh
          + 2 * (xh * (2 + 2 * yh) / Qh + DXr Qh xh yh eX eY eQ) ^ 2 ≤ vX)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    ∑ e ∈ openSet J, (sgn * ((Xset J u v \ Xset (insert e J) u v).card : ℝ) + c) ^ 2
      ≤ (openSet J).card * vX := by
  obtain ⟨B, hB⟩ : ∃ B, B = xh * (2 + 2 * yh) / Qh + DXr Qh xh yh eX eY eQ := ⟨_, rfl⟩
  rw [← hB] at hc hv
  have hB0 : 0 ≤ B := le_trans (abs_nonneg c) hc
  have hc2 : c ^ 2 ≤ B ^ 2 := by
    have := abs_le.mp hc
    nlinarith
  have h1 : ∑ e ∈ openSet J, (sgn * ((Xset J u v \ Xset (insert e J) u v).card : ℝ) + c) ^ 2
      ≤ ∑ e ∈ openSet J, (2 * ((Xset J u v \ Xset (insert e J) u v).card : ℝ) ^ 2 + 2 * B ^ 2) := by
    refine sum_le_sum fun e _ => ?_
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((Xset J u v \ Xset (insert e J) u v).card : ℝ) := ⟨_, rfl⟩
    rw [← hr]
    have h2 : (sgn * r) ^ 2 = r ^ 2 := by rw [mul_pow, hsgn, one_mul]
    nlinarith [sq_nonneg (sgn * r - c)]
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h1
  have h2 := h.sum_removed_sq_le huv
  have hW0 : 0 ≤ (2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))) := by
    have := h.Dm_nonneg u
    have := h.xh_nonneg
    have := h.eX0
    have := h.yh0
    have := h.eY0
    exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  obtain ⟨Wv, hWv⟩ : ∃ Wv, Wv = (2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))) := ⟨_, rfl⟩
  rw [← hWv] at h2 hW0
  have hv' : 4 * Wv / Qh + 2 * B ^ 2 ≤ vX := by
    rw [hWv]
    have h3 : 4 * ((2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))))
        = 4 * (2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))) := by ring
    rw [h3]
    exact hv
  have hQ := h.Q_ge_half
  have hQh := h.Qh_pos
  -- `2 Wv ≤ Q * (4 Wv / Qh)`
  have h3 : 2 * Wv ≤ (openSet J).card * (4 * Wv / Qh) := by
    have h4 : (openSet J).card * (4 * Wv / Qh) = ((openSet J).card / Qh) * (4 * Wv) := by
      field_simp
    rw [h4]
    have h5 : (1 : ℝ) / 2 ≤ (openSet J).card / Qh := by
      rw [le_div_iff₀ hQh]
      linarith
    nlinarith
  have hQ0 : (0 : ℝ) ≤ (openSet J).card := Nat.cast_nonneg _
  calc ∑ e ∈ openSet J, (sgn * ((Xset J u v \ Xset (insert e J) u v).card : ℝ) + c) ^ 2
      ≤ 2 * ∑ e ∈ openSet J, ((Xset J u v \ Xset (insert e J) u v).card : ℝ) ^ 2
          + (openSet J).card * (2 * B ^ 2) := h1
    _ ≤ 2 * Wv + (openSet J).card * (2 * B ^ 2) := by linarith
    _ ≤ (openSet J).card * (4 * Wv / Qh) + (openSet J).card * (2 * B ^ 2) := by linarith
    _ = (openSet J).card * (4 * Wv / Qh + 2 * B ^ 2) := by ring
    _ ≤ (openSet J).card * vX := mul_le_mul_of_nonneg_left hv' hQ0

/-- **Upper deviation of `X`**, one step. -/
theorem GoodAt.exp_X_up (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v)
    {lam vX : ℝ} (hlam : 0 ≤ lam) (hc : lam * (xh * (2 + 2 * yh) / Qh) ≤ 1)
    (hv : 4 * (2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))) / Qh
          + 2 * (xh * (2 + 2 * yh) / Qh + DXr Qh xh yh eX eY eQ) ^ 2 ≤ vX) :
    ∑ e ∈ openSet J, Real.exp (lam * ((((Xset (insert e J) u v).card : ℝ) - (Xset J u v).card)
        + xh * (2 + 2 * yh) / Qh - DXr Qh xh yh eX eY eQ))
      ≤ (openSet J).card * Real.exp (lam ^ 2 * vX) := by
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = xh * (2 + 2 * yh) / Qh := ⟨_, rfl⟩
  obtain ⟨DX, hDX⟩ : ∃ DX, DX = DXr Qh xh yh eX eY eQ := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; exact h.c0_nonneg
  have hDX0 : 0 ≤ DX := by rw [hDX]; exact h.DXr_nonneg
  rw [← hc0] at hc hv ⊢
  rw [← hDX] at hv ⊢
  have key := sum_exp_le (openSet J) (openSet J)
    (fun e => lam * (-((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (c0 - DX)))
    (lam ^ 2 * vX) (Subset.refl _) ?_ ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) key
    rw [card_Xset_insert]
    ring_nf
  · intro e _
    have h1 : (0 : ℝ) ≤ ((Xset J u v \ Xset (insert e J) u v).card : ℝ) := Nat.cast_nonneg _
    have h2 : -((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (c0 - DX) ≤ c0 := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left h2 hlam) hc
  · rw [← mul_sum, sum_add_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul]
    have h1 := xdrift_up h.Qh_pos (Nat.cast_nonneg _) h.Q_upper h.eQ0 h.eX0 h.eXx h.eY0 h.yh0
      (le_max_right (yh - eY) 0) (le_max_left (yh - eY) 0) (h.sumR_ge huv)
    rw [← hc0, ← hDX] at h1
    unfold sumR at h1
    apply mul_nonpos_of_nonneg_of_nonpos hlam
    linarith
  · have h1 := h.X_var huv (c := c0 - DX) (vX := vX) (by
      rw [← hc0, ← hDX, abs_le]
      constructor <;> linarith) (by rw [← hc0, ← hDX]; exact hv) (-1) (by norm_num)
    calc ∑ e ∈ openSet J,
          (lam * (-((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (c0 - DX))) ^ 2
        = lam ^ 2 * ∑ e ∈ openSet J,
            (-1 * ((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (c0 - DX)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
      _ ≤ lam ^ 2 * ((openSet J).card * vX) := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
      _ = (openSet J).card * (lam ^ 2 * vX) := by ring

/-- **Lower deviation of `X`**, one step. -/
theorem GoodAt.exp_X_down (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N}
    (huv : Op J u v) {lam vX : ℝ} (hlam : 0 ≤ lam) (hc : lam * (2 + 2 * Dm) ≤ 1)
    (hv : 4 * (2 + 2 * Dm) * ((xh + eX) * (2 + 2 * (yh + eY))) / Qh
          + 2 * (xh * (2 + 2 * yh) / Qh + DXr Qh xh yh eX eY eQ) ^ 2 ≤ vX) :
    ∑ e ∈ openSet J, Real.exp (lam * (-(((Xset (insert e J) u v).card : ℝ) - (Xset J u v).card)
        - xh * (2 + 2 * yh) / Qh - DXr Qh xh yh eX eY eQ))
      ≤ (openSet J).card * Real.exp (lam ^ 2 * vX) := by
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = xh * (2 + 2 * yh) / Qh := ⟨_, rfl⟩
  obtain ⟨DX, hDX⟩ : ∃ DX, DX = DXr Qh xh yh eX eY eQ := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; exact h.c0_nonneg
  have hDX0 : 0 ≤ DX := by rw [hDX]; exact h.DXr_nonneg
  rw [← hc0] at hv ⊢
  rw [← hDX] at hv ⊢
  have key := sum_exp_le (openSet J) (openSet J)
    (fun e => lam * (((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (-c0 - DX)))
    (lam ^ 2 * vX) (Subset.refl _) ?_ ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) key
    rw [card_Xset_insert]
    ring_nf
  · intro e he
    have h1 := h.removed_le u v he
    have h2 : ((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (-c0 - DX) ≤ 2 + 2 * Dm := by
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h2 hlam) hc
  · rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    have h1 := xdrift_down h.Qh_pos h.Q_lower h.eQ0 h.eQ2 h.eX0 h.eXx h.eY0 h.yh0
      (h.sumR_le huv)
    rw [← hc0, ← hDX] at h1
    unfold sumR at h1
    apply mul_nonpos_of_nonneg_of_nonpos hlam
    linarith
  · have h1 := h.X_var huv (c := -c0 - DX) (vX := vX) (by
      rw [← hc0, ← hDX, abs_le]
      constructor <;> linarith) (by rw [← hc0, ← hDX]; exact hv) 1 (by norm_num)
    calc ∑ e ∈ openSet J,
          (lam * (((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (-c0 - DX))) ^ 2
        = lam ^ 2 * ∑ e ∈ openSet J,
            (1 * ((Xset J u v \ Xset (insert e J) u v).card : ℝ) + (-c0 - DX)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
      _ ≤ lam ^ 2 * ((openSet J).card * vX) := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
      _ = (openSet J).card * (lam ^ 2 * vX) := by ring

/- ## `Y` -/

theorem card_sub_card' {α : Type*} [DecidableEq α] (A B : Finset α) :
    (B.card : ℝ) - A.card = ((B \ A).card : ℝ) - (A \ B).card := by
  have h1 := card_sdiff_add_card_inter B A
  have h2 := card_sdiff_add_card_inter A B
  rw [inter_comm] at h2
  have h1' : (((B \ A).card : ℝ)) + (B ∩ A).card = B.card := by exact_mod_cast h1
  have h2' : (((A \ B).card : ℝ)) + (B ∩ A).card = A.card := by exact_mod_cast h2
  linarith

theorem GoodAt.DYr_nonneg (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) :
    0 ≤ DYr Qh xh yh eX eY eQ := by
  unfold DYr
  have h1 := h.xh_nonneg
  have h2 := h.yh0
  have h3 := h.eX0
  have h4 := h.eY0
  have h5 : 0 ≤ eQ / Qh := div_nonneg h.eQ0 h.Qh_pos.le
  apply div_nonneg _ h.Qh_pos.le
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) h5) h1
  have := mul_nonneg h4 (by linarith : (0 : ℝ) ≤ 1 + 2 * yh + eY)
  have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h5)
    (by linarith : (0 : ℝ) ≤ yh + eY)) (by linarith : (0 : ℝ) ≤ 1 + yh + eY)
  linarith

/-- Total gains and losses of `Y(u,v)` over all open choices (as real numbers). -/
noncomputable def sumG (J : Finset (Sym2 (Fin N))) (u v : Fin N) : ℝ :=
  ∑ e ∈ openSet J, ((Yset (insert e J) u v \ Yset J u v).card : ℝ)

noncomputable def sumL (J : Finset (Sym2 (Fin N))) (u v : Fin N) : ℝ :=
  ∑ e ∈ openSet J, ((Yset J u v \ Yset (insert e J) u v).card : ℝ)

theorem GoodAt.sumG_eq (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    sumG J u v = 2 * ((Xset J u v).card : ℝ) := by
  have h1 := sum_Yset_gained h.tf huv
  unfold sumG
  exact_mod_cast h1

theorem GoodAt.sumL_eq (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    sumL J u v = ∑ w ∈ Yset J u v, (1 + (Ys J (partner J u v w) : ℝ)) := by
  have h1 := sum_Yset_lost h.tf huv
  unfold sumL
  exact_mod_cast h1

theorem GoodAt.Ys_partner_bounds (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v w : Fin N}
    (hw : w ∈ Yset J u v) :
    max (yh - eY) 0 ≤ (Ys J (partner J u v w) : ℝ) ∧ (Ys J (partner J u v w) : ℝ) ≤ yh + eY := by
  obtain ⟨a, b, hab, hop⟩ := exists_of_mem_openSet (partner_mem_openSet hw)
  rw [hab, Ys_mk]
  exact ⟨h.Y_lower hop, h.Y_upper hop⟩

theorem GoodAt.sumL_ge (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    max (yh - eY) 0 * (1 + max (yh - eY) 0) ≤ sumL J u v := by
  rw [h.sumL_eq huv]
  have hm0 : (0 : ℝ) ≤ max (yh - eY) 0 := le_max_right _ _
  have h1 : ∑ _w ∈ Yset J u v, (1 + max (yh - eY) 0)
      ≤ ∑ w ∈ Yset J u v, (1 + (Ys J (partner J u v w) : ℝ)) := by
    refine sum_le_sum fun w hw => ?_
    have := (h.Ys_partner_bounds hw).1
    linarith
  rw [sum_const, nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_right (h.Y_lower huv) (by linarith : (0 : ℝ) ≤ 1 + max (yh - eY) 0)
  linarith

theorem GoodAt.sumL_le (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    sumL J u v ≤ (yh + eY) * (1 + yh + eY) := by
  rw [h.sumL_eq huv]
  have h1 : ∑ w ∈ Yset J u v, (1 + (Ys J (partner J u v w) : ℝ))
      ≤ ∑ _w ∈ Yset J u v, (1 + (yh + eY)) := by
    refine sum_le_sum fun w hw => ?_
    have := (h.Ys_partner_bounds hw).2
    linarith
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) ≤ 1 + (yh + eY) := by
    have := h.yh0
    have := h.eY0
    linarith
  have h3 := mul_le_mul_of_nonneg_right (h.Y_upper huv) h2
  nlinarith

theorem GoodAt.gained_le (_h : GoodAt J Qh xh yh eX eY eQ Dm Zm) (u v : Fin N)
    {e : Sym2 (Fin N)} (he : e ∈ openSet J) :
    ((Yset (insert e J) u v \ Yset J u v).card : ℝ) ≤ 2 := by
  obtain ⟨a, b, rfl, hab⟩ := exists_of_mem_openSet he
  exact_mod_cast Yset_gained_card_le hab u v

theorem GoodAt.Zm_nonneg (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v) :
    0 ≤ Zm :=
  le_trans (Nat.cast_nonneg _) (h.hZ u v huv.1)

theorem GoodAt.lost_le (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v)
    {e : Sym2 (Fin N)} (he : e ∈ openSet J) (hne : e ≠ s(u, v)) :
    ((Yset J u v \ Yset (insert e J) u v).card : ℝ) ≤ 2 + Zm := by
  obtain ⟨a, b, rfl, hab⟩ := exists_of_mem_openSet he
  have hZ0 := h.Zm_nonneg huv
  have hZ : ∀ x y : Fin N, x ≠ y → (cod J x y).card ≤ ⌊Zm⌋₊ :=
    fun x y hxy => Nat.le_floor (h.hZ x y hxy)
  have h1 := Yset_lost_card_le h.tf hab huv hne hZ
  have h2 : ((Yset J u v \ Yset (insert s(a, b) J) u v).card : ℝ) ≤ 2 + (⌊Zm⌋₊ : ℝ) := by
    exact_mod_cast h1
  have h3 := Nat.floor_le hZ0
  linarith

theorem GoodAt.lost_le_Y (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v)
    (e : Sym2 (Fin N)) :
    ((Yset J u v \ Yset (insert e J) u v).card : ℝ) ≤ yh + eY := by
  have h1 : ((Yset J u v \ Yset (insert e J) u v).card : ℝ) ≤ (Yset J u v).card := by
    exact_mod_cast card_le_card sdiff_subset
  exact h1.trans (h.Y_upper huv)

/-- Second moment of the losses. -/
theorem GoodAt.sum_lost_sq_le (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N}
    (huv : Op J u v) :
    ∑ e ∈ openSet J, ((Yset J u v \ Yset (insert e J) u v).card : ℝ) ^ 2
      ≤ (2 + Zm) * ((yh + eY) * (1 + yh + eY)) + (yh + eY) ^ 2 := by
  classical
  have hZ0 := h.Zm_nonneg huv
  have hmem : s(u, v) ∈ openSet J := mk_mem_openSet.mpr huv
  have hY0 : (0 : ℝ) ≤ yh + eY := by
    have := h.yh0
    have := h.eY0
    linarith
  have h1 : ∀ e ∈ openSet J, ((Yset J u v \ Yset (insert e J) u v).card : ℝ) ^ 2
      ≤ (2 + Zm) * ((Yset J u v \ Yset (insert e J) u v).card : ℝ)
        + (if e = s(u, v) then (yh + eY) ^ 2 else 0) := by
    intro e he
    have h0 : (0 : ℝ) ≤ ((Yset J u v \ Yset (insert e J) u v).card : ℝ) := Nat.cast_nonneg _
    by_cases hne : e = s(u, v)
    · rw [ite_eq_left hne]
      have h2 := h.lost_le_Y huv e
      have h3 : (0 : ℝ) ≤ (2 + Zm) * ((Yset J u v \ Yset (insert e J) u v).card : ℝ) :=
        mul_nonneg (by linarith) h0
      nlinarith
    · rw [ite_eq_right hne, add_zero]
      have h2 := h.lost_le huv he hne
      nlinarith
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' (openSet J) s(u, v), ite_eq_left hmem] at h2
  have h3 := mul_le_mul_of_nonneg_left (h.sumL_le huv) (by linarith : (0 : ℝ) ≤ 2 + Zm)
  unfold sumL at h3
  linarith

/-- Common bound for the second moment of the `Y`-increments. -/
theorem GoodAt.Y_var (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v)
    {vY c B : ℝ} (hc : |c| ≤ B)
    (hv : 2 * (12 * (xh + eX) + 3 * ((2 + Zm) * ((yh + eY) * (1 + yh + eY)) + (yh + eY) ^ 2)) / Qh
          + 3 * B ^ 2 ≤ vY)
    (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    ∑ e ∈ openSet J, (sgn * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
        - (Yset J u v \ Yset (insert e J) u v).card) + c) ^ 2
      ≤ (openSet J).card * vY := by
  have hc2 : c ^ 2 ≤ B ^ 2 := by
    have := abs_le.mp hc
    have hB0 : 0 ≤ B := le_trans (abs_nonneg c) hc
    nlinarith
  have h1 : ∑ e ∈ openSet J, (sgn * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
        - (Yset J u v \ Yset (insert e J) u v).card) + c) ^ 2
      ≤ ∑ e ∈ openSet J, (6 * ((Yset (insert e J) u v \ Yset J u v).card : ℝ)
          + 3 * ((Yset J u v \ Yset (insert e J) u v).card : ℝ) ^ 2 + 3 * B ^ 2) := by
    refine sum_le_sum fun e he => ?_
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ((Yset (insert e J) u v \ Yset J u v).card : ℝ) := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ((Yset J u v \ Yset (insert e J) u v).card : ℝ) := ⟨_, rfl⟩
    have hg2 : g ≤ 2 := by rw [hg]; exact h.gained_le u v he
    have hg0 : 0 ≤ g := by rw [hg]; exact Nat.cast_nonneg _
    rw [← hg, ← hl]
    have h2 : (sgn * (g - l) + c) ^ 2 ≤ 3 * g ^ 2 + 3 * l ^ 2 + 3 * c ^ 2 := by
      have h3 : (sgn * (g - l)) ^ 2 = (g - l) ^ 2 := by rw [mul_pow, hsgn, one_mul]
      nlinarith [sq_nonneg (sgn * (g - l) - c), sq_nonneg (g + l), sq_nonneg (sgn * g - c),
        sq_nonneg (sgn * l + c), sq_nonneg (g - l)]
    have h4 : g ^ 2 ≤ 2 * g := by nlinarith
    linarith
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at h1
  have hG : ∑ e ∈ openSet J, ((Yset (insert e J) u v \ Yset J u v).card : ℝ)
      ≤ 2 * (xh + eX) := by
    have h2 := h.sumG_eq huv
    unfold sumG at h2
    rw [h2]
    have := h.X_upper huv
    linarith
  have hL := h.sum_lost_sq_le huv
  obtain ⟨Wv, hWv⟩ : ∃ Wv, Wv = 12 * (xh + eX)
      + 3 * ((2 + Zm) * ((yh + eY) * (1 + yh + eY)) + (yh + eY) ^ 2) := ⟨_, rfl⟩
  rw [← hWv] at hv
  have hW0 : 0 ≤ Wv := by
    rw [hWv]
    have := h.xh_nonneg
    have := h.eX0
    have := h.yh0
    have := h.eY0
    have := h.Zm_nonneg huv
    have h5 : 0 ≤ (2 + Zm) * ((yh + eY) * (1 + yh + eY)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have h6 : 0 ≤ (yh + eY) ^ 2 := sq_nonneg _
    linarith
  have hQ := h.Q_ge_half
  have hQh := h.Qh_pos
  have h3 : Wv ≤ (openSet J).card * (2 * Wv / Qh) := by
    have h4 : (openSet J).card * (2 * Wv / Qh) = ((openSet J).card / Qh) * (2 * Wv) := by
      field_simp
    rw [h4]
    have h5 : (1 : ℝ) / 2 ≤ (openSet J).card / Qh := by
      rw [le_div_iff₀ hQh]
      linarith
    nlinarith
  have hQ0 : (0 : ℝ) ≤ (openSet J).card := Nat.cast_nonneg _
  calc ∑ e ∈ openSet J, (sgn * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
        - (Yset J u v \ Yset (insert e J) u v).card) + c) ^ 2
      ≤ 6 * ∑ e ∈ openSet J, ((Yset (insert e J) u v \ Yset J u v).card : ℝ)
          + 3 * ∑ e ∈ openSet J, ((Yset J u v \ Yset (insert e J) u v).card : ℝ) ^ 2
          + (openSet J).card * (3 * B ^ 2) := h1
    _ ≤ Wv + (openSet J).card * (3 * B ^ 2) := by rw [hWv]; linarith
    _ ≤ (openSet J).card * (2 * Wv / Qh) + (openSet J).card * (3 * B ^ 2) := by linarith
    _ = (openSet J).card * (2 * Wv / Qh + 3 * B ^ 2) := by ring
    _ ≤ (openSet J).card * vY := mul_le_mul_of_nonneg_left hv hQ0

/-- **Upper deviation of `Y`**, one step. -/
theorem GoodAt.exp_Y_up (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N} (huv : Op J u v)
    {lam vY : ℝ} (hlam : 0 ≤ lam)
    (hc : lam * (2 + |(2 * xh - yh * (1 + yh)) / Qh|) ≤ 1)
    (hv : 2 * (12 * (xh + eX) + 3 * ((2 + Zm) * ((yh + eY) * (1 + yh + eY)) + (yh + eY) ^ 2)) / Qh
          + 3 * (|(2 * xh - yh * (1 + yh)) / Qh| + DYr Qh xh yh eX eY eQ) ^ 2 ≤ vY) :
    ∑ e ∈ openSet J, Real.exp (lam * ((((Yset (insert e J) u v).card : ℝ) - (Yset J u v).card)
        - (2 * xh - yh * (1 + yh)) / Qh - DYr Qh xh yh eX eY eQ))
      ≤ (openSet J).card * Real.exp (lam ^ 2 * vY) := by
  classical
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = (2 * xh - yh * (1 + yh)) / Qh := ⟨_, rfl⟩
  obtain ⟨DY, hDY⟩ : ∃ DY, DY = DYr Qh xh yh eX eY eQ := ⟨_, rfl⟩
  have hDY0 : 0 ≤ DY := by rw [hDY]; exact h.DYr_nonneg
  rw [← hd0] at hc hv ⊢
  rw [← hDY] at hv ⊢
  have habs := abs_le.mp (le_refl |d0|)
  have key := sum_exp_le (openSet J) (openSet J)
    (fun e => lam * (1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
        - (Yset J u v \ Yset (insert e J) u v).card) + (-d0 - DY)))
    (lam ^ 2 * vY) (Subset.refl _) ?_ ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) key
    rw [card_sub_card' (Yset J u v) (Yset (insert e J) u v)]
    ring_nf
  · intro e he
    have h1 := h.gained_le u v he
    have h0 : (0 : ℝ) ≤ ((Yset J u v \ Yset (insert e J) u v).card : ℝ) := Nat.cast_nonneg _
    have h2 : 1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
        - (Yset J u v \ Yset (insert e J) u v).card) + (-d0 - DY) ≤ 2 + |d0| := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left h2 hlam) hc
  · rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hG : sumG J u v ≤ 2 * (xh + eX) := by
      rw [h.sumG_eq huv]
      have := h.X_upper huv
      linarith
    have h1 := ydrift_up h.Qh_pos h.Q_lower h.Q_upper h.eQ0 h.eQ2 h.eX0 h.eXx h.eY0 h.yh0 hG
      (le_max_right (yh - eY) 0) (le_max_left (yh - eY) 0) (h.sumL_ge huv)
    rw [← hd0, ← hDY] at h1
    unfold sumG sumL at h1
    apply mul_nonpos_of_nonneg_of_nonpos hlam
    linarith
  · have h1 := h.Y_var huv (c := -d0 - DY) (B := |d0| + DY) (vY := vY) (by
      rw [abs_le]
      constructor <;> linarith) hv 1 (by norm_num)
    calc ∑ e ∈ openSet J,
          (lam * (1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
            - (Yset J u v \ Yset (insert e J) u v).card) + (-d0 - DY))) ^ 2
        = lam ^ 2 * ∑ e ∈ openSet J,
            (1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
              - (Yset J u v \ Yset (insert e J) u v).card) + (-d0 - DY)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
      _ ≤ lam ^ 2 * ((openSet J).card * vY) := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
      _ = (openSet J).card * (lam ^ 2 * vY) := by ring

/-- **Lower deviation of `Y`**, one step (the choice `e = uv` is excluded). -/
theorem GoodAt.exp_Y_down (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {u v : Fin N}
    (huv : Op J u v) {lam vY : ℝ} (hlam : 0 ≤ lam)
    (hc : lam * (2 + Zm + |(2 * xh - yh * (1 + yh)) / Qh|) ≤ 1)
    (hv : 2 * (12 * (xh + eX) + 3 * ((2 + Zm) * ((yh + eY) * (1 + yh + eY)) + (yh + eY) ^ 2)) / Qh
          + 3 * (|(2 * xh - yh * (1 + yh)) / Qh| + DYr Qh xh yh eX eY eQ) ^ 2 ≤ vY) :
    ∑ e ∈ (openSet J).erase s(u, v),
        Real.exp (lam * (-(((Yset (insert e J) u v).card : ℝ) - (Yset J u v).card)
          + (2 * xh - yh * (1 + yh)) / Qh - DYr Qh xh yh eX eY eQ))
      ≤ (openSet J).card * Real.exp (lam ^ 2 * vY) := by
  classical
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = (2 * xh - yh * (1 + yh)) / Qh := ⟨_, rfl⟩
  obtain ⟨DY, hDY⟩ : ∃ DY, DY = DYr Qh xh yh eX eY eQ := ⟨_, rfl⟩
  have hDY0 : 0 ≤ DY := by rw [hDY]; exact h.DYr_nonneg
  rw [← hd0] at hc hv ⊢
  rw [← hDY] at hv ⊢
  have habs := abs_le.mp (le_refl |d0|)
  have key := sum_exp_le (openSet J) ((openSet J).erase s(u, v))
    (fun e => lam * (-1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
        - (Yset J u v \ Yset (insert e J) u v).card) + (d0 - DY)))
    (lam ^ 2 * vY) (erase_subset _ _) ?_ ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) key
    rw [card_sub_card' (Yset J u v) (Yset (insert e J) u v)]
    ring_nf
  · intro e he
    obtain ⟨hne, he'⟩ := mem_erase.mp he
    have h1 := h.lost_le huv he' hne
    have h0 : (0 : ℝ) ≤ ((Yset (insert e J) u v \ Yset J u v).card : ℝ) := Nat.cast_nonneg _
    have h2 : -1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
        - (Yset J u v \ Yset (insert e J) u v).card) + (d0 - DY) ≤ 2 + Zm + |d0| := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left h2 hlam) hc
  · rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hG : 2 * (xh - eX) ≤ sumG J u v := by
      rw [h.sumG_eq huv]
      have := h.X_lower huv
      linarith
    have h1 := ydrift_down h.Qh_pos h.Q_lower h.Q_upper h.eQ0 h.eQ2 h.eX0 h.eXx h.eY0 h.yh0 hG
      (h.sumL_le huv)
    rw [← hd0, ← hDY] at h1
    unfold sumG sumL at h1
    apply mul_nonpos_of_nonneg_of_nonpos hlam
    linarith
  · have h1 := h.Y_var huv (c := d0 - DY) (B := |d0| + DY) (vY := vY) (by
      rw [abs_le]
      constructor <;> linarith) hv (-1) (by norm_num)
    calc ∑ e ∈ openSet J,
          (lam * (-1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
            - (Yset J u v \ Yset (insert e J) u v).card) + (d0 - DY))) ^ 2
        = lam ^ 2 * ∑ e ∈ openSet J,
            (-1 * (((Yset (insert e J) u v \ Yset J u v).card : ℝ)
              - (Yset J u v \ Yset (insert e J) u v).card) + (d0 - DY)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
      _ ≤ lam ^ 2 * ((openSet J).card * vY) := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
      _ = (openSet J).card * (lam ^ 2 * vY) := by ring

/- ## The number of open pairs, degrees, codegrees -/

/-- The number of open pairs follows the trajectory deterministically. -/
theorem GoodAt.Q_step (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) {e : Sym2 (Fin N)}
    (he : e ∈ openSet J) :
    |((openSet (insert e J)).card : ℝ) - (Qh - 1 - yh)| ≤ eQ + eY := by
  obtain ⟨a, b, rfl, hab⟩ := exists_of_mem_openSet he
  have h1 := card_openSet_insert h.tf hab
  have h1' : ((openSet (insert s(a, b) J)).card : ℝ) + 1 + (Yset J a b).card
      = (openSet J).card := by exact_mod_cast h1
  have h2 := abs_le.mp h.hQ
  have h3 := abs_le.mp (h.hY a b hab)
  rw [abs_le]
  constructor <;> linarith

/-- Counting lemma behind the exponential bounds for degrees and codegrees. -/
theorem sum_two_pow_le {ι : Type*} [DecidableEq ι] (O : Finset ι) (d' : ι → ℕ) (d K : ℕ)
    (hle : ∀ e ∈ O, d' e ≤ d + 1) (hK : (O.filter fun e => d' e ≠ d).card ≤ K) :
    ∑ e ∈ O, (2 : ℝ) ^ d' e ≤ 2 ^ d * (O.card + K) := by
  have h1 : ∀ e ∈ O, (2 : ℝ) ^ d' e ≤ 2 ^ d + 2 ^ d * (if d' e ≠ d then 1 else 0) := by
    intro e he
    by_cases hd : d' e = d
    · simp [hd]
    · rw [ite_eq_left hd, mul_one]
      have h2 : (2 : ℝ) ^ d' e ≤ 2 ^ (d + 1) :=
        pow_le_pow_right₀ (by norm_num) (hle e he)
      rw [pow_succ] at h2
      linarith
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h2
  have h3 : ∑ e ∈ O, (if d' e ≠ d then (1 : ℝ) else 0) = (O.filter fun e => d' e ≠ d).card := by
    rw [card_filter]
    push_cast
    rfl
  rw [h3] at h2
  have h4 : ((O.filter fun e => d' e ≠ d).card : ℝ) ≤ K := by exact_mod_cast hK
  have h5 : (0 : ℝ) ≤ 2 ^ d := by positivity
  nlinarith

theorem sum_two_pow_nb_le (J : Finset (Sym2 (Fin N))) (u : Fin N) :
    ∑ e ∈ openSet J, (2 : ℝ) ^ (nb (insert e J) u).card
      ≤ 2 ^ (nb J u).card * ((openSet J).card + N) := by
  classical
  exact sum_two_pow_le (openSet J) (fun e => (nb (insert e J) u).card) (nb J u).card N
    (fun e _ => card_nb_insert_le J e u) (card_filter_nb_ne_le J u)

theorem sum_two_pow_cod_le {J : Finset (Sym2 (Fin N))} (hJ : TF J) {u v : Fin N} (huv : u ≠ v) :
    ∑ e ∈ openSet J, (2 : ℝ) ^ (cod (insert e J) u v).card
      ≤ 2 ^ (cod J u v).card * ((openSet J).card + ((nb J u).card + (nb J v).card : ℕ)) := by
  classical
  exact sum_two_pow_le (openSet J) (fun e => (cod (insert e J) u v).card) (cod J u v).card
    ((nb J u).card + (nb J v).card) (fun e he => card_cod_insert_le hJ he huv)
    (card_filter_cod_ne_le hJ huv)

end

end TFP
end Erdos1182

end
