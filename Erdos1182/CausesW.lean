/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Causes2

/-!
# The potential for a fixed edge set

`PsiW` controls the lower deviation of the number of open pairs of a fixed edge set `Wc`
(normalised by `gW`), with a Bennett-type exponential supermartingale.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

/-- Lower bound for the closing rate of an open pair at step `i`. -/
noncomputable def alow (N i : ℕ) : ℝ := (1 + max (yh N i - eY N i) 0) / (Qh N i + eQ N i)

/-- Potential for the edge set `Wc`. -/
noncomputable def PsiW (N : ℕ) (Wc : Finset (Sym2 (Fin N))) (m lamW CW : ℝ)
    (s : List (Sym2 (Fin N))) : ℝ :=
  Real.exp (lamW * (m - ((Wc ∩ openSet s.toFinset).card : ℝ) / gW N s.length) - CW * s.length)

/-- Numerical facts for edge sets of size `m` and maximum degree `ΔW`. -/
def NumW (N : ℕ) (m ΔW lamW B₀ vW : ℝ) : Prop :=
  0 ≤ lamW ∧ 0 ≤ B₀ ∧ ∀ i < hor N,
    0 < gW N i ∧ 0 < gW N (i + 1) ∧
    lamW * ((1 + yh N i + eY N i) / gW N (i + 1)) ≤ B₀ ∧
    (3 * m * (1 + 2 * Dmx N + 2 * ΔW * Zmx N)) / (Qmin N * gW N (i + 1) ^ 2)
      + abar N i * (abar N i - alow N i) * m ^ 2 / gW N (i + 1) ^ 2 ≤ vW

section

variable {ι : Type*} {W : ι → Finset (Sym2 (Fin N))} {m : ℝ}

set_option maxHeartbeats 1600000 in
theorem super_W (hA : NumA N) (hC : NumC N) {ΔW lamW B₀ vW : ℝ}
    (hWn : NumW N m ΔW lamW B₀ vW) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) (Wc : Finset (Sym2 (Fin N)))
    (hcard : (Wc.card : ℝ) = m) (hΔ : ∀ a, (degW Wc a : ℝ) ≤ ΔW) :
    ∑ e ∈ openSet s.toFinset, PsiW N Wc m lamW (Real.exp B₀ * (lamW ^ 2 * vW)) (e :: s)
      ≤ (openSet s.toFinset).card * PsiW N Wc m lamW (Real.exp B₀ * (lamW ^ 2 * vW)) s := by
  classical
  have hg := hs.goodAt hA hlen.le
  obtain ⟨hlam, hB0, hW⟩ := hWn
  obtain ⟨hgi, hgi1, hb, hv⟩ := hW s.length hlen
  set J := s.toFinset with hJ
  set i := s.length with hi
  obtain ⟨CW, hCW⟩ : ∃ CW, CW = Real.exp B₀ * (lamW ^ 2 * vW) := ⟨_, rfl⟩
  rw [← hCW]
  obtain ⟨XW, hXW⟩ : ∃ XW : ℝ, XW = ((Wc ∩ openSet J).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨loss, hloss⟩ : ∃ loss : Sym2 (Fin N) → ℝ, loss = fun e =>
      (((Wc ∩ openSet J) \ (Wc ∩ openSet (insert e J))).card : ℝ) := ⟨_, rfl⟩
  have hlossdef : ∀ e, loss e
      = (((Wc ∩ openSet J) \ (Wc ∩ openSet (insert e J))).card : ℝ) := fun e => by rw [hloss]
  have hXW0 : 0 ≤ XW := by rw [hXW]; exact Nat.cast_nonneg _
  have hXWm : XW ≤ m := by
    rw [hXW, ← hcard]
    exact_mod_cast card_le_card inter_subset_left
  have hQh := hg.Qh_pos
  have hQpos := hg.Q_pos
  have hQlo := hg.Q_lower
  have hQhi := hg.Q_upper
  have heQ0 := hg.eQ0
  have heQ2 := hg.eQ2
  have heY0 := hg.eY0
  have hyh0 := hg.yh0
  have hden1 : 0 < Qh N i - eQ N i := by linarith
  have hden2 : 0 < Qh N i + eQ N i := by linarith
  have hym0 : (0 : ℝ) ≤ max (yh N i - eY N i) 0 := le_max_right _ _
  have hymle : max (yh N i - eY N i) 0 ≤ yh N i + eY N i := max_le (by linarith) (by linarith)
  have hQmin : Qmin N ≤ ((openSet J).card : ℝ) := by
    exact le_trans (hC.2 _ hlen.le) hQlo
  -- `1 - abar > 0`
  have h1a : 0 < 1 - abar N i := by
    have h1 : gW N (i + 1) = gW N i * (1 - abar N i) := gW_succ N i
    rw [h1] at hgi1
    exact (mul_pos_iff_of_pos_left hgi).mp hgi1
  -- the open pairs of `Wc` after one step
  have hcardstep : ∀ e, ((Wc ∩ openSet (insert e J)).card : ℝ) = XW - loss e := by
    intro e
    have h1 : Wc ∩ openSet (insert e J) ⊆ Wc ∩ openSet J :=
      inter_subset_inter (Subset.refl _) (openSet_insert_subset e)
    have h2 := card_sdiff_add_card_eq_card h1
    have h3 : (((Wc ∩ openSet J) \ (Wc ∩ openSet (insert e J))).card : ℝ)
        + (Wc ∩ openSet (insert e J)).card = (Wc ∩ openSet J).card := by exact_mod_cast h2
    rw [hXW, hlossdef]
    linarith
  have hstep : ∀ e ∈ openSet J, PsiW N Wc m lamW CW (e :: s)
      = PsiW N Wc m lamW CW s * Real.exp (-CW)
        * Real.exp (lamW * ((loss e - abar N i * XW) / gW N (i + 1))) := by
    intro e _
    have hkey : (XW - loss e) / gW N (i + 1)
        = XW / gW N i - (loss e - abar N i * XW) / gW N (i + 1) := by
      rw [gW_succ]
      field_simp
      ring
    rw [PsiW, PsiW, List.toFinset_cons, List.length_cons, ← hJ, ← hi, hcardstep, ← hXW,
      ← Real.exp_add, ← Real.exp_add, hkey]
    congr 1
    push_cast
    ring
  -- bounds on the total loss
  have hsumloss : ∑ e ∈ openSet J, loss e = ∑ f ∈ Wc ∩ openSet J, (1 + (Ys J f : ℝ)) := by
    have h1 := sum_W_lost hg.tf Wc
    simp only [hlossdef]
    exact_mod_cast h1
  have hYs : ∀ f ∈ Wc ∩ openSet J,
      max (yh N i - eY N i) 0 ≤ (Ys J f : ℝ) ∧ (Ys J f : ℝ) ≤ yh N i + eY N i := by
    intro f hf
    obtain ⟨a, b, rfl, hab⟩ := exists_of_mem_openSet (mem_inter.mp hf).2
    rw [Ys_mk]
    exact ⟨hg.Y_lower hab, hg.Y_upper hab⟩
  have hlo : ((openSet J).card : ℝ) * alow N i * XW ≤ ∑ e ∈ openSet J, loss e := by
    rw [hsumloss]
    have h1 : ∑ _f ∈ Wc ∩ openSet J, (1 + max (yh N i - eY N i) 0)
        ≤ ∑ f ∈ Wc ∩ openSet J, (1 + (Ys J f : ℝ)) :=
      sum_le_sum fun f hf => by have := (hYs f hf).1; linarith
    rw [sum_const, nsmul_eq_mul, ← hXW] at h1
    have h2 : ((openSet J).card : ℝ) * alow N i ≤ 1 + max (yh N i - eY N i) 0 := by
      unfold alow
      rw [mul_div_assoc', div_le_iff₀ hden2]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hXW0
    linarith
  have hhi : ∑ e ∈ openSet J, loss e ≤ ((openSet J).card : ℝ) * abar N i * XW := by
    rw [hsumloss]
    have h1 : ∑ f ∈ Wc ∩ openSet J, (1 + (Ys J f : ℝ))
        ≤ ∑ _f ∈ Wc ∩ openSet J, (1 + (yh N i + eY N i)) :=
      sum_le_sum fun f hf => by have := (hYs f hf).2; linarith
    rw [sum_const, nsmul_eq_mul, ← hXW] at h1
    have h2 : 1 + (yh N i + eY N i) ≤ ((openSet J).card : ℝ) * abar N i := by
      unfold abar
      rw [mul_div_assoc', le_div_iff₀ hden1]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hXW0
    linarith
  have halow0 : 0 ≤ alow N i := by
    unfold alow
    exact div_nonneg (by linarith) hden2.le
  have hab : alow N i ≤ abar N i := by
    unfold alow abar
    rw [div_le_div_iff₀ hden2 hden1]
    have h1 : 1 + max (yh N i - eY N i) 0 ≤ 1 + yh N i + eY N i := by linarith
    have h2 : Qh N i - eQ N i ≤ Qh N i + eQ N i := by linarith
    exact mul_le_mul h1 h2 hden1.le (by linarith)
  have habar0 : 0 ≤ abar N i := le_trans halow0 hab
  -- second moment
  obtain ⟨S2, hS2def⟩ : ∃ S2, S2 = 3 * m * (1 + 2 * Dmx N + 2 * ΔW * Zmx N) := ⟨_, rfl⟩
  have hS2 : ∑ e ∈ openSet J, loss e ^ 2 ≤ S2 := by
    have h1 := hg.sum_W_lost_sq_le (Dmx_nonneg N) (Zmx_nonneg N) Wc hΔ
    rw [hcard] at h1
    simp only [hlossdef]
    rw [hS2def]
    exact h1
  have hS20 : 0 ≤ S2 := le_trans (sum_nonneg fun e _ => sq_nonneg _) hS2
  -- increments
  have hbb : ∀ e ∈ openSet J, lamW * (loss e / gW N (i + 1)) ≤ B₀ := by
    intro e he
    obtain ⟨a, b, rfl, hab'⟩ := exists_of_mem_openSet he
    have h1 := W_lost_card_le_Ys hg.tf hab' Wc
    have h2 : loss s(a, b) ≤ 1 + ((Yset J a b).card : ℝ) := by
      rw [hlossdef]
      exact_mod_cast h1
    have h3 := hg.Y_upper hab'
    have h4 : loss s(a, b) / gW N (i + 1) ≤ (1 + yh N i + eY N i) / gW N (i + 1) :=
      div_le_div_of_nonneg_right (by linarith) hgi1.le
    exact le_trans (mul_le_mul_of_nonneg_left h4 hlam) hb
  -- variance hypothesis
  rw [← hS2def] at hv
  have hV : (S2 + ((openSet J).card : ℝ) * abar N i * (abar N i - alow N i) * XW ^ 2)
      / gW N (i + 1) ^ 2 ≤ ((openSet J).card : ℝ) * vW := by
    have hg2 : 0 < gW N (i + 1) ^ 2 := pow_pos hgi1 2
    obtain ⟨x1, hx1⟩ : ∃ x1, x1 = S2 / gW N (i + 1) ^ 2 := ⟨_, rfl⟩
    have hx10 : 0 ≤ x1 := by rw [hx1]; exact div_nonneg hS20 hg2.le
    have t1 : x1 ≤ ((openSet J).card : ℝ) * (S2 / (Qmin N * gW N (i + 1) ^ 2)) := by
      have h1 : S2 / (Qmin N * gW N (i + 1) ^ 2) = x1 / Qmin N := by
        rw [hx1]
        field_simp
      rw [h1, mul_div_assoc', le_div_iff₀ hC.1]
      have h2 := mul_le_mul_of_nonneg_left hQmin hx10
      linarith
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = abar N i * (abar N i - alow N i) / gW N (i + 1) ^ 2 :=
      ⟨_, rfl⟩
    have hkk0 : 0 ≤ kk := by
      rw [hkk]
      exact div_nonneg (mul_nonneg habar0 (by linarith)) hg2.le
    have hsq : XW ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hXW0 hXWm 2
    have t2 : ((openSet J).card : ℝ) * abar N i * (abar N i - alow N i) * XW ^ 2
          / gW N (i + 1) ^ 2 ≤ ((openSet J).card : ℝ) * (kk * m ^ 2) := by
      have h1 : ((openSet J).card : ℝ) * abar N i * (abar N i - alow N i) * XW ^ 2
          / gW N (i + 1) ^ 2 = ((openSet J).card : ℝ) * (kk * XW ^ 2) := by
        rw [hkk]
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hkk0) hQpos.le
    have h3 : abar N i * (abar N i - alow N i) * m ^ 2 / gW N (i + 1) ^ 2 = kk * m ^ 2 := by
      rw [hkk]
      field_simp
    rw [h3] at hv
    have t3 := mul_le_mul_of_nonneg_left hv hQpos.le
    rw [mul_add] at t3
    rw [add_div, ← hx1]
    linarith
  have hben := bennett_step (openSet J) loss hXW0 halow0 hab hgi1 hlam hB0 hlo hhi hS2 hbb hV
  rw [← hCW] at hben
  have hPsi0 : 0 ≤ PsiW N Wc m lamW CW s * Real.exp (-CW) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc ∑ e ∈ openSet J, PsiW N Wc m lamW CW (e :: s)
      = PsiW N Wc m lamW CW s * Real.exp (-CW)
          * ∑ e ∈ openSet J, Real.exp (lamW * ((loss e - abar N i * XW) / gW N (i + 1))) := by
        rw [mul_sum]
        exact sum_congr rfl hstep
    _ ≤ PsiW N Wc m lamW CW s * Real.exp (-CW) * (((openSet J).card : ℝ) * Real.exp CW) :=
        mul_le_mul_of_nonneg_left hben hPsi0
    _ = ((openSet J).card : ℝ) * PsiW N Wc m lamW CW s := by
        have h1 : Real.exp (-CW) * Real.exp CW = 1 := by
          rw [← Real.exp_add]
          simp
        calc PsiW N Wc m lamW CW s * Real.exp (-CW) * (((openSet J).card : ℝ) * Real.exp CW)
            = ((openSet J).card : ℝ) * PsiW N Wc m lamW CW s
                * (Real.exp (-CW) * Real.exp CW) := by ring
          _ = ((openSet J).card : ℝ) * PsiW N Wc m lamW CW s := by rw [h1, mul_one]

/-- If the edge set has too few open pairs, its potential is large. -/
theorem PsiW_ge {Wc : Finset (Sym2 (Fin N))} {m lamW CW : ℝ} (hlam : 0 ≤ lamW) (hCW : 0 ≤ CW)
    {t : List (Sym2 (Fin N))} (hg : 0 < gW N t.length)
    (hfail : ((Wc ∩ openSet t.toFinset).card : ℝ) < m / 2 * gW N t.length)
    (hlen : t.length ≤ hor N) :
    Real.exp (lamW * (m / 2) - CW * hor N) ≤ PsiW N Wc m lamW CW t := by
  unfold PsiW
  apply Real.exp_le_exp.mpr
  have h1 : ((Wc ∩ openSet t.toFinset).card : ℝ) / gW N t.length < m / 2 := by
    rw [div_lt_iff₀ hg]
    exact hfail
  have h2 : lamW * (m / 2)
      ≤ lamW * (m - ((Wc ∩ openSet t.toFinset).card : ℝ) / gW N t.length) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam
  have h3 : (t.length : ℝ) ≤ hor N := by exact_mod_cast hlen
  have h4 : CW * t.length ≤ CW * hor N := mul_le_mul_of_nonneg_left h3 hCW
  linarith

end

end TFP
end Erdos1182

end
