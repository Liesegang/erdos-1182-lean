/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Global

/-!
# The potentials for `X` and `Y`

For each ordered pair `uv` and each direction, `pairPot` is an exponential potential that is a
supermartingale along good histories and is large when the corresponding bound fails first.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

noncomputable def lamX (N : ℕ) : ℝ := (N : ℝ) ^ (-(4 / 5 : ℝ))
noncomputable def vX (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 20 : ℝ)
noncomputable def lamY (N : ℕ) : ℝ := (N : ℝ) ^ (-(3 / 10 : ℝ))
noncomputable def vY (N : ℕ) : ℝ := (N : ℝ) ^ (-(19 / 20 : ℝ))

theorem lamX_nonneg (N : ℕ) : 0 ≤ lamX N := Real.rpow_nonneg (Nat.cast_nonneg N) _
theorem vX_nonneg (N : ℕ) : 0 ≤ vX N := Real.rpow_nonneg (Nat.cast_nonneg N) _
theorem lamY_nonneg (N : ℕ) : 0 ≤ lamY N := Real.rpow_nonneg (Nat.cast_nonneg N) _
theorem vY_nonneg (N : ℕ) : 0 ≤ vY N := Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- Numerical facts for the `X` and `Y` supermartingales. -/
def NumB (N : ℕ) : Prop :=
  ∀ i < hor N,
    lamX N * (xh N i * (2 + 2 * yh N i) / Qh N i) ≤ 1 ∧
    lamX N * (2 + 2 * Dmx N) ≤ 1 ∧
    4 * (2 + 2 * Dmx N) * ((xh N i + eX N i) * (2 + 2 * (yh N i + eY N i))) / Qh N i
      + 2 * (xh N i * (2 + 2 * yh N i) / Qh N i
          + DXr (Qh N i) (xh N i) (yh N i) (eX N i) (eY N i) (eQ N i)) ^ 2 ≤ vX N ∧
    lamY N * (2 + Zmx N + |(2 * xh N i - yh N i * (1 + yh N i)) / Qh N i|) ≤ 1 ∧
    2 * (12 * (xh N i + eX N i) + 3 * ((2 + Zmx N) * ((yh N i + eY N i)
        * (1 + yh N i + eY N i)) + (yh N i + eY N i) ^ 2)) / Qh N i
      + 3 * (|(2 * xh N i - yh N i * (1 + yh N i)) / Qh N i|
          + DYr (Qh N i) (xh N i) (yh N i) (eX N i) (eY N i) (eQ N i)) ^ 2 ≤ vY N

/-- A weighted exponential sum is controlled by the unweighted one on the support. -/
theorem pot_super {κ : Type*} (O T : Finset κ) (w δ : κ → ℝ) (E lam v : ℝ)
    (_hw0 : ∀ e ∈ O, 0 ≤ w e) (hw1 : ∀ e ∈ O, w e ≤ 1) (hwT : ∀ e ∈ O, e ∉ T → w e = 0)
    (hT : T ⊆ O)
    (hsum : ∑ e ∈ T, Real.exp (lam * δ e) ≤ O.card * Real.exp (lam ^ 2 * v)) :
    ∑ e ∈ O, w e * Real.exp (E + lam * δ e - lam ^ 2 * v) ≤ O.card * Real.exp E := by
  classical
  have h1 : ∑ e ∈ O, w e * Real.exp (E + lam * δ e - lam ^ 2 * v)
      ≤ ∑ e ∈ T, Real.exp (E + lam * δ e - lam ^ 2 * v) := by
    rw [← sum_subset hT (f := fun e => w e * Real.exp (E + lam * δ e - lam ^ 2 * v))
      (fun e he heT => by rw [hwT e he heT, zero_mul])]
    refine sum_le_sum fun e he => ?_
    have h2 := hw1 e (hT he)
    have h3 := (Real.exp_pos (E + lam * δ e - lam ^ 2 * v)).le
    nlinarith
  have h2 : ∑ e ∈ T, Real.exp (E + lam * δ e - lam ^ 2 * v)
      = Real.exp (E - lam ^ 2 * v) * ∑ e ∈ T, Real.exp (lam * δ e) := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (E - lam ^ 2 * v) * (O.card * Real.exp (lam ^ 2 * v))
      = O.card * Real.exp E := by
    rw [mul_comm (O.card : ℝ), ← mul_assoc, ← Real.exp_add]
    rw [mul_comm]
    congr 2
    ring
  calc ∑ e ∈ O, w e * Real.exp (E + lam * δ e - lam ^ 2 * v)
      ≤ Real.exp (E - lam ^ 2 * v) * ∑ e ∈ T, Real.exp (lam * δ e) := h1.trans (le_of_eq h2)
    _ ≤ Real.exp (E - lam ^ 2 * v) * (O.card * Real.exp (lam ^ 2 * v)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = O.card * Real.exp E := h3

/-- Exponential potential attached to an ordered pair; it vanishes once the pair is not open. -/
noncomputable def pairPot (lam v : ℝ) (U : List (Sym2 (Fin N)) → ℝ) (u w : Fin N)
    (s : List (Sym2 (Fin N))) : ℝ :=
  ind (Op s.toFinset u w) * Real.exp (lam * U s - lam ^ 2 * v * s.length)

theorem pairPot_nonneg (lam v : ℝ) (U : List (Sym2 (Fin N)) → ℝ) (u w : Fin N)
    (s : List (Sym2 (Fin N))) : 0 ≤ pairPot lam v U u w s :=
  mul_nonneg (ind_nonneg _) (Real.exp_pos _).le

theorem pairPot_super {lam v : ℝ} {U : List (Sym2 (Fin N)) → ℝ} {u w : Fin N}
    {s : List (Sym2 (Fin N))} (T : Finset (Sym2 (Fin N))) (hT : T ⊆ openSet s.toFinset)
    (hTmem : ∀ e ∈ openSet s.toFinset, Op (insert e s.toFinset) u w → e ∈ T)
    (hsum : Op s.toFinset u w → ∑ e ∈ T, Real.exp (lam * (U (e :: s) - U s))
      ≤ (openSet s.toFinset).card * Real.exp (lam ^ 2 * v)) :
    ∑ e ∈ openSet s.toFinset, pairPot lam v U u w (e :: s)
      ≤ (openSet s.toFinset).card * pairPot lam v U u w s := by
  by_cases hop : Op s.toFinset u w
  · have h1 := pot_super (openSet s.toFinset) T
      (fun e => ind (Op (insert e s.toFinset) u w)) (fun e => U (e :: s) - U s)
      (lam * U s - lam ^ 2 * v * s.length) lam v (fun e _ => ind_nonneg _)
      (fun e _ => ind_le_one _)
      (fun e he heT => ind_of_not fun hop' => heT (hTmem e he hop')) hT (hsum hop)
    have h2 : pairPot lam v U u w s = Real.exp (lam * U s - lam ^ 2 * v * s.length) := by
      rw [pairPot, ind_of hop, one_mul]
    rw [h2]
    refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) h1
    rw [pairPot, List.toFinset_cons, List.length_cons]
    congr 2
    push_cast
    ring
  · have h1 : ∀ e ∈ openSet s.toFinset, pairPot lam v U u w (e :: s) = 0 := by
      intro e _
      rw [pairPot, List.toFinset_cons,
        ind_of_not fun hop' => hop (Op.mono (subset_insert _ _) hop'), zero_mul]
    rw [sum_congr rfl h1, sum_const_zero, pairPot, ind_of_not hop, zero_mul, mul_zero]

theorem pairPot_ge {lam v : ℝ} (hlam : 0 ≤ lam) (hv : 0 ≤ v) {U : List (Sym2 (Fin N)) → ℝ}
    {u w : Fin N} {t : List (Sym2 (Fin N))} {σ : ℝ} {I : ℕ} (hop : Op t.toFinset u w)
    (hU : σ ≤ U t) (hlen : t.length ≤ I) :
    Real.exp (lam * σ - lam ^ 2 * v * I) ≤ pairPot lam v U u w t := by
  rw [pairPot, ind_of hop, one_mul]
  apply Real.exp_le_exp.mpr
  have h1 : lam * σ ≤ lam * U t := mul_le_mul_of_nonneg_left hU hlam
  have h2 : (t.length : ℝ) ≤ I := by exact_mod_cast hlen
  have h3 : lam ^ 2 * v * t.length ≤ lam ^ 2 * v * I :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg lam) hv)
  linarith

/- ## The four deviation functions -/

noncomputable def UXu (N : ℕ) (u v : Fin N) (s : List (Sym2 (Fin N))) : ℝ :=
  ((Xset s.toFinset u v).card : ℝ) - xh N s.length - (eX N s.length - eX N 0)

noncomputable def UXd (N : ℕ) (u v : Fin N) (s : List (Sym2 (Fin N))) : ℝ :=
  xh N s.length - ((Xset s.toFinset u v).card : ℝ) - (eX N s.length - eX N 0)

noncomputable def UYu (N : ℕ) (u v : Fin N) (s : List (Sym2 (Fin N))) : ℝ :=
  ((Yset s.toFinset u v).card : ℝ) - yh N s.length - (eY N s.length - eY N 0)

noncomputable def UYd (N : ℕ) (u v : Fin N) (s : List (Sym2 (Fin N))) : ℝ :=
  yh N s.length - ((Yset s.toFinset u v).card : ℝ) - (eY N s.length - eY N 0)

theorem eX_step (N i : ℕ) :
    eX N (i + 1) = eX N i + DXr (Qh N i) (xh N i) (yh N i) (eX N i) (eY N i) (eQ N i) := rfl

theorem eY_step (N i : ℕ) :
    eY N (i + 1) = eY N i + DYr (Qh N i) (xh N i) (yh N i) (eX N i) (eY N i) (eQ N i) := rfl

theorem xh_step (N i : ℕ) : xh N (i + 1) = xh N i - xh N i * (2 + 2 * yh N i) / Qh N i := rfl

theorem yh_step (N i : ℕ) :
    yh N (i + 1) = yh N i + (2 * xh N i - yh N i * (1 + yh N i)) / Qh N i := rfl

theorem UXu_step (u v : Fin N) (e : Sym2 (Fin N)) (s : List (Sym2 (Fin N))) :
    UXu N u v (e :: s) - UXu N u v s
      = (((Xset (insert e s.toFinset) u v).card : ℝ) - (Xset s.toFinset u v).card)
        + xh N s.length * (2 + 2 * yh N s.length) / Qh N s.length
        - DXr (Qh N s.length) (xh N s.length) (yh N s.length) (eX N s.length)
            (eY N s.length) (eQ N s.length) := by
  simp only [UXu, List.toFinset_cons, List.length_cons, xh_step, eX_step]
  ring

theorem UXd_step (u v : Fin N) (e : Sym2 (Fin N)) (s : List (Sym2 (Fin N))) :
    UXd N u v (e :: s) - UXd N u v s
      = -(((Xset (insert e s.toFinset) u v).card : ℝ) - (Xset s.toFinset u v).card)
        - xh N s.length * (2 + 2 * yh N s.length) / Qh N s.length
        - DXr (Qh N s.length) (xh N s.length) (yh N s.length) (eX N s.length)
            (eY N s.length) (eQ N s.length) := by
  simp only [UXd, List.toFinset_cons, List.length_cons, xh_step, eX_step]
  ring

theorem UYu_step (u v : Fin N) (e : Sym2 (Fin N)) (s : List (Sym2 (Fin N))) :
    UYu N u v (e :: s) - UYu N u v s
      = (((Yset (insert e s.toFinset) u v).card : ℝ) - (Yset s.toFinset u v).card)
        - (2 * xh N s.length - yh N s.length * (1 + yh N s.length)) / Qh N s.length
        - DYr (Qh N s.length) (xh N s.length) (yh N s.length) (eX N s.length)
            (eY N s.length) (eQ N s.length) := by
  simp only [UYu, List.toFinset_cons, List.length_cons, yh_step, eY_step]
  ring

theorem UYd_step (u v : Fin N) (e : Sym2 (Fin N)) (s : List (Sym2 (Fin N))) :
    UYd N u v (e :: s) - UYd N u v s
      = -(((Yset (insert e s.toFinset) u v).card : ℝ) - (Yset s.toFinset u v).card)
        + (2 * xh N s.length - yh N s.length * (1 + yh N s.length)) / Qh N s.length
        - DYr (Qh N s.length) (xh N s.length) (yh N s.length) (eX N s.length)
            (eY N s.length) (eQ N s.length) := by
  simp only [UYd, List.toFinset_cons, List.length_cons, yh_step, eY_step]
  ring

section

variable {ι : Type*} {W : ι → Finset (Sym2 (Fin N))} {m : ℝ}

theorem super_Xu (hA : NumA N) (hB : NumB N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) (u v : Fin N) :
    ∑ e ∈ openSet s.toFinset, pairPot (lamX N) (vX N) (UXu N u v) u v (e :: s)
      ≤ (openSet s.toFinset).card * pairPot (lamX N) (vX N) (UXu N u v) u v s := by
  refine pairPot_super (openSet s.toFinset) (Subset.refl _) (fun e he _ => he) (fun huv => ?_)
  have hg := hs.goodAt hA hlen.le
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB s.length hlen
  have h1 := hg.exp_X_up huv (lamX_nonneg N) b1 b3
  simp_rw [UXu_step]
  exact h1

theorem super_Xd (hA : NumA N) (hB : NumB N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) (u v : Fin N) :
    ∑ e ∈ openSet s.toFinset, pairPot (lamX N) (vX N) (UXd N u v) u v (e :: s)
      ≤ (openSet s.toFinset).card * pairPot (lamX N) (vX N) (UXd N u v) u v s := by
  refine pairPot_super (openSet s.toFinset) (Subset.refl _) (fun e he _ => he) (fun huv => ?_)
  have hg := hs.goodAt hA hlen.le
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB s.length hlen
  have h1 := hg.exp_X_down huv (lamX_nonneg N) b2 b3
  simp_rw [UXd_step]
  exact h1

theorem super_Yu (hA : NumA N) (hB : NumB N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) (u v : Fin N) :
    ∑ e ∈ openSet s.toFinset, pairPot (lamY N) (vY N) (UYu N u v) u v (e :: s)
      ≤ (openSet s.toFinset).card * pairPot (lamY N) (vY N) (UYu N u v) u v s := by
  refine pairPot_super (openSet s.toFinset) (Subset.refl _) (fun e he _ => he) (fun huv => ?_)
  have hg := hs.goodAt hA hlen.le
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB s.length hlen
  have hZ0 := hg.Zm_nonneg huv
  have hc : lamY N * (2 + |(2 * xh N s.length - yh N s.length * (1 + yh N s.length))
      / Qh N s.length|) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (lamY_nonneg N)) b4
    linarith
  have h1 := hg.exp_Y_up huv (lamY_nonneg N) hc b5
  simp_rw [UYu_step]
  exact h1

theorem super_Yd (hA : NumA N) (hB : NumB N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) (u v : Fin N) :
    ∑ e ∈ openSet s.toFinset, pairPot (lamY N) (vY N) (UYd N u v) u v (e :: s)
      ≤ (openSet s.toFinset).card * pairPot (lamY N) (vY N) (UYd N u v) u v s := by
  classical
  refine pairPot_super ((openSet s.toFinset).erase s(u, v)) (erase_subset _ _)
    (fun e he hop => mem_erase.mpr ⟨fun h => hop.2.1 (h ▸ mem_insert_self _ _), he⟩)
    (fun huv => ?_)
  have hg := hs.goodAt hA hlen.le
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB s.length hlen
  have h1 := hg.exp_Y_down huv (lamY_nonneg N) b4 b5
  simp_rw [UYd_step]
  exact h1

end

end TFP
end Erdos1182

end
