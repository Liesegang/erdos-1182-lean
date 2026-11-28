/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Mart
public import Erdos1182.Traj

/-!
# Good histories of the triangle-free process

`Good N W m s`: the history `s` is valid, all open pairs have `X`, `Y` within the allowed errors
of the trajectory, degrees and codegrees are bounded, and every edge set `W c` still has at
least `(m/2) g` open pairs. The number of open pairs then follows the trajectory
deterministically (`Good.Q_bound`).
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

/-- The horizon of the process (`γ = 1/2000`). -/
noncomputable def hor (N : ℕ) : ℕ := horizon (1 / 2000) N

/-- Degree bound. -/
noncomputable def Dmx (N : ℕ) : ℝ := (N : ℝ) ^ (51 / 100 : ℝ)

/-- Codegree bound. -/
noncomputable def Zmx (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 40 : ℝ)

/-- Upper bound for the closing rate of an open pair at step `i`. -/
noncomputable def abar (N i : ℕ) : ℝ := (1 + yh N i + eY N i) / (Qh N i - eQ N i)

/-- Normalisation of the number of open pairs of a fixed edge set. -/
noncomputable def gW (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => gW N i * (1 - abar N i)

theorem gW_zero (N : ℕ) : gW N 0 = 1 := rfl

theorem gW_succ (N i : ℕ) : gW N (i + 1) = gW N i * (1 - abar N i) := rfl

/-- Good histories. -/
def Good (N : ℕ) {ι : Type*} (W : ι → Finset (Sym2 (Fin N))) (m : ℝ)
    (s : List (Sym2 (Fin N))) : Prop :=
  Valid s ∧
  (∀ u v, Op s.toFinset u v →
      |((Xset s.toFinset u v).card : ℝ) - xh N s.length| ≤ eX N s.length ∧
      |((Yset s.toFinset u v).card : ℝ) - yh N s.length| ≤ eY N s.length) ∧
  (∀ u, ((nb s.toFinset u).card : ℝ) ≤ Dmx N) ∧
  (∀ u v, u ≠ v → ((cod s.toFinset u v).card : ℝ) ≤ Zmx N) ∧
  (∀ c, m / 2 * gW N s.length ≤ ((W c ∩ openSet s.toFinset).card : ℝ))

/-- Numerical facts about the trajectory and the errors up to the horizon. -/
def NumA (N : ℕ) : Prop :=
  ∀ i ≤ hor N, 0 < Qh N i ∧ 0 ≤ eQ N i ∧ 2 * eQ N i ≤ Qh N i ∧ 0 ≤ eX N i ∧
    eX N i ≤ xh N i ∧ 0 ≤ eY N i ∧ 0 ≤ yh N i

section

variable {ι : Type*} {W : ι → Finset (Sym2 (Fin N))} {m : ℝ}

theorem goodAt_of (hnum : NumA N) {s : List (Sym2 (Fin N))} (hG : Good N W m s)
    (hQ : |((openSet s.toFinset).card : ℝ) - Qh N s.length| ≤ eQ N s.length)
    (hlen : s.length ≤ hor N) :
    GoodAt s.toFinset (Qh N s.length) (xh N s.length) (yh N s.length) (eX N s.length)
      (eY N s.length) (eQ N s.length) (Dmx N) (Zmx N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hnum s.length hlen
  exact
    { tf := hG.1.tf
      hQ := hQ
      hX := fun a b hab => (hG.2.1 a b hab).1
      hY := fun a b hab => (hG.2.1 a b hab).2
      hD := hG.2.2.1
      hZ := hG.2.2.2.1
      Qh_pos := h1
      eQ0 := h2
      eQ2 := h3
      eX0 := h4
      eXx := h5
      eY0 := h6
      yh0 := h7 }

/-- Along good histories the number of open pairs stays within `eQ` of the trajectory. -/
theorem Good.Q_bound (hnum : NumA N) :
    ∀ s : List (Sym2 (Fin N)), GoodAll (Good N W m) s → s.length ≤ hor N →
      |((openSet s.toFinset).card : ℝ) - Qh N s.length| ≤ eQ N s.length := by
  intro s
  induction s with
  | nil =>
    intro _ _
    simp only [List.toFinset_nil, List.length_nil]
    rw [card_openSet_empty, Qh_zero, eQ_zero]
    simp
  | cons e t ih =>
    intro hs hlen
    obtain ⟨hG, ht⟩ := goodAll_cons.mp hs
    have hlen' : t.length ≤ hor N := by
      rw [List.length_cons] at hlen
      omega
    have hQt := ih ht hlen'
    have hgood := goodAt_of hnum ht.self hQt hlen'
    have he : e ∈ openSet t.toFinset := hG.1.1
    have h1 := hgood.Q_step he
    rw [List.toFinset_cons, List.length_cons, Qh_succ, eQ_succ]
    exact h1

theorem GoodAll.goodAt (hnum : NumA N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length ≤ hor N) :
    GoodAt s.toFinset (Qh N s.length) (xh N s.length) (yh N s.length) (eX N s.length)
      (eY N s.length) (eQ N s.length) (Dmx N) (Zmx N) :=
  goodAt_of hnum hs.self (Good.Q_bound hnum s hs hlen) hlen

theorem GoodAll.openSet_nonempty (hnum : NumA N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length ≤ hor N) :
    (openSet s.toFinset).Nonempty := by
  have h := (hs.goodAt hnum hlen).Q_pos
  exact card_pos.mp (by exact_mod_cast h)

end

end TFP
end Erdos1182

end
