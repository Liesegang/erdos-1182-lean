/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.CausesW

/-!
# Parameters of the final union bound and the list of numerical facts

`NumAll A N` collects every numerical inequality (about the trajectory, the error sequences and
the chosen parameters) that the combinatorial argument uses at the scale `N`.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

/-- Bound for the exponent in the Bennett step. -/
noncomputable def B0 (N : ℕ) : ℝ := Real.log N / 100

/-- Exponential parameter for the edge-set potentials. -/
noncomputable def lamWn (N : ℕ) : ℝ := B0 N / (11 * hor N / N)

/-- Per-step second-moment allowance for an edge set with `m` pairs. -/
noncomputable def vWn (N : ℕ) (m : ℝ) : ℝ :=
  144 * m * (N : ℝ) ^ (-(107 / 100 : ℝ)) + 800 * m ^ 2 * (N : ℝ) ^ (-(304 / 100 : ℝ))

/-- Per-step compensation in the edge-set potential. -/
noncomputable def CWn (N : ℕ) (m : ℝ) : ℝ := Real.exp (B0 N) * (lamWn N ^ 2 * vWn N m)

/-- Thresholds of the potentials. -/
noncomputable def LamX (N : ℕ) : ℝ := Real.exp (lamX N * eX N 0 - lamX N ^ 2 * vX N * hor N)

noncomputable def LamY (N : ℕ) : ℝ := Real.exp (lamY N * eY N 0 - lamY N ^ 2 * vY N * hor N)

noncomputable def LamD (N : ℕ) : ℝ := (2 : ℝ) ^ (Dmx N) / rhoD N ^ hor N

noncomputable def LamZ (N : ℕ) : ℝ := (2 : ℝ) ^ (Zmx N) / rhoZ N ^ hor N

noncomputable def LamW (N : ℕ) (m : ℝ) : ℝ :=
  Real.exp (lamWn N * (m / 2) - CWn N m * hor N)

/-- The numerical facts not involving edge sets. -/
structure NumGlobal (N : ℕ) : Prop where
  hN : 2 ≤ N
  nA : NumA N
  nB : NumB N
  nC : NumC N
  fX : 40 * (N : ℝ) ^ 2 ≤ LamX N
  fY : 40 * (N : ℝ) ^ 2 ≤ LamY N
  fD : 40 * (N : ℝ) ^ 2 ≤ LamD N
  fZ : 40 * (N : ℝ) ^ 2 ≤ LamZ N

/-- The numerical facts about edge sets (`A` is the density constant). -/
structure NumEdge (A : ℝ) (N : ℕ) : Prop where
  gpos : ∀ i ≤ hor N, 0 < gW N i
  nS : ∀ i < hor N, 2 * (Qh N i + eQ N i) ≤ 5 * (N.choose 2 : ℝ) * gW N i
  nW : ∀ m : ℝ, 0 ≤ m → m ≤ (N.choose 2 : ℝ) →
    NumW N m ((N : ℝ) ^ (9 / 10 : ℝ)) (lamWn N) (B0 N) (vWn N m)
  cW0 : ∀ m : ℝ, 0 ≤ m → 0 ≤ CWn N m
  f2 : ∀ (k : ℕ) (m : ℝ), 1 ≤ k → k ≤ N → A * k * Real.sqrt (N * Real.log N) ≤ m →
    m ≤ (N.choose 2 : ℝ) →
      8 * (N : ℝ) ^ k ≤ LamW N m ∧
      (N : ℝ) ^ k * (1 - m / (5 * (N.choose 2 : ℝ))) ^ hor N ≤ 1 / 8

end TFP
end Erdos1182

end
