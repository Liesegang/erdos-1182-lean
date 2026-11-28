/-
Proved statements for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182

/-!
# Erdős Problem 1182: the proved statements

The declarations below have the names and the statements of `Challenge.lean`. The definitions
they use (`SimpleGraph.graphRamsey`, `Erdos1182.IsTriangleGood`, `Erdos1182.f`, `Erdos1182.F`
and the two `answer`s) are those of `Erdos1182/Defs.lean`, which has the same text as the
Challenge. The proofs are in the `Erdos1182` library.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos1182

theorem erdos_1182.parts.i :
    (fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop] erdos_1182.parts.i.answer :=
  _root_.Erdos1182.erdos_1182_i

theorem erdos_1182.parts.ii :
    (fun n : ℕ ↦ (F n : ℝ)) =Θ[atTop] erdos_1182.parts.ii.answer :=
  _root_.Erdos1182.erdos_1182_ii

theorem erdos_1182.parts.iii :
    ¬ Tendsto (fun n : ℕ ↦ (F n : ℝ) / n) atTop atTop :=
  _root_.Erdos1182.erdos_1182_iii

theorem erdos_1182.variants.ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G :=
  _root_.Erdos1182.ramsey_ge G hG

theorem erdos_1182.variants.chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    IsTriangleGood T :=
  _root_.Erdos1182.chvatal T hT

theorem erdos_1182.variants.F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n :=
  _root_.Erdos1182.F_ge_pred hn

theorem erdos_1182.variants.f_lower :
    ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      A * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) < (f n : ℝ) :=
  _root_.Erdos1182.f_lower

theorem erdos_1182.variants.f_upper :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) < B * (n : ℝ) ^ (5 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) :=
  _root_.Erdos1182.f_upper_befrs

end Erdos1182

end
