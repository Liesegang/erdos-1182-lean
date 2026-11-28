/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.

The definitions `SimpleGraph.graphRamsey`, `Erdos1182.IsTriangleGood`, `Erdos1182.f`,
`Erdos1182.F`, `Erdos1182.erdos_1182.parts.ii.answer` and the lemma `Erdos1182.le_F` are copied
from Formal Conjectures (https://github.com/google-deepmind/formal-conjectures, commit ea8e3e1,
files `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` and
`FormalConjectures/ErdosProblems/1182.lean`), Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0. Changes: the attributes of that repository are
omitted, and the placeholder `erdos_1182.parts.i.answer` is given its value.
-/
module

public import Mathlib

/-!
# Erdős Problem 1182: definitions

The definitions used by the statements, with the same names and bodies as in `Challenge.lean`.
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos1182

/-- A graph `G` on `n` vertices is *$3$-good* (in the sense of [BEFRS80], where a connected graph
is called $m$-good if $R(K_m,G)=(m-1)(n-1)+1$, here with $m=3$) if $R(K_3,G)=2n-1$, where $K_3$ is
`(⊤ : SimpleGraph (Fin 3))`. For connected `G` one always has $R(K_3,G)\ge 2n-1$ (see
`erdos_1182.variants.ramsey_ge`), so this says that the Ramsey number attains its lower bound. -/
def IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1

/-- $f(n)$: the largest number of edges of a connected $3$-good graph on $n$ vertices (this is
$g(n)$ in [BEFRS80]). A graph on $n$ vertices has at most $\binom n2$ edges and a path is
$3$-good (`erdos_1182.variants.chvatal`), so for $n\ge1$ the set is nonempty and bounded and
`sSup` is a genuine maximum. For $n=0$ there is no connected graph and `f 0 = 0`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = q ∧ IsTriangleGood G}

/-- $F(n)$: the largest $q\le\binom n2$ such that every connected graph on $n$ vertices with at
most $q$ edges is $3$-good (this is $f(n)$ in [BEFRS80]). The set below is downward closed, so
`sSup` is its maximum; for $n\ge3$ it equals one less than the least number of edges of a
connected graph on $n$ vertices that is not $3$-good.

The condition $q\le\binom n2$ is only needed for $n\le2$, where every connected graph is
$3$-good: it gives `F 2 = 1`, as in the table of [BEFRS80], and `F 0 = F 1 = 0`. For $n\ge3$ it is
automatic, because the connected graph $K_n$ is not $3$-good (the complement of the odd cycle
$C_{2n-1}$ shows $R(K_3,K_n)>2n-1$). -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

/-- If `q ≤ n.choose 2` and every connected graph on `n` vertices with at most `q` edges is
$3$-good, then `q ≤ F n`. -/
theorem le_F {n q : ℕ} (hq : q ≤ n.choose 2)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G) :
    q ≤ F n := by
  unfold F
  refine le_csSup ⟨n.choose 2, ?_⟩ ⟨hq, h⟩
  rintro p ⟨hp, -⟩
  exact hp

/-- The order of magnitude of `f`: $n^{3/2}\sqrt{\log n}$. In Formal Conjectures this definition
is a placeholder whose value is to be determined. -/
noncomputable def erdos_1182.parts.i.answer : ℕ → ℝ :=
  fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)

/-- The order of magnitude of `F`: $n$. -/
def erdos_1182.parts.ii.answer : ℕ → ℝ := fun n ↦ (n : ℝ)

end Erdos1182

end
