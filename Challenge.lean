/-
Statements for Erdős Problem 1182. Released under the Apache 2.0 license as described in the file
LICENSE.

The definitions and the statements are copied from Formal Conjectures
(https://github.com/google-deepmind/formal-conjectures, commit ea8e3e1, files
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` and
`FormalConjectures/ErdosProblems/1182.lean`), Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0. Changes: the attributes of that repository are
omitted, the docstrings are shortened, and the placeholder `erdos_1182.parts.i.answer` is given
its value.
-/
module

public import Mathlib

/-!
# Erdős Problem 1182: the statements

This file states the results. It imports only Mathlib.

For graphs `G`, `H` on finite vertex types, `SimpleGraph.graphRamsey G H` is the least `N` such
that every graph `C` on `N` vertices contains a copy of `G`, or its complement contains a copy of
`H` (the two-colour Ramsey number `R(G, H)`; `C` is the first colour).

A connected graph `G` on `n` vertices always has `R(K_3, G) ≥ 2n - 1`. It is called `3`-good when
equality holds. Erdős Problem 1182 (Burr, Erdős, Faudree, Rousseau and Schelp 1980; Erdős 1978)
asks to estimate

* `f n`: the largest number of edges of a connected `3`-good graph on `n` vertices;
* `F n`: the largest `q` such that every connected graph on `n` vertices with at most `q` edges
  is `3`-good;

and asks whether `F(n) / n → ∞`.

The principal result is `erdos_1182.parts.i`: `f(n) = Θ(n^{3/2} √(log n))`. Its lower bound is
due to Burr, Erdős, Faudree, Rousseau and Schelp. Its upper bound, `f(n) = O(n^{3/2} √(log n))`,
was open in the refereed literature when this proof was written; the best published bound was
`O(n^{3/2} log n)`, a consequence of a theorem of Sudakov (2007).

The other statements are known results: `erdos_1182.parts.ii` (`F(n) = Θ(n)`),
`erdos_1182.parts.iii` (`F(n)/n` does not tend to infinity), and the five `variants`.

"Estimate" is read as "determine the order of magnitude", that is, as a `Θ` statement. This is the
reading of Formal Conjectures, whose statements these are.
-/

@[expose] public section

open Filter Asymptotics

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

/-- The order of magnitude of `f`: $n^{3/2}\sqrt{\log n}$. In Formal Conjectures this definition
is a placeholder whose value is to be determined. -/
noncomputable def erdos_1182.parts.i.answer : ℕ → ℝ :=
  fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)

/--
**Erdős Problem 1182, first part: estimate $f(n)$.** The order of magnitude of $f(n)$ is
$n^{3/2}\sqrt{\log n}$.

Burr, Erdős, Faudree, Rousseau and Schelp [BEFRS80, Theorem 2] proved
$n^{3/2}(\log n)^{1/2}\ll f(n)\ll n^{5/3}(\log n)^{2/3}$. A theorem of Sudakov (2007) gives
$f(n)\ll n^{3/2}\log n$. The upper bound $f(n)\ll n^{3/2}(\log n)^{1/2}$ is the new part.
-/
theorem erdos_1182.parts.i :
    (fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop] erdos_1182.parts.i.answer := by
  sorry

/-- The order of magnitude of `F`: $n$. -/
def erdos_1182.parts.ii.answer : ℕ → ℝ := fun n ↦ (n : ℝ)

/--
**Erdős Problem 1182, second part: estimate $F(n)$.** $F(n)=\Theta(n)$. This is a known result:
$F(n)\ge n-1$ follows from Chvátal's theorem, and linear upper bounds are due to Brandt and to
Nikiforov and Rousseau.
-/
theorem erdos_1182.parts.ii :
    (fun n : ℕ ↦ (F n : ℝ)) =Θ[atTop] erdos_1182.parts.ii.answer := by
  sorry

/--
**Erdős Problem 1182, third part.** $F(n)/n$ does not tend to infinity. This is a known result
(Brandt).
-/
theorem erdos_1182.parts.iii :
    ¬ Tendsto (fun n : ℕ ↦ (F n : ℝ) / n) atTop atTop := by
  sorry

/--
It is trivial that $R(K_3,G)\geq 2n-1$ for any connected graph $G$ on $n$ vertices
([BEFRS80, p. 193]).
-/
theorem erdos_1182.variants.ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  sorry

/--
By a result of Chvátal, $R(K_3,T)=2n-1$ whenever $T$ is a tree on $n$ vertices.
-/
theorem erdos_1182.variants.chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    IsTriangleGood T := by
  sorry

/--
Every connected graph with at most $n-1$ edges is a tree, so Chvátal's theorem gives
$F(n)\geq n-1$.
-/
theorem erdos_1182.variants.F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n := by
  sorry

/--
Burr, Erdős, Faudree, Rousseau and Schelp [BEFRS80, Theorem 2]: there is a constant $A>0$ with
$An^{3/2}(\log n)^{1/2}<f(n)$ for all sufficiently large $n$.
-/
theorem erdos_1182.variants.f_lower :
    ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      A * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) < (f n : ℝ) := by
  sorry

/--
Burr, Erdős, Faudree, Rousseau and Schelp [BEFRS80, Theorem 2]: there is a constant $B>0$ with
$f(n)<Bn^{5/3}(\log n)^{2/3}$ for all sufficiently large $n$.
-/
theorem erdos_1182.variants.f_upper :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) < B * (n : ℝ) ^ (5 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
  sorry

end Erdos1182

end
