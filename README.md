# Erdős Problem 1182 in Lean 4

A Lean 4 proof, checked against Mathlib, that the two functions of Erdős Problem 1182 have the
orders of magnitude

    f(n) = Θ(n^{3/2} (log n)^{1/2})        and        F(n) = Θ(n).

The upper bound for `f` was open in the refereed literature when this proof was written
(November 2026). The results about `F` are known. Everything here was produced by an AI system
and checked by the Lean kernel; no human has reviewed the mathematics. See "How this was
produced" and "Limits" below.

## The problem

For graphs `G`, `H`, the Ramsey number `R(G, H)` is the least `N` such that every red/blue
colouring of the edges of `K_N` contains a red copy of `G` or a blue copy of `H`. A connected
graph `G` on `n` vertices always has `R(K_3, G) ≥ 2n - 1` (colour `K_{n-1,n-1}` red). Burr,
Erdős, Faudree, Rousseau and Schelp call `G` *3-good* when `R(K_3, G) = 2n - 1`, and define

- `f(n)`: the largest number of edges of a connected 3-good graph on `n` vertices
  (called `g(n)` in their paper);
- `F(n)`: the largest `q` such that every connected graph on `n` vertices with at most `q` edges
  is 3-good (called `f(n)` in their paper).

Erdős Problem 1182 asks to estimate `f(n)` and `F(n)`, and whether `F(n)/n → ∞`.

## What is proved

`Challenge.lean` states the results and imports only Mathlib. Its definitions and statements are
copied from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(commit `ea8e3e1`, file `FormalConjectures/ErdosProblems/1182.lean`; `graphRamsey` is from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`). The only changes are that
the attributes of that repository are omitted, some docstrings are shortened, and the placeholder
`erdos_1182.parts.i.answer` is given the value `fun n ↦ n^(3/2) * √(log n)`.

| Declaration in `Challenge.lean` | Statement | Status before this work |
|---|---|---|
| `erdos_1182.parts.i` | `f(n) = Θ(n^{3/2} √(log n))` | lower bound known; upper bound open in the refereed literature |
| `erdos_1182.parts.ii` | `F(n) = Θ(n)` | known |
| `erdos_1182.parts.iii` | `F(n)/n` does not tend to infinity | known |
| `erdos_1182.variants.ramsey_ge` | `R(K_3, G) ≥ 2n - 1` for connected `G` | textbook |
| `erdos_1182.variants.chvatal` | every tree on `n` vertices is 3-good | known (Chvátal) |
| `erdos_1182.variants.F_ge_pred` | `F(n) ≥ n - 1` for `n ≥ 2` | known |
| `erdos_1182.variants.f_lower` | `f(n) > A n^{3/2} √(log n)` for large `n` | known (BEFRS, Theorem 2) |
| `erdos_1182.variants.f_upper` | `f(n) < B n^{5/3} (log n)^{2/3}` for large `n` | known (BEFRS, Theorem 2) |

"Estimate" is read as "determine the order of magnitude" (a `Θ` statement). This is the reading
of Formal Conjectures.

`Solution.lean` proves declarations with the same names and statements. The proofs are in the
library `Erdos1182` (27 modules, about 10,500 lines). Every theorem depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## What was known, and what is claimed as new

- `n^{3/2} (log n)^{1/2} ≪ f(n) ≪ n^{5/3} (log n)^{2/3}`: Burr, Erdős, Faudree, Rousseau and
  Schelp, *An extremal problem in generalized Ramsey theory*, Ars Combin. 10 (1980), 193–203,
  Theorem 2. The lower bound uses the graph `K_1 + (t K_k ∪ s K_1)` and the bound
  `R(3, k) = O(k² / log k)` of Ajtai, Komlós and Szemerédi.
- `f(n) ≪ n^{3/2} log n`: a consequence of B. Sudakov, *Ramsey numbers and the size of graphs*,
  SIAM J. Discrete Math. 21 (2007), 980–986 (arXiv:0706.4102), Theorem 1.1 with `s = 3`:
  `r(K_3, G) ≥ c (m / log m)^{2/3}` for every graph `G` with `m` edges. In its concluding remarks
  that paper states the belief that `r(K_3, G) ≥ c m^{2/3} / (log m)^{1/3}`; this would give the
  upper bound proved here.
- A preprint, *Minimum Ramsey numbers for graphs with a prescribed number of edges* (author
  "Anonymous", Zenodo, DOI 10.5281/zenodo.22697303, 10 September 2026), claims that bound and
  `f(n) = Θ(n^{3/2} √(log n))`. It is not refereed and, by its own declaration, AI-generated.
  Its Lean archive takes the concentration estimates for the triangle-free process as a
  hypothesis. That code was read but neither compiled nor used here.
- `F(n) ≥ n - 1` follows from Chvátal's theorem `R(K_m, T) = (m-1)(n-1) + 1` for trees
  (J. Graph Theory 1 (1977), 93). `F(n) ≤ 84 n` is due to Brandt (*Expanding graphs and Ramsey
  numbers*, preprint A 96-24, Freie Universität Berlin, 1996), and `F(n) < 50 n` for large `n`
  follows from Nikiforov and Rousseau (*Ramsey goodness and beyond*, Combinatorica 29 (2009),
  227–262). These three papers were not opened for this work; the statements are quoted from
  the Formal Conjectures file.

What is claimed as new: a complete proof of `f(n) = O(n^{3/2} (log n)^{1/2})`, including the
concentration analysis of the triangle-free process, in Lean. Novelty beyond this was not
established: the literature search was a web search on 27 November 2026 (arXiv, the sources
above, and the page for this problem on erdosproblemaday.com, which listed it as open with the
bounds above). erdosproblems.com was not consulted, because its robots.txt asks AI agents not to
read it. The strategy of the proof is that of the preprint above; the analysis of the process
goes back to Bohman's work on the triangle-free process.

The proofs of the statements about `F` were written without the original papers. The upper bound
obtained is `F(n) ≤ 513 n` for `n ≥ 82`, weaker than the published constants.

## Outline of the proofs

Module names are in brackets (all under `Erdos1182/`).

**Lower bound for `f`** [`Shearer`, `Lower`]. A triangle-free graph with maximum degree `d` on `N`
vertices has an independent set of size `N log₂ d / (4d)` (a Shearer-type bound, by double
counting over all independent sets). Hence `R(3, k) ≤ N` when `4k² ≤ N log₂ k`, and the graph
`K_1 + (t K_k ∪ s K_1)` embeds in the complement of every triangle-free graph on `2n - 1`
vertices.

**The published upper bound** [`Upper`]. Sudakov's argument for `K_3`, written as a count over
colourings.

**The sharp upper bound for `f`** is reduced to a statement about one scale `N`:

> `BlockerAt A N`: every graph `H` with `1 ≤ k ≤ N` vertices, maximum degree at most `N^{9/10}`
> and at least `A k √(N log N)` edges has a triangle-free graph `C` on `N` vertices such that every
> injection of `V(H)` sends some edge of `H` to an edge of `C`.

1. [`Reduction`] If `BlockerAt A N` holds for all large `N`, then `f(n) = O(n^{3/2} √(log n))`.
   With `N = 2n - 1`, a graph with many edges contains a subgraph of maximum degree at most
   `N^{9/10}` that is still dense enough (degree splitting into three cases).
2. [`Proc`] The triangle-free process on `K_N` is treated without measure theory. A history is
   a list of pairs; a pair is *open* if it can be added without creating a triangle; the
   expectation of a function after `r` uniformly random open choices is defined by a finite
   recursion (`massFrom`). Master lemma (`massFrom_goodAll_ge`): if nonnegative potentials are
   supermartingales along good histories and one of them exceeds its threshold whenever a history
   stops being good, the mass of the histories that stay good is at least
   `1 - Σ_c Ψ_c(∅)/Λ_c`.
3. [`Step`] Exact one-step identities for the number `Q` of open pairs and, for each pair `uv`,
   the numbers `X(uv)` (vertices `w` with `uw`, `vw` both open) and `Y(uv)` (one of `uw`, `vw`
   chosen, the other open).
4. [`Traj`] A deterministic trajectory `(Q̂, x̂, ŷ)` defined by the same recursion with means in
   place of the counts, and error sequences `(eQ, eX, eY)` that accumulate without
   self-correction. The process is followed for `⌊(√γ/3) N^{3/2} √(log N)⌋` steps with
   `γ = 1/2000`; up to there `Q̂ ≥ C(N,2) N^{-γ}`.
5. [`Global`] A history is good if all open pairs have `X`, `Y` within the errors, all degrees
   are at most `N^{51/100}`, all codegrees at most `N^{1/40}`, and every edge set of the family
   keeps enough open pairs. Then `Q` follows the trajectory deterministically.
6. [`MartReal`, `Mart`, `WCount`, `Causes`, `Causes2`, `CausesW`] The potentials: exponential
   potentials for the deviations of `X` and `Y`, `2^{deg}/ρ^i`, `2^{codeg}/ρ^i`, and a
   Bennett-type potential for the open pairs of each edge set.
7. [`Assemble`, `Blocker`] Union bound: the good histories have mass at least `29/40`; a fixed
   copy of `H` is missed with mass at most `(1 - m/(5 C(N,2)))^{steps}`; there are at most `N^k`
   embeddings. So some history hits every copy of `H`, and its pairs form the graph `C`.
8. [`NumDefs`, `NumGlobalProof`, `NumEdgeProof`] All inequalities between the parameters, for
   large `N` (`A = 1000`).

Kim's bound `R(3, k) > c k² / log k` follows as a corollary (`ramsey3_lower_kim` in `Final`); it
is not among the compared statements.

**The bounds for `F`** [`TreeEmbed`, `Expander`, `C5`, `PartII`]. Lower bound: a triangle-free
graph on `2n - 1` vertices has a vertex of degree at least `n`, whose neighbourhood is
independent, or its complement has minimum degree at least `n - 1`, and a tree embeds greedily.
Upper bound: by counting, there is a graph with at most `512 n` edges in which any two disjoint
sets of `n/16` vertices are joined; a star makes it connected; the blow-up of the 5-cycle on
`2n - 1` vertices is triangle-free and blocks it.

## Limits

- The results for `f` are asymptotic. No explicit constant or threshold is given for the upper
  bound, and the thresholds used inside the proof are astronomically large (`log N ≥ 10000`).
- The statements use the definitions of Formal Conjectures. `f 0 = 0` and `F 0 = F 1 = 0` are
  conventions of those definitions (`sSup` over sets of natural numbers) and do not affect the
  asymptotic statements.
- `erdos_1182.parts.i` is stated with an explicit function. In Formal Conjectures the right-hand
  side is a placeholder; nothing here depends on that placeholder.
- No permitted axiom beyond the standard three is used. There is no `sorry` in the proof
  development; `Challenge.lean` contains `sorry` by design.
- No human has reviewed the mathematics or the fit between the formal statements and the
  problem.

## How this was produced

The proofs, the Lean code and this text were written by Claude (model: Claude Fable 5.2,
Anthropic) running in Claude Code, with subagents of the same model, on 27–28 November 2026.
The human author set the goal, chose what to publish, and did not check the mathematics. The
development was first written against Formal Conjectures itself (Lean v4.33.1), where it imports
the problem file directly, and was then ported to this standalone project (Lean v4.35.0-rc2,
module system). The earlier version is at
<https://github.com/Liesegang/formal-conjectures/tree/erdos-1182-attempt/Attempts/Erdos1182>.

A formalization of `erdos_1182.variants.chvatal` and `erdos_1182.variants.F_ge_pred` by another
author exists (`laughingbear/erdos-1182-lean`, linked from Formal Conjectures pull request 8292).
It was not used here.

## Building

    lake exe cache get
    lake build

Lean `v4.35.0-rc2`, Mathlib at the revision in `lake-manifest.json`. To inspect the axioms of a
result, add for example `#print axioms Erdos1182.erdos_1182.parts.i` to a file that imports
`Solution`.

## Licence

Apache License 2.0, see `LICENSE`. The definitions and statements copied from Formal Conjectures
are Copyright 2026 The Formal Conjectures Authors and are used under the same licence.
