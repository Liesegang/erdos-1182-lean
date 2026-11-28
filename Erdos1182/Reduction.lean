/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Summary

/-!
# Erdős Problem 1182 (i): reduction of the upper bound to a blocker statement

This part proves no upper bound by itself. It reduces

  `f(n) = O(n^{3/2} √(log n))`

to `BlockerStatement`: for all large `N`, every graph `H` on at least one and at most `N` vertices
with maximum degree at most `N^{9/10}` and at least `A · v(H) · √(N log N)` edges is *blocked* by
some triangle-free graph `C` on `N` vertices (every injection of `V(H)` into `V(C)` sends an edge of
`H` to an edge of `C`).

* `f_isBigO_of_blocker : BlockerStatement → f(n) = O(n^{3/2} √(log n))`;
* `f_isTheta_of_blocker : BlockerStatement → f(n) = Θ(n^{3/2} √(log n))`
  (with `isBigO_f_lower` from the summary part).

`BlockerStatement` is a hypothesis in this part; it is proved in `FinalPart`
(`blockerStatement`).

The hypothesis `0 < Fintype.card α` in `BlockerAt` cannot be dropped: the graph with no vertices
satisfies the other three hypotheses (`0 ≤ N`, no vertex, `A · 0 · √(N log N) ≤ 0`), but it has no
edge, so it is blocked by nothing.

## The reduction

It is the degree-splitting argument (Lemma 3 of the Zenodo preprint cited in `NOTES.md`), in the
following form. Put `N = 2n - 1`, `d = ⌊N^{9/10}⌋`, `k = ⌈A √(N log N)⌉`.
A graph `G` on `n` vertices with at least `8kn` edges has a subgraph `G₀` with exactly `8kn` edges.
Let `U` be the set of vertices of `G₀`-degree `> d` and `h = |U|`; then `h (d+1) ≤ 16kn`, so
`2h ≤ d` and `2h ≤ n` for large `n`. Counting ordered adjacent pairs,

  `2 e(G₀) = Q + P + 2R`,

with `Q`, `P`, `R` the numbers of such pairs inside `U`, inside `Uᶜ`, and from `Uᶜ` to `U`. One of
`2P`, `2Q`, `2R` is at least `e(G₀)`, and correspondingly one takes

* the edges of `G₀` inside `Uᶜ` (degrees `≤ d` by the definition of `U`), `S = Uᶜ`;
* the edges of `G₀` inside `U` (degrees `≤ h`), `S = U`;
* the edges of `G₀` joining `U` to `T`, where `T ⊆ Uᶜ` consists of `h` vertices with the most
  neighbours in `U` (degrees `≤ 2h`), `S = T ∪ U`.

In each case the chosen graph `H` has all its edges inside the nonempty set `S`, maximum degree
`≤ d` and at least `k |S|` edges, so `BlockerAt A N` applies to `H` restricted to `S`.
The resulting bound is `f(n) ≤ 8kn ≤ (16A + 8) n^{3/2} √(log n)` for all large `n`.
-/

@[expose] public section

namespace Erdos1182

/-- At scale `N` with constant `A`: every graph `H` on at least one and at most `N` vertices with
maximum degree at most `N^(9/10)` and at least `A · v(H) · √(N log N)` edges is blocked by a
triangle-free graph on `N` vertices. -/
def BlockerAt (A : ℝ) (N : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (H : SimpleGraph α) [DecidableRel H.Adj],
    0 < Fintype.card α → Fintype.card α ≤ N →
    (∀ a, (H.degree a : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ)) →
    A * Fintype.card α * Real.sqrt (N * Real.log N) ≤ H.edgeFinset.card →
    ∃ C : SimpleGraph (Fin N), C.CliqueFree 3 ∧
      ∀ φ : α → Fin N, Function.Injective φ → ∃ a b, H.Adj a b ∧ C.Adj (φ a) (φ b)

def BlockerStatement : Prop := ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ N : ℕ in Filter.atTop, BlockerAt A N

section Combinatorics

open Finset SimpleGraph

/-- **Selecting the heaviest elements.** If `s` has `k + c` elements, some `k`-subset `T` of `s`
carries at least the fraction `k / |s|` of the total weight. -/
theorem exists_subset_card_eq_mul_sum_le {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (k c : ℕ) :
    ∀ s : Finset ι, s.card = k + c →
      ∃ T ⊆ s, T.card = k ∧ k * ∑ i ∈ s, w i ≤ s.card * ∑ i ∈ T, w i := by
  induction c with
  | zero =>
    intro s hs
    have hk : s.card = k := hs
    exact ⟨s, Subset.refl s, hk, by rw [hk]⟩
  | succ c ih =>
    intro s hs
    have hne : s.Nonempty := by
      rw [← Finset.card_pos]
      omega
    -- remove an element of least weight and use induction
    obtain ⟨x, hx, hmin⟩ := s.exists_min_image w hne
    have hcard : (s.erase x).card = k + c := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨T, hT, hTk, hle⟩ := ih (s.erase x) hcard
    refine ⟨T, hT.trans (Finset.erase_subset _ _), hTk, ?_⟩
    have hsum : ∑ i ∈ s, w i = w x + ∑ i ∈ s.erase x, w i := (Finset.add_sum_erase s w hx).symm
    have hTw : k * w x ≤ ∑ i ∈ T, w i := by
      have h1 := Finset.card_nsmul_le_sum T w (w x)
        (fun i hi => hmin i (Finset.mem_of_mem_erase (hT hi)))
      rwa [hTk, smul_eq_mul] at h1
    rw [hcard] at hle
    rw [hsum, hs]
    calc k * (w x + ∑ i ∈ s.erase x, w i)
        = k * w x + k * ∑ i ∈ s.erase x, w i := by ring
      _ ≤ ∑ i ∈ T, w i + (k + c) * ∑ i ∈ T, w i := Nat.add_le_add hTw hle
      _ = (k + (c + 1)) * ∑ i ∈ T, w i := by ring

section Graph

variable {V : Type*}

/-- The graph of all edges of `G` with one end in `X` and the other end in `Y`. -/
def betweenGraph (G : SimpleGraph V) (X Y : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem betweenGraph_le (G : SimpleGraph V) (X Y : Finset V) : betweenGraph G X Y ≤ G :=
  fun _ _ h => h.1

theorem betweenGraph_adj_of {G : SimpleGraph V} {X Y : Finset V} {a b : V} (h : G.Adj a b)
    (ha : a ∈ X) (hb : b ∈ Y) : (betweenGraph G X Y).Adj a b :=
  ⟨h, Or.inl ⟨ha, hb⟩⟩

theorem betweenGraph_adj_mem [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V} {a b : V}
    (h : (betweenGraph G X Y).Adj a b) : a ∈ X ∪ Y ∧ b ∈ X ∪ Y := by
  rcases h.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb⟩
  · exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_left _ hb⟩

/-- A vertex all of whose neighbours lie in `S` has degree at most `|S|`. -/
theorem degree_le_card_of_adj_mem (H : SimpleGraph V) (v : V) [Fintype (H.neighborSet v)]
    (S : Finset V) (hS : ∀ b, H.Adj v b → b ∈ S) : H.degree v ≤ S.card := by
  rw [← H.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun b hb => hS b ((H.mem_neighborFinset v b).mp hb)

/-- Double counting: the number of adjacent pairs in `X × Y` equals that in `Y × X`. -/
theorem sum_card_filter_adj_comm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    ∑ x ∈ X, (Y.filter fun y => G.Adj x y).card = ∑ y ∈ Y, (X.filter fun x => G.Adj y x).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    if_congr (G.adj_comm x y) rfl rfl

variable [Fintype V]

/-- If `H` contains every edge of `G` from `X` to `Y`, then `H` has at least half as many edges as
there are `G`-adjacent pairs in `X × Y`. -/
theorem sum_card_filter_le_two_mul_card_edgeFinset (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (X Y : Finset V)
    (hH : ∀ a b, G.Adj a b → a ∈ X → b ∈ Y → H.Adj a b) :
    ∑ x ∈ X, (Y.filter fun y => G.Adj x y).card ≤ 2 * H.edgeFinset.card := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  calc ∑ x ∈ X, (Y.filter fun y => G.Adj x y).card
      ≤ ∑ x ∈ X, H.degree x := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_le_card fun y hy => ?_
        rw [Finset.mem_filter] at hy
        rw [SimpleGraph.mem_neighborFinset]
        exact hH x y hy.2 hx hy.1
    _ ≤ ∑ x, H.degree x := Finset.sum_le_sum_of_subset (Finset.subset_univ X)

variable [DecidableEq V]

/-- The neighbours of `v` split into those in `U` and those outside `U`. -/
theorem degree_eq_card_filter_add (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :
    G.degree v = (U.filter fun y => G.Adj v y).card + (Uᶜ.filter fun y => G.Adj v y).card := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp_rw [Finset.card_filter]
  exact (Finset.sum_add_sum_compl U _).symm

/-- **Degree splitting.** Let `G` be a graph with `m ≥ 1` edges on `n` vertices such that
`4m < (d+1)²`, `4m ≤ n(d+1)` and `8kn ≤ m`. Then there are a nonempty vertex set `S` and a subgraph
`H` of `G`, all of whose edges lie inside `S`, with maximum degree at most `d` and at least `k |S|`
edges. -/
theorem exists_bounded_degree_subgraph (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ)
    (h0 : 0 < G.edgeFinset.card)
    (h1 : 4 * G.edgeFinset.card < (d + 1) ^ 2)
    (h2 : 4 * G.edgeFinset.card ≤ Fintype.card V * (d + 1))
    (h3 : 8 * k * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ (S : Finset V) (H : SimpleGraph V), H ≤ G ∧ (∀ a b, H.Adj a b → a ∈ S ∧ b ∈ S) ∧
      S.Nonempty ∧
      ∀ [DecidableRel H.Adj], (∀ v, H.degree v ≤ d) ∧ k * S.card ≤ H.edgeFinset.card := by
  obtain ⟨m, hm⟩ : ∃ m, m = G.edgeFinset.card := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hm] at h0 h1 h2 h3
  rw [← hn] at h2 h3
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
    rw [hn0, zero_mul] at h2
    omega
  -- the set `U` of vertices of degree `> d`
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.filter fun v => d < G.degree v := ⟨_, rfl⟩
  have hUmem : ∀ v, v ∈ U ↔ d < G.degree v := fun v => by rw [hU]; simp
  obtain ⟨h, hh⟩ : ∃ h, h = U.card := ⟨_, rfl⟩
  have hdeg : ∑ v, G.degree v = 2 * m := by rw [hm]; exact G.sum_degrees_eq_twice_card_edges
  have hhd : h * (d + 1) ≤ 2 * m := by
    calc h * (d + 1) = U.card • (d + 1) := by rw [hh, smul_eq_mul]
      _ ≤ ∑ v ∈ U, G.degree v := Finset.card_nsmul_le_sum U _ _ fun v hv => (hUmem v).mp hv
      _ ≤ ∑ v, G.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ U)
      _ = 2 * m := hdeg
  have hhd' : 2 * h ≤ d := by
    have e1 : 2 * h * (d + 1) < (d + 1) * (d + 1) := by nlinarith
    have e2 := lt_of_mul_lt_mul_right e1 (Nat.zero_le _)
    omega
  have hhn : 2 * h ≤ n := by
    have e1 : 2 * h * (d + 1) ≤ n * (d + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_right e1 (Nat.succ_pos d)
  have hUc : Uᶜ.card = h + (n - 2 * h) := by
    rw [Finset.card_compl, ← hn, ← hh]
    omega
  have hUcn : Uᶜ.card ≤ n := by omega
  -- if some vertex has a neighbour in `U`, then `U` is not empty
  have hUne : ∀ X : Finset V, 0 < ∑ x ∈ X, (U.filter fun y => G.Adj x y).card → U.Nonempty := by
    intro X hX
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hX
    simp at hX
  -- ordered adjacent pairs inside `U`, inside `Uᶜ`, and from `Uᶜ` to `U`
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ x ∈ U, (U.filter fun y => G.Adj x y).card := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ x ∈ Uᶜ, (Uᶜ.filter fun y => G.Adj x y).card := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ x ∈ Uᶜ, (U.filter fun y => G.Adj x y).card := ⟨_, rfl⟩
  have hsplit : 2 * m = Q + P + 2 * R := by
    have e0 : ∑ x ∈ U, (Uᶜ.filter fun y => G.Adj x y).card = R := by
      rw [hR]
      exact sum_card_filter_adj_comm G U Uᶜ
    have e1 : ∑ v ∈ U, G.degree v = Q + R := by
      rw [hQ, ← e0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => degree_eq_card_filter_add G U v
    have e2 : ∑ v ∈ Uᶜ, G.degree v = R + P := by
      rw [hR, hP, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => degree_eq_card_filter_add G U v
    rw [← hdeg, ← Finset.sum_add_sum_compl U, e1, e2]
    ring
  have hcases : m ≤ 2 * P ∨ m ≤ 2 * Q ∨ m ≤ 2 * R := by omega
  have h3' : 8 * (k * n) ≤ m := by rw [← mul_assoc]; exact h3
  rcases hcases with hcase | hcase | hcase
  · -- most edges inside `Uᶜ`
    refine ⟨Uᶜ, betweenGraph G Uᶜ Uᶜ, betweenGraph_le G _ _, fun a b hab => ?_,
      Finset.card_pos.mp (by omega), ?_⟩
    · have hmem := betweenGraph_adj_mem hab
      rwa [Finset.union_self] at hmem
    · intro inst
      refine ⟨fun v => ?_, ?_⟩
      · by_cases hv : v ∈ U
        · refine (degree_le_card_of_adj_mem _ v ∅ fun b hb => ?_).trans (Nat.zero_le d)
          have hmem := (betweenGraph_adj_mem hb).1
          rw [Finset.union_self, Finset.mem_compl] at hmem
          exact absurd hv hmem
        · rw [hUmem] at hv
          exact (degree_le_of_le (betweenGraph_le G _ _)).trans (by omega)
      · have hE := sum_card_filter_le_two_mul_card_edgeFinset G (betweenGraph G Uᶜ Uᶜ) Uᶜ Uᶜ
          (fun a b hab ha hb => betweenGraph_adj_of hab ha hb)
        rw [← hP] at hE
        have e1 : k * Uᶜ.card ≤ k * n := Nat.mul_le_mul_left _ hUcn
        omega
  · -- most edges inside `U`
    refine ⟨U, betweenGraph G U U, betweenGraph_le G _ _, fun a b hab => ?_,
      hUne U (by rw [← hQ]; omega), ?_⟩
    · have hmem := betweenGraph_adj_mem hab
      rwa [Finset.union_self] at hmem
    · intro inst
      refine ⟨fun v => ?_, ?_⟩
      · refine (degree_le_card_of_adj_mem _ v U fun b hb => ?_).trans (by omega)
        have hmem := (betweenGraph_adj_mem hb).2
        rwa [Finset.union_self] at hmem
      · have hE := sum_card_filter_le_two_mul_card_edgeFinset G (betweenGraph G U U) U U
          (fun a b hab ha hb => betweenGraph_adj_of hab ha hb)
        rw [← hQ] at hE
        have e1 : k * U.card ≤ k * n := Nat.mul_le_mul_left _ (by omega)
        omega
  · -- most edges join `U` to `Uᶜ`: keep the `h` vertices of `Uᶜ` with most neighbours in `U`
    obtain ⟨T, -, hTcard, hTsum⟩ := exists_subset_card_eq_mul_sum_le
      (fun x => (U.filter fun y => G.Adj x y).card) h (n - 2 * h) Uᶜ hUc
    rw [← hR] at hTsum
    obtain ⟨RT, hRT⟩ : ∃ RT, RT = ∑ x ∈ T, (U.filter fun y => G.Adj x y).card := ⟨_, rfl⟩
    rw [← hRT] at hTsum
    have hScard : (T ∪ U).card ≤ 2 * h := by
      have e1 := Finset.card_union_le T U
      omega
    refine ⟨T ∪ U, betweenGraph G T U, betweenGraph_le G _ _,
      fun a b hab => betweenGraph_adj_mem hab,
      (hUne Uᶜ (by rw [← hR]; omega)).mono Finset.subset_union_right, ?_⟩
    intro inst
    refine ⟨fun v => ?_, ?_⟩
    · refine (degree_le_card_of_adj_mem _ v (T ∪ U) fun b hb =>
        (betweenGraph_adj_mem hb).2).trans ?_
      omega
    · have hE := sum_card_filter_le_two_mul_card_edgeFinset G (betweenGraph G T U) T U
        (fun a b hab ha hb => betweenGraph_adj_of hab ha hb)
      rw [← hRT] at hE
      obtain ⟨e, he⟩ : ∃ e, e = (betweenGraph G T U).edgeFinset.card := ⟨_, rfl⟩
      rw [← he] at hE ⊢
      have e1 : k * (T ∪ U).card ≤ k * (2 * h) := Nat.mul_le_mul_left _ hScard
      have a1 : h * (8 * (k * n)) ≤ h * m := Nat.mul_le_mul_left _ h3'
      have a2 : h * m ≤ h * (2 * R) := Nat.mul_le_mul_left _ hcase
      have a3 : h * R ≤ n * RT := hTsum.trans (Nat.mul_le_mul_right _ hUcn)
      have a4 : n * RT ≤ n * (2 * e) := Nat.mul_le_mul_left _ hE
      have a5 : n * (k * (2 * h)) ≤ n * e := by nlinarith
      exact e1.trans (Nat.le_of_mul_le_mul_left a5 hnpos)

end Graph

end Combinatorics

section Transfer

open Finset SimpleGraph

/-- **Using a blocker for a subgraph.** If `H ≤ G` has all its edges inside the nonempty set `S`,
and `H` satisfies the hypotheses of `BlockerAt A N` with `|S|` as the number of vertices, then `G`
is blocked by a triangle-free graph on `N` vertices. -/
theorem exists_blocker_of_subgraph {V : Type} [Fintype V] [DecidableEq V] {A : ℝ} {N : ℕ}
    (hB : BlockerAt A N) (G H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (S : Finset V) (hS : ∀ a b, H.Adj a b → a ∈ S ∧ b ∈ S) (hSne : S.Nonempty)
    (hcard : S.card ≤ N) (hdeg : ∀ v, (H.degree v : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ))
    (hedges : A * S.card * Real.sqrt (N * Real.log N) ≤ H.edgeFinset.card) :
    ∃ C : SimpleGraph (Fin N), C.CliqueFree 3 ∧
      ∀ φ : V → Fin N, Function.Injective φ → ∃ a b, G.Adj a b ∧ C.Adj (φ a) (φ b) := by
  -- restrict `H` to `S`: degrees do not increase and no edge is lost
  have hdeg' : ∀ a : {x // x ∈ S},
      (H.comap (Subtype.val : {x // x ∈ S} → V)).degree a ≤ H.degree a.1 := by
    intro a
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
    rw [Finset.mem_coe, mem_neighborFinset] at hx ⊢
    exact hx
  have hedge' : H.edgeFinset.card ≤
      (H.comap (Subtype.val : {x // x ∈ S} → V)).edgeFinset.card := by
    have hsub : H.edgeFinset ⊆ (H.comap (Subtype.val : {x // x ∈ S} → V)).edgeFinset.map
        (Function.Embedding.subtype (· ∈ S)).sym2Map := by
      intro e
      refine Sym2.ind (fun a b => ?_) e
      intro he
      rw [mem_edgeFinset, mem_edgeSet] at he
      obtain ⟨ha, hb⟩ := hS a b he
      refine Finset.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      rw [mem_edgeFinset, mem_edgeSet]
      exact he
    exact (Finset.card_le_card hsub).trans (Finset.card_map _).le
  obtain ⟨C, hC, hCφ⟩ := hB {x // x ∈ S} (H.comap (Subtype.val : {x // x ∈ S} → V))
    (by rw [Fintype.card_coe]; exact hSne.card_pos)
    (by rw [Fintype.card_coe]; exact hcard)
    (fun a => le_trans (by exact_mod_cast hdeg' a) (hdeg a.1))
    (by rw [Fintype.card_coe]; exact hedges.trans (by exact_mod_cast hedge'))
  refine ⟨C, hC, fun φ hφ => ?_⟩
  obtain ⟨a, b, hab, hCab⟩ := hCφ (fun x => φ x.1) (fun x y hxy => Subtype.ext (hφ hxy))
  exact ⟨a.1, b.1, hHG hab, hCab⟩

/-- **The finite step.** Let `d ≤ N^{9/10}` and `k ≥ A √(N log N)`, `k ≥ 1`. If `32kn < (d+1)²` and
`32kn ≤ n(d+1)`, then every graph on `1 ≤ n ≤ N` vertices with at least `8kn` edges is blocked by a
triangle-free graph on `N` vertices, provided `BlockerAt A N` holds. -/
theorem exists_blocker_of_card_edges {n N : ℕ} {A : ℝ} (hB : BlockerAt A N)
    (hn0 : 0 < n) (hnN : n ≤ N) (d k : ℕ) (hk0 : 0 < k)
    (hd : (d : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ))
    (hk : A * Real.sqrt (N * Real.log N) ≤ k)
    (h1 : 4 * (8 * k * n) < (d + 1) ^ 2) (h2 : 4 * (8 * k * n) ≤ n * (d + 1))
    (G : SimpleGraph (Fin n)) (hG : 8 * k * n ≤ G.edgeSet.ncard) :
    ∃ C : SimpleGraph (Fin N), C.CliqueFree 3 ∧
      ∀ φ : Fin n → Fin N, Function.Injective φ → ∃ a b, G.Adj a b ∧ C.Adj (φ a) (φ b) := by
  classical
  have hmcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hmcard] at hG
  -- keep exactly `8kn` edges
  obtain ⟨E₀, hE₀, hE₀card⟩ := Finset.exists_subset_card_eq hG
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : SimpleGraph (Fin n),
      G₀ = SimpleGraph.fromEdgeSet (E₀ : Set (Sym2 (Fin n))) := ⟨_, rfl⟩
  have hG₀G : G₀ ≤ G := by
    intro a b hab
    rw [hG₀, fromEdgeSet_adj] at hab
    have hmem := hE₀ (Finset.mem_coe.mp hab.1)
    rwa [mem_edgeFinset, mem_edgeSet] at hmem
  have hG₀E : G₀.edgeFinset = E₀ := by
    ext e
    rw [mem_edgeFinset, hG₀, edgeSet_fromEdgeSet]
    constructor
    · intro he
      exact Finset.mem_coe.mp he.1
    · intro he
      refine ⟨Finset.mem_coe.mpr he, ?_⟩
      have hmem := hE₀ he
      rw [mem_edgeFinset] at hmem
      rw [Sym2.mem_diagSet]
      exact G.not_isDiag_of_mem_edgeSet hmem
  have hcardG₀ : G₀.edgeFinset.card = 8 * k * n := by rw [hG₀E, hE₀card]
  have hpos : 0 < 8 * k * n := Nat.mul_pos (Nat.mul_pos (by norm_num) hk0) hn0
  obtain ⟨S, H, hHG₀, hS, hSne, hH⟩ := exists_bounded_degree_subgraph G₀ d k
    (by rw [hcardG₀]; exact hpos) (by rw [hcardG₀]; exact h1)
    (by rw [hcardG₀, Fintype.card_fin]; exact h2) (by rw [hcardG₀, Fintype.card_fin])
  obtain ⟨hdegH, hedgeH⟩ := hH
  refine exists_blocker_of_subgraph hB G H (hHG₀.trans hG₀G) S hS hSne ?_ ?_ ?_
  · exact (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]; exact hnN)
  · intro v
    exact le_trans (by exact_mod_cast hdegH v) hd
  · calc A * S.card * Real.sqrt (N * Real.log N)
        = (A * Real.sqrt (N * Real.log N)) * S.card := by ring
      _ ≤ k * S.card := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
      _ ≤ H.edgeFinset.card := by exact_mod_cast hedgeH

end Transfer

section Asymptotics

open Filter Asymptotics

/-- **Conditional upper bound.** If `BlockerStatement` holds, then `f(n) = O(n^{3/2} √(log n))`;
in fact `f(n) ≤ (16A + 8) n^{3/2} √(log n)` for all large `n`. The hypothesis is proved in
`FinalPart` (`blockerStatement`). -/
theorem f_isBigO_of_blocker (h : BlockerStatement) :
    (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) := by
  obtain ⟨A, hA, hev⟩ := h
  have hA0 : (0 : ℝ) < A := by linarith
  have htend : Tendsto (fun n : ℕ => 2 * n - 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ 2 * n - 1; omega) tendsto_id
  have hbig : ∀ᶠ N : ℕ in atTop, 128 * A + 32 ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine IsBigO.of_bound (16 * A + 8) ?_
  filter_upwards [htend.eventually (hev.and hbig), eventually_ge_atTop 3] with n hn hn3
  have hBl : BlockerAt A (2 * n - 1) := hn.1
  have hbigN : 128 * A + 32 ≤ ((2 * n - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := hn.2
  have hnN : n ≤ 2 * n - 1 := by omega
  have hnR3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  -- `x = N = 2n - 1` as a real number
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((2 * n - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hbigN
  have hx1 : 1 < x := by
    have h1 : 1 < 2 * n - 1 := by omega
    rw [hx]
    exact_mod_cast h1
  have hx0 : 0 < x := by linarith
  have hnx : (n : ℝ) ≤ x := by
    rw [hx]
    exact_mod_cast hnN
  have hx2n : x ≤ 2 * n := by
    have h1 : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    rw [hx]
    exact_mod_cast h1
  have hlogx0 : 0 < Real.log x := Real.log_pos hx1
  -- `L = √(N log N)`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.sqrt (x * Real.log x) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact Real.sqrt_pos.mpr (mul_pos hx0 hlogx0)
  -- powers of `x`
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = x ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (11 / 20 : ℝ) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact Real.rpow_nonneg hx0.le _
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow hx1.le (by norm_num)
  have hq2 : q ^ 2 = p * x := by
    rw [hq, hp, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add_one hx0.ne']
    norm_num
  have hlogp : Real.log x ≤ 10 * p := by
    have h1 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 10)
    have h2 : x ^ (1 / 10 : ℝ) / (1 / 10) = 10 * x ^ (1 / 10 : ℝ) := by ring
    rw [h2, ← hp] at h1
    exact h1
  have hLq : L ≤ 4 * q := by
    rw [hL, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have h1 : x * Real.log x ≤ x * (10 * p) := mul_le_mul_of_nonneg_left hlogp hx0.le
    have h2 : 0 ≤ p * x := mul_nonneg hp0 hx0.le
    calc x * Real.log x ≤ x * (10 * p) := h1
      _ ≤ 16 * (p * x) := by linarith
      _ = (4 * q) ^ 2 := by rw [mul_pow, hq2]; norm_num
  -- the one place where `n` must be large: `32 (A L + 1) ≤ N^{4/5}`
  have hkey : 32 * (A * L + 1) ≤ x ^ (4 / 5 : ℝ) := by
    have h1 : x ^ (4 / 5 : ℝ) = x ^ (1 / 4 : ℝ) * q := by
      rw [hq, ← Real.rpow_add hx0]
      norm_num
    have h2 : A * L ≤ A * (4 * q) := mul_le_mul_of_nonneg_left hLq hA0.le
    have h3 : (128 * A + 32) * q ≤ x ^ (1 / 4 : ℝ) * q :=
      mul_le_mul_of_nonneg_right hbigN (by linarith)
    rw [h1]
    nlinarith
  -- the integers `k = ⌈A L⌉` and `d = ⌊N^{9/10}⌋`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈A * L⌉₊ := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact Nat.ceil_pos.mpr (mul_pos hA0 hL0)
  have hk1 : A * L ≤ k := by rw [hk]; exact Nat.le_ceil _
  have hk2 : (k : ℝ) < A * L + 1 := by
    rw [hk]
    exact Nat.ceil_lt_add_one (mul_nonneg hA0.le hL0.le)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌊x ^ (9 / 10 : ℝ)⌋₊ := ⟨_, rfl⟩
  have hD0 : 0 ≤ x ^ (9 / 10 : ℝ) := Real.rpow_nonneg hx0.le _
  have hd1 : (d : ℝ) ≤ x ^ (9 / 10 : ℝ) := by rw [hd]; exact Nat.floor_le hD0
  have hd2 : x ^ (9 / 10 : ℝ) < (d : ℝ) + 1 := by rw [hd]; exact Nat.lt_floor_add_one _
  have h32k : (32 : ℝ) * k ≤ x ^ (4 / 5 : ℝ) := by linarith
  have h2' : 4 * (8 * k * n) ≤ n * (d + 1) := by
    have e1 : (32 : ℝ) * k < (d : ℝ) + 1 :=
      calc (32 : ℝ) * k ≤ x ^ (4 / 5 : ℝ) := h32k
        _ ≤ x ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        _ < (d : ℝ) + 1 := hd2
    have e2 : 32 * k < d + 1 := by exact_mod_cast e1
    nlinarith
  have h1' : 4 * (8 * k * n) < (d + 1) ^ 2 := by
    have e1 : x ^ (4 / 5 : ℝ) * x = (x ^ (9 / 10 : ℝ)) ^ 2 := by
      rw [← Real.rpow_add_one hx0.ne', ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    have e2 : (32 : ℝ) * k * n < ((d : ℝ) + 1) ^ 2 :=
      calc (32 : ℝ) * k * n ≤ x ^ (4 / 5 : ℝ) * x :=
            mul_le_mul h32k hnx hnpos.le (Real.rpow_nonneg hx0.le _)
        _ = (x ^ (9 / 10 : ℝ)) ^ 2 := e1
        _ < ((d : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ hd2 hD0 (by norm_num)
    have e3 : 32 * k * n < (d + 1) ^ 2 := by exact_mod_cast e2
    calc 4 * (8 * k * n) = 32 * k * n := by ring
      _ < (d + 1) ^ 2 := e3
  -- hence `f n ≤ 8kn`
  have hf : f n ≤ 8 * k * n := by
    refine f_le_of_forall_exists (by omega) fun G _ hGm => ?_
    exact exists_blocker_of_card_edges hBl (by omega) hnN d k hk0 (by rw [← hx]; exact hd1)
      (by rw [← hx, ← hL]; exact hk1) h1' h2' G hGm.le
  -- comparison with `n^{3/2} √(log n)`
  have hlogn : 1 ≤ Real.log n := by
    have h1 : Real.exp 1 ≤ n := le_trans Real.exp_one_lt_three.le hnR3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h1
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.sqrt (n * Real.log n) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact Real.sqrt_nonneg _
  have hnlog : 1 ≤ (n : ℝ) * Real.log n := by nlinarith
  have hY2 : Y ^ 2 = n * Real.log n := by rw [hY]; exact Real.sq_sqrt (by linarith)
  have hY1 : 1 ≤ Y := by
    rw [hY, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hnlog
  have hLY : L ≤ 2 * Y := by
    rw [hL, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have h1 : Real.log x ≤ 2 * Real.log n := by
      have h2 : Real.log x ≤ Real.log (2 * n) := Real.log_le_log hx0 hx2n
      rw [Real.log_mul (by norm_num) hnpos.ne'] at h2
      have h3 := Real.log_two_lt_d9
      linarith
    calc x * Real.log x ≤ (2 * n) * (2 * Real.log n) :=
          mul_le_mul hx2n h1 hlogx0.le (by linarith)
      _ = (2 * Y) ^ 2 := by rw [mul_pow, hY2]; ring
  have htarget : (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) = n * Y := by
    rw [rpow_three_halves hnpos, hY, Real.sqrt_mul hnpos.le]
    ring
  have hnY : 0 ≤ (n : ℝ) * Y := mul_nonneg hnpos.le hY0
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), htarget, Real.norm_of_nonneg hnY]
  have hfR : (f n : ℝ) ≤ 8 * k * n := by exact_mod_cast hf
  have h4 : (k : ℝ) ≤ A * (2 * Y) + 1 := by
    have h5 : A * L ≤ A * (2 * Y) := mul_le_mul_of_nonneg_left hLY hA0.le
    linarith
  have h6 : (8 : ℝ) * k * n ≤ 8 * (A * (2 * Y) + 1) * n := by
    have h7 : (8 : ℝ) * k ≤ 8 * (A * (2 * Y) + 1) := by linarith
    exact mul_le_mul_of_nonneg_right h7 hnpos.le
  have h8 : (n : ℝ) ≤ n * Y := by
    have h9 : (n : ℝ) * 1 ≤ n * Y := mul_le_mul_of_nonneg_left hY1 hnpos.le
    linarith
  calc (f n : ℝ) ≤ 8 * k * n := hfR
    _ ≤ 8 * (A * (2 * Y) + 1) * n := h6
    _ = 16 * A * (n * Y) + 8 * n := by ring
    _ ≤ 16 * A * (n * Y) + 8 * (n * Y) := by linarith
    _ = (16 * A + 8) * (n * Y) := by ring

/-- **Conditional answer to part (i).** If `BlockerStatement` holds, then
`f(n) = Θ(n^{3/2} √(log n))`. The hypothesis is proved in `FinalPart` (`blockerStatement`), which
gives `erdos_1182_i`. -/
theorem f_isTheta_of_blocker (h : BlockerStatement) :
    (fun n : ℕ => (f n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
  ⟨f_isBigO_of_blocker h, isBigO_f_lower⟩

end Asymptotics

end Erdos1182

end
