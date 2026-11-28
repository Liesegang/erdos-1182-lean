/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Defs

/-!
# Erdős Problem 1182 — basic API

Elementary facts about the Ramsey number `R(K_3, G)` as it is defined in Formal Conjectures
(`SimpleGraph.graphRamsey`), and about the extremal function `Erdos1182.f`.

* `RamseySet G` is the set whose infimum is `R(K_3, G)`; it is upward closed.
* `two_mul_sub_two_notMem`: the Chvátal–Harary lower bound, `2n - 2 ∉ RamseySet G` for a connected
  graph `G` on `n` vertices.
* `le_f_of_embeds`: a connected graph on `n` vertices that embeds in the complement of every
  triangle-free graph on `2n - 1` vertices has at most `f n` edges.
* `f_le_of_forall_exists`: if every connected graph on `n` vertices with more than `B` edges
  is avoided by the complement of some triangle-free graph on `2n - 1` vertices, then `f n ≤ B`.
-/

@[expose] public section

open SimpleGraph

namespace Erdos1182

/-- The set of `N` such that every graph on `N` vertices contains a triangle or its complement
contains `G`. By definition `R(K_3, G) = sInf (RamseySet G)`. -/
def RamseySet {β : Type*} (G : SimpleGraph β) : Set ℕ :=
  {N | ∀ C : SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}

theorem graphRamsey_eq_sInf {β : Type*} [Fintype β] (G : SimpleGraph β) :
    graphRamsey (⊤ : SimpleGraph (Fin 3)) G = sInf (RamseySet G) := rfl

/-- A graph contains no copy of `K_3` iff it is `CliqueFree 3`. -/
theorem not_top_isContained_iff {α : Type*} (C : SimpleGraph α) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsContained C ↔ C.CliqueFree 3 := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin, IsContained, not_nonempty_iff]

/-- Three pairwise adjacent vertices contradict `CliqueFree 3`. -/
theorem CliqueFree3.false {α : Type*} {C : SimpleGraph α} (h : C.CliqueFree 3) {a b c : α}
    (hab : C.Adj a b) (hac : C.Adj a c) (hbc : C.Adj b c) : False := by
  classical
  exact h {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- A graph in which no three vertices are pairwise adjacent is `CliqueFree 3`. -/
theorem cliqueFree3_of_forall {α : Type*} {C : SimpleGraph α}
    (h : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False) : C.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  exact h a b c hab hac hbc

/-- `G` is contained in the complement of `C` iff there is an injective map of the vertices
sending edges of `G` to non-edges of `C`. -/
theorem isContained_compl_iff {α β : Type*} (G : SimpleGraph β) (C : SimpleGraph α) :
    G.IsContained Cᶜ ↔
      ∃ φ : β → α, Function.Injective φ ∧ ∀ a b, G.Adj a b → ¬ C.Adj (φ a) (φ b) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c, c.injective, fun a b hab => ((compl_adj _ _ _).mp (c.toHom.map_adj hab)).2⟩
  · rintro ⟨φ, hφ, h⟩
    exact ⟨⟨⟨φ, fun {a b} hab => (compl_adj _ _ _).mpr ⟨fun e => hab.ne (hφ e), h a b hab⟩⟩, hφ⟩⟩

theorem mem_ramseySet_iff {β : Type*} (G : SimpleGraph β) (N : ℕ) :
    N ∈ RamseySet G ↔ ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 →
      ∃ φ : β → Fin N, Function.Injective φ ∧ ∀ a b, G.Adj a b → ¬ C.Adj (φ a) (φ b) := by
  change (∀ C : SimpleGraph (Fin N), _ ∨ _) ↔ _
  refine forall_congr' fun C => ?_
  rw [← isContained_compl_iff, ← not_top_isContained_iff]
  tauto

/-- `RamseySet G` is upward closed. -/
theorem ramseySet_mono {β : Type*} (G : SimpleGraph β) {N N' : ℕ} (h : N ≤ N')
    (hN : N ∈ RamseySet G) : N' ∈ RamseySet G := by
  rw [mem_ramseySet_iff] at hN ⊢
  intro C' hC'
  let e : Fin N → Fin N' := Fin.castLE h
  have he : Function.Injective e := Fin.castLE_injective h
  obtain ⟨φ, hφ, hφ'⟩ := hN (C'.comap e) (hC'.comap ⟨(Embedding.comap ⟨e, he⟩ C').toCopy⟩)
  exact ⟨e ∘ φ, he.comp hφ, fun a b hab => hφ' a b hab⟩

/-- If `2n - 1 ∈ RamseySet G` and `2n - 2 ∉ RamseySet G`, then `R(K_3, G) = 2n - 1`. -/
theorem isTriangleGood_of {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (h1 : 2 * n - 1 ∈ RamseySet G) (h2 : 2 * n - 2 ∉ RamseySet G) : IsTriangleGood G := by
  unfold IsTriangleGood
  rw [graphRamsey_eq_sInf]
  refine le_antisymm (Nat.sInf_le h1) ?_
  by_contra hlt
  push Not at hlt
  have hmem : sInf (RamseySet G) ∈ RamseySet G := Nat.sInf_mem ⟨_, h1⟩
  exact h2 (ramseySet_mono G (by omega) hmem)

/-- If `2n - 1 ∉ RamseySet G` then `G` is not `K_3`-good. -/
theorem not_isTriangleGood_of {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (h1 : 2 * n - 1 ∉ RamseySet G) : ¬ IsTriangleGood G := by
  intro hgood
  unfold IsTriangleGood at hgood
  rw [graphRamsey_eq_sInf] at hgood
  by_cases hne : (RamseySet G).Nonempty
  · exact h1 (hgood ▸ Nat.sInf_mem hne)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty] at hgood
    omega

/-- **Chvátal–Harary lower bound.** If `G` is a connected graph on `n` vertices, then the complete
bipartite graph `K_{n-1,n-1}` shows `2n - 2 ∉ RamseySet G`, i.e. `R(K_3, G) > 2n - 2`. -/
theorem two_mul_sub_two_notMem {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 2 ∉ RamseySet G := by
  have hn : 1 ≤ n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.one_le_iff_ne_zero.mpr (fun h => (h ▸ v).elim0)
  rw [mem_ramseySet_iff]
  push Not
  let e : Fin (2 * n - 2) ≃ Fin (n - 1) ⊕ Fin (n - 1) :=
    (finCongr (by omega)).trans finSumFinEquiv.symm
  let side : Fin (2 * n - 2) → Bool := fun i => (e i).isLeft
  let C : SimpleGraph (Fin (2 * n - 2)) :=
    { Adj := fun i j => side i ≠ side j
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun i h => h rfl⟩ }
  refine ⟨C, ?_, ?_⟩
  · refine cliqueFree3_of_forall fun a b c hab hac hbc => ?_
    change side a ≠ side b at hab
    change side a ≠ side c at hac
    change side b ≠ side c at hbc
    revert hab hac hbc
    cases side a <;> cases side b <;> cases side c <;> simp
  · intro φ hφ
    by_contra hcon
    push Not at hcon
    have hadj : ∀ a b, G.Adj a b → side (φ a) = side (φ b) := by
      intro a b hab
      have := hcon a b hab
      change ¬ (side (φ a) ≠ side (φ b)) at this
      exact not_not.mp this
    have hreach : ∀ a b, G.Reachable a b → side (φ a) = side (φ b) := by
      rintro a b ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    have hconst : ∀ a b, side (φ a) = side (φ b) := fun a b => hreach a b (hG.preconnected a b)
    -- collapse the two sides onto `Fin (n - 1)`
    let ψ : Fin n → Fin (n - 1) := fun a => Sum.elim id id (e (φ a))
    have hψ : Function.Injective ψ := by
      intro a b hab
      have hs := hconst a b
      apply hφ
      apply e.injective
      simp only [ψ] at hab
      simp only [side] at hs
      revert hab hs
      cases e (φ a) <;> cases e (φ b) <;> simp
    have := Fintype.card_le_of_injective ψ hψ
    simp only [Fintype.card_fin] at this
    omega

/-- For connected `G`, being `K_3`-good is equivalent to `2n - 1 ∈ RamseySet G`. -/
theorem isTriangleGood_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    IsTriangleGood G ↔ 2 * n - 1 ∈ RamseySet G := by
  have hn : 1 ≤ n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.one_le_iff_ne_zero.mpr (fun h => (h ▸ v).elim0)
  constructor
  · intro h
    by_contra hcon
    exact not_isTriangleGood_of hn G hcon h
  · intro h
    exact isTriangleGood_of hn G h (two_mul_sub_two_notMem G hG)

/-- The number of edges of a graph on `n` vertices is at most `n.choose 2`. -/
theorem ncard_edgeSet_le {n : ℕ} (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  have h := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at h
  rwa [← Set.ncard_coe_finset, coe_edgeFinset] at h

/-- The set in the definition of `f n` is bounded above. -/
theorem bddAbove_f_set (n : ℕ) :
    BddAbove {q : ℕ | ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ G.edgeSet.ncard = q ∧ IsTriangleGood G} :=
  ⟨n.choose 2, by rintro q ⟨G, -, rfl, -⟩; exact ncard_edgeSet_le G⟩

/-- A connected `K_3`-good graph on `n` vertices has at most `f n` edges. -/
theorem ncard_edgeSet_le_f {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hgood : IsTriangleGood G) : G.edgeSet.ncard ≤ f n :=
  le_csSup (bddAbove_f_set n) ⟨G, hG, rfl, hgood⟩

/-- `f n ≤ n.choose 2`. -/
theorem f_le_choose (n : ℕ) : f n ≤ n.choose 2 :=
  csSup_le' (by rintro q ⟨G, -, rfl, -⟩; exact ncard_edgeSet_le G)

/-- To bound `f n` from above it suffices to bound the number of edges of every connected
`K_3`-good graph. -/
theorem f_le_of_forall {n B : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → IsTriangleGood G → G.edgeSet.ncard ≤ B) :
    f n ≤ B :=
  csSup_le' (by rintro q ⟨G, hG, rfl, hgood⟩; exact h G hG hgood)

/-- **Upper bounds for `f`.** If for every connected graph `G` on `n` vertices with more than `B`
edges there is a triangle-free graph `C` on `2n - 1` vertices such that every injection of the
vertices of `G` sends some edge of `G` to an edge of `C`, then `f n ≤ B`. -/
theorem f_le_of_forall_exists {n B : ℕ} (hn : 1 ≤ n)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → B < G.edgeSet.ncard →
      ∃ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 ∧
        ∀ φ : Fin n → Fin (2 * n - 1), Function.Injective φ →
          ∃ a b, G.Adj a b ∧ C.Adj (φ a) (φ b)) :
    f n ≤ B := by
  refine f_le_of_forall fun G hG hgood => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC, hCφ⟩ := h G hG hlt
  refine not_isTriangleGood_of hn G ?_ hgood
  rw [mem_ramseySet_iff]
  push Not
  exact ⟨C, hC, fun φ hφ => hCφ φ hφ⟩

/-- **Lower bounds for `f`.** Let `G` be a connected graph on a vertex type with `n` elements.
If for every triangle-free graph `C` on `2n - 1` vertices there is an injection of the vertices of
`G` sending edges of `G` to non-edges of `C`, then `G` has at most `f n` edges. -/
theorem le_f_of_embeds {V : Type*} [Fintype V] {n : ℕ} (hcard : Fintype.card V = n)
    (G : SimpleGraph V) (hG : G.Connected)
    (h : ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
      ∃ φ : V → Fin (2 * n - 1), Function.Injective φ ∧ ∀ a b, G.Adj a b → ¬ C.Adj (φ a) (φ b)) :
    G.edgeSet.ncard ≤ f n := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  let iso : G ≃g G' := Iso.map e G
  have hG' : G'.Connected := iso.connected_iff.mp hG
  have hgood : IsTriangleGood G' := by
    rw [isTriangleGood_iff G' hG', mem_ramseySet_iff]
    intro C hC
    obtain ⟨φ, hφ, hφ'⟩ := h C hC
    refine ⟨φ ∘ e.symm, hφ.comp e.symm.injective, fun a b hab => hφ' _ _ ?_⟩
    exact iso.symm.map_rel_iff.mpr hab
  have hcardE : G.edgeSet.ncard = G'.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr iso.mapEdgeSet
  rw [hcardE]
  exact ncard_edgeSet_le_f G' hG' hgood

end Erdos1182

end
