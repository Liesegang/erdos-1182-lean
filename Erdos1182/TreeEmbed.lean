/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Summary

/-!
# Greedy embedding of a tree

A connected graph on `n` vertices with at most `n - 1` edges (a tree) embeds into every graph in
which each vertex has a neighbour outside any set of fewer than `n` vertices containing it.
-/

@[expose] public section

namespace Erdos1182

namespace TreeEmbedAux

universe u v

/-- A tree on `k ≤ n` vertices embeds into every graph `B` on a nonempty type in which each vertex
`w` has a `B`-neighbour outside every set `S ∋ w` with fewer than `n` elements. The proof is by
induction on `k`: remove a leaf, embed the rest, and send the leaf to a new neighbour of the image
of its only neighbour. -/
theorem exists_embedding_of_isTree {W : Type v} (B : SimpleGraph W) (hW : Nonempty W) (n : ℕ)
    (hB : ∀ (w : W) (S : Finset W), w ∈ S → S.card < n → ∃ w', w' ∉ S ∧ B.Adj w w') (k : ℕ) :
    k ≤ n → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsTree → Fintype.card V = k →
      ∃ φ : V → W, Function.Injective φ ∧ ∀ a b, G.Adj a b → B.Adj (φ a) (φ b) := by
  classical
  induction k with
  | zero =>
    intro _ V _ G hG hk
    have := hG.connected.nonempty
    exact absurd hk Fintype.card_ne_zero
  | succ k ih =>
    intro hkn V _ G hG hk
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · obtain ⟨w₀⟩ := hW
      exact ⟨fun _ => w₀, fun a b _ => Subsingleton.elim a b,
        fun a b hab => absurd (Subsingleton.elim a b) hab.ne⟩
    · obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨p, hvp, hp⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      have hT : (G.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce _⟩
      have hcard : Fintype.card ↥({v}ᶜ : Set V) = k := by
        have h1 : Fintype.card ↥({v}ᶜ : Set V) = (Finset.univ.erase v).card :=
          Fintype.card_of_subtype (Finset.univ.erase v) (fun x => by simp)
        have h2 : (Finset.univ.erase v).card = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        omega
      obtain ⟨φ', hφ'inj, hφ'adj⟩ :=
        ih (by omega) ↥({v}ᶜ : Set V) (G.induce ({v}ᶜ : Set V)) hT hcard
      have hmem : ∀ x : V, x ≠ v → x ∈ ({v}ᶜ : Set V) := fun x hx =>
        Set.mem_compl_singleton_iff.mpr hx
      have hpv : p ≠ v := (G.ne_of_adj hvp).symm
      obtain ⟨w', hw'S, hw'adj⟩ := hB (φ' ⟨p, hmem p hpv⟩) (Finset.univ.image φ')
        (Finset.mem_image_of_mem φ' (Finset.mem_univ _))
        (by rw [Finset.card_image_of_injective _ hφ'inj, Finset.card_univ, hcard]; omega)
      have hw' : ∀ x, φ' x ≠ w' := fun x hx =>
        hw'S (by rw [← hx]; exact Finset.mem_image_of_mem φ' (Finset.mem_univ x))
      obtain ⟨ψ, hψv, hψne⟩ : ∃ ψ : V → W, ψ v = w' ∧
          ∀ (x : V) (hx : x ≠ v), ψ x = φ' ⟨x, hmem x hx⟩ :=
        ⟨fun x => if hx : x = v then w' else φ' ⟨x, hmem x hx⟩, dite_eq_left rfl,
          fun x hx => dite_eq_right hx⟩
      refine ⟨ψ, fun a b hab => ?_, fun a b hab => ?_⟩
      · by_cases ha : a = v <;> by_cases hb : b = v
        · exact ha.trans hb.symm
        · rw [ha, hψv, hψne b hb] at hab
          exact absurd hab.symm (hw' _)
        · rw [hb, hψv, hψne a ha] at hab
          exact absurd hab (hw' _)
        · rw [hψne a ha, hψne b hb] at hab
          exact congrArg Subtype.val (hφ'inj hab)
      · by_cases ha : a = v <;> by_cases hb : b = v
        · exact absurd (ha.trans hb.symm) hab.ne
        · rw [ha] at hab
          have hbp : (⟨b, hmem b hb⟩ : ↥({v}ᶜ : Set V)) = ⟨p, hmem p hpv⟩ :=
            Subtype.ext (hp b hab)
          rw [ha, hψv, hψne b hb, hbp]
          exact hw'adj.symm
        · rw [hb] at hab
          have hap : (⟨a, hmem a ha⟩ : ↥({v}ᶜ : Set V)) = ⟨p, hmem p hpv⟩ :=
            Subtype.ext (hp a hab.symm)
          rw [hb, hψv, hψne a ha, hap]
          exact hw'adj
        · rw [hψne a ha, hψne b hb]
          exact hφ'adj ⟨a, hmem a ha⟩ ⟨b, hmem b hb⟩ hab

end TreeEmbedAux

/-- **Greedy embedding of trees.** Let `G` be a connected graph on `V` with at most
`Fintype.card V - 1` edges, and let `B` be a graph on a nonempty type `W` such that every vertex
`w` has a `B`-neighbour outside every set `S ∋ w` with fewer than `Fintype.card V` elements.
Then there is an injective map `V → W` sending edges of `G` to edges of `B`. -/
theorem exists_embedding_of_connected_of_card_edges {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (B : SimpleGraph W) (hG : G.Connected)
    (hE : G.edgeSet.ncard + 1 ≤ Fintype.card V) (hW : Nonempty W)
    (hB : ∀ (w : W) (S : Finset W), w ∈ S → S.card < Fintype.card V →
      ∃ w', w' ∉ S ∧ B.Adj w w') :
    ∃ φ : V → W, Function.Injective φ ∧ ∀ a b, G.Adj a b → B.Adj (φ a) (φ b) := by
  have hT : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hG, le_antisymm ?_ hG.card_vert_le_card_edgeSet_add_one⟩
    have h1 : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    have h2 : Nat.card G.edgeSet = G.edgeSet.ncard := Nat.card_coe_set_eq _
    omega
  exact TreeEmbedAux.exists_embedding_of_isTree B hW (Fintype.card V) hB (Fintype.card V) le_rfl
    V G hT rfl

end Erdos1182

end
