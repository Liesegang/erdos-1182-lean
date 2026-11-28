/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Assemble
public import Erdos1182.Reduction

/-!
# From the process to the blocker statement

The edge sets are the images of the edges of `H` under all embeddings of its vertex set into
`Fin N`; a valid history hitting all of them is a triangle-free graph meeting every copy of `H`.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

theorem blockerAt_of_num {A : ℝ} (hG : NumGlobal N) (hE : NumEdge A N) : BlockerAt A N := by
  intro α _ _ H _ hα hαN hdeg hedges
  have hm0 : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  have hmM : (H.edgeFinset.card : ℝ) ≤ (N.choose 2 : ℝ) := by
    have h1 := H.card_edgeFinset_le_card_choose_two
    have h2 := Nat.choose_le_choose 2 hαN
    exact_mod_cast h1.trans h2
  have hEH : EdgeHyp N (fun c : α ↪ Fin N => H.edgeFinset.map c.sym2Map)
      (H.edgeFinset.card : ℝ) :=
    { m0 := hm0
      card := fun c => by rw [card_map]
      deg := fun c a => by
        have hD : ∀ x, H.degree x ≤ ⌊(N : ℝ) ^ (9 / 10 : ℝ)⌋₊ := fun x => Nat.le_floor (hdeg x)
        have h1 := degW_map_le H c hD a
        have h2 : ((⌊(N : ℝ) ^ (9 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) :=
          Nat.floor_le (by positivity)
        exact le_trans (by exact_mod_cast h1) h2
      sub := fun c e he => by
        obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
        induction e₀ using Sym2.ind with
        | h a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₀
          rw [Function.Embedding.sym2Map_apply, Sym2.map_mk]
          exact mk_mem_openSet.mpr ⟨fun h => he₀.ne (c.injective h), notMem_empty _,
            fun w hw => notMem_empty _ hw.1⟩
      gpos := hE.gpos
      nS := hE.nS
      nW := hE.nW _ hm0 hmM
      cW0 := hE.cW0 _ hm0 }
  obtain ⟨f1, f2⟩ := hE.f2 (Fintype.card α) (H.edgeFinset.card : ℝ) hα hαN hedges hmM
  have hcard : (Fintype.card (α ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ Fintype.card α := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow N (Fintype.card α)
  have hρ0 := rho_nonneg hG.hN hmM
  obtain ⟨t, htv, htW⟩ := exists_history hG hEH hmM (by linarith)
    (le_trans (mul_le_mul_of_nonneg_right hcard (pow_nonneg hρ0 _)) f2)
  refine ⟨SimpleGraph.fromEdgeSet (t.toFinset : Set (Sym2 (Fin N))), ?_, ?_⟩
  · apply cliqueFree3_of_forall
    intro a b c hab hac hbc
    rw [SimpleGraph.fromEdgeSet_adj] at hab hac hbc
    exact (Valid.tf htv).2 a b c (mem_coe.mp hab.1) (mem_coe.mp hac.1) (mem_coe.mp hbc.1)
  · intro φ hφ
    obtain ⟨e, he⟩ := htW ⟨φ, hφ⟩
    obtain ⟨heW, het⟩ := mem_inter.mp he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp heW
    induction e₀ using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he₀
      rw [Function.Embedding.sym2Map_apply, Sym2.map_mk] at het
      refine ⟨a, b, he₀, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨mem_coe.mpr het, fun h => he₀.ne (hφ h)⟩

end TFP
end Erdos1182

end
