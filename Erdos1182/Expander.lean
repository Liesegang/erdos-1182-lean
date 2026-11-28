/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Summary

/-!
# Sparse graphs in which any two large disjoint sets are joined

By counting, there is a graph on `n` vertices with at most `512 n` edges in which any two disjoint
sets of at least `n / 16` vertices are joined by an edge.
-/

@[expose] public section

namespace Erdos1182

namespace ExpanderAux

open Finset

/- The graph of a function. -/

/-- The graph of a function `π : Fin n × Fin d → Fin n`: distinct vertices `u`, `v` are adjacent
when `π (u, j) = v` or `π (v, j) = u` for some `j`. -/
def graphOf {n d : ℕ} (π : Fin n × Fin d → Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ j, π (u, j) = v ∨ π (v, j) = u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graphOf_adj {n d : ℕ} (π : Fin n × Fin d → Fin n) (u v : Fin n) :
    (graphOf π).Adj u v ↔ u ≠ v ∧ ∃ j, π (u, j) = v ∨ π (v, j) = u := Iff.rfl

/-- The unordered pairs `{u, π (u, j)}`. -/
def edgeImage {n d : ℕ} (π : Fin n × Fin d → Fin n) : Finset (Sym2 (Fin n)) :=
  univ.image fun p : Fin n × Fin d => s(p.1, π p)

/-- The graph of `π : Fin n × Fin d → Fin n` has at most `n * d` edges. -/
theorem ncard_edgeSet_graphOf_le {n d : ℕ} (π : Fin n × Fin d → Fin n) :
    (graphOf π).edgeSet.ncard ≤ n * d := by
  have hsub : (graphOf π).edgeSet ⊆ (edgeImage π : Set (Sym2 (Fin n))) := by
    intro e he
    induction e with
    | _ u v =>
      rw [mem_coe, edgeImage, mem_image]
      obtain ⟨_, j, hj | hj⟩ :=
        (graphOf_adj π u v).mp ((SimpleGraph.mem_edgeSet (graphOf π)).mp he)
      · exact ⟨(u, j), mem_univ _, congrArg (fun w => s(u, w)) hj⟩
      · exact ⟨(v, j), mem_univ _, (congrArg (fun w => s(v, w)) hj).trans Sym2.eq_swap⟩
  calc (graphOf π).edgeSet.ncard ≤ (edgeImage π : Set (Sym2 (Fin n))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (edgeImage π).card := Set.ncard_coe_finset _
    _ ≤ (univ : Finset (Fin n × Fin d)).card := card_image_le
    _ = n * d := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/- Counting. -/

/-- The union bound, by counting: if the bad sets are too small in total, then some element lies
in none of them. -/
theorem exists_forall_notMem {ι α : Type*} [Fintype α] [DecidableEq α] (I : Finset ι)
    (bad : ι → Finset α) (c : ℕ) (hbad : ∀ i ∈ I, (bad i).card ≤ c)
    (hlt : I.card * c < Fintype.card α) : ∃ x : α, ∀ i ∈ I, x ∉ bad i := by
  by_contra hcon
  have hall : ∀ x : α, ∃ i ∈ I, x ∈ bad i := by
    intro x
    by_contra hx
    exact hcon ⟨x, fun i hi hxi => hx ⟨i, hi, hxi⟩⟩
  have hsub : (univ : Finset α) ⊆ I.biUnion bad := by
    intro x _
    obtain ⟨i, hi, hx⟩ := hall x
    exact mem_biUnion.mpr ⟨i, hi, hx⟩
  have hle : Fintype.card α ≤ I.card * c :=
    calc Fintype.card α = (univ : Finset α).card := card_univ.symm
      _ ≤ (I.biUnion bad).card := card_le_card hsub
      _ ≤ ∑ i ∈ I, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ I, c := sum_le_sum hbad
      _ = I.card * c := by rw [sum_const, smul_eq_mul]
  exact absurd hlt (not_lt.mpr hle)

/-- The functions `π` that send no pair `(u, j)` with `u ∈ A` into `B`. -/
def badSet {n : ℕ} (d : ℕ) (A B : Finset (Fin n)) : Finset (Fin n × Fin d → Fin n) :=
  Fintype.piFinset fun p : Fin n × Fin d => if p.1 ∈ A then Bᶜ else univ

theorem mem_badSet {n d : ℕ} {A B : Finset (Fin n)} {π : Fin n × Fin d → Fin n} :
    π ∈ badSet d A B ↔ ∀ u ∈ A, ∀ j, π (u, j) ∉ B := by
  rw [badSet, Fintype.mem_piFinset]
  constructor
  · intro h u hu j
    have huj := h (u, j)
    rw [ite_eq_left hu, mem_compl] at huj
    exact huj
  · intro h p
    split_ifs with hp
    · exact mem_compl.mpr (h p.1 hp p.2)
    · exact mem_univ _

/-- The number of bad functions for a pair of `s`-element sets. -/
theorem card_badSet {n d s : ℕ} (A B : Finset (Fin n)) (hA : A.card = s) (hB : B.card = s) :
    (badSet d A B).card = (n - s) ^ (s * d) * n ^ ((n - s) * d) := by
  have h1 : ∀ p : Fin n × Fin d,
      (if p.1 ∈ A then Bᶜ else (univ : Finset (Fin n))).card = if p.1 ∈ A then n - s else n := by
    intro p
    split_ifs
    · rw [card_compl, hB, Fintype.card_fin]
    · rw [card_univ, Fintype.card_fin]
  have h2 : (univ.filter fun p : Fin n × Fin d => p.1 ∈ A) = A ×ˢ (univ : Finset (Fin d)) := by
    ext p
    simp
  have h3 : (univ.filter fun p : Fin n × Fin d => ¬ p.1 ∈ A) = Aᶜ ×ˢ (univ : Finset (Fin d)) := by
    ext p
    simp
  rw [badSet, Fintype.card_piFinset]
  simp_rw [h1]
  rw [prod_ite, prod_const, prod_const, h2, h3]
  simp only [card_product, card_compl, card_univ, Fintype.card_fin, hA]

/-- The pairs of `s`-element subsets of `Fin n`. -/
def pairs (n s : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun P => P.1.card = s ∧ P.2.card = s

theorem mem_pairs {n s : ℕ} {P : Finset (Fin n) × Finset (Fin n)} :
    P ∈ pairs n s ↔ P.1.card = s ∧ P.2.card = s := by
  rw [pairs, mem_filter]
  exact and_iff_right (mem_univ _)

theorem card_pairs_le (n s : ℕ) : (pairs n s).card ≤ 4 ^ n :=
  calc (pairs n s).card ≤ (univ : Finset (Finset (Fin n) × Finset (Fin n))).card :=
        card_filter_le _ _
    _ = 2 ^ n * 2 ^ n := by
        rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    _ = (2 * 2) ^ n := (Nat.mul_pow 2 2 n).symm
    _ = 4 ^ n := by norm_num

/- Arithmetic. -/

theorem four_mul_lt : (4 : ℕ) * 15 ^ 32 < 16 ^ 32 := by norm_num

/-- The inequality behind the union bound. -/
theorem pow_arith {n s : ℕ} (hn : 1 ≤ n) (hs : n ≤ 16 * s) :
    4 ^ n * (n - s) ^ (s * 512) < n ^ (s * 512) := by
  have h1 : 16 * (n - s) ≤ 15 * n := by omega
  have h2 : 16 ^ (s * 512) * (n - s) ^ (s * 512) ≤ 15 ^ (s * 512) * n ^ (s * 512) :=
    calc 16 ^ (s * 512) * (n - s) ^ (s * 512) = (16 * (n - s)) ^ (s * 512) :=
          (Nat.mul_pow 16 (n - s) (s * 512)).symm
      _ ≤ (15 * n) ^ (s * 512) := Nat.pow_le_pow_left h1 _
      _ = 15 ^ (s * 512) * n ^ (s * 512) := Nat.mul_pow 15 n (s * 512)
  have h3 : 4 ^ n * 15 ^ (s * 512) < 16 ^ (s * 512) := by
    obtain ⟨t, ht⟩ : ∃ t, s * 512 = 32 * n + t := ⟨s * 512 - 32 * n, by omega⟩
    rw [ht]
    calc 4 ^ n * 15 ^ (32 * n + t) = (4 * 15 ^ 32) ^ n * 15 ^ t := by
          rw [Nat.pow_add, Nat.pow_mul, Nat.mul_pow, Nat.mul_assoc]
      _ < (16 ^ 32) ^ n * 16 ^ t :=
          Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left four_mul_lt (by omega))
            (Nat.pow_le_pow_left (by norm_num) t) (pow_pos (by norm_num) t)
      _ = 16 ^ (32 * n + t) := by rw [Nat.pow_add, Nat.pow_mul]
  have h4 : 0 < n ^ (s * 512) := pow_pos (by omega) _
  have h5 : 16 ^ (s * 512) * (4 ^ n * (n - s) ^ (s * 512)) < 16 ^ (s * 512) * n ^ (s * 512) :=
    calc 16 ^ (s * 512) * (4 ^ n * (n - s) ^ (s * 512))
        = 4 ^ n * (16 ^ (s * 512) * (n - s) ^ (s * 512)) := Nat.mul_left_comm _ _ _
      _ ≤ 4 ^ n * (15 ^ (s * 512) * n ^ (s * 512)) := Nat.mul_le_mul_left _ h2
      _ = 4 ^ n * 15 ^ (s * 512) * n ^ (s * 512) := (Nat.mul_assoc _ _ _).symm
      _ < 16 ^ (s * 512) * n ^ (s * 512) := Nat.mul_lt_mul_of_pos_right h3 h4
  exact Nat.lt_of_mul_lt_mul_left h5

/- The good function. -/

/-- There is a function `π` such that, for any two `s`-element sets `A` and `B`, some `π (u, j)`
with `u ∈ A` lies in `B`. -/
theorem exists_good {n s : ℕ} (hn : 1 ≤ n) (hs : n ≤ 16 * s) (hsn : s ≤ n) :
    ∃ π : Fin n × Fin 512 → Fin n, ∀ A B : Finset (Fin n), A.card = s → B.card = s →
      ∃ u ∈ A, ∃ j, π (u, j) ∈ B := by
  have hbad : ∀ P ∈ pairs n s,
      (badSet 512 P.1 P.2).card ≤ (n - s) ^ (s * 512) * n ^ ((n - s) * 512) := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_pairs.mp hP
    exact (card_badSet P.1 P.2 h1 h2).le
  have hpos : 0 < n ^ ((n - s) * 512) := pow_pos (by omega) _
  have hexp : s * 512 + (n - s) * 512 = n * 512 := by omega
  have hlt : (pairs n s).card * ((n - s) ^ (s * 512) * n ^ ((n - s) * 512))
      < Fintype.card (Fin n × Fin 512 → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc (pairs n s).card * ((n - s) ^ (s * 512) * n ^ ((n - s) * 512))
        ≤ 4 ^ n * ((n - s) ^ (s * 512) * n ^ ((n - s) * 512)) :=
          Nat.mul_le_mul_right _ (card_pairs_le n s)
      _ = 4 ^ n * (n - s) ^ (s * 512) * n ^ ((n - s) * 512) := (Nat.mul_assoc _ _ _).symm
      _ < n ^ (s * 512) * n ^ ((n - s) * 512) :=
          Nat.mul_lt_mul_of_pos_right (pow_arith hn hs) hpos
      _ = n ^ (n * 512) := by rw [← Nat.pow_add, hexp]
  obtain ⟨π, hπ⟩ :=
    exists_forall_notMem (pairs n s) (fun P => badSet 512 P.1 P.2) _ hbad hlt
  refine ⟨π, fun A B hA hB => ?_⟩
  have hAB : π ∉ badSet 512 A B := hπ (A, B) (mem_pairs.mpr ⟨hA, hB⟩)
  by_contra hcon
  exact hAB (mem_badSet.mpr fun u hu j hj => hcon ⟨u, hu, j, hj⟩)

end ExpanderAux

/-- **Sparse expanders exist.** For `n ≥ 1` there is a graph on `Fin n` with at most `512 n` edges
such that any two disjoint vertex sets with at least `n / 16` elements each are joined by an
edge. -/
theorem exists_sparse_expander {n : ℕ} (hn : 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ 512 * n ∧
      ∀ A B : Finset (Fin n), Disjoint A B → n ≤ 16 * A.card → n ≤ 16 * B.card →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  obtain ⟨π, hπ⟩ :=
    ExpanderAux.exists_good (s := (n + 15) / 16) hn (by omega) (by omega)
  refine ⟨ExpanderAux.graphOf π, ?_, ?_⟩
  · calc (ExpanderAux.graphOf π).edgeSet.ncard ≤ n * 512 :=
          ExpanderAux.ncard_edgeSet_graphOf_le π
      _ = 512 * n := Nat.mul_comm _ _
  · intro A B hAB hA hB
    obtain ⟨A', hA', hA'card⟩ :=
      Finset.exists_subset_card_eq (show (n + 15) / 16 ≤ A.card by omega)
    obtain ⟨B', hB', hB'card⟩ :=
      Finset.exists_subset_card_eq (show (n + 15) / 16 ≤ B.card by omega)
    obtain ⟨u, hu, j, hj⟩ := hπ A' B' hA'card hB'card
    refine ⟨u, hA' hu, π (u, j), hB' hj, (ExpanderAux.graphOf_adj π _ _).mpr ⟨?_, j, Or.inl rfl⟩⟩
    intro huv
    have hmem : π (u, j) ∈ B := hB' hj
    rw [← huv] at hmem
    exact Finset.disjoint_left.mp hAB (hA' hu) hmem

end Erdos1182

end
