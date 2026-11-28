/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.TreeEmbed
public import Erdos1182.Expander
public import Erdos1182.C5

/-!
# Erdős Problem 1182, parts (ii) and (iii): `F(n) = Θ(n)`

`F(n)` is the largest `q` such that every connected graph on `n` vertices with at most `q` edges
has `R(K_3, G) = 2n - 1`.

* Lower bound `n - 1 ≤ F n` (`F_ge_pred`): Chvátal's theorem for `K_3`. A triangle-free graph
  `C` on `2n - 1` vertices either has a vertex of degree at least `n`, whose neighbourhood is an
  independent set of `C`, or all its degrees are at most `n - 1`, and then a tree on `n` vertices
  embeds greedily into the complement.
* Upper bound `F n ≤ 513 n` for `n ≥ 82` (`F_le`): a graph with at most `512 n` edges in which
  any two disjoint sets of `n / 16` vertices are joined, made connected by a star, is blocked by
  the blow-up of the 5-cycle on `2n - 1` vertices. This is the idea of Brandt's bound
  `F(n) ≤ 84 n` (expanding graphs are not `3`-good), with a weaker constant.

Main results: `erdos_1182_ii` and `erdos_1182_iii`, which are the statements
`erdos_1182.parts.ii` and `erdos_1182.parts.iii` of Formal Conjectures, and `F_ge_pred`,
`chvatal`, which are its variants `erdos_1182.variants.F_ge_pred` and
`erdos_1182.variants.chvatal`.
-/

@[expose] public section

open Finset SimpleGraph Filter Asymptotics

namespace Erdos1182

/- ## The lower bound: trees are `3`-good -/

/-- **Chvátal's theorem for `K_3`**, in the form used here: a connected graph on `n` vertices with
at most `n - 1` edges embeds in the complement of every triangle-free graph on `2n - 1`
vertices. -/
theorem tree_embeds {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hE : G.edgeSet.ncard + 1 ≤ n) (C : SimpleGraph (Fin (2 * n - 1))) (hC : C.CliqueFree 3) :
    ∃ φ : Fin n → Fin (2 * n - 1), Function.Injective φ ∧
      ∀ a b, G.Adj a b → ¬ C.Adj (φ a) (φ b) := by
  classical
  have hn : 1 ≤ n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.one_le_iff_ne_zero.mpr (fun h => (h ▸ v).elim0)
  by_cases hdeg : ∃ x₀, n ≤ C.degree x₀
  · -- the neighbourhood of `x₀` is an independent set of `C` with at least `n` vertices
    obtain ⟨x₀, hx₀⟩ := hdeg
    have hcard : Fintype.card (Fin n) ≤ Fintype.card (C.neighborFinset x₀) := by
      rw [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree]
      exact hx₀
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨fun x => (g x : Fin (2 * n - 1)), fun x y h => g.injective (Subtype.ext h),
      fun x y _ hadj => ?_⟩
    have hx := (mem_neighborFinset _ _ _).mp (g x).2
    have hy := (mem_neighborFinset _ _ _).mp (g y).2
    exact CliqueFree3.false hC hx hy hadj
  · -- all degrees of `C` are at most `n - 1`: embed greedily into the complement
    push Not at hdeg
    have hB : ∀ (w : Fin (2 * n - 1)) (S : Finset (Fin (2 * n - 1))), w ∈ S →
        S.card < Fintype.card (Fin n) → ∃ w', w' ∉ S ∧ Cᶜ.Adj w w' := by
      intro w S hwS hS
      rw [Fintype.card_fin] at hS
      have h1 : (S ∪ C.neighborFinset w).card < 2 * n - 1 := by
        have h2 := card_union_le S (C.neighborFinset w)
        have h3 := hdeg w
        rw [card_neighborFinset_eq_degree] at h2
        omega
      obtain ⟨w', hw'⟩ : ∃ w', w' ∉ S ∪ C.neighborFinset w := by
        by_contra hcon
        push Not at hcon
        rw [eq_univ_of_forall hcon, card_univ, Fintype.card_fin] at h1
        exact lt_irrefl _ h1
      rw [mem_union, not_or] at hw'
      refine ⟨w', hw'.1, ?_⟩
      rw [compl_adj]
      exact ⟨fun h => hw'.1 (h ▸ hwS), fun hadj => hw'.2 ((mem_neighborFinset _ _ _).mpr hadj)⟩
    obtain ⟨φ, hφ, hφ'⟩ := exists_embedding_of_connected_of_card_edges G Cᶜ hG
      (by rw [Fintype.card_fin]; exact hE) ⟨⟨0, by omega⟩⟩ hB
    exact ⟨φ, hφ, fun a b hab => ((compl_adj _ _ _).mp (hφ' a b hab)).2⟩

/-- A connected graph on `n` vertices with at most `n - 1` edges is `3`-good. -/
theorem isTriangleGood_of_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hE : G.edgeSet.ncard + 1 ≤ n) : IsTriangleGood G := by
  rw [isTriangleGood_iff G hG, mem_ramseySet_iff]
  exact fun C hC => tree_embeds G hG hE C hC

/-- **Chvátal's theorem for `K_3`**: every tree on `n` vertices has `R(K_3, T) = 2n - 1`.
This is the statement `erdos_1182.variants.chvatal` of Formal Conjectures. -/
theorem chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) : IsTriangleGood T := by
  classical
  refine isTriangleGood_of_card_edges T hT.connected ?_
  have h := hT.card_edgeFinset
  rw [Fintype.card_fin, ← Set.ncard_coe_finset, coe_edgeFinset] at h
  exact h.le

/-- `n - 1 ≤ F n` for `n ≥ 2`. This is the statement `erdos_1182.variants.F_ge_pred` of Formal
Conjectures. -/
theorem F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n := by
  refine le_F ?_ fun G hG hE => isTriangleGood_of_card_edges G hG (by omega)
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
  calc (n - 1) * 2 = 2 * (n - 1) := Nat.mul_comm _ _
    _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hn

/- ## The upper bound: sparse connected graphs that are not `3`-good -/

/-- The star with centre `c`. -/
def starAt {n : ℕ} (c : Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u = c ∨ v = c)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adding a star makes a graph connected. -/
theorem sup_starAt_connected {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n) :
    (G ⊔ starAt c).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v = c
  · subst hv
    exact Reachable.refl _
  · exact Adj.reachable ((sup_adj _ _ _ _).mpr (Or.inr ⟨fun h => hv h.symm, Or.inl rfl⟩))

/-- A star on `n` vertices has at most `n` edges. -/
theorem ncard_edgeSet_starAt_le {n : ℕ} (c : Fin n) : (starAt c).edgeSet.ncard ≤ n := by
  have hsub : (starAt c).edgeSet ⊆ Set.range (fun v : Fin n => s(c, v)) := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeSet] at he
      rcases he.2 with h | h
      · exact ⟨v, by rw [h]⟩
      · exact ⟨u, by rw [h]; exact Sym2.eq_swap⟩
  calc (starAt c).edgeSet.ncard ≤ (Set.range fun v : Fin n => s(c, v)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ n := by
        rw [← Set.image_univ]
        refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
        rw [Set.ncard_univ, Nat.card_fin]

/-- For `n ≥ 82` there is a connected graph on `n` vertices with at most `513 n` edges that is
not `3`-good. -/
theorem exists_connected_not_good {n : ℕ} (hn : 82 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard ≤ 513 * n ∧ ¬ IsTriangleGood G := by
  obtain ⟨G₀, hE₀, hP₀⟩ := exists_sparse_expander (n := n) (by omega)
  obtain ⟨c⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨G₀ ⊔ starAt c, sup_starAt_connected G₀ c, ?_, ?_⟩
  · calc (G₀ ⊔ starAt c).edgeSet.ncard = (G₀.edgeSet ∪ (starAt c).edgeSet).ncard := by
          rw [edgeSet_sup]
      _ ≤ G₀.edgeSet.ncard + (starAt c).edgeSet.ncard := Set.ncard_union_le _ _
      _ ≤ 512 * n + n := Nat.add_le_add hE₀ (ncard_edgeSet_starAt_le c)
      _ = 513 * n := by ring
  · refine not_isTriangleGood_of (by omega) _ ?_
    rw [mem_ramseySet_iff]
    push Not
    refine ⟨c5Blowup (2 * n - 1), c5Blowup_cliqueFree _, fun φ hφ => ?_⟩
    refine c5Blowup_blocks (s := (n + 15) / 16) (by omega) (by omega) (G₀ ⊔ starAt c) ?_ φ hφ
    intro A B hAB hA hB
    obtain ⟨a, ha, b, hb, hadj⟩ := hP₀ A B hAB (by omega) (by omega)
    exact ⟨a, ha, b, hb, (sup_adj _ _ _ _).mpr (Or.inl hadj)⟩

/-- `F n ≤ 513 n` for `n ≥ 82`. -/
theorem F_le {n : ℕ} (hn : 82 ≤ n) : F n ≤ 513 * n := by
  obtain ⟨G, hG, hE, hbad⟩ := exists_connected_not_good hn
  unfold F
  refine csSup_le' ?_
  rintro q ⟨-, hq⟩
  by_contra hcon
  push Not at hcon
  exact hbad (hq G hG (by omega))

/- ## Parts (ii) and (iii) -/

/-- **Erdős Problem 1182, part (ii).** `F(n) = Θ(n)`. This is the statement
`erdos_1182.parts.ii` of Formal Conjectures. -/
theorem erdos_1182_ii :
    (fun n : ℕ => (F n : ℝ)) =Θ[atTop] erdos_1182.parts.ii.answer := by
  have hans : erdos_1182.parts.ii.answer = fun n : ℕ => (n : ℝ) := rfl
  rw [hans]
  refine ⟨IsBigO.of_bound 513 ?_, IsBigO.of_bound 2 ?_⟩
  · filter_upwards [eventually_ge_atTop 82] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast F_le hn
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h := F_ge_pred hn
    have h2 : n ≤ 2 * F n := by omega
    exact_mod_cast h2

/-- **Erdős Problem 1182, part (iii).** `F(n) / n` does not tend to infinity. This is the
statement `erdos_1182.parts.iii` of Formal Conjectures. -/
theorem erdos_1182_iii : ¬ Tendsto (fun n : ℕ => (F n : ℝ) / n) atTop atTop := by
  intro h
  have h1 := h.eventually_gt_atTop (513 : ℝ)
  have h2 : ∀ᶠ n : ℕ in atTop, (F n : ℝ) / n ≤ 513 := by
    filter_upwards [eventually_ge_atTop 82] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ hn0]
    exact_mod_cast F_le hn
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  linarith

end Erdos1182

end
