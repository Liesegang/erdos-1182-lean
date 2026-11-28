/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Mart

/-!
# Second moment of the loss of open pairs of a fixed edge set

For a fixed set `W` of pairs, choosing the open pair `ab` removes from `W ∩ openSet J` the pair
`ab` itself (if it is in `W`) and the pairs of `W` closed by it. The sum over all open choices of
the squares of these losses is bounded in terms of the degrees and codegrees of `J` and the
maximum degree of `W`.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

open Classical in
/-- The degree of the vertex `a` in the edge set `W`. -/
noncomputable def degW (W : Finset (Sym2 (Fin N))) (a : Fin N) : ℕ :=
  (univ.filter fun x : Fin N => s(a, x) ∈ W).card

/-- Every pair of `W` has at most two ordered representatives, so the degrees of `W` sum to at
most `2 |W|`. -/
theorem sum_degW_le (W : Finset (Sym2 (Fin N))) : ∑ a : Fin N, degW W a ≤ 2 * W.card := by
  classical
  have h1 : ∑ a : Fin N, degW W a
      = ((univ : Finset (Fin N × Fin N)).filter fun p => s(p.1, p.2) ∈ W).card := by
    simp only [degW, card_filter, Fintype.sum_prod_type]
  rw [h1]
  refine card_le_mul_card_image_of_maps_to (f := fun p : Fin N × Fin N => s(p.1, p.2))
    (fun p hp => (mem_filter.mp hp).2) 2 (fun e _ => ?_)
  induction e using Sym2.ind with
  | h u v =>
    refine (card_le_card (t := {(u, v), (v, u)}) fun p hp => ?_).trans card_le_two
    have hp2 : s(p.1, p.2) = s(u, v) := (mem_filter.mp hp).2
    rcases (Sym2.mk_eq_mk_iff (q := (u, v))).mp hp2 with rfl | rfl
    · simp
    · simp

open Classical in
/-- For a vertex set `S`, the second moment over `b` of the number of neighbours of `b` in `S`:
a pair `x, x'` of vertices of `S` is counted once for every common neighbour. -/
theorem GoodAt.sum_sq_card_filter_le {J : Finset (Sym2 (Fin N))} {Qh xh yh eX eY eQ Dm Zm : ℝ}
    (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) (hZ0 : 0 ≤ Zm) (S : Finset (Fin N)) :
    ∑ b : Fin N, ((S.filter fun x => s(x, b) ∈ J).card : ℝ) ^ 2
      ≤ (S.card : ℝ) * (Dm + (S.card : ℝ) * Zm) := by
  have hT : ∀ x x' : Fin N,
      ∑ b : Fin N, (if s(x, b) ∈ J then (1 : ℝ) else 0) * (if s(x', b) ∈ J then (1 : ℝ) else 0)
        ≤ (if x = x' then Dm else 0) + Zm := by
    intro x x'
    have hcod : ∑ b : Fin N,
        (if s(x, b) ∈ J then (1 : ℝ) else 0) * (if s(x', b) ∈ J then (1 : ℝ) else 0)
          = ((cod J x x').card : ℝ) := by
      rw [cod, natCast_card_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases h1 : s(x, b) ∈ J <;> by_cases h2 : s(x', b) ∈ J <;> simp [h1, h2]
    rw [hcod]
    by_cases hxx : x = x'
    · subst hxx
      rw [ite_eq_left rfl]
      have hnb : cod J x x = nb J x := by
        ext w
        simp [cod, nb]
      rw [hnb]
      have := h.hD x
      linarith
    · rw [ite_eq_right hxx]
      have := h.hZ x x' hxx
      linarith
  calc ∑ b : Fin N, ((S.filter fun x => s(x, b) ∈ J).card : ℝ) ^ 2
      = ∑ b : Fin N, ∑ x ∈ S, ∑ x' ∈ S,
          (if s(x, b) ∈ J then (1 : ℝ) else 0) * (if s(x', b) ∈ J then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun b _ => ?_
        rw [natCast_card_filter, sq, sum_mul_sum]
    _ = ∑ x ∈ S, ∑ x' ∈ S, ∑ b : Fin N,
          (if s(x, b) ∈ J then (1 : ℝ) else 0) * (if s(x', b) ∈ J then (1 : ℝ) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        exact sum_comm
    _ ≤ ∑ x ∈ S, ∑ x' ∈ S, ((if x = x' then Dm else 0) + Zm) :=
        sum_le_sum fun x _ => sum_le_sum fun x' _ => hT x x'
    _ = ∑ x ∈ S, (Dm + (S.card : ℝ) * Zm) := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx, sum_const, nsmul_eq_mul]
    _ = (S.card : ℝ) * (Dm + (S.card : ℝ) * Zm) := by
        rw [sum_const, nsmul_eq_mul]

/-- Double counting over the open pairs: if the loss `L` at the open pair `ab` is at most
`ι(ab) + A a b + A b a` with `ι` an indicator, then the second moment of `L` over the open pairs
is controlled by the sum of `ι` over the open pairs and the second moment of `A` over all ordered
pairs. -/
theorem two_mul_sum_openSet_sq_le (J : Finset (Sym2 (Fin N))) (L ι : Sym2 (Fin N) → ℝ)
    (A : Fin N → Fin N → ℝ) (hL0 : ∀ e, 0 ≤ L e) (hι : ∀ e, ι e ^ 2 = ι e)
    (hL : ∀ a b, Op J a b → L s(a, b) ≤ ι s(a, b) + A a b + A b a) :
    2 * ∑ e ∈ openSet J, L e ^ 2
      ≤ 3 * (2 * ∑ e ∈ openSet J, ι e + 2 * ∑ a : Fin N, ∑ b : Fin N, A a b ^ 2) := by
  classical
  have hpt : ∀ a b, Op J a b →
      L s(a, b) ^ 2 ≤ 3 * (ι s(a, b) + A a b ^ 2 + A b a ^ 2) := by
    intro a b hab
    have h1 : L s(a, b) ^ 2 ≤ (ι s(a, b) + A a b + A b a) ^ 2 :=
      pow_le_pow_left₀ (hL0 s(a, b)) (hL a b hab) 2
    have h2 := hι s(a, b)
    nlinarith [sq_nonneg (ι s(a, b) - A a b), sq_nonneg (ι s(a, b) - A b a),
      sq_nonneg (A a b - A b a)]
  have hι_sum : (∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, ι s(p.1, p.2))
      = 2 * ∑ e ∈ openSet J, ι e := (two_mul_sum_openSet J ι).symm
  have hA1 : (∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, A p.1 p.2 ^ 2)
      ≤ ∑ a : Fin N, ∑ b : Fin N, A a b ^ 2 := by
    calc (∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, A p.1 p.2 ^ 2)
        ≤ ∑ p : Fin N × Fin N, A p.1 p.2 ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => sq_nonneg _
      _ = ∑ a : Fin N, ∑ b : Fin N, A a b ^ 2 :=
          Fintype.sum_prod_type' fun a b => A a b ^ 2
  have hA2 : (∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, A p.2 p.1 ^ 2)
      ≤ ∑ a : Fin N, ∑ b : Fin N, A a b ^ 2 := by
    calc (∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, A p.2 p.1 ^ 2)
        ≤ ∑ p : Fin N × Fin N, A p.2 p.1 ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => sq_nonneg _
      _ = ∑ a : Fin N, ∑ b : Fin N, A a b ^ 2 :=
          Fintype.sum_prod_type_right' fun b a => A a b ^ 2
  calc 2 * ∑ e ∈ openSet J, L e ^ 2
      = ∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, L s(p.1, p.2) ^ 2 :=
        two_mul_sum_openSet J fun e => L e ^ 2
    _ ≤ ∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2,
          3 * (ι s(p.1, p.2) + A p.1 p.2 ^ 2 + A p.2 p.1 ^ 2) :=
        sum_le_sum fun p hp => hpt p.1 p.2 (mem_filter.mp hp).2
    _ = 3 * ((∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, ι s(p.1, p.2))
          + (∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, A p.1 p.2 ^ 2)
          + (∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, A p.2 p.1 ^ 2)) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ 3 * (2 * ∑ e ∈ openSet J, ι e + 2 * ∑ a : Fin N, ∑ b : Fin N, A a b ^ 2) := by
        linarith

/-- Second moment of the losses. -/
theorem GoodAt.sum_W_lost_sq_le {J : Finset (Sym2 (Fin N))} {Qh xh yh eX eY eQ Dm Zm : ℝ}
    (h : GoodAt J Qh xh yh eX eY eQ Dm Zm) (hD0 : 0 ≤ Dm) (hZ0 : 0 ≤ Zm)
    (W : Finset (Sym2 (Fin N))) {ΔW : ℝ} (hΔ : ∀ a : Fin N, (degW W a : ℝ) ≤ ΔW) :
    ∑ e ∈ openSet J, (((W ∩ openSet J) \ (W ∩ openSet (insert e J))).card : ℝ) ^ 2
      ≤ 3 * W.card * (1 + 2 * Dm + 2 * ΔW * Zm) := by
  classical
  -- without vertices there are no pairs at all
  rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨a₀⟩⟩
  · have hW : W = ∅ := eq_empty_of_isEmpty W
    subst hW
    simp
  have hΔ0 : 0 ≤ ΔW := le_trans (Nat.cast_nonneg _) (hΔ a₀)
  have hF0 : 0 ≤ Dm + ΔW * Zm := add_nonneg hD0 (mul_nonneg hΔ0 hZ0)
  -- the loss at an open pair
  have hL : ∀ a b : Fin N, Op J a b →
      (((W ∩ openSet J) \ (W ∩ openSet (insert s(a, b) J))).card : ℝ)
        ≤ (if s(a, b) ∈ W then (1 : ℝ) else 0)
          + ((univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).card : ℝ)
          + ((univ.filter fun x : Fin N => s(b, x) ∈ W ∧ s(x, a) ∈ J).card : ℝ) := by
    intro a b hab
    exact_mod_cast W_lost_card_le h.tf hab W
  have hι2 : ∀ e : Sym2 (Fin N),
      (if e ∈ W then (1 : ℝ) else 0) ^ 2 = (if e ∈ W then (1 : ℝ) else 0) := by
    intro e
    by_cases he : e ∈ W <;> simp [he]
  have key : 2 * ∑ e ∈ openSet J,
        (((W ∩ openSet J) \ (W ∩ openSet (insert e J))).card : ℝ) ^ 2
      ≤ 3 * (2 * ∑ e ∈ openSet J, (if e ∈ W then (1 : ℝ) else 0)
        + 2 * ∑ a : Fin N, ∑ b : Fin N,
          ((univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).card : ℝ) ^ 2) :=
    two_mul_sum_openSet_sq_le J
      (fun e => (((W ∩ openSet J) \ (W ∩ openSet (insert e J))).card : ℝ))
      (fun e => if e ∈ W then (1 : ℝ) else 0)
      (fun a b => ((univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).card : ℝ))
      (fun e => Nat.cast_nonneg _) hι2 hL
  -- the pairs of `W` among the open pairs
  have hι : ∑ e ∈ openSet J, (if e ∈ W then (1 : ℝ) else 0) ≤ W.card := by
    rw [sum_boole]
    exact_mod_cast card_le_card fun e he => (mem_filter.mp he).2
  -- the second moment for a fixed first vertex
  have hC : ∀ a : Fin N,
      ∑ b : Fin N, ((univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).card : ℝ) ^ 2
        ≤ (degW W a : ℝ) * (Dm + ΔW * Zm) := by
    intro a
    have h1 := h.sum_sq_card_filter_le hZ0 (univ.filter fun x : Fin N => s(a, x) ∈ W)
    simp only [filter_filter] at h1
    have h2 : (degW W a : ℝ) ≤ ΔW := hΔ a
    have h3 : (0 : ℝ) ≤ (degW W a : ℝ) := Nat.cast_nonneg _
    have h4 : (degW W a : ℝ) * (Dm + (degW W a : ℝ) * Zm)
        ≤ (degW W a : ℝ) * (Dm + ΔW * Zm) := by
      have h5 : (degW W a : ℝ) * Zm ≤ ΔW * Zm := mul_le_mul_of_nonneg_right h2 hZ0
      exact mul_le_mul_of_nonneg_left (by linarith) h3
    exact le_trans h1 h4
  have hsum : ∑ a : Fin N, ∑ b : Fin N,
        ((univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).card : ℝ) ^ 2
      ≤ 2 * W.card * (Dm + ΔW * Zm) := by
    have h1 : (∑ a : Fin N, (degW W a : ℝ)) ≤ 2 * W.card := by
      exact_mod_cast sum_degW_le W
    calc ∑ a : Fin N, ∑ b : Fin N,
          ((univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).card : ℝ) ^ 2
        ≤ ∑ a : Fin N, (degW W a : ℝ) * (Dm + ΔW * Zm) := sum_le_sum fun a _ => hC a
      _ = (∑ a : Fin N, (degW W a : ℝ)) * (Dm + ΔW * Zm) := (sum_mul _ _ _).symm
      _ ≤ 2 * W.card * (Dm + ΔW * Zm) := mul_le_mul_of_nonneg_right h1 hF0
  linarith [key, hι, hsum]

/-- The image of a graph under an embedding of its vertices has the same maximum degree. -/
theorem degW_map_le {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (φ : α ↪ Fin N) {D : ℕ} (hD : ∀ a, H.degree a ≤ D) (b : Fin N) :
    degW (H.edgeFinset.map φ.sym2Map) b ≤ D := by
  classical
  unfold degW
  by_cases hb : ∃ a₀, φ a₀ = b
  · obtain ⟨a₀, rfl⟩ := hb
    refine le_trans (card_le_card (t := (H.neighborFinset a₀).map φ) fun x hx => ?_) ?_
    · obtain ⟨e, he, hex⟩ := mem_map.mp (mem_filter.mp hx).2
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rw [Function.Embedding.sym2Map_apply, Sym2.map_mk] at hex
        rcases Sym2.eq_iff.mp hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain rfl := φ.injective h1
          exact mem_map.mpr ⟨v, (H.mem_neighborFinset _ _).mpr he, h2⟩
        · obtain rfl := φ.injective h2
          exact mem_map.mpr ⟨u, (H.mem_neighborFinset _ _).mpr he.symm, h1⟩
    · rw [card_map]
      exact hD a₀
  · refine le_trans (le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ hx => ?_)))
      (Nat.zero_le _)
    obtain ⟨e, -, hex⟩ := mem_map.mp hx
    induction e using Sym2.ind with
    | h u v =>
      rw [Function.Embedding.sym2Map_apply, Sym2.map_mk] at hex
      rcases Sym2.eq_iff.mp hex with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hb ⟨u, h1⟩
      · exact hb ⟨v, h2⟩

end TFP
end Erdos1182

end
