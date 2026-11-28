/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Lower

/-!
# The upper bound `f(n) ≪ n^{3/2} log n`

This formalizes the `s = 3` case of Sudakov's theorem
[B. Sudakov, *Ramsey numbers and the size of graphs*, SIAM J. Discrete Math. 21 (2007),
Theorem 1.1]: a graph with `m` edges satisfies `R(K_3, G) ≥ c (m / log m)^{2/3}`. In the form
needed here: if `G` has `n` vertices and at least `B n^{3/2} log n` edges, there is a triangle-free
graph on `2n - 1` vertices whose complement contains no copy of `G`.

The proof follows Sudakov's (after Krivelevich): colour the pairs of `[N]` red with probability
`1/q`, `q ≈ √N`; with positive probability every copy of `G` has more than `3k` red edges
(a Chernoff-type bound) and meets fewer than `k` pairwise edge-disjoint red triangles (the
Erdős–Tetali bound); deleting the edges of a maximal family of edge-disjoint red triangles leaves a
triangle-free graph that still meets every copy of `G`.

Probability is replaced by counting colourings `Sym2 (Fin N) → Fin q` (red is the colour `0`).

Main results:
* `exists_triangleFree_hitting`: the explicit statement.
* `f_upper_sudakov`: `∃ B > 0, ∀ᶠ n, f n < B * n^(3/2) * log n`.
-/

@[expose] public section

open Finset

namespace Erdos1182

section Colourings

variable {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}

/-- The basic product formula: summing a product of weights over all colourings. -/
theorem sum_prod_weights (S : Finset E) (w : Fin q → ℕ) :
    (∑ c : E → Fin q, ∏ e ∈ S, w (c e)) * q ^ S.card
      = (∑ j, w j) ^ S.card * q ^ Fintype.card E := by
  have h1 : ∀ c : E → Fin q, ∏ e ∈ S, w (c e) = ∏ e, (if e ∈ S then w (c e) else 1) := by
    intro c
    rw [Fintype.prod_ite_mem]
  have h2 : ∑ c : E → Fin q, ∏ e, (if e ∈ S then w (c e) else 1)
      = ∏ e : E, ∑ j : Fin q, (if e ∈ S then w j else 1) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∀ e : E, ∑ j : Fin q, (if e ∈ S then w j else 1)
      = if e ∈ S then ∑ j, w j else q := by
    intro e
    split_ifs <;> simp
  have h4 : ∏ e : E, (if e ∈ S then ∑ j, w j else q) = (∑ j, w j) ^ S.card * q ^ Sᶜ.card := by
    rw [prod_ite, prod_const, prod_const]
    congr 2
    · congr 1
      ext e
      simp
    · congr 1
      ext e
      simp
  simp_rw [h1]
  rw [h2]
  simp_rw [h3]
  rw [h4, mul_assoc, ← pow_add, card_compl, Nat.sub_add_cancel (card_le_univ S)]

/-- The number of colourings in which all pairs of `U` are red is at most `q^(|E| - |U|)`. -/
theorem card_allRed_mul_le [NeZero q] (U : Finset E) (B : Finset (E → Fin q))
    (hB : ∀ c ∈ B, ∀ e ∈ U, c e = 0) :
    B.card * q ^ U.card ≤ q ^ Fintype.card E := by
  have h := sum_prod_weights U (fun j : Fin q => if j = 0 then 1 else 0)
  have h1 : ∀ c ∈ B, ∏ e ∈ U, (if c e = 0 then 1 else 0) = 1 := by
    intro c hc
    exact prod_eq_one fun e he => by rw [ite_eq_left (hB c hc e he)]
  have h2 : B.card ≤ ∑ c : E → Fin q, ∏ e ∈ U, (if c e = 0 then 1 else 0) := by
    calc B.card = ∑ c ∈ B, ∏ e ∈ U, (if c e = 0 then 1 else 0) := by
          rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ c : E → Fin q, ∏ e ∈ U, (if c e = 0 then 1 else 0) :=
          sum_le_sum_of_subset (subset_univ B)
  have h3 : ∑ j : Fin q, (if j = 0 then 1 else 0 : ℕ) = 1 := by simp
  calc B.card * q ^ U.card
      ≤ (∑ c : E → Fin q, ∏ e ∈ U, (if c e = 0 then 1 else 0)) * q ^ U.card :=
        Nat.mul_le_mul_right _ h2
    _ = q ^ Fintype.card E := by rw [h, h3, one_pow, one_mul]

/-- A Chernoff-type bound by counting: the number of colourings with at most `r` red pairs in
`F`. -/
theorem card_fewRed_mul_le [NeZero q] (F : Finset E) (r : ℕ) (B : Finset (E → Fin q))
    (hB : ∀ c ∈ B, (F.filter fun e => c e = 0).card ≤ r) :
    B.card * 2 ^ F.card * q ^ F.card
      ≤ 2 ^ r * (2 * q - 1) ^ F.card * q ^ Fintype.card E := by
  have h := sum_prod_weights F (fun j : Fin q => if j = 0 then 1 else 2)
  have hsum : ∑ j : Fin q, (if j = 0 then 1 else 2) = 2 * q - 1 := by
    have h2 : ∑ j : Fin q, ((if j = 0 then 1 else 2) + (if j = 0 then 1 else 0)) = 2 * q := by
      have h3 : ∀ j : Fin q, ((if j = 0 then 1 else 2) + (if j = 0 then 1 else 0) : ℕ) = 2 := by
        intro j
        split_ifs <;> rfl
      simp [h3, mul_comm]
    rw [sum_add_distrib] at h2
    have h4 : ∑ j : Fin q, (if j = 0 then 1 else 0 : ℕ) = 1 := by simp
    omega
  have hprod : ∀ c : E → Fin q, ∏ e ∈ F, (if c e = 0 then 1 else 2)
      = 2 ^ (F.filter fun e => ¬ c e = 0).card := by
    intro c
    rw [prod_ite, prod_const_one, prod_const, one_mul]
  have hind : ∀ c : E → Fin q,
      (if (F.filter fun e => c e = 0).card ≤ r then 1 else 0) * 2 ^ F.card
        ≤ 2 ^ r * ∏ e ∈ F, (if c e = 0 then 1 else 2) := by
    intro c
    rw [hprod]
    have hsplit := card_filter_add_card_filter_not (s := F) (fun e => c e = 0)
    split_ifs with hc
    · rw [one_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · simp
  have hBsub : B ⊆ univ.filter fun c : E → Fin q => (F.filter fun e => c e = 0).card ≤ r :=
    fun c hc => mem_filter.mpr ⟨mem_univ _, hB c hc⟩
  calc B.card * 2 ^ F.card * q ^ F.card
      ≤ (univ.filter fun c : E → Fin q => (F.filter fun e => c e = 0).card ≤ r).card
          * 2 ^ F.card * q ^ F.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card hBsub))
    _ = (∑ c : E → Fin q, (if (F.filter fun e => c e = 0).card ≤ r then 1 else 0) * 2 ^ F.card)
          * q ^ F.card := by
        rw [card_filter, sum_mul]
    _ ≤ (∑ c : E → Fin q, 2 ^ r * ∏ e ∈ F, (if c e = 0 then 1 else 2)) * q ^ F.card :=
        Nat.mul_le_mul_right _ (sum_le_sum fun c _ => hind c)
    _ = 2 ^ r * ((∑ c : E → Fin q, ∏ e ∈ F, (if c e = 0 then 1 else 2)) * q ^ F.card) := by
        rw [← mul_sum, mul_assoc]
    _ = 2 ^ r * (2 * q - 1) ^ F.card * q ^ Fintype.card E := by
        rw [h, hsum, mul_assoc]

end Colourings

section Triangles

variable {V : Type*} [DecidableEq V] {q : ℕ} [NeZero q]

/-- The pairs inside a vertex set (for a triangle: its three edges). -/
def triEdges (T : Finset V) : Finset (Sym2 V) := T.offDiag.image Sym2.mk.uncurry

theorem mem_triEdges {T : Finset V} {e : Sym2 V} :
    e ∈ triEdges T ↔ ∃ a b, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ s(a, b) = e := by
  unfold triEdges
  rw [mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    rw [mem_offDiag] at hp
    exact ⟨a, b, hp.1, hp.2.1, hp.2.2, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩

theorem card_triEdges {T : Finset V} (hT : T.card = 3) : (triEdges T).card = 3 := by
  rw [triEdges, Sym2.card_image_offDiag, hT]
  rfl

theorem mem_triEdges_triple {a b d : V} {e : Sym2 V}
    (he : e ∈ triEdges ({a, b, d} : Finset V)) :
    e = s(a, b) ∨ e = s(a, d) ∨ e = s(b, d) := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := mem_triEdges.mp he
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hxy
      | exact Or.inl rfl
      | exact Or.inl Sym2.eq_swap
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inl Sym2.eq_swap)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inr (Or.inr Sym2.eq_swap)

/-- `T` is a red triangle of the colouring `c`. -/
def IsRedTri (c : Sym2 V → Fin q) (T : Finset V) : Prop :=
  T.card = 3 ∧ ∀ e ∈ triEdges T, c e = 0

/-- `P` is a family of pairwise edge-disjoint red triangles. -/
def IsPacking (c : Sym2 V → Fin q) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, IsRedTri c T) ∧
    ∀ T ∈ P, ∀ T' ∈ P, T ≠ T' → Disjoint (triEdges T) (triEdges T')

/-- The red graph with the edges of all triangles of `P` removed. -/
def cleaned (c : Sym2 V → Fin q) (P : Finset (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ c s(a, b) = 0 ∧ s(a, b) ∉ P.biUnion triEdges
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1,
    by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- There is a packing `P` such that every red triangle has an edge in a triangle of `P`. -/
theorem exists_max_packing [Fintype V] (c : Sym2 V → Fin q) :
    ∃ P : Finset (Finset V), IsPacking c P ∧
      ∀ T, IsRedTri c T → ∃ e ∈ triEdges T, e ∈ P.biUnion triEdges := by
  classical
  let cand : Finset (Finset (Finset V)) := univ.filter (IsPacking c)
  have hne : cand.Nonempty := ⟨∅, by simp [cand, IsPacking]⟩
  obtain ⟨P, hP, hmax⟩ := exists_max_image cand card hne
  have hPp : IsPacking c P := (mem_filter.mp hP).2
  refine ⟨P, hPp, fun T hT => ?_⟩
  by_contra hcon
  push Not at hcon
  have hTP : T ∉ P := by
    intro hTP
    have hcard := card_triEdges hT.1
    obtain ⟨e, he⟩ : (triEdges T).Nonempty := card_pos.mp (by omega)
    exact hcon e he (mem_biUnion.mpr ⟨T, hTP, he⟩)
  have hins : IsPacking c (insert T P) := by
    refine ⟨?_, ?_⟩
    · intro T' hT'
      rcases mem_insert.mp hT' with rfl | hT'
      · exact hT
      · exact hPp.1 T' hT'
    · intro T₁ h₁ T₂ h₂ hne
      rcases mem_insert.mp h₁ with e₁ | m₁ <;> rcases mem_insert.mp h₂ with e₂ | m₂
      · exact absurd (e₁.trans e₂.symm) hne
      · rw [e₁, disjoint_left]
        intro e he he'
        exact hcon e he (mem_biUnion.mpr ⟨T₂, m₂, he'⟩)
      · rw [e₂, disjoint_right]
        intro e he he'
        exact hcon e he (mem_biUnion.mpr ⟨T₁, m₁, he'⟩)
      · exact hPp.2 T₁ m₁ T₂ m₂ hne
  have h := hmax (insert T P) (mem_filter.mpr ⟨mem_univ _, hins⟩)
  rw [card_insert_of_notMem hTP] at h
  omega

/-- The cleaned graph is triangle-free. -/
theorem cleaned_cliqueFree (c : Sym2 V → Fin q) (P : Finset (Finset V))
    (hmax : ∀ T, IsRedTri c T → ∃ e ∈ triEdges T, e ∈ P.biUnion triEdges) :
    (cleaned c P).CliqueFree 3 := by
  refine cliqueFree3_of_forall fun a b d hab had hbd => ?_
  have hT : IsRedTri c ({a, b, d} : Finset V) := by
    refine ⟨card_eq_three.mpr ⟨a, b, d, hab.1, had.1, hbd.1, rfl⟩, fun e he => ?_⟩
    rcases mem_triEdges_triple he with rfl | rfl | rfl
    · exact hab.2.1
    · exact had.2.1
    · exact hbd.2.1
  obtain ⟨e, he, heP⟩ := hmax _ hT
  rcases mem_triEdges_triple he with rfl | rfl | rfl
  · exact hab.2.2 heP
  · exact had.2.2 heP
  · exact hbd.2.2 heP

/-- Bad event: the edge set `F` has at most `r` red pairs. -/
def FewRed (c : Sym2 V → Fin q) (F : Finset (Sym2 V)) (r : ℕ) : Prop :=
  (F.filter fun e => c e = 0).card ≤ r

/-- Bad event: there are `k` pairwise edge-disjoint red triangles, each sharing an edge
with `F`. -/
def ManyTri (c : Sym2 V → Fin q) (F : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ S : Finset (Finset V), S.card = k ∧ IsPacking c S ∧ ∀ T ∈ S, ∃ e ∈ F, e ∈ triEdges T

/-- If neither bad event holds for `F`, then after removing the edges of any packing, `F` still
contains a red pair. -/
theorem exists_red_edge (c : Sym2 V → Fin q) (P : Finset (Finset V)) (hP : IsPacking c P)
    (F : Finset (Sym2 V)) (k : ℕ) (h1 : ¬ FewRed c F (3 * k)) (h2 : ¬ ManyTri c F k) :
    ∃ e ∈ F, c e = 0 ∧ e ∉ P.biUnion triEdges := by
  classical
  have hPF : (P.filter fun T => ∃ e ∈ F, e ∈ triEdges T).card < k := by
    by_contra hge
    push Not at hge
    obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq hge
    exact h2 ⟨S, hSk, ⟨fun T hT => hP.1 T (mem_filter.mp (hS hT)).1,
      fun T hT T' hT' hne => hP.2 T (mem_filter.mp (hS hT)).1 T' (mem_filter.mp (hS hT')).1 hne⟩,
      fun T hT => (mem_filter.mp (hS hT)).2⟩
  by_contra hcon
  push Not at hcon
  apply h1
  have hsub : F.filter (fun e => c e = 0)
      ⊆ (P.filter fun T => ∃ e ∈ F, e ∈ triEdges T).biUnion triEdges := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨T, hT, heT⟩ := mem_biUnion.mp (hcon e he.1 he.2)
    exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT, e, he.1, heT⟩, heT⟩
  calc (F.filter fun e => c e = 0).card
      ≤ ((P.filter fun T => ∃ e ∈ F, e ∈ triEdges T).biUnion triEdges).card := card_le_card hsub
    _ ≤ ∑ T ∈ P.filter (fun T => ∃ e ∈ F, e ∈ triEdges T), (triEdges T).card :=
        card_biUnion_le
    _ = ∑ T ∈ P.filter (fun T => ∃ e ∈ F, e ∈ triEdges T), 3 :=
        sum_congr rfl fun T hT => card_triEdges (hP.1 T (mem_filter.mp hT).1).1
    _ = 3 * (P.filter fun T => ∃ e ∈ F, e ∈ triEdges T).card := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 3 * k := by omega

/-- The number of triangles sharing an edge with `F` is at most `|F| * |V|`. -/
theorem card_triangles_meeting_le [Fintype V] (F : Finset (Sym2 V)) :
    ((powersetCard 3 (univ : Finset V)).filter fun T => ∃ e ∈ F, e ∈ triEdges T).card
      ≤ F.card * Fintype.card V := by
  classical
  have hsub : ((powersetCard 3 (univ : Finset V)).filter fun T => ∃ e ∈ F, e ∈ triEdges T)
      ⊆ (F ×ˢ (univ : Finset V)).image fun p => insert p.2 p.1.toFinset := by
    intro T hT
    obtain ⟨hT3, e, heF, heT⟩ := mem_filter.mp hT
    have hcard : T.card = 3 := (mem_powersetCard.mp hT3).2
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_triEdges.mp heT
    have hfin : (s(a, b) : Sym2 V).toFinset = {a, b} := by
      ext x
      simp [Sym2.mem_toFinset]
    have hpair : ({a, b} : Finset V) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [mem_singleton] at hx
        exact hx ▸ hb
    have hcard2 : ({a, b} : Finset V).card = 2 := card_pair hab
    obtain ⟨w, hwT, hw⟩ : ∃ w ∈ T, w ∉ ({a, b} : Finset V) :=
      exists_mem_notMem_of_card_lt_card (by omega)
    refine mem_image.mpr ⟨(s(a, b), w), mem_product.mpr ⟨heF, mem_univ _⟩, ?_⟩
    simp only [hfin]
    refine eq_of_subset_of_card_le (insert_subset hwT hpair) ?_
    rw [card_insert_of_notMem hw, hcard2, hcard]
  calc _ ≤ ((F ×ˢ (univ : Finset V)).image fun p => insert p.2 p.1.toFinset).card :=
        card_le_card hsub
    _ ≤ (F ×ˢ (univ : Finset V)).card := card_image_le
    _ = F.card * Fintype.card V := by rw [card_product, card_univ]

/-- The Erdős–Tetali bound by counting: the number of colourings with `k` pairwise edge-disjoint
red triangles, each sharing an edge with `F`. -/
theorem card_manyTri_mul_le [Fintype V] (F : Finset (Sym2 V)) (k : ℕ)
    (B : Finset (Sym2 V → Fin q))
    (hB : ∀ c ∈ B, ManyTri c F k) :
    B.card * q ^ (3 * k)
      ≤ (F.card * Fintype.card V).choose k * q ^ Fintype.card (Sym2 V) := by
  classical
  let TF : Finset (Finset V) :=
    (powersetCard 3 (univ : Finset V)).filter fun T => ∃ e ∈ F, e ∈ triEdges T
  let cand : Finset (Finset (Finset V)) := (powersetCard k TF).filter fun S =>
    ∀ T ∈ S, ∀ T' ∈ S, T ≠ T' → Disjoint (triEdges T) (triEdges T')
  let Bof : Finset (Finset V) → Finset (Sym2 V → Fin q) := fun S =>
    B.filter fun c => ∀ e ∈ S.biUnion triEdges, c e = 0
  have hcover : B ⊆ cand.biUnion Bof := by
    intro c hc
    obtain ⟨S, hSk, hSp, hSF⟩ := hB c hc
    refine mem_biUnion.mpr ⟨S, ?_, mem_filter.mpr ⟨hc, ?_⟩⟩
    · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun T hT => ?_, hSk⟩, hSp.2⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (hSp.1 T hT).1⟩, hSF T hT⟩
    · intro e he
      obtain ⟨T, hT, heT⟩ := mem_biUnion.mp he
      exact (hSp.1 T hT).2 e heT
  have hone : ∀ S ∈ cand, (Bof S).card * q ^ (3 * k) ≤ q ^ Fintype.card (Sym2 V) := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
    obtain ⟨hS3, hSk⟩ := mem_powersetCard.mp hS1
    have hU : (S.biUnion triEdges).card = 3 * k := by
      rw [card_biUnion (fun T hT T' hT' hne => hS2 T hT T' hT' hne),
        sum_congr rfl (fun T hT =>
          card_triEdges (mem_powersetCard.mp (mem_filter.mp (hS3 hT)).1).2),
        sum_const, smul_eq_mul, hSk, mul_comm]
    rw [← hU]
    exact card_allRed_mul_le _ _ (fun c hc => (mem_filter.mp hc).2)
  have hcand : cand.card ≤ (F.card * Fintype.card V).choose k := by
    calc cand.card ≤ (powersetCard k TF).card := card_filter_le _ _
      _ = TF.card.choose k := card_powersetCard k TF
      _ ≤ (F.card * Fintype.card V).choose k :=
          Nat.choose_le_choose k (card_triangles_meeting_le F)
  calc B.card * q ^ (3 * k)
      ≤ (cand.biUnion Bof).card * q ^ (3 * k) := Nat.mul_le_mul_right _ (card_le_card hcover)
    _ ≤ (∑ S ∈ cand, (Bof S).card) * q ^ (3 * k) := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ S ∈ cand, (Bof S).card * q ^ (3 * k) := sum_mul _ _ _
    _ ≤ ∑ S ∈ cand, q ^ Fintype.card (Sym2 V) := sum_le_sum hone
    _ = cand.card * q ^ Fintype.card (Sym2 V) := by rw [sum_const, smul_eq_mul]
    _ ≤ (F.card * Fintype.card V).choose k * q ^ Fintype.card (Sym2 V) :=
        Nat.mul_le_mul_right _ hcand

end Triangles

section Main

open SimpleGraph

/-- `(1 - 1/(2q))^m ≤ 32^{-k}` when `m ≥ 10 q k`, in integers. -/
theorem numA (q k m : ℕ) (hq : 1 ≤ q) (h1 : 10 * q * k ≤ m) :
    32 ^ k * (2 * q - 1) ^ m ≤ (2 * q) ^ m := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have key : (32 : ℝ) ^ k * ((2 * q - 1 : ℕ) : ℝ) ^ m ≤ ((2 * q : ℕ) : ℝ) ^ m := by
    have hcast : ((2 * q - 1 : ℕ) : ℝ) = 2 * q - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    push_cast
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (2 * q) := ⟨_, rfl⟩
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hqx : (2 : ℝ) * q * x = 1 := by
      rw [hx]
      exact mul_one_div_cancel (mul_ne_zero two_ne_zero hq0)
    have hx1 : (2 : ℝ) * q - 1 = 2 * q * (1 - x) := by
      rw [mul_sub, mul_one, hqx]
    have hx2 : x ≤ 1 := by
      rw [hx, div_le_one (by positivity)]
      linarith
    have h2 : 1 - x ≤ Real.exp (-x) := by
      have h := Real.add_one_le_exp (-x)
      linarith
    have h4 : (1 - x) ^ m ≤ Real.exp (-x) ^ m := pow_le_pow_left₀ (by linarith) h2 m
    have h5 : Real.exp (-x) ^ m = Real.exp (-(m * x)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h6 : (5 * k : ℝ) ≤ m * x := by
      have h7 : (10 * q * k : ℝ) ≤ m := by exact_mod_cast h1
      have h8 : m * x = m / (2 * q) := by rw [hx]; ring
      rw [h8, le_div_iff₀ (by positivity)]
      linarith
    have h7 : Real.exp (-(m * x)) ≤ Real.exp (-(5 * k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h8 : Real.exp (-(5 * k : ℝ)) = (Real.exp (-1)) ^ (5 * k) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have h9 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      have h := Real.add_one_le_exp 1
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h10 : (Real.exp (-1)) ^ (5 * k) ≤ (1 / 2 : ℝ) ^ (5 * k) :=
      pow_le_pow_left₀ (Real.exp_pos _).le h9 _
    have h11 : (32 : ℝ) ^ k * (1 / 2 : ℝ) ^ (5 * k) = 1 := by
      rw [pow_mul, ← mul_pow]
      norm_num
    have h12 : (1 - x) ^ m ≤ (1 / 2 : ℝ) ^ (5 * k) := by
      calc (1 - x) ^ m ≤ Real.exp (-x) ^ m := h4
        _ = Real.exp (-(m * x)) := h5
        _ ≤ Real.exp (-(5 * k : ℝ)) := h7
        _ = (Real.exp (-1)) ^ (5 * k) := h8
        _ ≤ (1 / 2 : ℝ) ^ (5 * k) := h10
    calc (32 : ℝ) ^ k * (2 * q - 1) ^ m = (32 : ℝ) ^ k * (1 - x) ^ m * (2 * q) ^ m := by
          rw [hx1, mul_pow]
          ring
      _ ≤ (32 : ℝ) ^ k * (1 / 2 : ℝ) ^ (5 * k) * (2 * q) ^ m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = (2 * q) ^ m := by rw [h11, one_mul]
  exact_mod_cast key

/-- `k^k ≤ k! * 3^k`. -/
theorem pow_self_le_factorial_mul (k : ℕ) : k ^ k ≤ k.factorial * 3 ^ k := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have h3 : Real.exp (k : ℝ) ≤ 3 ^ k := by
    have h5 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h5]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  have hfact : (0 : ℝ) < k.factorial := by positivity
  have h4 : (k : ℝ) ^ k ≤ k.factorial * 3 ^ k := by
    rw [div_le_iff₀ hfact] at h
    calc (k : ℝ) ^ k ≤ Real.exp k * k.factorial := h
      _ ≤ 3 ^ k * k.factorial := mul_le_mul_of_nonneg_right h3 hfact.le
      _ = k.factorial * 3 ^ k := mul_comm _ _
  exact_mod_cast h4

/-- `4^k * C(a, k) ≤ q^{3k}` when `12 a ≤ k q³`. -/
theorem numB (a q k : ℕ) (h2 : 12 * a ≤ k * q ^ 3) : 4 ^ k * a.choose k ≤ q ^ (3 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : k.factorial * a.choose k ≤ a ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow a k
  have h3 := pow_self_le_factorial_mul k
  have h4 : (4 ^ k * a.choose k) * k ^ k ≤ q ^ (3 * k) * k ^ k := by
    calc (4 ^ k * a.choose k) * k ^ k
        ≤ (4 ^ k * a.choose k) * (k.factorial * 3 ^ k) := Nat.mul_le_mul_left _ h3
      _ = 12 ^ k * (k.factorial * a.choose k) := by
          rw [show (12 : ℕ) = 4 * 3 by norm_num, mul_pow]
          ring
      _ ≤ 12 ^ k * a ^ k := Nat.mul_le_mul_left _ h1
      _ = (12 * a) ^ k := (mul_pow _ _ _).symm
      _ ≤ (k * q ^ 3) ^ k := Nat.pow_le_pow_left h2 k
      _ = q ^ (3 * k) * k ^ k := by ring
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

/-- **Sudakov's theorem for `K_3`, explicit form.** Let `G` be a graph on `n` vertices with `m`
edges. If `10 q k ≤ m`, `12 m N ≤ k q³` and `2 N^n < 4^k`, then there is a triangle-free graph on
`N` vertices such that every injection of `V(G)` sends some edge of `G` to one of its edges;
that is, its complement contains no copy of `G`, so `R(K_3, G) > N`. -/
theorem exists_triangleFree_hitting {n N q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq : 1 ≤ q) (h1 : 10 * q * k ≤ G.edgeFinset.card)
    (h2 : 12 * (G.edgeFinset.card * N) ≤ k * q ^ 3) (h3 : 2 * N ^ n < 4 ^ k) :
    ∃ C : SimpleGraph (Fin N), C.CliqueFree 3 ∧
      ∀ φ : Fin n → Fin N, Function.Injective φ → ∃ a b, G.Adj a b ∧ C.Adj (φ a) (φ b) := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m = G.edgeFinset.card := ⟨_, rfl⟩
  rw [← hm] at h1 h2
  let F : (Fin n ↪ Fin N) → Finset (Sym2 (Fin N)) := fun φ => G.edgeFinset.map φ.sym2Map
  have hF : ∀ φ, (F φ).card = m := fun φ => by rw [hm]; exact card_map _
  let badA : (Fin n ↪ Fin N) → Finset (Sym2 (Fin N) → Fin q) := fun φ =>
    univ.filter fun c => FewRed c (F φ) (3 * k)
  let badB : (Fin n ↪ Fin N) → Finset (Sym2 (Fin N) → Fin q) := fun φ =>
    univ.filter fun c => ManyTri c (F φ) k
  obtain ⟨D, hD⟩ : ∃ D, D = Fintype.card (Sym2 (Fin N)) := ⟨_, rfl⟩
  have hA : ∀ φ, 4 ^ k * (badA φ).card ≤ q ^ D := by
    intro φ
    have h := card_fewRed_mul_le (F φ) (3 * k) (badA φ) (fun c hc => (mem_filter.mp hc).2)
    rw [hF, ← hD] at h
    have hnum := numA q k m hq h1
    have h5 : (4 ^ k * (badA φ).card) * (2 * q) ^ m ≤ q ^ D * (2 * q) ^ m := by
      have h32 : (32 : ℕ) ^ k = 4 ^ k * 2 ^ (3 * k) := by
        rw [pow_mul, ← mul_pow]
        norm_num
      calc (4 ^ k * (badA φ).card) * (2 * q) ^ m
          = 4 ^ k * ((badA φ).card * 2 ^ m * q ^ m) := by ring
        _ ≤ 4 ^ k * (2 ^ (3 * k) * (2 * q - 1) ^ m * q ^ D) := Nat.mul_le_mul_left _ h
        _ = (32 ^ k * (2 * q - 1) ^ m) * q ^ D := by
            rw [h32]
            ring
        _ ≤ (2 * q) ^ m * q ^ D := Nat.mul_le_mul_right _ hnum
        _ = q ^ D * (2 * q) ^ m := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right h5 (by positivity)
  have hB : ∀ φ, 4 ^ k * (badB φ).card ≤ q ^ D := by
    intro φ
    have h := card_manyTri_mul_le (F φ) k (badB φ) (fun c hc => (mem_filter.mp hc).2)
    rw [hF, Fintype.card_fin, ← hD] at h
    have hnum := numB (m * N) q k h2
    have h5 : (4 ^ k * (badB φ).card) * q ^ (3 * k) ≤ q ^ D * q ^ (3 * k) := by
      calc (4 ^ k * (badB φ).card) * q ^ (3 * k)
          = 4 ^ k * ((badB φ).card * q ^ (3 * k)) := by ring
        _ ≤ 4 ^ k * ((m * N).choose k * q ^ D) := Nat.mul_le_mul_left _ h
        _ = (4 ^ k * (m * N).choose k) * q ^ D := by ring
        _ ≤ q ^ (3 * k) * q ^ D := Nat.mul_le_mul_right _ hnum
        _ = q ^ D * q ^ (3 * k) := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right h5 (by positivity)
  -- union bound over all embeddings
  let bad : Finset (Sym2 (Fin N) → Fin q) := univ.biUnion fun φ => badA φ ∪ badB φ
  have hbad : bad.card < (univ : Finset (Sym2 (Fin N) → Fin q)).card := by
    have hemb : Fintype.card (Fin n ↪ Fin N) ≤ N ^ n := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow N n
    have h6 : 4 ^ k * bad.card ≤ (2 * N ^ n) * q ^ D := by
      calc 4 ^ k * bad.card
          ≤ 4 ^ k * ∑ φ : Fin n ↪ Fin N, (badA φ ∪ badB φ).card :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ ≤ 4 ^ k * ∑ φ : Fin n ↪ Fin N, ((badA φ).card + (badB φ).card) :=
            Nat.mul_le_mul_left _ (sum_le_sum fun φ _ => card_union_le _ _)
        _ = ∑ φ : Fin n ↪ Fin N, (4 ^ k * (badA φ).card + 4 ^ k * (badB φ).card) := by
            rw [mul_sum]
            exact sum_congr rfl fun φ _ => mul_add _ _ _
        _ ≤ ∑ φ : Fin n ↪ Fin N, (q ^ D + q ^ D) :=
            sum_le_sum fun φ _ => Nat.add_le_add (hA φ) (hB φ)
        _ = Fintype.card (Fin n ↪ Fin N) * (2 * q ^ D) := by
            rw [sum_const, card_univ, smul_eq_mul, two_mul]
        _ ≤ N ^ n * (2 * q ^ D) := Nat.mul_le_mul_right _ hemb
        _ = (2 * N ^ n) * q ^ D := by ring
    have hcardU : (univ : Finset (Sym2 (Fin N) → Fin q)).card = q ^ D := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, hD]
    rw [hcardU]
    have hqD : 0 < q ^ D := by positivity
    have h7 : 4 ^ k * bad.card < 4 ^ k * q ^ D :=
      lt_of_le_of_lt h6 (mul_lt_mul_of_pos_right h3 hqD)
    exact Nat.lt_of_mul_lt_mul_left h7
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card hbad
  obtain ⟨P, hP, hPmax⟩ := exists_max_packing c
  refine ⟨cleaned c P, cleaned_cliqueFree c P hPmax, fun φ hφ => ?_⟩
  let φ' : Fin n ↪ Fin N := ⟨φ, hφ⟩
  have hnotA : ¬ FewRed c (F φ') (3 * k) := fun h =>
    hc (mem_biUnion.mpr ⟨φ', mem_univ _, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)⟩)
  have hnotB : ¬ ManyTri c (F φ') k := fun h =>
    hc (mem_biUnion.mpr ⟨φ', mem_univ _, mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)⟩)
  obtain ⟨e, heF, hred, heP⟩ := exists_red_edge c P hP (F φ') k hnotA hnotB
  obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp heF
  revert he₀ hred heP
  refine Sym2.ind (fun u v => ?_) e₀
  intro he₀ hred heP
  rw [mem_edgeFinset, mem_edgeSet] at he₀
  have hmap : φ'.sym2Map s(u, v) = s(φ u, φ v) := rfl
  rw [hmap] at hred heP
  refine ⟨u, v, he₀, ?_⟩
  change φ u ≠ φ v ∧ c s(φ u, φ v) = 0 ∧ s(φ u, φ v) ∉ P.biUnion triEdges
  exact ⟨fun h => he₀.ne (hφ h), hred, heP⟩

/-- **Sudakov's upper bound for `f`.** `f(n) < 341 n^{3/2} log n` for all `n ≥ 2^10`.
Together with `f_lower` this determines `f(n)` up to a factor `O(√log n)`. -/
theorem f_upper_sudakov : ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    (f n : ℝ) < B * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n := by
  refine ⟨341, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 10)] with n hn
  classical
  have hnR : (2 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hL5 : 5 ≤ Real.log n := by
    have h1 : Real.log ((2 : ℝ) ^ 10) ≤ Real.log n := Real.log_le_log (by positivity) hnR
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  generalize hL : Real.log (n : ℝ) = L at hL5 ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt n := ⟨_, rfl⟩
  have hw2 : w ^ 2 = n := by rw [hw]; exact Real.sq_sqrt hnpos.le
  have hw32 : 32 ≤ w := by
    rw [hw]
    calc (32 : ℝ) = Real.sqrt ((32 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by norm_num at hnR ⊢; linarith)
  have hwpos : 0 < w := by linarith
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * w := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, hw]
  have hnwL : 0 ≤ 340 * ((n : ℝ) * w) * L := by positivity
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = ⌊340 * ((n : ℝ) * w) * L⌋₊ := ⟨_, rfl⟩
  have hM₀le : (M₀ : ℝ) ≤ 340 * ((n : ℝ) * w) * L := by rw [hM₀]; exact Nat.floor_le hnwL
  have hM₀lt : 340 * ((n : ℝ) * w) * L < M₀ + 1 := by rw [hM₀]; exact Nat.lt_floor_add_one _
  have hf : f n ≤ M₀ := by
    refine f_le_of_forall_exists hn1 fun G hG hGm => ?_
    have hmcard : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    rw [hmcard] at hGm
    obtain ⟨m, hm⟩ : ∃ m, m = G.edgeFinset.card := ⟨_, rfl⟩
    rw [← hm] at hGm
    have hmR : 340 * ((n : ℝ) * w) * L < m := by
      have h1 : (M₀ : ℝ) + 1 ≤ m := by exact_mod_cast hGm
      linarith
    -- `q = r + 1` with `q² > 240 n + 120`
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℕ, r ^ 2 ≤ 240 * n + 120 ∧ 240 * n + 120 < (r + 1) ^ 2 :=
      ⟨Nat.sqrt (240 * n + 120), Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩
    have hr1R : (r : ℝ) ^ 2 ≤ 240 * n + 120 := by exact_mod_cast hr1
    have hr2R : 240 * (n : ℝ) + 121 ≤ ((r : ℝ) + 1) ^ 2 := by
      have h1 : 240 * n + 121 ≤ (r + 1) ^ 2 := hr2
      exact_mod_cast h1
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hn1024 : (1024 : ℝ) ≤ n := le_trans (by norm_num) hnR
    have hrw : (r : ℝ) + 1 ≤ 17 * w := by
      have h1 : (r : ℝ) ≤ 16 * w := by
        by_contra hcon
        push Not at hcon
        have h2 : 0 < ((r : ℝ) - 16 * w) * ((r : ℝ) + 16 * w) :=
          mul_pos (by linarith) (by linarith)
        have h3 : ((r : ℝ) - 16 * w) * ((r : ℝ) + 16 * w) = (r : ℝ) ^ 2 - 256 * w ^ 2 := by
          ring
        rw [h3, hw2] at h2
        linarith
      linarith
    -- `k = ⌊m / (10 q)⌋`
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 10 * (r + 1) * k ≤ m ∧ m < 10 * (r + 1) * (k + 1) :=
      ⟨m / (10 * (r + 1)), Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by positivity)⟩
    have hk2R : (m : ℝ) < 10 * ((r : ℝ) + 1) * ((k : ℝ) + 1) := by exact_mod_cast hk2
    have hmpos : (0 : ℝ) ≤ m := by positivity
    have hk0 : (0 : ℝ) ≤ k := by positivity
    -- `q³ ≤ 12 m`
    have hq3 : ((r : ℝ) + 1) ^ 3 ≤ 12 * m := by
      have h1 : ((r : ℝ) + 1) ^ 3 ≤ (17 * w) ^ 3 := pow_le_pow_left₀ (by positivity) hrw 3
      have h2 : (17 * w) ^ 3 = 4913 * (n * w) := by rw [← hw2]; ring
      have h3 : 0 < (n : ℝ) * w := by positivity
      have h4 : (n : ℝ) * w * 5 ≤ n * w * L := mul_le_mul_of_nonneg_left hL5 h3.le
      rw [h2] at h1
      linarith
    -- `2 n L - 1 < k`
    have hkL : 2 * (n : ℝ) * L - 1 < k := by
      have h1 : 340 * ((n : ℝ) * w) * L < 10 * (17 * w) * ((k : ℝ) + 1) := by
        calc 340 * ((n : ℝ) * w) * L < m := hmR
          _ < 10 * ((r : ℝ) + 1) * ((k : ℝ) + 1) := hk2R
          _ ≤ 10 * (17 * w) * ((k : ℝ) + 1) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith
      have h2 : 170 * w * (2 * (n : ℝ) * L) < 170 * w * ((k : ℝ) + 1) := by linarith
      have h3 := lt_of_mul_lt_mul_left h2 (by linarith : (0 : ℝ) ≤ 170 * w)
      linarith
    have h2 : 12 * (m * (2 * n - 1)) ≤ k * (r + 1) ^ 3 := by
      have h4 : (12 * ((m : ℝ) * (2 * n)) : ℝ) ≤ k * ((r : ℝ) + 1) ^ 3 := by
        have e1 : (m : ℝ) * ((r : ℝ) + 1) ^ 2
            < 10 * ((r : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) := by
          have hpos : (0 : ℝ) < ((r : ℝ) + 1) ^ 2 := by positivity
          have h5 := mul_lt_mul_of_pos_right hk2R hpos
          calc (m : ℝ) * ((r : ℝ) + 1) ^ 2
              < 10 * ((r : ℝ) + 1) * ((k : ℝ) + 1) * ((r : ℝ) + 1) ^ 2 := h5
            _ = 10 * ((r : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) := by ring
        have e2 : (m : ℝ) * (240 * n + 121) ≤ m * ((r : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hr2R hmpos
        linarith
      have h5 : 12 * (m * (2 * n)) ≤ k * (r + 1) ^ 3 := by exact_mod_cast h4
      calc 12 * (m * (2 * n - 1)) ≤ 12 * (m * (2 * n)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ ≤ k * (r + 1) ^ 3 := h5
    have h3 : 2 * (2 * n - 1) ^ n < 4 ^ k := by
      obtain ⟨Nr, hNr⟩ : ∃ Nr : ℝ, Nr = ((2 * n - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
      have hN1 : (1 : ℝ) ≤ Nr := by
        have h4 : 1 ≤ 2 * n - 1 := by omega
        rw [hNr]
        exact_mod_cast h4
      have hN2 : Nr ≤ 2 * n := by
        have h4 : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
        rw [hNr]
        exact_mod_cast h4
      have hlogN : Real.log Nr ≤ 1 + L := by
        have h4 : Real.log Nr ≤ Real.log (2 * n) := Real.log_le_log (by linarith) hN2
        rw [Real.log_mul (by norm_num) hnpos.ne', hL] at h4
        have h5 := Real.log_two_lt_d9
        linarith
      have key : (2 : ℝ) * Nr ^ n < 4 ^ k := by
        have hNrpos : (0 : ℝ) < Nr := by linarith
        have hpos1 : (0 : ℝ) < 2 * Nr ^ n := by positivity
        have hpos2 : (0 : ℝ) < 4 ^ k := by positivity
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        rw [← Real.log_lt_log_iff hpos1 hpos2, Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_pow, hlog4]
        have h5 := Real.log_two_gt_d9
        have h6 := Real.log_two_lt_d9
        have h7 : (n : ℝ) * Real.log Nr ≤ n * (1 + L) :=
          mul_le_mul_of_nonneg_left hlogN hnpos.le
        have h8 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have h9 : (k : ℝ) * 0.6931471803 ≤ k * Real.log 2 :=
          mul_le_mul_of_nonneg_left h5.le hk0
        have h10 : (n : ℝ) * 5 ≤ n * L := mul_le_mul_of_nonneg_left hL5 hnpos.le
        linarith
      rw [hNr] at key
      exact_mod_cast key
    have hk1' : 10 * (r + 1) * k ≤ G.edgeFinset.card := by rw [← hm]; exact hk1
    have h2' : 12 * (G.edgeFinset.card * (2 * n - 1)) ≤ k * (r + 1) ^ 3 := by
      rw [← hm]; exact h2
    exact exists_triangleFree_hitting G (by omega) hk1' h2' h3
  calc (f n : ℝ) ≤ M₀ := by exact_mod_cast hf
    _ ≤ 340 * ((n : ℝ) * w) * L := hM₀le
    _ < 341 * (n : ℝ) ^ (3 / 2 : ℝ) * L := by
        rw [hpow]
        have h1 : 0 < (n : ℝ) * w * L := by positivity
        linarith

end Main

end Erdos1182

end
