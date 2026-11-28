/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Basic

/-!
# Independent sets in triangle-free graphs

A triangle-free graph on `N` vertices with maximum degree at most `d` has an independent set of
size at least `N * log₂ d / (4 d)`. This is the Ajtai–Komlós–Szemerédi / Shearer bound, in the
form proved by a counting argument over all independent sets (Shearer; see Alon–Spencer,
*The Probabilistic Method*, "Triangle-free graphs have large independence numbers").

The proof here is written as pure double counting, with no probability theory.

Main results:
* `exists_indepSet_of_cliqueFree`: the degree form.
* `exists_indep_subset`: the Ramsey form `R(3, k) ≤ 4k² / log₂ k + 1`, relative to a set `M` of
  vertices.
-/

@[expose] public section

open Finset

namespace Erdos1182

/-- `log₂ d * (2^x + 1) ≤ 2d + x 2^x`: the numerical heart of the local estimate. -/
theorem log_mul_le (d x : ℕ) : Nat.log 2 d * (2 ^ x + 1) ≤ 2 * d + x * 2 ^ x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h1 : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 hd.ne'
  have h2 : Nat.log 2 d ≤ d := (Nat.lt_two_pow_self).le.trans h1
  generalize Nat.log 2 d = l at h1 h2
  rcases le_or_gt l x with hx | hx
  · have h3 : l * 2 ^ x ≤ x * 2 ^ x := Nat.mul_le_mul_right _ hx
    have h4 : l * (2 ^ x + 1) = l * 2 ^ x + l := by ring
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, l = x + j := ⟨l - x, by omega⟩
    have h3 : j * 2 ^ x ≤ d := by
      have h5 : j ≤ 2 ^ j := (Nat.lt_two_pow_self).le
      calc j * 2 ^ x ≤ 2 ^ j * 2 ^ x := Nat.mul_le_mul_right _ h5
        _ = 2 ^ (x + j) := by rw [pow_add, mul_comm]
        _ ≤ d := h1
    have h4 : (x + j) * (2 ^ x + 1) = x * 2 ^ x + j * 2 ^ x + (x + j) := by ring
    omega

/-- `2 * ∑_{T ⊆ X} |T| = |X| * 2^|X|`. -/
theorem two_mul_sum_card_powerset {α : Type*} [DecidableEq α] (X : Finset α) :
    2 * ∑ T ∈ X.powerset, T.card = X.card * 2 ^ X.card := by
  have h : ∑ T ∈ X.powerset, T.card = ∑ T ∈ X.powerset, (X \ T).card := by
    refine Finset.sum_nbij' (fun T => X \ T) (fun T => X \ T) ?_ ?_ ?_ ?_ ?_
    · intro T _; exact mem_powerset.mpr sdiff_subset
    · intro T _; exact mem_powerset.mpr sdiff_subset
    · intro T hT; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)
    · intro T hT; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)
    · intro T hT; rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)]
  calc 2 * ∑ T ∈ X.powerset, T.card
      = ∑ T ∈ X.powerset, T.card + ∑ T ∈ X.powerset, (X \ T).card := by rw [← h]; ring
    _ = ∑ T ∈ X.powerset, (T.card + (X \ T).card) := sum_add_distrib.symm
    _ = ∑ T ∈ X.powerset, X.card := by
        refine sum_congr rfl fun T hT => ?_
        rw [add_comm, card_sdiff_add_card_eq_card (mem_powerset.mp hT)]
    _ = X.card * 2 ^ X.card := by rw [sum_const, card_powerset, smul_eq_mul, mul_comm]

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The family of independent sets of `G`. -/
def indepSets : Finset (Finset V) :=
  univ.filter fun W => ∀ a ∈ W, ∀ b ∈ W, ¬ G.Adj a b

theorem mem_indepSets {W : Finset V} :
    W ∈ indepSets G ↔ ∀ a ∈ W, ∀ b ∈ W, ¬ G.Adj a b := by
  simp [indepSets]

/-- The weight `d * [v ∈ W] + |N(v) ∩ W|` of an independent set `W` at the vertex `v`. -/
def wt (d : ℕ) (v : V) (W : Finset V) : ℕ :=
  d * (if v ∈ W then 1 else 0) + (W.filter (G.Adj v)).card

/-- The part of `W` outside the closed neighbourhood of `v`. -/
def trace (v : V) (W : Finset V) : Finset V :=
  W.filter fun u => u ≠ v ∧ ¬ G.Adj v u

theorem trace_mem_indepSets (v : V) {W : Finset V} (hW : W ∈ indepSets G) :
    trace G v W ∈ indepSets G := by
  rw [mem_indepSets] at hW ⊢
  intro a ha b hb
  exact hW a (mem_filter.mp ha).1 b (mem_filter.mp hb).1

/-- The local estimate on one fibre of `trace`: on the set of independent sets with a prescribed
trace `S` outside `N[v]`, the average weight at `v` is at least `log₂ d / 2`. -/
theorem fiber_bound (hG : G.CliqueFree 3) (d : ℕ) (v : V) (S : Finset V)
    (hS : S ∈ indepSets G) :
    Nat.log 2 d * ((indepSets G).filter fun W => trace G v W = S).card
      ≤ 2 * ∑ W ∈ (indepSets G).filter (fun W => trace G v W = S), wt G d v W := by
  by_cases hS' : ∀ u ∈ S, u ≠ v ∧ ¬ G.Adj v u
  swap
  · have hempty : (indepSets G).filter (fun W => trace G v W = S) = ∅ := by
      refine filter_eq_empty_iff.mpr fun W _ hW => hS' fun u hu => ?_
      rw [← hW] at hu
      exact (mem_filter.mp hu).2
    simp [hempty]
  rw [mem_indepSets] at hS
  set X : Finset V := univ.filter fun u => G.Adj v u ∧ ∀ s ∈ S, ¬ G.Adj u s with hX
  have hXmem : ∀ u, u ∈ X ↔ G.Adj v u ∧ ∀ s ∈ S, ¬ G.Adj u s := by
    intro u; simp [hX]
  have hvS : v ∉ S := fun h => (hS' v h).1 rfl
  -- the neighbours of `v` inside `S ∪ T` are exactly `T`
  have hfilt : ∀ T ⊆ X, (S ∪ T).filter (G.Adj v) = T := by
    intro T hT
    ext u
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hu | hu, hadj⟩
      · exact absurd hadj (hS' u hu).2
      · exact hu
    · intro hu
      exact ⟨Or.inr hu, ((hXmem u).mp (hT hu)).1⟩
  have hfib : (indepSets G).filter (fun W => trace G v W = S)
      = insert (insert v S) (X.powerset.image fun T => S ∪ T) := by
    ext W
    simp only [mem_filter, mem_insert, mem_image, mem_powerset, mem_indepSets]
    constructor
    · rintro ⟨hW, hWS⟩
      have hSW : S ⊆ W := by
        intro u hu
        rw [← hWS] at hu
        exact (mem_filter.mp hu).1
      by_cases hv : v ∈ W
      · left
        ext u
        simp only [mem_insert]
        constructor
        · intro hu
          by_cases huv : u = v
          · exact Or.inl huv
          · right
            rw [← hWS]
            exact mem_filter.mpr ⟨hu, huv, hW v hv u hu⟩
        · rintro (rfl | hu)
          · exact hv
          · exact hSW hu
      · right
        refine ⟨W.filter (G.Adj v), ?_, ?_⟩
        · intro u hu
          rw [mem_filter] at hu
          exact (hXmem u).mpr ⟨hu.2, fun s hs => hW u hu.1 s (hSW hs)⟩
        · ext u
          simp only [mem_union, mem_filter]
          constructor
          · rintro (hu | hu)
            · exact hSW hu
            · exact hu.1
          · intro hu
            by_cases hadj : G.Adj v u
            · exact Or.inr ⟨hu, hadj⟩
            · left
              rw [← hWS]
              exact mem_filter.mpr ⟨hu, fun h => hv (h ▸ hu), hadj⟩
    · rintro (rfl | ⟨T, hT, rfl⟩)
      · refine ⟨?_, ?_⟩
        · intro a ha b hb
          rw [mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact G.irrefl
          · exact (hS' b hb).2
          · exact fun h => (hS' a ha).2 h.symm
          · exact hS a ha b hb
        · ext u
          simp only [trace, mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hu, hne, -⟩
            · exact absurd rfl hne
            · exact hu
          · intro hu
            exact ⟨Or.inr hu, hS' u hu⟩
      · refine ⟨?_, ?_⟩
        · intro a ha b hb
          rw [mem_union] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact hS a ha b hb
          · exact fun h => ((hXmem b).mp (hT hb)).2 a ha h.symm
          · exact ((hXmem a).mp (hT ha)).2 b hb
          · exact fun h => CliqueFree3.false hG ((hXmem a).mp (hT ha)).1
              ((hXmem b).mp (hT hb)).1 h
        · ext u
          simp only [trace, mem_filter, mem_union]
          constructor
          · rintro ⟨hu | hu, -, hnadj⟩
            · exact hu
            · exact absurd ((hXmem u).mp (hT hu)).1 hnadj
          · intro hu
            exact ⟨Or.inl hu, hS' u hu⟩
  have hnotin : insert v S ∉ X.powerset.image fun T => S ∪ T := by
    intro h
    obtain ⟨T, hT, hTeq⟩ := mem_image.mp h
    rw [mem_powerset] at hT
    have hv : v ∈ S ∪ T := hTeq ▸ mem_insert_self v S
    rcases mem_union.mp hv with hv | hv
    · exact hvS hv
    · exact G.irrefl ((hXmem v).mp (hT hv)).1
  have hinj : Set.InjOn (fun T => S ∪ T) (X.powerset : Set (Finset V)) := by
    intro T hT T' hT' h
    rw [mem_coe, mem_powerset] at hT hT'
    have h' : (S ∪ T).filter (G.Adj v) = (S ∪ T').filter (G.Adj v) := by
      simpa using congrArg (fun W : Finset V => W.filter (G.Adj v)) h
    rwa [hfilt T hT, hfilt T' hT'] at h'
  have hwt1 : wt G d v (insert v S) = d := by
    have hempty : (insert v S).filter (G.Adj v) = ∅ := by
      refine filter_eq_empty_iff.mpr fun u hu => ?_
      rcases mem_insert.mp hu with rfl | hu
      · exact G.irrefl
      · exact (hS' u hu).2
    simp [wt, hempty]
  have hwt2 : ∀ T ∈ X.powerset, wt G d v (S ∪ T) = T.card := by
    intro T hT
    rw [mem_powerset] at hT
    have hv : v ∉ S ∪ T := by
      intro hv
      rcases mem_union.mp hv with hv | hv
      · exact hvS hv
      · exact G.irrefl ((hXmem v).mp (hT hv)).1
    simp [wt, hv, hfilt T hT]
  rw [hfib, card_insert_of_notMem hnotin, sum_insert hnotin, card_image_of_injOn hinj,
    sum_image hinj, card_powerset, hwt1, sum_congr rfl hwt2]
  have h1 := two_mul_sum_card_powerset X
  have h2 := log_mul_le d X.card
  have h3 : 2 * (d + ∑ T ∈ X.powerset, T.card) = 2 * d + X.card * 2 ^ X.card := by
    rw [mul_add, h1]
  exact h2.trans h3.symm.le

/-- The local estimate: the average weight at `v` over all independent sets is at least
`log₂ d / 2`. -/
theorem local_bound (hG : G.CliqueFree 3) (d : ℕ) (v : V) :
    Nat.log 2 d * (indepSets G).card ≤ 2 * ∑ W ∈ indepSets G, wt G d v W := by
  have hmaps : ∀ W ∈ indepSets G, trace G v W ∈ indepSets G :=
    fun W hW => trace_mem_indepSets G v hW
  calc Nat.log 2 d * (indepSets G).card
      = ∑ S ∈ indepSets G,
          Nat.log 2 d * ((indepSets G).filter fun W => trace G v W = S).card := by
        rw [card_eq_sum_card_fiberwise hmaps, mul_sum]
    _ ≤ ∑ S ∈ indepSets G,
          2 * ∑ W ∈ (indepSets G).filter (fun W => trace G v W = S), wt G d v W :=
        sum_le_sum fun S hS => fiber_bound G hG d v S hS
    _ = 2 * ∑ W ∈ indepSets G, wt G d v W := by
        rw [← mul_sum, sum_fiberwise_of_maps_to hmaps]

/-- The total weight of an independent set is at most `2 d |W|`. -/
theorem sum_wt_le (d : ℕ) (hd : ∀ v, G.degree v ≤ d) (W : Finset V) :
    ∑ v, wt G d v W ≤ 2 * d * W.card := by
  have h1 : ∑ v : V, d * (if v ∈ W then 1 else 0) = d * W.card := by
    rw [← mul_sum]; simp
  have h2 : ∑ v : V, (W.filter (G.Adj v)).card ≤ d * W.card := by
    calc ∑ v : V, (W.filter (G.Adj v)).card
        = ∑ v : V, ∑ w ∈ W, if G.Adj v w then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [card_filter]
      _ = ∑ w ∈ W, ∑ v : V, if G.Adj v w then 1 else 0 := sum_comm
      _ = ∑ w ∈ W, G.degree w := by
          refine sum_congr rfl fun w _ => ?_
          rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext u
          simp [SimpleGraph.adj_comm]
      _ ≤ ∑ w ∈ W, d := sum_le_sum fun w _ => hd w
      _ = d * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h3 : 2 * d * W.card = d * W.card + d * W.card := by ring
  unfold wt
  rw [sum_add_distrib, h1, h3]
  omega

/-- **Shearer-type bound.** A triangle-free graph with all degrees at most `d` has an independent
set `W` with `|V| * log₂ d ≤ 4 d |W|`. -/
theorem exists_indepSet_of_cliqueFree (hG : G.CliqueFree 3) (d : ℕ)
    (hd : ∀ v, G.degree v ≤ d) :
    ∃ W : Finset V, (∀ a ∈ W, ∀ b ∈ W, ¬ G.Adj a b) ∧
      Fintype.card V * Nat.log 2 d ≤ 4 * d * W.card := by
  have hne : (indepSets G).Nonempty := ⟨∅, by simp [indepSets]⟩
  obtain ⟨W₀, hW₀, hmax⟩ := exists_max_image (indepSets G) card hne
  refine ⟨W₀, (mem_indepSets G).mp hW₀, ?_⟩
  have h1 : Fintype.card V * (Nat.log 2 d * (indepSets G).card)
      ≤ 2 * ∑ v : V, ∑ W ∈ indepSets G, wt G d v W := by
    rw [mul_sum, ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v _ => local_bound G hG d v
  have h2 : ∑ v : V, ∑ W ∈ indepSets G, wt G d v W
      ≤ (indepSets G).card * (2 * d * W₀.card) := by
    rw [sum_comm]
    calc ∑ W ∈ indepSets G, ∑ v : V, wt G d v W
        ≤ ∑ W ∈ indepSets G, 2 * d * W.card := sum_le_sum fun W _ => sum_wt_le G d hd W
      _ ≤ ∑ W ∈ indepSets G, 2 * d * W₀.card :=
          sum_le_sum fun W hW => Nat.mul_le_mul_left _ (hmax W hW)
      _ = (indepSets G).card * (2 * d * W₀.card) := by rw [sum_const, smul_eq_mul]
  have hpos : 0 < (indepSets G).card := card_pos.mpr hne
  have h3 : (Fintype.card V * Nat.log 2 d) * (indepSets G).card
      ≤ (4 * d * W₀.card) * (indepSets G).card := by
    calc (Fintype.card V * Nat.log 2 d) * (indepSets G).card
        = Fintype.card V * (Nat.log 2 d * (indepSets G).card) := by ring
      _ ≤ 2 * ∑ v : V, ∑ W ∈ indepSets G, wt G d v W := h1
      _ ≤ 2 * ((indepSets G).card * (2 * d * W₀.card)) := Nat.mul_le_mul_left _ h2
      _ = (4 * d * W₀.card) * (indepSets G).card := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos

end Counting

/-- **Ramsey form.** Let `C` be a triangle-free graph and `M` a set of vertices with
`4 k² ≤ |M| * log₂ k`. Then `M` contains an independent set of size exactly `k`.
In particular `R(3, k) ≤ ⌈4k² / log₂ k⌉`. -/
theorem exists_indep_subset {V : Type*} [Fintype V] (C : SimpleGraph V) (hC : C.CliqueFree 3)
    (k : ℕ) (hk : 1 ≤ k) (M : Finset V) (hM : 4 * k ^ 2 ≤ M.card * Nat.log 2 k) :
    ∃ I ⊆ M, I.card = k ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ C.Adj a b := by
  classical
  let H : SimpleGraph M := C.comap Subtype.val
  have hH : H.CliqueFree 3 :=
    hC.comap ⟨(SimpleGraph.Embedding.comap (Function.Embedding.subtype _) C).toCopy⟩
  -- it suffices to find an independent set of size at least `k` in `H`
  suffices hsuff : ∃ W : Finset M, k ≤ W.card ∧ ∀ a ∈ W, ∀ b ∈ W, ¬ H.Adj a b by
    obtain ⟨W, hWk, hW⟩ := hsuff
    obtain ⟨T, hT, hTk⟩ := exists_subset_card_eq hWk
    refine ⟨T.map (Function.Embedding.subtype _), ?_, by simpa using hTk, ?_⟩
    · intro x hx
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      exact a.2
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact hW a (hT ha) b (hT hb)
  by_cases hdeg : ∃ v : M, k ≤ H.degree v
  · obtain ⟨v, hv⟩ := hdeg
    refine ⟨H.neighborFinset v, by simpa using hv, ?_⟩
    intro a ha b hb hab
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    exact CliqueFree3.false hH ha hb hab
  · push Not at hdeg
    obtain ⟨W, hW, hWcard⟩ := exists_indepSet_of_cliqueFree H hH k (fun v => (hdeg v).le)
    refine ⟨W, ?_, hW⟩
    rw [Fintype.card_coe] at hWcard
    have h4 : 4 * k * k ≤ 4 * k * W.card := by
      calc 4 * k * k = 4 * k ^ 2 := by ring
        _ ≤ M.card * Nat.log 2 k := hM
        _ ≤ 4 * k * W.card := hWcard
    exact Nat.le_of_mul_le_mul_left h4 (by omega)

end Erdos1182

end
