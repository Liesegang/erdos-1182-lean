/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Proc

/-!
# One step of the triangle-free process: exact counting identities

`J` is the set of chosen pairs, `e = s(a, b)` an open pair, `insert e J` the next state.
For a pair `uv`: `Xset J u v` are the vertices `w` with `uw`, `vw` both open; `Yset J u v` the
vertices `w` with one of `uw`, `vw` chosen and the other open (the "closing partners" of `uv`).
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

open Classical in
/-- Neighbours of `u`. -/
noncomputable def nb (J : Finset (Sym2 (Fin N))) (u : Fin N) : Finset (Fin N) :=
  univ.filter fun w => s(u, w) ∈ J

open Classical in
/-- Common neighbours of `u` and `v`. -/
noncomputable def cod (J : Finset (Sym2 (Fin N))) (u v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => s(u, w) ∈ J ∧ s(v, w) ∈ J

open Classical in
/-- Vertices `w` with `uw` and `vw` both open. -/
noncomputable def Xset (J : Finset (Sym2 (Fin N))) (u v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => Op J u w ∧ Op J v w

open Classical in
/-- Vertices `w` with one of `uw`, `vw` chosen and the other open. -/
noncomputable def Yset (J : Finset (Sym2 (Fin N))) (u v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => (s(u, w) ∈ J ∧ Op J v w) ∨ (Op J u w ∧ s(v, w) ∈ J)

theorem Yset_comm (J : Finset (Sym2 (Fin N))) (u v : Fin N) : Yset J u v = Yset J v u := by
  classical
  ext w
  simp only [Yset, mem_filter, mem_univ, true_and]
  tauto

open Classical in
/-- The open pair at `w ∈ Yset J u v`. -/
noncomputable def partner (J : Finset (Sym2 (Fin N))) (u v w : Fin N) : Sym2 (Fin N) :=
  if s(u, w) ∈ J then s(v, w) else s(u, w)

/-- The closing count as a function of the pair. -/
noncomputable def Ys (J : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) : ℕ :=
  Sym2.lift ⟨fun u v => (Yset J u v).card, fun u v => congrArg Finset.card (Yset_comm J u v)⟩ e

theorem Ys_mk (J : Finset (Sym2 (Fin N))) (u v : Fin N) : Ys J s(u, v) = (Yset J u v).card := rfl

/-- A history is valid if every chosen pair was open when chosen. -/
def Valid : List (Sym2 (Fin N)) → Prop
  | [] => True
  | e :: s => e ∈ openSet s.toFinset ∧ Valid s

/-- No loops and no triangles. -/
def TF (J : Finset (Sym2 (Fin N))) : Prop :=
  (∀ e ∈ J, ¬ e.IsDiag) ∧ ∀ a b c, s(a, b) ∈ J → s(a, c) ∈ J → s(b, c) ∈ J → False

/-- Adding the open pair `ab` closes `uv` (through a chosen pair at the other end). -/
def Closes (J : Finset (Sym2 (Fin N))) (a b u v : Fin N) : Prop :=
  (u = a ∧ s(v, b) ∈ J) ∨ (u = b ∧ s(v, a) ∈ J) ∨ (v = a ∧ s(u, b) ∈ J) ∨ (v = b ∧ s(u, a) ∈ J)

/- ## Helper lemmas

Proof infrastructure for the statements below. Everything is kept in the namespace `StepAux`, so
that the names cannot clash with declarations of later parts. -/

namespace StepAux

theorem sym2_mem_swap {J : Finset (Sym2 (Fin N))} {x y : Fin N} (h : s(x, y) ∈ J) :
    s(y, x) ∈ J := by
  rw [Sym2.eq_swap]
  exact h

theorem mem_nb {J : Finset (Sym2 (Fin N))} {u w : Fin N} : w ∈ nb J u ↔ s(u, w) ∈ J := by
  classical
  simp only [nb, mem_filter, mem_univ, true_and]

theorem mem_cod {J : Finset (Sym2 (Fin N))} {u v w : Fin N} :
    w ∈ cod J u v ↔ s(u, w) ∈ J ∧ s(v, w) ∈ J := by
  classical
  simp only [cod, mem_filter, mem_univ, true_and]

theorem mem_Xset {J : Finset (Sym2 (Fin N))} {u v w : Fin N} :
    w ∈ Xset J u v ↔ Op J u w ∧ Op J v w := by
  classical
  simp only [Xset, mem_filter, mem_univ, true_and]

theorem mem_Yset {J : Finset (Sym2 (Fin N))} {u v w : Fin N} :
    w ∈ Yset J u v ↔ (s(u, w) ∈ J ∧ Op J v w) ∨ (Op J u w ∧ s(v, w) ∈ J) := by
  classical
  simp only [Yset, mem_filter, mem_univ, true_and]

theorem op_mono {J J' : Finset (Sym2 (Fin N))} (h : J ⊆ J') {u v : Fin N} (huv : Op J' u v) :
    Op J u v :=
  ⟨huv.1, fun hm => huv.2.1 (h hm), fun w hw => huv.2.2 w ⟨h hw.1, h hw.2⟩⟩

theorem op_of_insert {J : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)} {u v : Fin N}
    (huv : Op (insert e J) u v) : Op J u v :=
  op_mono (subset_insert e J) huv

theorem tf_not_loop {J : Finset (Sym2 (Fin N))} (hJ : TF J) (x : Fin N) : s(x, x) ∉ J :=
  fun hx => hJ.1 _ hx (Sym2.mk_isDiag_iff.mpr rfl)

/-- A chosen pair is not open. -/
theorem not_mem_openSet_of_mem {J : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)} (h : e ∈ J) :
    e ∉ openSet J := by
  intro he
  obtain ⟨u, v, rfl, huv⟩ := exists_of_mem_openSet he
  exact huv.2.1 h

theorem openSet_insert_subset_aux (J : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) :
    openSet (insert e J) ⊆ openSet J := by
  intro f hf
  obtain ⟨u, v, rfl, huv⟩ := exists_of_mem_openSet hf
  exact mk_mem_openSet.mpr (op_of_insert huv)

/-- The two possible shapes of a vertex of `Yset J u v`, with the value of `partner`. -/
theorem partner_spec {J : Finset (Sym2 (Fin N))} {u v w : Fin N} (hw : w ∈ Yset J u v) :
    (s(u, w) ∈ J ∧ Op J v w ∧ partner J u v w = s(v, w)) ∨
      (Op J u w ∧ s(v, w) ∈ J ∧ partner J u v w = s(u, w)) := by
  rcases mem_Yset.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, h2, ?_⟩
    unfold partner
    exact ite_eq_left h1
  · refine Or.inr ⟨h1, h2, ?_⟩
    unfold partner
    exact ite_eq_right h1.2.1

theorem partner_mem_openSet_aux {J : Finset (Sym2 (Fin N))} {u v w : Fin N}
    (hw : w ∈ Yset J u v) : partner J u v w ∈ openSet J := by
  rcases partner_spec hw with ⟨-, h2, h3⟩ | ⟨h1, -, h3⟩
  · rw [h3]
    exact mk_mem_openSet.mpr h2
  · rw [h3]
    exact mk_mem_openSet.mpr h1

/-- For an open pair `uw`: the pairs `e` whose insertion makes `uw` non-open. -/
theorem not_op_insert_iff {J : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)} {u w : Fin N}
    (huw : Op J u w) :
    ¬ Op (insert e J) u w ↔
      e = s(u, w) ∨ ∃ z, (e = s(u, z) ∧ s(w, z) ∈ J) ∨ (e = s(w, z) ∧ s(u, z) ∈ J) := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨c1, c2⟩ := not_or.mp hcon
    apply h
    refine ⟨huw.1, ?_, ?_⟩
    · intro hm
      rcases mem_insert.mp hm with hm | hm
      · exact c1 hm.symm
      · exact huw.2.1 hm
    · rintro z ⟨hz1, hz2⟩
      rcases mem_insert.mp hz1 with hz1 | hz1 <;> rcases mem_insert.mp hz2 with hz2 | hz2
      · rcases Sym2.eq_iff.mp (hz1.trans hz2.symm) with ⟨h', -⟩ | ⟨h', h''⟩
        · exact huw.1 h'
        · exact huw.1 (h'.trans h'')
      · exact c2 ⟨z, Or.inl ⟨hz1.symm, hz2⟩⟩
      · exact c2 ⟨z, Or.inr ⟨hz2.symm, hz1⟩⟩
      · exact huw.2.2 z ⟨hz1, hz2⟩
  · rintro (rfl | ⟨z, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩) hop
    · exact hop.2.1 (mem_insert_self _ _)
    · exact hop.2.2 z ⟨mem_insert_self _ _, mem_insert_of_mem h2⟩
    · exact hop.2.2 z ⟨mem_insert_of_mem h2, mem_insert_self _ _⟩

/-- "Killing" is symmetric: if inserting `e` makes the open pair `f` non-open, then inserting `f`
makes `e` non-open. -/
theorem not_mem_openSet_insert_symm {J : Finset (Sym2 (Fin N))} {e f : Sym2 (Fin N)}
    (hf : f ∈ openSet J) (h : f ∉ openSet (insert e J)) : e ∉ openSet (insert f J) := by
  obtain ⟨u, w, rfl, huw⟩ := exists_of_mem_openSet hf
  have h' : ¬ Op (insert e J) u w := fun hop => h (mk_mem_openSet.mpr hop)
  rcases (not_op_insert_iff huw).mp h' with rfl | ⟨z, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
  · exact not_mem_openSet_of_mem (mem_insert_self _ _)
  · intro hmem
    have hop := mk_mem_openSet.mp hmem
    exact hop.2.2 w ⟨mem_insert_self _ _, mem_insert_of_mem (sym2_mem_swap h2)⟩
  · intro hmem
    have hop := mk_mem_openSet.mp hmem
    exact hop.2.2 u ⟨mem_insert.mpr (Or.inl Sym2.eq_swap), mem_insert_of_mem (sym2_mem_swap h2)⟩

/-- The open pairs destroyed by inserting the open pair `ab`. -/
theorem not_mem_openSet_insert_iff {J : Finset (Sym2 (Fin N))} {a b : Fin N} (hab : Op J a b)
    {f : Sym2 (Fin N)} (hf : f ∈ openSet J) :
    f ∉ openSet (insert s(a, b) J) ↔
      f = s(a, b) ∨ ∃ z, (f = s(a, z) ∧ s(b, z) ∈ J) ∨ (f = s(b, z) ∧ s(a, z) ∈ J) := by
  constructor
  · intro h
    exact (not_op_insert_iff hab).mp fun hop =>
      not_mem_openSet_insert_symm hf h (mk_mem_openSet.mpr hop)
  · intro h
    exact not_mem_openSet_insert_symm (mk_mem_openSet.mpr hab)
      (fun h' => (not_op_insert_iff hab).mpr h (mk_mem_openSet.mp h'))

theorem openSet_sdiff_insert {J : Finset (Sym2 (Fin N))} {a b : Fin N} (hab : Op J a b) :
    openSet J \ openSet (insert s(a, b) J)
      = insert s(a, b) ((Yset J a b).image (partner J a b)) := by
  classical
  ext f
  simp only [mem_sdiff, mem_insert, mem_image]
  constructor
  · rintro ⟨hf, hnf⟩
    rcases (not_mem_openSet_insert_iff hab hf).mp hnf with h | ⟨z, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · exact Or.inl h
    · have haz : Op J a z := mk_mem_openSet.mp hf
      refine Or.inr ⟨z, mem_Yset.mpr (Or.inr ⟨haz, h2⟩), ?_⟩
      unfold partner
      exact ite_eq_right haz.2.1
    · have hbz : Op J b z := mk_mem_openSet.mp hf
      refine Or.inr ⟨z, mem_Yset.mpr (Or.inl ⟨h2, hbz⟩), ?_⟩
      unfold partner
      exact ite_eq_left h2
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨mk_mem_openSet.mpr hab, not_mem_openSet_of_mem (mem_insert_self _ _)⟩
    · refine ⟨partner_mem_openSet_aux hz, ?_⟩
      rcases partner_spec hz with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
      · rw [h3]
        intro hmem
        have hop := mk_mem_openSet.mp hmem
        exact hop.2.2 a
          ⟨mem_insert.mpr (Or.inl Sym2.eq_swap), mem_insert_of_mem (sym2_mem_swap h1)⟩
      · rw [h3]
        intro hmem
        have hop := mk_mem_openSet.mp hmem
        exact hop.2.2 b ⟨mem_insert_self _ _, mem_insert_of_mem (sym2_mem_swap h2)⟩

theorem card_openSet_sdiff_insert {J : Finset (Sym2 (Fin N))} (hJ : TF J) {a b : Fin N}
    (hab : Op J a b) :
    (openSet J \ openSet (insert s(a, b) J)).card = 1 + (Yset J a b).card := by
  classical
  have hloop := tf_not_loop hJ
  have hinj : Set.InjOn (partner J a b) (Yset J a b : Set (Fin N)) := by
    intro x hx y hy hxy
    rcases partner_spec (mem_coe.mp hx) with ⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩ <;>
      rcases partner_spec (mem_coe.mp hy) with ⟨hy1, hy2, hy3⟩ | ⟨hy1, hy2, hy3⟩
    · rw [hx3, hy3] at hxy
      rcases Sym2.eq_iff.mp hxy with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hy2.1
    · rw [hx3, hy3] at hxy
      rcases Sym2.eq_iff.mp hxy with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h.symm hab.1
      · exfalso
        rw [h] at hx1
        exact hloop _ hx1
    · rw [hx3, hy3] at hxy
      rcases Sym2.eq_iff.mp hxy with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hab.1
      · exfalso
        rw [h] at hx2
        exact hloop _ hx2
    · rw [hx3, hy3] at hxy
      rcases Sym2.eq_iff.mp hxy with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hy1.1
  have hnot : s(a, b) ∉ (Yset J a b).image (partner J a b) := by
    intro hmem
    obtain ⟨z, hz, hzeq⟩ := mem_image.mp hmem
    rcases partner_spec hz with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
    · rw [h3] at hzeq
      rcases Sym2.eq_iff.mp hzeq with ⟨h, -⟩ | ⟨-, h⟩
      · exact hab.1 h.symm
      · rw [h] at h1
        exact hloop _ h1
    · rw [h3] at hzeq
      rcases Sym2.eq_iff.mp hzeq with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h] at h2
        exact hloop _ h2
      · exact hab.1 h
  rw [openSet_sdiff_insert hab, card_insert_of_notMem hnot, card_image_of_injOn hinj]
  omega

/-- The number of open pairs whose insertion destroys the open pair `f`. -/
theorem card_filter_killers {J : Finset (Sym2 (Fin N))} (hJ : TF J) {f : Sym2 (Fin N)}
    (hf : f ∈ openSet J) :
    ((openSet J).filter fun e => f ∉ openSet (insert e J)).card = 1 + Ys J f := by
  classical
  obtain ⟨u, w, rfl, huw⟩ := exists_of_mem_openSet hf
  have hset : ((openSet J).filter fun e => s(u, w) ∉ openSet (insert e J))
      = openSet J \ openSet (insert s(u, w) J) := by
    ext e
    rw [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, not_mem_openSet_insert_symm hf h.2⟩,
      fun h => ⟨h.1, not_mem_openSet_insert_symm h.1 h.2⟩⟩
  rw [hset, card_openSet_sdiff_insert hJ huw, Ys_mk]

/-- If `uv`, `uw`, `vw` are all open, no single insertion destroys both `uw` and `vw`. -/
theorem not_both_killed {J : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)} {u v w : Fin N}
    (huv : Op J u v) (huw : Op J u w) (hvw : Op J v w)
    (n1 : ¬ Op (insert e J) u w) (n2 : ¬ Op (insert e J) v w) : False := by
  rcases (not_op_insert_iff huw).mp n1 with h1 | ⟨z, ⟨h1, k1⟩ | ⟨h1, k1⟩⟩ <;>
    rcases (not_op_insert_iff hvw).mp n2 with h2 | ⟨y, ⟨h2, k2⟩ | ⟨h2, k2⟩⟩
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨h, -⟩
    · exact huv.1 h
    · exact huw.1 h
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨-, h⟩
    · exact huv.1 h
    · exact hvw.1 h.symm
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨h, -⟩
    · exact huw.1 h
    · rw [← h] at k2
      exact huv.2.1 (sym2_mem_swap k2)
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨h, -⟩
    · exact huv.1 h
    · exact huw.1 h
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨-, h⟩
    · exact huv.1 h
    · rw [h] at k1
      exact hvw.2.1 (sym2_mem_swap k1)
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨h, -⟩
    · exact huw.1 h
    · rw [← h] at k2
      exact huv.2.1 (sym2_mem_swap k2)
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨-, h⟩
    · exact hvw.1 h.symm
    · rw [h] at k1
      exact huv.2.1 k1
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, -⟩ | ⟨-, h⟩
    · exact hvw.1 h.symm
    · rw [h] at k1
      exact huv.2.1 k1
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h] at k2
      exact huv.2.2 z ⟨k1, k2⟩
    · rw [h] at k1
      exact huw.2.1 k1

/-- A vertex of `Yset J u v` survives an insertion iff its open pair survives. -/
theorem mem_Yset_insert_iff {J : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)} {u v w : Fin N}
    (hw : w ∈ Yset J u v) :
    w ∈ Yset (insert e J) u v ↔ partner J u v w ∈ openSet (insert e J) := by
  rcases partner_spec hw with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
  · rw [h3, mk_mem_openSet, mem_Yset]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd (mem_insert_of_mem h1) h.2.1
    · intro h
      exact Or.inl ⟨mem_insert_of_mem h1, h⟩
  · rw [h3, mk_mem_openSet, mem_Yset]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd (mem_insert_of_mem h2) h.2.1
      · exact h
    · intro h
      exact Or.inr ⟨h, mem_insert_of_mem h2⟩

/-- Where a pair `xw` destroyed by the insertion of `ab` can sit. -/
theorem not_op_insert_cases {J : Finset (Sym2 (Fin N))} {a b x w : Fin N} (hxw : Op J x w)
    (hn : ¬ Op (insert s(a, b) J) x w) :
    w = a ∨ w = b ∨ (x = a ∧ s(b, w) ∈ J) ∨ (x = b ∧ s(a, w) ∈ J) := by
  rcases (not_op_insert_iff hxw).mp hn with h | ⟨z, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rcases Sym2.eq_iff.mp h with ⟨-, hb⟩ | ⟨ha, -⟩
    · exact Or.inr (Or.inl hb.symm)
    · exact Or.inl ha.symm
  · rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine Or.inr (Or.inr (Or.inl ⟨ha.symm, ?_⟩))
      rw [hb]
      exact sym2_mem_swap h2
    · refine Or.inr (Or.inr (Or.inr ⟨hb.symm, ?_⟩))
      rw [ha]
      exact sym2_mem_swap h2
  · rcases Sym2.eq_iff.mp h1 with ⟨ha, -⟩ | ⟨-, hb⟩
    · exact Or.inl ha.symm
    · exact Or.inr (Or.inl hb.symm)

theorem Yset_lost_cases {J : Finset (Sym2 (Fin N))} {a b u v w : Fin N}
    (hw : w ∈ Yset J u v \ Yset (insert s(a, b) J) u v) :
    w = a ∨ w = b ∨ (v = a ∧ w ∈ cod J u b) ∨ (v = b ∧ w ∈ cod J u a) ∨
      (u = a ∧ w ∈ cod J v b) ∨ (u = b ∧ w ∈ cod J v a) := by
  classical
  obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
  rcases partner_spec hw1 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · have hn : ¬ Op (insert s(a, b) J) v w := fun h =>
      hw2 (mem_Yset.mpr (Or.inl ⟨mem_insert_of_mem h1, h⟩))
    rcases not_op_insert_cases h2 hn with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h, mem_cod.mpr ⟨h1, h'⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, mem_cod.mpr ⟨h1, h'⟩⟩)))
  · have hn : ¬ Op (insert s(a, b) J) u w := fun h =>
      hw2 (mem_Yset.mpr (Or.inr ⟨h, mem_insert_of_mem h2⟩))
    rcases not_op_insert_cases h1 hn with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, mem_cod.mpr ⟨h2, h'⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, mem_cod.mpr ⟨h2, h'⟩⟩))))

/-- Double counting for a relation between two finsets. -/
theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter fun b => r a b).card = ∑ b ∈ t, (s.filter fun a => r a b).card := by
  simp_rw [card_filter]
  exact sum_comm

end StepAux

open StepAux

/- ## Basic facts -/

theorem Op.mono {J J' : Finset (Sym2 (Fin N))} (h : J ⊆ J') {u v : Fin N} (huv : Op J' u v) :
    Op J u v := by
  exact op_mono h huv

theorem tf_empty : TF (∅ : Finset (Sym2 (Fin N))) := by
  exact ⟨fun e he => absurd he (notMem_empty e), fun a b c h _ _ => absurd h (notMem_empty _)⟩

theorem tf_insert {J : Finset (Sym2 (Fin N))} (hJ : TF J) {a b : Fin N} (hab : Op J a b) :
    TF (insert s(a, b) J) := by
  have hloop := tf_not_loop hJ
  have key : ∀ z, ¬ (s(a, z) ∈ insert s(a, b) J ∧ s(b, z) ∈ insert s(a, b) J) := by
    rintro z ⟨h1, h2⟩
    rcases mem_insert.mp h1 with h1 | h1
    · rcases Sym2.eq_iff.mp h1 with ⟨-, hz⟩ | ⟨h, -⟩
      · rw [hz] at h2
        rcases mem_insert.mp h2 with h2 | h2
        · rcases Sym2.eq_iff.mp h2 with ⟨h, -⟩ | ⟨-, h⟩
          · exact hab.1 h.symm
          · exact hab.1 h.symm
        · exact hloop _ h2
      · exact hab.1 h
    · rcases mem_insert.mp h2 with h2 | h2
      · rcases Sym2.eq_iff.mp h2 with ⟨h, -⟩ | ⟨-, hz⟩
        · exact hab.1 h.symm
        · rw [hz] at h1
          exact hloop _ h1
      · exact hab.2.2 z ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · rw [Sym2.mk_isDiag_iff]
      exact hab.1
    · exact hJ.1 e he
  · intro x y z h1 h2 h3
    rcases mem_insert.mp h1 with e1 | h1'
    · rcases Sym2.eq_iff.mp e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key z ⟨h2, h3⟩
      · exact key z ⟨h3, h2⟩
    · rcases mem_insert.mp h2 with e2 | h2'
      · rcases Sym2.eq_iff.mp e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key y ⟨h1, sym2_mem_swap h3⟩
        · exact key y ⟨sym2_mem_swap h3, h1⟩
      · rcases mem_insert.mp h3 with e3 | h3'
        · rcases Sym2.eq_iff.mp e3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact key x ⟨sym2_mem_swap h1, sym2_mem_swap h2⟩
          · exact key x ⟨sym2_mem_swap h2, sym2_mem_swap h1⟩
        · exact hJ.2 x y z h1' h2' h3'

theorem Valid.tf {s : List (Sym2 (Fin N))} (h : Valid s) : TF s.toFinset := by
  induction s with
  | nil =>
    rw [List.toFinset_nil]
    exact tf_empty
  | cons e s ih =>
    have h' : e ∈ openSet s.toFinset ∧ Valid s := h
    obtain ⟨he, hs⟩ := h'
    obtain ⟨a, b, rfl, hab⟩ := exists_of_mem_openSet he
    rw [List.toFinset_cons]
    exact tf_insert (ih hs) hab

theorem op_insert_iff {J : Finset (Sym2 (Fin N))} {a b : Fin N} (_hab : Op J a b) {u v : Fin N} :
    Op (insert s(a, b) J) u v ↔ Op J u v ∧ s(u, v) ≠ s(a, b) ∧ ¬ Closes J a b u v := by
  constructor
  · intro h
    have huv : Op J u v := op_of_insert h
    have hn : ¬ (s(a, b) = s(u, v) ∨
        ∃ z, (s(a, b) = s(u, z) ∧ s(v, z) ∈ J) ∨ (s(a, b) = s(v, z) ∧ s(u, z) ∈ J)) :=
      fun hx => (not_op_insert_iff huv).mpr hx h
    refine ⟨huv, fun heq => hn (Or.inl heq.symm), fun hc => hn (Or.inr ?_)⟩
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨b, Or.inl ⟨by rw [h1], h2⟩⟩
    · exact ⟨a, Or.inl ⟨by rw [h1]; exact Sym2.eq_swap, h2⟩⟩
    · exact ⟨b, Or.inr ⟨by rw [h1], h2⟩⟩
    · exact ⟨a, Or.inr ⟨by rw [h1]; exact Sym2.eq_swap, h2⟩⟩
  · rintro ⟨huv, hne, hc⟩
    by_contra hn
    rcases (not_op_insert_iff huv).mp hn with h | ⟨z, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hne h.symm
    · rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hc (Or.inl ⟨ha.symm, by rw [hb]; exact h2⟩)
      · exact hc (Or.inr (Or.inl ⟨hb.symm, by rw [ha]; exact h2⟩))
    · rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hc (Or.inr (Or.inr (Or.inl ⟨ha.symm, by rw [hb]; exact h2⟩)))
      · exact hc (Or.inr (Or.inr (Or.inr ⟨hb.symm, by rw [ha]; exact h2⟩)))

theorem card_openSet_empty : (openSet (∅ : Finset (Sym2 (Fin N)))).card = N.choose 2 := by
  classical
  have h := Sym2.card_subtype_not_diag (α := Fin N)
  rw [Fintype.card_subtype, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext e
  refine Sym2.ind (fun u v => ?_) e
  rw [mk_mem_openSet, mem_filter, Sym2.mk_isDiag_iff]
  constructor
  · intro h'
    exact ⟨mem_univ _, h'.1⟩
  · rintro ⟨-, h'⟩
    exact ⟨h', notMem_empty _, fun w hw => notMem_empty _ hw.1⟩

theorem card_Xset_empty {u v : Fin N} (h : u ≠ v) :
    (Xset (∅ : Finset (Sym2 (Fin N))) u v).card = N - 2 := by
  classical
  have hX : Xset (∅ : Finset (Sym2 (Fin N))) u v = univ \ {u, v} := by
    ext w
    rw [mem_Xset, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨mem_univ _, ?_⟩
      rintro (hw | hw)
      · exact h1.1 hw.symm
      · exact h2.1 hw.symm
    · rintro ⟨-, hw⟩
      have hop : ∀ x : Fin N, x ≠ w → Op (∅ : Finset (Sym2 (Fin N))) x w := fun x hx =>
        ⟨hx, notMem_empty _, fun z hz => notMem_empty _ hz.1⟩
      exact ⟨hop u (fun e => hw (Or.inl e.symm)), hop v (fun e => hw (Or.inr e.symm))⟩
  have h1 := card_sdiff_add_card_eq_card (subset_univ ({u, v} : Finset (Fin N)))
  rw [card_univ, Fintype.card_fin, card_pair h] at h1
  rw [hX]
  omega

theorem Yset_empty (u v : Fin N) : Yset (∅ : Finset (Sym2 (Fin N))) u v = ∅ := by
  classical
  ext w
  rw [mem_Yset]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (notMem_empty _)
    · exact absurd h (notMem_empty _)
  · intro h
    exact absurd h (notMem_empty _)

theorem nb_empty (u : Fin N) : nb (∅ : Finset (Sym2 (Fin N))) u = ∅ := by
  classical
  ext w
  rw [mem_nb]
  constructor
  · intro h
    exact absurd h (notMem_empty _)
  · intro h
    exact absurd h (notMem_empty _)

theorem cod_empty (u v : Fin N) : cod (∅ : Finset (Sym2 (Fin N))) u v = ∅ := by
  classical
  ext w
  rw [mem_cod]
  constructor
  · rintro ⟨h, -⟩
    exact absurd h (notMem_empty _)
  · intro h
    exact absurd h (notMem_empty _)

theorem Yset_subset_nb (J : Finset (Sym2 (Fin N))) (u v : Fin N) :
    Yset J u v ⊆ nb J u ∪ nb J v := by
  classical
  intro w hw
  rw [mem_union, mem_nb, mem_nb]
  rcases mem_Yset.mp hw with ⟨h, -⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

open Classical in
/-- Sums over open pairs as sums over ordered open pairs. -/
theorem two_mul_sum_openSet (J : Finset (Sym2 (Fin N))) (F : Sym2 (Fin N) → ℝ) :
    2 * ∑ e ∈ openSet J, F e
      = ∑ p ∈ (univ : Finset (Fin N × Fin N)) with Op J p.1 p.2, F s(p.1, p.2) := by
  have hmaps : ∀ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => Op J p.1 p.2),
      s(p.1, p.2) ∈ openSet J := by
    intro p hp
    exact mk_mem_openSet.mpr (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨u, v, rfl, huv⟩ := exists_of_mem_openSet he
  have hfib : ((univ : Finset (Fin N × Fin N)).filter (fun p => Op J p.1 p.2)).filter
      (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    · rintro (rfl | rfl)
      · exact ⟨huv, rfl⟩
      · exact ⟨huv.symm, Sym2.eq_swap⟩
  have hne : (u, v) ≠ (v, u) := fun h => huv.1 (congrArg Prod.fst h)
  rw [hfib, sum_pair hne]
  show 2 * F s(u, v) = F s(u, v) + F s(v, u)
  rw [Sym2.eq_swap (a := v) (b := u)]
  ring

/- ## The number of open pairs -/

theorem card_openSet_insert {J : Finset (Sym2 (Fin N))} (hJ : TF J) {a b : Fin N}
    (hab : Op J a b) :
    (openSet (insert s(a, b) J)).card + 1 + (Yset J a b).card = (openSet J).card := by
  classical
  have h1 := card_openSet_sdiff_insert hJ hab
  have h2 := card_sdiff_add_card_eq_card (openSet_insert_subset_aux J s(a, b))
  omega

/- ## `Xset` -/

theorem Xset_insert_subset (J : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) (u v : Fin N) :
    Xset (insert e J) u v ⊆ Xset J u v := by
  intro w hw
  obtain ⟨h1, h2⟩ := mem_Xset.mp hw
  exact mem_Xset.mpr ⟨op_of_insert h1, op_of_insert h2⟩

theorem Xset_removed_subset {J : Finset (Sym2 (Fin N))} {a b : Fin N} (_hab : Op J a b)
    (u v : Fin N) :
    Xset J u v \ Xset (insert s(a, b) J) u v ⊆ insert a (insert b (nb J a ∪ nb J b)) := by
  classical
  intro w hw
  obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
  obtain ⟨huw, hvw⟩ := mem_Xset.mp hw1
  have hcases : ∃ x, w = a ∨ w = b ∨ (x = a ∧ s(b, w) ∈ J) ∨ (x = b ∧ s(a, w) ∈ J) := by
    by_cases h1 : Op (insert s(a, b) J) u w
    · have h2 : ¬ Op (insert s(a, b) J) v w := fun h2 => hw2 (mem_Xset.mpr ⟨h1, h2⟩)
      exact ⟨v, not_op_insert_cases hvw h2⟩
    · exact ⟨u, not_op_insert_cases huw h1⟩
  obtain ⟨x, hx⟩ := hcases
  simp only [mem_insert, mem_union, mem_nb]
  rcases hx with h | h | ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Exact drift of `X`: every `w ∈ Xset J u v` is removed by exactly
`2 + Y(uw) + Y(vw)` open choices. -/
theorem sum_Xset_removed {J : Finset (Sym2 (Fin N))} (hJ : TF J) {u v : Fin N}
    (huv : Op J u v) :
    ∑ e ∈ openSet J, (Xset J u v \ Xset (insert e J) u v).card
      = ∑ w ∈ Xset J u v, (2 + (Yset J u w).card + (Yset J v w).card) := by
  classical
  have h1 : ∀ e, Xset J u v \ Xset (insert e J) u v
      = (Xset J u v).filter
          (fun w => s(u, w) ∉ openSet (insert e J) ∨ s(v, w) ∉ openSet (insert e J)) := by
    intro e
    ext w
    rw [mem_sdiff, mem_filter]
    constructor
    · rintro ⟨hw, hn⟩
      refine ⟨hw, ?_⟩
      by_contra hcon
      obtain ⟨c1, c2⟩ := not_or.mp hcon
      exact hn (mem_Xset.mpr
        ⟨mk_mem_openSet.mp (not_not.mp c1), mk_mem_openSet.mp (not_not.mp c2)⟩)
    · rintro ⟨hw, hn⟩
      refine ⟨hw, fun hmem => ?_⟩
      obtain ⟨c1, c2⟩ := mem_Xset.mp hmem
      rcases hn with hn | hn
      · exact hn (mk_mem_openSet.mpr c1)
      · exact hn (mk_mem_openSet.mpr c2)
  have h2 : ∀ w ∈ Xset J u v,
      ((openSet J).filter
        (fun e => s(u, w) ∉ openSet (insert e J) ∨ s(v, w) ∉ openSet (insert e J))).card
        = 2 + (Yset J u w).card + (Yset J v w).card := by
    intro w hw
    obtain ⟨huw, hvw⟩ := mem_Xset.mp hw
    have hdisj : Disjoint ((openSet J).filter (fun e => s(u, w) ∉ openSet (insert e J)))
        ((openSet J).filter (fun e => s(v, w) ∉ openSet (insert e J))) := by
      rw [disjoint_left]
      intro e he1 he2
      exact not_both_killed huv huw hvw
        (fun h => (mem_filter.mp he1).2 (mk_mem_openSet.mpr h))
        (fun h => (mem_filter.mp he2).2 (mk_mem_openSet.mpr h))
    have hunion : (openSet J).filter
        (fun e => s(u, w) ∉ openSet (insert e J) ∨ s(v, w) ∉ openSet (insert e J))
        = (openSet J).filter (fun e => s(u, w) ∉ openSet (insert e J)) ∪
          (openSet J).filter (fun e => s(v, w) ∉ openSet (insert e J)) := by
      ext e
      simp only [mem_filter, mem_union]
      tauto
    rw [hunion, card_union_of_disjoint hdisj, card_filter_killers hJ (mk_mem_openSet.mpr huw),
      card_filter_killers hJ (mk_mem_openSet.mpr hvw), Ys_mk, Ys_mk]
    omega
  calc ∑ e ∈ openSet J, (Xset J u v \ Xset (insert e J) u v).card
      = ∑ e ∈ openSet J, ((Xset J u v).filter
          (fun w => s(u, w) ∉ openSet (insert e J) ∨ s(v, w) ∉ openSet (insert e J))).card :=
        sum_congr rfl fun e _ => by rw [h1 e]
    _ = ∑ w ∈ Xset J u v, ((openSet J).filter
          (fun e => s(u, w) ∉ openSet (insert e J) ∨ s(v, w) ∉ openSet (insert e J))).card :=
        sum_card_filter_comm (openSet J) (Xset J u v)
          (fun e w => s(u, w) ∉ openSet (insert e J) ∨ s(v, w) ∉ openSet (insert e J))
    _ = ∑ w ∈ Xset J u v, (2 + (Yset J u w).card + (Yset J v w).card) := sum_congr rfl h2

/- ## `Yset` -/

/-- Exact gain of `Y`: `w` enters `Yset J u v` exactly when `uw` or `vw` is chosen and
`w ∈ Xset J u v`. -/
theorem sum_Yset_gained {J : Finset (Sym2 (Fin N))} (_hJ : TF J) {u v : Fin N}
    (huv : Op J u v) :
    ∑ e ∈ openSet J, (Yset (insert e J) u v \ Yset J u v).card = 2 * (Xset J u v).card := by
  classical
  have h1 : ∀ e ∈ openSet J, Yset (insert e J) u v \ Yset J u v
      = (Xset J u v).filter (fun w => e = s(u, w) ∨ e = s(v, w)) := by
    intro e he
    ext w
    simp only [mem_sdiff, mem_filter, mem_Xset, mem_Yset]
    constructor
    · rintro ⟨h | h, hn⟩
      · obtain ⟨hm, hop⟩ := h
        have hvw : Op J v w := op_of_insert hop
        rcases mem_insert.mp hm with heq | hin
        · subst heq
          exact ⟨⟨mk_mem_openSet.mp he, hvw⟩, Or.inl rfl⟩
        · exact absurd (Or.inl ⟨hin, hvw⟩) hn
      · obtain ⟨hop, hm⟩ := h
        have huw : Op J u w := op_of_insert hop
        rcases mem_insert.mp hm with heq | hin
        · subst heq
          exact ⟨⟨huw, mk_mem_openSet.mp he⟩, Or.inr rfl⟩
        · exact absurd (Or.inr ⟨huw, hin⟩) hn
    · rintro ⟨⟨huw, hvw⟩, h | h⟩
      · subst h
        refine ⟨Or.inl ⟨mem_insert_self _ _, ?_⟩, ?_⟩
        · by_contra hn
          exact not_both_killed huv huw hvw (fun h => h.2.1 (mem_insert_self _ _)) hn
        · rintro (⟨k1, -⟩ | ⟨-, k2⟩)
          · exact huw.2.1 k1
          · exact hvw.2.1 k2
      · subst h
        refine ⟨Or.inr ⟨?_, mem_insert_self _ _⟩, ?_⟩
        · by_contra hn
          exact not_both_killed huv huw hvw hn (fun h => h.2.1 (mem_insert_self _ _))
        · rintro (⟨k1, -⟩ | ⟨-, k2⟩)
          · exact huw.2.1 k1
          · exact hvw.2.1 k2
  have h2 : ∀ w ∈ Xset J u v,
      ((openSet J).filter (fun e => e = s(u, w) ∨ e = s(v, w))).card = 2 := by
    intro w hw
    obtain ⟨huw, hvw⟩ := mem_Xset.mp hw
    have hpair : (openSet J).filter (fun e => e = s(u, w) ∨ e = s(v, w))
        = {s(u, w), s(v, w)} := by
      ext e
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨mk_mem_openSet.mpr huw, Or.inl rfl⟩
        · exact ⟨mk_mem_openSet.mpr hvw, Or.inr rfl⟩
    have hne : s(u, w) ≠ s(v, w) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨h', -⟩
      · exact huv.1 h'
      · exact huw.1 h'
    rw [hpair, card_pair hne]
  calc ∑ e ∈ openSet J, (Yset (insert e J) u v \ Yset J u v).card
      = ∑ e ∈ openSet J, ((Xset J u v).filter (fun w => e = s(u, w) ∨ e = s(v, w))).card :=
        sum_congr rfl fun e he => by rw [h1 e he]
    _ = ∑ w ∈ Xset J u v, ((openSet J).filter (fun e => e = s(u, w) ∨ e = s(v, w))).card :=
        sum_card_filter_comm (openSet J) (Xset J u v) (fun e w => e = s(u, w) ∨ e = s(v, w))
    _ = ∑ w ∈ Xset J u v, 2 := sum_congr rfl h2
    _ = 2 * (Xset J u v).card := by
        rw [sum_const, smul_eq_mul]
        omega

theorem Yset_gained_card_le {J : Finset (Sym2 (Fin N))} {a b : Fin N} (_hab : Op J a b)
    (u v : Fin N) : (Yset (insert s(a, b) J) u v \ Yset J u v).card ≤ 2 := by
  classical
  have hsub : Yset (insert s(a, b) J) u v \ Yset J u v ⊆ {a, b} := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
    have key : ∀ x : Fin N, s(x, w) ∈ insert s(a, b) J → s(x, w) ∉ J →
        w ∈ ({a, b} : Finset (Fin N)) := by
      intro x hx hxn
      rw [mem_insert, mem_singleton]
      rcases mem_insert.mp hx with h | h
      · rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact Or.inr h'
        · exact Or.inl h'
      · exact absurd h hxn
    rcases mem_Yset.mp hw1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key u h1 (fun h => hw2 (mem_Yset.mpr (Or.inl ⟨h, op_of_insert h2⟩)))
    · exact key v h2 (fun h => hw2 (mem_Yset.mpr (Or.inr ⟨op_of_insert h1, h⟩)))
  exact (card_le_card hsub).trans card_le_two

/-- Exact loss of `Y`: `w ∈ Yset J u v` leaves exactly when its open pair is chosen or closed. -/
theorem sum_Yset_lost {J : Finset (Sym2 (Fin N))} (hJ : TF J) {u v : Fin N}
    (_huv : Op J u v) :
    ∑ e ∈ openSet J, (Yset J u v \ Yset (insert e J) u v).card
      = ∑ w ∈ Yset J u v, (1 + Ys J (partner J u v w)) := by
  classical
  have h1 : ∀ e, Yset J u v \ Yset (insert e J) u v
      = (Yset J u v).filter (fun w => partner J u v w ∉ openSet (insert e J)) := by
    intro e
    ext w
    rw [mem_sdiff, mem_filter]
    constructor
    · rintro ⟨hw, hnw⟩
      exact ⟨hw, fun h => hnw ((mem_Yset_insert_iff hw).mpr h)⟩
    · rintro ⟨hw, hnw⟩
      exact ⟨hw, fun h => hnw ((mem_Yset_insert_iff hw).mp h)⟩
  calc ∑ e ∈ openSet J, (Yset J u v \ Yset (insert e J) u v).card
      = ∑ e ∈ openSet J,
          ((Yset J u v).filter (fun w => partner J u v w ∉ openSet (insert e J))).card :=
        sum_congr rfl fun e _ => by rw [h1 e]
    _ = ∑ w ∈ Yset J u v,
          ((openSet J).filter (fun e => partner J u v w ∉ openSet (insert e J))).card :=
        sum_card_filter_comm (openSet J) (Yset J u v)
          (fun e w => partner J u v w ∉ openSet (insert e J))
    _ = ∑ w ∈ Yset J u v, (1 + Ys J (partner J u v w)) :=
        sum_congr rfl fun w hw => card_filter_killers hJ (partner_mem_openSet_aux hw)

theorem Yset_lost_card_le {J : Finset (Sym2 (Fin N))} (_hJ : TF J) {a b : Fin N}
    (hab : Op J a b) {u v : Fin N} (huv : Op J u v) (hne : s(a, b) ≠ s(u, v)) {Z : ℕ}
    (hZ : ∀ x y : Fin N, x ≠ y → (cod J x y).card ≤ Z) :
    (Yset J u v \ Yset (insert s(a, b) J) u v).card ≤ 2 + Z := by
  classical
  have hbound : ∀ S : Finset (Fin N), S.card ≤ Z →
      Yset J u v \ Yset (insert s(a, b) J) u v ⊆ insert a (insert b S) →
      (Yset J u v \ Yset (insert s(a, b) J) u v).card ≤ 2 + Z := by
    intro S hS hsub
    have h1 := card_le_card hsub
    have h2 := card_insert_le a (insert b S)
    have h3 := card_insert_le b S
    omega
  have hne1 : ¬ (a = u ∧ b = v) := fun h => hne (by rw [h.1, h.2])
  have hne2 : ¬ (a = v ∧ b = u) := fun h => hne (by rw [h.1, h.2]; exact Sym2.eq_swap)
  have hA : ∀ w : Fin N, w = a → ∀ S : Finset (Fin N), w ∈ insert a (insert b S) :=
    fun w h S => mem_insert.mpr (Or.inl h)
  have hB : ∀ w : Fin N, w = b → ∀ S : Finset (Fin N), w ∈ insert a (insert b S) :=
    fun w h S => mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h)))
  have hS : ∀ (w : Fin N) (S : Finset (Fin N)), w ∈ S → w ∈ insert a (insert b S) :=
    fun w S h => mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr h)))
  by_cases c1 : v = a
  · refine hbound (cod J u b) (hZ u b ?_) ?_
    · intro hub
      exact hne2 ⟨c1.symm, hub.symm⟩
    · intro w hw
      rcases Yset_lost_cases hw with h | h | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩
      · exact hA w h _
      · exact hB w h _
      · exact hS w _ hc
      · exact absurd (c1.symm.trans h) hab.1
      · exact absurd (h.trans c1.symm) huv.1
      · exact absurd ⟨c1.symm, h.symm⟩ hne2
  · by_cases c2 : v = b
    · refine hbound (cod J u a) (hZ u a ?_) ?_
      · intro hua
        exact hne1 ⟨hua.symm, c2.symm⟩
      · intro w hw
        rcases Yset_lost_cases hw with h | h | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩
        · exact hA w h _
        · exact hB w h _
        · exact absurd h c1
        · exact hS w _ hc
        · exact absurd ⟨h.symm, c2.symm⟩ hne1
        · exact absurd (h.trans c2.symm) huv.1
    · by_cases c3 : u = a
      · refine hbound (cod J v b) (hZ v b c2) ?_
        intro w hw
        rcases Yset_lost_cases hw with h | h | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩
        · exact hA w h _
        · exact hB w h _
        · exact absurd h c1
        · exact absurd h c2
        · exact hS w _ hc
        · exact absurd (c3.symm.trans h) hab.1
      · by_cases c4 : u = b
        · refine hbound (cod J v a) (hZ v a c1) ?_
          intro w hw
          rcases Yset_lost_cases hw with h | h | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩
          · exact hA w h _
          · exact hB w h _
          · exact absurd h c1
          · exact absurd h c2
          · exact absurd h c3
          · exact hS w _ hc
        · refine hbound ∅ (by simp) ?_
          intro w hw
          rcases Yset_lost_cases hw with h | h | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩
          · exact hA w h _
          · exact hB w h _
          · exact absurd h c1
          · exact absurd h c2
          · exact absurd h c3
          · exact absurd h c4

/-- The open pair at `w ∈ Yset J u v` is open. -/
theorem partner_mem_openSet {J : Finset (Sym2 (Fin N))} {u v w : Fin N}
    (hw : w ∈ Yset J u v) : partner J u v w ∈ openSet J := by
  exact partner_mem_openSet_aux hw

/- ## Degrees and codegrees -/

theorem card_nb_insert_le (J : Finset (Sym2 (Fin N))) (e : Sym2 (Fin N)) (u : Fin N) :
    (nb (insert e J) u).card ≤ (nb J u).card + 1 := by
  classical
  by_cases h : ∃ w0, s(u, w0) = e
  · obtain ⟨w0, rfl⟩ := h
    have hsub : nb (insert s(u, w0) J) u ⊆ insert w0 (nb J u) := by
      intro w hw
      rw [mem_insert, mem_nb]
      rcases mem_insert.mp (mem_nb.mp hw) with hw' | hw'
      · left
        rcases Sym2.eq_iff.mp hw' with ⟨-, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      · exact Or.inr hw'
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · have hsub : nb (insert e J) u ⊆ nb J u := by
      intro w hw
      rw [mem_nb]
      rcases mem_insert.mp (mem_nb.mp hw) with hw' | hw'
      · exact absurd ⟨w, hw'⟩ h
      · exact hw'
    exact (card_le_card hsub).trans (Nat.le_succ _)

open Classical in
theorem card_filter_nb_ne_le (J : Finset (Sym2 (Fin N))) (u : Fin N) :
    ((openSet J).filter fun e => (nb (insert e J) u).card ≠ (nb J u).card).card ≤ N := by
  have hsub : ((openSet J).filter fun e => (nb (insert e J) u).card ≠ (nb J u).card) ⊆
      (univ : Finset (Fin N)).image (fun w => s(u, w)) := by
    intro e he
    by_contra hcon
    apply (mem_filter.mp he).2
    congr 1
    ext w
    simp only [mem_nb, mem_insert]
    constructor
    · rintro (h | h)
      · exact absurd (mem_image.mpr ⟨w, mem_univ _, h⟩) hcon
      · exact h
    · exact fun h => Or.inr h
  calc ((openSet J).filter fun e => (nb (insert e J) u).card ≠ (nb J u).card).card
      ≤ ((univ : Finset (Fin N)).image (fun w => s(u, w))).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin N)).card := card_image_le
    _ = N := by rw [card_univ, Fintype.card_fin]

theorem card_cod_insert_le {J : Finset (Sym2 (Fin N))} (hJ : TF J) {e : Sym2 (Fin N)}
    (_he : e ∈ openSet J) {u v : Fin N} (huv : u ≠ v) :
    (cod (insert e J) u v).card ≤ (cod J u v).card + 1 := by
  classical
  have hloop := tf_not_loop hJ
  have hnew : ∀ w ∈ cod (insert e J) u v \ cod J u v,
      (s(u, w) = e ∧ s(v, w) ∈ J) ∨ (s(u, w) ∈ J ∧ s(v, w) = e) := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := mem_sdiff.mp hw
    obtain ⟨h1, h2⟩ := mem_cod.mp hw1
    rcases mem_insert.mp h1 with h1 | h1 <;> rcases mem_insert.mp h2 with h2 | h2
    · exfalso
      rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨h, -⟩ | ⟨h, h'⟩
      · exact huv h
      · exact huv (h.trans h')
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (mem_cod.mpr ⟨h1, h2⟩) hw2
  have hone : (cod (insert e J) u v \ cod J u v).card ≤ 1 := by
    rw [card_le_one]
    intro w1 hw1 w2 hw2
    rcases hnew w1 hw1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases hnew w2 hw2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · rcases Sym2.eq_iff.mp (a1.trans a2.symm) with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h
      · exact h'.trans h
    · exfalso
      rcases Sym2.eq_iff.mp (a1.trans b2.symm) with ⟨h, -⟩ | ⟨-, h⟩
      · exact huv h
      · rw [h] at b1
        exact hloop _ b1
    · exfalso
      rcases Sym2.eq_iff.mp (b1.trans a2.symm) with ⟨h, -⟩ | ⟨-, h⟩
      · exact huv h.symm
      · rw [h] at a1
        exact hloop _ a1
    · rcases Sym2.eq_iff.mp (b1.trans b2.symm) with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h
      · exact h'.trans h
  have h3 := card_le_card_sdiff_add_card (s := cod (insert e J) u v) (t := cod J u v)
  omega

open Classical in
theorem card_filter_cod_ne_le {J : Finset (Sym2 (Fin N))} (_hJ : TF J) {u v : Fin N}
    (huv : u ≠ v) :
    ((openSet J).filter fun e => (cod (insert e J) u v).card ≠ (cod J u v).card).card
      ≤ (nb J u).card + (nb J v).card := by
  have hsub : ((openSet J).filter fun e => (cod (insert e J) u v).card ≠ (cod J u v).card) ⊆
      (nb J u).image (fun w => s(v, w)) ∪ (nb J v).image (fun w => s(u, w)) := by
    intro e he
    by_contra hcon
    apply (mem_filter.mp he).2
    congr 1
    ext w
    simp only [mem_cod, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exfalso
        rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨h, -⟩ | ⟨h, h'⟩
        · exact huv h
        · exact huv (h.trans h')
      · exfalso
        exact hcon (mem_union_right _ (mem_image.mpr ⟨w, mem_nb.mpr h2, h1⟩))
      · exfalso
        exact hcon (mem_union_left _ (mem_image.mpr ⟨w, mem_nb.mpr h1, h2⟩))
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, Or.inr h2⟩
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

/- ## A fixed set `W` of pairs -/

/-- Exact loss of open pairs of `W`. -/
theorem sum_W_lost {J : Finset (Sym2 (Fin N))} (hJ : TF J) (W : Finset (Sym2 (Fin N))) :
    ∑ e ∈ openSet J, ((W ∩ openSet J) \ (W ∩ openSet (insert e J))).card
      = ∑ f ∈ W ∩ openSet J, (1 + Ys J f) := by
  classical
  have h1 : ∀ e, (W ∩ openSet J) \ (W ∩ openSet (insert e J))
      = (W ∩ openSet J).filter (fun f => f ∉ openSet (insert e J)) := by
    intro e
    ext f
    simp only [mem_sdiff, mem_inter, mem_filter]
    tauto
  calc ∑ e ∈ openSet J, ((W ∩ openSet J) \ (W ∩ openSet (insert e J))).card
      = ∑ e ∈ openSet J, ((W ∩ openSet J).filter (fun f => f ∉ openSet (insert e J))).card :=
        sum_congr rfl fun e _ => by rw [h1 e]
    _ = ∑ f ∈ W ∩ openSet J, ((openSet J).filter (fun e => f ∉ openSet (insert e J))).card :=
        sum_card_filter_comm (openSet J) (W ∩ openSet J)
          (fun e f => f ∉ openSet (insert e J))
    _ = ∑ f ∈ W ∩ openSet J, (1 + Ys J f) :=
        sum_congr rfl fun f hf => card_filter_killers hJ (mem_inter.mp hf).2

theorem W_lost_card_le_Ys {J : Finset (Sym2 (Fin N))} (hJ : TF J) {a b : Fin N}
    (hab : Op J a b) (W : Finset (Sym2 (Fin N))) :
    ((W ∩ openSet J) \ (W ∩ openSet (insert s(a, b) J))).card ≤ 1 + (Yset J a b).card := by
  classical
  rw [← card_openSet_sdiff_insert hJ hab]
  apply card_le_card
  intro f hf
  simp only [mem_sdiff, mem_inter] at hf ⊢
  exact ⟨hf.1.2, fun h => hf.2 ⟨hf.1.1, h⟩⟩

open Classical in
theorem W_lost_card_le {J : Finset (Sym2 (Fin N))} (_hJ : TF J) {a b : Fin N}
    (hab : Op J a b) (W : Finset (Sym2 (Fin N))) :
    ((W ∩ openSet J) \ (W ∩ openSet (insert s(a, b) J))).card
      ≤ (if s(a, b) ∈ W then 1 else 0)
        + (univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).card
        + (univ.filter fun x : Fin N => s(b, x) ∈ W ∧ s(x, a) ∈ J).card := by
  have hsub : (W ∩ openSet J) \ (W ∩ openSet (insert s(a, b) J)) ⊆
      ((if s(a, b) ∈ W then ({s(a, b)} : Finset (Sym2 (Fin N))) else ∅) ∪
        (univ.filter fun x : Fin N => s(a, x) ∈ W ∧ s(x, b) ∈ J).image (fun x => s(a, x))) ∪
        (univ.filter fun x : Fin N => s(b, x) ∈ W ∧ s(x, a) ∈ J).image (fun x => s(b, x)) := by
    intro f hf
    simp only [mem_sdiff, mem_inter] at hf
    obtain ⟨⟨hfW, hfO⟩, hfn⟩ := hf
    have hfn' : f ∉ openSet (insert s(a, b) J) := fun h => hfn ⟨hfW, h⟩
    rcases (not_mem_openSet_insert_iff hab hfO).mp hfn' with rfl | ⟨z, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · apply mem_union_left
      apply mem_union_left
      rw [ite_eq_left hfW]
      exact mem_singleton_self _
    · apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hfW, sym2_mem_swap h2⟩, rfl⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hfW, sym2_mem_swap h2⟩, rfl⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine add_le_add ((card_union_le _ _).trans (add_le_add ?_ card_image_le)) card_image_le
  split_ifs <;> simp

theorem openSet_insert_subset {J : Finset (Sym2 (Fin N))} (e : Sym2 (Fin N)) :
    openSet (insert e J) ⊆ openSet J := by
  exact openSet_insert_subset_aux J e

end TFP
end Erdos1182

end
