/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Summary

/-!
# The blow-up of the 5-cycle

The blow-up of `C_5` on `Fin N` is triangle-free, and its complement does not contain a graph on
`n` vertices (`N = 2n - 1`) in which any two disjoint sets of about `n / 15` vertices are joined.
-/

@[expose] public section

namespace Erdos1182

/-- The blow-up of the 5-cycle on `Fin N`: `x` and `y` are adjacent iff their residues modulo `5`
are consecutive. -/
def c5Blowup (N : ℕ) : SimpleGraph (Fin N) where
  Adj x y := (x.val + 1) % 5 = y.val % 5 ∨ (y.val + 1) % 5 = x.val % 5
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by omega⟩

theorem c5Blowup_adj {N : ℕ} {x y : Fin N} :
    (c5Blowup N).Adj x y ↔ (x.val + 1) % 5 = y.val % 5 ∨ (y.val + 1) % 5 = x.val % 5 := Iff.rfl

/-- The blow-up of the 5-cycle has no triangle. -/
theorem c5Blowup_cliqueFree (N : ℕ) : (c5Blowup N).CliqueFree 3 := by
  refine cliqueFree3_of_forall fun a b c hab hac hbc => ?_
  rw [c5Blowup_adj] at hab hac hbc
  omega

namespace C5Aux

/-- The vertices that `φ` sends to the residue class `r` modulo `5`. -/
def fiber {n N : ℕ} (φ : Fin n → Fin N) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => (φ v).val % 5 = r

theorem mem_fiber {n N : ℕ} {φ : Fin n → Fin N} {r : ℕ} {v : Fin n} :
    v ∈ fiber φ r ↔ (φ v).val % 5 = r := by
  simp [fiber]

/-- The five residue classes partition the vertices. -/
theorem sum_card_fiber {n N : ℕ} (φ : Fin n → Fin N) :
    (fiber φ 0).card + (fiber φ 1).card + (fiber φ 2).card + (fiber φ 3).card +
      (fiber φ 4).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin n => (φ v).val % 5)
    (s := Finset.univ) (t := Finset.range 5)
    (fun v _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))))
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  exact h.symm

/-- A residue class of an injection into `Fin N` has at most `(N + 4) / 5` elements. -/
theorem card_fiber_le {n N : ℕ} (φ : Fin n → Fin N) (hφ : Function.Injective φ) (r : ℕ) :
    5 * (fiber φ r).card ≤ N + 4 := by
  have h : (fiber φ r).card ≤ (Finset.range ((N + 4) / 5)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (φ v).val / 5) ?_ ?_
    · intro v _
      have hv := (φ v).isLt
      show (φ v).val / 5 ∈ Finset.range ((N + 4) / 5)
      rw [Finset.mem_range]
      omega
    · intro v hv w hw hvw
      have hv' : (φ v).val % 5 = r := mem_fiber.mp (Finset.mem_coe.mp hv)
      have hw' : (φ w).val % 5 = r := mem_fiber.mp (Finset.mem_coe.mp hw)
      have hvw' : (φ v).val / 5 = (φ w).val / 5 := hvw
      exact hφ (Fin.ext (by omega))
  rw [Finset.card_range] at h
  omega

/-- Two large residue classes with consecutive residues contain an edge of `G` that `φ` sends to
an edge of the blow-up of the 5-cycle. -/
theorem exists_adj_of_fibers {n N s : ℕ} {G : SimpleGraph (Fin n)}
    (hP : ∀ A B : Finset (Fin n), Disjoint A B → s ≤ A.card → s ≤ B.card →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (φ : Fin n → Fin N) {r t : ℕ} (hrt : (r + 1) % 5 = t % 5)
    (hr : s ≤ (fiber φ r).card) (ht : s ≤ (fiber φ t).card) :
    ∃ a b, G.Adj a b ∧ (c5Blowup N).Adj (φ a) (φ b) := by
  have hdisj : Disjoint (fiber φ r) (fiber φ t) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [mem_fiber] at hv hv'
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := hP _ _ hdisj hr ht
  rw [mem_fiber] at ha hb
  refine ⟨a, b, hab, c5Blowup_adj.mpr (Or.inl ?_)⟩
  omega

end C5Aux

/-- **The blow-up of the 5-cycle blocks expanding graphs.** Let `G` be a graph on `n` vertices in
which any two disjoint sets of at least `s` vertices are joined by an edge, with `1 ≤ s` and
`15 s < n + 9`. Then every injection of the vertices of `G` into `Fin (2n - 1)` sends some edge of
`G` to an edge of the blow-up of the 5-cycle. -/
theorem c5Blowup_blocks {n s : ℕ} (hs : 1 ≤ s) (hn : 15 * s < n + 9) (G : SimpleGraph (Fin n))
    (hP : ∀ A B : Finset (Fin n), Disjoint A B → s ≤ A.card → s ≤ B.card →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (φ : Fin n → Fin (2 * n - 1)) (hφ : Function.Injective φ) :
    ∃ a b, G.Adj a b ∧ (c5Blowup (2 * n - 1)).Adj (φ a) (φ b) := by
  by_contra hcon
  have key : ∀ r t : ℕ, (r + 1) % 5 = t % 5 →
      (C5Aux.fiber φ r).card < s ∨ (C5Aux.fiber φ t).card < s := by
    intro r t hrt
    by_contra h
    push Not at h
    exact hcon (C5Aux.exists_adj_of_fibers hP φ hrt h.1 h.2)
  have h01 := key 0 1 (by decide)
  have h12 := key 1 2 (by decide)
  have h23 := key 2 3 (by decide)
  have h34 := key 3 4 (by decide)
  have h40 := key 4 0 (by decide)
  have hsum := C5Aux.sum_card_fiber φ
  have hb0 := C5Aux.card_fiber_le φ hφ 0
  have hb1 := C5Aux.card_fiber_le φ hφ 1
  have hb2 := C5Aux.card_fiber_le φ hφ 2
  have hb3 := C5Aux.card_fiber_le φ hφ 3
  have hb4 := C5Aux.card_fiber_le φ hφ 4
  omega

end Erdos1182

end
