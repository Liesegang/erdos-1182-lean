/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Summary

/-!
# The triangle-free process: states, open pairs, the mass recursion, the master lemma

Histories are lists of pairs (newest first); the state is the set of chosen pairs.
`massFrom r F s` is the expected value of `F` after `r` further uniformly random open choices.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

/-- The pair `uv` is open in the state `J`: distinct, not chosen, no common neighbour. -/
def Op (J : Finset (Sym2 (Fin N))) (u v : Fin N) : Prop :=
  u ≠ v ∧ s(u, v) ∉ J ∧ ∀ w, ¬ (s(u, w) ∈ J ∧ s(v, w) ∈ J)

theorem Op.symm {J : Finset (Sym2 (Fin N))} {u v : Fin N} (h : Op J u v) : Op J v u :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1, fun w hw => h.2.2 w ⟨hw.2, hw.1⟩⟩

theorem op_comm {J : Finset (Sym2 (Fin N))} {u v : Fin N} : Op J u v ↔ Op J v u :=
  ⟨Op.symm, Op.symm⟩

open Classical in
/-- The set of open pairs. -/
noncomputable def openSet (J : Finset (Sym2 (Fin N))) : Finset (Sym2 (Fin N)) :=
  univ.filter fun e => ∃ u v, e = s(u, v) ∧ Op J u v

theorem mk_mem_openSet {J : Finset (Sym2 (Fin N))} {u v : Fin N} :
    s(u, v) ∈ openSet J ↔ Op J u v := by
  classical
  simp only [openSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u', v', heq, hop⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hop
    · exact hop.symm
  · intro h
    exact ⟨u, v, rfl, h⟩

theorem exists_of_mem_openSet {J : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)}
    (he : e ∈ openSet J) : ∃ u v, e = s(u, v) ∧ Op J u v := by
  classical
  simpa [openSet] using he

/-- Expected value of `F` after `r` more steps of the process, started from the history `s`. -/
noncomputable def massFrom :
    ℕ → (List (Sym2 (Fin N)) → ℝ) → List (Sym2 (Fin N)) → ℝ
  | 0, F, s => F s
  | r + 1, F, s =>
    (∑ e ∈ openSet s.toFinset, massFrom r F (e :: s)) / (openSet s.toFinset).card

theorem massFrom_zero (F : List (Sym2 (Fin N)) → ℝ) (s : List (Sym2 (Fin N))) :
    massFrom 0 F s = F s := rfl

theorem massFrom_succ (r : ℕ) (F : List (Sym2 (Fin N)) → ℝ) (s : List (Sym2 (Fin N))) :
    massFrom (r + 1) F s =
      (∑ e ∈ openSet s.toFinset, massFrom r F (e :: s)) / (openSet s.toFinset).card := rfl

theorem massFrom_nonneg {F : List (Sym2 (Fin N)) → ℝ} (hF : ∀ t, 0 ≤ F t) :
    ∀ (r : ℕ) (s : List (Sym2 (Fin N))), 0 ≤ massFrom r F s := by
  intro r
  induction r with
  | zero => intro s; exact hF s
  | succ r ih =>
    intro s
    rw [massFrom_succ]
    exact div_nonneg (sum_nonneg fun e _ => ih (e :: s)) (Nat.cast_nonneg _)

theorem massFrom_mono {F F' : List (Sym2 (Fin N)) → ℝ} (h : ∀ t, F t ≤ F' t) :
    ∀ (r : ℕ) (s : List (Sym2 (Fin N))), massFrom r F s ≤ massFrom r F' s := by
  intro r
  induction r with
  | zero => intro s; exact h s
  | succ r ih =>
    intro s
    rw [massFrom_succ, massFrom_succ]
    exact div_le_div_of_nonneg_right (sum_le_sum fun e _ => ih (e :: s)) (Nat.cast_nonneg _)

theorem massFrom_sub (F F' : List (Sym2 (Fin N)) → ℝ) :
    ∀ (r : ℕ) (s : List (Sym2 (Fin N))),
      massFrom r (fun t => F t - F' t) s = massFrom r F s - massFrom r F' s := by
  intro r
  induction r with
  | zero => intro s; rfl
  | succ r ih =>
    intro s
    rw [massFrom_succ, massFrom_succ, massFrom_succ, ← sub_div, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun e _ => ih (e :: s)

theorem massFrom_sum {ι : Type*} (T : Finset ι) (F : ι → List (Sym2 (Fin N)) → ℝ) :
    ∀ (r : ℕ) (s : List (Sym2 (Fin N))),
      massFrom r (fun t => ∑ c ∈ T, F c t) s = ∑ c ∈ T, massFrom r (F c) s := by
  intro r
  induction r with
  | zero => intro s; rfl
  | succ r ih =>
    intro s
    simp only [massFrom_succ]
    rw [← sum_div, sum_comm]
    congr 1
    exact sum_congr rfl fun e _ => ih (e :: s)

/-- If the mass of a nonnegative `F` is positive, some history of the right length has
`F > 0`. -/
theorem exists_of_massFrom_pos {F : List (Sym2 (Fin N)) → ℝ} :
    ∀ (r : ℕ) (s : List (Sym2 (Fin N))), 0 < massFrom r F s →
      ∃ t, t.length = s.length + r ∧ 0 < F t := by
  intro r
  induction r with
  | zero => intro s h; exact ⟨s, rfl, h⟩
  | succ r ih =>
    intro s h
    rw [massFrom_succ] at h
    have hsum : 0 < ∑ e ∈ openSet s.toFinset, massFrom r F (e :: s) := by
      by_contra hcon
      push Not at hcon
      exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hcon (Nat.cast_nonneg _)))
    obtain ⟨e, -, he⟩ := exists_lt_of_sum_lt (s := openSet s.toFinset)
      (f := fun _ => (0 : ℝ)) (g := fun e => massFrom r F (e :: s)) (by simpa using hsum)
    obtain ⟨t, ht, hFt⟩ := ih (e :: s) he
    exact ⟨t, by rw [ht, List.length_cons]; omega, hFt⟩

open Classical in
/-- Indicator of a proposition, as a real number. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_of {P : Prop} (h : P) : ind P = 1 := by
  classical
  simp [ind, h]

theorem ind_of_not {P : Prop} (h : ¬ P) : ind P = 0 := by
  classical
  simp [ind, h]

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P
  · rw [ind_of h]; norm_num
  · rw [ind_of_not h]

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P
  · rw [ind_of h]
  · rw [ind_of_not h]; norm_num

/-- All earlier histories (suffixes) satisfy `G`. -/
def GoodAll (G : List (Sym2 (Fin N)) → Prop) (s : List (Sym2 (Fin N))) : Prop :=
  ∀ t, t <:+ s → G t

theorem goodAll_cons {G : List (Sym2 (Fin N)) → Prop} {e : Sym2 (Fin N)}
    {s : List (Sym2 (Fin N))} : GoodAll G (e :: s) ↔ G (e :: s) ∧ GoodAll G s := by
  constructor
  · intro h
    exact ⟨h _ List.suffix_rfl, fun t ht => h t (ht.trans (List.suffix_cons e s))⟩
  · rintro ⟨h1, h2⟩ t ht
    rcases List.suffix_cons_iff.mp ht with rfl | ht
    · exact h1
    · exact h2 t ht

theorem GoodAll.self {G : List (Sym2 (Fin N)) → Prop} {s : List (Sym2 (Fin N))}
    (h : GoodAll G s) : G s := h s List.suffix_rfl

/-- **Master lemma (first-failure union bound).** Let `Ψ c` be nonnegative functions that are
supermartingales along good histories and that are at least `Λ c` whenever the cause `c` makes a
history bad for the first time. Then the mass of histories that stay good for `I` steps is at
least `1 - ∑ c, Ψ c s / Λ c`. -/
theorem massFrom_goodAll_ge {ι : Type*} [Fintype ι] (G : List (Sym2 (Fin N)) → Prop) (I : ℕ)
    (Ψ : ι → List (Sym2 (Fin N)) → ℝ) (Λ : ι → ℝ)
    (hΨ0 : ∀ c s, 0 ≤ Ψ c s) (hΛ : ∀ c, 0 < Λ c)
    (hQ : ∀ s, GoodAll G s → s.length < I → (openSet s.toFinset).Nonempty)
    (hsuper : ∀ c s, GoodAll G s → s.length < I →
      ∑ e ∈ openSet s.toFinset, Ψ c (e :: s) ≤ (openSet s.toFinset).card * Ψ c s)
    (hbad : ∀ s e, GoodAll G s → s.length < I → e ∈ openSet s.toFinset → ¬ G (e :: s) →
      ∃ c, Λ c ≤ Ψ c (e :: s)) :
    ∀ (r : ℕ) (s : List (Sym2 (Fin N))), GoodAll G s → s.length + r = I →
      1 - ∑ c, Ψ c s / Λ c ≤ massFrom r (fun t => ind (GoodAll G t)) s := by
  have hF0 : ∀ t : List (Sym2 (Fin N)), (0 : ℝ) ≤ ind (GoodAll G t) := fun t => ind_nonneg _
  have hterm : ∀ c s, 0 ≤ Ψ c s / Λ c := fun c s => div_nonneg (hΨ0 c s) (hΛ c).le
  intro r
  induction r with
  | zero =>
    intro s hs _
    rw [massFrom_zero, ind_of hs]
    have h0 : 0 ≤ ∑ c, Ψ c s / Λ c := sum_nonneg fun c _ => hterm c s
    linarith
  | succ r ih =>
    intro s hs hlen
    have hlt : s.length < I := by omega
    have hne := hQ s hs hlt
    have hQpos : (0 : ℝ) < (openSet s.toFinset).card := by exact_mod_cast card_pos.mpr hne
    have hstep : ∀ e ∈ openSet s.toFinset,
        1 - ∑ c, Ψ c (e :: s) / Λ c
          ≤ massFrom r (fun t => ind (GoodAll G t)) (e :: s) := by
      intro e he
      by_cases hG : G (e :: s)
      · exact ih (e :: s) (goodAll_cons.mpr ⟨hG, hs⟩) (by rw [List.length_cons]; omega)
      · obtain ⟨c₀, hc₀⟩ := hbad s e hs hlt he hG
        have h1 : 1 ≤ Ψ c₀ (e :: s) / Λ c₀ := by
          rw [le_div_iff₀ (hΛ c₀), one_mul]
          exact hc₀
        have h2 : Ψ c₀ (e :: s) / Λ c₀ ≤ ∑ c, Ψ c (e :: s) / Λ c :=
          single_le_sum (f := fun c => Ψ c (e :: s) / Λ c) (fun c _ => hterm c (e :: s))
            (mem_univ c₀)
        have h3 := massFrom_nonneg hF0 r (e :: s)
        linarith
    rw [massFrom_succ, le_div_iff₀ hQpos]
    calc (1 - ∑ c, Ψ c s / Λ c) * (openSet s.toFinset).card
        = (openSet s.toFinset).card - ∑ c, ((openSet s.toFinset).card * Ψ c s) / Λ c := by
          rw [sub_mul, one_mul, sum_mul]
          refine congrArg _ (sum_congr rfl fun c _ => ?_)
          ring
      _ ≤ (openSet s.toFinset).card - ∑ c, (∑ e ∈ openSet s.toFinset, Ψ c (e :: s)) / Λ c := by
          apply sub_le_sub_left
          exact sum_le_sum fun c _ =>
            div_le_div_of_nonneg_right (hsuper c s hs hlt) (hΛ c).le
      _ = ∑ e ∈ openSet s.toFinset, (1 - ∑ c, Ψ c (e :: s) / Λ c) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
          refine congrArg _ (sum_congr rfl fun c _ => ?_)
          exact sum_div _ _ _
      _ ≤ ∑ e ∈ openSet s.toFinset,
            massFrom r (fun t => ind (GoodAll G t)) (e :: s) := sum_le_sum hstep

end TFP
end Erdos1182

end
