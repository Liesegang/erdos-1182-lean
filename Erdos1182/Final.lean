/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Blocker
public import Erdos1182.NumGlobalProof
public import Erdos1182.NumEdgeProof

/-!
# Erdős Problem 1182, part (i): the order of magnitude of `f`
-/

@[expose] public section

namespace Erdos1182

open TFP in
/-- For every large `N`, every not too dense graph with few vertices and many edges is blocked by
a triangle-free graph on `N` vertices (a history of the triangle-free process). -/
theorem blockerStatement : BlockerStatement := by
  obtain ⟨A, hA, hE⟩ := numEdge_eventually
  refine ⟨A, hA, ?_⟩
  filter_upwards [numGlobal_eventually, hE] with N hG hE'
  exact blockerAt_of_num hG hE'

/-- The upper bound `f(n) = O(n^{3/2} √(log n))`. -/
theorem f_isBigO_upper :
    (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
  f_isBigO_of_blocker blockerStatement

/-- **Erdős Problem 1182, part (i).** The largest number `f(n)` of edges of a connected graph `G`
on `n` vertices with `R(K_3, G) = 2n - 1` has order of magnitude `n^{3/2} √(log n)`. -/
theorem erdos_1182_i :
    (fun n : ℕ => (f n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
  f_isTheta_of_blocker blockerStatement

/-- The upper bound in explicit form: `f(n) ≤ B n^{3/2} √(log n)` for all large `n`. -/
theorem f_upper_sharp :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (f n : ℝ) ≤ B * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) := by
  obtain ⟨C, hC⟩ := f_isBigO_upper.bound
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [hC] with n hn
  have h0 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h0] at hn
  calc (f n : ℝ) ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)) := hn
    _ ≤ max C 1 * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ = max C 1 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) := by ring

/-- **Kim's theorem** `R(3, k) > c k² / log k` for all large `k`, as a corollary of the upper
bound for `f` (see `kim_of_f_upper`). -/
theorem ramsey3_lower_kim :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop, ¬ Ramsey3 ⌈c * (k : ℝ) ^ 2 / Real.log k⌉₊ k :=
  kim_of_f_upper f_upper_sharp

end Erdos1182

end
