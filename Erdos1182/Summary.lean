/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Upper

/-!
# Erdős Problem 1182, part (i): what is proved here

This part contains the bounds that follow from the literature; the sharp upper bound, and with it
part (i), is proved in the later parts of the file (`erdos_1182_i` in `FinalPart`).

* `f_bounds`: `A n^{3/2} √(log n) < f(n) < B n^{3/2} log n` for all large `n`
  (lower bound: [BEFRS80, Theorem 2]; upper bound: Sudakov 2007, Theorem 1.1 with `s = 3`).
* `ramsey_ge`: the Chvátal–Harary bound `R(K_3, G) ≥ 2n - 1` for connected `G`
  (this is `erdos_1182.variants.ramsey_ge` of Formal Conjectures).
* `f_isTheta_of_sudakovConjecture`: **conditional** on Sudakov's conjecture
  `R(K_3, G) ≥ c m^{2/3} / (log m)^{1/3}`, one gets `f(n) = Θ(n^{3/2} √(log n))`.
* `not_ramsey3_of_f_lt` (in the lower-bound part): any upper bound for `f` gives a lower bound
  for the Ramsey numbers `R(3, k)`; the upper bound `f(n) ≪ n^{3/2} √(log n)` contains Kim's
  theorem `R(3,k) ≫ k² / log k` (`kim_of_f_upper`, `ramsey3_lower_kim`).
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos1182

/-- `x^{3/2} = x √x` for `x > 0`. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `(x^{2/3})³ = x²` for `x ≥ 0`. -/
theorem rpow_two_thirds_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  have h : (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, h, Real.rpow_natCast]

/-- `(x^{1/3})³ = x` for `x ≥ 0`. -/
theorem rpow_one_third_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  have h : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, h, Real.rpow_one]

/-- The set defining `R(K_3, G)` is nonempty (Ramsey's theorem, here from the Shearer-type
bound with `N = 4 max(n,2)²`). -/
theorem ramseySet_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) : (RamseySet G).Nonempty := by
  obtain ⟨k, hk⟩ : ∃ k, k = max n 2 := ⟨_, rfl⟩
  have hk2 : 2 ≤ k := by rw [hk]; exact le_max_right _ _
  have hkn : n ≤ k := by rw [hk]; exact le_max_left _ _
  have hlog : 1 ≤ Nat.log 2 k := Nat.log_pos (by norm_num) hk2
  have hR : Ramsey3 (4 * k ^ 2) k :=
    ramsey3_of_log (by omega) (Nat.le_mul_of_pos_right _ hlog)
  refine ⟨4 * k ^ 2, ?_⟩
  rw [mem_ramseySet_iff]
  intro C hC
  obtain ⟨I, hIk, hI⟩ := hR C hC
  have hcard : Fintype.card (Fin n) ≤ Fintype.card I := by
    rw [Fintype.card_fin, Fintype.card_coe, hIk]
    exact hkn
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun a => (g a : Fin (4 * k ^ 2)), fun a b h => g.injective (Subtype.ext h),
    fun a b _ => hI _ (g a).2 _ (g b).2⟩

/-- **Chvátal–Harary.** `R(K_3, G) ≥ 2n - 1` for every connected graph `G` on `n` vertices.
This is the statement `erdos_1182.variants.ramsey_ge` of Formal Conjectures. -/
theorem ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  rw [graphRamsey_eq_sInf]
  by_contra hlt
  push Not at hlt
  have hmem : sInf (RamseySet G) ∈ RamseySet G := Nat.sInf_mem (ramseySet_nonempty G)
  exact two_mul_sub_two_notMem G hG (ramseySet_mono G (by omega) hmem)

/-- **The two proved bounds.** There are constants `A, B > 0` with
`A n^{3/2} (log n)^{1/2} < f(n) < B n^{3/2} log n` for all large `n`. -/
theorem f_bounds : ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    A * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) < (f n : ℝ) ∧
      (f n : ℝ) < B * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n := by
  obtain ⟨A, hA, hA'⟩ := f_lower
  obtain ⟨B, hB, hB'⟩ := f_upper_sudakov
  exact ⟨A, hA, B, hB, hA'.and hB'⟩

/-- `n^{3/2} (log n)^{1/2} = O(f(n))`. -/
theorem isBigO_f_lower :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)) =O[atTop]
      fun n : ℕ => (f n : ℝ) := by
  obtain ⟨A, hA, hA'⟩ := f_lower
  refine IsBigO.of_bound (1 / A) ?_
  filter_upwards [hA'] with n hn
  have h0 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div,
    one_mul, le_div_iff₀ hA]
  linarith

/-- `f(n) = O(n^{3/2} log n)`. -/
theorem isBigO_f_upper :
    (fun n : ℕ => (f n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n := by
  obtain ⟨B, hB, hB'⟩ := f_upper_sudakov
  refine IsBigO.of_bound B ?_
  filter_upwards [hB', eventually_ge_atTop 1] with n hn hn1
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h0 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_nonneg hn1R)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h0]
  linarith

/-- **[BEFRS80, Theorem 2], upper bound**, in the form stated in Formal Conjectures
(`erdos_1182.variants.f_upper`): `f(n) < B n^{5/3} (log n)^{2/3}` for all large `n`.
It is weaker than `f_upper_sudakov` and is deduced from it. -/
theorem f_upper_befrs : ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (f n : ℝ) < B * (n : ℝ) ^ (5 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
  obtain ⟨B, hB, hB'⟩ := f_upper_sudakov
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [hB', eventually_ge_atTop 3] with n hn hn3
  have hnR3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    have h1 : Real.exp 1 ≤ n := le_trans Real.exp_one_lt_three.le hnR3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h1
  have hL2' : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnpos)
    rw [Real.log_sqrt hnpos.le] at h1
    rw [← Real.sqrt_eq_rpow]
    linarith
  generalize hL : Real.log (n : ℝ) = L at hn hlog1 hL2' ⊢
  have hLpos : 0 < L := by linarith
  have h16 : L ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
    calc L ^ (1 / 3 : ℝ) ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hLpos.le hL2' (by norm_num)
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnpos.le _),
            ← Real.rpow_mul hnpos.le]
          norm_num
      _ ≤ 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hnpos.le _)
          calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hsplitL : L = L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsplitn : (n : ℝ) ^ (5 / 3 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have h32 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hnpos.le _
  have h23 : 0 ≤ L ^ (2 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _
  calc (f n : ℝ) < B * (n : ℝ) ^ (3 / 2 : ℝ) * L := hn
    _ = B * (n : ℝ) ^ (3 / 2 : ℝ) * (L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) := by
        rw [← hsplitL]
    _ ≤ B * (n : ℝ) ^ (3 / 2 : ℝ) * (L ^ (2 / 3 : ℝ) * (2 * (n : ℝ) ^ (1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h16 h23) (mul_nonneg hB.le h32)
    _ = 2 * B * (n : ℝ) ^ (5 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
        rw [hsplitn]
        ring

/-- **The exponent is settled:** `f(n) = n^{3/2 + o(1)}`, that is,
`log f(n) / log n → 3/2`. (In [BEFRS80] the exponent was only known to lie in `[3/2, 5/3]`.) -/
theorem tendsto_log_f_div_log :
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) atTop (nhds (3 / 2)) := by
  obtain ⟨A, hA, hA'⟩ := f_lower
  obtain ⟨B, hB, hB'⟩ := f_upper_sudakov
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hL
  have hlow : Tendsto (fun n : ℕ => 3 / 2 + Real.log A / Real.log n) atTop (nhds (3 / 2)) := by
    have h1 := (tendsto_const_nhds (x := Real.log A)).div_atTop hL
    have h2 := (tendsto_const_nhds (x := (3 / 2 : ℝ))).add h1
    simpa using h2
  have hup : Tendsto (fun n : ℕ =>
      3 / 2 + (Real.log B / Real.log n + Real.log (Real.log n) / Real.log n))
        atTop (nhds (3 / 2)) := by
    have h1 := (tendsto_const_nhds (x := Real.log B)).div_atTop hL
    have h2 := (tendsto_const_nhds (x := (3 / 2 : ℝ))).add (h1.add hloglog)
    simpa using h2
  have hfacts : ∀ n : ℕ, 3 ≤ n → (0 : ℝ) < n ∧ 1 ≤ Real.log n := by
    intro n hn3
    have hnR3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    refine ⟨by linarith, ?_⟩
    have h1 : Real.exp 1 ≤ n := le_trans Real.exp_one_lt_three.le hnR3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h1
  have hlowf : ∀ n : ℕ, 3 ≤ n →
      A * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) < (f n : ℝ) →
        A * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (f n : ℝ) := by
    intro n hn3 hn
    obtain ⟨hnpos, hlog1⟩ := hfacts n hn3
    have hsqrtL : 1 ≤ Real.sqrt (Real.log n) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hlog1
    have hpos : 0 ≤ A * (n : ℝ) ^ (3 / 2 : ℝ) :=
      mul_nonneg hA.le (Real.rpow_nonneg hnpos.le _)
    have h1 : A * (n : ℝ) ^ (3 / 2 : ℝ) * 1 ≤ A * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
      mul_le_mul_of_nonneg_left hsqrtL hpos
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hA', eventually_ge_atTop 3] with n hn hn3
    obtain ⟨hnpos, hlog1⟩ := hfacts n hn3
    have hLpos : 0 < Real.log n := by linarith
    have hrpow : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnpos _
    have h1 : Real.log (A * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ Real.log (f n) :=
      Real.log_le_log (mul_pos hA hrpow) (hlowf n hn3 hn)
    rw [Real.log_mul hA.ne' hrpow.ne', Real.log_rpow hnpos] at h1
    rw [le_div_iff₀ hLpos]
    have h2 : (3 / 2 + Real.log A / Real.log n) * Real.log n
        = 3 / 2 * Real.log n + Real.log A := by
      field_simp
    rw [h2]
    linarith
  · filter_upwards [hB', hA', eventually_ge_atTop 3] with n hn hnA hn3
    obtain ⟨hnpos, hlog1⟩ := hfacts n hn3
    have hLpos : 0 < Real.log n := by linarith
    have hrpow : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnpos _
    have hfpos : (0 : ℝ) < f n := lt_of_lt_of_le (mul_pos hA hrpow) (hlowf n hn3 hnA)
    have h1 : Real.log (f n) ≤ Real.log (B * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n) :=
      Real.log_le_log hfpos hn.le
    rw [Real.log_mul (mul_pos hB hrpow).ne' hLpos.ne', Real.log_mul hB.ne' hrpow.ne',
      Real.log_rpow hnpos] at h1
    rw [div_le_iff₀ hLpos]
    have h2 : (3 / 2 + (Real.log B / Real.log n + Real.log (Real.log n) / Real.log n))
        * Real.log n = 3 / 2 * Real.log n + Real.log B + Real.log (Real.log n) := by
      field_simp
      ring
    rw [h2]
    linarith

/-- **Sudakov's conjecture** (Sudakov 2007, concluding remarks): there is `c > 0` such that every
graph `G` with `m` edges, `m` large, satisfies `R(K_3, G) ≥ c m^{2/3} / (log m)^{1/3}`.
A proof is claimed in the unrefereed preprint Zenodo 10.5281/zenodo.22697303 (2026); it is
**not** proved in this development. -/
def SudakovConjecture : Prop :=
  ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), m₀ ≤ G.edgeSet.ncard →
    c * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) / (Real.log G.edgeSet.ncard) ^ (1 / 3 : ℝ)
      ≤ (SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G : ℝ)

/-- Under Sudakov's conjecture, `f(n) = O(n^{3/2} (log n)^{1/2})`. -/
theorem isBigO_f_of_sudakovConjecture (h : SudakovConjecture) :
    (fun n : ℕ => (f n : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) := by
  obtain ⟨c, hc, m₀, hconj⟩ := h
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 / c ^ 2 + 4 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hK2 : 16 ≤ K ^ 2 * c ^ 3 := by
    have h1 : K * c ^ 2 = 4 + 4 * c ^ 2 := by
      rw [hK]
      field_simp
    have h2 : K ^ 2 * c ^ 4 = (4 + 4 * c ^ 2) ^ 2 := by
      rw [← h1]
      ring
    have h3 : 16 * c ≤ K ^ 2 * c ^ 4 := by
      rw [h2]
      nlinarith [sq_nonneg (c - 1), sq_nonneg (c ^ 2 - 1), sq_nonneg c]
    have h4 : K ^ 2 * c ^ 4 = (K ^ 2 * c ^ 3) * c := by ring
    rw [h4] at h3
    exact le_of_mul_le_mul_right h3 hc
  refine IsBigO.of_bound (K + 1) ?_
  filter_upwards [eventually_ge_atTop (m₀ + 3)] with n hn
  have hn3 : 3 ≤ n := by omega
  have hnR3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    have h1 : Real.exp 1 ≤ n := le_trans Real.exp_one_lt_three.le hnR3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) := ⟨_, rfl⟩
  have hsqrtn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrtL : 1 ≤ Real.sqrt (Real.log n) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hlog1
  have hXn : (n : ℝ) ≤ X := by
    rw [hX, rpow_three_halves hnpos]
    have h1 : (n : ℝ) * 1 ≤ n * Real.sqrt n := mul_le_mul_of_nonneg_left hsqrtn hnpos.le
    have h2 : (n : ℝ) * Real.sqrt n * 1 ≤ n * Real.sqrt n * Real.sqrt (Real.log n) :=
      mul_le_mul_of_nonneg_left hsqrtL (by positivity)
    linarith
  have hX0 : 0 ≤ X := by linarith
  have hX2 : X ^ 2 = (n : ℝ) ^ 3 * Real.log n := by
    rw [hX, rpow_three_halves hnpos, mul_pow, mul_pow, Real.sq_sqrt hnpos.le,
      Real.sq_sqrt (by linarith)]
    ring
  -- every connected good graph has at most `m₀ + 2 + K X` edges
  have hedges : ∀ G : SimpleGraph (Fin n), G.Connected → IsTriangleGood G →
      (G.edgeSet.ncard : ℝ) ≤ m₀ + 2 + K * X := by
    intro G hG hgood
    obtain ⟨m, hm⟩ : ∃ m, m = G.edgeSet.ncard := ⟨_, rfl⟩
    rw [← hm]
    rcases Nat.lt_or_ge m (m₀ + 2) with hsmall | hbig
    · have h1 : (m : ℝ) ≤ m₀ + 2 := by exact_mod_cast hsmall.le
      have h2 : 0 ≤ K * X := mul_nonneg hK0.le hX0
      linarith
    · have hm2 : (2 : ℝ) ≤ m := by
        have h1 : 2 ≤ m := by omega
        exact_mod_cast h1
      have hmpos : (0 : ℝ) < m := by linarith
      have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
      have hconj' := hconj n G (by omega)
      rw [← hm] at hconj'
      unfold IsTriangleGood at hgood
      rw [hgood] at hconj'
      -- `c m^{2/3} ≤ 2n (log m)^{1/3}`
      have hb : 0 < (Real.log m) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hlogm _
      have ha : 0 ≤ (m : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hmpos.le _
      have hR : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
        have h1 : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
        exact_mod_cast h1
      have h1 : c * (m : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * n * (Real.log m) ^ (1 / 3 : ℝ) := by
        rw [div_le_iff₀ hb] at hconj'
        calc c * (m : ℝ) ^ (2 / 3 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) * (Real.log m) ^ (1 / 3 : ℝ) :=
              hconj'
          _ ≤ 2 * n * (Real.log m) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hR hb.le
      -- cube it: `c³ m² ≤ 8 n³ log m`
      have h2 : c ^ 3 * (m : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ 3 * Real.log m := by
        have h3 := pow_le_pow_left₀ (mul_nonneg hc.le ha) h1 3
        rw [mul_pow, rpow_two_thirds_pow hmpos.le, mul_pow, rpow_one_third_pow hlogm.le] at h3
        calc c ^ 3 * (m : ℝ) ^ 2 ≤ (2 * (n : ℝ)) ^ 3 * Real.log m := h3
          _ = 8 * (n : ℝ) ^ 3 * Real.log m := by ring
      -- `log m ≤ 2 log n`
      have hmle : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h3 : m ≤ n.choose 2 := hm ▸ ncard_edgeSet_le G
        have h4 : n.choose 2 ≤ n ^ 2 := by
          rw [Nat.choose_two_right]
          calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
            _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = n ^ 2 := (sq n).symm
        exact_mod_cast h3.trans h4
      have hlogle : Real.log m ≤ 2 * Real.log n := by
        calc Real.log m ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hmpos hmle
          _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
      -- `m² ≤ (K X)²`
      have h4 : c ^ 3 * (m : ℝ) ^ 2 ≤ c ^ 3 * (K * X) ^ 2 := by
        have h5 : 8 * (n : ℝ) ^ 3 * Real.log m ≤ 16 * ((n : ℝ) ^ 3 * Real.log n) := by
          have h6 : (0 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hlogle h6]
        have h7 : 16 * ((n : ℝ) ^ 3 * Real.log n) ≤ (K ^ 2 * c ^ 3) * ((n : ℝ) ^ 3 * Real.log n) :=
          mul_le_mul_of_nonneg_right hK2 (by rw [← hX2]; positivity)
        calc c ^ 3 * (m : ℝ) ^ 2 ≤ 8 * (n : ℝ) ^ 3 * Real.log m := h2
          _ ≤ 16 * ((n : ℝ) ^ 3 * Real.log n) := h5
          _ ≤ (K ^ 2 * c ^ 3) * ((n : ℝ) ^ 3 * Real.log n) := h7
          _ = c ^ 3 * (K * X) ^ 2 := by rw [mul_pow, hX2]; ring
      have h5 : (m : ℝ) ^ 2 ≤ (K * X) ^ 2 := le_of_mul_le_mul_left h4 (by positivity)
      have h6 : (m : ℝ) ≤ K * X :=
        (pow_le_pow_iff_left₀ hmpos.le (mul_nonneg hK0.le hX0) (by norm_num)).mp h5
      have h7 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      linarith
  have hf : (f n : ℝ) ≤ m₀ + 2 + K * X := by
    have hnat : f n ≤ ⌊(m₀ : ℝ) + 2 + K * X⌋₊ := by
      refine f_le_of_forall fun G hG hgood => ?_
      exact Nat.le_floor (hedges G hG hgood)
    have h0 : (0 : ℝ) ≤ (m₀ : ℝ) + 2 + K * X := by
      have h1 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      have h2 : 0 ≤ K * X := mul_nonneg hK0.le hX0
      linarith
    calc (f n : ℝ) ≤ (⌊(m₀ : ℝ) + 2 + K * X⌋₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ (m₀ : ℝ) + 2 + K * X := Nat.floor_le h0
  have hm₀X : (m₀ : ℝ) + 2 ≤ X := by
    have h1 : (m₀ : ℝ) + 3 ≤ n := by exact_mod_cast hn
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ← hX, Real.norm_of_nonneg hX0]
  linarith

/-- **Conditional answer to part (i).** If Sudakov's conjecture holds, then
`f(n) = Θ(n^{3/2} (log n)^{1/2})`. The hypothesis is *not* proved in this file; the unconditional
statement is `erdos_1182_i`. -/
theorem f_isTheta_of_sudakovConjecture (h : SudakovConjecture) :
    (fun n : ℕ => (f n : ℝ)) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
  ⟨isBigO_f_of_sudakovConjecture h, isBigO_f_lower⟩

/-- `Ramsey3 N k` is monotone in `N`. -/
theorem Ramsey3.mono {N N' k : ℕ} (hR : Ramsey3 N k) (h : N ≤ N') : Ramsey3 N' k := by
  classical
  intro C hC
  obtain ⟨I, -, hIk, hI⟩ := hR.exists_subset C hC Finset.univ (by simpa using h)
  exact ⟨I, hIk, hI⟩

/-- **The sharp upper bound contains Kim's theorem.** If `f(n) ≤ B n^{3/2} (log n)^{1/2}` for
all large `n`, then `R(3, k) > c k² / log k` for all large `k`: there is a triangle-free graph on
`⌈c k² / log k⌉` vertices with no independent set of size `k`. (So any proof of the upper bound
for `f` must reprove Kim's theorem; with the upper bound proved below this gives
`ramsey3_lower_kim`.) -/
theorem kim_of_f_upper
    (h : ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) ≤ B * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n)) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ¬ Ramsey3 ⌈c * (k : ℝ) ^ 2 / Real.log k⌉₊ k := by
  obtain ⟨B₀, hB₀, hf₀⟩ := h
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max B₀ 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact le_max_right _ _
  have hBB₀ : B₀ ≤ B := by rw [hB]; exact le_max_left _ _
  have hBpos : 0 < B := by linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hf₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 128 * B ^ 2 := ⟨_, rfl⟩
  have hD128 : 128 ≤ D := by rw [hD]; nlinarith
  have hDpos : 0 < D := by linarith
  have hn0R : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  refine ⟨1 / (8 * D), by positivity, ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (D * (10 + n₀)) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hlogsmall : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) ≤ ε * k := by
    have h1 := Real.isLittleO_log_id_atTop.def hεpos
    have h2 := tendsto_natCast_atTop_atTop.eventually h1
    filter_upwards [h2] with k hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hk0] at hk
    exact le_trans (le_abs_self _) hk
  filter_upwards [hlogsmall, eventually_ge_atTop 4] with k hksmall hk4
  have hk4R : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  have hkpos : (0 : ℝ) < k := by linarith
  have hL1 : 1 ≤ Real.log k := by
    have h1 : Real.exp 1 ≤ k := le_trans Real.exp_one_lt_three.le (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log k := Real.log_le_log (Real.exp_pos 1) h1
  generalize hL : Real.log (k : ℝ) = L at hksmall hL1 ⊢
  have hLpos : 0 < L := by linarith
  have hDL : 0 < D * L := mul_pos hDpos hLpos
  have hDL1 : 1 ≤ D * L := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (k : ℝ) ^ 2 / (D * L) := ⟨_, rfl⟩
  have hu_ge : (k : ℝ) * (10 + n₀) ≤ u := by
    rw [hu, le_div_iff₀ hDL]
    have h2 : D * (10 + (n₀ : ℝ)) * (ε * k) = k := by
      rw [hε]
      field_simp
    have h3 : D * (10 + (n₀ : ℝ)) * L ≤ D * (10 + (n₀ : ℝ)) * (ε * k) :=
      mul_le_mul_of_nonneg_left hksmall (by positivity)
    have h4 : D * (10 + (n₀ : ℝ)) * L ≤ k := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hkpos.le
    nlinarith
  have hu_le : u ≤ (k : ℝ) ^ 2 := by
    rw [hu]
    exact div_le_self (by positivity) hDL1
  have hupos : 0 ≤ u := by rw [hu]; positivity
  have hu40 : (40 : ℝ) ≤ u := by
    have h1 : (0 : ℝ) ≤ k * n₀ := mul_nonneg hkpos.le hn0R
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊u⌋₊ := ⟨_, rfl⟩
  have hn_le : (n : ℝ) ≤ u := by rw [hn]; exact Nat.floor_le hupos
  have hn_gt : u < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one u
  have hn_big : (8 * k + 4 : ℝ) + n₀ ≤ n := by
    have h1 : (0 : ℝ) ≤ ((k : ℝ) - 1) * n₀ := mul_nonneg (by linarith) hn0R
    nlinarith
  have hnn₀ : n₀ ≤ n := by
    have h1 : (n₀ : ℝ) ≤ n := by linarith
    exact_mod_cast h1
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  -- `f(n) ≤ n k / 8`
  have hfn : (f n : ℝ) ≤ n * k / 8 := by
    have h1 := hn₀ n hnn₀
    have hlogn : Real.log n ≤ 2 * L := by
      have h2 : (n : ℝ) ≤ (k : ℝ) ^ 2 := le_trans hn_le hu_le
      calc Real.log n ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log hnpos h2
        _ = 2 * L := by rw [Real.log_pow, hL]; norm_num
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hB0 : B ≠ 0 := ne_of_gt hBpos
    have hL0 : L ≠ 0 := ne_of_gt hLpos
    have hsq : Real.sqrt n * Real.sqrt (Real.log n) ≤ k / (8 * B) := by
      rw [← Real.sqrt_mul hnpos.le, Real.sqrt_le_left (by positivity)]
      have h3 : (n : ℝ) * Real.log n ≤ u * (2 * L) := mul_le_mul hn_le hlogn hlogn0 hupos
      have h4 : u * (2 * L) = (k / (8 * B)) ^ 2 := by
        rw [hu, hD]
        field_simp
        try ring
      linarith
    have hrp : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := rpow_three_halves hnpos
    have hnn : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hnpos.le _
    calc (f n : ℝ) ≤ B₀ * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) := h1
      _ ≤ B * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB₀ hnn) (Real.sqrt_nonneg _)
      _ = B * n * (Real.sqrt n * Real.sqrt (Real.log n)) := by rw [hrp]; ring
      _ ≤ B * n * (k / (8 * B)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = n * k / 8 := by
          field_simp
  -- the number of cliques
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, 2 * k * t ≤ n - 1 ∧ n - 1 < 2 * k * (t + 1) :=
    ⟨(n - 1) / (2 * k), Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by omega)⟩
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  have h2kt : 2 * k * t = 2 * (t * k) := by ring
  have hsum : t * k + (n - 1 - t * k) + 1 = n := by omega
  have hkey : 2 * f (t * k + (n - 1 - t * k) + 1) < t * (k * (k - 1)) := by
    rw [hsum]
    have ht2R : (n : ℝ) - 1 < 2 * k * ((t : ℝ) + 1) := by
      have h1 : n < 2 * k * (t + 1) + 1 := by omega
      have h2 : (n : ℝ) < 2 * k * ((t : ℝ) + 1) + 1 := by exact_mod_cast h1
      linarith
    have hR : 2 * (f n : ℝ) < (t : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
      have p1 : 0 < ((k : ℝ) - 1) * (2 * k * ((t : ℝ) + 1) - ((n : ℝ) - 1)) :=
        mul_pos (by linarith) (by linarith)
      have p2 : 0 ≤ ((n : ℝ) - (8 * k + 4)) * ((k : ℝ) - 2) :=
        mul_nonneg (by linarith) (by linarith)
      have p3 : 0 ≤ (k : ℝ) * ((k : ℝ) - 4) := mul_nonneg hkpos.le (by linarith)
      nlinarith
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hR' : 2 * (f n : ℝ) < (t : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
      rw [hcast]
      exact hR
    exact_mod_cast hR'
  have hnot := not_ramsey3_of_f_lt t k (n - 1 - t * k) hkey
  intro hR
  apply hnot
  refine hR.mono ?_
  rw [Nat.ceil_le]
  have hs : ((n : ℝ) - 1) / 2 ≤ ((n - 1 - t * k : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * (n - 1 - t * k) + 1 := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n - 1 - t * k : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hcu : 1 / (8 * D) * (k : ℝ) ^ 2 / L = u / 8 := by
    rw [hu]
    field_simp
  rw [hcu]
  linarith

end Erdos1182

end
