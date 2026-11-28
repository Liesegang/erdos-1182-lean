/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Shearer

/-!
# The lower bound `f(n) ≫ n^{3/2} (log n)^{1/2}`

This is the lower half of [BEFRS80, Theorem 2]. The witness is the graph
`K_1 + (t K_k ∪ s K_1)`: a centre joined to `t` disjoint cliques of size `k` and to `s` further
vertices (`starOfCliques t k s`, on `n = tk + s + 1` vertices).

If every triangle-free graph on `N₀ ≤ s` vertices has an independent set of size `k`
(`Ramsey3 N₀ k`, i.e. `R(3,k) ≤ N₀`), this graph embeds in the complement of every triangle-free
graph on `2n - 1` vertices, so it is `K_3`-good and `f n ≥ t k (k-1) / 2`.

Main results:
* `star_embeds`: the embedding.
* `two_mul_f_ge_of_ramsey3`: `Ramsey3 N₀ k → N₀ ≤ s → t * (k * (k - 1)) ≤ 2 * f (t * k + s + 1)`.
* `not_ramsey3_of_f_lt`: the contrapositive, an upper bound for `f` gives a lower bound for
  `R(3,k)`.
* `f_lower`: `∃ A > 0, ∀ᶠ n, A * n^(3/2) * √(log n) < f n`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos1182

/-- `Ramsey3 N k`: every triangle-free graph on `N` vertices has an independent set of size `k`,
i.e. `R(3, k) ≤ N`. -/
def Ramsey3 (N k : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 →
    ∃ I : Finset (Fin N), I.card = k ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ C.Adj a b

/-- The Shearer-type bound gives `R(3, k) ≤ N` as soon as `4 k² ≤ N log₂ k`. -/
theorem ramsey3_of_log {N k : ℕ} (hk : 1 ≤ k) (hN : 4 * k ^ 2 ≤ N * Nat.log 2 k) :
    Ramsey3 N k := by
  intro C hC
  obtain ⟨I, -, hIk, hI⟩ := exists_indep_subset C hC k hk univ (by simpa using hN)
  exact ⟨I, hIk, hI⟩

/-- `Ramsey3 N k` applies to any vertex set of size at least `N` in any triangle-free graph. -/
theorem Ramsey3.exists_subset {N k : ℕ} (hR : Ramsey3 N k) {W : Type*} [DecidableEq W]
    (C : SimpleGraph W) (hC : C.CliqueFree 3) (M : Finset W) (hM : N ≤ M.card) :
    ∃ I ⊆ M, I.card = k ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ C.Adj a b := by
  obtain ⟨M₀, hM₀, hM₀card⟩ := exists_subset_card_eq hM
  let e : M₀ ≃ Fin N := Finset.equivFinOfCardEq hM₀card
  let ι : Fin N ↪ W := ⟨fun i => (e.symm i : W), fun i j h => e.symm.injective (Subtype.ext h)⟩
  obtain ⟨I, hIk, hI⟩ := hR (C.comap ι) (hC.comap ⟨(Embedding.comap ι C).toCopy⟩)
  refine ⟨I.map ι, ?_, by simpa using hIk, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact hM₀ (e.symm i).2
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hI i hi j hj

/-- The vertex type of `K_1 + (t K_k ∪ s K_1)`: `none` is the centre, `some (inl (c, a))` is the
`a`-th vertex of the `c`-th clique, `some (inr j)` is the `j`-th leaf. -/
abbrev StarV (t k s : ℕ) := Option ((Fin t × Fin k) ⊕ Fin s)

/-- The graph `K_1 + (t K_k ∪ s K_1)`. -/
def starOfCliques (t k s : ℕ) : SimpleGraph (StarV t k s) where
  Adj x y := x ≠ y ∧ (x = none ∨ y = none ∨
    ∃ c a b, x = some (Sum.inl (c, a)) ∧ y = some (Sum.inl (c, b)))
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | ⟨c, a, b, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨c, b, a, h2, h1⟩)⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem card_starV (t k s : ℕ) : Fintype.card (StarV t k s) = t * k + s + 1 := by
  simp [StarV]

theorem starOfCliques_connected (t k s : ℕ) : (starOfCliques t k s).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨none, fun w => ?_⟩
  by_cases hw : w = none
  · subst hw
    exact Reachable.refl _
  · exact (show (starOfCliques t k s).Adj none w from
      ⟨fun h => hw h.symm, Or.inl rfl⟩).reachable

/-- `K_1 + (t K_k ∪ s K_1)` has at least `t k (k-1) / 2` edges. -/
theorem starOfCliques_edges (t k s : ℕ) :
    t * (k * (k - 1)) ≤ 2 * (starOfCliques t k s).edgeSet.ncard := by
  classical
  have hdeg : ∀ p : Fin t × Fin k,
      k - 1 ≤ (starOfCliques t k s).degree (some (Sum.inl p)) := by
    rintro ⟨c, a⟩
    rw [← card_neighborFinset_eq_degree]
    have hsub : ((univ : Finset (Fin k)).erase a).image
        (fun b => (some (Sum.inl (c, b)) : StarV t k s))
          ⊆ (starOfCliques t k s).neighborFinset (some (Sum.inl (c, a))) := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      rw [mem_neighborFinset]
      refine ⟨fun h => ?_, Or.inr (Or.inr ⟨c, a, b, rfl, rfl⟩)⟩
      have hab : a = b := by simpa using h
      exact (mem_erase.mp hb).1 hab.symm
    have hinj : Function.Injective (fun b : Fin k => (some (Sum.inl (c, b)) : StarV t k s)) := by
      intro b b' h
      simpa using h
    calc k - 1 = (((univ : Finset (Fin k)).erase a).image
          (fun b => (some (Sum.inl (c, b)) : StarV t k s))).card := by
          rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ a), card_univ,
            Fintype.card_fin]
      _ ≤ _ := card_le_card hsub
  have hsum := (starOfCliques t k s).sum_degrees_eq_twice_card_edges
  have h1 : t * (k * (k - 1)) ≤ ∑ v, (starOfCliques t k s).degree v := by
    calc t * (k * (k - 1)) = ∑ _p : Fin t × Fin k, (k - 1) := by
          simp [mul_assoc]
      _ ≤ ∑ p : Fin t × Fin k, (starOfCliques t k s).degree (some (Sum.inl p)) :=
          sum_le_sum fun p _ => hdeg p
      _ ≤ ∑ v, (starOfCliques t k s).degree v := by
          rw [Fintype.sum_option, Fintype.sum_sum_type]
          omega
  rw [hsum] at h1
  rwa [← Set.ncard_coe_finset, coe_edgeFinset] at h1

/-- In a triangle-free graph, a set `M` of at least `t k + N₀` vertices contains `t` pairwise
disjoint independent sets of size `k`, provided `R(3, k) ≤ N₀`. -/
theorem exists_blocks {W : Type*} [DecidableEq W] (C : SimpleGraph W)
    (hC : C.CliqueFree 3) {k N₀ : ℕ} (hR : Ramsey3 N₀ k) :
    ∀ (t : ℕ) (M : Finset W), t * k + N₀ ≤ M.card →
      ∃ I : Fin t → Finset W, (∀ c, I c ⊆ M) ∧ (∀ c, (I c).card = k) ∧
        (∀ c, ∀ a ∈ I c, ∀ b ∈ I c, ¬ C.Adj a b) ∧ (∀ c c', c ≠ c' → Disjoint (I c) (I c')) := by
  intro t
  induction t with
  | zero =>
    intro M _
    exact ⟨fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0,
      fun c => c.elim0⟩
  | succ t ih =>
    intro M hM
    have hM' : N₀ ≤ M.card := le_trans (Nat.le_add_left _ _) hM
    obtain ⟨I₀, hI₀M, hI₀k, hI₀⟩ := hR.exists_subset C hC M hM'
    have hcard : t * k + N₀ ≤ (M \ I₀).card := by
      have h1 := le_card_sdiff I₀ M
      have h2 : (t + 1) * k = t * k + k := by ring
      omega
    obtain ⟨I, hIM, hIk, hI, hdisj⟩ := ih (M \ I₀) hcard
    refine ⟨Fin.cons I₀ I, ?_, ?_, ?_, ?_⟩
    · intro c
      refine Fin.cases ?_ (fun c' => ?_) c
      · simpa using hI₀M
      · simpa using (hIM c').trans sdiff_subset
    · intro c
      refine Fin.cases ?_ (fun c' => ?_) c
      · simpa using hI₀k
      · simpa using hIk c'
    · intro c
      refine Fin.cases ?_ (fun c' => ?_) c
      · simpa using hI₀
      · simpa using hI c'
    · intro c c'
      refine Fin.cases ?_ (fun d => ?_) c <;> refine Fin.cases ?_ (fun d' => ?_) c'
      · intro h
        exact absurd rfl h
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact disjoint_sdiff.mono_right (hIM d')
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact sdiff_disjoint.mono_left (hIM d)
      · intro h
        simp only [Fin.cons_succ]
        exact hdisj d d' (fun e => h (congrArg Fin.succ e))

/-- **The embedding.** If `R(3, k) ≤ N₀ ≤ s`, then `K_1 + (t K_k ∪ s K_1)` (on `n = tk + s + 1`
vertices) embeds in the complement of every triangle-free graph on `2n - 1` vertices. -/
theorem star_embeds {W : Type*} [Fintype W] (C : SimpleGraph W) (hC : C.CliqueFree 3)
    (t k s N₀ : ℕ) (hR : Ramsey3 N₀ k) (hs : N₀ ≤ s)
    (hW : Fintype.card W = 2 * (t * k + s + 1) - 1) :
    ∃ φ : StarV t k s → W, Function.Injective φ ∧
      ∀ x y, (starOfCliques t k s).Adj x y → ¬ C.Adj (φ x) (φ y) := by
  classical
  have hWpos : 0 < Fintype.card W := by omega
  obtain ⟨x₀⟩ : Nonempty W := Fintype.card_pos_iff.mp hWpos
  by_cases hdeg : t * k + s + 1 ≤ C.degree x₀
  · -- the neighbourhood of `x₀` is an independent set of size at least `n`
    have hcard : Fintype.card (StarV t k s) ≤ Fintype.card (C.neighborFinset x₀) := by
      rw [card_starV, Fintype.card_coe, card_neighborFinset_eq_degree]
      exact hdeg
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨fun x => (g x : W), fun x y h => g.injective (Subtype.ext h), fun x y _ hadj => ?_⟩
    have hx := (mem_neighborFinset _ _ _).mp (g x).2
    have hy := (mem_neighborFinset _ _ _).mp (g y).2
    exact CliqueFree3.false hC hx hy hadj
  · push Not at hdeg
    -- `M`: the non-neighbours of `x₀`
    let M : Finset W := univ.filter fun y => y ≠ x₀ ∧ ¬ C.Adj x₀ y
    have hMmem : ∀ y, y ∈ M ↔ y ≠ x₀ ∧ ¬ C.Adj x₀ y := by
      intro y
      simp [M]
    have hMcard : t * k + s ≤ M.card := by
      have hM : M = univ \ insert x₀ (C.neighborFinset x₀) := by
        ext y
        simp [M, mem_neighborFinset]
      have h1 := le_card_sdiff (insert x₀ (C.neighborFinset x₀)) univ
      have h2 := card_insert_le x₀ (C.neighborFinset x₀)
      rw [card_neighborFinset_eq_degree] at h2
      rw [← hM, card_univ, hW] at h1
      omega
    obtain ⟨I, hIM, hIk, hI, hdisj⟩ := exists_blocks C hC hR t M (by omega)
    let U : Finset W := univ.biUnion I
    have hU : U.card ≤ t * k := by
      calc U.card ≤ ∑ c : Fin t, (I c).card := card_biUnion_le
        _ = t * k := by simp [hIk]
    let L : Finset W := M \ U
    have hL : s ≤ L.card := by
      have h1 : M.card - U.card ≤ L.card := le_card_sdiff U M
      omega
    obtain ⟨g⟩ : Nonempty (Fin s ↪ L) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hL)
    let e : ∀ c, Fin k ≃ I c := fun c => (Finset.equivFinOfCardEq (hIk c)).symm
    let φ : StarV t k s → W := fun x =>
      match x with
      | none => x₀
      | some (Sum.inl (c, a)) => (e c a : W)
      | some (Sum.inr j) => (g j : W)
    have hφblock : ∀ c a, φ (some (Sum.inl (c, a))) ∈ I c := fun c a => (e c a).2
    have hφU : ∀ c a, φ (some (Sum.inl (c, a))) ∈ U := fun c a =>
      mem_biUnion.mpr ⟨c, mem_univ _, hφblock c a⟩
    have hφleaf : ∀ j, φ (some (Sum.inr j)) ∈ L := fun j => (g j).2
    have hφM : ∀ x, x ≠ none → φ x ∈ M := by
      rintro (_ | (⟨c, a⟩ | j)) hx
      · exact absurd rfl hx
      · exact hIM c (hφblock c a)
      · exact (mem_sdiff.mp (hφleaf j)).1
    have hφne : ∀ x, x ≠ none → φ x ≠ x₀ := fun x hx => ((hMmem _).mp (hφM x hx)).1
    have hφ0 : φ none = x₀ := rfl
    refine ⟨φ, ?_, ?_⟩
    · -- injectivity
      rintro (_ | (⟨c, a⟩ | j)) (_ | (⟨c', a'⟩ | j')) h
      · rfl
      · exact absurd (h.symm.trans hφ0) (hφne (some (Sum.inl (c', a'))) (by simp))
      · exact absurd (h.symm.trans hφ0) (hφne (some (Sum.inr j')) (by simp))
      · exact absurd (h.trans hφ0) (hφne (some (Sum.inl (c, a))) (by simp))
      · have hcc : c = c' := by
          by_contra hne
          have h1 := hφblock c a
          have h2 := hφblock c' a'
          rw [h] at h1
          exact disjoint_left.mp (hdisj c c' hne) h1 h2
        subst hcc
        have h3 : e c a = e c a' := Subtype.ext h
        rw [(e c).injective h3]
      · have h1 := hφU c a
        rw [h] at h1
        exact absurd h1 (mem_sdiff.mp (hφleaf j')).2
      · exact absurd (h.trans hφ0) (hφne (some (Sum.inr j)) (by simp))
      · have h1 := hφU c' a'
        rw [← h] at h1
        exact absurd h1 (mem_sdiff.mp (hφleaf j)).2
      · have h3 : g j = g j' := Subtype.ext h
        rw [g.injective h3]
    · -- edges go to non-edges
      rintro x y ⟨hne, hxy⟩
      rcases hxy with rfl | rfl | ⟨c, a, b, rfl, rfl⟩
      · exact ((hMmem _).mp (hφM y (fun h => hne h.symm))).2
      · exact fun h => ((hMmem _).mp (hφM x hne)).2 h.symm
      · exact hI c _ (hφblock c a) _ (hφblock c b)

/-- **Explicit lower bound.** If `R(3, k) ≤ N₀ ≤ s` then `f (t k + s + 1) ≥ t k (k-1) / 2`. -/
theorem two_mul_f_ge_of_ramsey3 (t k s N₀ : ℕ) (hR : Ramsey3 N₀ k) (hs : N₀ ≤ s) :
    t * (k * (k - 1)) ≤ 2 * f (t * k + s + 1) := by
  have h := le_f_of_embeds (card_starV t k s) (starOfCliques t k s)
    (starOfCliques_connected t k s)
    (fun C hC => star_embeds C hC t k s N₀ hR hs (by simp))
  have h2 := starOfCliques_edges t k s
  omega

/-- **Upper bounds for `f` give lower bounds for `R(3, k)`.** If `2 f(tk + s + 1) < t k (k-1)`,
then `R(3, k) > s`: some triangle-free graph on `s` vertices has no independent set of size `k`.
In particular any proof of `f(n) ≪ n^{3/2} (log n)^{1/2}` contains Kim's theorem
`R(3,k) ≫ k² / log k`. -/
theorem not_ramsey3_of_f_lt (t k s : ℕ) (h : 2 * f (t * k + s + 1) < t * (k * (k - 1))) :
    ¬ Ramsey3 s k :=
  fun hR => absurd (two_mul_f_ge_of_ramsey3 t k s s hR le_rfl) (not_le.mpr h)

/-- Explicit lower bound in terms of `n` only. -/
theorem two_mul_f_ge (n k N₀ : ℕ) (hk : 1 ≤ k) (hR : Ramsey3 N₀ k) :
    (n - 1 - N₀ - k) * (k - 1) ≤ 2 * f n := by
  rcases Nat.lt_or_ge (n - 1) (N₀ + k) with h | h
  · have h0 : n - 1 - N₀ - k = 0 := by omega
    simp [h0]
  · have h1 : (n - 1 - N₀) / k * k ≤ n - 1 - N₀ := Nat.div_mul_le_self _ _
    have h2 : n - 1 - N₀ < (n - 1 - N₀) / k * k + k := Nat.lt_div_mul_add hk
    generalize (n - 1 - N₀) / k = t at h1 h2
    have hn : t * k + (n - 1 - t * k) + 1 = n := by omega
    have h3 := two_mul_f_ge_of_ramsey3 t k (n - 1 - t * k) N₀ hR (by omega)
    rw [hn] at h3
    calc (n - 1 - N₀ - k) * (k - 1) ≤ (t * k) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = t * (k * (k - 1)) := by ring
      _ ≤ 2 * f n := h3

/-- `log k - 1 ≤ ⌊log₂ k⌋`. -/
theorem log_sub_one_le_natLog (k : ℕ) (hk : 1 ≤ k) : Real.log k - 1 ≤ (Nat.log 2 k : ℝ) := by
  have h1 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h2 : (k : ℝ) < 2 ^ (Nat.log 2 k + 1) := by exact_mod_cast h1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : Real.log k < Real.log ((2 : ℝ) ^ (Nat.log 2 k + 1)) := Real.log_lt_log hkpos h2
  rw [Real.log_pow] at h3
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by positivity
  have h6 : ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left h4 h5
  push_cast at h3 h6 ⊢
  linarith

/-- **[BEFRS80, Theorem 2], lower bound.** There is `A > 0` with
`A n^{3/2} (log n)^{1/2} < f(n)` for all large `n`. (Here `A = 1/257`, `n ≥ 2^24`.) -/
theorem f_lower : ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    A * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.log n) < (f n : ℝ) := by
  refine ⟨1 / 257, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 24)] with n hn
  have hnR : (2 : ℝ) ^ 24 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hL16 : 16 ≤ Real.log n := by
    have h1 : Real.log ((2 : ℝ) ^ 24) ≤ Real.log n := Real.log_le_log (by positivity) hnR
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hLn : Real.log n ≤ n := by
    have h1 := Real.log_le_sub_one_of_pos hnpos
    linarith
  generalize hL : Real.log (n : ℝ) = L at hL16 hLn ⊢
  have hnL : 0 ≤ (n : ℝ) * L := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt (n * L) := ⟨_, rfl⟩
  have hy2 : y ^ 2 = n * L := by rw [hy]; exact Real.sq_sqrt hnL
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have hy_ge : 2 ^ 14 ≤ y := by
    have h28 : ((2 : ℝ) ^ 14) ^ 2 ≤ n * L := by
      calc ((2 : ℝ) ^ 14) ^ 2 = 2 ^ 24 * 16 := by norm_num
        _ ≤ n * L := mul_le_mul hnR hL16 (by norm_num) hnpos.le
    rw [hy]
    calc (2 : ℝ) ^ 14 = Real.sqrt (((2 : ℝ) ^ 14) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n * L) := Real.sqrt_le_sqrt h28
  have hy_le : y ≤ n := by
    rw [hy]
    calc Real.sqrt (n * L) ≤ Real.sqrt (n * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLn hnpos.le)
      _ = n := Real.sqrt_mul_self hnpos.le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊y / 8⌋₊ := ⟨_, rfl⟩
  have hk_le : (k : ℝ) ≤ y / 8 := by rw [hk]; exact Nat.floor_le (by positivity)
  have hk_ge : y / 16 ≤ (k : ℝ) := by
    have h1 := Nat.lt_floor_add_one (y / 8)
    rw [← hk] at h1
    linarith
  have hk2 : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast h1
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogk : L / 2 - 3 ≤ Real.log k := by
    have h1 : Real.log (y / 16) ≤ Real.log k := Real.log_le_log (by positivity) hk_ge
    have h2 : Real.log (y / 16) = Real.log y - Real.log 16 :=
      Real.log_div (by positivity) (by norm_num)
    have h3 : Real.log y = (Real.log n + Real.log L) / 2 := by
      rw [hy, Real.log_sqrt hnL, Real.log_mul hnpos.ne' (by positivity)]
    have h4 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have h5 : Real.log 16 ≤ 3 := by
      have h6 : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [h6, Real.log_pow]
      have h7 := Real.log_two_lt_d9
      push_cast
      linarith
    rw [hL] at h3
    linarith
  have hnatlog : L / 4 ≤ (Nat.log 2 k : ℝ) := by
    have h1 := log_sub_one_le_natLog k (by omega)
    linarith
  have hN₀R : (n : ℝ) / 2 - 1 / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * (n / 2) + 1 := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hcond : 4 * k ^ 2 ≤ n / 2 * Nat.log 2 k := by
    have h0 : (4 * (k : ℝ) ^ 2) ≤ ((n / 2 : ℕ) : ℝ) * (Nat.log 2 k : ℝ) := by
      have h1 : 4 * (k : ℝ) ^ 2 ≤ n * L / 16 := by nlinarith
      have h2 : (n : ℝ) * L / 16 ≤ ((n : ℝ) / 2 - 1 / 2) * (L / 4) := by nlinarith
      have h3 : ((n : ℝ) / 2 - 1 / 2) * (L / 4) ≤ ((n / 2 : ℕ) : ℝ) * (Nat.log 2 k : ℝ) :=
        mul_le_mul hN₀R hnatlog (by positivity) (by positivity)
      linarith
    exact_mod_cast h0
  have hmain := two_mul_f_ge n k (n / 2) (by omega) (ramsey3_of_log (by omega) hcond)
  have h4k : 4 * k + 4 ≤ n := by
    have h1 : (4 * (k : ℝ) + 4) ≤ n := by linarith
    exact_mod_cast h1
  have hnk : n * k ≤ 16 * f n := by
    have h1 : n ≤ 4 * (n - 1 - n / 2 - k) := by omega
    have h2 : k ≤ 2 * (k - 1) := by omega
    calc n * k ≤ (4 * (n - 1 - n / 2 - k)) * (2 * (k - 1)) := Nat.mul_le_mul h1 h2
      _ = 8 * ((n - 1 - n / 2 - k) * (k - 1)) := by ring
      _ ≤ 8 * (2 * f n) := Nat.mul_le_mul_left _ hmain
      _ = 16 * f n := by ring
  have hnkR : (n : ℝ) * k ≤ 16 * f n := by exact_mod_cast hnk
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt L = n * y := by
    have h1 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [h1, hy, Real.sqrt_mul hnpos.le, mul_assoc]
  have hny : 0 < (n : ℝ) * y := by nlinarith
  calc 1 / 257 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt L = (n * y) / 257 := by
        rw [mul_assoc, hpow]; ring
    _ < (n * y) / 256 := by linarith
    _ ≤ (n * k) / 16 := by nlinarith
    _ ≤ f n := by linarith

end Erdos1182

end
