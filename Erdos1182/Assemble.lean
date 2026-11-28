/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.NumDefs

/-!
# Assembling the union bound

With all potentials at hand, the master lemma shows that most histories stay good up to the
horizon; along good histories every edge set of the family keeps many open pairs, so it is hit
with high probability. Hence some valid history hits every edge set.
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

/-- The hypotheses on the family of edge sets. -/
structure EdgeHyp (N : ℕ) {ι : Type} (W : ι → Finset (Sym2 (Fin N))) (m : ℝ) : Prop where
  m0 : 0 ≤ m
  card : ∀ c, ((W c).card : ℝ) = m
  deg : ∀ c a, (degW (W c) a : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ)
  sub : ∀ c, W c ⊆ openSet (∅ : Finset (Sym2 (Fin N)))
  gpos : ∀ i ≤ hor N, 0 < gW N i
  nS : ∀ i < hor N, 2 * (Qh N i + eQ N i) ≤ 5 * (N.choose 2 : ℝ) * gW N i
  nW : NumW N m ((N : ℝ) ^ (9 / 10 : ℝ)) (lamWn N) (B0 N) (vWn N m)
  cW0 : 0 ≤ CWn N m

/- ## Values of the potentials at the empty history -/

theorem valid_cons {e : Sym2 (Fin N)} {s : List (Sym2 (Fin N))} :
    Valid (e :: s) ↔ e ∈ openSet s.toFinset ∧ Valid s := Iff.rfl

theorem valid_nil : Valid ([] : List (Sym2 (Fin N))) := by
  show True
  trivial

theorem pairPot_nil_le {lam v : ℝ} (hlam : 0 ≤ lam) {U : List (Sym2 (Fin N)) → ℝ}
    {u w : Fin N} (hU : Op (∅ : Finset (Sym2 (Fin N))) u w → U [] ≤ 0) :
    pairPot lam v U u w [] ≤ 1 := by
  unfold pairPot
  rw [List.toFinset_nil]
  by_cases hop : Op (∅ : Finset (Sym2 (Fin N))) u w
  · rw [ind_of hop, one_mul]
    apply Real.exp_le_one_iff.mpr
    have h1 := hU hop
    have h2 : lam * U [] ≤ 0 := by nlinarith [mul_nonneg hlam (neg_nonneg.mpr h1)]
    simp only [List.length_nil, Nat.cast_zero, mul_zero, sub_zero]
    exact h2
  · rw [ind_of_not hop, zero_mul]
    exact zero_le_one

theorem card_Xset_empty_real (hN : 2 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    ((Xset (∅ : Finset (Sym2 (Fin N))) u v).card : ℝ) = (N : ℝ) - 2 := by
  rw [card_Xset_empty huv, Nat.cast_sub hN, Nat.cast_ofNat]

theorem UXu_nil (hN : 2 ≤ N) {u v : Fin N} (huv : u ≠ v) : UXu N u v [] = 0 := by
  simp only [UXu, List.toFinset_nil, List.length_nil]
  rw [card_Xset_empty_real hN huv, xh_zero]
  ring

theorem UXd_nil (hN : 2 ≤ N) {u v : Fin N} (huv : u ≠ v) : UXd N u v [] = 0 := by
  simp only [UXd, List.toFinset_nil, List.length_nil]
  rw [card_Xset_empty_real hN huv, xh_zero]
  ring

theorem UYu_nil (u v : Fin N) : UYu N u v [] = 0 := by
  simp only [UYu, List.toFinset_nil, List.length_nil]
  rw [Yset_empty, card_empty, yh_zero, Nat.cast_zero]
  ring

theorem UYd_nil (u v : Fin N) : UYd N u v [] = 0 := by
  simp only [UYd, List.toFinset_nil, List.length_nil]
  rw [Yset_empty, card_empty, yh_zero, Nat.cast_zero]
  ring

theorem PsiD_nil (u : Fin N) : PsiD N u [] = 1 := by
  simp only [PsiD, List.toFinset_nil, List.length_nil]
  rw [nb_empty, card_empty, pow_zero, pow_zero, div_one]

theorem PsiZ_nil_le (u v : Fin N) : PsiZ N u v [] ≤ 1 := by
  unfold PsiZ
  split_ifs
  · exact zero_le_one
  · simp only [List.toFinset_nil, List.length_nil]
    rw [cod_empty, card_empty, pow_zero, pow_zero, div_one]

theorem PsiW_nil {Wc : Finset (Sym2 (Fin N))} {m : ℝ} (lamW CW : ℝ)
    (hsub : Wc ⊆ openSet (∅ : Finset (Sym2 (Fin N)))) (hcard : (Wc.card : ℝ) = m) :
    PsiW N Wc m lamW CW [] = 1 := by
  simp only [PsiW, List.toFinset_nil, List.length_nil]
  rw [inter_eq_left.mpr hsub, hcard, gW_zero, div_one, sub_self, Nat.cast_zero, mul_zero,
    mul_zero, sub_zero, Real.exp_zero]

/- ## The family of all potentials -/

/-- The index type of the potentials: four deviation directions for every ordered pair, the
degrees, the codegrees and the edge sets. -/
abbrev Cause (ι : Type) (N : ℕ) : Type :=
  (Fin N × Fin N) ⊕ (Fin N × Fin N) ⊕ (Fin N × Fin N) ⊕ (Fin N × Fin N) ⊕ Fin N ⊕
    (Fin N × Fin N) ⊕ ι

/-- All potentials. -/
noncomputable def PsiAll (N : ℕ) {ι : Type} (W : ι → Finset (Sym2 (Fin N))) (m : ℝ) :
    Cause ι N → List (Sym2 (Fin N)) → ℝ :=
  Sum.elim (fun p => pairPot (lamX N) (vX N) (UXu N p.1 p.2) p.1 p.2) <|
  Sum.elim (fun p => pairPot (lamX N) (vX N) (UXd N p.1 p.2) p.1 p.2) <|
  Sum.elim (fun p => pairPot (lamY N) (vY N) (UYu N p.1 p.2) p.1 p.2) <|
  Sum.elim (fun p => pairPot (lamY N) (vY N) (UYd N p.1 p.2) p.1 p.2) <|
  Sum.elim (fun u => PsiD N u) <|
  Sum.elim (fun p => PsiZ N p.1 p.2) (fun c => PsiW N (W c) m (lamWn N) (CWn N m))

/-- All thresholds. -/
noncomputable def LamAll (ι : Type) (N : ℕ) (m : ℝ) : Cause ι N → ℝ :=
  Sum.elim (fun _ => LamX N) <|
  Sum.elim (fun _ => LamX N) <|
  Sum.elim (fun _ => LamY N) <|
  Sum.elim (fun _ => LamY N) <|
  Sum.elim (fun _ => LamD N) <|
  Sum.elim (fun _ => LamZ N) (fun _ => LamW N m)

section

variable {ι : Type} {W : ι → Finset (Sym2 (Fin N))} {m : ℝ}

theorem PsiAll_nonneg (hC : NumC N) (W : ι → Finset (Sym2 (Fin N))) (m : ℝ) :
    ∀ (c : Cause ι N) (s : List (Sym2 (Fin N))), 0 ≤ PsiAll N W m c s := by
  rintro (p | p | p | p | u | p | c) s
  · exact pairPot_nonneg _ _ _ _ _ s
  · exact pairPot_nonneg _ _ _ _ _ s
  · exact pairPot_nonneg _ _ _ _ _ s
  · exact pairPot_nonneg _ _ _ _ _ s
  · exact PsiD_nonneg hC u s
  · exact PsiZ_nonneg hC p.1 p.2 s
  · show 0 ≤ PsiW N (W c) m (lamWn N) (CWn N m) s
    unfold PsiW
    exact (Real.exp_pos _).le

theorem pos_of_num {Λ : ℝ} (hN : 2 ≤ N) (h : 40 * (N : ℝ) ^ 2 ≤ Λ) : 0 < Λ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h40 : (0 : ℝ) < 40 * (N : ℝ) ^ 2 := by positivity
  exact lt_of_lt_of_le h40 h

theorem LamAll_pos (hG : NumGlobal N) (ι : Type) (m : ℝ) :
    ∀ c : Cause ι N, 0 < LamAll ι N m c := by
  rintro (p | p | p | p | u | p | c)
  · exact pos_of_num hG.hN hG.fX
  · exact pos_of_num hG.hN hG.fX
  · exact pos_of_num hG.hN hG.fY
  · exact pos_of_num hG.hN hG.fY
  · exact pos_of_num hG.hN hG.fD
  · exact pos_of_num hG.hN hG.fZ
  · show 0 < LamW N m
    unfold LamW
    exact Real.exp_pos _

theorem PsiAll_super (hG : NumGlobal N) (hE : EdgeHyp N W m) (c : Cause ι N)
    (s : List (Sym2 (Fin N))) (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) :
    ∑ e ∈ openSet s.toFinset, PsiAll N W m c (e :: s)
      ≤ (openSet s.toFinset).card * PsiAll N W m c s := by
  rcases c with p | p | p | p | u | p | c
  · exact super_Xu hG.nA hG.nB hs hlen p.1 p.2
  · exact super_Xd hG.nA hG.nB hs hlen p.1 p.2
  · exact super_Yu hG.nA hG.nB hs hlen p.1 p.2
  · exact super_Yd hG.nA hG.nB hs hlen p.1 p.2
  · exact super_D hG.nA hG.nC hs hlen u
  · exact super_Z hG.nA hG.nC hs hlen p.1 p.2
  · exact super_W hG.nA hG.nC hE.nW hs hlen (W c) (hE.card c) (hE.deg c)

/-- If the next history is not good, one of the potentials has crossed its threshold. -/
theorem PsiAll_bad (hG : NumGlobal N) (hE : EdgeHyp N W m) (s : List (Sym2 (Fin N)))
    (e : Sym2 (Fin N)) (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N)
    (he : e ∈ openSet s.toFinset) (hbad : ¬ Good N W m (e :: s)) :
    ∃ c : Cause ι N, LamAll ι N m c ≤ PsiAll N W m c (e :: s) := by
  by_contra hno
  push Not at hno
  apply hbad
  have hlen' : (e :: s).length ≤ hor N := by
    rw [List.length_cons]
    omega
  refine ⟨valid_cons.mpr ⟨he, hs.self.1⟩, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have h1 : pairPot (lamX N) (vX N) (UXu N u v) u v (e :: s) < LamX N :=
      hno (Sum.inl (u, v))
    have h2 : pairPot (lamX N) (vX N) (UXd N u v) u v (e :: s) < LamX N :=
      hno (Sum.inr (Sum.inl (u, v)))
    have h3 : pairPot (lamY N) (vY N) (UYu N u v) u v (e :: s) < LamY N :=
      hno (Sum.inr (Sum.inr (Sum.inl (u, v))))
    have h4 : pairPot (lamY N) (vY N) (UYd N u v) u v (e :: s) < LamY N :=
      hno (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, v)))))
    have k1 : UXu N u v (e :: s) < eX N 0 := by
      by_contra hcon
      push Not at hcon
      exact absurd (pairPot_ge (U := UXu N u v) (lamX_nonneg N) (vX_nonneg N) huv hcon hlen')
        (not_le.mpr h1)
    have k2 : UXd N u v (e :: s) < eX N 0 := by
      by_contra hcon
      push Not at hcon
      exact absurd (pairPot_ge (U := UXd N u v) (lamX_nonneg N) (vX_nonneg N) huv hcon hlen')
        (not_le.mpr h2)
    have k3 : UYu N u v (e :: s) < eY N 0 := by
      by_contra hcon
      push Not at hcon
      exact absurd (pairPot_ge (U := UYu N u v) (lamY_nonneg N) (vY_nonneg N) huv hcon hlen')
        (not_le.mpr h3)
    have k4 : UYd N u v (e :: s) < eY N 0 := by
      by_contra hcon
      push Not at hcon
      exact absurd (pairPot_ge (U := UYd N u v) (lamY_nonneg N) (vY_nonneg N) huv hcon hlen')
        (not_le.mpr h4)
    unfold UXu at k1
    unfold UXd at k2
    unfold UYu at k3
    unfold UYd at k4
    constructor
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  · intro u
    have h5 : PsiD N u (e :: s) < LamD N :=
      hno (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))))
    by_contra hcon
    push Not at hcon
    exact absurd (PsiD_ge hG.nC hcon.le hlen') (not_le.mpr h5)
  · intro u v huv
    have h6 : PsiZ N u v (e :: s) < LamZ N :=
      hno (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, v)))))))
    by_contra hcon
    push Not at hcon
    exact absurd (PsiZ_ge hG.nC huv hcon.le hlen') (not_le.mpr h6)
  · intro c
    have h7 : PsiW N (W c) m (lamWn N) (CWn N m) (e :: s) < LamW N m :=
      hno (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))))
    by_contra hcon
    push Not at hcon
    exact absurd (PsiW_ge hE.nW.1 hE.cW0 (hE.gpos _ hlen') hcon hlen') (not_le.mpr h7)

theorem goodAll_nil (hG : NumGlobal N) (hE : EdgeHyp N W m) :
    GoodAll (Good N W m) [] := by
  intro t ht
  obtain rfl : t = [] := List.suffix_nil.mp ht
  have hN2 := hG.hN
  refine ⟨valid_nil, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    simp only [List.toFinset_nil, List.length_nil] at huv ⊢
    constructor
    · rw [card_Xset_empty_real hN2 huv.1, xh_zero, sub_self, abs_zero, eX_zero]
      positivity
    · rw [Yset_empty, card_empty, yh_zero, Nat.cast_zero, sub_self, abs_zero, eY_zero]
      positivity
  · intro u
    simp only [List.toFinset_nil]
    rw [nb_empty, card_empty, Nat.cast_zero]
    exact Dmx_nonneg N
  · intro u v _
    simp only [List.toFinset_nil]
    rw [cod_empty, card_empty, Nat.cast_zero]
    exact Zmx_nonneg N
  · intro c
    simp only [List.toFinset_nil, List.length_nil]
    rw [inter_eq_left.mpr (hE.sub c), hE.card c, gW_zero, mul_one]
    linarith [hE.m0]

end

/- ## The initial value of the union bound -/

theorem sum_div_le_card {κ : Type*} [Fintype κ] (F : κ → ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hF : ∀ x, F x ≤ 1) : ∑ x, F x / Λ ≤ (Fintype.card κ : ℝ) / Λ := by
  calc ∑ x, F x / Λ ≤ ∑ _x : κ, 1 / Λ :=
        sum_le_sum fun x _ => div_le_div_of_nonneg_right (hF x) hΛ.le
    _ = (Fintype.card κ : ℝ) / Λ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]

theorem card_pair_div_le (hN : 2 ≤ N) {Λ : ℝ} (h : 40 * (N : ℝ) ^ 2 ≤ Λ) :
    (Fintype.card (Fin N × Fin N) : ℝ) / Λ ≤ 1 / 40 := by
  have hΛ := pos_of_num hN h
  rw [Fintype.card_prod, Fintype.card_fin, div_le_div_iff₀ hΛ (by norm_num)]
  push_cast
  nlinarith

theorem card_fin_div_le (hN : 2 ≤ N) {Λ : ℝ} (h : 40 * (N : ℝ) ^ 2 ≤ Λ) :
    (Fintype.card (Fin N) : ℝ) / Λ ≤ 1 / 40 := by
  have hΛ := pos_of_num hN h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  rw [Fintype.card_fin, div_le_div_iff₀ hΛ (by norm_num)]
  nlinarith

section

variable {ι : Type} [Fintype ι] {W : ι → Finset (Sym2 (Fin N))} {m : ℝ}

theorem init_sum_le (hG : NumGlobal N) (hE : EdgeHyp N W m)
    (hι : 8 * (Fintype.card ι : ℝ) ≤ LamW N m) :
    ∑ c : Cause ι N, PsiAll N W m c [] / LamAll ι N m c ≤ 11 / 40 := by
  have hN2 : 2 ≤ N := hG.hN
  have hW : 0 < LamW N m := by
    unfold LamW
    exact Real.exp_pos _
  have s1 : ∑ p : Fin N × Fin N,
      pairPot (lamX N) (vX N) (UXu N p.1 p.2) p.1 p.2 [] / LamX N ≤ 1 / 40 :=
    le_trans (sum_div_le_card _ (pos_of_num hN2 hG.fX) fun p =>
      pairPot_nil_le (lamX_nonneg N) fun hop => (UXu_nil hN2 hop.1).le)
      (card_pair_div_le hN2 hG.fX)
  have s2 : ∑ p : Fin N × Fin N,
      pairPot (lamX N) (vX N) (UXd N p.1 p.2) p.1 p.2 [] / LamX N ≤ 1 / 40 :=
    le_trans (sum_div_le_card _ (pos_of_num hN2 hG.fX) fun p =>
      pairPot_nil_le (lamX_nonneg N) fun hop => (UXd_nil hN2 hop.1).le)
      (card_pair_div_le hN2 hG.fX)
  have s3 : ∑ p : Fin N × Fin N,
      pairPot (lamY N) (vY N) (UYu N p.1 p.2) p.1 p.2 [] / LamY N ≤ 1 / 40 :=
    le_trans (sum_div_le_card _ (pos_of_num hN2 hG.fY) fun p =>
      pairPot_nil_le (lamY_nonneg N) fun _ => (UYu_nil p.1 p.2).le)
      (card_pair_div_le hN2 hG.fY)
  have s4 : ∑ p : Fin N × Fin N,
      pairPot (lamY N) (vY N) (UYd N p.1 p.2) p.1 p.2 [] / LamY N ≤ 1 / 40 :=
    le_trans (sum_div_le_card _ (pos_of_num hN2 hG.fY) fun p =>
      pairPot_nil_le (lamY_nonneg N) fun _ => (UYd_nil p.1 p.2).le)
      (card_pair_div_le hN2 hG.fY)
  have s5 : ∑ u : Fin N, PsiD N u [] / LamD N ≤ 1 / 40 :=
    le_trans (sum_div_le_card _ (pos_of_num hN2 hG.fD) fun u => (PsiD_nil u).le)
      (card_fin_div_le hN2 hG.fD)
  have s6 : ∑ p : Fin N × Fin N, PsiZ N p.1 p.2 [] / LamZ N ≤ 1 / 40 :=
    le_trans (sum_div_le_card _ (pos_of_num hN2 hG.fZ) fun p => PsiZ_nil_le p.1 p.2)
      (card_pair_div_le hN2 hG.fZ)
  have s7 : ∑ c : ι, PsiW N (W c) m (lamWn N) (CWn N m) [] / LamW N m ≤ 1 / 8 := by
    refine le_trans (sum_div_le_card _ hW fun c =>
      (PsiW_nil (lamWn N) (CWn N m) (hE.sub c) (hE.card c)).le) ?_
    rw [div_le_div_iff₀ hW (by norm_num)]
    linarith
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  calc _ ≤ 1 / 40 + (1 / 40 + (1 / 40 + (1 / 40 + (1 / 40 + (1 / 40 + 1 / 8))))) :=
        add_le_add s1 (add_le_add s2 (add_le_add s3 (add_le_add s4 (add_le_add s5
          (add_le_add s6 s7)))))
    _ ≤ 11 / 40 := by norm_num

/-- Most histories stay good up to the horizon. -/
theorem good_mass (hG : NumGlobal N) (hE : EdgeHyp N W m)
    (hι : 8 * (Fintype.card ι : ℝ) ≤ LamW N m) :
    29 / 40 ≤ massFrom (hor N) (fun t => ind (GoodAll (Good N W m) t)) [] := by
  have h := massFrom_goodAll_ge (Good N W m) (hor N) (PsiAll N W m) (LamAll ι N m)
    (PsiAll_nonneg hG.nC W m) (LamAll_pos hG ι m)
    (fun s hs hlen => hs.openSet_nonempty hG.nA hlen.le)
    (fun c s hs hlen => PsiAll_super hG hE c s hs hlen)
    (fun s e hs hlen he hbad => PsiAll_bad hG hE s e hs hlen he hbad)
    (hor N) [] (goodAll_nil hG hE) (by simp)
  have h' := init_sum_le hG hE hι
  linarith

end

/- ## Survival of an edge set along good histories -/

theorem rho_nonneg (hN : 2 ≤ N) {m : ℝ} (hmM : m ≤ (N.choose 2 : ℝ)) :
    0 ≤ 1 - m / (5 * (N.choose 2 : ℝ)) := by
  have hM : (0 : ℝ) < (N.choose 2 : ℝ) := by
    have : 0 < N.choose 2 := Nat.choose_pos hN
    exact_mod_cast this
  have h1 : m / (5 * (N.choose 2 : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  linarith

theorem survive_real {m M g Q WO QQ : ℝ} (hm : 0 ≤ m) (hM : 0 < M) (hQ : Q ≤ QQ)
    (hS : 2 * QQ ≤ 5 * M * g) (hW : m / 2 * g ≤ WO) :
    Q - WO ≤ (1 - m / (5 * M)) * Q := by
  have h1 : m / (5 * M) * Q ≤ m / (5 * M) * (5 * M * g / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hm (by positivity))
  have h2 : m / (5 * M) * (5 * M * g / 2) = m / 2 * g := by
    field_simp
  have h3 : (1 - m / (5 * M)) * Q = Q - m / (5 * M) * Q := by ring
  rw [h3]
  linarith

section

variable {ι : Type} {W : ι → Finset (Sym2 (Fin N))} {m : ℝ}

/-- The mass of the good histories that avoid the edge set `W c` decays geometrically. -/
theorem survive (hG : NumGlobal N) (hE : EdgeHyp N W m) (hmM : m ≤ (N.choose 2 : ℝ)) (c : ι) :
    ∀ (r : ℕ) (s : List (Sym2 (Fin N))), s.length + r ≤ hor N →
      massFrom r (fun t => ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) s
        ≤ (1 - m / (5 * (N.choose 2 : ℝ))) ^ r
          * ind (GoodAll (Good N W m) s ∧ W c ∩ s.toFinset = ∅) := by
  have hM : (0 : ℝ) < (N.choose 2 : ℝ) := by
    have : 0 < N.choose 2 := Nat.choose_pos hG.hN
    exact_mod_cast this
  have hρ0 : 0 ≤ 1 - m / (5 * (N.choose 2 : ℝ)) := rho_nonneg hG.hN hmM
  intro r
  induction r with
  | zero =>
    intro s _
    rw [massFrom_zero, pow_zero, one_mul]
  | succ r ih =>
    intro s hlen
    rw [massFrom_succ]
    by_cases hs : GoodAll (Good N W m) s ∧ W c ∩ s.toFinset = ∅
    · obtain ⟨hgood, hemp⟩ := hs
      have hlt : s.length < hor N := by omega
      have hgat := hgood.goodAt hG.nA hlt.le
      have hQpos := hgat.Q_pos
      have hQup := hgat.Q_upper
      have hWlow := hgood.self.2.2.2.2 c
      have hnS := hE.nS s.length hlt
      rw [ind_of ⟨hgood, hemp⟩, mul_one, div_le_iff₀ hQpos]
      have hterm : ∀ e ∈ openSet s.toFinset,
          massFrom r (fun t => ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) (e :: s)
            ≤ (1 - m / (5 * (N.choose 2 : ℝ))) ^ r
              * (1 - (if e ∈ W c then (1 : ℝ) else 0)) := by
        intro e he
        refine le_trans (ih (e :: s) (by rw [List.length_cons]; omega)) ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 r)
        by_cases heW : e ∈ W c
        · rw [ite_eq_left heW, sub_self, ind_of_not]
          rintro ⟨-, h⟩
          have hmem : e ∈ W c ∩ (e :: s).toFinset :=
            mem_inter.mpr ⟨heW, by rw [List.toFinset_cons]; exact mem_insert_self _ _⟩
          rw [h] at hmem
          exact absurd hmem (notMem_empty e)
        · rw [ite_eq_right heW, sub_zero]
          exact ind_le_one _
      have hcount : ∑ e ∈ openSet s.toFinset, (1 - (if e ∈ W c then (1 : ℝ) else 0))
          = ((openSet s.toFinset).card : ℝ) - ((W c ∩ openSet s.toFinset).card : ℝ) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_boole, filter_mem_eq_inter,
          inter_comm]
      calc ∑ e ∈ openSet s.toFinset,
            massFrom r (fun t => ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) (e :: s)
          ≤ ∑ e ∈ openSet s.toFinset, (1 - m / (5 * (N.choose 2 : ℝ))) ^ r
              * (1 - (if e ∈ W c then (1 : ℝ) else 0)) := sum_le_sum hterm
        _ = (1 - m / (5 * (N.choose 2 : ℝ))) ^ r
              * (((openSet s.toFinset).card : ℝ) - ((W c ∩ openSet s.toFinset).card : ℝ)) := by
            rw [← mul_sum, hcount]
        _ ≤ (1 - m / (5 * (N.choose 2 : ℝ))) ^ r
              * ((1 - m / (5 * (N.choose 2 : ℝ))) * ((openSet s.toFinset).card : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (survive_real hE.m0 hM hQup hnS hWlow) (pow_nonneg hρ0 r)
        _ = (1 - m / (5 * (N.choose 2 : ℝ))) ^ (r + 1) * ((openSet s.toFinset).card : ℝ) := by
            rw [pow_succ, mul_assoc]
    · rw [ind_of_not hs, mul_zero]
      refine div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun e he => ?_) (Nat.cast_nonneg _)
      refine le_trans (ih (e :: s) (by rw [List.length_cons]; omega)) ?_
      rw [ind_of_not, mul_zero]
      rintro ⟨hg, hemp⟩
      apply hs
      refine ⟨(goodAll_cons.mp hg).2, ?_⟩
      rw [List.toFinset_cons] at hemp
      refine subset_empty.mp ?_
      rw [← hemp]
      exact inter_subset_inter_left (subset_insert _ _)

end

/- ## A valid history hitting every edge set -/

theorem exists_history (hG : NumGlobal N) {ι : Type} [Fintype ι]
    {W : ι → Finset (Sym2 (Fin N))} {m : ℝ} (hE : EdgeHyp N W m)
    (hmM : m ≤ (N.choose 2 : ℝ)) (h1 : 8 * (Fintype.card ι : ℝ) ≤ LamW N m)
    (h2 : (Fintype.card ι : ℝ) * (1 - m / (5 * (N.choose 2 : ℝ))) ^ hor N ≤ 1 / 8) :
    ∃ t : List (Sym2 (Fin N)), Valid t ∧ ∀ c, (W c ∩ t.toFinset).Nonempty := by
  have hgood := good_mass hG hE h1
  have hρ0 : 0 ≤ 1 - m / (5 * (N.choose 2 : ℝ)) := rho_nonneg hG.hN hmM
  have hsurv : ∀ c,
      massFrom (hor N) (fun t => ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) []
        ≤ (1 - m / (5 * (N.choose 2 : ℝ))) ^ hor N := by
    intro c
    refine le_trans (survive hG hE hmM c (hor N) [] (by simp)) ?_
    exact mul_le_of_le_one_right (pow_nonneg hρ0 _) (ind_le_one _)
  have hsum : ∑ c,
      massFrom (hor N) (fun t => ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) []
        ≤ 1 / 8 := by
    refine le_trans (sum_le_sum fun c _ => hsurv c) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact h2
  have e1 := massFrom_sub (fun t => ind (GoodAll (Good N W m) t))
    (fun t => ∑ c, ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) (hor N) []
  have e2 := massFrom_sum (univ : Finset ι)
    (fun c t => ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) (hor N) []
  have hpos : 0 < massFrom (hor N) (fun t => ind (GoodAll (Good N W m) t)
      - ∑ c, ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)) [] := by
    rw [e1, e2]
    linarith
  obtain ⟨t, -, ht⟩ := exists_of_massFrom_pos (hor N) [] hpos
  have htG : GoodAll (Good N W m) t := by
    by_contra hcon
    have h0 : ∑ c, ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅) = 0 :=
      sum_eq_zero fun c _ => ind_of_not fun h => hcon h.1
    rw [ind_of_not hcon, h0] at ht
    exact absurd ht (by norm_num)
  refine ⟨t, htG.self.1, fun c => ?_⟩
  rw [nonempty_iff_ne_empty]
  intro hemp
  have h3 : ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅)
      ≤ ∑ c, ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅) :=
    single_le_sum (f := fun c => ind (GoodAll (Good N W m) t ∧ W c ∩ t.toFinset = ∅))
      (fun c _ => ind_nonneg _) (mem_univ c)
  rw [ind_of ⟨htG, hemp⟩] at h3
  rw [ind_of htG] at ht
  linarith

end TFP
end Erdos1182

end
