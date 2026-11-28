/-
Part of a Lean proof for Erdős Problem 1182. Released under the Apache 2.0 license as described in
the file LICENSE.
-/
module

public import Erdos1182.Causes
public import Erdos1182.WCount

/-!
# The potentials for degrees, codegrees and fixed edge sets
-/

@[expose] public section

open Finset

namespace Erdos1182
namespace TFP

variable {N : ℕ}

/-- Lower bound for the number of open pairs along good histories. -/
noncomputable def Qmin (N : ℕ) : ℝ := (N.choose 2 : ℝ) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) / 2

noncomputable def rhoD (N : ℕ) : ℝ := 1 + N / Qmin N

noncomputable def rhoZ (N : ℕ) : ℝ := 1 + 2 * Dmx N / Qmin N

/-- Numerical facts: the number of open pairs stays above `Qmin`. -/
def NumC (N : ℕ) : Prop :=
  0 < Qmin N ∧ ∀ i ≤ hor N, Qmin N ≤ Qh N i - eQ N i

theorem Dmx_nonneg (N : ℕ) : 0 ≤ Dmx N := Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem Zmx_nonneg (N : ℕ) : 0 ≤ Zmx N := Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- Degree potential. -/
noncomputable def PsiD (N : ℕ) (u : Fin N) (s : List (Sym2 (Fin N))) : ℝ :=
  2 ^ (nb s.toFinset u).card / rhoD N ^ s.length

open Classical in
/-- Codegree potential. -/
noncomputable def PsiZ (N : ℕ) (u v : Fin N) (s : List (Sym2 (Fin N))) : ℝ :=
  if u = v then 0 else 2 ^ (cod s.toFinset u v).card / rhoZ N ^ s.length

theorem rhoD_ge_one (hC : NumC N) : 1 ≤ rhoD N := by
  unfold rhoD
  have := div_nonneg (Nat.cast_nonneg (α := ℝ) N) hC.1.le
  linarith

theorem rhoZ_ge_one (hC : NumC N) : 1 ≤ rhoZ N := by
  unfold rhoZ
  have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Dmx_nonneg N)) hC.1.le
  linarith

theorem PsiD_nonneg (hC : NumC N) (u : Fin N) (s : List (Sym2 (Fin N))) : 0 ≤ PsiD N u s := by
  have := rhoD_ge_one hC
  unfold PsiD
  positivity

theorem PsiZ_nonneg (hC : NumC N) (u v : Fin N) (s : List (Sym2 (Fin N))) :
    0 ≤ PsiZ N u v s := by
  have := rhoZ_ge_one hC
  unfold PsiZ
  split_ifs
  · exact le_refl _
  · positivity

/-- A common step: `S ≤ P (Q + K)` and `K ≤ Q K'/Qmin`-type bound give the supermartingale
inequality for a potential `P / ρ^i`. -/
theorem pow_pot_step {S P Q K ρ : ℝ} {i : ℕ} (hρ : 0 < ρ) (hP : 0 ≤ P)
    (hS : S ≤ P * (Q + K)) (hK : Q + K ≤ Q * ρ) :
    S / ρ ^ (i + 1) ≤ Q * (P / ρ ^ i) := by
  have hpow : 0 < ρ ^ i := pow_pos hρ i
  rw [div_le_iff₀ (pow_pos hρ (i + 1))]
  have h1 : Q * (P / ρ ^ i) * ρ ^ (i + 1) = P * (Q * ρ) := by
    rw [pow_succ]
    field_simp
  rw [h1]
  exact hS.trans (mul_le_mul_of_nonneg_left hK hP)

section

variable {ι : Type*} {W : ι → Finset (Sym2 (Fin N))} {m : ℝ}

theorem super_D (hA : NumA N) (hC : NumC N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) (u : Fin N) :
    ∑ e ∈ openSet s.toFinset, PsiD N u (e :: s)
      ≤ (openSet s.toFinset).card * PsiD N u s := by
  have hg := hs.goodAt hA hlen.le
  have hQ : Qmin N ≤ ((openSet s.toFinset).card : ℝ) := le_trans (hC.2 _ hlen.le) hg.Q_lower
  have hρ : 0 < rhoD N := lt_of_lt_of_le one_pos (rhoD_ge_one hC)
  have h1 := sum_two_pow_nb_le s.toFinset u
  have h2 : ((openSet s.toFinset).card : ℝ) + N ≤ (openSet s.toFinset).card * rhoD N := by
    unfold rhoD
    rw [mul_add, mul_one, mul_div_assoc']
    have h3 : (N : ℝ) ≤ (openSet s.toFinset).card * N / Qmin N := by
      rw [le_div_iff₀ hC.1]
      have := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (α := ℝ) N)
      linarith
    linarith
  have h3 := pow_pot_step (i := s.length) hρ (by positivity) h1 h2
  simp only [PsiD, List.toFinset_cons, List.length_cons]
  rw [← sum_div]
  exact h3

theorem super_Z (hA : NumA N) (hC : NumC N) {s : List (Sym2 (Fin N))}
    (hs : GoodAll (Good N W m) s) (hlen : s.length < hor N) (u v : Fin N) :
    ∑ e ∈ openSet s.toFinset, PsiZ N u v (e :: s)
      ≤ (openSet s.toFinset).card * PsiZ N u v s := by
  by_cases huv : u = v
  · simp [PsiZ, huv]
  have hg := hs.goodAt hA hlen.le
  have hQ : Qmin N ≤ ((openSet s.toFinset).card : ℝ) := le_trans (hC.2 _ hlen.le) hg.Q_lower
  have hρ : 0 < rhoZ N := lt_of_lt_of_le one_pos (rhoZ_ge_one hC)
  have h1 := sum_two_pow_cod_le hg.tf huv
  have hdeg : (((nb s.toFinset u).card + (nb s.toFinset v).card : ℕ) : ℝ) ≤ 2 * Dmx N := by
    push_cast
    have := hg.hD u
    have := hg.hD v
    linarith
  have h1' : ∑ e ∈ openSet s.toFinset, (2 : ℝ) ^ (cod (insert e s.toFinset) u v).card
      ≤ 2 ^ (cod s.toFinset u v).card * ((openSet s.toFinset).card + 2 * Dmx N) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have h2 : ((openSet s.toFinset).card : ℝ) + 2 * Dmx N
      ≤ (openSet s.toFinset).card * rhoZ N := by
    unfold rhoZ
    rw [mul_add, mul_one, mul_div_assoc']
    have h3 : 2 * Dmx N ≤ (openSet s.toFinset).card * (2 * Dmx N) / Qmin N := by
      rw [le_div_iff₀ hC.1]
      have := mul_le_mul_of_nonneg_right hQ
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Dmx_nonneg N))
      linarith
    linarith
  have h3 := pow_pot_step (i := s.length) hρ (by positivity) h1' h2
  simp only [PsiZ, ite_eq_right huv, List.toFinset_cons, List.length_cons]
  rw [← sum_div]
  exact h3

/-- A large degree makes the degree potential large. -/
theorem PsiD_ge (hC : NumC N) {u : Fin N} {t : List (Sym2 (Fin N))}
    (hdeg : Dmx N ≤ ((nb t.toFinset u).card : ℝ)) (hlen : t.length ≤ hor N) :
    (2 : ℝ) ^ (Dmx N) / rhoD N ^ hor N ≤ PsiD N u t := by
  have hρ1 := rhoD_ge_one hC
  have hρ : 0 < rhoD N := lt_of_lt_of_le one_pos hρ1
  unfold PsiD
  have h1 : (2 : ℝ) ^ (Dmx N) ≤ (2 : ℝ) ^ (nb t.toFinset u).card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdeg
  have h2 : rhoD N ^ t.length ≤ rhoD N ^ hor N := pow_le_pow_right₀ hρ1 hlen
  calc (2 : ℝ) ^ (Dmx N) / rhoD N ^ hor N
      ≤ (2 : ℝ) ^ (nb t.toFinset u).card / rhoD N ^ hor N :=
        div_le_div_of_nonneg_right h1 (pow_pos hρ _).le
    _ ≤ (2 : ℝ) ^ (nb t.toFinset u).card / rhoD N ^ t.length :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hρ _) h2

/-- A large codegree makes the codegree potential large. -/
theorem PsiZ_ge (hC : NumC N) {u v : Fin N} (huv : u ≠ v) {t : List (Sym2 (Fin N))}
    (hcod : Zmx N ≤ ((cod t.toFinset u v).card : ℝ)) (hlen : t.length ≤ hor N) :
    (2 : ℝ) ^ (Zmx N) / rhoZ N ^ hor N ≤ PsiZ N u v t := by
  have hρ1 := rhoZ_ge_one hC
  have hρ : 0 < rhoZ N := lt_of_lt_of_le one_pos hρ1
  simp only [PsiZ, ite_eq_right huv]
  have h1 : (2 : ℝ) ^ (Zmx N) ≤ (2 : ℝ) ^ (cod t.toFinset u v).card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcod
  have h2 : rhoZ N ^ t.length ≤ rhoZ N ^ hor N := pow_le_pow_right₀ hρ1 hlen
  calc (2 : ℝ) ^ (Zmx N) / rhoZ N ^ hor N
      ≤ (2 : ℝ) ^ (cod t.toFinset u v).card / rhoZ N ^ hor N :=
        div_le_div_of_nonneg_right h1 (pow_pos hρ _).le
    _ ≤ (2 : ℝ) ^ (cod t.toFinset u v).card / rhoZ N ^ t.length :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hρ _) h2

end

end TFP
end Erdos1182

end
