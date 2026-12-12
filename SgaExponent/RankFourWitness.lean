module

public import SgaExponent.RankFour

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent
namespace Witness

open SgaExponent Polynomial WithConv
open scoped TensorProduct

noncomputable section

private abbrev Poly := Polynomial (Polynomial (ZMod 4))

private def test (p : Poly) : ZMod 4 :=
  2 * (p.coeff 2).coeff 2 + (p.coeff 0).coeff 1

/-- The largest ideal contained in the kernel of the coefficient test. -/
private def J : Ideal Poly where
  carrier := {p | ∀ q : Poly, test (q*p) = 0}
  zero_mem' := by intro q; simp [test]
  add_mem' := by
    intro x y hx hy q
    change test (q*(x+y)) = 0
    have H := hx q
    have K := hy q
    rw [mul_add]
    simp only [test, coeff_add] at H K ⊢
    linear_combination H + K
  smul_mem' := by
    intro r x hx q
    change test (q*(r*x)) = 0
    rw [← mul_assoc]
    exact hx _

private theorem base :
    ∃ (R : Type) (inst : CommRing R), letI := inst; ∃ a b : R,
      a^3 = 0 ∧ b^3 = 0 ∧ a^2*b = 2 ∧ 2*b ≠ 0 := by
  let f := Ideal.Quotient.mk J
  refine ⟨Poly ⧸ J, inferInstance, f X, f (C X), ?_, ?_, ?_, ?_⟩
  · rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro q
    simp [test, coeff_mul_X_pow']
  · rw [← map_pow, ← map_pow (C : Polynomial (ZMod 4) →+* Poly)]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro q
    simp only [test, coeff_mul_C]
    simp [coeff_mul_X_pow']
  · apply sub_eq_zero.mp
    rw [← map_pow, ← map_mul, ← map_ofNat f, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro q
    change test (q * ((X : Poly)^2 * C X - 2)) = 0
    rw [mul_sub, ← mul_assoc, mul_two]
    simp [test, coeff_mul_X_pow', coeff_mul_X]
    have hz : (4 : ZMod 4) = 0 := by decide
    linear_combination -((q.coeff 2).coeff 2) * hz
  · intro hn
    rw [← map_ofNat f, ← map_mul] at hn
    have H : test (1 * (2 * C X)) = 0 := (Ideal.Quotient.eq_zero_iff_mem.mp hn : (2 : Poly)*C X ∈ J) 1
    rw [one_mul, two_mul] at H
    simp [test] at H
    revert H
    decide

variable {R : Type} [CommRing R]

private def tab (a b : R) : Slot 4 → R
  | .unit i | .eps i => if i = 0 then 1 else 0
  | .mul i j k =>
    ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![0, a*b, b^2, a*b^2], ![0, 0, 0, 1], ![0, 0, 2*b, a*b]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, a^2, 0], ![0, 0, 0, a^2]], ![![0, 0, 0, 1], ![0, 0, 2*b, a*b], ![0, 0, 0, a^2], ![0, 0, 0, 0]]] i j k
  | .delta i j k =>
    ![![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 0], ![1, a, 0, 0], ![0, b, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, a, 0], ![1, 0, 3*b, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 3, 0], ![0, 3, a*b^2, 0], ![1, a, b, 0]]] i j k
  | .antipode i j =>
    ![![1, 0, 0, 0], ![0, 1, a*b^2, 3*b], ![0, 0, 1, a], ![0, 0, 0, 1]] i j

private lemma sum4 (f : Fin 4 → R) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

variable (a b : R) (ha : a^3 = 0) (hb : b^3 = 0) (hc : a^2*b = 2)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_assoc0 (j k l : Fin 4) :
    residual (tab a b) (.assoc 0 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_assoc1 (j k l : Fin 4) :
    residual (tab a b) (.assoc 1 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (b^2) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-a*b^2) * ha + (a^2*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-b) * ha)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a*b^2) * ha + (-a^2*b) * hc

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_assoc2 (j k l : Fin 4) :
    residual (tab a b) (.assoc 2 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-b^2) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-a*b^2) * ha + (a^2*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-b) * ha)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_assoc3 (j k l : Fin 4) :
    residual (tab a b) (.assoc 3 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a*b^2) * ha + (-a^2*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (b) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a*b^2) * ha + (-a^2*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (b) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-a*b^2) * ha + (a^2*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_comm (i j k : Fin 4) :
    residual (tab a b) (.comm i j k) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_unit (i j : Fin 4) :
    residual (tab a b) (.unit i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_coassoc0 (j k l : Fin 4) :
    residual (tab a b) (.coassoc 0 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include hb hc in
private lemma check_coassoc1 (j k l : Fin 4) :
    residual (tab a b) (.coassoc 1 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a^2) * hb + (-b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_coassoc2 (j k l : Fin 4) :
    residual (tab a b) (.coassoc 2 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-b^2) * ha + (a*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hb hc in
private lemma check_coassoc3 (j k l : Fin 4) :
    residual (tab a b) (.coassoc 3 j k l) = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (3*b) * ha + (-3*a) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-a*b^3) * ha + (a^2*b^2 + 3*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a*b^3) * ha + (-a^2*b^2 - 3*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (2*a*b^3) * ha + (-2*a^2*b^2 - 3*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a) * hb
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-a^2) * hb + (b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_leftCounit (i j : Fin 4) :
    residual (tab a b) (.leftCounit i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_rightCounit (i j : Fin 4) :
    residual (tab a b) (.rightCounit i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaMul00 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 0 0 k l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaMul01 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 0 1 k l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaMul02 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 0 2 k l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaMul03 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 0 3 k l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaMul10 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 1 0 k l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hb hc in
private lemma check_deltaMul11 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 1 1 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-3*a*b^2) * ha + (2*a^2*b + 1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-a*b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-2*a*b^3) * ha + (a^2*b^2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-2*b^3) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-a^2*b + 1) * hb
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-2*b^4) * ha + (-2*a) * hb)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-3*a*b^3) * ha + (2*a^2*b^2 + b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-b^4) * ha + (-a) * hb
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-a*b^4) * ha + (-2*a^2) * hb)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_deltaMul12 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 1 2 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-2*b) * ha + (a) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-3*a*b^3) * ha + (3*a^2*b^2 + 2*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-a*b^3) * ha + (a^2*b^2 + b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-3*b^2) * ha + (2*a*b) * hc)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hb hc in
private lemma check_deltaMul13 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 1 3 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-3*a*b^2) * ha + (3*a^2*b + 2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-7*b^2) * ha + (2*a*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-6*a^2) * hb + (2*b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-11*b^3) * ha + (5*a*b^2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-6*a*b^2) * ha + (4*a^2*b + 2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-6*b^3) * ha + (4*a*b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-8*a*b^3) * ha + (6*a^2*b^2 + 2*b) * hc)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaMul20 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 2 0 k l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_deltaMul21 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 2 1 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-2*b) * ha + (a) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-3*a*b^3) * ha + (3*a^2*b^2 + 2*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-a*b^3) * ha + (a^2*b^2 + b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-3*b^2) * ha + (2*a*b) * hc)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_deltaMul22 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 2 2 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-a^2*b - 1) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-15*a*b^2) * ha + (5*a^2*b + 1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-a^2*b^2 - 7*b) * ha + (a) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_deltaMul23 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 2 3 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-3*a*b) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-1) * ha)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-3*a^2*b^3 - 7*b^2) * ha + (a*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-8*a*b^2) * ha + (8*a^2*b + 2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-16*a*b^2) * ha + (8*a^2*b + 2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-6*b) * ha + (2*a) * hc)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaMul30 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 3 0 k l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hb hc in
private lemma check_deltaMul31 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 3 1 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-3*a*b^2) * ha + (3*a^2*b + 2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-7*b^2) * ha + (2*a*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-6*a^2) * hb + (2*b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-11*b^3) * ha + (5*a*b^2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-6*a*b^2) * ha + (4*a^2*b + 2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-6*b^3) * ha + (4*a*b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-8*a*b^3) * ha + (6*a^2*b^2 + 2*b) * hc)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_deltaMul32 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 3 2 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-3*a*b) * ha
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-1) * ha)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-3*a^2*b^3 - 7*b^2) * ha + (a*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-8*a*b^2) * ha + (8*a^2*b + 2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; ring
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (-16*a*b^2) * ha + (8*a^2*b + 2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-6*b) * ha + (2*a) * hc)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_deltaMul33 (k l : Fin 4) :
    residual (tab a b) (.deltaMul 3 3 k l) = 0 := by
  fin_cases k <;> fin_cases l
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-9*b) * ha)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-3*a*b) * ha + (3*a^2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-9*b) * ha)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-a^3*b^4 - 21*a*b^3) * ha + (21*a^2*b^2 + 12*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-26*b^2) * ha + (9*a*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-9*a*b) * ha + (3*a^2) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-2*a^2*b^3 - 34*b^2) * ha + (5*a*b) * hc)
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination -((-21*a*b^2) * ha + (13*a^2*b + 10) * hc)

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_deltaUnit (i j : Fin 4) :
    residual (tab a b) (.deltaUnit i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_epsMul (i j : Fin 4) :
    residual (tab a b) (.epsMul i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
private lemma check_epsUnit :
    residual (tab a b) (.epsUnit) = 0 := by
    simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_leftAntipode (i j : Fin 4) :
    residual (tab a b) (.leftAntipode i j) = 0 := by
  fin_cases i <;> fin_cases j
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a*b^2) * ha + (-a^2*b - 1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (5*b^3) * ha + (-5*a*b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (4*a*b^3) * ha + (-4*a^2*b^2 - 2*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (3*a*b^2) * ha + (-2*a^2*b - 1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (7*b) * ha + (-a) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (8*b^2) * ha + (-4*a*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (10*a*b^2) * ha + (-9*a^2*b - 4) * hc

set_option maxHeartbeats 32000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma check_rightAntipode (i j : Fin 4) :
    residual (tab a b) (.rightAntipode i j) = 0 := by
  fin_cases i <;> fin_cases j
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (a*b^2) * ha + (-a^2*b - 1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (5*b^3) * ha + (-4*a*b^2) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (5*a*b^3) * ha + (-5*a^2*b^2 - 2*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (3*a*b^2) * ha + (-3*a^2*b - 1) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (5*b) * ha + (-a) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (8*b^2) * ha + (-4*a*b) * hc
  · simp [SgaExponent.residual, sum4, tab, -zero_sub, -neg_eq_zero]; linear_combination (11*a*b^2) * ha + (-9*a^2*b - 4) * hc

include ha hb hc in
private lemma laws (l : Law 4) : residual (tab a b) l = 0 := by
  cases l with
  | assoc i j k l =>
    fin_cases i
    · exact check_assoc0 a b j k l
    · exact check_assoc1 a b ha hc j k l
    · exact check_assoc2 a b ha hc j k l
    · exact check_assoc3 a b ha hc j k l
  | comm i j k =>
    exact check_comm a b i j k
  | unit i j =>
    exact check_unit a b i j
  | coassoc i j k l =>
    fin_cases i
    · exact check_coassoc0 a b j k l
    · exact check_coassoc1 a b hb hc j k l
    · exact check_coassoc2 a b ha hc j k l
    · exact check_coassoc3 a b ha hb hc j k l
  | leftCounit i j =>
    exact check_leftCounit a b i j
  | rightCounit i j =>
    exact check_rightCounit a b i j
  | deltaMul i j k l =>
    fin_cases i <;> fin_cases j
    · exact check_deltaMul00 a b k l
    · exact check_deltaMul01 a b k l
    · exact check_deltaMul02 a b k l
    · exact check_deltaMul03 a b k l
    · exact check_deltaMul10 a b k l
    · exact check_deltaMul11 a b ha hb hc k l
    · exact check_deltaMul12 a b ha hc k l
    · exact check_deltaMul13 a b ha hb hc k l
    · exact check_deltaMul20 a b k l
    · exact check_deltaMul21 a b ha hc k l
    · exact check_deltaMul22 a b ha hc k l
    · exact check_deltaMul23 a b ha hc k l
    · exact check_deltaMul30 a b k l
    · exact check_deltaMul31 a b ha hb hc k l
    · exact check_deltaMul32 a b ha hc k l
    · exact check_deltaMul33 a b ha hc k l
  | deltaUnit i j =>
    exact check_deltaUnit a b i j
  | epsMul i j =>
    exact check_epsMul a b i j
  | epsUnit  =>
    exact check_epsUnit a b
  | leftAntipode i j =>
    exact check_leftAntipode a b ha hc i j
  | rightAntipode i j =>
    exact check_rightAntipode a b ha hc i j

private def framed (ha : a^3 = 0) (hb : b^3 = 0) (hc : a^2*b = 2) : Tables 4 R := ⟨tab a b, laws a b ha hb hc⟩

private lemma doubling (t : Tables 4 R) (i : Fin 4) :
    coordinatePower R (TableAlg t) 2 (tableBasis t i) =
    ∑ k, (∑ u, ∑ v, t.val (.delta i u v) * t.val (.mul u v k)) • tableBasis t k := by
  have H := recover_delta (tableBasis t) i
  rw [framedTable_tableBasis] at H
  have hm (u v : Fin 4) := (recover_mul (tableBasis t) u v).symm
  simp only [framedTable_tableBasis] at hm
  rw [coordinatePower, pow_two, AlgHom.convMul_apply, ← H]
  simp only [Fintype.sum_prod_type, map_sum, map_smul, Algebra.TensorProduct.lift_tmul,
    AlgHom.id_apply, hm, Finset.smul_sum, smul_smul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def dbl (a b : R) : Fin 4 → Fin 4 → R :=
  ![![1,0,0,0], ![0,0,a*b^2,b+2*b], ![0,0,0,a], ![0,0,0,0]]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
include ha hc in
private lemma dbl_eq (i k : Fin 4) :
    (∑ u, ∑ v, tab a b (.delta i u v) * tab a b (.mul u v k)) = dbl a b i k := by
  fin_cases i <;> fin_cases k
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]; linear_combination (a*b^2) * ha + (-a^2*b - 1) * hc
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]; linear_combination (b) * hc
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]; linear_combination (2*a*b^2) * ha + (-2*a^2*b - 1) * hc
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]
  · simp [sum4, tab, dbl]; linear_combination (2*b^2) * ha + (-a*b) * hc
  · simp [sum4, tab, dbl]; linear_combination (3*a*b^2) * ha + (-3*a^2*b - 4) * hc

include ha hb hc in
private lemma obstruction (hn : 2*b ≠ 0) : ¬ IsUniversalKillingExponent.{0, 0} 4 4 := by
  intro h
  let t := framed a b ha hb hc
  let B := TableAlg t
  let e := tableBasis t
  let _ : Nontrivial R := ⟨⟨2*b, 0, hn⟩⟩
  let _ : Module.Free R B := Module.Free.of_basis e
  let _ : Module.Finite R B := Module.Finite.of_basis e
  have hr : Module.rankAtStalk (R := R) B = fun _ => 4 := by
    ext p
    rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis e, Fintype.card_fin]
    rfl
  have hk : IsKilledBy R B 4 := h R B hr
  let P := coordinatePower R B 2
  have hP (i : Fin 4) : P (e i) = ∑ k, dbl a b i k • e k := by
    rw [show P (e i) = _ from doubling t i]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (fun r : R => r • e k) (dbl_eq a b ha hc i k)
  have h1 : P (e 1) = (a*b^2) • e 2 + (b+2*b) • e 3 := by
    simpa [sum4, dbl] using hP 1
  have h2 : P (e 2) = a • e 3 := by simpa [sum4, dbl] using hP 2
  have h3 : P (e 3) = 0 := by simpa [sum4, dbl] using hP 3
  have h4 : P (P (e 1)) = (2*b) • e 3 := by
    rw [h1, map_add, map_smul, map_smul, h2, h3, smul_zero, add_zero, smul_smul]
    rw [show a*b^2*a = 2*b by linear_combination b*hc]
  have hz : P (P (e 1)) = 0 := by
    change coordinatePower R B 2 (coordinatePower R B 2 (e 1)) = 0
    rw [coordinatePower_comp]
    change (toConv (AlgHom.id R B) ^ 4).ofConv (e 1) = 0
    unfold IsKilledBy at hk
    rw [hk]
    have he : Coalgebra.counit (R := R) (e 1) = 0 := by
      change framedTable (tableBasis t) (.eps 1) = 0
      rw [framedTable_tableBasis]
      simp [t, framed, tab]
    simp [AlgHom.convOne_def, Algebra.ofId_apply, he]
  apply hn
  have H := congrArg (e.coord 3) (h4.symm.trans hz)
  simpa [Module.Basis.coord_apply] using H

theorem not_four : ¬ IsUniversalKillingExponent.{0, 0} 4 4 := by
  obtain ⟨R, inst, a, b, ha, hb, hc, hn⟩ := base
  let : CommRing R := inst
  exact obstruction a b ha hb hc hn

end
end Witness

/-- Least universal exponent in rank four, with rings and algebras in Type 0. -/
theorem optimal_exponent_four :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 4 m} : Set ℕ) = 8 := by
  let T : Set ℕ := (↑) '' {m | IsUniversalKillingExponent.{0, 0} 4 m}
  have hm : (8 : ℕ) ∈ T := ⟨8, isUniversalKillingExponent_four_eight, rfl⟩
  have hle : sInf T ≤ 8 := csInf_le' hm
  obtain ⟨a, ha, heq⟩ := csInf_mem ⟨8, hm⟩
  have hd : 4 ∣ (a : ℕ) := rank_dvd_universal 4 a ha
  have hp := a.pos
  have hn : (a : ℕ) ≠ 4 := by
    intro h
    have H : a = 4 := Subtype.ext h
    change IsUniversalKillingExponent.{0, 0} 4 a at ha
    rw [H] at ha
    exact Witness.not_four ha
  change sInf T = 8
  omega

end FiniteLocallyFreeGroupSchemeExponent
