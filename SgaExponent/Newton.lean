module

public import SgaExponent.Bounds

@[expose] public section

/-
Copyright 2026 Romain Kocupyr.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace FiniteLocallyFreeGroupSchemeExponent
namespace Orbit

open Finset
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ} {x : R} {c t : ℕ → R}

open Polynomial Matrix

lemma det_rows (A B : Mat n R[X]) (h : ∀ i j, derivative (A i j) = B i j) :
    derivative A.det = (B * A.adjugate).trace := by
  classical
  have det (W : Mat n R[X]) : W.det = ∑ σ : Equiv.Perm (Fin n),
      (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, W i (σ i) := by
    rw [← Matrix.det_transpose W, Matrix.det_apply']
    rfl
  rw [det]
  simp only [map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, h, Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.adjugate_apply, det, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k (σ : Equiv.Perm (Fin n)) =>
    B i k * ((↑(Equiv.Perm.sign σ) : ℤ) *
      ∏ j, (A.updateRow i (Pi.single k 1)) j (σ j)))]
  apply Finset.sum_congr rfl
  intro σ _
  have E (k : Fin n) : (∏ j, (A.updateRow i (Pi.single k 1)) j (σ j)) =
      (∏ j ∈ univ.erase i, A j (σ j)) * (Pi.single k 1 : Fin n → R[X]) (σ i) := by
    rw [← prod_erase_mul _ _ (mem_univ i), Matrix.updateRow_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Matrix.updateRow_ne (mem_erase.mp hj).1]
  simp only [E]
  rw [sum_eq_single_of_mem (σ i) (mem_univ _) (by
    intro k _ hne
    simp [Pi.single_eq_of_ne (Ne.symm hne)])]
  rw [Pi.single_eq_same]
  ring

set_option maxHeartbeats 800000 in
lemma newton_matrix (M : Mat n R) {k : ℕ} (hk : k < n) :
    (k:R) * coeffs M k + ∑ i ∈ range k, (M^(i+1)).trace * coeffs M (k-(i+1)) = 0 := by
  classical
  rcases subsingleton_or_nontrivial R with hs|hn
  · exact Subsingleton.elim _ _
  let U := M.map (Polynomial.C : R →+* R[X])
  let A := (1-(X : R[X]) • U).adjugate
  let F (i : ℕ) := (U^i * A).trace
  have der : derivative M.charpolyRev = -F 1 := by
    have d := det_rows (1-(X : R[X]) • U) (-U) (by
      intro i j
      by_cases he : i = j <;> simp [he, U, derivative_mul])
    simpa only [Matrix.neg_mul, Matrix.trace_neg, F, pow_one, A, Matrix.charpolyRev, U] using d
  have E (i : ℕ) : F i = C ((M^i).trace) * M.charpolyRev + X * F (i+1) := by
    have d : A = M.charpolyRev • (1 : Mat n R[X]) + (X : R[X]) • (U*A) := by
      have u := Matrix.mul_adjugate (1-(X : R[X]) • U)
      rw [sub_mul, one_mul, Matrix.smul_mul] at u
      exact sub_eq_iff_eq_add.mp u
    have H := congrArg (fun Z => (U^i * Z).trace) d
    simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_one, ← Matrix.mul_assoc, ← pow_succ, smul_eq_mul] at H
    have ht : (U^i).trace = C (M^i).trace := by
      simp only [U, ← Matrix.map_pow, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
    rw [ht, mul_comm M.charpolyRev] at H
    exact H
  have coeff (m : ℕ) (hm : m ≤ n) : M.charpolyRev.coeff m = coeffs M m := by
    rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin, Polynomial.revAt_le hm]
    rfl
  have formula (m : ℕ) (hm : m < n) (i : ℕ) :
      (F i).coeff m = ∑ j ∈ range (m+1), (M^(i+j)).trace * coeffs M (m-j) := by
    induction m generalizing i with
    | zero =>
      rw [E i, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff 0 (by omega)]
      simp
    | succ m ih =>
      rw [E i, coeff_add, coeff_C_mul, coeff_X_mul, coeff (m+1) hm.le,
        ih (by omega) (i+1), add_comm]
      conv_rhs => rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.add_zero, Nat.sub_zero]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show i+1+j = i+(j+1) by omega]
  cases k with
  | zero => simp
  | succ k =>
    have e := congrArg (fun p : R[X] => p.coeff k) der
    simp only [coeff_derivative, coeff (k+1) hk.le, coeff_neg, formula k (by omega) 1] at e
    simp only [Nat.add_comm 1, Nat.cast_add, Nat.cast_one, Nat.succ_sub_succ_eq_sub] at e ⊢
    linear_combination e

lemma Law.newton (h : Law n x c t) {k : ℕ} (hk : k < n) :
    (k:R)*c k + ∑ i ∈ range k, t (i+1)*c (k-(i+1)) = 0 := by
  obtain ⟨M, rfl, ht⟩ := h.realization
  simp only [ht]
  exact newton_matrix M hk

lemma gcd_factor (h : Law n x c t) {i L : ℕ}
    (hi : ∀ k : ℕ, Nat.gcd i (n^k) ∣ L) : x^i-1 ∣ x^L-1 := by
  obtain ⟨k, hk⟩ := h.period
  let I := Ideal.span ({x^i-1} : Set R)
  let f := Ideal.Quotient.mk I
  have h1 : (f x)^i = 1 := by
    rw [← map_pow, ← map_one f, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h2 : (f x)^(n^k) = 1 := by rw [← map_pow, hk, map_one]
  have h3 := dvd_trans (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
    (orderOf_dvd_of_pow_eq_one h2)) (hi k)
  have he : f (x^L-1) = 0 := by
    rw [map_sub, map_pow, map_one, orderOf_dvd_iff_pow_eq_one.mp h3, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)

lemma small_factor (h : Law n x c t) {i : ℕ} (hi : Nat.Coprime i n) : x^i-1 ∣ x-1 := by
  simpa only [pow_one] using gcd_factor (L := 1) h (i := i)
    (fun k => by rw [(hi.pow_right k).gcd_eq_one])

lemma drop_coprime {a b : ℕ} {y : R} (ha : (a:R)*y = 0) (hb : (b:R)*y = 0)
    (hab : Nat.Coprime a b) : y = 0 := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at h
  have e := congrArg (fun z : ℤ => (z : R)) h
  push_cast at e
  calc
    y = (a:R)*y*(Nat.gcdA a b : R) + (b:R)*y*(Nat.gcdB a b : R) := by
      linear_combination y * e
    _ = 0 := by rw [ha, hb]; ring

lemma translate {u : R} (i j : ℕ) (h : u*(x-1) = 0) : u*(x^i-x^j) = 0 := by
  have d (k : ℕ) : u*(x^k-1) = 0 := cancel_factor h (by
    simpa only [pow_one] using (factor (x := x) (one_dvd k)))
  linear_combination d i - d j

theorem prime_criterion (hp : n.Prime) : Criterion n n := by
  intro S _ y c t h
  have co (i : ℕ) (hi : 0 < i) (hin : i < n) : Nat.Coprime i n :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hin)).symm
  have d (i : ℕ) (hi : 0 < i) (hin : i < n) : t i*(y-1) = 0 :=
    cancel_factor (h.support i) (small_factor h (co i hi hin))
  have e : (n:S)*(y^n-1) = 0 := h.ann _ (by
    intro i hi hin
    rcases hin.eq_or_lt with rfl|hlt
    · exact dvd_refl _
    · exact dvd_trans (small_factor h (co i hi hlt)) (by
        simpa using (factor (x := y) (one_dvd n))))
  have u := h.eliminate (y^n-1) ((n-1).factorial : S) ∅ (by simp) (by simp) (by
    intro i hi hin _
    apply translate
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hi (show i ≤ n-1 by omega)
    have H := congrArg (fun z => z*(y-1)) (h.newton hin)
    simp only [add_mul, sum_mul, mul_assoc] at H
    rw [sum_eq_zero (by
      intro j hj
      have := mem_range.mp hj
      rw [mul_left_comm, d (j+1) (by omega) (by omega), mul_zero]), add_zero] at H
    rw [hq, Nat.cast_mul]
    linear_combination (q:S) * H)
  simp only [card_empty, pow_zero, mul_one] at u
  exact sub_eq_zero.mp (drop_coprime e u (hp.coprime_factorial_of_lt (by have := hp.pos; omega)))

/-- The optimal exponent in every prime rank over Type 0. -/
theorem prime_value (n : ℕ+) (hp : Nat.Prime n) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) = n := by
  let T : Set ℕ := (↑) '' {m | IsUniversalKillingExponent.{0, 0} n m}
  have hm : (n : ℕ) ∈ T := ⟨n, universal n n (prime_criterion hp), rfl⟩
  obtain ⟨a, ha, heq⟩ := csInf_mem ⟨(n : ℕ), hm⟩
  exact le_antisymm (csInf_le' hm) (heq ▸ Nat.le_of_dvd a.pos (rank_dvd_universal n a ha))

end
end Orbit
end FiniteLocallyFreeGroupSchemeExponent
