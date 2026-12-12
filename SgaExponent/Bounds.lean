module

public import SgaExponent.Orbit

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

lemma factor {i L : ℕ} (h : i ∣ L) : x^i-1 ∣ x^L-1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  exact ⟨_, (mul_geom_sum _ _).symm⟩

lemma cancel_factor {u a b : R} (ha : u*a = 0) (h : a ∣ b) : u*b = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [← mul_assoc, ha, zero_mul]

lemma separate (s : Finset ℕ) (H : R) (hd : ∀ i ∈ s, x^i-1 ∣ H)
    (b : R) (w : ℕ → R)
    (h : ∀ j : ℕ, b + ∑ i ∈ s, w i * x^(i*j) = 0) : b * H^s.card = 0 := by
  induction s using Finset.induction_on generalizing b w with
  | empty => simpa using h 0
  | @insert i s hi ih =>
    have e (j : ℕ) := h j
    simp only [sum_insert hi] at e
    have d := ih (fun k hk => hd k (mem_insert_of_mem hk)) (b*(x^i-1))
      (fun k => w k * (x^i-x^k)) (by
        intro j
        have E (k : ℕ) : w k * (x^i-x^k) * x^(k*j) =
            x^i * (w k * x^(k*j)) - w k * x^(k*(j+1)) := by
          rw [Nat.mul_succ, pow_add]
          ring
        simp only [E, sum_sub_distrib, ← mul_sum]
        have e' := e (j+1)
        rw [Nat.mul_succ i, pow_add] at e'
        linear_combination x^i * e j - e')
    obtain ⟨q, hq⟩ := hd i (mem_insert_self ..)
    rw [card_insert_of_notMem hi, pow_succ]
    calc
      _ = b * (x^i-1) * H^s.card * q := by rw [hq]; ring
      _ = 0 := by rw [d, zero_mul]

lemma Law.eliminate (h : Law n x c t) (H a : R)
    (s : Finset ℕ) (hs : s ⊆ Ico 1 n)
    (hd : ∀ i ∈ s, x^i-1 ∣ H)
    (he : ∀ i, 1 ≤ i → i < n → i ∉ s → a * c i * (x^n-x^i) = 0) :
    a * (x^n-1) * H^s.card = 0 := by
  apply separate (x := x) s H hd _ (fun i => a * c i * (x^n-x^i))
  intro j
  have E (i : ℕ) : a*c i*(x^n-x^i)*x^(i*j) =
      a*x^n*(c i*x^(i*j)) - a*(c i*x^(i*(j+1))) := by
    rw [Nat.mul_succ, pow_add]
    ring
  have hsum : ∑ i ∈ range (n+1), a*c i*(x^n-x^i)*x^(i*j) = 0 := by
    simp only [E, sum_sub_distrib, ← mul_sum, h.recurrence, mul_zero, sub_zero]
  have sub : insert 0 s ⊆ range (n+1) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp
    · have := mem_Ico.mp (hs hi)
      simp; omega
  rw [← sum_subset sub (by
    intro i hi hn'
    simp only [mem_insert, not_or] at hn'
    rcases eq_or_ne i n with rfl|h'
    · simp
    · have := mem_range.mp hi
      rw [he i (by omega) (by omega) hn'.2, zero_mul])] at hsum
  have hz : 0 ∉ s := fun hz => by simpa using (mem_Ico.mp (hs hz)).1
  simpa only [sum_insert hz, h.first, pow_zero, Nat.zero_mul, mul_one] using hsum

lemma Law.ann (h : Law n x c t) (H : R)
    (hd : ∀ i : ℕ, 0 < i → i ≤ n → x^i-1 ∣ H) : (n : R)*H = 0 := by
  have e : (∑ i ∈ range (n+1), c i*t i)*H = 0 := by rw [h.trace, zero_mul]
  rw [sum_mul, sum_eq_single_of_mem 0 (by simp) (by
    intro i hi hi'
    have := mem_range.mp hi
    rw [mul_assoc, cancel_factor (h.support i) (hd i (by omega) (by omega)), mul_zero])] at e
  simpa only [h.first, h.dim, one_mul] using e

lemma remainder (y : R) (m : ℕ) : y^2 ∣ (1+y)^m-1-(m:R)*y := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a*(1+y)+m, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination (1+y) * ha

lemma grow (y : R) (ha : (n:R)*y = 0) (k : ℕ) :
    y^(k+1) ∣ (1+y)^(n^k)-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := (1+y)^(n^k)-1
    have d : y ∣ z := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ih
    have e := remainder z n
    rw [cancel_factor ha d, sub_zero, show 1+z = (1+y)^(n^k) by unfold z; ring] at e
    rw [pow_succ n, pow_mul, pow_succ y (k+1)]
    exact dvd_trans (mul_dvd_mul ih d) (by simpa only [sq] using e)

theorem explicit_criterion (n : ℕ) : Criterion n (n.factorial*n^n) := by
  intro S _ y c t h
  let H := y^n.factorial-1
  have hd (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : y^i-1 ∣ H :=
    factor (Nat.dvd_factorial hi hin)
  have e : H^n = 0 := by
    have d := separate (x := y) (Icc 1 n) H (fun i hi =>
      hd i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) 1 c (by
        intro j
        have r := h.recurrence j
        have eq : range (n+1) = insert 0 (Icc 1 n) := by
          ext i
          simp
          omega
        rw [eq, sum_insert (by simp)] at r
        simpa [h.first] using r)
    simpa using d
  have g := grow H (h.ann H hd) n
  rw [pow_succ, e, zero_mul, zero_dvd_iff, show 1+H = y^n.factorial by unfold H; ring] at g
  rw [pow_mul]
  exact sub_eq_zero.mp g

/-- An explicit exponent for all positive ranks over Type 0. -/
theorem explicit_bound (n : ℕ+) :
    IsUniversalKillingExponent.{0, 0} n
      (⟨(n : ℕ).factorial, Nat.factorial_pos _⟩ * n^(n : ℕ)) :=
  universal _ _ (explicit_criterion n)

end
end Orbit
end FiniteLocallyFreeGroupSchemeExponent
