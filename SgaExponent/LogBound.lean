module

public import SgaExponent.SmallPowers

@[expose] public section

/-
Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0
-/

namespace FiniteLocallyFreeGroupSchemeExponent
namespace Orbit

open Finset
noncomputable section
variable {R : Type} [CommRing R] {n p : ℕ} {x : R} {c t : ℕ → R}

/-- Every prime removed from d costs at most one copy of n. -/
lemma short_divisor {d m k : ℕ} (hd : 0 < d) (hle : d ≤ 2^k)
    (h : d ∣ n^m) : d ∣ n^k := by
  induction k generalizing d with
  | zero =>
    rw [pow_zero] at hle
    rw [show d = 1 by omega]
    exact one_dvd _
  | succ k ih =>
    by_cases he : d = 1
    · rw [he]; exact one_dvd _
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd he
    have hqn := hq.dvd_of_dvd_pow (dvd_trans hqd h)
    obtain ⟨u, rfl⟩ := hqd
    have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have hub : u ≤ 2^k := by
      rw [pow_succ'] at hle
      have := le_trans (Nat.mul_le_mul_right u hq.two_le) hle
      omega
    rw [pow_succ']
    exact mul_dvd_mul hqn (ih hu hub (dvd_trans (dvd_mul_left _ _) h))

lemma Law.nil_bound (h : Law n x c t) (H : R)
    (hd : ∀ i : ℕ, 0 < i → i ≤ n → x^i-1 ∣ H) : H^n = 0 := by
  have d := separate (x := x) (Icc 1 n) H (fun i hi =>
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

lemma double_order (y : R) (ha : (n:R)*y = 0) (k : ℕ) :
    y^(2^k) ∣ (1+y)^(n^k)-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z := (1+y)^(n^k)-1
    have d : y ∣ z := dvd_trans (dvd_pow_self _ (by positivity : 2^k ≠ (0:ℕ))) ih
    have e := remainder z n
    rw [cancel_factor ha d, sub_zero, show 1+z = (1+y)^(n^k) by unfold z; ring] at e
    rw [pow_succ n, pow_mul (1+y), pow_succ (2:ℕ), pow_mul y]
    exact dvd_trans (pow_dvd_pow_of_dvd ih 2) e

theorem log_criterion {k : ℕ} (hk : n ≤ 2^k) : Criterion n (n^(k+k)) := by
  intro S _ y c t h
  let H := y^(n^k)-1
  have hd (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : y^i-1 ∣ H := by
    apply gcd_factor h
    intro m
    exact short_divisor (Nat.gcd_pos_of_pos_left _ hi)
      (le_trans (Nat.le_of_dvd hi (Nat.gcd_dvd_left ..)) (hin.trans hk))
      (Nat.gcd_dvd_right ..)
  have he : H^(2^k) = 0 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
    rw [hl, pow_add, h.nil_bound H hd, zero_mul]
  have g := double_order H (h.ann H hd) k
  rw [he, zero_dvd_iff, show 1+H = y^(n^k) by unfold H; ring] at g
  rw [pow_add, pow_mul]
  exact sub_eq_zero.mp g

theorem log_bound (n : ℕ+) :
    IsUniversalKillingExponent.{0, 0} n (n ^ (2 * Nat.clog 2 (n : ℕ))) := by
  apply universal
  rw [PNat.pow_coe, two_mul]
  exact log_criterion (Nat.le_pow_clog (by decide : 1 < 2) _)

end
end Orbit
end FiniteLocallyFreeGroupSchemeExponent
