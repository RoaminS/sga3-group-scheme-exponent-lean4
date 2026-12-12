module

public import SgaExponent
public import SgaExponent.PrimePower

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
/-!
# Proof Surface (`Solution.lean`) — Universal Killing Exponents for Finite Locally Free Group Schemes

Collects the proofs corresponding to the declarations in `Challenge.lean`.
-/

namespace FiniteLocallyFreeGroupSchemeExponent

theorem killed_by_rank.variants.field (n : ℕ+) (k : Type*) [Field k] (A : Type*) [CommRing A]
    [HopfAlgebra k A] [Module.Finite k A] (hn : Module.finrank k A = (n : ℕ)) :
    IsKilledBy k A n :=
  killed_by_rank_field n k A hn

theorem killed_by_rank.variants.reduced_base (n : ℕ+) (R : Type*) [CommRing R] [IsReduced R]
    (A : Type*) [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n :=
  killed_by_rank_reduced_base n R A hn

theorem killed_by_rank.variants.commutative (n : ℕ+) (R : Type*) [CommRing R] (A : Type*)
    [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A] [Module.Finite R A]
    [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n :=
  killed_by_rank_commutative n R A hn

theorem optimal_exponent.variants.exists_power (n : ℕ+) :
    ∃ k : ℕ+, IsUniversalKillingExponent.{0, 0} n (n ^ (k : ℕ)) :=
  exists_universal_power_killing_exponent n

theorem optimal_exponent.variants.ne_zero (n : ℕ+) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ≠ 0 :=
  optimal_exponent_sInf_ne_zero n

theorem optimal_exponent.variants.prime_dvd_iff (n : ℕ+) (p : ℕ) (hp : p.Prime) :
    p ∣ sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ↔ p ∣ (n : ℕ) :=
  optimal_exponent_prime_dvd_iff n p hp

theorem optimal_exponent.variants.one :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 1 m} : Set ℕ) = 1 :=
  optimal_exponent_one

theorem optimal_exponent.variants.two :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 2 m} : Set ℕ) = 2 :=
  optimal_exponent_two

theorem optimal_exponent.variants.three :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 3 m} : Set ℕ) = 3 :=
  optimal_exponent_three

theorem optimal_exponent.variants.four :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 4 m} : Set ℕ) = 8 :=
  optimal_exponent_four

/-- A uniform bound over Type 0 for every positive rank. -/
theorem optimal_exponent.variants.explicit_bound (n : ℕ+) :
    IsUniversalKillingExponent.{0, 0} n
      (⟨(n : ℕ).factorial, Nat.factorial_pos _⟩ * n^(n : ℕ)) :=
  Orbit.explicit_bound n

/-- Exact prime ranks over Type 0, including ranks five and seven. -/
theorem optimal_exponent.variants.prime (n : ℕ+) (hp : Nat.Prime n) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) = n :=
  Orbit.prime_value n hp

/-- Universal exponent 32 in rank eight over Type 0. -/
theorem optimal_exponent.variants.eight_upper :
    IsUniversalKillingExponent.{0, 0} 8 32 :=
  Orbit.upper8

/-- Universal exponent 27 in rank nine over Type 0. -/
theorem optimal_exponent.variants.nine_upper :
    IsUniversalKillingExponent.{0, 0} 9 27 :=
  Orbit.upper9

/-- Uniform exponent for every prime-square rank. -/
theorem optimal_exponent.variants.prime_square (p : ℕ+) (hp : Nat.Prime p) :
    IsUniversalKillingExponent.{0, 0} (p^2) (p^3) := by
  apply Orbit.universal
  simpa only [PNat.pow_coe] using Orbit.prime_square_criterion hp

/-- Uniform exponent for rank p^(r+1), including r = 0. -/
theorem optimal_exponent.variants.prime_power (p : ℕ+) (hp : Nat.Prime p) (r : ℕ) :
    IsUniversalKillingExponent.{0, 0} (p^(r+1)) (p^(3*r+1)) := by
  apply Orbit.universal
  simpa only [PNat.pow_coe] using Orbit.prime_power_criterion hp r

/-- A pure power of the rank with a logarithmic exponent. -/
theorem optimal_exponent.variants.log_bound (n : ℕ+) :
    IsUniversalKillingExponent.{0, 0} n (n ^ (2 * Nat.clog 2 (n : ℕ))) := by
  exact Orbit.log_bound n

end FiniteLocallyFreeGroupSchemeExponent
