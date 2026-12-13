module

public import Mathlib

@[expose] public section

/-
Copyright 2026 The Formal Conjectures Authors and Romain Kocupyr.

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
# Audit Surface (`Challenge.lean`) — Universal Killing Exponents for Finite Locally Free Group Schemes

Statements for `killed_by_rank.variants.{field, reduced_base, commutative}` are copied verbatim
from `google-deepmind/formal-conjectures`
(`FormalConjectures/Paper/FiniteLocallyFreeGroupSchemeExponent.lean`), together with eleven
`optimal_exponent` structural theorems.

## Universe Scope and Mathematical Context

- The three `killed_by_rank.variants.*` theorems are universe-polymorphic (`Type*`, i.e.,
  arbitrary Lean universes `Type u`, `Type v`).
- Following `google-deepmind/formal-conjectures`, the eleven `optimal_exponent.variants.*`
  statements instantiate `IsUniversalKillingExponent.{0, 0}` and therefore directly certify
  universal killing exponents over commutative base rings `R : Type 0` and commutative Hopf
  algebras `A : Type 0`. Mathematically, any universal killing exponent verified on the universal
  framed Hopf ring `FramedRing n : Type 0` transfers to arbitrary Lean universes by Zariski
  localization at prime ideals and specialization along `FramedRing n →+* R_p` (while
  `μₙ = Spec ℚ[ℤ/n]` already lives in `Type 0` and forces `n ∣ m` in every universe); this
  cross-universe transfer is explained in `README.md` and `paper/PAPER_NOTE.pdf` and is not
  separately listed among the comparator-checked declarations below.
- In the mathematical literature, Murty and Zong (2016) proved that every finite locally free
  group scheme of square-free rank `n` is killed by `n`, which together with `μₙ` gives
  `opt(n) = n` for every square-free `n`. The small-rank targets below are
  `opt(1)=1`, `opt(2)=2`, `opt(3)=3` and `opt(4)=8`. We also compare a uniform bound,
  the prime-rank formula, and universal exponents 32 in rank 8 and 27 in rank 9.
- Every theorem below uses a deliberate `sorry` placeholder for comparison with `Solution.lean`.
-/

namespace FiniteLocallyFreeGroupSchemeExponent

open MonoidAlgebra WithConv

universe u v

/-- The group scheme `Spec A` of a commutative Hopf algebra `A` over `R` is killed by `m` when
the `m`-th convolution power of `AlgHom.id R A` is the convolution unit. -/
def IsKilledBy (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    (m : ℕ) : Prop :=
  toConv (AlgHom.id R A) ^ m = 1

/-- A positive integer `m` is a universal killing exponent in rank `n` at universe levels
`(u, v)` if every finite locally free group scheme of rank `n`, over every commutative ring
`R : Type u` with coordinate Hopf algebra `A : Type v`, is killed by `m`.

The hypotheses that `A` is finite and projective over `R`, with constant `rankAtStalk` equal to
`n`, express that the group scheme is finite locally free of rank `n`. The eleven
`optimal_exponent.variants.*` theorems below instantiate this predicate at `.{0, 0}` (`Type 0`),
matching `google-deepmind/formal-conjectures`. -/
def IsUniversalKillingExponent (n m : ℕ+) : Prop :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    [Module.Finite R A] [Module.Projective R A],
    Module.rankAtStalk (R := R) A = (fun _ ↦ (n : ℕ)) → IsKilledBy R A m

/-- Over a field in any Lean universe, every finite group scheme of rank `n` is killed by `n`.
This is [SGA 3], Exp. VIIA, Prop. 8.5. -/
theorem killed_by_rank.variants.field (n : ℕ+) (k : Type*) [Field k] (A : Type*) [CommRing A]
    [HopfAlgebra k A] [Module.Finite k A] (hn : Module.finrank k A = (n : ℕ)) :
    IsKilledBy k A n := by
  sorry

/-- Over a reduced base ring in any Lean universe, every finite locally free group scheme of
rank `n` is killed by `n`. This is [SGA 3], Exp. VIIA, Cor. 8.5.2. -/
theorem killed_by_rank.variants.reduced_base (n : ℕ+) (R : Type*) [CommRing R] [IsReduced R]
    (A : Type*) [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n := by
  sorry

/-- Deligne's theorem: a finite locally free commutative group scheme of rank `n` over any
commutative ring (in any Lean universe) is killed by `n`. See [SGA 3], Exp. VIIA, Rem. 8.5.3
and [TO70], p. 4. -/
theorem killed_by_rank.variants.commutative (n : ℕ+) (R : Type*) [CommRing R] (A : Type*)
    [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A] [Module.Finite R A]
    [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n := by
  sorry

/-- For every rank `n ≥ 1`, there exists `k ≥ 1` such that `n ^ k` is a universal killing
exponent in rank `n` over `Type 0` base rings and Hopf algebras
(`IsUniversalKillingExponent.{0, 0}`). -/
theorem optimal_exponent.variants.exists_power (n : ℕ+) :
    ∃ k : ℕ+, IsUniversalKillingExponent.{0, 0} n (n ^ (k : ℕ)) := by
  sorry

/-- In every rank `n ≥ 1`, the least universal killing exponent over `Type 0` base rings and
Hopf algebras (`IsUniversalKillingExponent.{0, 0}`) is nonzero. -/
theorem optimal_exponent.variants.ne_zero (n : ℕ+) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ≠ 0 := by
  sorry

/-- A prime `p` divides the least universal killing exponent in rank `n` over `Type 0`
(`IsUniversalKillingExponent.{0, 0}`) iff `p ∣ n`. -/
theorem optimal_exponent.variants.prime_dvd_iff (n : ℕ+) (p : ℕ) (hp : p.Prime) :
    p ∣ sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ↔ p ∣ (n : ℕ) := by
  sorry

/-- In rank `1`, the least universal killing exponent over `Type 0`
(`IsUniversalKillingExponent.{0, 0}`) is `1`. -/
theorem optimal_exponent.variants.one :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 1 m} : Set ℕ) = 1 := by
  sorry

/-- In rank `2`, the least universal killing exponent over `Type 0`
(`IsUniversalKillingExponent.{0, 0}`) is `2`. -/
theorem optimal_exponent.variants.two :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 2 m} : Set ℕ) = 2 := by
  sorry

/-- In rank `3`, the least universal killing exponent over `Type 0`
(`IsUniversalKillingExponent.{0, 0}`) is `3`. -/
theorem optimal_exponent.variants.three :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 3 m} : Set ℕ) = 3 := by
  sorry

/-- In rank `4`, the least universal killing exponent over `Type 0`
(`IsUniversalKillingExponent.{0, 0}`) is `8`. -/
theorem optimal_exponent.variants.four :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 4 m} : Set ℕ) = 8 := by
  sorry

/-- A uniform bound over Type 0 for every positive rank. -/
theorem optimal_exponent.variants.explicit_bound (n : ℕ+) :
    IsUniversalKillingExponent.{0, 0} n
      (⟨(n : ℕ).factorial, Nat.factorial_pos _⟩ * n^(n : ℕ)) := by
  sorry

/-- Exact prime ranks over Type 0, including ranks five and seven. -/
theorem optimal_exponent.variants.prime (n : ℕ+) (hp : Nat.Prime n) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) = n := by
  sorry

/-- Universal exponent 32 in rank eight over Type 0. -/
theorem optimal_exponent.variants.eight_upper :
    IsUniversalKillingExponent.{0, 0} 8 32 := by
  sorry

/-- Universal exponent 27 in rank nine over Type 0. -/
theorem optimal_exponent.variants.nine_upper :
    IsUniversalKillingExponent.{0, 0} 9 27 := by
  sorry

/-- Uniform exponent for every prime-square rank. -/
theorem optimal_exponent.variants.prime_square (p : ℕ+) (hp : Nat.Prime p) :
    IsUniversalKillingExponent.{0, 0} (p^2) (p^3) := by
  sorry

/-- Uniform exponent for rank p^(r+1), including r = 0. -/
theorem optimal_exponent.variants.prime_power (p : ℕ+) (hp : Nat.Prime p) (r : ℕ) :
    IsUniversalKillingExponent.{0, 0} (p^(r+1)) (p^(3*r+1)) := by
  sorry

/-- A pure power of the rank with a logarithmic exponent. -/
theorem optimal_exponent.variants.log_bound (n : ℕ+) :
    IsUniversalKillingExponent.{0, 0} n (n ^ (2 * Nat.clog 2 (n : ℕ))) := by
  sorry

end FiniteLocallyFreeGroupSchemeExponent

namespace FiniteLocallyFreeGroupSchemeExponent

theorem optimal_exponent.variants.primary_reduction (n M : ℕ+)
    (h : ∀ d : ℕ, ∀ m : ℕ+, (n : ℕ) = d * (m : ℕ) →
      (∃ p r : ℕ, Nat.Prime p ∧ (m : ℕ) = p^r) →
      ∃ r : ℕ+, IsUniversalKillingExponent.{0, 0} m r ∧ d * (r : ℕ) ∣ (M : ℕ)) :
    IsUniversalKillingExponent.{0, 0} n M := by sorry

theorem optimal_exponent.variants.squarefree (n : ℕ+) (hn : Squarefree (n : ℕ)) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) = n := by sorry

theorem optimal_exponent.variants.six :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 6 m} : Set ℕ) = 6 := by sorry

theorem optimal_exponent.variants.twelve :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 12 m} : Set ℕ) = 24 := by sorry

end FiniteLocallyFreeGroupSchemeExponent
