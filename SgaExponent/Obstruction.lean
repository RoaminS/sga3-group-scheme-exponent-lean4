module

public import Mathlib

@[expose] public section

/-
Copyright 2026 The Formal Conjectures Authors.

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

open MonoidAlgebra WithConv

universe u v

def IsKilledBy (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    (m : ℕ) : Prop :=
  toConv (AlgHom.id R A) ^ m = 1

/-- A positive integer `m` is a universal killing exponent in rank `n` if every finite locally
free group scheme of rank `n`, over every commutative ring, is killed by `m`.

The hypotheses that `A` is finite and projective over `R`, with constant `rankAtStalk` equal to
`n`, express that the group scheme is finite locally free of rank `n`. -/
def IsUniversalKillingExponent (n m : ℕ+) : Prop :=
  ∀ (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    [Module.Finite R A] [Module.Projective R A],
    Module.rankAtStalk (R := R) A = (fun _ ↦ (n : ℕ)) → IsKilledBy R A m

/-- Coordinate power map, including the augmentation followed by the unit at zero. -/
noncomputable def coordinatePower (R A : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A] (a : ℕ) :
    A →ₐ[R] A := (toConv (AlgHom.id R A)^a).ofConv

end FiniteLocallyFreeGroupSchemeExponent
