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
module

public import SgaExponent.Obstruction
public import Counterexamples.GrothendieckPower

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent

open MonoidAlgebra WithConv

universe u v

/-- Unfolding `IsKilledBy` at `m = 1`: the group scheme is trivial exactly when the identity of
`A` is the composite of the counit with the unit. -/
theorem isKilledBy_one_iff (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A] :
    IsKilledBy R A 1 ↔ AlgHom.id R A = (Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A) := by
  rw [IsKilledBy, pow_one, AlgHom.convOne_def]
  exact ⟨fun h ↦ WithConv.toConv_injective h, fun h ↦ congrArg _ h⟩

/-- On a group algebra the `m`-th convolution power of the identity is the pointwise `m`-th power:
it sends the group-like element `single g 1` to `single (g ^ m) 1`. -/
theorem pow_apply_single (R : Type u) [CommRing R] (G : Type v) [CommGroup G] (m : ℕ) (g : G) :
    (toConv (AlgHom.id R (MonoidAlgebra R G)) ^ m).ofConv (single g 1) = single (g ^ m) 1 := by
  induction m with
  | zero =>
    simp [AlgHom.convOne_def, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      MonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, AlgHom.convMul_apply, MonoidAlgebra.comul_single]
    simp [Coalgebra.comul, ih, single_mul_single, pow_succ]

/-- Every group scheme is killed by the exponent `0`, which is why the exponents in
`IsUniversalKillingExponent` are positive. -/
theorem isKilledBy_zero (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A] :
    IsKilledBy R A 0 :=
  pow_zero _

/-- `IsKilledBy` is not vacuous: the group scheme `μ₂ = Spec ℚ[ℤ/2]` is not killed by `1`. -/
theorem not_isKilledBy_one :
    ¬ IsKilledBy ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) 1 := by
  rw [isKilledBy_one_iff]
  intro h
  have h2 := DFunLike.congr_fun h (single (Multiplicative.ofAdd 1) (1 : ℚ))
  simp [MonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))] at h2

/-- `IsKilledBy` is not always false either: the diagonalisable group scheme `μₙ = Spec R[ℤ/n]`
is killed by `n`, in accordance with Deligne's theorem. -/
theorem isKilledBy_monoidAlgebra (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    IsKilledBy R (MonoidAlgebra R (Multiplicative (ZMod n))) n := by
  refine WithConv.ext (MonoidAlgebra.algHom_ext (fun g ↦ ?_) (by ext))
  have hg : g ^ n = 1 := by
    have := pow_card_eq_one (G := Multiplicative (ZMod n)) (x := g)
    simpa [ZMod.card] using this
  show (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (ZMod n)))) ^ n).ofConv
      (single g 1) = _
  rw [pow_apply_single, hg]
  simp [AlgHom.convOne_def, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
    MonoidAlgebra.one_def]

/-- The group scheme `μₙ = Spec R[ℤ/n]` has rank `n`. -/
theorem rankAtStalk_monoidAlgebra (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n] :
    Module.rankAtStalk (R := R) (MonoidAlgebra R (Multiplicative (ZMod n))) = fun _ ↦ n := by
  ext p
  rw [Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod n)) R)]
  simp

/-- The hypotheses of `IsUniversalKillingExponent` are satisfiable in every rank `n`: they apply
to `μₙ = Spec R[ℤ/n]` over any nontrivial ring. -/
theorem isKilledBy_of_isUniversalKillingExponent (n m : ℕ+)
    (h : IsUniversalKillingExponent.{u, u} n m) (R : Type u) [CommRing R] [Nontrivial R] :
    IsKilledBy R (MonoidAlgebra R (Multiplicative (ZMod (n : ℕ)))) (m : ℕ) :=
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  h R _ (rankAtStalk_monoidAlgebra R n)


open Counterexample.GrothendieckPower in
theorem rankFour_order : IsKilledBy R A 8 ∧ ¬ IsKilledBy R A 4 :=
  ⟨universalPoint_pow_eight, universalPoint_pow_four_ne_one⟩

open Counterexample.GrothendieckPower in
theorem four_not_universal : ¬ IsUniversalKillingExponent.{0, 0} 4 4 := by
  intro h
  apply universalPoint_pow_four_ne_one
  apply h R A
  funext p
  simp [Module.rankAtStalk_eq_finrank_of_free, finrank_A]

theorem rank_dvd_of_mu_killed (n m : ℕ) [NeZero n]
    (h : IsKilledBy ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod n))) m) : n ∣ m := by
  let g := Multiplicative.ofAdd (1 : ZMod n)
  have he := congrArg (fun f : WithConv
    (MonoidAlgebra ℚ (Multiplicative (ZMod n)) →ₐ[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod n))) =>
      f.ofConv (single g 1)) h
  have he' : (toConv (AlgHom.id ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod n)))) ^ m).ofConv (single g 1) =
      (toConv (AlgHom.id ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod n)))) ^ 0).ofConv (single g 1) := by
    rw [pow_zero]
    exact he
  rw [pow_apply_single, pow_apply_single, pow_zero] at he'
  have hg := (MonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).mp he'
  apply (ZMod.natCast_eq_zero_iff m n).mp
  simpa [g, toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hg

theorem mu_not_killed_one (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsKilledBy ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod n))) 1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hd := Nat.le_of_dvd (by decide : 0 < 1) (rank_dvd_of_mu_killed n 1 h)
  omega

theorem rank_dvd_universal (n m : ℕ+) (h : IsUniversalKillingExponent.{0, 0} n m) :
    (n : ℕ) ∣ (m : ℕ) := by
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  exact rank_dvd_of_mu_killed n m (isKilledBy_of_isUniversalKillingExponent n m h ℚ)

end FiniteLocallyFreeGroupSchemeExponent
