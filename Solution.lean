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

/-
Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0
-/
namespace FiniteLocallyFreeGroupSchemeExponent
namespace PrimaryReduction
noncomputable section

/- The private fibre calculations from SgaExponent.FieldPower are reproduced
here to expose the size and the component count simultaneously, keeping the
certified import graph and its existing declarations unchanged. -/
/- Adapted from Left to Solve, PR 4358 (Git blob 02654fca0806b3fc3282225271d36e55c8b7fb72).
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
See licenses/LeftToSolve-LICENSE and licenses/LeftToSolve-NOTICE.
Local changes: shared base change, trace argument, quotient factorization and rank-power bound. -/
open WithConv Coalgebra Bialgebra HopfAlgebra TensorProduct

private lemma ideal_pow_mono {R : Type*} [CommSemiring R] {I J : Ideal R} (hIJ : I ≤ J) :
    ∀ t : ℕ, I ^ t ≤ J ^ t
  | 0 => by simp
  | t + 1 => by rw [pow_succ, pow_succ]; exact Ideal.mul_mono (ideal_pow_mono hIJ t) hIJ

private lemma ideal_sup_pow_le {R : Type*} [CommSemiring R] (I J : Ideal R) :
    ∀ n a b : ℕ, a + b ≤ n + 1 → (I ⊔ J) ^ n ≤ I ^ a ⊔ J ^ b := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hb : b = 0 := by omega
      subst hb; simp
  | succ n ih =>
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [pow_succ', Ideal.sup_mul]
    refine sup_le ?_ ?_
    · have h1 := ih (a - 1) b (by omega)
      refine (Ideal.mul_mono_right h1).trans ?_
      rw [Ideal.mul_sup]
      refine sup_le ?_ (le_sup_of_le_right Ideal.mul_le_right)
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
      exact le_sup_left
    · have h2 := ih a (b - 1) (by omega)
      refine (Ideal.mul_mono_right h2).trans ?_
      rw [Ideal.mul_sup]
      refine sup_le (le_sup_of_le_left Ideal.mul_le_right) ?_
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]
      exact le_sup_right

private lemma exists_le_ker_of_not_mem {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (p : Submodule k M) (x : M) (hx : x ∉ p) :
    ∃ f : M →ₗ[k] k, (∀ y ∈ p, f y = 0) ∧ f x ≠ 0 := by
  have hq : p.mkQ x ≠ 0 := by
    intro h
    exact hx ((Submodule.Quotient.mk_eq_zero p).mp h)
  let b := Module.Basis.ofVectorSpace k (M ⧸ p)
  have hrepr : b.repr (p.mkQ x) ≠ 0 := by
    intro h
    exact hq (b.repr.injective (h.trans (map_zero b.repr).symm))
  have hex : ∃ i, b.repr (p.mkQ x) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr (Finsupp.ext h)
  rcases hex with ⟨i, hi⟩
  refine ⟨(b.coord i).comp p.mkQ, ?_, hi⟩
  intro y hy
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [(Submodule.Quotient.mk_eq_zero p).mpr hy, map_zero]

private lemma sum_smul_counit {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [Coalgebra R A] {a : A} (r : Coalgebra.Repr R a ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.right i) • r.left i = a := by
  have h := congrArg (TensorProduct.rid R A) (Coalgebra.sum_tmul_counit_eq (R := R) r)
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h

private noncomputable def leftTrans {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
  (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g.ofConv)
    (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)

private lemma leftTrans_apply {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) (a : A) :
    leftTrans g a = ∑ i ∈ (ℛ k a).index, (ℛ k a).left i * algebraMap k A (g.ofConv ((ℛ k a).right i)) := by
  dsimp [leftTrans]
  rw [Bialgebra.comulAlgHom_apply, ← (ℛ k a).eq, map_sum]
  simp

private lemma leftTrans_one {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] :
    leftTrans (1 : WithConv (A →ₐ[k] k)) = AlgHom.id k A := by
  ext a
  rw [leftTrans_apply]
  have h : ∑ i ∈ (ℛ k a).index, (ℛ k a).left i *
      algebraMap k A ((1 : WithConv (A →ₐ[k] k)).ofConv ((ℛ k a).right i)) =
      ∑ i ∈ (ℛ k a).index, Coalgebra.counit (R := k) ((ℛ k a).right i) • (ℛ k a).left i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (ℛ k a).left i * algebraMap k A (Coalgebra.counit (R := k) ((ℛ k a).right i)) = _
    rw [Algebra.smul_def, mul_comm]
  rw [h]
  exact sum_smul_counit (ℛ k a)

private lemma leftTrans_mul {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    (g₁ g₂ : WithConv (A →ₐ[k] k)) :
    leftTrans (g₁ * g₂) = (leftTrans g₁).comp (leftTrans g₂) := by
  ext a
  have hlin : ∀ (g : WithConv (A →ₐ[k] k)),
      (leftTrans g).toLinearMap =
        (TensorProduct.rid k A).toLinearMap ∘ₗ (LinearMap.lTensor A g.ofConv.toLinearMap) ∘ₗ
          Coalgebra.comul (R := k) := by
    intro g
    ext x
    simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, leftTrans_apply]
    rw [← (ℛ k x).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.smul_def, mul_comm]
  change (leftTrans (g₁ * g₂)).toLinearMap a =
    ((leftTrans g₁).toLinearMap ∘ₗ (leftTrans g₂).toLinearMap) a
  congr 1
  rw [hlin (g₁ * g₂), hlin g₁, hlin g₂]
  have hco := Coalgebra.coassoc (R := k) (A := A)
  have hcomm : (Coalgebra.comul (R := k) (A := A)) ∘ₗ
      ((TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A g₂.ofConv.toLinearMap) =
      (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
        LinearMap.lTensor (A ⊗[k] A) g₂.ofConv.toLinearMap ∘ₗ
        LinearMap.rTensor A (Coalgebra.comul (R := k) (A := A)) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_smul]
  calc (TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A (g₁ * g₂).ofConv.toLinearMap ∘ₗ
        Coalgebra.comul (R := k)
      = (TensorProduct.rid k A).toLinearMap ∘ₗ
          LinearMap.lTensor A (LinearMap.mul' k k ∘ₗ
            TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
            Coalgebra.comul (R := k)) ∘ₗ
          Coalgebra.comul (R := k) := by rfl
    _ = (TensorProduct.rid k A).toLinearMap ∘ₗ
          LinearMap.lTensor A (LinearMap.mul' k k) ∘ₗ
          LinearMap.lTensor A (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap) ∘ₗ
          LinearMap.lTensor A (Coalgebra.comul (R := k)) ∘ₗ
          Coalgebra.comul (R := k) := by
        simp [LinearMap.lTensor_comp, LinearMap.comp_assoc]
    _ = (TensorProduct.rid k A).toLinearMap ∘ₗ
          LinearMap.lTensor A (LinearMap.mul' k k) ∘ₗ
          LinearMap.lTensor A (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap) ∘ₗ
          (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
          LinearMap.rTensor A (Coalgebra.comul (R := k)) ∘ₗ
          Coalgebra.comul (R := k) := by
        congr 1; congr 1; congr 1
        exact hco.symm
    _ = ((TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A g₁.ofConv.toLinearMap) ∘ₗ
          ((TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
            LinearMap.lTensor (A ⊗[k] A) g₂.ofConv.toLinearMap) ∘ₗ
          LinearMap.rTensor A (Coalgebra.comul (R := k)) ∘ₗ
          Coalgebra.comul (R := k) := by
        simp only [← LinearMap.comp_assoc]
        congr 1; congr 1
        apply TensorProduct.ext'
        intro xy z
        induction xy using TensorProduct.inductionOn with
        | tmul x y =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
            LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
            TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, map_smul]
          rw [mul_smul, smul_comm]
        | add u v ihu ihv => simp [TensorProduct.add_tmul, map_add, ihu, ihv]
    _ = ((TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A g₁.ofConv.toLinearMap) ∘ₗ
          (Coalgebra.comul (R := k) ∘ₗ
            ((TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A g₂.ofConv.toLinearMap)) ∘ₗ
          Coalgebra.comul (R := k) := by
        congr 1
        ext x
        simp only [LinearMap.comp_apply]
        exact LinearMap.congr_fun hcomm.symm (Coalgebra.comul (R := k) x)
    _ = ((TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A g₁.ofConv.toLinearMap ∘ₗ
          Coalgebra.comul (R := k)) ∘ₗ
          ((TensorProduct.rid k A).toLinearMap ∘ₗ LinearMap.lTensor A g₂.ofConv.toLinearMap ∘ₗ
            Coalgebra.comul (R := k)) := by
        simp [LinearMap.comp_assoc]

private noncomputable def leftTransEquiv {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (leftTrans g) (leftTrans g⁻¹)
    (by rw [← leftTrans_mul, mul_inv_cancel, leftTrans_one])
    (by rw [← leftTrans_mul, inv_mul_cancel, leftTrans_one])

private lemma counit_comp_leftTrans {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) :
    (Bialgebra.counitAlgHom k A).comp (leftTrans g) = g.ofConv := by
  ext a
  simp only [AlgHom.comp_apply, leftTrans_apply, map_sum, map_mul, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]
  have h : ∑ i ∈ (ℛ k a).index,
      (Bialgebra.counitAlgHom k A) ((ℛ k a).left i) * g.ofConv ((ℛ k a).right i) =
      g.ofConv (∑ i ∈ (ℛ k a).index,
        Coalgebra.counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.smul_def]
  rw [h, Coalgebra.sum_counit_smul (ℛ k a)]

private lemma comp_convPow {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) (t : ℕ) :
    g.ofConv.comp ((toConv (AlgHom.id k A) ^ t).ofConv) = (g ^ t).ofConv := by
  induction t with
  | zero =>
    ext a
    simp [AlgHom.convOne_def]
  | succ t ih =>
    rw [pow_succ, pow_succ, AlgHom.comp_convMul_distrib]
    congr 1
    rw [ih]
    rfl

-- Every maximal ideal of a finite-dimensional algebra over an algebraically closed field
-- is the kernel of a unique k-algebra hom A →ₐ[k] k.
private lemma algHom_of_maximal {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Module.Finite k A] (M : MaximalSpectrum A) :
    ∃! g : A →ₐ[k] k, RingHom.ker g = M.asIdeal := by
  have : M.asIdeal.IsMaximal := M.isMaximal
  let : Field (A ⧸ M.asIdeal) := Ideal.Quotient.field M.asIdeal
  have : Module.Finite k (A ⧸ M.asIdeal) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k M.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  have hbij : Function.Bijective (algebraMap k (A ⧸ M.asIdeal)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] (A ⧸ M.asIdeal) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ M.asIdeal)) hbij
  let g : A →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M.asIdeal)
  refine ⟨g, ?_, ?_⟩
  · ext x
    simp only [RingHom.mem_ker, g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Ideal.Quotient.mkₐ_eq_mk]
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  · intro g' hg'
    ext x
    have hmem : x - algebraMap k A (g' x) ∈ M.asIdeal := by
      rw [← hg', RingHom.mem_ker]
      simp
    have hgx : g (x - algebraMap k A (g' x)) = 0 := by
      have : RingHom.ker g = M.asIdeal := by
        ext y
        simp only [RingHom.mem_ker, g, AlgHom.comp_apply,
          AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
        rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
      rw [← this] at hmem
      exact hmem
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at hgx
    exact hgx.symm

-- Local finite-dimensional commutative Hopf algebra over an algebraically closed field:
-- In characteristic 0, dim_k A = 1.
-- In characteristic p > 0, dim_k A = p^r for some r.

private lemma point_deriv_exists {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (ε : A →ₐ[k] k) (x : A) (hx : x ∈ RingHom.ker ε) (hx2 : x ∉ (RingHom.ker ε) ^ 2) :
    ∃ D : A →ₗ[k] k, D 1 = 0 ∧ (∀ y ∈ (RingHom.ker ε) ^ 2, D y = 0) ∧ D x = 1 := by
  let S : Submodule k A := Submodule.span k {(1 : A)} ⊔ ((RingHom.ker ε) ^ 2).restrictScalars k
  have hxS : x ∉ S := by
    intro hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨u, hu, v, hv, huv⟩
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    have hε : ε (c • (1 : A) + v) = ε x := congrArg ε huv
    have hvε : ε v = 0 := by
      have hle : (RingHom.ker ε) ^ 2 ≤ RingHom.ker ε := Ideal.pow_le_self (by decide)
      exact hle hv
    rw [map_add, map_smul, map_one, smul_eq_mul, mul_one, hvε, add_zero] at hε
    have hx0 : ε x = 0 := hx
    rw [hx0] at hε
    rw [hε, zero_smul, zero_add] at huv
    rw [huv] at hv
    exact hx2 hv
  obtain ⟨D, hDS, hDx⟩ := exists_le_ker_of_not_mem S x hxS
  refine ⟨(D x)⁻¹ • D, ?_, ?_, ?_⟩
  · simp [LinearMap.smul_apply, hDS _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton 1)))]
  · intro y hy
    simp [LinearMap.smul_apply, hDS _ (Submodule.mem_sup_right hy)]
  · simp [LinearMap.smul_apply, inv_mul_cancel₀ hDx]

private lemma point_deriv_mul {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (ε : A →ₐ[k] k) (D : A →ₗ[k] k) (hD1 : D 1 = 0) (hD2 : ∀ y ∈ (RingHom.ker ε) ^ 2, D y = 0)
    (a b : A) :
    D (a * b) = ε a * D b + D a * ε b := by
  have ha : a - ε a • (1 : A) ∈ RingHom.ker ε := by
    simp [RingHom.mem_ker, Algebra.smul_def]
  have hb : b - ε b • (1 : A) ∈ RingHom.ker ε := by
    simp [RingHom.mem_ker, Algebra.smul_def]
  have hab : (a - ε a • (1 : A)) * (b - ε b • (1 : A)) ∈ (RingHom.ker ε) ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha hb
  have h0 := hD2 _ hab
  have hexp : (a - ε a • (1 : A)) * (b - ε b • (1 : A)) =
      a * b - ε a • b - ε b • a + (ε a * ε b) • (1 : A) := by
    simp only [Algebra.smul_def, mul_one, map_mul]
    ring
  rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hD1, smul_zero, add_zero] at h0
  simp only [smul_eq_mul] at h0
  linear_combination h0

private noncomputable def leftInvDeriv {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    (D : A →ₗ[k] k) : A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ (LinearMap.lTensor A D) ∘ₗ Coalgebra.comul (R := k)

private lemma leftInvDeriv_apply {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    (D : A →ₗ[k] k) (a : A) :
    leftInvDeriv D a = ∑ i ∈ (ℛ k a).index, D ((ℛ k a).right i) • (ℛ k a).left i := by
  dsimp [leftInvDeriv]
  rw [← (ℛ k a).eq, map_sum, map_sum]
  simp

private lemma leftInvDeriv_mul {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    (D : A →ₗ[k] k) (hD1 : D 1 = 0)
    (hD2 : ∀ y ∈ (RingHom.ker (Bialgebra.counitAlgHom k A)) ^ 2, D y = 0)
    (a b : A) :
    leftInvDeriv D (a * b) = a * leftInvDeriv D b + leftInvDeriv D a * b := by
  let r := (ℛ k a).mul (ℛ k b)
  have hrepr : leftInvDeriv D (a * b) = ∑ i ∈ r.index, D (r.right i) • r.left i := by
    dsimp [leftInvDeriv]
    rw [← r.eq, map_sum, map_sum]
    simp
  rw [hrepr]
  simp only [r, Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product]
  have hpt : ∀ i j,
      D ((ℛ k a).right i * (ℛ k b).right j) • ((ℛ k a).left i * (ℛ k b).left j) =
        (Coalgebra.counit (R := k) ((ℛ k a).right i) • (ℛ k a).left i) *
          (D ((ℛ k b).right j) • (ℛ k b).left j) +
        (D ((ℛ k a).right i) • (ℛ k a).left i) *
          (Coalgebra.counit (R := k) ((ℛ k b).right j) • (ℛ k b).left j) := by
    intro i j
    rw [point_deriv_mul (Bialgebra.counitAlgHom k A) D hD1 hD2]
    change (Coalgebra.counit (R := k) ((ℛ k a).right i) * D ((ℛ k b).right j) +
      D ((ℛ k a).right i) * Coalgebra.counit (R := k) ((ℛ k b).right j)) • _ = _
    rw [add_smul, smul_mul_smul_comm, smul_mul_smul_comm]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_smul_counit (ℛ k a), sum_smul_counit (ℛ k b)]
  rw [leftInvDeriv_apply, leftInvDeriv_apply]

private lemma counit_leftInvDeriv {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    (D : A →ₗ[k] k) (a : A) :
    Coalgebra.counit (R := k) (leftInvDeriv D a) = D a := by
  rw [leftInvDeriv_apply, map_sum]
  have h : ∑ i ∈ (ℛ k a).index, Coalgebra.counit (R := k) (D ((ℛ k a).right i) • (ℛ k a).left i) =
      D (∑ i ∈ (ℛ k a).index, Coalgebra.counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [h, Coalgebra.sum_counit_smul (ℛ k a)]

private lemma isUnit_of_counit_ne_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (ε : A →ₐ[k] k) {N : ℕ} (hN : (RingHom.ker ε) ^ N = ⊥) {a : A} (ha : ε a ≠ 0) :
    IsUnit a := by
  have hy : a - ε a • (1 : A) ∈ RingHom.ker ε := by
    simp [RingHom.mem_ker, Algebra.smul_def]
  have hnil : IsNilpotent (a - ε a • (1 : A)) := by
    refine ⟨N, ?_⟩
    have : (a - ε a • (1 : A)) ^ N ∈ (RingHom.ker ε) ^ N := Ideal.pow_mem_pow hy N
    rwa [hN, Ideal.mem_bot] at this
  have hu : IsUnit (ε a • (1 : A)) := by
    rw [Algebra.smul_def, mul_one]
    exact (IsUnit.mk0 (ε a) ha).map (algebraMap k A)
  have heq : a = ε a • (1 : A) + (a - ε a • (1 : A)) := by ring
  rw [heq]
  exact hnil.isUnit_add_left_of_commute hu (Commute.all _ _)

/-- Pair a nonzero cotangent vector with the trace of the normalized invariant derivative. -/
private lemma local_rank_cast_zero {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    [FiniteDimensional k A] {N : ℕ} (hNpos : 0 < N)
    (hN : (RingHom.ker (Bialgebra.counitAlgHom k A)) ^ N = ⊥) (hne : RingHom.ker (Bialgebra.counitAlgHom k A) ≠ ⊥) : (Module.finrank k A : k) = 0 := by
  let 𝔪 := RingHom.ker (Bialgebra.counitAlgHom k A)
  have hlt : 𝔪 ^ 2 ≠ 𝔪 := by
    intro heq
    have hpow : ∀ t : ℕ, 𝔪 ^ (t + 1) = 𝔪 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ih, ← sq, heq]
    have : 𝔪 = ⊥ := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
      rw [← hpow t, hN]
    exact hne this
  have hle : 𝔪 ^ 2 ≤ 𝔪 := Ideal.pow_le_self (by decide)
  have hex : ∃ x ∈ 𝔪, x ∉ 𝔪 ^ 2 := by
    by_contra h
    push Not at h
    exact hlt (le_antisymm hle h)
  rcases hex with ⟨x, hx, hx2⟩
  obtain ⟨D, hD1, hD2, hDx⟩ := point_deriv_exists (Bialgebra.counitAlgHom k A) x hx hx2
  let δ := leftInvDeriv D
  have hδmul : ∀ a b, δ (a * b) = a * δ b + δ a * b := leftInvDeriv_mul D hD1 hD2
  have hδx_unit : IsUnit (δ x) := by
    apply isUnit_of_counit_ne_zero (Bialgebra.counitAlgHom k A) hN
    change Coalgebra.counit (R := k) (leftInvDeriv D x) ≠ 0
    rw [counit_leftInvDeriv, hDx]
    exact one_ne_zero
  let deriv : Derivation k A A := Derivation.mk' δ fun a b => by
    simpa only [smul_eq_mul, mul_comm b (δ a)] using hδmul a b
  exact SgaExponent.finrank_cast_zero_of_unit_derivative deriv x hδx_unit

/-- Over an algebraically closed field of prime characteristic `p`, any finite-dimensional local
commutative Hopf algebra has dimension a power of `p`.

Proof by strong induction on `dim_k A₁`: the Frobenius kernel `K = {a | a^p = 0}` is a Hopf ideal
of `A₁` with `dim (A₁ ⧸ K) = dim B` where `B = {a^p | a ∈ A₁}`, and the monomials `x^α`
(`0 ≤ α_i < p`) in a cotangent basis `x_1, ..., x_s` of `𝔪 / 𝔪^2` form a `B`-basis of `A₁`
(spanning via nilpotence of `𝔪`, independence via invertibility of the Jacobian `(δ_i(x_j))`). -/
private lemma local_finrank_eq_prime_pow (k : Type*) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∀ (d : ℕ) (A₁ : Type*) [CommRing A₁] [HopfAlgebra k A₁] [FiniteDimensional k A₁]
      (N : ℕ), Module.finrank k A₁ = d →
      (RingHom.ker (Bialgebra.counitAlgHom k A₁)) ^ N = ⊥ →
      ∃ r : ℕ, Module.finrank k A₁ = p ^ r := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A₁ _ _ _ N hd hN
    classical
    let ε := Bialgebra.counitAlgHom k A₁
    let 𝔪 := RingHom.ker ε
    have hp_prime : p.Prime := Fact.out
    have hp_pos : 0 < p := hp_prime.pos
    have hp_two : 2 ≤ p := hp_prime.two_le
    let _ : Nontrivial A₁ := Bialgebra.nontrivial k
    let _ : CharP A₁ p := charP_of_injective_algebraMap (algebraMap k A₁).injective p
    by_cases h𝔪 : 𝔪 = ⊥
    · have hinj := (RingHom.injective_iff_ker_eq_bot ε.toRingHom).mpr h𝔪
      let e₁ : A₁ ≃ₐ[k] k := AlgEquiv.ofBijective ε
        ⟨hinj, fun c => ⟨algebraMap k A₁ c, ε.commutes c⟩⟩
      exact ⟨0, by rw [e₁.toLinearEquiv.finrank_eq, Module.finrank_self, pow_zero]⟩
    · -- `N ≥ 1` because `𝔪 ≠ ⊥` and `𝔪^N = ⊥`.
      have hNpos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rw [hN0, pow_zero, Ideal.one_eq_top] at hN
        have h1 : (1 : A₁) ∈ (⊥ : Ideal A₁) := hN ▸ (trivial : (1 : A₁) ∈ (⊤ : Ideal A₁))
        exact one_ne_zero (Ideal.mem_bot.mp h1)
      -- Frobenius ideal `K = ker (a ↦ a^p)`.
      let K : Ideal A₁ := RingHom.ker (frobenius A₁ p)
      have hK_mem (a : A₁) : a ∈ K ↔ a ^ p = 0 := Iff.rfl
      -- `K ≠ ⊥`: take the largest `t` with `𝔪^t ≠ ⊥`.
      have hK_ne : K ≠ ⊥ := by
        have hex : ∃ t, 𝔪 ^ (t + 1) = ⊥ := ⟨N - 1, by rwa [Nat.sub_add_cancel hNpos]⟩
        let t := Nat.find hex
        have ht1 : 𝔪 ^ (t + 1) = ⊥ := Nat.find_spec hex
        have ht0 : 𝔪 ^ t ≠ ⊥ := by
          rcases eq_or_ne t 0 with ht_zero | ht_pos
          · rw [ht_zero, pow_zero, Ideal.one_eq_top]
            intro htop
            have h1 : (1 : A₁) ∈ (⊥ : Ideal A₁) := htop ▸ (trivial : (1 : A₁) ∈ (⊤ : Ideal A₁))
            exact one_ne_zero (Ideal.mem_bot.mp h1)
          · have hlt : t - 1 < t := by omega
            have := Nat.find_min hex hlt
            rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht_pos)] at this
        have ht_ge : 1 ≤ t := by
          by_contra hlt
          have ht_zero : t = 0 := by omega
          rw [ht_zero, zero_add, pow_one] at ht1
          exact h𝔪 ht1
        obtain ⟨z, hz, hz0⟩ : ∃ z ∈ 𝔪 ^ t, z ≠ 0 := by
          by_contra h
          push Not at h
          exact ht0 (le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
        have hzp : z ^ p = 0 := by
          have hmem : z ^ p ∈ (𝔪 ^ t) ^ p := Ideal.pow_mem_pow hz p
          rw [← pow_mul] at hmem
          have hle : 𝔪 ^ (t * p) ≤ 𝔪 ^ (t + 1) := Ideal.pow_le_pow_right (by nlinarith)
          exact Ideal.mem_bot.mp (ht1 ▸ hle hmem)
        intro hKbot
        exact hz0 (Ideal.mem_bot.mp (hKbot ▸ (hK_mem z).mpr hzp))
      -- `frobBar : A₁ ⧸ K →+* A₁` is injective and `frobenius k p`-semilinear.
      let frobBar : A₁ ⧸ K →+* A₁ := Ideal.Quotient.lift K (frobenius A₁ p) (fun _ h => h)
      have hfrobBar_inj : Function.Injective frobBar := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hfrobBar_smul (c : k) (x : A₁ ⧸ K) : frobBar (c • x) = c ^ p • frobBar x := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change (c • a) ^ p = c ^ p • a ^ p
        rw [smul_pow]
      have hroot (c : k) : ∃ r : k, r ^ p = c := IsAlgClosed.exists_pow_nat_eq c hp_pos
      -- Show `K` is a Hopf ideal of `A₁`.
      have hK_counit : ∀ a ∈ K, Coalgebra.counit (R := k) a = 0 := by
        intro a ha
        have h : (ε a) ^ p = 0 := by
          rw [← map_pow, (hK_mem a).mp ha, map_zero]
        exact eq_zero_of_pow_eq_zero h
      let _ : Module.Finite k (A₁ ⧸ K) := Module.Finite.of_surjective
        (Ideal.Quotient.mkₐ k K).toLinearMap Ideal.Quotient.mk_surjective
      have hK_coideal : (K.restrictScalars k).IsCoideal := by
        constructor
        · exact hK_counit
        · intro a ha
          let q : A₁ →ₐ[k] A₁ ⧸ K := Ideal.Quotient.mkₐ k K
          let eQ := Module.finBasis k (A₁ ⧸ K)
          let y : Fin (Module.finrank k (A₁ ⧸ K)) → A₁ :=
            fun i => (Ideal.Quotient.mk_surjective (eQ i)).choose
          have hy (i) : q (y i) = eQ i := (Ideal.Quotient.mk_surjective (eQ i)).choose_spec
          have hfy_ind : LinearIndependent k (fun i => frobBar (eQ i)) := by
            rw [linearIndependent_iff']
            intro s g hsum i hi
            choose r hr using fun j => hroot (g j)
            have h0 : frobBar (∑ j ∈ s, r j • eQ j) = 0 := by
              rw [map_sum]
              simpa only [hfrobBar_smul, hr] using hsum
            have h1 : ∑ j ∈ s, r j • eQ j = 0 := hfrobBar_inj (h0.trans (map_zero frobBar).symm)
            have hri : r i = 0 := linearIndependent_iff'.mp eQ.linearIndependent s r h1 i hi
            rw [← hr i, hri, zero_pow hp_pos.ne']
          -- Build a `k`-linear retraction `ρ : A₁ →ₗ[k] A₁ ⧸ K` sending `frobBar (eQ i) ↦ eQ i`.
          let W : Submodule k A₁ := Submodule.span k (Set.range fun i => frobBar (eQ i))
          let bW : Module.Basis (Fin (Module.finrank k (A₁ ⧸ K))) k W :=
            Module.Basis.span hfy_ind
          have hbW (i) : (bW i).1 = frobBar (eQ i) := congrArg Subtype.val (Module.Basis.span_apply hfy_ind i)
          obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
          let ρ : A₁ →ₗ[k] (A₁ ⧸ K) := (bW.constr k eQ).comp (Submodule.projectionOnto W W' hWW')
          have hρ (i) : ρ (frobBar (eQ i)) = eQ i := by
            have hmem : frobBar (eQ i) = (bW i).1 := (hbW i).symm
            rw [hmem]
            change bW.constr k eQ (Submodule.projectionOnto W W' hWW' (bW i).1) = eQ i
            rw [Submodule.projectionOnto_apply_left]
            simp
          let t : A₁ ⊗[k] A₁ := Coalgebra.comul (R := k) a
          let qt : (A₁ ⧸ K) ⊗[k] (A₁ ⧸ K) := Algebra.TensorProduct.map q q t
          let e2 := eQ.tensorProduct eQ
          let lift_qt : A₁ ⊗[k] A₁ := ∑ ij, e2.repr qt ij • (y ij.1 ⊗ₜ[k] y ij.2)
          have hqlift : Algebra.TensorProduct.map q q lift_qt = qt := by
            simp only [lift_qt, map_sum, map_smul, Algebra.TensorProduct.map_tmul, hy]
            have hterm : ∀ ij, e2.repr qt ij • (eQ ij.1 ⊗ₜ[k] eQ ij.2) = e2.repr qt ij • e2 ij :=
              fun ⟨_, _⟩ => by simp [e2]
            simp_rw [hterm]
            exact e2.sum_repr qt
          have hdiff_ker : Algebra.TensorProduct.map q q (t - lift_qt) = 0 := by
            rw [map_sub, hqlift, sub_self]
          let sec : (A₁ ⧸ K) →ₗ[k] A₁ := eQ.constr k y
          have hqsec (x : A₁ ⧸ K) : q (sec x) = x := by
            have hlin : q.toLinearMap.comp sec = LinearMap.id :=
              eQ.ext fun i => by simp [sec, hy]
            exact LinearMap.congr_fun hlin x
          have hsec_diff (u : A₁) : (u - sec (q u)) ^ p = 0 := by
            rw [← hK_mem]
            exact Ideal.Quotient.eq_zero_iff_mem.mp (by change q (u - sec (q u)) = 0; rw [map_sub, hqsec, sub_self])
          have hnt2 : Nontrivial (A₁ ⊗[k] A₁) := ⟨⟨1, 0, fun h => (one_ne_zero : (1 : A₁) ≠ 0) (by
            have hm := congrArg (LinearMap.mul' k A₁) h
            simp [Algebra.TensorProduct.one_def] at hm)⟩⟩
          let _ : CharP (A₁ ⊗[k] A₁) p :=
            charP_of_injective_algebraMap (algebraMap k (A₁ ⊗[k] A₁)).injective p
          have hker_pow (w : A₁ ⊗[k] A₁) (hw : Algebra.TensorProduct.map q q w = 0) :
              w ^ p = 0 := by
            let P : A₁ →ₗ[k] A₁ := sec.comp q.toLinearMap
            let diffMap : (A₁ ⊗[k] A₁) →ₗ[k] (A₁ ⊗[k] A₁) :=
              LinearMap.id - TensorProduct.map P P
            have hw_eq : w = diffMap w := by
              have hPP : TensorProduct.map P P w =
                  (TensorProduct.map sec sec) (Algebra.TensorProduct.map q q w) := by
                change (TensorProduct.map (sec ∘ₗ q.toLinearMap) (sec ∘ₗ q.toLinearMap)) w =
                  ((TensorProduct.map sec sec) ∘ₗ (TensorProduct.map q.toLinearMap q.toLinearMap)) w
                rw [TensorProduct.map_comp]
              simp only [diffMap, LinearMap.sub_apply, LinearMap.id_apply, hPP, hw, map_zero, sub_zero]
            suffices hgen : ∀ z : A₁ ⊗[k] A₁, (diffMap z) ^ p = 0 by
              rw [hw_eq]; exact hgen w
            intro z
            induction z using TensorProduct.inductionOn with
            | add z₁ z₂ ih₁ ih₂ =>
              rw [map_add, add_pow_char, ih₁, ih₂, add_zero]
            | tmul u v =>
              have hsplit : diffMap (u ⊗ₜ[k] v) =
                  (u - P u) ⊗ₜ[k] v + P u ⊗ₜ[k] (v - P v) := by
                simp only [diffMap, LinearMap.sub_apply, LinearMap.id_apply, TensorProduct.map_tmul,
                  TensorProduct.sub_tmul, TensorProduct.tmul_sub]
                abel
              rw [hsplit, add_pow_char, Algebra.TensorProduct.tmul_pow,
                Algebra.TensorProduct.tmul_pow]
              have hu : (u - P u) ^ p = 0 := hsec_diff u
              have hv : (v - P v) ^ p = 0 := hsec_diff v
              rw [hu, hv, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
          have htp : t ^ p = 0 := by
            change (Bialgebra.comulAlgHom k A₁ a) ^ p = 0
            rw [← map_pow, (hK_mem a).mp ha, map_zero]
          have hlift_p : lift_qt ^ p = 0 := by
            have h1 := hker_pow (t - lift_qt) hdiff_ker
            rw [sub_pow_char, htp, zero_sub, neg_eq_zero] at h1
            exact h1
          have hsum_pow
              (S : Finset (Fin (Module.finrank k (A₁ ⧸ K)) × Fin (Module.finrank k (A₁ ⧸ K))))
              (f : Fin (Module.finrank k (A₁ ⧸ K)) × Fin (Module.finrank k (A₁ ⧸ K)) → A₁ ⊗[k] A₁) :
              (∑ x ∈ S, f x) ^ p = ∑ x ∈ S, (f x) ^ p := by
            induction S using Finset.induction_on with
            | empty => simp [zero_pow hp_pos.ne']
            | insert x S hx ihS =>
              rw [Finset.sum_insert hx, add_pow_char, ihS, Finset.sum_insert hx]
          have hexp :
              lift_qt ^ p =
              ∑ ij, (e2.repr qt ij) ^ p • (frobBar (eQ ij.1) ⊗ₜ[k] frobBar (eQ ij.2)) := by
            dsimp [lift_qt]
            rw [hsum_pow]
            refine Finset.sum_congr rfl fun ij _ => ?_
            rw [smul_pow, Algebra.TensorProduct.tmul_pow]
            have hfy (i) : y i ^ p = frobBar (eQ i) := by
              rw [← hy i]; rfl
            rw [hfy, hfy]
          rw [hexp] at hlift_p
          have hρ0 := congrArg (TensorProduct.map ρ ρ) hlift_p
          rw [map_zero, map_sum] at hρ0
          have hρsum : ∑ ij, (e2.repr qt ij) ^ p • e2 ij = 0 := by
            have hterm2 : ∀ ij, (e2.repr qt ij) ^ p • (eQ ij.1 ⊗ₜ[k] eQ ij.2) = (e2.repr qt ij) ^ p • e2 ij :=
              fun ⟨_, _⟩ => by simp [e2]
            simpa only [map_smul, TensorProduct.map_tmul, hρ, hterm2] using hρ0
          have hcoeff_zero : ∀ ij, e2.repr qt ij = 0 := by
            intro ij
            have hcp := Fintype.linearIndependent_iff.mp e2.linearIndependent (fun x => (e2.repr qt x) ^ p) hρsum ij
            exact eq_zero_of_pow_eq_zero hcp
          change qt = 0
          rw [← e2.sum_repr qt]
          refine Finset.sum_eq_zero fun ij _ => ?_
          rw [hcoeff_zero ij, zero_smul]
      have hK_hopf : K.IsHopfIdeal k :=
        { antipode_mem := fun a ha => by
            change (HopfAlgebra.antipodeAlgHom k A₁ a) ^ p = 0
            rw [← map_pow, (hK_mem a).mp ha, map_zero] }
      -- `A₁ ⧸ K` is a strictly smaller finite-dimensional local Hopf algebra over `k`.
      have hdim_lt : Module.finrank k (A₁ ⧸ K) < d := by
        have hadd := Submodule.finrank_quotient_add_finrank (K.restrictScalars k)
        change Module.finrank k (A₁ ⧸ K) + Module.finrank k (K.restrictScalars k) = Module.finrank k A₁ at hadd
        have hKpos : 0 < Module.finrank k (K.restrictScalars k) := by
          have hlt : (⊥ : Submodule k A₁) < K.restrictScalars k :=
            (Submodule.restrictScalars_lt k).mpr (bot_lt_iff_ne_bot.mpr hK_ne)
          simpa using Submodule.finrank_lt_finrank_of_lt hlt
        omega
      have hQ_nil : (RingHom.ker (Bialgebra.counitAlgHom k (A₁ ⧸ K))) ^ N = ⊥ := by
        have hker : RingHom.ker (Bialgebra.counitAlgHom k (A₁ ⧸ K)) =
            Ideal.map (Ideal.Quotient.mk K) 𝔪 := by
          ext x
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
          constructor
          · intro ha; exact ⟨a, ha, rfl⟩
          · rintro ⟨b, hb, hba⟩
            have hdiff : b - a ∈ K := Ideal.Quotient.eq.mp hba
            have hle : K ≤ 𝔪 := hK_counit
            have haI : a ∈ 𝔪 := by
              have := sub_mem hb (hle hdiff)
              simpa using this
            exact haI
        rw [hker, ← Ideal.map_pow, hN, Ideal.map_bot]
      obtain ⟨r₀, hr₀⟩ := ih (Module.finrank k (A₁ ⧸ K)) hdim_lt (A₁ ⧸ K) N rfl hQ_nil
      -- Define the Frobenius subalgebra `B = {a^p | a ∈ A₁}` as a `Subalgebra k A₁`.
      let B : Subalgebra k A₁ :=
        { carrier := Set.range (fun a : A₁ => a ^ p)
          mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, mul_pow a b p⟩
          one_mem' := ⟨1, one_pow p⟩
          add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, add_pow_char a b p⟩
          zero_mem' := ⟨0, zero_pow hp_pos.ne'⟩
          algebraMap_mem' := fun c => by
            obtain ⟨r, hr⟩ := hroot c
            exact ⟨algebraMap k A₁ r, by dsimp; rw [← map_pow, hr]⟩ }
      have hfinB : Module.finrank k B = p ^ r₀ := by
        let eQ := Module.finBasis k (A₁ ⧸ K)
        have hB_ind : LinearIndependent k (fun i => (⟨frobBar (eQ i), by
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eQ i)
            exact ⟨a, by rw [← ha]; rfl⟩⟩ : B)) := by
          rw [linearIndependent_iff']
          intro s g hsum i hi
          choose r hr using fun j => hroot (g j)
          have hval := congrArg Subtype.val hsum
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at hval
          have h0 : frobBar (∑ j ∈ s, r j • eQ j) = 0 := by
            rw [map_sum]
            simpa only [hfrobBar_smul, hr] using hval
          have h1 : ∑ j ∈ s, r j • eQ j = 0 := hfrobBar_inj (h0.trans (map_zero frobBar).symm)
          have hri : r i = 0 := linearIndependent_iff'.mp eQ.linearIndependent s r h1 i hi
          rw [← hr i, hri, zero_pow hp_pos.ne']
        have hB_span : ⊤ ≤ Submodule.span k (Set.range (fun i => (⟨frobBar (eQ i), by
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eQ i)
            exact ⟨a, by rw [← ha]; rfl⟩⟩ : B))) := by
          intro ⟨y, a, ha⟩ _
          have hqa := (eQ.sum_repr (Ideal.Quotient.mk K a)).symm
          have hfy : y = ∑ i, (eQ.repr (Ideal.Quotient.mk K a) i) ^ p • frobBar (eQ i) := by
            rw [← ha]
            change frobBar (Ideal.Quotient.mk K a) = _
            conv_lhs => rw [hqa]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => hfrobBar_smul _ _
          have hsub : (⟨y, a, ha⟩ : B) =
              ∑ i, (eQ.repr (Ideal.Quotient.mk K a) i) ^ p •
                (⟨frobBar (eQ i), by
                  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (eQ i)
                  exact ⟨u, by rw [← hu]; rfl⟩⟩ : B) := by
            ext
            simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hfy
          rw [hsub]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        let bB : Module.Basis (Fin (Module.finrank k (A₁ ⧸ K))) k B := Module.Basis.mk hB_ind hB_span
        rw [Module.finrank_eq_card_basis bB, Fintype.card_fin, hr₀]
      -- Pick a cotangent basis `x : Fin s → A₁` of `𝔪 / 𝔪^2` and dual left-invariant derivations `δ_i`.
      let Q2 := (𝔪.restrictScalars k) ⧸ ((𝔪 ^ 2).restrictScalars k).comap (𝔪.restrictScalars k).subtype
      let _ : Module.Finite k Q2 := Module.Finite.of_surjective
        (Submodule.mkQ _ ) (Submodule.mkQ_surjective _)
      let s := Module.finrank k Q2
      let bQ2 : Module.Basis (Fin s) k Q2 := Module.finBasis k Q2
      let xSub : Fin s → 𝔪.restrictScalars k := fun i => (Submodule.mkQ_surjective _ (bQ2 i)).choose
      have hxSub (i : Fin s) : Submodule.mkQ _ (xSub i) = bQ2 i :=
        (Submodule.mkQ_surjective _ (bQ2 i)).choose_spec
      let x : Fin s → A₁ := fun i => (xSub i).1
      have hx_mem (i : Fin s) : x i ∈ 𝔪 := (xSub i).2
      -- Projection `A₁ →ₗ[k] Q2`: `a ↦ mkQ (a - ε(a) • 1)`.
      let projM : A₁ →ₗ[k] 𝔪.restrictScalars k :=
        { toFun := fun a => ⟨a - ε a • (1 : A₁), by simp [𝔪, ε, Algebra.smul_def]⟩
          map_add' := fun a b => by ext; simp [add_smul]; ring
          map_smul' := fun r a => by ext; simp [mul_smul, smul_sub] }
      let projQ2 : A₁ →ₗ[k] Q2 := (Submodule.mkQ _).comp projM
      have hprojQ2_one : projQ2 1 = 0 := by
        change Submodule.mkQ _ (projM 1) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change (1 : A₁) - ε 1 • (1 : A₁) ∈ 𝔪 ^ 2
        simp [ε]
      have hprojQ2_sq (y : A₁) (hy : y ∈ 𝔪 ^ 2) : projQ2 y = 0 := by
        have hy1 : y ∈ 𝔪 := Ideal.pow_le_self (by decide) hy
        have hye : ε y = 0 := hy1
        change Submodule.mkQ _ (projM y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change y - ε y • (1 : A₁) ∈ 𝔪 ^ 2
        simpa [hye] using hy
      have hprojQ2_x (j : Fin s) : projQ2 (x j) = bQ2 j := by
        have hxj : ε (x j) = 0 := hx_mem j
        have heq : projM (x j) = xSub j := by
          ext; simp [projM, x, hxj]
        change Submodule.mkQ _ (projM (x j)) = bQ2 j
        rw [heq, hxSub]
      let D (i : Fin s) : A₁ →ₗ[k] k := (bQ2.coord i).comp projQ2
      have hD1 (i : Fin s) : D i 1 = 0 := by simp [D, hprojQ2_one]
      have hD2 (i : Fin s) (y : A₁) (hy : y ∈ 𝔪 ^ 2) : D i y = 0 := by simp [D, hprojQ2_sq y hy]
      have hDx (i j : Fin s) : D i (x j) = if i = j then 1 else 0 := by
        simp only [D, LinearMap.comp_apply, hprojQ2_x, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
        by_cases h : i = j <;> simp [h, eq_comm]
      let δ (i : Fin s) : Derivation k A₁ A₁ :=
        Derivation.mk' (leftInvDeriv (D i)) fun a b => by
          simpa only [smul_eq_mul, mul_comm b (leftInvDeriv (D i) a)] using
            leftInvDeriv_mul (D i) (hD1 i) (hD2 i) a b
      have hδ_B (i : Fin s) (b : B) : δ i b.1 = 0 := by
        rcases b.2 with ⟨a, ha⟩
        rw [← ha, Derivation.leibniz_pow]
        simp
      -- The Jacobian matrix `J i j = δ i (x j)` is invertible over `A₁`.
      let J : Matrix (Fin s) (Fin s) A₁ := fun i j => δ i (x j)
      have hJ_unit : IsUnit J := by
        rw [Matrix.isUnit_iff_isUnit_det]
        apply isUnit_of_counit_ne_zero ε hN
        have hdet : ε J.det = (ε.toRingHom.mapMatrix J).det := RingHom.map_det ε.toRingHom J
        rw [hdet]
        have hmap1 : ε.toRingHom.mapMatrix J = 1 := by
          ext i j
          change Coalgebra.counit (R := k) (leftInvDeriv (D i) (x j)) = (1 : Matrix (Fin s) (Fin s) k) i j
          rw [counit_leftInvDeriv, hDx i j, Matrix.one_apply]
        rw [hmap1, Matrix.det_one]
        exact one_ne_zero
      -- Monomials `mon α = ∏ j, x j ^ (α j : ℕ)` for `α : Fin s → Fin p` form a `B`-basis of `A₁`.
      let mon (α : Fin s → Fin p) : A₁ := ∏ j : Fin s, x j ^ (α j : ℕ)
      -- 1. Spanning over `B`.
      have hmon_span : ⊤ ≤ Submodule.span B (Set.range mon) := by
        let M : Submodule B A₁ := Submodule.span B (Set.range mon)
        have hM_one : (1 : A₁) ∈ M := by
          have h0 : mon (fun _ => ⟨0, hp_pos⟩) = 1 := by simp [mon]
          rw [← h0]
          exact Submodule.subset_span ⟨_, rfl⟩
        have hM_mul_x (j : Fin s) (a : A₁) (ha : a ∈ M) : x j * a ∈ M := by
          refine Submodule.span_induction (p := fun u _ => x j * u ∈ M) ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨α, rfl⟩
            by_cases hlt : (α j : ℕ) + 1 < p
            · let α' : Fin s → Fin p := Function.update α j ⟨(α j : ℕ) + 1, hlt⟩
              have heq : x j * mon α = mon α' := by
                dsimp [mon, α']
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
                congr 1
                · simp [pow_succ']
                · refine Finset.prod_congr rfl fun l hl => ?_
                  have hne : l ≠ j := Finset.ne_of_mem_erase hl
                  simp [hne]
              rw [heq]
              exact Submodule.subset_span ⟨α', rfl⟩
            · have hlast : (α j : ℕ) + 1 = p := by have := (α j).isLt; omega
              let α' : Fin s → Fin p := Function.update α j ⟨0, hp_pos⟩
              let bx : B := ⟨x j ^ p, ⟨x j, rfl⟩⟩
              have heq : x j * mon α = bx • mon α' := by
                change x j * (∏ l, x l ^ (α l : ℕ)) = (x j ^ p) * (∏ l, x l ^ (α' l : ℕ))
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
                have h0 : x j ^ (α' j : ℕ) = 1 := by simp [α']
                rw [h0, one_mul]
                congr 1
                · rw [← pow_succ', hlast]
                · refine Finset.prod_congr rfl fun l hl => ?_
                  have hne : l ≠ j := Finset.ne_of_mem_erase hl
                  simp [α', hne]
              rw [heq]
              exact Submodule.smul_mem M bx (Submodule.subset_span ⟨α', rfl⟩)
          · simp
          · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem M ihu ihv
          · intro b u _ ihu
            change x j * (b.1 * u) ∈ M
            rw [mul_left_comm]
            exact Submodule.smul_mem M b ihu
        have hM_smul_k (c : k) (a : A₁) (ha : a ∈ M) : c • a ∈ M := by
          let cb : B := ⟨algebraMap k A₁ c, B.algebraMap_mem c⟩
          rw [Algebra.smul_def]
          exact Submodule.smul_mem M cb ha
        -- Every `y ∈ 𝔪` can be written `y = ∑ c_j • x_j + r` with `r ∈ 𝔪^2`.
        have h𝔪_decomp (y : A₁) (hy : y ∈ 𝔪) :
            ∃ (c : Fin s → k) (r : A₁), r ∈ 𝔪 ^ 2 ∧ y = (∑ j, c j • x j) + r := by
          let ysub : 𝔪.restrictScalars k := ⟨y, hy⟩
          let c : Fin s → k := fun j => bQ2.repr (Submodule.mkQ _ ysub) j
          have hsum_mem : ∑ j, c j • x j ∈ 𝔪 :=
            Ideal.sum_mem _ fun j _ => by
              rw [Algebra.smul_def]
              exact Ideal.mul_mem_left _ _ (hx_mem j)
          refine ⟨c, y - ∑ j, c j • x j, ?_, by ring⟩
          let M2 : Submodule k (𝔪.restrictScalars k) :=
            ((𝔪 ^ 2).restrictScalars k).comap (𝔪.restrictScalars k).subtype
          have hq : Submodule.mkQ M2 (⟨y - ∑ j, c j • x j, sub_mem hy hsum_mem⟩ : 𝔪.restrictScalars k) = 0 := by
            have h1 : Submodule.mkQ M2 ysub = ∑ j, c j • Submodule.mkQ M2 (xSub j) := by
              have hxM2 (j : Fin s) : Submodule.mkQ M2 (xSub j) = bQ2 j := hxSub j
              simp_rw [hxM2]
              exact (bQ2.sum_repr (Submodule.mkQ M2 ysub)).symm
            have h2 : (⟨y - ∑ j, c j • x j, sub_mem hy hsum_mem⟩ : 𝔪.restrictScalars k) =
                ysub - ∑ j, c j • xSub j := by
              ext; simp [ysub, x, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
            rw [h2, map_sub, map_sum]
            simp_rw [map_smul]
            rw [h1, sub_self]
          exact (Submodule.Quotient.mk_eq_zero M2).mp hq
        have hM_mul_𝔪 (y : A₁) (hy : y ∈ 𝔪) : ∀ t : ℕ, (∀ u ∈ 𝔪 ^ (t + 1), u ∈ M) →
            (∀ u ∈ 𝔪 ^ t, u ∈ M) → ∀ u ∈ 𝔪 ^ t, y * u ∈ M := by
          intro t ht1 ht u hu
          obtain ⟨c, r, hr, rfl⟩ := h𝔪_decomp y hy
          rw [add_mul, Finset.sum_mul]
          refine Submodule.add_mem M (Submodule.sum_mem M fun j _ => ?_) ?_
          · rw [smul_mul_assoc]
            exact hM_smul_k (c j) _ (hM_mul_x j u (ht u hu))
          · exact ht1 (r * u) (by
              have hle : 𝔪 ^ 2 * 𝔪 ^ t ≤ 𝔪 ^ (t + 1) := by
                rw [← pow_add]
                exact Ideal.pow_le_pow_right (by omega)
              exact hle (Ideal.mul_mem_mul hr hu))
        have hpow_mem : ∀ k_step : ℕ, ∀ u ∈ 𝔪 ^ (N - k_step), u ∈ M := by
          intro k_step
          induction k_step with
          | zero =>
            intro u hu
            rw [Nat.sub_zero, hN, Ideal.mem_bot] at hu
            rw [hu]; exact M.zero_mem
          | succ k_step ih =>
            by_cases hk : k_step < N
            · have hsub : N - (k_step + 1) + 1 = N - k_step := by omega
              intro u hu
              rcases eq_or_ne (N - (k_step + 1)) 0 with h0 | hpos
              · rw [h0] at hu hsub
                -- Wait: we only need `𝔪 ^ j ⊆ M` for `j ≥ 1`, and for `j = 0`, `A₁ = k·1 + 𝔪`.
                have hu1 : u - ε u • (1 : A₁) ∈ 𝔪 := by simp [𝔪, ε, Algebra.smul_def]
                have h1 : u - ε u • (1 : A₁) ∈ M := by
                  rw [← hsub, zero_add, pow_one] at ih
                  exact ih _ hu1
                have h2 : ε u • (1 : A₁) ∈ M := hM_smul_k (ε u) 1 hM_one
                have : u = (u - ε u • (1 : A₁)) + ε u • (1 : A₁) := by ring
                rw [this]; exact Submodule.add_mem M h1 h2
              · -- `j := N - (k_step + 1) ≥ 1`, so `𝔪^j = 𝔪 * 𝔪^(j-1)`? Even simpler:
                -- write `u ∈ 𝔪^j` using `Ideal.pow_succ'` and `Submodule.mul_induction_on`!
                have hj : N - (k_step + 1) = (N - (k_step + 1) - 1) + 1 := by omega
                have h1 : ∀ w ∈ 𝔪 ^ (N - k_step), w ∈ M := ih
                -- Induct on `u ∈ 𝔪^j` using `𝔪_decomp`: every generator `y₁ * ... * y_j` lies in `M`!
                have hprod_mem : ∀ m : ℕ, N - (k_step + 1) ≤ m → ∀ w ∈ 𝔪 ^ m, w ∈ M := by
                  intro m hm
                  by_cases hgt : N - k_step ≤ m
                  · intro w hw
                    exact ih w (Ideal.pow_le_pow_right hgt hw)
                  · have hmeq : m = N - (k_step + 1) := by omega
                    subst hmeq
                    -- Show every `w ∈ 𝔪 ^ m` with `m ≥ 1` is in `M` since `𝔪^(m+1) ⊆ M`!
                    have hgen : ∀ v ∈ 𝔪 ^ (N - (k_step + 1)), v ∈ M := by
                      -- `𝔪^m = 𝔪 * 𝔪^(m-1)` → actually prove directly by induction on `m` for `∏` of `m` elements of `𝔪` modulo `𝔪^(m+1)`!
                      have hstep : ∀ (r : ℕ),
                          (∀ w ∈ 𝔪 ^ (r + 1), w ∈ M) →
                          (∀ a ∈ 𝔪, ∀ b ∈ 𝔪 ^ r, a * b ∈ M) →
                          ∀ w ∈ 𝔪 ^ (r + 1), w ∈ M := fun _ h _ => h
                      -- Directly: `Submodule.smul_induction_on` on `𝔪 ^ m = 𝔪 * 𝔪 ^ (m-1)`?
                      -- Simpler: prove for EVERY `q : ℕ` that `∀ w ∈ 𝔪 ^ q, ∃ v ∈ M, w - v ∈ 𝔪 ^ (q + 1)`!
                      have happrox : ∀ q : ℕ, ∀ w ∈ 𝔪 ^ q, ∃ v ∈ M, w - v ∈ 𝔪 ^ (q + 1) := by
                        intro q
                        induction q with
                        | zero =>
                          intro w _
                          refine ⟨ε w • (1 : A₁), hM_smul_k (ε w) 1 hM_one, ?_⟩
                          simp [𝔪, ε, Algebra.smul_def]
                        | succ q ihq =>
                          intro w hw
                          rw [pow_succ'] at hw
                          refine Submodule.mul_induction_on hw ?_ ?_
                          · intro y hy z hz
                            obtain ⟨c, r, hr, rfl⟩ := h𝔪_decomp y hy
                            obtain ⟨v, hvM, hzv⟩ := ihq z hz
                            refine ⟨∑ j, c j • (x j * v),
                              Submodule.sum_mem M fun j _ => hM_smul_k (c j) _ (hM_mul_x j v hvM), ?_⟩
                            have heq : ((∑ j, c j • x j) + r) * z - ∑ j, c j • (x j * v) =
                                (∑ j, c j • (x j * (z - v))) + r * z := by
                              rw [add_mul, Finset.sum_mul, sub_eq_add_neg, add_right_comm,
                                ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
                              congr 1
                              refine Finset.sum_congr rfl fun j _ => ?_
                              rw [smul_mul_assoc, ← smul_sub, ← mul_sub]
                            rw [heq]
                            refine add_mem (Ideal.sum_mem _ fun j _ => ?_) ?_
                            · rw [Algebra.smul_def]
                              refine Ideal.mul_mem_left _ _ ?_
                              rw [pow_succ']
                              exact Ideal.mul_mem_mul (hx_mem j) hzv
                            · have hle : 𝔪 ^ 2 * 𝔪 ^ q ≤ 𝔪 ^ (q + 2) := by
                                rw [← pow_add]
                                exact Ideal.pow_le_pow_right (by omega)
                              exact hle (Ideal.mul_mem_mul hr hz)
                          · rintro a b ⟨va, hva, ha'⟩ ⟨vb, hvb, hb'⟩
                            refine ⟨va + vb, Submodule.add_mem M hva hvb, ?_⟩
                            have : a + b - (va + vb) = (a - va) + (b - vb) := by ring
                            rw [this]
                            exact add_mem ha' hb'
                      intro v hv
                      obtain ⟨u₀, hu₀M, hdiff⟩ := happrox (N - (k_step + 1)) v hv
                      rw [hsub] at hdiff
                      have hdiffM : v - u₀ ∈ M := ih _ hdiff
                      have : v = u₀ + (v - u₀) := by ring
                      rw [this]; exact Submodule.add_mem M hu₀M hdiffM
                    exact hgen
                exact hprod_mem (N - (k_step + 1)) le_rfl u hu
            · intro u hu
              have h0 : N - (k_step + 1) = 0 := by omega
              have h0' : N - k_step = 0 := by omega
              rw [h0] at hu
              rw [h0'] at ih
              exact ih u hu
        intro a _
        have h0 := hpow_mem N a (by simp)
        exact h0
      -- 2. Linear independence over `B` via Jacobian invertibility.
      have hmon_ind : LinearIndependent B mon := by
        rw [Fintype.linearIndependent_iff]
        let deg (α : Fin s → Fin p) : ℕ := ∑ j : Fin s, (α j : ℕ)
        suffices hdeg : ∀ (D_max : ℕ) (g : (Fin s → Fin p) → B),
            (∀ α, g α ≠ 0 → deg α ≤ D_max) →
            (∑ α, g α • mon α = 0) → ∀ α, g α = 0 by
          intro g hg
          exact hdeg (s * p) g (fun α _ => by
            dsimp [deg]
            calc
              ∑ j : Fin s, (α j : ℕ) ≤ ∑ _j : Fin s, p :=
                Finset.sum_le_sum fun j _ => (α j).isLt.le
              _ = s * p := by simp) hg
        intro D_max
        induction D_max with
        | zero =>
          intro g hle hsum α
          have hzero_other : ∀ β, β ≠ (fun _ => ⟨0, hp_pos⟩) → g β = 0 := by
            intro β hne
            by_contra hgb
            have hd0 := hle β hgb
            have hex : ∃ j, (β j : ℕ) ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hne
              ext j
              exact hall j
            obtain ⟨j, hj⟩ := hex
            have hge : 1 ≤ deg β := by
              have hle_j : (β j : ℕ) ≤ deg β :=
                Finset.single_le_sum (f := fun l => (β l : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              omega
            omega
          have hsum0 : (g (fun _ => ⟨0, hp_pos⟩)).1 = 0 := by
            rw [Finset.sum_eq_single (fun _ => ⟨0, hp_pos⟩)] at hsum
            · change (g (fun _ => ⟨0, hp_pos⟩)).1 * mon (fun _ => ⟨0, hp_pos⟩) = 0 at hsum
              simpa [mon] using hsum
            · intro β _ hne; simp [hzero_other β hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          by_cases hα : α = (fun _ => ⟨0, hp_pos⟩)
          · subst hα; ext; exact hsum0
          · exact hzero_other α hα
        | succ D_max ihD =>
          intro g hle hsum
          -- For each `j : Fin s`, define the `j`-th partial derivative coefficient vector `g' j`.
          let g' (j : Fin s) (β : Fin s → Fin p) : B :=
            if hlt : (β j : ℕ) + 1 < p then
              ⟨algebraMap k A₁ (((β j : ℕ) + 1 : ℕ) : k), B.algebraMap_mem _⟩ *
                g (Function.update β j ⟨(β j : ℕ) + 1, hlt⟩)
            else 0
          let w (j : Fin s) : A₁ := ∑ β, g' j β • mon β
          -- Applying `δ i` to `∑ α, g α • mon α = 0` yields `(J.mulVec w) i = 0`.
          have hJw : J.mulVec w = 0 := by
            ext i
            have hleibniz_prod : ∀ (S : Finset (Fin s)) (f : Fin s → A₁),
                δ i (∏ j ∈ S, f j) = ∑ j ∈ S, (∏ l ∈ S.erase j, f l) * δ i (f j) := by
              intro S f
              induction S using Finset.induction_on with
              | empty => simp
              | insert j S hj ihS =>
                rw [Finset.prod_insert hj, Derivation.leibniz, ihS, Finset.sum_insert hj,
                  Finset.erase_insert hj, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
                congr 1
                · refine Finset.sum_congr rfl fun l hl => ?_
                  have hne : l ≠ j := ne_of_mem_of_not_mem hl hj
                  rw [Finset.erase_insert_of_ne hne.symm,
                    Finset.prod_insert (fun h => hj (Finset.mem_of_mem_erase h))]
                  ring
            have h0 := congrArg (δ i) hsum
            rw [map_zero, map_sum] at h0
            have hterm (α : Fin s → Fin p) :
                δ i (g α • mon α) =
                ∑ j : Fin s,
                  (if hj : (α j : ℕ) = 0 then (0 : A₁)
                   else ((α j : ℕ) : A₁) * (g α).1 *
                     mon (Function.update α j ⟨(α j : ℕ) - 1, by have := (α j).isLt; omega⟩)) *
                  δ i (x j) := by
              change δ i ((g α).1 * ∏ j : Fin s, x j ^ (α j : ℕ)) = _
              rw [Derivation.leibniz, hδ_B i (g α), smul_zero, add_zero, smul_eq_mul,
                hleibniz_prod, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Derivation.leibniz_pow]
              split_ifs with hj
              · simp [hj]
              · simp only [smul_eq_mul]
                have hmon_sub :
                    mon (Function.update α j ⟨(α j : ℕ) - 1, by have := (α j).isLt; omega⟩) =
                    x j ^ ((α j : ℕ) - 1) * ∏ l ∈ Finset.univ.erase j, x l ^ (α l : ℕ) := by
                  dsimp [mon]
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
                  congr 1
                  · simp
                  · refine Finset.prod_congr rfl fun l hl => ?_
                    simp [Finset.ne_of_mem_erase hl]
                rw [hmon_sub]
                ring
            simp_rw [hterm] at h0
            rw [Finset.sum_comm] at h0
            have hcol (j : Fin s) :
                ∑ α : Fin s → Fin p,
                  (if hj : (α j : ℕ) = 0 then (0 : A₁)
                   else ((α j : ℕ) : A₁) * (g α).1 *
                     mon (Function.update α j ⟨(α j : ℕ) - 1, by have := (α j).isLt; omega⟩)) *
                  δ i (x j) =
                δ i (x j) * w j := by
              rw [← Finset.sum_mul, mul_comm]
              congr 1
              dsimp [w, g']
              -- Match nonzero terms `α` with `α j ≥ 1` against `β` with `β j + 1 < p`.
              refine Finset.sum_bij_ne_zero
                (fun α _ hne =>
                  Function.update α j ⟨(α j : ℕ) - 1, by have := (α j).isLt; omega⟩)
                (fun _ _ _ => Finset.mem_univ _)
                ?_ ?_ ?_
              · intro α₁ _ hne₁ α₂ _ hne₂ heq
                have h1 : (α₁ j : ℕ) ≠ 0 := by intro hz; exact hne₁ (by simp [hz])
                have h2 : (α₂ j : ℕ) ≠ 0 := by intro hz; exact hne₂ (by simp [hz])
                ext l
                by_cases hlj : l = j
                · subst hlj
                  have hval := congrArg (fun f : Fin s → Fin p => (f l : ℕ)) heq
                  simp only [Function.update_self] at hval
                  omega
                · have hval := congrArg (fun f : Fin s → Fin p => (f l : ℕ)) heq
                  simpa only [Function.update_of_ne hlj] using hval
              · intro β _ hne
                have hlt : (β j : ℕ) + 1 < p := by
                  by_contra hge
                  exact hne (by simp [hge])
                let α : Fin s → Fin p := Function.update β j ⟨(β j : ℕ) + 1, hlt⟩
                refine ⟨α, Finset.mem_univ _, ?_, ?_⟩
                · intro hz
                  have hαj : (α j : ℕ) = (β j : ℕ) + 1 := by simp [α]
                  have hne_z : (α j : ℕ) ≠ 0 := by omega
                  simp only [hne_z, ↓reduceIte] at hz
                  have hupd : Function.update α j ⟨(α j : ℕ) - 1, by have := (α j).isLt; omega⟩ = β := by
                    ext l
                    by_cases hlj : l = j
                    · subst hlj; simp [α]
                    · simp [α, hlj]
                  rw [hupd] at hz
                  apply hne
                  simp only [hlt, ↓reduceDIte]
                  change ((algebraMap k A₁ (((β j : ℕ) + 1 : ℕ) : k)) * (g α).1) * mon β = 0
                  simpa only [map_natCast, hαj, mul_assoc] using hz
                · ext l
                  by_cases hlj : l = j
                  · subst hlj; simp [α]
                  · simp [α, hlj]
              · intro α _ hne
                have h1 : (α j : ℕ) ≠ 0 := by intro hz; exact hne (by simp [hz])
                have hlt : (α j : ℕ) - 1 + 1 < p := by have := (α j).isLt; omega
                simp only [h1, ↓reduceDIte, Function.update_self, hlt]
                have hback : Function.update (Function.update α j ⟨(α j : ℕ) - 1, by have := (α j).isLt; omega⟩)
                    j ⟨(α j : ℕ) - 1 + 1, hlt⟩ = α := by
                  ext l
                  by_cases hlj : l = j
                  · subst hlj; simp; omega
                  · simp [hlj]
                rw [hback]
                change ((α j : ℕ) : A₁) * (g α).1 * _ =
                  ((algebraMap k A₁ (((α j : ℕ) - 1 + 1 : ℕ) : k)) * (g α).1) * _
                rw [map_natCast, Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)]
            simp_rw [hcol] at h0
            simpa [Matrix.mulVec, dotProduct, J] using h0
          -- Invert `J` to deduce `w j = 0` for every `j`.
          have hw_zero (j : Fin s) : w j = 0 := by
            obtain ⟨U, hUJ⟩ := hJ_unit
            have h1 := congrArg (fun v => (↑U⁻¹ : Matrix (Fin s) (Fin s) A₁).mulVec v) hJw
            rw [Matrix.mulVec_mulVec, ← hUJ, Units.inv_mul, Matrix.one_mulVec,
              Matrix.mulVec_zero] at h1
            exact congrFun h1 j
          -- By induction hypothesis `ihD`, `g' j β = 0` for every `j` and `β`.
          have hg'_zero (j : Fin s) (β : Fin s → Fin p) : g' j β = 0 := by
            refine ihD (g' j) (fun γ hγ => ?_) (hw_zero j) β
            have hlt : (γ j : ℕ) + 1 < p := by
              by_contra hge
              exact hγ (by simp [g', hge])
            let α := Function.update γ j ⟨(γ j : ℕ) + 1, hlt⟩
            have hgα : g α ≠ 0 := by
              intro hz
              exact hγ (by simp [g', hlt, α, hz])
            have hdα := hle α hgα
            have hdeg_eq : deg α = deg γ + 1 := by
              dsimp [deg, α]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
              have hrest : ∑ l ∈ Finset.univ.erase j, (Function.update γ j ⟨(γ j : ℕ) + 1, hlt⟩ l : ℕ) =
                  ∑ l ∈ Finset.univ.erase j, (γ l : ℕ) :=
                Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
              rw [hrest, Function.update_self]
              dsimp
              omega
            omega
          -- Therefore `g α = 0` for every `α ≠ 0`, and hence also for `α = 0`.
          have hnonzero : ∀ α, α ≠ (fun _ => ⟨0, hp_pos⟩) → g α = 0 := by
            intro α hne
            have hex : ∃ j, (α j : ℕ) ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hne
              ext j
              exact hall j
            obtain ⟨j, hj⟩ := hex
            let β : Fin s → Fin p := Function.update α j ⟨(α j : ℕ) - 1, by have := (α j).isLt; omega⟩
            have hlt : (β j : ℕ) + 1 < p := by
              have := (α j).isLt; simp only [β, Function.update_self]; omega
            have h0 := hg'_zero j β
            simp only [g', hlt, ↓reduceDIte] at h0
            have hback : Function.update β j ⟨(β j : ℕ) + 1, hlt⟩ = α := by
              ext l
              by_cases hlj : l = j
              · subst hlj; simp [β]; omega
              · simp [β, hlj]
            rw [hback] at h0
            have hcoeff_ne : (((β j : ℕ) + 1 : ℕ) : k) ≠ 0 := by
              rw [ne_eq, CharP.cast_eq_zero_iff k p]
              exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hlt
            have hval := congrArg Subtype.val h0
            change algebraMap k A₁ (((β j : ℕ) + 1 : ℕ) : k) * (g α).1 = 0 at hval
            have hmul := congrArg (fun z => algebraMap k A₁ (((((β j : ℕ) + 1 : ℕ) : k))⁻¹) * z) hval
            rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoeff_ne, map_one, one_mul] at hmul
            ext; exact hmul
          intro α
          by_cases hα : α = (fun _ => ⟨0, hp_pos⟩)
          · subst hα
            rw [Finset.sum_eq_single (fun _ => ⟨0, hp_pos⟩)] at hsum
            · ext
              change (g (fun _ => ⟨0, hp_pos⟩)).1 * mon (fun _ => ⟨0, hp_pos⟩) = 0 at hsum
              simpa [mon] using hsum
            · intro β _ hne; simp [hnonzero β hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · exact hnonzero α hα
      let bBA : Module.Basis (Fin s → Fin p) B A₁ := Module.Basis.mk hmon_ind hmon_span
      have hfinBA : Module.finrank B A₁ = p ^ s := by
        rw [Module.finrank_eq_card_basis bBA, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      -- Combine via `Module.finrank_mul_finrank` (`B` is a `k`-subalgebra of `A₁`, with `A₁` free over `B`).
      let _ : Module.Free B A₁ := Module.Free.of_basis bBA
      let _ : Module.Finite B A₁ := Module.Finite.of_basis bBA
      have hmul := Module.finrank_mul_finrank k B A₁
      rw [hfinB, hfinBA, ← pow_add] at hmul
      exact ⟨r₀ + s, hmul.symm⟩


def PrimarySize (m : ℕ) : Prop := ∃ p r : ℕ, Nat.Prime p ∧ m = p^r

abbrev aug (k A : Type) [CommRing k] [CommRing A] [HopfAlgebra k A] :=
  RingHom.ker (Bialgebra.counitAlgHom k A)

private lemma geometric (n : ℕ+) (k : Type) [Field k] [IsAlgClosed k]
    (A : Type) [CommRing A] [HopfAlgebra k A] [Module.Finite k A]
    (hn : Module.finrank k A = (n : ℕ)) (N : ℕ) (hNpos : 1 ≤ N)
    (hN : nilradical A ^ N = ⊥) :
    ∃ d : ℕ, (n : ℕ) = d * Module.finrank k (A ⧸ (aug k A)^N) ∧
      PrimarySize (Module.finrank k (A ⧸ (aug k A)^N)) ∧
      ∀ a ∈ (aug k A)^N, coordinatePower k A d a = 0 := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := k) (M := A) (by rw [hn]; exact n.pos)
  -- Bijection between G = WithConv (A →ₐ[k] k) and MaximalSpectrum A
  let toMax : WithConv (A →ₐ[k] k) → MaximalSpectrum A := fun g =>
    ⟨RingHom.ker g.ofConv, RingHom.ker_isMaximal_of_surjective g.ofConv
      (fun c => ⟨algebraMap k A c, by simp⟩)⟩
  have htoMax_bij : Function.Bijective toMax := by
    constructor
    · intro g₁ g₂ h
      have hker : RingHom.ker g₁.ofConv = RingHom.ker g₂.ofConv := congrArg MaximalSpectrum.asIdeal h
      obtain ⟨g, _, huniq⟩ := algHom_of_maximal (k := k) (toMax g₂)
      exact WithConv.ext ((huniq g₁.ofConv hker).trans (huniq g₂.ofConv rfl).symm)
    · intro M
      obtain ⟨g, hg, _⟩ := algHom_of_maximal (k := k) M
      exact ⟨toConv g, MaximalSpectrum.ext hg⟩
  let eG : WithConv (A →ₐ[k] k) ≃ MaximalSpectrum A := Equiv.ofBijective toMax htoMax_bij
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite (MaximalSpectrum A)
  let : Fintype (WithConv (A →ₐ[k] k)) := Fintype.ofEquiv (MaximalSpectrum A) eG.symm
  let d := Fintype.card (WithConv (A →ₐ[k] k))
  -- Artinian product decomposition A ≃ₐ[k] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal ^ N
  let eProdA : A ≃ₐ[A] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal ^ N :=
    (AlgEquiv.quotientBot A A).symm.trans <|
      (Ideal.quotientEquivAlgOfEq A hN.symm).trans
        (IsArtinianRing.quotNilradicalPowEquivPi A N)
  let eProd : A ≃ₐ[k] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal ^ N :=
    { eProdA with
      commutes' := fun c => by
        ext M
        exact congrFun (eProdA.commutes (algebraMap k A c)) M }
  -- Local factor at ker(counit)
  let I₀ : Ideal A := RingHom.ker (Bialgebra.counitAlgHom k A)
  let M₀ : MaximalSpectrum A := toMax 1
  have hM₀ : M₀.asIdeal = I₀ := rfl
  let A₁ := A ⧸ I₀ ^ N
  -- Every factor A ⧸ M.asIdeal ^ N is k-algebra isomorphic to A₁ via leftTrans
  have hfactor : ∀ M : MaximalSpectrum A, Nonempty ((A ⧸ M.asIdeal ^ N) ≃ₐ[k] A₁) := by
    intro M
    let g := eG.symm M
    have hg : M.asIdeal = RingHom.ker g.ofConv := by
      have : toMax g = M := eG.apply_symm_apply M
      rw [← this]
    let φ : A ≃ₐ[k] A := leftTransEquiv g
    have hcomap : Ideal.comap φ.toRingHom I₀ = M.asIdeal := by
      rw [hg]
      ext x
      simp only [Ideal.mem_comap, RingHom.mem_ker, I₀, φ, leftTransEquiv]
      have h := DFunLike.congr_fun (counit_comp_leftTrans g) x
      simpa using Iff.of_eq (congrArg (· = 0) h)
    have hmap : I₀ ^ N = Ideal.map φ.toRingHom (M.asIdeal ^ N) := by
      rw [Ideal.map_pow, ← hcomap, Ideal.map_comap_of_surjective φ.toRingHom φ.surjective I₀]
    exact ⟨Ideal.quotientEquivAlg (M.asIdeal ^ N) (I₀ ^ N) φ hmap⟩
  -- Compute finrank k A = d * finrank k A₁
  let m := Module.finrank k A₁
  have hfin_eq : (n : ℕ) = d * m := by
    rw [← hn, eProd.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    have hconst : ∀ M : MaximalSpectrum A, Module.finrank k (A ⧸ M.asIdeal ^ N) = m := fun M =>
      (hfactor M).some.toLinearEquiv.finrank_eq
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    dsimp [d]
    rw [Fintype.card_congr eG]
  -- Show I₀ ^ N is a Hopf ideal, so A₁ = A ⧸ I₀ ^ N is a local Hopf algebra!
  have hI₀N_idem : I₀ ^ N = I₀ ^ (2 * N) := by
    classical
    apply le_antisymm _ (Ideal.pow_le_pow_right (by omega))
    -- Use idempotent e₁ corresponding to M₀ in eProd
    let e₁ : A := eProd.symm (fun M => if M = M₀ then 1 else 0)
    have he₁_idem : (1 - e₁) * (1 - e₁) = 1 - e₁ := by
      apply eProd.injective
      ext M
      simp only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, e₁,
        AlgEquiv.apply_symm_apply]
      split_ifs <;> simp
    have hmem_iff : ∀ x : A, x ∈ I₀ ^ N ↔ x = (1 - e₁) * x := by
      intro x
      constructor
      · intro hx
        apply eProd.injective
        ext M
        simp only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, e₁,
          AlgEquiv.apply_symm_apply]
        by_cases hM : M = M₀
        · subst hM
          simp only [↓reduceIte, sub_self, zero_mul]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
        · simp [hM]
      · intro hx
        have hM0 := congrFun (congrArg eProd hx) M₀
        simp only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, e₁,
          AlgEquiv.apply_symm_apply, ↓reduceIte, sub_self, zero_mul] at hM0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hM0
    intro x hx
    have hx1 : x = (1 - e₁) * x := (hmem_iff x).mp hx
    have h1e : 1 - e₁ ∈ I₀ ^ N := (hmem_iff (1 - e₁)).mpr he₁_idem.symm
    rw [two_mul, pow_add, hx1]
    exact Ideal.mul_mem_mul h1e hx
  have : ((I₀ ^ N).restrictScalars k).IsCoideal := by
    constructor
    · intro x hx
      have hle : I₀ ^ N ≤ I₀ := Ideal.pow_le_self (by omega)
      exact hle hx
    · intro x hx
      let q : A →ₐ[k] A₁ := Ideal.Quotient.mkₐ k (I₀ ^ N)
      let φ : A →ₐ[k] (A₁ ⊗[k] A₁) :=
        (Algebra.TensorProduct.map q q).comp (Bialgebra.comulAlgHom k A)
      change φ x = 0
      let J := Ideal.map (Ideal.Quotient.mk (I₀ ^ N)) I₀
      have hJN : J ^ N = ⊥ := by
        rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      let K₁ : Ideal (A₁ ⊗[k] A₁) := Ideal.map (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₁) J
      let K₂ : Ideal (A₁ ⊗[k] A₁) := Ideal.map (Algebra.TensorProduct.includeRight : A₁ →ₐ[k] A₁ ⊗[k] A₁) J
      have hK₁ : K₁ ^ N = ⊥ := by rw [← Ideal.map_pow, hJN, Ideal.map_bot]
      have hK₂ : K₂ ^ N = ⊥ := by rw [← Ideal.map_pow, hJN, Ideal.map_bot]
      have hK12 : (K₁ ⊔ K₂) ^ (2 * N) = ⊥ := by
        have hle : (K₁ ⊔ K₂) ^ (2 * N) ≤ K₁ ^ N ⊔ K₂ ^ N :=
          ideal_sup_pow_le K₁ K₂ (2 * N) N N (by omega)
        rw [hK₁, hK₂, sup_bot_eq] at hle
        exact le_antisymm hle bot_le
      -- Show φ(I₀) ⊆ K₁ ⊔ K₂
      have hφI₀ : ∀ a ∈ I₀, φ a ∈ K₁ ⊔ K₂ := by
        intro a ha
        have hsplit : φ a = (φ a - 1 ⊗ₜ[k] q a) + 1 ⊗ₜ[k] q a := by ring
        rw [hsplit]
        refine Ideal.add_mem _ ?_ ?_
        · -- φ a - 1 ⊗ₜ q a ∈ K₁
          have h1 : φ a - 1 ⊗ₜ[k] q a =
              ∑ i ∈ (ℛ k a).index,
                (q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i))) ⊗ₜ[k]
                  q ((ℛ k a).right i) := by
            dsimp [φ]
            rw [Bialgebra.comulAlgHom_apply, ← (ℛ k a).eq, map_sum]
            have ha' : (1 : A₁) ⊗ₜ[k] q a =
                ∑ i ∈ (ℛ k a).index,
                  algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i)) ⊗ₜ[k]
                    q ((ℛ k a).right i) := by
              conv_lhs => rw [← Coalgebra.sum_counit_smul (ℛ k a), map_sum, TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                Algebra.smul_def, mul_one]
            rw [ha', ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [TensorProduct.sub_tmul]
          rw [h1]
          refine Ideal.sum_mem _ fun i _ => ?_
          have hker : (ℛ k a).left i - algebraMap k A (Coalgebra.counit (R := k) ((ℛ k a).left i)) ∈ I₀ := by
            simp [I₀, RingHom.mem_ker]
          have hqker : q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i)) ∈ J := by
            have : q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i)) =
                Ideal.Quotient.mk (I₀ ^ N)
                  ((ℛ k a).left i - algebraMap k A (Coalgebra.counit (R := k) ((ℛ k a).left i))) := by
              rw [map_sub]; rfl
            rw [this]
            exact Ideal.mem_map_of_mem _ hker
          have hmul : (q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i))) ⊗ₜ[k]
              q ((ℛ k a).right i) =
              ((q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i))) ⊗ₜ[k] 1) *
              (1 ⊗ₜ[k] q ((ℛ k a).right i)) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [hmul]
          exact Ideal.mem_sup_left (Ideal.mul_mem_right _ K₁ (Ideal.mem_map_of_mem _ hqker))
        · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
      have hx2N : x ∈ I₀ ^ (2 * N) := hI₀N_idem ▸ hx
      have hφx : φ x ∈ (K₁ ⊔ K₂) ^ (2 * N) := by
        have hle : Ideal.map φ.toRingHom I₀ ≤ K₁ ⊔ K₂ := by
          rw [Ideal.map_le_iff_le_comap]
          exact hφI₀
        have : φ x ∈ Ideal.map φ.toRingHom (I₀ ^ (2 * N)) := Ideal.mem_map_of_mem _ hx2N
        rw [Ideal.map_pow] at this
        exact ideal_pow_mono hle (2 * N) this
      rwa [hK12, Ideal.mem_bot] at hφx
  have : (I₀ ^ N).IsHopfIdeal k :=
    { antipode_mem := fun x hx => by
        have hle : Ideal.map (HopfAlgebra.antipodeAlgHom k A).toRingHom I₀ ≤ I₀ := by
          rw [Ideal.map_le_iff_le_comap]
          intro y hy
          simpa [I₀, RingHom.mem_ker] using hy
        have hmem : HopfAlgebra.antipodeAlgHom k A x ∈
            Ideal.map (HopfAlgebra.antipodeAlgHom k A).toRingHom (I₀ ^ N) :=
          Ideal.mem_map_of_mem _ hx
        rw [Ideal.map_pow] at hmem
        exact ideal_pow_mono hle N hmem }
  -- Now A₁ has a HopfAlgebra k A₁ instance!
  have : Module.Finite k A₁ := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k (I₀ ^ N)).toLinearMap Ideal.Quotient.mk_surjective
  have hA₁_N : (RingHom.ker (Bialgebra.counitAlgHom k A₁)) ^ N = ⊥ := by
    have hker : RingHom.ker (Bialgebra.counitAlgHom k A₁) =
        Ideal.map (Ideal.Quotient.mk (I₀ ^ N)) I₀ := by
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [RingHom.mem_ker,
        Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · intro ha
        exact ⟨a, ha, rfl⟩
      · rintro ⟨b, hb, hba⟩
        have hdiff : b - a ∈ I₀ ^ N := Ideal.Quotient.eq.mp hba
        have hle : I₀ ^ N ≤ I₀ := Ideal.pow_le_self (by omega)
        have haI : a ∈ I₀ := by
          have := sub_mem hb (hle hdiff)
          simpa using this
        exact haI
    rw [hker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  -- Define h = (toConv (AlgHom.id k A) ^ d).ofConv
  let h : A →ₐ[k] A := (toConv (AlgHom.id k A) ^ d).ofConv
  have hh_nil : ∀ x ∈ I₀, h x ∈ nilradical A := by
    intro x hx
    rw [IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf]
    intro M
    let g := eG.symm M
    have hg : M.asIdeal = RingHom.ker g.ofConv := by
      have : toMax g = M := eG.apply_symm_apply M
      rw [← this]
    rw [hg, RingHom.mem_ker]
    have hcomp := DFunLike.congr_fun (comp_convPow g d) x
    simp only [AlgHom.comp_apply] at hcomp
    have hgd : g ^ d = 1 := pow_card_eq_one
    rw [hgd] at hcomp
    exact hcomp.trans hx
  -- The entire augmentation-factor ideal maps to zero after the d-th power.
  have hfactorZero (a : A) (ha : a ∈ I₀ ^ N) : h a = 0 := by
    have hmap : Ideal.map h.toRingHom I₀ ≤ nilradical A :=
      Ideal.map_le_iff_le_comap.mpr (fun x hx => hh_nil x hx)
    have hmem := Ideal.mem_map_of_mem h.toRingHom ha
    rw [Ideal.map_pow] at hmem
    have hz := ideal_pow_mono hmap N hmem
    rwa [hN, Ideal.mem_bot] at hz

  refine ⟨d, hfin_eq, ?_, hfactorZero⟩
  let ε₁ := Bialgebra.counitAlgHom k A₁
  let _ : Nontrivial A₁ := Bialgebra.nontrivial k
  let _ : IsLocalRing A₁ :=
    { isUnit_or_isUnit_of_add_one := fun {a b} hab => by
        by_cases ha : ε₁ a = 0
        · right
          apply isUnit_of_counit_ne_zero ε₁ hA₁_N
          have hb : ε₁ b = 1 := by simpa only [map_add, ha, zero_add, map_one] using congrArg ε₁ hab
          rw [hb]
          exact one_ne_zero
        · exact Or.inl (isUnit_of_counit_ne_zero ε₁ hA₁_N ha) }
  by_cases hker : RingHom.ker ε₁ = ⊥
  · have hinj := (RingHom.injective_iff_ker_eq_bot ε₁.toRingHom).mpr hker
    let e₁ : A₁ ≃ₐ[k] k := AlgEquiv.ofBijective ε₁
      ⟨hinj, fun c => ⟨algebraMap k A₁ c, ε₁.commutes c⟩⟩
    have hm1 : m = 1 := e₁.toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

    exact ⟨2, 0, Nat.prime_two, hm1⟩
  · have hcast : (m : k) = 0 := local_rank_cast_zero hNpos hA₁_N hker
    obtain ⟨p, hp⟩ := CharP.exists k
    let _ : CharP k p := hp
    have hpm := (CharP.cast_eq_zero_iff k p m).mp hcast
    have hp0 : p ≠ 0 := by
      intro hzero
      rw [hzero, zero_dvd_iff] at hpm
      exact n.ne_zero (by simpa only [hpm, Nat.mul_zero] using hfin_eq)
    let _ : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp0⟩
    obtain ⟨r, hr⟩ := local_finrank_eq_prime_pow k p m A₁ N rfl hA₁_N

    exact ⟨p, r, Fact.out, hr⟩

section
variable (k K A : Type) [CommRing k] [Field K] [Algebra k K] [CommRing A] [HopfAlgebra k A]

private lemma eps_base (a : A) :
    Bialgebra.counitAlgHom K (K ⊗[k] A) (1 ⊗ₜ[k] a) =
      algebraMap k K (Bialgebra.counitAlgHom k A a) := by
  simp [Bialgebra.counitAlgHom_apply, Coalgebra.counit, Algebra.smul_def]

private lemma aug_base :
    aug K (K ⊗[k] A) = Ideal.map
      (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) (aug k A) := by
  let B := K ⊗[k] A
  let i : A →ₐ[k] B := Algebra.TensorProduct.includeRight
  let J := Ideal.map i (aug k A)
  let ε := Bialgebra.counitAlgHom K B
  apply le_antisymm
  · have H (x : B) : x - algebraMap K B (ε x) ∈ J := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add, map_add, add_sub_add_comm]
        exact J.add_mem hx hy
      | tmul r a =>
        let e := Bialgebra.counitAlgHom k A
        have h : a - algebraMap k A (e a) ∈ aug k A := by simp [aug, RingHom.mem_ker, e]
        have h' : i (a - algebraMap k A (e a)) ∈ J := Ideal.mem_map_of_mem i h
        rw [map_sub, i.commutes, IsScalarTower.algebraMap_apply k K B] at h'
        have he : ε (i a) = algebraMap k K (e a) := eps_base k K A a
        change r ⊗ₜ[k] a - algebraMap K B (ε (r ⊗ₜ[k] a)) ∈ J
        rw [show r ⊗ₜ[k] a = r • i a by
          change r ⊗ₜ[k] a = r • ((1 : K) ⊗ₜ[k] a)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        rw [map_smul, he, smul_eq_mul, map_mul, Algebra.smul_def, ← mul_sub]
        exact J.mul_mem_left _ h'
    intro x hx
    have hh := H x
    rw [show ε x = 0 from hx, map_zero, sub_zero] at hh
    exact hh
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change Bialgebra.counitAlgHom K (K ⊗[k] A) (1 ⊗ₜ[k] a) = 0
    rw [eps_base, show Bialgebra.counitAlgHom k A a = 0 from ha, map_zero]

set_option maxHeartbeats 1300000 in
private lemma rank_base [Nontrivial k] (N : ℕ) [Module.Finite k (A ⧸ (aug k A)^N)]
    [Module.Free k (A ⧸ (aug k A)^N)] :
    Module.finrank K ((K ⊗[k] A) ⧸ (aug K (K ⊗[k] A))^N) =
      Module.finrank k (A ⧸ (aug k A)^N) := by
  rw [aug_base, ← Ideal.map_pow]
  let I := (aug k A)^N
  let B := K ⊗[k] A
  let i : A →ₐ[k] B := Algebra.TensorProduct.includeRight
  let J := Ideal.map i I
  let V := B ⧸ J
  let W := K ⊗[k] (A ⧸ I)
  let π := Ideal.Quotient.mkₐ K J
  let q := Ideal.Quotient.mkₐ k I
  let j : (A ⧸ I) →ₐ[k] W := Algebra.TensorProduct.includeRight
  let F : B →ₐ[K] W := Algebra.TensorProduct.lift (Algebra.ofId K W) (j.comp q)
    (fun _ _ => Commute.all ..)
  have he (r : K) (a : A) : F (r ⊗ₜ[k] a) = r ⊗ₜ[k] q a := by
    unfold F
    rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]
    change r • ((1 : K) ⊗ₜ[k] q a) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hf : J ≤ RingHom.ker F := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change F (1 ⊗ₜ[k] a) = 0
    rw [he, show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.tmul_zero]
  let f : V →ₐ[K] W := Ideal.Quotient.liftₐ J F (fun a ha => hf ha)
  let g₀ : (A ⧸ I) →ₐ[k] V := Ideal.Quotient.liftₐ I ((π.restrictScalars k).comp i)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i ha))
  let g : W →ₐ[K] V := Algebra.TensorProduct.lift (Algebra.ofId K V) g₀ (fun _ _ => Commute.all ..)
  have hg (r : K) (a : A) : g (r ⊗ₜ[k] q a) = π (r ⊗ₜ[k] a) := by
    rw [show r ⊗ₜ[k] a = r • i a by
      change r ⊗ₜ[k] a = r • ((1 : K) ⊗ₜ[k] a)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    rw [map_smul]
    unfold g
    rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]
    rfl
  have hfe (r : K) (a : A) : f (π (r ⊗ₜ[k] a)) = r ⊗ₜ[k] q a := he r a
  have h1 : Function.LeftInverse g f := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change g (f (π y)) = π y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul r a => rw [hfe, hg]
  have h2 : Function.RightInverse g f := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r a =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change f (g (r ⊗ₜ[k] q a)) = r ⊗ₜ[k] q a
      rw [hg, hfe]
  let e := AlgEquiv.ofBijective f ⟨h1.injective, h2.surjective⟩
  change Module.finrank K V = Module.finrank k (A ⧸ I)
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_eq_card_basis ((Module.finBasis k (A ⧸ I)).baseChange K),
    Fintype.card_fin]

end


/-- The neutral factor of the artinian algebra is cut out by a stable
power of the augmentation ideal. -/
private lemma projector (k A : Type) [CommRing k] [IsLocalRing k]
    [CommRing A] [HopfAlgebra k A] [IsArtinianRing A] (N : ℕ)
    (hN : nilradical A ^ N = ⊥) (hNpos : 1 ≤ N) :
    ∃ u : A, u * u = u ∧ u ∈ (aug k A)^N ∧ ∀ x ∈ (aug k A)^N, x = u*x := by
  classical
  let ε := Bialgebra.counitAlgHom k A
  let f := (IsLocalRing.residue k).comp ε.toRingHom
  have hf : Function.Surjective f := (show Function.Surjective (IsLocalRing.residue k) from IsLocalRing.residue_surjective).comp
    (show Function.Surjective ε.toRingHom from fun r => ⟨algebraMap k A r, ε.commutes r⟩)
  let M₀ : MaximalSpectrum A := ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f hf⟩
  let I₀ := M₀.asIdeal
  have hil : aug k A ≤ I₀ := by
    intro x hx
    change IsLocalRing.residue k (ε x) = 0
    rw [show ε x = 0 from hx, map_zero]
  let eProdA : A ≃ₐ[A] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal ^ N :=
    (AlgEquiv.quotientBot A A).symm.trans <|
      (Ideal.quotientEquivAlgOfEq A hN.symm).trans
        (IsArtinianRing.quotNilradicalPowEquivPi A N)
  let eProd : A ≃ₐ[k] ∀ M : MaximalSpectrum A, A ⧸ M.asIdeal ^ N :=
    { eProdA with
      commutes' := fun c => by
        ext M
        exact congrFun (eProdA.commutes (algebraMap k A c)) M }
  let e₁ : A := eProd.symm (fun M => if M = M₀ then 1 else 0)
  have he₁_idem : (1 - e₁) * (1 - e₁) = 1 - e₁ := by
    apply eProd.injective
    ext M
    simp only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, e₁,
      AlgEquiv.apply_symm_apply]
    split_ifs <;> simp
  have hmem_iff : ∀ x : A, x ∈ I₀ ^ N ↔ x = (1 - e₁) * x := by
    intro x
    constructor
    · intro hx
      apply eProd.injective
      ext M
      simp only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, e₁,
        AlgEquiv.apply_symm_apply]
      by_cases hM : M = M₀
      · subst hM
        simp only [↓reduceIte, sub_self, zero_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      · simp [hM]
    · intro hx
      have hM0 := congrFun (congrArg eProd hx) M₀
      simp only [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, e₁,
        AlgEquiv.apply_symm_apply, ↓reduceIte, sub_self, zero_mul] at hM0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hM0

  let u := 1 - e₁
  have hu : u ∈ I₀ ^ N := (hmem_iff u).mpr he₁_idem.symm
  have hu0 : ε u = 0 := by
    have hh : u ∈ I₀ := (Ideal.pow_le_self (by omega : N ≠ 0)) hu
    have hv : ε u ∈ IsLocalRing.maximalIdeal k := (IsLocalRing.residue_eq_zero_iff _).mp hh
    have hi : ε u * ε u = ε u := by rw [← map_mul, show u*u = u from he₁_idem]
    have hunit : IsUnit (1-ε u) := by
      apply (IsLocalRing.isUnit_or_isUnit_of_add_one (show ε u + (1-ε u) = 1 by ring)).resolve_left
      exact hv
    exact hunit.mul_left_cancel (show (1-ε u)*ε u = (1-ε u)*0 by rw [sub_mul, one_mul, hi, sub_self, mul_zero])
  have hup : u^N = u := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hNpos
    rw [hl, add_comm]
    clear hl
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ, ih]; exact he₁_idem
  refine ⟨u, he₁_idem, ?_, fun x hx => (hmem_iff x).mp (ideal_pow_mono hil N hx)⟩
  exact hup ▸ (Ideal.pow_mem_pow (show u ∈ aug k A from hu0) N)

def Sufficient (n M : ℕ+) : Prop :=
  ∀ d : ℕ, ∀ m : ℕ+, (n : ℕ) = d * (m : ℕ) → PrimarySize m →
    ∃ r : ℕ+, IsUniversalKillingExponent.{0, 0} m r ∧ d * (r : ℕ) ∣ (M : ℕ)

set_option maxHeartbeats 2400000 in
private lemma artin (n M : ℕ+) (hs : Sufficient n M) (k A : Type)
    [CommRing k] [IsLocalRing k] [IsArtinianRing k] [CommRing A] [HopfAlgebra k A]
    (b : Module.Basis (Fin (n : ℕ)) k A) : IsKilledBy k A M := by
  classical
  let _ : Module.Free k A := Module.Free.of_basis b
  let _ : Module.Finite k A := Module.Finite.of_basis b
  let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
  let F := IsLocalRing.ResidueField k
  let K := AlgebraicClosure F
  let _ : Algebra k K := ((algebraMap F K).comp (IsLocalRing.residue k)).toAlgebra
  let B := K ⊗[k] A
  let _ : IsArtinianRing B := IsArtinianRing.of_finite K B
  obtain ⟨i, hi⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  obtain ⟨j, hj⟩ := IsArtinianRing.isNilpotent_nilradical (R := B)
  let N := i+j+1
  have hNpos : 1 ≤ N := by unfold N; omega
  have ha : nilradical A ^ N = ⊥ :=
    le_antisymm ((Ideal.pow_le_pow_right (show i ≤ N by unfold N; omega)).trans (le_of_eq hi)) bot_le
  have hb : nilradical B ^ N = ⊥ :=
    le_antisymm ((Ideal.pow_le_pow_right (show j ≤ N by unfold N; omega)).trans (le_of_eq hj)) bot_le
  obtain ⟨u, hu, hum, hux⟩ := projector k A N ha hNpos
  let I₀ := aug k A
  let A₁ := A ⧸ I₀ ^ N
  have hI₀N_idem : I₀ ^ N = I₀ ^ (2 * N) := by
    refine le_antisymm ?_ (Ideal.pow_le_pow_right (by omega))
    intro x hx
    rw [two_mul, pow_add, hux x hx]
    exact Ideal.mul_mem_mul hum hx
  have : ((I₀ ^ N).restrictScalars k).IsCoideal := by
    constructor
    · intro x hx
      have hle : I₀ ^ N ≤ I₀ := Ideal.pow_le_self (by omega)
      exact hle hx
    · intro x hx
      let q : A →ₐ[k] A₁ := Ideal.Quotient.mkₐ k (I₀ ^ N)
      let φ : A →ₐ[k] (A₁ ⊗[k] A₁) :=
        (Algebra.TensorProduct.map q q).comp (Bialgebra.comulAlgHom k A)
      change φ x = 0
      let J := Ideal.map (Ideal.Quotient.mk (I₀ ^ N)) I₀
      have hJN : J ^ N = ⊥ := by
        rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      let K₁ : Ideal (A₁ ⊗[k] A₁) := Ideal.map (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₁) J
      let K₂ : Ideal (A₁ ⊗[k] A₁) := Ideal.map (Algebra.TensorProduct.includeRight : A₁ →ₐ[k] A₁ ⊗[k] A₁) J
      have hK₁ : K₁ ^ N = ⊥ := by rw [← Ideal.map_pow, hJN, Ideal.map_bot]
      have hK₂ : K₂ ^ N = ⊥ := by rw [← Ideal.map_pow, hJN, Ideal.map_bot]
      have hK12 : (K₁ ⊔ K₂) ^ (2 * N) = ⊥ := by
        have hle : (K₁ ⊔ K₂) ^ (2 * N) ≤ K₁ ^ N ⊔ K₂ ^ N :=
          ideal_sup_pow_le K₁ K₂ (2 * N) N N (by omega)
        rw [hK₁, hK₂, sup_bot_eq] at hle
        exact le_antisymm hle bot_le
      -- Show φ(I₀) ⊆ K₁ ⊔ K₂
      have hφI₀ : ∀ a ∈ I₀, φ a ∈ K₁ ⊔ K₂ := by
        intro a ha
        have hsplit : φ a = (φ a - 1 ⊗ₜ[k] q a) + 1 ⊗ₜ[k] q a := by ring
        rw [hsplit]
        refine Ideal.add_mem _ ?_ ?_
        · -- φ a - 1 ⊗ₜ q a ∈ K₁
          have h1 : φ a - 1 ⊗ₜ[k] q a =
              ∑ i ∈ (ℛ k a).index,
                (q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i))) ⊗ₜ[k]
                  q ((ℛ k a).right i) := by
            dsimp [φ]
            rw [Bialgebra.comulAlgHom_apply, ← (ℛ k a).eq, map_sum]
            have ha' : (1 : A₁) ⊗ₜ[k] q a =
                ∑ i ∈ (ℛ k a).index,
                  algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i)) ⊗ₜ[k]
                    q ((ℛ k a).right i) := by
              conv_lhs => rw [← Coalgebra.sum_counit_smul (ℛ k a), map_sum, TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                Algebra.smul_def, mul_one]
            rw [ha', ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [TensorProduct.sub_tmul]
          rw [h1]
          refine Ideal.sum_mem _ fun i _ => ?_
          have hker : (ℛ k a).left i - algebraMap k A (Coalgebra.counit (R := k) ((ℛ k a).left i)) ∈ I₀ := by
            simp [I₀, RingHom.mem_ker]
          have hqker : q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i)) ∈ J := by
            have : q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i)) =
                Ideal.Quotient.mk (I₀ ^ N)
                  ((ℛ k a).left i - algebraMap k A (Coalgebra.counit (R := k) ((ℛ k a).left i))) := by
              rw [map_sub]; rfl
            rw [this]
            exact Ideal.mem_map_of_mem _ hker
          have hmul : (q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i))) ⊗ₜ[k]
              q ((ℛ k a).right i) =
              ((q ((ℛ k a).left i) - algebraMap k A₁ (Coalgebra.counit (R := k) ((ℛ k a).left i))) ⊗ₜ[k] 1) *
              (1 ⊗ₜ[k] q ((ℛ k a).right i)) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [hmul]
          exact Ideal.mem_sup_left (Ideal.mul_mem_right _ K₁ (Ideal.mem_map_of_mem _ hqker))
        · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
      have hx2N : x ∈ I₀ ^ (2 * N) := hI₀N_idem ▸ hx
      have hφx : φ x ∈ (K₁ ⊔ K₂) ^ (2 * N) := by
        have hle : Ideal.map φ.toRingHom I₀ ≤ K₁ ⊔ K₂ := by
          rw [Ideal.map_le_iff_le_comap]
          exact hφI₀
        have : φ x ∈ Ideal.map φ.toRingHom (I₀ ^ (2 * N)) := Ideal.mem_map_of_mem _ hx2N
        rw [Ideal.map_pow] at this
        exact ideal_pow_mono hle (2 * N) this
      rwa [hK12, Ideal.mem_bot] at hφx
  have : (I₀ ^ N).IsHopfIdeal k :=
    { antipode_mem := fun x hx => by
        have hle : Ideal.map (HopfAlgebra.antipodeAlgHom k A).toRingHom I₀ ≤ I₀ := by
          rw [Ideal.map_le_iff_le_comap]
          intro y hy
          simpa [I₀, RingHom.mem_ker] using hy
        have hmem : HopfAlgebra.antipodeAlgHom k A x ∈
            Ideal.map (HopfAlgebra.antipodeAlgHom k A).toRingHom (I₀ ^ N) :=
          Ideal.mem_map_of_mem _ hx
        rw [Ideal.map_pow] at hmem
        exact ideal_pow_mono hle N hmem }
  -- Now A₁ has a HopfAlgebra k A₁ instance!
  have : Module.Finite k A₁ := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ k (I₀ ^ N)).toLinearMap Ideal.Quotient.mk_surjective
  let q := Ideal.Quotient.mkₐ k (I₀^N)
  have he (x : A) (hx : x ∈ I₀^N) : (1-u)*x = 0 := by
    rw [sub_mul, one_mul, ← hux x hx, sub_self]
  let s : A₁ →ₗ[k] A := ((I₀^N).restrictScalars k).liftQ (LinearMap.mul k A (1-u))
    (fun x hx => he x hx)
  let _ : Module.Projective k A₁ := Module.Projective.of_split s q.toLinearMap (by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q ((1-u)*x) = q x
    rw [map_mul, map_sub, map_one, show q u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hum,
      sub_zero, one_mul])
  let _ : Module.Free k A₁ := Module.free_of_flat_of_isLocalRing
  have hn : Module.finrank K B = (n : ℕ) := by
    rw [Module.finrank_eq_card_basis (b.baseChange K), Fintype.card_fin]
  obtain ⟨d, hd, hp, hz⟩ := geometric n K B hn N hNpos hb
  rw [rank_base k K A N] at hd hp
  let m := Module.finrank k A₁
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro h
    change (n : ℕ) = d*m at hd
    exact n.ne_zero (by rw [hd, h, mul_zero]))
  obtain ⟨r, hr, hdiv⟩ := hs d ⟨m, hm⟩ hd hp
  have hk : IsKilledBy k A₁ r := hr k A₁ (by
    ext p
    rw [Module.rankAtStalk_eq_finrank_of_free]
    rfl)
  let h := coordinatePower k A d
  have huB : (1 : K) ⊗ₜ[k] u ∈ (aug K B)^N := by
    unfold B
    rw [aug_base, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) hum
  have htu : (1 : K) ⊗ₜ[k] h u = 0 :=
    (convPow_includeRight (k := k) (K := K) d u).symm.trans (hz _ huB)
  have hnil : h u ∈ nilradical A := by
    rw [← b.sum_repr (h u)]
    apply Ideal.sum_mem
    intro l _
    let c := b.coord l
    let T := (TensorProduct.rid k K).toLinearMap ∘ₗ LinearMap.lTensor K c
    have hc : algebraMap k K (c (h u)) = 0 := by
      have hh := congrArg T htu
      simpa [T, Algebra.smul_def] using hh
    have hc' : IsLocalRing.residue k (c (h u)) = 0 :=
      (algebraMap F K).injective (hc.trans (map_zero (algebraMap F K)).symm)
    have hmem : c (h u) ∈ nilradical k := by
      rw [IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf]
      intro P
      rw [IsLocalRing.eq_maximalIdeal P.isMaximal]
      exact (IsLocalRing.residue_eq_zero_iff _).mp hc'
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (show algebraMap k A (c (h u)) ∈ nilradical A from
      (show IsNilpotent (c (h u)) from hmem).map (algebraMap k A))
  have hzero : h u = 0 := by
    obtain ⟨l, hl⟩ := show IsNilpotent (h u) from hnil
    have hi' : h u * h u = h u := by rw [← map_mul, hu]
    have he' (t : ℕ) : h u ^ (t+1) = h u := by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ih, hi']
    rw [← he' l, pow_succ, hl, zero_mul]
  have hfactorZero (a : A) (ha' : a ∈ I₀^N) : h a = 0 := by
    rw [hux a ha', map_mul, hzero, zero_mul]
  let g : A₁ →ₐ[k] A := Ideal.Quotient.liftₐ (I₀ ^ N) h hfactorZero
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (I₀ ^ N)
  let pre : WithConv (A₁ →ₐ[k] A) →* WithConv (A →ₐ[k] A) :=
    { toFun := fun f => toConv (f.ofConv.comp π.toAlgHom)
      map_one' := WithConv.ext (AlgHom.ext fun _ => rfl)
      map_mul' := fun f₁ f₂ => WithConv.ext (AlgHom.convMul_comp_bialgHom_distrib f₁ f₂ π) }
  let T := pre.comp (SgaExponent.postPoint (A := A₁) g)
  have hgen : T (toConv (AlgHom.id k A₁)) = toConv (AlgHom.id k A) ^ d := by
    apply WithConv.ext
    exact Ideal.Quotient.liftₐ_comp (I₀ ^ N) h hfactorZero
  have lift_kill (r : ℕ) (hl : IsKilledBy k A₁ r) : IsKilledBy k A (d*r) := by
    change (toConv (AlgHom.id k A))^(d*r) = 1
    rw [pow_mul, ← hgen, ← map_pow, show (toConv (AlgHom.id k A₁))^r = 1 from hl, map_one]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr (lift_kill r hk)).trans hdiv)

private lemma detect (B : Type) [CommRing B] [IsNoetherianRing B] (x : B)
    (h : ∀ (T : Type) [CommRing T] [IsLocalRing T] [IsArtinianRing T] (f : B →+* T),
      f x = 0) : x = 0 := by
  classical
  by_contra hn
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({x} : Set B) : Ideal B).annihilator
    (by
      intro he
      have hh : (1 : B) ∈ (Ideal.span ({x} : Set B) : Ideal B).annihilator := he ▸ trivial
      exact hn (by simpa using (Submodule.mem_annihilator.mp hh) x (Ideal.subset_span (by simp))))
  let _ : P.IsMaximal := hP
  let R := Localization.AtPrime P
  let m := IsLocalRing.maximalIdeal R
  let f := algebraMap B R
  have hh : f x ∈ ⨅ i : ℕ, m^i := by
    rw [Ideal.mem_iInf]
    intro i
    by_cases hi : i = 0
    · simp [hi]
    have hne : m^i ≠ ⊤ := (Ideal.pow_le_self hi).trans_lt
      (IsLocalRing.maximalIdeal.isMaximal R).lt_top |>.ne
    let T := R ⧸ m^i
    let _ : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr hne
    let _ : IsLocalRing T := IsLocalRing.of_surjective' (Ideal.Quotient.mk (m^i))
      Ideal.Quotient.mk_surjective
    let _ : IsArtinianRing T := by
      apply (isArtinianRing_iff_isNilpotent_maximalIdeal T).mpr
      let q := Ideal.Quotient.mk (m^i)
      have hm : IsLocalRing.maximalIdeal T ≤ Ideal.map q m := by
        intro y hy
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.mem_map_of_mem q (show z ∈ m from fun hz => hy (IsUnit.map q hz))
      refine ⟨i, le_antisymm ((ideal_pow_mono hm i).trans ?_) bot_le⟩
      rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
      intro z hz
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h T ((Ideal.Quotient.mk (m^i)).comp f))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal R).ne_top,
    Ideal.mem_bot] at hh
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl R x).mp hh
  apply s.property
  apply hle
  rw [Submodule.mem_annihilator]
  intro y hy
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
  rw [smul_eq_mul, ← mul_assoc, hs, zero_mul]

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 1200000 in
open SgaExponent in
theorem reduce (n M : ℕ+) (hs : Sufficient n M) :
    IsUniversalKillingExponent.{0, 0} n M := by
  classical
  let B := FramedRing (n : ℕ)
  let t : Tables (n : ℕ) B := ⟨universalTable, universalTable_law⟩
  let b₀ := tableBasis t
  have hu : IsKilledBy B (TableAlg t) M := by
    apply (killed_iff_table_powers b₀ _).mpr
    rw [framedTable_tableBasis]
    intro i j
    apply sub_eq_zero.mp
    apply detect
    intro K _ _ _ f
    let tf : Tables (n : ℕ) K := tableEquiv f
    let bf := tableBasis tf
    have h := (killed_iff_table_powers bf M).mp (artin n M hs K (TableAlg tf) bf) i j
    rw [framedTable_tableBasis tf] at h
    rw [RingHom.map_sub, map_identity_powers, map_identity_powers, sub_eq_zero]
    exact h
  have h0 := (killed_iff_table_powers b₀ _).mp hu
  rw [framedTable_tableBasis] at h0
  intro R _ A _ _ _ _ hr
  apply killed_projective_of_free (n : ℕ) _ R A hr
  intro S V _ _ _ b
  let tb : Tables (n : ℕ) S := ⟨framedTable b, framedTable_law b⟩
  let f := specialize tb
  have hspec : f ∘ universalTable = framedTable b := funext (specialize_var tb)
  apply (killed_iff_table_powers b _).mpr
  intro i j
  have h := congrArg f (h0 i j)
  change f (convPowers universalTable _ _ _ _) = f (convPowers universalTable _ _ _ _) at h
  simpa only [map_identity_powers, hspec] using h


private lemma sqfree_bound (n : ℕ+) (hn : Squarefree (n : ℕ)) :
    IsUniversalKillingExponent.{0, 0} n n := by
  apply reduce
  rintro d m hd ⟨p, r, hp, hm⟩
  refine ⟨m, ?_, dvd_of_eq hd.symm⟩
  cases r with
  | zero =>
    have : m = 1 := by simpa using hm
    rw [this]
    exact isUniversalKillingExponent_one
  | succ r =>
    cases r with
    | zero =>
      rw [pow_one] at hm
      exact Orbit.universal _ _ (Orbit.prime_criterion (hm.symm ▸ hp))
    | succ r =>
      have hdv : p*p ∣ (n : ℕ) := by
        rw [hd, hm, ← sq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) d
      exact (hp.not_isUnit (hn p hdv)).elim

private lemma twelve_bound : IsUniversalKillingExponent.{0, 0} 12 24 := by
  apply reduce
  rintro d m hd ⟨p, r, hp, hm⟩
  change 12 = d * (m : ℕ) at hd
  have hm12 : (m : ℕ) ∣ 12 := ⟨d, hd.trans (mul_comm ..)⟩
  have hcase : (m : ℕ) = 1 ∨ Nat.Prime (m : ℕ) ∨ (m : ℕ) = 4 := by
    match r with
    | 0 => exact Or.inl hm
    | 1 => rw [hm, pow_one]; exact Or.inr (Or.inl hp)
    | r+2 =>
      rw [hm] at hm12
      have h2 := dvd_trans (pow_dvd_pow p (show 2 ≤ r+2 by omega)) hm12
      have hh := Nat.le_of_dvd (by decide : 0 < 12) h2
      have hx := hp.two_le
      have hle : p ≤ 3 := by nlinarith
      have he : p = 2 := by
        interval_cases p
        · rfl
        · exact absurd h2 (by decide)
      subst p
      cases r with
      | zero => exact Or.inr (Or.inr hm)
      | succ r =>
        exact absurd (dvd_trans (pow_dvd_pow 2 (show 3 ≤ r+1+2 by omega)) hm12) (by decide)
  rcases hcase with h|h|h
  · have he : m = 1 := Subtype.ext h
    subst m
    exact ⟨1, isUniversalKillingExponent_one, by rw [← hd]; decide⟩
  · exact ⟨m, Orbit.universal _ _ (Orbit.prime_criterion h), by rw [← hd]; decide⟩
  · rw [h] at hd
    have : d = 3 := by omega
    subst d
    have he : m = 4 := Subtype.ext h
    subst m
    exact ⟨8, isUniversalKillingExponent_four_eight, by decide⟩

set_option maxHeartbeats 1600000 in
private lemma product_power (R D A : Type) [CommRing R] [CommRing D] [CommRing A]
    [HopfAlgebra R D] [HopfAlgebra R A] (m : ℕ) (x : A) :
    (toConv (AlgHom.id R (D ⊗[R] A)) ^ m).ofConv (1 ⊗ₜ[R] x) =
      1 ⊗ₜ[R] ((toConv (AlgHom.id R A) ^ m).ofConv x) := by
  have z (Y : Type) [CommRing Y] [HopfAlgebra R Y] (a : Y) :
      (toConv (AlgHom.id R Y) ^ 0).ofConv a = Coalgebra.counit (R := R) a • (1 : Y) := by
    simp [AlgHom.convOne_def, Algebra.algebraMap_eq_smul_one]
  have next (Y : Type) [CommRing Y] [HopfAlgebra R Y] (l : ℕ) (a : Y) :
      (toConv (AlgHom.id R Y) ^ (l+1)).ofConv a =
        Algebra.TensorProduct.lift (toConv (AlgHom.id R Y) ^ l).ofConv (AlgHom.id R Y)
          (fun _ _ => Commute.all ..) (Coalgebra.comul (R := R) a) := by
    rw [pow_succ, AlgHom.convMul_apply]
  induction m generalizing x with
  | zero =>
    rw [z (D ⊗[R] A), z A]
    simp [Algebra.TensorProduct.one_def, Coalgebra.counit]
  | succ m ih =>
    rw [next (D ⊗[R] A), next A]
    have hc : Coalgebra.comul (R := R) ((1 : D) ⊗ₜ[R] x) =
        ∑ i ∈ (ℛ R x).index, ((1 : D) ⊗ₜ[R] (ℛ R x).left i) ⊗ₜ[R] ((1 : D) ⊗ₜ[R] (ℛ R x).right i) := by
      change AlgebraTensorModule.tensorTensorTensorComm R R R R D D A A
        ((Coalgebra.comul (R := R) (1 : D)) ⊗ₜ[R] (Coalgebra.comul (R := R) x)) = _
      rw [← (ℛ R x).eq, show Coalgebra.comul (R := R) (1 : D) = (1 : D) ⊗ₜ[R] 1 from
        map_one (Bialgebra.comulAlgHom R D)]
      simp [TensorProduct.tmul_sum]
    rw [hc, map_sum, ← (ℛ R x).eq, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ih, Algebra.TensorProduct.tmul_mul_tmul]

set_option maxHeartbeats 1600000 in
private lemma twelve_obstruction : ¬ IsUniversalKillingExponent.{0, 0} 12 12 := by
  intro h
  apply Witness.not_four
  have h4 : IsUniversalKillingExponent.{0, 0} 4 12 := by
    intro S _ V _ _ _ _ hr
    apply killed_projective_of_free 4 12 S V hr
    intro R A _ _ _ b
    classical
    rcases subsingleton_or_nontrivial R with hR|hR
    · apply WithConv.ext
      apply AlgHom.ext
      intro x
      apply b.repr.injective
      ext i
      exact Subsingleton.elim _ _
    let G := Multiplicative (ZMod 3)
    let D := MonoidAlgebra R G
    let b' := (MonoidAlgebra.basis G R).tensorProduct b
    let _ := Module.Free.of_basis b'
    let _ := Module.Finite.of_basis b'
    have h12 : IsKilledBy R (D ⊗[R] A) 12 := h R _ (by
      ext p
      rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis b']
      simp [G, ZMod.card])
    let π : D ⊗[R] A →ₐ[R] A := Algebra.TensorProduct.lift
      ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R D)) (AlgHom.id R A)
        (fun _ _ => Commute.all ..)
    have hπ (x : A) : π ((1 : D) ⊗ₜ[R] x) = x := by simp [π]
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    have e := product_power R D A 12 x
    have e0 := product_power R D A 0 x
    unfold IsKilledBy at h12
    rw [h12] at e
    rw [pow_zero, pow_zero] at e0
    simpa only [hπ] using congrArg π (e.symm.trans e0)
  exact universal_gcd 4 12 8 h4 isUniversalKillingExponent_four_eight

end
end PrimaryReduction

theorem optimal_exponent.variants.primary_reduction (n M : ℕ+)
    (h : ∀ d : ℕ, ∀ m : ℕ+, (n : ℕ) = d * (m : ℕ) →
      (∃ p r : ℕ, Nat.Prime p ∧ (m : ℕ) = p^r) →
      ∃ r : ℕ+, IsUniversalKillingExponent.{0, 0} m r ∧ d * (r : ℕ) ∣ (M : ℕ)) :
    IsUniversalKillingExponent.{0, 0} n M :=
  PrimaryReduction.reduce n M h

theorem optimal_exponent.variants.squarefree (n : ℕ+) (hn : Squarefree (n : ℕ)) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) = n := by
  let T : Set ℕ := (↑) '' {m | IsUniversalKillingExponent.{0, 0} n m}
  have hm : (n : ℕ) ∈ T := ⟨n, PrimaryReduction.sqfree_bound n hn, rfl⟩
  obtain ⟨a, ha, heq⟩ := csInf_mem ⟨(n : ℕ), hm⟩
  exact le_antisymm (csInf_le' hm) (heq ▸ Nat.le_of_dvd a.pos (rank_dvd_universal n a ha))

theorem optimal_exponent.variants.six :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 6 m} : Set ℕ) = 6 :=
  optimal_exponent.variants.squarefree 6 (by
    change Squarefree (6 : ℕ)
    intro x hx
    have hh := Nat.le_of_dvd (by decide : 0 < 6) hx
    have hu : x ≤ 2 := by nlinarith
    interval_cases x
    · exact absurd hx (by decide)
    · exact isUnit_one
    · exact absurd hx (by decide))

theorem optimal_exponent.variants.twelve :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 12 m} : Set ℕ) = 24 := by
  let T : Set ℕ := (↑) '' {m | IsUniversalKillingExponent.{0, 0} 12 m}
  have hm : (24 : ℕ) ∈ T := ⟨24, PrimaryReduction.twelve_bound, rfl⟩
  have hle : sInf T ≤ 24 := csInf_le' hm
  obtain ⟨a, ha, heq⟩ := csInf_mem ⟨24, hm⟩
  have hd : 12 ∣ (a : ℕ) := rank_dvd_universal 12 a ha
  have hp := a.pos
  have hn : (a : ℕ) ≠ 12 := by
    intro h
    have H : a = 12 := Subtype.ext h
    change IsUniversalKillingExponent.{0, 0} 12 a at ha
    rw [H] at ha
    exact PrimaryReduction.twelve_obstruction ha
  change sInf T = 24
  omega

end FiniteLocallyFreeGroupSchemeExponent
