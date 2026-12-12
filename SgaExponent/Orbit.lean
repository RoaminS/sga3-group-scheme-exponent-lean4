module

public import SgaExponent.Deligne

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

open WithConv Coalgebra SgaExponent
open scoped TensorProduct

noncomputable section

variable {R : Type*} [CommRing R]

variable {A : Type*} [CommRing A] [HopfAlgebra R A]

abbrev Pt (R A : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A] :=
  WithConv (A →ₐ[R] R)

def shift (g : Pt R A) : A →ₐ[R] A :=
  (toConv (AlgHom.id R A) * postPoint (Algebra.ofId R A) g).ofConv

def rho : Pt R A →* Module.End R A where
  toFun g := (shift g).toLinearMap
  map_one' := by
    change (toConv (AlgHom.id R A) * postPoint (Algebra.ofId R A)
      (1 : Pt R A)).ofConv.toLinearMap = _
    rw [map_one, mul_one]
    rfl
  map_mul' g h := by
    have H := (postPoint (shift g)).map_mul (toConv (AlgHom.id R A))
      (postPoint (Algebra.ofId R A) h)
    have h1 : postPoint (shift g) (toConv (AlgHom.id R A)) = toConv (shift g) := rfl
    have h2 : postPoint (shift g) (postPoint (Algebra.ofId R A) h) =
        postPoint (Algebra.ofId R A) h := by
      apply WithConv.ext
      apply AlgHom.ext
      intro x
      exact (shift g).commutes (h.ofConv x)
    rw [h1, h2] at H
    change toConv ((shift g).comp (shift h)) =
      (toConv (AlgHom.id R A) * postPoint (Algebra.ofId R A) g) *
        postPoint (Algebra.ofId R A) h at H
    rw [mul_assoc, ← map_mul] at H
    exact congrArg (fun u : WithConv (A →ₐ[R] A) => u.ofConv.toLinearMap) H.symm

lemma value (g : Pt R A) (x : A) :
    Bialgebra.counitAlgHom R A (rho g x) = g.ofConv x := by
  let e := Bialgebra.counitAlgHom R A
  have H := (postPoint e).map_mul (toConv (AlgHom.id R A)) (postPoint (Algebra.ofId R A) g)
  have he : postPoint e (toConv (AlgHom.id R A)) = 1 := by
    apply WithConv.ext
    ext z
    simp [postPoint, e, AlgHom.convOne_def]
  have hg : postPoint e (postPoint (Algebra.ofId R A) g) = g := by
    apply WithConv.ext
    ext z
    simp [postPoint, e, Algebra.ofId_apply]
  rw [he, hg, one_mul] at H
  exact congrArg (fun u : Pt R A => u.ofConv x) H

lemma expand {B : Type*} [CommRing B] [Algebra R B]
    (u v : WithConv (A →ₐ[R] B)) (x : A) :
    (u*v).ofConv x = ∑ i ∈ (ℛ R x).index,
      u.ofConv ((ℛ R x).left i) * v.ofConv ((ℛ R x).right i) := by
  rw [AlgHom.convMul_apply, ← (ℛ R x).eq, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul]

/-- Cyclic functionals supported on the fixed locus of a translation. -/
lemma support (g : Pt R A) (F : A →ₗ[R] R)
    (hf : ∀ x y, F (y * rho g x) = F (y * x)) (x : A) :
    F 1 * g.ofConv x = F 1 * (1 : Pt R A).ofConv x := by
  let i := toConv (AlgHom.id R A)
  let j := postPoint (A := A) (Algebra.ofId R A)
  have H : F ((i⁻¹ * (i * j g)).ofConv x) = F ((i⁻¹ * (i * j 1)).ofConv x) := by
    rw [expand, expand, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change F (_ * rho g _) = F (_ * rho (1 : Pt R A) _)
    rw [map_one, one_apply_eq_self, hf]
  rw [inv_mul_cancel_left, inv_mul_cancel_left] at H
  change F (algebraMap R A (g.ofConv x)) = F (algebraMap R A ((1 : Pt R A).ofConv x)) at H
  simpa only [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm] using H

lemma lift_scalar (g : Pt R A) (r : R)
    (h : ∀ x, r * g.ofConv x = r * (1 : Pt R A).ofConv x) (x : A) :
    r • rho g x = r • x := by
  let i := toConv (AlgHom.id R A)
  let j := postPoint (A := A) (Algebra.ofId R A)
  have H : r • (i * j g).ofConv x = r • (i * j 1).ofConv x := by
    rw [expand, expand, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let y := (ℛ R x).right k
    change r • (i.ofConv _ * algebraMap R A (g.ofConv y)) =
      r • (i.ofConv _ * algebraMap R A ((1 : Pt R A).ofConv y))
    have hy := congrArg (algebraMap R A) (h y)
    rw [map_mul, map_mul] at hy
    rw [Algebra.smul_def, Algebra.smul_def]
    rw [mul_left_comm (algebraMap R A r) (i.ofConv ((ℛ R x).left k)), hy, mul_left_comm]
  rw [map_one, mul_one] at H
  exact H

variable {n : ℕ}

def tr (b : Module.Basis (Fin n) R A) : Module.End R A →ₗ[R] R :=
  { toFun := fun U => (LinearMap.toMatrixAlgEquiv b U).trace
    map_add' := by intro U V; rw [map_add, Matrix.trace_add]
    map_smul' := by
      intro c U
      simp only [map_smul, Matrix.trace_smul, RingHom.id_apply] }

lemma cyclic (b : Module.Basis (Fin n) R A) (U V : Module.End R A) :
    tr b (U*V) = tr b (V*U) := by
  change (LinearMap.toMatrixAlgEquiv b (U*V)).trace =
    (LinearMap.toMatrixAlgEquiv b (V*U)).trace
  rw [map_mul, map_mul, Matrix.trace_mul_comm]

lemma trace_support (b : Module.Basis (Fin n) R A) (g : Pt R A) (x : A) :
    tr b (rho g) • rho g x = tr b (rho g) • x := by
  let L : A →ₗ[R] Module.End R A := LinearMap.mul R A
  let F : A →ₗ[R] R := (tr b).comp ((LinearMap.mul R (Module.End R A)).flip (rho g) ∘ₗ L)
  have h1 : F 1 = tr b (rho g) := by
    have e : L 1 = 1 := by ext y; exact one_mul y
    change tr b (L 1 * rho g) = _
    rw [e, one_mul]
  have hf (u v : A) : F (v * rho g u) = F (v*u) := by
    have hL : L (v * rho g u) * rho g = (L v * rho g) * L u := by
      ext w
      change v * shift g u * shift g w = v * shift g (u*w)
      rw [map_mul, mul_assoc]
    have hR : L u * (L v * rho g) = L (v*u) * rho g := by
      ext w
      change u * (v * shift g w) = v*u * shift g w
      ring
    change tr b (L (v * rho g u) * rho g) = tr b (L (v*u) * rho g)
    rw [hL, cyclic b _ (L u), hR]
  rw [← h1]
  exact lift_scalar g _ (support g F hf) x

open Finset Polynomial

lemma orbit_rel (g : Pt R A) (c : ℕ → R)
    (h : ∑ i ∈ range (n+1), c i • rho (g^i) = 0) (j : ℕ) :
    ∑ i ∈ range (n+1), c i • rho (g^(i*j)) = 0 := by
  have hp (u : Pt R A) (x : A) :
      u.ofConv (coordinatePower R A j x) = (u^j).ofConv x := by
    have H := (postPoint u.ofConv).map_pow (toConv (AlgHom.id R A)) j
    exact congrArg (fun v : Pt R A => v.ofConv x) H
  have hz (x : A) : ∑ i ∈ range (n+1), c i * (g^(i*j)).ofConv x = 0 := by
    have H := congrArg (fun f : Module.End R A =>
      Bialgebra.counitAlgHom R A (f (coordinatePower R A j x))) h
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      smul_eq_mul, value, hp, pow_mul, LinearMap.zero_apply, map_zero] using H
  ext x
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  let u := toConv (AlgHom.id R A)
  let v := postPoint (A := A) (Algebra.ofId R A)
  change ∑ i ∈ range (n+1), c i • (u * v (g^(i*j))).ofConv x = 0
  simp only [expand, Finset.smul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  let y := (ℛ R x).right k
  let z := (ℛ R x).left k
  change ∑ i ∈ range (n+1), c i • (z * algebraMap R A ((g^(i*j)).ofConv y)) = 0
  simp only [Algebra.smul_def, mul_left_comm (algebraMap R A _) z, ← map_mul,
    ← mul_sum, ← map_sum, hz, map_zero, mul_zero]

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def coeffs (M : Mat n R) (i : ℕ) := M.charpoly.coeff (n-i)

lemma cayley [Nontrivial R] (M : Mat n R) :
    ∑ i ∈ range (n+1), coeffs M i • M^(n-i) = 0 := by
  have H := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range] at H
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at H
  simpa only [Nat.add_sub_cancel, coeffs] using
    (Finset.sum_range_reflect (fun i => M.charpoly.coeff i • M^i) (n+1)).trans H

lemma orbit_charpoly [Nontrivial R] (b : Module.Basis (Fin n) R A) (g : Pt R A) :
    let M := LinearMap.toMatrixAlgEquiv b (rho g⁻¹)
    ∀ j : ℕ, ∑ i ∈ range (n+1), coeffs M i • rho (g^(i*j)) = 0 := by
  intro M
  apply orbit_rel
  let e := LinearMap.toMatrixAlgEquiv b
  have H : ∑ i ∈ range (n+1), coeffs M i • rho ((g⁻¹)^(n-i)) = 0 := by
    apply e.injective
    simp only [map_sum, map_smul, map_pow, map_zero]
    exact cayley M
  have H' := congrArg (fun U : Module.End R A => U * rho (g^n)) H
  simp only [sum_mul, smul_mul_assoc, ← map_mul, zero_mul] at H'
  refine Eq.trans (sum_congr rfl fun i hi => ?_) H'
  have hi' : n - i + i = n := Nat.sub_add_cancel (by simpa using hi)
  have he : (g⁻¹)^(n-i) * g^n = g^i := by
    rw [inv_pow, inv_mul_eq_iff_eq_mul, ← pow_add, hi']
  rw [he]

/-- Scalar consequences of a regular translation. -/
structure Law (n : ℕ) (x : R) (c t : ℕ → R) : Prop where
  first : c 0 = 1
  recurrence : ∀ j : ℕ, ∑ i ∈ range (n+1), c i * x^(i*j) = 0
  support : ∀ i : ℕ, t i * (x^i - 1) = 0
  trace : ∑ i ∈ range (n+1), c i * t i = 0
  dim : t 0 = n
  realization : ∃ M : Mat n R, c = coeffs M ∧ ∀ i, t i = (M^i).trace
  period : ∃ k : ℕ, x^(n^k) = 1

def Criterion (n m : ℕ) : Prop :=
  ∀ (S : Type) [CommRing S] (x : S) (c t : ℕ → S), Law n x c t → x^m = 1

section
variable {B D : Type} [CommRing B] [CommRing D] [HopfAlgebra B D]

set_option maxHeartbeats 1600000 in
lemma point (hn : 0 < n) {m : ℕ} (proof : Criterion n m)
    (b : Module.Basis (Fin n) B D) (g : Pt B D) : g^m = 1 := by
  classical
  rcases subsingleton_or_nontrivial B with hB|hB
  · apply WithConv.ext
    apply AlgHom.ext
    intro y
    exact Subsingleton.elim _ _
  let e := LinearMap.toMatrixAlgEquiv b
  let M := e (rho g⁻¹)
  let S := Algebra.adjoin B ({rho g} : Set (Module.End B D))
  let _ : CommRing S := { (inferInstance : Ring S) with
    mul_comm := by
      intro a z
      obtain ⟨p,hp⟩ := show ∃ p : B[X], aeval (rho g) p = a.val from by
        have h := a.property
        change a.val ∈ Algebra.adjoin B ({rho g} : Set (Module.End B D)) at h
        rw [Algebra.adjoin_singleton_eq_range_aeval] at h
        exact h
      obtain ⟨q,hq⟩ := show ∃ q : B[X], aeval (rho g) q = z.val from by
        have h := z.property
        change z.val ∈ Algebra.adjoin B ({rho g} : Set (Module.End B D)) at h
        rw [Algebra.adjoin_singleton_eq_range_aeval] at h
        exact h
      apply Subtype.ext
      change a.val*z.val = z.val*a.val
      rw [← hp, ← hq, ← map_mul, ← map_mul, mul_comm p q] }
  have inj : Function.Injective S.val := fun _ _ h => Subtype.ext h
  let x : S := ⟨rho g, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let f := algebraMap B S
  let c (i : ℕ) := f (coeffs M i)
  let t (i : ℕ) := f ((M^i).trace)
  have hx (i : ℕ) : S.val (x^i) = rho (g^i) := by
    rw [map_pow, map_pow]
    rfl
  have hperiod : ∃ k : ℕ, x^(n^k) = 1 := by
    let _ : Module.Free B D := Module.Free.of_basis b
    let _ : Module.Finite B D := Module.Finite.of_basis b
    obtain ⟨k, hk⟩ := exists_universal_power_killing_exponent ⟨n, hn⟩
    have h : IsKilledBy B D (n^(k : ℕ)) := hk B D (by
      ext p
      rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis b,
        Fintype.card_fin]
      rfl)
    have hg : g^(n^(k : ℕ)) = 1 := by
      have hh := congrArg (postPoint g.ofConv) h
      rw [map_pow, map_one] at hh
      exact hh
    refine ⟨k, inj ?_⟩
    rw [hx, hg, map_one, map_one]
  have hrec (j : ℕ) : ∑ i ∈ range (n+1), c i * x^(i*j) = 0 := by
    apply inj
    simp only [map_sum, c, f, ← Algebra.smul_def, map_smul, hx, map_zero]
    exact orbit_charpoly b g j
  have hsup (i : ℕ) : t i * (x^i-1) = 0 := by
    apply inj
    simp only [t, f, ← Algebra.smul_def, map_smul, map_sub, hx, map_one, map_zero, smul_sub]
    rw [sub_eq_zero]
    have hm : (M^i).trace = tr b (rho ((g⁻¹)^i)) := by
      rw [map_pow]
      change _ = (e _).trace
      rw [map_pow]
    rw [hm]
    ext y
    have h := trace_support b ((g⁻¹)^i) (rho (g^i) y)
    rw [← mul_apply_eq_comp, ← map_mul, inv_pow, inv_mul_cancel, map_one] at h
    rw [inv_pow]
    exact h.symm
  have ht : ∑ i ∈ range (n+1), c i * t i = 0 := by
    obtain ⟨k, hk⟩ := hperiod
    have hg : rho (g^(n^k-1)) = rho g⁻¹ := by
      have h := congrArg S.val hk
      rw [hx, map_one] at h
      have he : rho (g^(n^k-1)) * rho g = 1 := by
        rw [← map_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne' ) : 1 ≤ n^k), h]
      calc
        _ = rho (g^(n^k-1)) * (rho g * rho g⁻¹) := by
          rw [← rho.map_mul g g⁻¹, mul_inv_cancel, map_one, mul_one]
        _ = _ := by rw [← mul_assoc, he, one_mul]
    have h := congrArg (tr b) (orbit_charpoly b g (n^k-1))
    have same (i : ℕ) : tr b (rho (g^(i*(n^k-1)))) = (M^i).trace := by
      rw [Nat.mul_comm i, pow_mul, map_pow, hg]
      change (e _).trace = _
      rw [map_pow]
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, same] at h
    simp only [c, t, ← map_mul, ← map_sum, show ∑ i ∈ range (n+1),
      coeffs M i * (M^i).trace = 0 from h, map_zero]
  have h0 : c 0 = 1 := by
    have H := M.charpoly_monic.coeff_natDegree
    simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at H
    simp only [c, coeffs, Nat.sub_zero, H, map_one]
  have d0 : t 0 = n := by simp [t, Matrix.trace_one]
  have real : ∃ U : Mat n S, c = coeffs U ∧ ∀ i, t i = (U^i).trace := by
    refine ⟨M.map f, ?_, ?_⟩
    · funext i
      simp only [c, coeffs, Matrix.charpoly_map, Polynomial.coeff_map]
    · intro i
      simp only [t, ← Matrix.map_pow, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
  have X := proof S x c t ⟨h0, hrec, hsup, ht, d0, real, hperiod⟩
  have H := congrArg S.val X
  rw [hx, map_one] at H
  apply WithConv.ext
  apply AlgHom.ext
  intro y
  rw [← value (g^m), ← value (1 : Pt B D), H, map_one]

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem universal (n m : ℕ+) (proof : Criterion n m) :
    IsUniversalKillingExponent.{0, 0} n m := by
  intro T _ V _ _ _ _ hr
  apply killed_projective_of_free n m T V hr
  intro R A _ _ _ b
  let B := A ⊗[R] A
  let μ : B →ₐ[A] A :=
    Algebra.TensorProduct.lift (AlgHom.id A A) (AlgHom.id R A) (fun _ _ => Commute.all ..)
  let i := toConv (AlgHom.id A B)
  have H : postPoint μ (i^(m : ℕ)) = postPoint μ (i^0) := by
    rw [map_pow, map_pow, pow_zero]
    exact point n.pos proof (b.baseChange A) (postPoint μ i)
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun v : Pt A B => v.ofConv (1 ⊗ₜ[R] x)) H
  change μ ((toConv (AlgHom.id A B) ^ (m : ℕ)).ofConv (1 ⊗ₜ[R] x)) =
    μ ((toConv (AlgHom.id A B) ^ 0).ofConv (1 ⊗ₜ[R] x)) at hx
  rw [convPow_includeRight, convPow_includeRight] at hx
  have hμ (y : A) : μ (1 ⊗ₜ[R] y) = y := by
    change (1 : A) * y = y
    exact one_mul _
  rw [hμ, hμ, pow_zero] at hx
  exact hx

end
end Orbit
end FiniteLocallyFreeGroupSchemeExponent
