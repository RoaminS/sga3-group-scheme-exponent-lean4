module

public import SgaExponent.Deligne

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent
namespace Four

open WithConv Coalgebra SgaExponent
open scoped TensorProduct

noncomputable section

variable {R : Type*} [CommRing R]

private abbrev Mat (R : Type*) := Matrix (Fin 4) (Fin 4) R

private lemma sum4 (f : Fin 4 → R) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private def minors (M : Mat R) (i j : Fin 4) :=
  M i i * M j j - M i j * M j i

private def second (M : Mat R) :=
  minors M 0 1 + minors M 0 2 + minors M 0 3 +
  minors M 1 2 + minors M 1 3 + minors M 2 3

private def minor3 (M : Mat R) (i j k : Fin 4) :=
  M i i * minors M j k - M i j * (M j i * M k k - M j k * M k i) +
  M i k * (M j i * M k j - M j j * M k i)

private def third (M : Mat R) :=
  minor3 M 0 1 2 + minor3 M 0 1 3 + minor3 M 0 2 3 + minor3 M 1 2 3

private def adj (M : Mat R) : Mat R :=
  third M • (1 : Mat R) - second M • M + M.trace • (M*M) - M*M*M

set_option maxHeartbeats 3000000 in
private lemma trace_adj (M : Mat R) : (adj M).trace = third M := by
  simp only [adj, third, minor3, second, minors, Matrix.trace, Matrix.diag_apply, sum4,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.one_apply, ite_true]
  ring

private lemma newton (M : Mat R) : 2 * second M = M.trace ^ 2 - (M*M).trace := by
  simp only [second, minors, Matrix.trace, Matrix.diag_apply, sum4, Matrix.mul_apply]
  ring

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
private lemma quartic (M : Mat R) :
    M * adj M = (M * adj M) 0 0 • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, third, minor3, second, minors, Matrix.trace, sum4, Matrix.mul_apply,
      Matrix.one_apply] <;> ring

variable {A : Type*} [CommRing A] [HopfAlgebra R A]

private abbrev Pt (R A : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A] :=
  WithConv (A →ₐ[R] R)

private def shift (g : Pt R A) : A →ₐ[R] A :=
  (toConv (AlgHom.id R A) * postPoint (Algebra.ofId R A) g).ofConv

private def rho : Pt R A →* Module.End R A where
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

private lemma value (g : Pt R A) (x : A) :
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

private lemma expand {B : Type*} [CommRing B] [Algebra R B]
    (u v : WithConv (A →ₐ[R] B)) (x : A) :
    (u*v).ofConv x = ∑ i ∈ (ℛ R x).index,
      u.ofConv ((ℛ R x).left i) * v.ofConv ((ℛ R x).right i) := by
  rw [AlgHom.convMul_apply, ← (ℛ R x).eq, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul]

/-- Cyclic functionals supported on the fixed locus of a translation. -/
private lemma support (g : Pt R A) (F : A →ₗ[R] R)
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

private lemma lift_scalar (g : Pt R A) (r : R)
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

private def tr (b : Module.Basis (Fin 4) R A) : Module.End R A →ₗ[R] R :=
  { toFun := fun U => (LinearMap.toMatrixAlgEquiv b U).trace
    map_add' := by intro U V; rw [map_add, Matrix.trace_add]
    map_smul' := by
      intro c U
      simp only [map_smul, Matrix.trace_smul, RingHom.id_apply] }

private lemma cyclic (b : Module.Basis (Fin 4) R A) (U V : Module.End R A) :
    tr b (U*V) = tr b (V*U) := by
  change (LinearMap.toMatrixAlgEquiv b (U*V)).trace =
    (LinearMap.toMatrixAlgEquiv b (V*U)).trace
  rw [map_mul, map_mul, Matrix.trace_mul_comm]

private lemma trace_support (b : Module.Basis (Fin 4) R A) (g : Pt R A) (x : A) :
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

private lemma coefficients (basis : Module.Basis (Fin 4) R A) (g : Pt R A) :
    ∃ b d : R, let T := rho g
               let a := tr basis T
               let c := d * tr basis (rho g⁻¹)
               2*b = a^2 - tr basis (T*T) ∧
               c • T - b • (T*T) + a • (T*(T*T)) - T*(T*T*T) =
                 d • (1 : Module.End R A) := by
  let e := LinearMap.toMatrixAlgEquiv basis
  let M := e (rho g)
  let N := e (rho g⁻¹)
  let d := (M * adj M) 0 0
  have hn : N*M = 1 := by
    dsimp only [N, M]
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have hq : M * adj M = d • (1 : Mat R) := quartic M
  have hc : d * N.trace = third M := by
    have hh : adj M = d • N := by
      calc
        adj M = N * (M * adj M) := by rw [← mul_assoc, hn, one_mul]
        _ = d • N := by rw [hq, mul_smul_comm, mul_one]
    rw [← trace_adj, hh, Matrix.trace_smul, smul_eq_mul]
  refine ⟨second M, d, ?_, ?_⟩
  · change 2 * second M = M.trace ^ 2 - (e (rho g * rho g)).trace
    rw [map_mul]
    exact newton M
  · change (d * N.trace) • rho g - second M • (rho g * rho g) +
        M.trace • (rho g * (rho g * rho g)) - rho g * (rho g * rho g * rho g) =
        d • (1 : Module.End R A)
    rw [hc]
    apply e.injective
    simp only [map_add, map_sub, map_mul, map_one, map_smul]
    simpa only [adj, mul_add, mul_sub, mul_smul_comm, mul_one, M] using hq

private lemma scalar_step (a b c d l x x₁ x₂ x₃ x₄ : R)
    (h : c*x₁ - b*x₂ + a*x₃ - x₄ = d*x)
    (h₁ : c - b + a - 1 = d)
    (ha₂ : a*x₂ = a*x) (ha₃ : a*x₃ = a*x)
    (hc : c*x₁ = c*x) (hc₂ : c*x₂ = c*x)
    (hl : l*x₂ = l*x) (hn : 2*b = a^2 - l) :
    x₄ - x = (1+d)*(x₂-x) ∧ 2*(x₄-x) = 0 := by
  have hb : x₄ - x = -b*(x₂-x) := by
    linear_combination -h + x*h₁ + hc + ha₃
  constructor
  · linear_combination hb + (x₂-x)*h₁ - ha₂ - hc₂
  · linear_combination 2*hb - (x₂-x)*hn - a*ha₂ + hl

set_option maxHeartbeats 1500000 in
private lemma formula (basis : Module.Basis (Fin 4) R A) (g : Pt R A) :
    ∃ d : A, ∀ x : A, rho (g^4) x - x = (1+d)*(rho (g^2) x-x) ∧
      2*(rho (g^4) x-x) = 0 := by
  obtain ⟨b, d, hn, h⟩ := coefficients basis g
  let T := rho g
  let a := tr basis T
  let c := d * tr basis (rho g⁻¹)
  let l := tr basis (T*T)
  let f := algebraMap R A
  have ch (x : A) : f c * T x - f b * T (T x) + f a * T (T (T x)) -
      T (T (T (T x))) = f d * x := by
    have H := DFunLike.congr_fun h x
    change c • T x - b • T (T x) + a • T (T (T x)) - T (T (T (T x))) = d • x at H
    simpa only [Algebra.smul_def] using H
  have hT : T 1 = 1 := map_one (shift g)
  have hc (x : A) : f c * T x = f c * x := by
    have H := trace_support basis g⁻¹ (T x)
    have hI : rho g⁻¹ (T x) = x := by
      change (rho g⁻¹ * rho g) x = x
      rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [hI] at H
    simpa only [c, f, Algebra.smul_def, map_mul, mul_assoc] using
      congrArg (fun z => f d * z) H.symm
  have ha (x : A) : f a * T x = f a * x := by
    simpa only [Algebra.smul_def] using trace_support basis g x
  have hl (x : A) : f l * T (T x) = f l * x := by
    have H := trace_support basis (g^2) x
    rw [map_pow, pow_two] at H
    rw [Algebra.smul_def, Algebra.smul_def] at H
    exact H
  refine ⟨f d, fun x => ?_⟩
  rw [map_pow, map_pow, show (4 : ℕ) = 2+2 from rfl, pow_add, pow_two]
  exact scalar_step (f a) (f b) (f c) (f d) (f l) x (T x) (T (T x))
    (T (T (T x))) (T (T (T (T x)))) (ch x) (by simpa only [hT, mul_one] using ch 1)
    ((ha (T x)).trans (ha x)) ((ha (T (T x))).trans ((ha (T x)).trans (ha x)))
    (hc x) ((hc (T x)).trans (hc x)) (hl x)
    (by simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg f hn)

/-- A multiplicative affine combination of the identity and an automorphism. -/
private lemma products (U V : A →ₐ[R] A) (surj : Function.Surjective U)
    (sq : ∀ x, U (U x) = V x) (d : A)
    (h : ∀ x, V x - x = (1+d)*(U x-x)) (x y : A) :
    (V x-x)*(V y-y) = 0 := by
  have aux (z : A) : (U z-z)*(V y-y) = 0 := by
    obtain ⟨w, rfl⟩ := surj z
    have hm := h (w*y)
    rw [map_mul, map_mul] at hm
    rw [sq, sub_eq_iff_eq_add.mp (h w), sub_eq_iff_eq_add.mp (h y)]
    rw [sub_eq_iff_eq_add.mp (h w), sub_eq_iff_eq_add.mp (h y)] at hm
    linear_combination hm
  rw [h x, mul_assoc, aux, mul_zero]

private lemma square (u : Pt R A)
    (h : ∀ x, 2*(u.ofConv x - (1 : Pt R A).ofConv x) = 0)
    (p : ∀ x y, (u.ofConv x - (1 : Pt R A).ofConv x) *
      (u.ofConv y - (1 : Pt R A).ofConv y) = 0) : u*u = 1 := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  have eq : (u*u).ofConv x - (u*1).ofConv x - (1*u).ofConv x + ((1 : Pt R A)*1).ofConv x = 0 := by
    rw [expand, expand, expand, expand, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    linear_combination p ((ℛ R x).left i) ((ℛ R x).right i)
  simp only [mul_one, one_mul] at eq
  linear_combination eq + h x

private lemma point_eight (basis : Module.Basis (Fin 4) R A) (g : Pt R A) : g^8 = 1 := by
  obtain ⟨d, h⟩ := formula basis g
  have surj : Function.Surjective (shift (g^2)) := by
    intro x
    refine ⟨rho ((g^2)⁻¹) x, ?_⟩
    change (rho (g^2) * rho ((g^2)⁻¹) : Module.End R A) x = x
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have sq (x : A) : shift (g^2) (shift (g^2) x) = shift (g^4) x := by
    change (rho (g^2) * rho (g^2) : Module.End R A) x = rho (g^4) x
    rw [← map_mul, ← pow_add]
  have hp := products (shift (g^2)) (shift (g^4)) surj sq d (fun x => (h x).1)
  let e := Bialgebra.counitAlgHom R A
  have he (x : A) : e x = (1 : Pt R A).ofConv x := by
    simp [e, AlgHom.convOne_def]
  have hv (x : A) : e (rho (g^4) x - x) = (g^4).ofConv x - (1 : Pt R A).ofConv x := by
    rw [map_sub, he x, value]
  rw [show (8 : ℕ) = 4+4 from rfl, pow_add]
  apply square
  · intro x
    simpa only [map_mul, map_ofNat, hv, map_zero] using congrArg e (h x).2
  · intro x y
    have H : (rho (g^4) x - x)*(rho (g^4) y - y) = 0 := hp x y
    simpa only [map_mul, hv, map_zero] using congrArg e H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem free_eight (b : Module.Basis (Fin 4) R A) : IsKilledBy R A 8 := by
  let B := A ⊗[R] A
  let μ : B →ₐ[A] A :=
    Algebra.TensorProduct.lift (AlgHom.id A A) (AlgHom.id R A) (fun _ _ => Commute.all ..)
  let i := toConv (AlgHom.id A B)
  have H : postPoint μ (i^8) = postPoint μ (i^0) := by
    rw [map_pow, map_pow, pow_zero]
    exact point_eight (b.baseChange A) (postPoint μ i)
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun v : Pt A B => v.ofConv (1 ⊗ₜ[R] x)) H
  change μ ((toConv (AlgHom.id A B) ^ 8).ofConv (1 ⊗ₜ[R] x)) =
    μ ((toConv (AlgHom.id A B) ^ 0).ofConv (1 ⊗ₜ[R] x)) at hx
  rw [convPow_includeRight, convPow_includeRight] at hx
  have hμ (y : A) : μ (1 ⊗ₜ[R] y) = y := by
    change (1 : A) * y = y
    exact one_mul _
  rw [hμ, hμ, pow_zero] at hx
  exact hx

end
end Four

/-- Uniform exponent eight in rank four over Type 0 base rings and algebras. -/
theorem isUniversalKillingExponent_four_eight : IsUniversalKillingExponent.{0, 0} 4 8 := by
  intro R _ A _ _ _ _ hr
  apply killed_projective_of_free 4 8 R A hr
  intro S B _ _ _ b
  exact Four.free_eight b

/-- The third iterate of doubling is the counit followed by the unit. In augmentation coordinates this is the vanishing of the matrix cube. -/
theorem rank_four_power_cube (R A : Type) [CommRing R] [CommRing A] [HopfAlgebra R A]
    [Module.Finite R A] [Module.Projective R A]
    (hr : Module.rankAtStalk (R := R) A = fun _ => 4) (x : A) :
    coordinatePower R A 2 (coordinatePower R A 2 (coordinatePower R A 2 x)) =
      coordinatePower R A 0 x := by
  rw [coordinatePower_comp, coordinatePower_comp]
  have h : IsKilledBy R A 8 := isUniversalKillingExponent_four_eight R A hr
  change (WithConv.toConv (AlgHom.id R A) ^ 8).ofConv x =
    (WithConv.toConv (AlgHom.id R A) ^ 0).ofConv x
  unfold IsKilledBy at h
  rw [h, pow_zero]

end FiniteLocallyFreeGroupSchemeExponent
