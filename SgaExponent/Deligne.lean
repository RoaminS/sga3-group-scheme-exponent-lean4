import SgaExponent.MainTheorem

/-!
# Deligne's theorem and exact optimal exponents in ranks 1 and 2

Proves:
1. `killed_by_rank_commutative` (Deligne's theorem, SGA 3 Exp. VIIA Rem. 8.5.3 / Tate–Oort 1970):
   every finite locally free commutative group scheme (i.e. cocommutative commutative Hopf algebra)
   of rank `n` over an arbitrary commutative ring `R` is killed by `n`.
2. `optimal_exponent_one` and `optimal_exponent_two`: exact determination of `optimal_exponent`
   at ranks `1` and `2`, using universal cocommutativity of rank-2 Hopf algebras over local rings.
-/

namespace FiniteLocallyFreeGroupSchemeExponent

open scoped BigOperators TensorProduct
open WithConv Coalgebra Bialgebra HopfAlgebra TensorProduct

section Deligne

/-- Convolution on `A →ₗ[R] B` is commutative whenever `A` is cocommutative and `B` is a
commutative `R`-algebra. -/
private lemma convMul_comm_of_isCocomm {R A B : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    [Coalgebra.IsCocomm R A] [CommRing B] [Algebra R B] (f g : WithConv (A →ₗ[R] B)) :
    f * g = g * f := by
  apply WithConv.ext
  have hmul_comm : (LinearMap.mul' R B).comp (TensorProduct.comm R B B).toLinearMap =
      LinearMap.mul' R B := by
    apply TensorProduct.ext'
    intro x y
    simp [mul_comm]
  change (LinearMap.mul' R B) ∘ₗ (TensorProduct.map f.ofConv g.ofConv) ∘ₗ Coalgebra.comul (R := R) =
    (LinearMap.mul' R B) ∘ₗ (TensorProduct.map g.ofConv f.ofConv) ∘ₗ Coalgebra.comul (R := R)
  calc
    (LinearMap.mul' R B) ∘ₗ (TensorProduct.map f.ofConv g.ofConv) ∘ₗ Coalgebra.comul (R := R)
        = (LinearMap.mul' R B) ∘ₗ (TensorProduct.map f.ofConv g.ofConv) ∘ₗ
            (TensorProduct.comm R A A).toLinearMap ∘ₗ Coalgebra.comul (R := R) := by
          rw [Coalgebra.IsCocomm.comm_comp_comul]
    _ = (LinearMap.mul' R B) ∘ₗ (TensorProduct.comm R B B).toLinearMap ∘ₗ
          (TensorProduct.map g.ofConv f.ofConv) ∘ₗ Coalgebra.comul (R := R) := by
          simp only [← LinearMap.comp_assoc]
          congr 1
          apply TensorProduct.ext'
          intro a₁ a₂
          simp
    _ = (LinearMap.mul' R B) ∘ₗ (TensorProduct.map g.ofConv f.ofConv) ∘ₗ
          Coalgebra.comul (R := R) := by
          rw [← LinearMap.comp_assoc, hmul_comm]

/-- Construct a `CommRing` instance on `WithConv (A →ₗ[R] B)` when `A` is cocommutative. -/
@[instance_reducible]
private noncomputable def withConvCommRing {R A B : Type*} [CommRing R] [CommRing A]
    [HopfAlgebra R A] [Coalgebra.IsCocomm R A] [CommRing B] [Algebra R B] :
    CommRing (WithConv (A →ₗ[R] B)) :=
  { (inferInstance : Ring (WithConv (A →ₗ[R] B))) with
    mul_comm := convMul_comm_of_isCocomm }

private lemma ofConv_finset_sum_comm {R A B : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    [Coalgebra.IsCocomm R A] [CommRing B] [Algebra R B] {ι : Type*} (s : Finset ι)
    (f : ι → WithConv (A →ₗ[R] B)) :
    (@Finset.sum ι (WithConv (A →ₗ[R] B)) (@withConvCommRing R A B _ _ _ _ _ _).toAddCommMonoid s f).ofConv =
    ∑ i ∈ s, (f i).ofConv := by
  classical
  let _ : CommRing (WithConv (A →ₗ[R] B)) := withConvCommRing
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg ((f i).ofConv + ·) ih

/-- Construct an `Algebra R` instance on `WithConv (A →ₗ[R] B)` compatible with its `Module R`. -/
@[instance_reducible]
private noncomputable def withConvAlgebra {R A B : Type*} [CommRing R] [CommRing A]
    [HopfAlgebra R A] [CommRing B] [Algebra R B] :
    Algebra R (WithConv (A →ₗ[R] B)) :=
  Algebra.ofModule
    (fun r f g => by
      apply WithConv.ext; apply LinearMap.ext; intro x
      change ((r • f) * g).ofConv x = r • (f * g).ofConv x
      rw [(ℛ R x).convMul_apply, (ℛ R x).convMul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => smul_mul_assoc r _ _)
    (fun r f g => by
      apply WithConv.ext; apply LinearMap.ext; intro x
      change (f * (r • g)).ofConv x = r • (f * g).ofConv x
      rw [(ℛ R x).convMul_apply, (ℛ R x).convMul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_smul_comm r _ _)

/-- Scalar embedding `B →+* WithConv (A →ₗ[R] B)` sending `b` to `x ↦ ε(x) • b`. -/
private noncomputable def scalarToConv {R A B : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    [CommRing B] [Algebra R B] : B →+* WithConv (A →ₗ[R] B) where
  toFun b := toConv ((Coalgebra.counit (R := R) (A := A)).smulRight b)
  map_one' := by
    apply WithConv.ext
    ext x
    simp [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]
  map_mul' b₁ b₂ := by
    apply WithConv.ext
    ext x
    rw [(ℛ R x).convMul_apply]
    change Coalgebra.counit (R := R) x • (b₁ * b₂) =
      ∑ i ∈ (ℛ R x).index,
        (Coalgebra.counit (R := R) ((ℛ R x).left i) • b₁) *
        (Coalgebra.counit (R := R) ((ℛ R x).right i) • b₂)
    have hsum :
        ∑ i ∈ (ℛ R x).index,
          (Coalgebra.counit (R := R) ((ℛ R x).left i) • b₁) *
          (Coalgebra.counit (R := R) ((ℛ R x).right i) • b₂) =
        (∑ i ∈ (ℛ R x).index,
          Coalgebra.counit (R := R) ((ℛ R x).left i) *
          Coalgebra.counit (R := R) ((ℛ R x).right i)) • (b₁ * b₂) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_smul_comm]
    rw [hsum]
    congr 1
    have hc := congrArg (Coalgebra.counit (R := R)) (Coalgebra.sum_counit_smul (ℛ R x))
    simpa only [map_sum, map_smul, smul_eq_mul] using hc.symm
  map_zero' := by
    apply WithConv.ext
    ext x
    simp
  map_add' b₁ b₂ := by
    apply WithConv.ext
    ext x
    simp [smul_add]

private lemma scalarToConv_mul {R A B : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    [CommRing B] [Algebra R B] (b : B) (f : WithConv (A →ₗ[R] B)) (x : A) :
    (scalarToConv (R := R) (A := A) b * f).ofConv x = b * f.ofConv x := by
  rw [(ℛ R x).convMul_apply]
  change ∑ i ∈ (ℛ R x).index, (Coalgebra.counit (R := R) ((ℛ R x).left i) • b) *
      f.ofConv ((ℛ R x).right i) = b * f.ofConv x
  have h1 :
      ∑ i ∈ (ℛ R x).index, (Coalgebra.counit (R := R) ((ℛ R x).left i) • b) *
        f.ofConv ((ℛ R x).right i) =
      b * f.ofConv (∑ i ∈ (ℛ R x).index,
        Coalgebra.counit (R := R) ((ℛ R x).left i) • (ℛ R x).right i) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  rw [h1, Coalgebra.sum_counit_smul (ℛ R x)]

private lemma coassoc_swapMid_cocomm {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    [Coalgebra.IsCocomm R A] :
    (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A).toLinearMap ∘ₗ
      (TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A))) ∘ₗ
      Coalgebra.comul (R := R) (A := A) =
    (TensorProduct.map (Coalgebra.comul (R := R) (A := A)) (Coalgebra.comul (R := R) (A := A))) ∘ₗ
      Coalgebra.comul (R := R) (A := A) := by
  let Δ := Coalgebra.comul (R := R) (A := A)
  let swapMid : ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R] ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) :=
    (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A).toLinearMap
  have hfactor :
      swapMid =
        (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor A
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
           LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
           (TensorProduct.assoc R A A A).symm.toLinearMap) ∘ₗ
        (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap := by
    apply TensorProduct.ext'
    intro ab cd
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | add u v ihu ihv => simp [TensorProduct.add_tmul, map_add, ihu, ihv]
    | tmul a b =>
      induction cd using TensorProduct.induction_on with
      | zero => simp
      | add u v ihu ihv => simp [TensorProduct.tmul_add, map_add, ihu, ihv]
      | tmul c d =>
        simp [swapMid]
  have hcomm3 :
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
        LinearMap.lTensor A Δ ∘ₗ Δ =
      LinearMap.lTensor A Δ ∘ₗ Δ := by
    have hco := Coalgebra.coassoc (R := R) (A := A)
    have hsymm : (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap = LinearMap.id := by
      ext t; simp
    have hstep :
        (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          LinearMap.rTensor A Δ ∘ₗ Δ =
        LinearMap.rTensor A Δ ∘ₗ Δ := by
      rw [← LinearMap.comp_assoc, hsymm, LinearMap.id_comp]
    calc
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
          (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          LinearMap.lTensor A Δ ∘ₗ Δ
          = (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
              (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
              (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
              LinearMap.rTensor A Δ ∘ₗ Δ := by
            rw [hco]
      _ = (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
            LinearMap.rTensor A Δ ∘ₗ Δ := by
            rw [hstep]
      _ = (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            LinearMap.rTensor A ((TensorProduct.comm R A A).toLinearMap ∘ₗ Δ) ∘ₗ Δ := by
            congr 1
            rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
      _ = (TensorProduct.assoc R A A A).toLinearMap ∘ₗ LinearMap.rTensor A Δ ∘ₗ Δ := by
            rw [Coalgebra.IsCocomm.comm_comp_comul]
      _ = LinearMap.lTensor A Δ ∘ₗ Δ := hco
  have hassoc4 :
      (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ (TensorProduct.map Δ Δ) ∘ₗ Δ =
      LinearMap.lTensor A (LinearMap.lTensor A Δ ∘ₗ Δ) ∘ₗ Δ := by
    have hmap : TensorProduct.map Δ Δ = LinearMap.rTensor (A ⊗[R] A) Δ ∘ₗ LinearMap.lTensor A Δ := by
      apply TensorProduct.ext'; intro a b; simp
    rw [hmap]
    have hnat :
        (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
          LinearMap.rTensor (A ⊗[R] A) Δ ∘ₗ LinearMap.lTensor A Δ =
        LinearMap.lTensor A (LinearMap.lTensor A Δ) ∘ₗ
          (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          LinearMap.rTensor A Δ := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      rw [← (ℛ R a).eq, TensorProduct.sum_tmul, map_sum, TensorProduct.sum_tmul,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
    calc
      (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
          (LinearMap.rTensor (A ⊗[R] A) Δ ∘ₗ LinearMap.lTensor A Δ) ∘ₗ Δ
          = ((TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
              LinearMap.rTensor (A ⊗[R] A) Δ ∘ₗ LinearMap.lTensor A Δ) ∘ₗ Δ := by
            simp only [LinearMap.comp_assoc]
      _ = (LinearMap.lTensor A (LinearMap.lTensor A Δ) ∘ₗ
            (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            LinearMap.rTensor A Δ) ∘ₗ Δ := by rw [hnat]
      _ = LinearMap.lTensor A (LinearMap.lTensor A Δ) ∘ₗ
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            LinearMap.rTensor A Δ ∘ₗ Δ) := by simp only [LinearMap.comp_assoc]
      _ = LinearMap.lTensor A (LinearMap.lTensor A Δ) ∘ₗ (LinearMap.lTensor A Δ ∘ₗ Δ) := by
            rw [Coalgebra.coassoc (R := R) (A := A)]
      _ = LinearMap.lTensor A (LinearMap.lTensor A Δ ∘ₗ Δ) ∘ₗ Δ := by
            rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
  change swapMid ∘ₗ (TensorProduct.map Δ Δ) ∘ₗ Δ = (TensorProduct.map Δ Δ) ∘ₗ Δ
  rw [hfactor]
  have hmerge :
      LinearMap.lTensor A
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
           LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
           (TensorProduct.assoc R A A A).symm.toLinearMap) ∘ₗ
        LinearMap.lTensor A (LinearMap.lTensor A Δ ∘ₗ Δ) ∘ₗ Δ =
      LinearMap.lTensor A
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
           LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
           (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
           LinearMap.lTensor A Δ ∘ₗ Δ) ∘ₗ Δ := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
    simp only [LinearMap.comp_assoc]
  calc
    ((TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor A
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
           LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
           (TensorProduct.assoc R A A A).symm.toLinearMap) ∘ₗ
        (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap) ∘ₗ
        (TensorProduct.map Δ Δ) ∘ₗ Δ
        = (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
            LinearMap.lTensor A
              ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
               LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
               (TensorProduct.assoc R A A A).symm.toLinearMap) ∘ₗ
            ((TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
              (TensorProduct.map Δ Δ) ∘ₗ Δ) := by
            simp only [LinearMap.comp_assoc]
    _ = (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
          LinearMap.lTensor A
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
             LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
             (TensorProduct.assoc R A A A).symm.toLinearMap) ∘ₗ
          (LinearMap.lTensor A (LinearMap.lTensor A Δ ∘ₗ Δ) ∘ₗ Δ) := by
          rw [hassoc4]
    _ = (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
          LinearMap.lTensor A
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
             LinearMap.rTensor A (TensorProduct.comm R A A).toLinearMap ∘ₗ
             (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
             LinearMap.lTensor A Δ ∘ₗ Δ) ∘ₗ Δ := by
          rw [hmerge]
    _ = (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
          LinearMap.lTensor A (LinearMap.lTensor A Δ ∘ₗ Δ) ∘ₗ Δ := by
          rw [hcomm3]
    _ = (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
          (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ
          (TensorProduct.map Δ Δ) ∘ₗ Δ := by
          rw [← hassoc4]
    _ = (TensorProduct.map Δ Δ) ∘ₗ Δ := by
          simp only [← LinearMap.comp_assoc]
          have hsymm : (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
              (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap = LinearMap.id := by
            ext t; simp
          rw [hsymm, LinearMap.id_comp]

/-- Deligne's theorem on a free rank-`n` cocommutative commutative Hopf algebra over an arbitrary
commutative ring `R`, via the shear automorphism determinant on `E = WithConv (A →ₗ[R] C)`. -/
theorem killed_free_of_isCocomm {n : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [HopfAlgebra R A] [Coalgebra.IsCocomm R A] (b : Module.Basis (Fin n) R A) :
    IsKilledBy R A n := by
  classical
  by_cases hA : Nontrivial A
  swap
  · rw [not_nontrivial_iff_subsingleton] at hA
    apply WithConv.ext; ext x; exact Subsingleton.elim _ _
  let C := WithConv (A →ₗ[R] A)
  let _ : CommRing C := withConvCommRing (R := R) (A := A) (B := A)
  let _ : Algebra R C := withConvAlgebra (R := R) (A := A) (B := A)
  have : Nontrivial C := ⟨⟨1, 0, fun h => by
    have h1 := DFunLike.congr_fun (congrArg WithConv.ofConv h) (1 : A)
    simp [LinearMap.convOne_apply] at h1⟩⟩
  let E := WithConv (A →ₗ[R] C)
  let _ : CommRing E := withConvCommRing (R := R) (A := A) (B := C)
  let ι : C →+* E := scalarToConv (R := R) (A := A) (B := C)
  have hsmul_eq (c : C) (F : E) : c • F = ι c * F := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    exact (scalarToConv_mul (R := R) (A := A) (B := C) c F x).symm
  -- `E` is a free `C`-module of rank `n` via evaluation on the basis `b`.
  let eBasis : E ≃ₗ[C] (Fin n → C) :=
    { toFun := fun F i => F.ofConv (b i)
      map_add' := fun F G => rfl
      map_smul' := fun c F => rfl
      invFun := fun v => toConv (b.constr R v)
      left_inv := fun F => by
        apply WithConv.ext
        apply b.ext
        intro i
        simp
      right_inv := fun v => by
        funext i
        simp }
  have : Module.Free C E := Module.Free.of_equiv eBasis.symm
  have hfin : Module.finrank C E = n := by
    rw [eBasis.finrank_eq, Module.finrank_pi_fintype]
    simp
  -- Evaluation of `F : E` as an `R`-linear map `A ⊗[R] A →ₗ[R] A`.
  let evalF (F : E) : (A ⊗[R] A) →ₗ[R] A :=
    TensorProduct.lift
      { toFun := fun x => (F.ofConv x).ofConv
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y
          exact congrArg (fun c : C => c.ofConv y) (map_add F.ofConv x₁ x₂)
        map_smul' := fun r x => by
          apply LinearMap.ext; intro y
          exact congrArg (fun c : C => c.ofConv y) (map_smul F.ofConv r x) }
  have hevalF_tmul (F : E) (x y : A) : evalF F (x ⊗ₜ[R] y) = (F.ofConv x).ofConv y := rfl
  -- Helper: `(x, y) ↦ ∑ (x * y₁) ⊗ y₂` and its inverse `(x, y) ↦ ∑ (x * S(y₁)) ⊗ y₂`.
  let shearSrc (x : A) : A →ₗ[R] (A ⊗[R] A) :=
    (LinearMap.rTensor A (Algebra.lmul R A x)).comp (Coalgebra.comul (R := R))
  let shearInvSrc (x : A) : A →ₗ[R] (A ⊗[R] A) :=
    (LinearMap.rTensor A ((Algebra.lmul R A x).comp (HopfAlgebra.antipode R))).comp
      (Coalgebra.comul (R := R))
  let shearLinear (F : E) : E :=
    toConv
      { toFun := fun x => toConv ((evalF F).comp (shearSrc x))
        map_add' := fun x₁ x₂ => by
          apply WithConv.ext
          ext y
          simp only [LinearMap.comp_apply, shearSrc, map_add, LinearMap.rTensor_add,
            LinearMap.add_apply]
          rfl
        map_smul' := fun r x => by
          apply WithConv.ext
          ext y
          simp only [LinearMap.comp_apply, shearSrc, map_smul, LinearMap.rTensor_smul,
            LinearMap.smul_apply]
          rfl }
  let shearInvLinear (F : E) : E :=
    toConv
      { toFun := fun x => toConv ((evalF F).comp (shearInvSrc x))
        map_add' := fun x₁ x₂ => by
          apply WithConv.ext
          ext y
          simp only [LinearMap.comp_apply, shearInvSrc, map_add, LinearMap.add_comp,
            LinearMap.rTensor_add, LinearMap.add_apply]
          rfl
        map_smul' := fun r x => by
          apply WithConv.ext
          ext y
          simp only [LinearMap.comp_apply, shearInvSrc, map_smul, LinearMap.smul_comp,
            LinearMap.rTensor_smul, LinearMap.smul_apply]
          rfl }
  have hshear_apply (F : E) (x y : A) :
      ((shearLinear F).ofConv x).ofConv y =
        ∑ i ∈ (ℛ R y).index, (F.ofConv (x * (ℛ R y).left i)).ofConv ((ℛ R y).right i) := by
    change evalF F (shearSrc x y) = _
    dsimp [shearSrc]
    rw [← (ℛ R y).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hevalF_tmul]
  have hshearInv_apply (F : E) (x y : A) :
      ((shearInvLinear F).ofConv x).ofConv y =
        ∑ i ∈ (ℛ R y).index,
          (F.ofConv (x * HopfAlgebra.antipode R ((ℛ R y).left i))).ofConv ((ℛ R y).right i) := by
    change evalF F (shearInvSrc x y) = _
    dsimp [shearInvSrc]
    rw [← (ℛ R y).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hevalF_tmul]
  -- Left and right cancellation identities for `shearLinear` and `shearInvLinear`.
  have hshear_cancel (F : E) : shearLinear (shearInvLinear F) = F := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    apply WithConv.ext; apply LinearMap.ext; intro y
    -- Express both sides as linear maps applied to `comul y`.
    let mulA : (A ⊗[R] A) →ₗ[R] A := LinearMap.mul' R A
    have step1 :
        ((shearLinear (shearInvLinear F)).ofConv x).ofConv y =
        evalF F ((LinearMap.rTensor A (Algebra.lmul R A x) ∘ₗ
          LinearMap.rTensor A (mulA ∘ₗ LinearMap.lTensor A (HopfAlgebra.antipode R) ∘ₗ
            Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)) y) := by
      -- First rewrite via `(TensorProduct.assoc R A A A).symm` and `coassoc`.
      have hlhs :
          ((shearLinear (shearInvLinear F)).ofConv x).ofConv y =
          ((evalF F ∘ₗ
            LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map (Algebra.lmul R A x) (HopfAlgebra.antipode R)) ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
            LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R)) y) := by
        rw [hshear_apply]
        simp only [LinearMap.comp_apply]
        rw [← (ℛ R y).eq, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hshearInv_apply]
        simp only [LinearMap.lTensor_tmul]
        rw [← (ℛ R ((ℛ R y).right i)).eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [hevalF_tmul, mulA]
      rw [hlhs]
      rw [LinearMap.comp_apply]
      congr 1
      refine LinearMap.congr_fun ?_ y
      have hco := Coalgebra.coassoc (R := R) (A := A)
      have hco' : (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) =
          LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
        calc
          (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
              LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)
              = (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
                  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
                  LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
                rw [hco]
          _ = LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
                simp only [← LinearMap.comp_assoc]
                have hsymm : (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
                    (TensorProduct.assoc R A A A).toLinearMap = LinearMap.id := by
                  ext t; simp
                rw [hsymm, LinearMap.id_comp]
      calc
        LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map (Algebra.lmul R A x) (HopfAlgebra.antipode R)) ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
            LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)
            = LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map (Algebra.lmul R A x) (HopfAlgebra.antipode R)) ∘ₗ
                (LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)) := by
              rw [hco']
        _ = (LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map (Algebra.lmul R A x) (HopfAlgebra.antipode R)) ∘ₗ
              LinearMap.rTensor A (Coalgebra.comul (R := R))) ∘ₗ Coalgebra.comul (R := R) := by
              rw [← LinearMap.comp_assoc]
        _ = (LinearMap.rTensor A (Algebra.lmul R A x) ∘ₗ
              LinearMap.rTensor A (mulA ∘ₗ LinearMap.lTensor A (HopfAlgebra.antipode R) ∘ₗ
                Coalgebra.comul (R := R))) ∘ₗ Coalgebra.comul (R := R) := by
              congr 1
              rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
              congr 1
              rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
              congr 1
              apply TensorProduct.ext'
              intro a₁ a₂
              simp [mulA, mul_assoc]
        _ = LinearMap.rTensor A (Algebra.lmul R A x) ∘ₗ
              LinearMap.rTensor A (mulA ∘ₗ LinearMap.lTensor A (HopfAlgebra.antipode R) ∘ₗ
                Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
              rw [LinearMap.comp_assoc]
    rw [step1]
    have hant : mulA ∘ₗ LinearMap.lTensor A (HopfAlgebra.antipode R) ∘ₗ Coalgebra.comul (R := R) =
        (Algebra.linearMap R A).comp (Coalgebra.counit (R := R)) :=
      HopfAlgebra.mul_antipode_lTensor_comul
    rw [hant]
    have hcu :
        LinearMap.rTensor A ((Algebra.linearMap R A).comp (Coalgebra.counit (R := R))) ∘ₗ
          Coalgebra.comul (R := R) =
        (TensorProduct.mk R A A 1) := by
      ext z
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
      rw [← (ℛ R z).eq, map_sum]
      have hsum :
          ∑ i ∈ (ℛ R z).index,
            algebraMap R A (Coalgebra.counit (R := R) ((ℛ R z).left i)) ⊗ₜ[R] (ℛ R z).right i =
          (1 : A) ⊗ₜ[R] ∑ i ∈ (ℛ R z).index,
            Coalgebra.counit (R := R) ((ℛ R z).left i) • (ℛ R z).right i := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      simpa only [LinearMap.rTensor_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
        Coalgebra.sum_counit_smul (ℛ R z)] using hsum
    rw [hcu]
    simp [hevalF_tmul]
  have hshearInv_cancel (F : E) : shearInvLinear (shearLinear F) = F := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    apply WithConv.ext; apply LinearMap.ext; intro y
    let mulA : (A ⊗[R] A) →ₗ[R] A := LinearMap.mul' R A
    have step1 :
        ((shearInvLinear (shearLinear F)).ofConv x).ofConv y =
        evalF F ((LinearMap.rTensor A (Algebra.lmul R A x) ∘ₗ
          LinearMap.rTensor A (mulA ∘ₗ LinearMap.rTensor A (HopfAlgebra.antipode R) ∘ₗ
            Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)) y) := by
      have hlhs :
          ((shearInvLinear (shearLinear F)).ofConv x).ofConv y =
          ((evalF F ∘ₗ
            LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map ((Algebra.lmul R A x).comp (HopfAlgebra.antipode R)) LinearMap.id) ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
            LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R)) y) := by
        rw [hshearInv_apply]
        simp only [LinearMap.comp_apply]
        rw [← (ℛ R y).eq, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hshear_apply]
        simp only [LinearMap.lTensor_tmul]
        rw [← (ℛ R ((ℛ R y).right i)).eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [hevalF_tmul, mulA]
      rw [hlhs]
      rw [LinearMap.comp_apply]
      congr 1
      refine LinearMap.congr_fun ?_ y
      have hco := Coalgebra.coassoc (R := R) (A := A)
      have hco' : (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) =
          LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
        calc
          (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
              LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)
              = (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
                  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
                  LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
                rw [hco]
          _ = LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
                simp only [← LinearMap.comp_assoc]
                have hsymm : (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
                    (TensorProduct.assoc R A A A).toLinearMap = LinearMap.id := by
                  ext t; simp
                rw [hsymm, LinearMap.id_comp]
      calc
        LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map ((Algebra.lmul R A x).comp (HopfAlgebra.antipode R)) LinearMap.id) ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
            LinearMap.lTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)
            = LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map ((Algebra.lmul R A x).comp (HopfAlgebra.antipode R)) LinearMap.id) ∘ₗ
                (LinearMap.rTensor A (Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R)) := by
              rw [hco']
        _ = (LinearMap.rTensor A (mulA ∘ₗ TensorProduct.map ((Algebra.lmul R A x).comp (HopfAlgebra.antipode R)) LinearMap.id) ∘ₗ
              LinearMap.rTensor A (Coalgebra.comul (R := R))) ∘ₗ Coalgebra.comul (R := R) := by
              rw [← LinearMap.comp_assoc]
        _ = (LinearMap.rTensor A (Algebra.lmul R A x) ∘ₗ
              LinearMap.rTensor A (mulA ∘ₗ LinearMap.rTensor A (HopfAlgebra.antipode R) ∘ₗ
                Coalgebra.comul (R := R))) ∘ₗ Coalgebra.comul (R := R) := by
              congr 1
              rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
              congr 1
              rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
              congr 1
              apply TensorProduct.ext'
              intro a₁ a₂
              simp [mulA, mul_assoc]
        _ = LinearMap.rTensor A (Algebra.lmul R A x) ∘ₗ
              LinearMap.rTensor A (mulA ∘ₗ LinearMap.rTensor A (HopfAlgebra.antipode R) ∘ₗ
                Coalgebra.comul (R := R)) ∘ₗ Coalgebra.comul (R := R) := by
              rw [LinearMap.comp_assoc]
    rw [step1]
    have hant : mulA ∘ₗ LinearMap.rTensor A (HopfAlgebra.antipode R) ∘ₗ Coalgebra.comul (R := R) =
        (Algebra.linearMap R A).comp (Coalgebra.counit (R := R)) :=
      HopfAlgebra.mul_antipode_rTensor_comul
    rw [hant]
    have hcu :
        LinearMap.rTensor A ((Algebra.linearMap R A).comp (Coalgebra.counit (R := R))) ∘ₗ
          Coalgebra.comul (R := R) =
        (TensorProduct.mk R A A 1) := by
      ext z
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
      rw [← (ℛ R z).eq, map_sum]
      have hsum :
          ∑ i ∈ (ℛ R z).index,
            algebraMap R A (Coalgebra.counit (R := R) ((ℛ R z).left i)) ⊗ₜ[R] (ℛ R z).right i =
          (1 : A) ⊗ₜ[R] ∑ i ∈ (ℛ R z).index,
            Coalgebra.counit (R := R) ((ℛ R z).left i) • (ℛ R z).right i := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      simpa only [LinearMap.rTensor_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
        Coalgebra.sum_counit_smul (ℛ R z)] using hsum
    rw [hcu]
    simp [hevalF_tmul]
  -- Multiplicativity of `shearLinear` (uses `IsCocomm R A` to swap the middle two comul factors).
  have hshear_mul (F G : E) : shearLinear (F * G) = shearLinear F * shearLinear G := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    apply WithConv.ext; apply LinearMap.ext; intro y
    let Δ := Coalgebra.comul (R := R) (A := A)
    let pairX (a b c d : A) : A :=
      ∑ i ∈ (ℛ R x).index, (F.ofConv ((ℛ R x).left i * a)).ofConv b *
        (G.ofConv ((ℛ R x).right i * c)).ofConv d
    let phi : ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R] A :=
      TensorProduct.lift
        { toFun := fun t12 =>
            { toFun := fun t34 =>
                ∑ i ∈ (ℛ R x).index,
                  evalF F (LinearMap.rTensor A (Algebra.lmul R A ((ℛ R x).left i)) t12) *
                  evalF G (LinearMap.rTensor A (Algebra.lmul R A ((ℛ R x).right i)) t34)
              map_add' := fun u v => by
                simp only [map_add, mul_add, Finset.sum_add_distrib]
              map_smul' := fun r u => by
                simp only [RingHom.id_apply, map_smul, mul_smul_comm, Finset.smul_sum] }
          map_add' := fun u v => by
            apply LinearMap.ext; intro t34
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul,
              Finset.sum_add_distrib]
          map_smul' := fun r u => by
            apply LinearMap.ext; intro t34
            simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              map_smul, smul_mul_assoc, Finset.smul_sum] }
    have hphi_tmul (a b c d : A) :
        phi ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) = pairX a b c d := by
      simp only [phi, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.rTensor_tmul, hevalF_tmul, pairX]
      rfl
    -- Show RHS = `phi ((TensorProduct.map Δ Δ) (Δ y))`
    have hrhs :
        ((shearLinear F * shearLinear G).ofConv x).ofConv y =
        phi ((TensorProduct.map Δ Δ) (Δ y)) := by
      rw [(ℛ R x).convMul_apply]
      change (∑ i ∈ (ℛ R x).index,
        (shearLinear F).ofConv ((ℛ R x).left i) * (shearLinear G).ofConv ((ℛ R x).right i)).ofConv y = _
      rw [ofConv_finset_sum_comm, LinearMap.sum_apply]
      have hterm (i) :
          ((shearLinear F).ofConv ((ℛ R x).left i) * (shearLinear G).ofConv ((ℛ R x).right i)).ofConv y =
          ∑ j ∈ (ℛ R y).index,
            ((shearLinear F).ofConv ((ℛ R x).left i)).ofConv ((ℛ R y).left j) *
            ((shearLinear G).ofConv ((ℛ R x).right i)).ofConv ((ℛ R y).right j) :=
        (ℛ R y).convMul_apply _ _
      simp_rw [hterm, hshear_apply]
      conv_rhs => rw [← (ℛ R y).eq, map_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [TensorProduct.map_tmul]
      rw [← (ℛ R ((ℛ R y).left j)).eq, ← (ℛ R ((ℛ R y).right j)).eq,
        TensorProduct.sum_tmul, map_sum]
      simp_rw [TensorProduct.tmul_sum, map_sum, hphi_tmul, pairX]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    -- Show LHS = `phi ((AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A) ((TensorProduct.map Δ Δ) (Δ y)))`
    let swapMid : ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) →ₗ[R] ((A ⊗[R] A) ⊗[R] (A ⊗[R] A)) :=
      (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A).toLinearMap
    have hlhs :
        ((shearLinear (F * G)).ofConv x).ofConv y =
        phi (swapMid ((TensorProduct.map Δ Δ) (Δ y))) := by
      rw [hshear_apply]
      conv_rhs => rw [← (ℛ R y).eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul_comul :
          ((F * G).ofConv (x * (ℛ R y).left j)).ofConv ((ℛ R y).right j) =
          ∑ i ∈ (ℛ R x).index, ∑ k ∈ (ℛ R ((ℛ R y).left j)).index,
            ∑ l ∈ (ℛ R ((ℛ R y).right j)).index,
              (F.ofConv ((ℛ R x).left i * (ℛ R ((ℛ R y).left j)).left k)).ofConv
                ((ℛ R ((ℛ R y).right j)).left l) *
              (G.ofConv ((ℛ R x).right i * (ℛ R ((ℛ R y).left j)).right k)).ofConv
                ((ℛ R ((ℛ R y).right j)).right l) := by
        let r := (ℛ R x).mul (ℛ R ((ℛ R y).left j))
        rw [r.convMul_apply F G]
        change (∑ p ∈ r.index, F.ofConv (r.left p) * G.ofConv (r.right p)).ofConv ((ℛ R y).right j) = _
        rw [ofConv_finset_sum_comm, LinearMap.sum_apply]
        simp_rw [(ℛ R ((ℛ R y).right j)).convMul_apply]
        simp only [r, Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
          Finset.sum_product]
      rw [hmul_comul]
      simp only [TensorProduct.map_tmul]
      rw [← (ℛ R ((ℛ R y).left j)).eq, ← (ℛ R ((ℛ R y).right j)).eq,
        TensorProduct.sum_tmul, map_sum, map_sum]
      simp_rw [TensorProduct.tmul_sum, map_sum, swapMid, LinearEquiv.coe_coe,
        AlgebraTensorModule.tensorTensorTensorComm_tmul, hphi_tmul, pairX]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    rw [hlhs, hrhs]
    exact congrArg phi (LinearMap.congr_fun (coassoc_swapMid_cocomm (R := R) (A := A)) y)
  -- `C`-linear automorphism `Ψ : E ≃ₗ[C] E` preserving multiplication.
  have hshear_commutes (c : C) : shearLinear (ι c) = ι c := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    apply WithConv.ext; apply LinearMap.ext; intro y
    rw [hshear_apply]
    change ∑ i ∈ (ℛ R y).index,
      (Coalgebra.counit (R := R) (x * (ℛ R y).left i) • c).ofConv ((ℛ R y).right i) =
      (Coalgebra.counit (R := R) x • c).ofConv y
    have h1 :
        ∑ i ∈ (ℛ R y).index,
          (Coalgebra.counit (R := R) (x * (ℛ R y).left i) • c).ofConv ((ℛ R y).right i) =
        Coalgebra.counit (R := R) x • c.ofConv (∑ i ∈ (ℛ R y).index,
          Coalgebra.counit (R := R) ((ℛ R y).left i) • (ℛ R y).right i) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change Coalgebra.counit (R := R) (x * (ℛ R y).left i) • c.ofConv ((ℛ R y).right i) =
        Coalgebra.counit (R := R) x • c.ofConv (Coalgebra.counit (R := R) ((ℛ R y).left i) • (ℛ R y).right i)
      rw [map_smul, smul_smul, Bialgebra.counit_mul]
    rw [h1, Coalgebra.sum_counit_smul (ℛ R y)]
    rfl
  have hshear_smul (c : C) (F : E) : shearLinear (c • F) = c • shearLinear F := by
    rw [hsmul_eq, hshear_mul, hshear_commutes, ← hsmul_eq]
  let Ψ : E ≃ₗ[C] E :=
    { toFun := shearLinear
      invFun := shearInvLinear
      left_inv := hshearInv_cancel
      right_inv := hshear_cancel
      map_add' := fun F G => by
        apply WithConv.ext; apply LinearMap.ext; intro x
        apply WithConv.ext; apply LinearMap.ext; intro y
        rw [hshear_apply]
        change ∑ i ∈ (ℛ R y).index, ((F.ofConv (x * (ℛ R y).left i)).ofConv ((ℛ R y).right i) +
          (G.ofConv (x * (ℛ R y).left i)).ofConv ((ℛ R y).right i)) =
          ((shearLinear F).ofConv x).ofConv y + ((shearLinear G).ofConv x).ofConv y
        rw [Finset.sum_add_distrib, ← hshear_apply, ← hshear_apply]
      map_smul' := hshear_smul }
  -- Define the unit `β ∈ E` with `β(x)(y) = ε(y) • x` and its inverse `βInv(x)(y) = ε(y) • S(x)`.
  let β : E :=
    toConv
      { toFun := fun x => toConv ((Coalgebra.counit (R := R) (A := A)).smulRight x)
        map_add' := fun x₁ x₂ => by
          apply WithConv.ext; apply LinearMap.ext; intro y
          change Coalgebra.counit (R := R) y • (x₁ + x₂) =
            Coalgebra.counit (R := R) y • x₁ + Coalgebra.counit (R := R) y • x₂
          exact smul_add _ _ _
        map_smul' := fun r x => by
          apply WithConv.ext; apply LinearMap.ext; intro y
          change Coalgebra.counit (R := R) y • (r • x) = r • (Coalgebra.counit (R := R) y • x)
          exact smul_comm _ _ _ }
  let βInv : E :=
    toConv
      { toFun := fun x => toConv ((Coalgebra.counit (R := R) (A := A)).smulRight (HopfAlgebra.antipode R x))
        map_add' := fun x₁ x₂ => by
          apply WithConv.ext; apply LinearMap.ext; intro y
          change Coalgebra.counit (R := R) y • HopfAlgebra.antipode R (x₁ + x₂) =
            Coalgebra.counit (R := R) y • HopfAlgebra.antipode R x₁ +
            Coalgebra.counit (R := R) y • HopfAlgebra.antipode R x₂
          rw [map_add, smul_add]
        map_smul' := fun r x => by
          apply WithConv.ext; apply LinearMap.ext; intro y
          change Coalgebra.counit (R := R) y • HopfAlgebra.antipode R (r • x) =
            r • (Coalgebra.counit (R := R) y • HopfAlgebra.antipode R x)
          rw [map_smul, smul_comm] }
  have hβ_inv : β * βInv = 1 := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    apply WithConv.ext; apply LinearMap.ext; intro y
    rw [(ℛ R x).convMul_apply]
    change (∑ i ∈ (ℛ R x).index, β.ofConv ((ℛ R x).left i) * βInv.ofConv ((ℛ R x).right i)).ofConv y =
      ((1 : E).ofConv x).ofConv y
    rw [ofConv_finset_sum_comm, LinearMap.sum_apply]
    have hterm (i) :
        (β.ofConv ((ℛ R x).left i) * βInv.ofConv ((ℛ R x).right i)).ofConv y =
        Coalgebra.counit (R := R) y •
          ((ℛ R x).left i * HopfAlgebra.antipode R ((ℛ R x).right i)) := by
      rw [(ℛ R y).convMul_apply]
      change ∑ j ∈ (ℛ R y).index,
        (Coalgebra.counit (R := R) ((ℛ R y).left j) • (ℛ R x).left i) *
        (Coalgebra.counit (R := R) ((ℛ R y).right j) • HopfAlgebra.antipode R ((ℛ R x).right i)) = _
      have hs :
          ∑ j ∈ (ℛ R y).index,
            (Coalgebra.counit (R := R) ((ℛ R y).left j) • (ℛ R x).left i) *
            (Coalgebra.counit (R := R) ((ℛ R y).right j) • HopfAlgebra.antipode R ((ℛ R x).right i)) =
          (∑ j ∈ (ℛ R y).index,
            Coalgebra.counit (R := R) ((ℛ R y).left j) *
            Coalgebra.counit (R := R) ((ℛ R y).right j)) •
            ((ℛ R x).left i * HopfAlgebra.antipode R ((ℛ R x).right i)) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_mul_smul_comm]
      rw [hs]
      congr 1
      have hc := congrArg (Coalgebra.counit (R := R)) (Coalgebra.sum_counit_smul (ℛ R y))
      simpa only [map_sum, map_smul, smul_eq_mul] using hc
    simp_rw [hterm, ← Finset.smul_sum]
    have hant : ∑ i ∈ (ℛ R x).index, (ℛ R x).left i * HopfAlgebra.antipode R ((ℛ R x).right i) =
        algebraMap R A (Coalgebra.counit (R := R) x) := by
      have h := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := R) (A := A)) x
      simp only [LinearMap.comp_apply, ← (ℛ R x).eq, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply] at h
      exact h
    rw [hant]
    change Coalgebra.counit (R := R) y • algebraMap R A (Coalgebra.counit (R := R) x) =
      (algebraMap R C (Coalgebra.counit (R := R) x)).ofConv y
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change Coalgebra.counit (R := R) y • (Coalgebra.counit (R := R) x • (1 : A)) =
      Coalgebra.counit (R := R) x • ((1 : C).ofConv y)
    rw [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, smul_comm]
  -- Key identity: `shearLinear β = u • β`, where `u = toConv LinearMap.id : C`.
  let u : C := toConv (LinearMap.id : A →ₗ[R] A)
  have hΨβ : shearLinear β = u • β := by
    apply WithConv.ext; apply LinearMap.ext; intro x
    apply WithConv.ext; apply LinearMap.ext; intro y
    change ((shearLinear β).ofConv x).ofConv y = (u * β.ofConv x).ofConv y
    rw [hshear_apply, (ℛ R y).convMul_apply]
    have hlhs :
        ∑ i ∈ (ℛ R y).index, (β.ofConv (x * (ℛ R y).left i)).ofConv ((ℛ R y).right i) = x * y := by
      have h1 :
          ∑ i ∈ (ℛ R y).index, (β.ofConv (x * (ℛ R y).left i)).ofConv ((ℛ R y).right i) =
          x * ∑ i ∈ (ℛ R y).index, Coalgebra.counit (R := R) ((ℛ R y).right i) • (ℛ R y).left i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change Coalgebra.counit (R := R) ((ℛ R y).right i) • (x * (ℛ R y).left i) = _
        rw [mul_smul_comm]
      have hrid := congrArg (TensorProduct.rid R A) (Coalgebra.sum_tmul_counit_eq (R := R) (ℛ R y))
      have hsum : ∑ i ∈ (ℛ R y).index,
          Coalgebra.counit (R := R) ((ℛ R y).right i) • (ℛ R y).left i = y := by
        simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using hrid
      rw [h1, hsum]
    have hrhs :
        ∑ i ∈ (ℛ R y).index, u.ofConv ((ℛ R y).left i) * (β.ofConv x).ofConv ((ℛ R y).right i) = x * y := by
      have h1 :
          ∑ i ∈ (ℛ R y).index, u.ofConv ((ℛ R y).left i) * (β.ofConv x).ofConv ((ℛ R y).right i) =
          (∑ i ∈ (ℛ R y).index, Coalgebra.counit (R := R) ((ℛ R y).right i) • (ℛ R y).left i) * x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (ℛ R y).left i * (Coalgebra.counit (R := R) ((ℛ R y).right i) • x) = _
        rw [mul_smul_comm, smul_mul_assoc]
      have hrid := congrArg (TensorProduct.rid R A) (Coalgebra.sum_tmul_counit_eq (R := R) (ℛ R y))
      have hsum : ∑ i ∈ (ℛ R y).index,
          Coalgebra.counit (R := R) ((ℛ R y).right i) • (ℛ R y).left i = y := by
        simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using hrid
      rw [h1, hsum, mul_comm]
    rw [hlhs, hrhs]
  -- Take `LinearMap.det` of left multiplication by `β` on the free rank-`n` `C`-module `E`.
  let Lβ : Module.End C E :=
    { toFun := fun F => β * F
      map_add' := fun F G => mul_add β F G
      map_smul' := fun c F => by
        simp only [RingHom.id_apply]
        rw [hsmul_eq, hsmul_eq, mul_left_comm] }
  let LβInv : Module.End C E :=
    { toFun := fun F => βInv * F
      map_add' := fun F G => mul_add βInv F G
      map_smul' := fun c F => by
        simp only [RingHom.id_apply]
        rw [hsmul_eq, hsmul_eq, mul_left_comm] }
  have hL_conj : Ψ.toLinearMap * Lβ * Ψ.symm.toLinearMap = u • Lβ := by
    apply LinearMap.ext
    intro F
    change shearLinear (β * shearInvLinear F) = u • (β * F)
    rw [hshear_mul, hshear_cancel, hΨβ, hsmul_eq, hsmul_eq, mul_assoc]
  have hdet_eq : LinearMap.det Lβ = u ^ n * LinearMap.det Lβ := by
    have h1 := congrArg LinearMap.det hL_conj
    have hΨ1 : Ψ.toLinearMap * Ψ.symm.toLinearMap = 1 := by
      apply LinearMap.ext; intro F; exact Ψ.apply_symm_apply F
    have hlhs : LinearMap.det (Ψ.toLinearMap * Lβ * Ψ.symm.toLinearMap) = LinearMap.det Lβ := by
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, hΨ1, map_one, one_mul]
    rw [hlhs, LinearMap.det_smul, hfin] at h1
    exact h1
  have hdet_unit : IsUnit (LinearMap.det Lβ) := by
    have hmul : Lβ * LβInv = 1 := by
      apply LinearMap.ext
      intro F
      change β * (βInv * F) = F
      rw [← mul_assoc, hβ_inv, one_mul]
    have hd := congrArg LinearMap.det hmul
    rw [map_mul, map_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨LinearMap.det LβInv, hd⟩
  have hun : u ^ n = 1 :=
    hdet_unit.mul_right_cancel (hdet_eq.symm.trans (one_mul _).symm)
  apply WithConv.ext
  apply AlgHom.toLinearMap_injective
  apply WithConv.toConv_injective
  rw [AlgHom.toLinearMap_convPow, AlgHom.toLinearMap_convOne]
  exact hun

private lemma baseChange_isCocomm {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A] :
    Coalgebra.IsCocomm S (S ⊗[R] A) where
  comm_comp_comul := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro s a
    have hcomul :
        Coalgebra.comul (R := S) (s ⊗ₜ[R] a) =
        ∑ i ∈ (ℛ R a).index, (s ⊗ₜ[R] (ℛ R a).left i) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (ℛ R a).right i) := by
      change AlgebraTensorModule.tensorTensorTensorComm R S R S S S A A
        ((Coalgebra.comul (R := S) s) ⊗ₜ[R] (Coalgebra.comul (R := R) a)) = _
      rw [← (ℛ R a).eq]
      have hs : Coalgebra.comul (R := S) s = s ⊗ₜ[S] (1 : S) := by
        calc
          Coalgebra.comul (R := S) s = Coalgebra.comul (R := S) (s • (1 : S)) := by simp
          _ = s • ((1 : S) ⊗ₜ[S] (1 : S)) := by rw [map_smul]; rfl
          _ = s ⊗ₜ[S] (1 : S) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hsym :
        ∑ i ∈ (ℛ R a).index, ((1 : S) ⊗ₜ[R] (ℛ R a).right i) ⊗ₜ[S] (s ⊗ₜ[R] (ℛ R a).left i) =
        ∑ i ∈ (ℛ R a).index, (s ⊗ₜ[R] (ℛ R a).left i) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (ℛ R a).right i) := by
      let liftS : (A ⊗[R] A) →ₗ[R] ((S ⊗[R] A) ⊗[S] (S ⊗[R] A)) :=
        TensorProduct.lift
          { toFun := fun x =>
              { toFun := fun y => (s ⊗ₜ[R] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y)
                map_add' := fun y₁ y₂ => by
                  simp only [TensorProduct.tmul_add]
                map_smul' := fun r y => by
                  change (s ⊗ₜ[R] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (r • y)) =
                    r • ((s ⊗ₜ[R] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y))
                  have hr1 : (1 : S) ⊗ₜ[R] (r • y) = algebraMap R S r • ((1 : S) ⊗ₜ[R] y) := by
                    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
                      Algebra.smul_def, mul_one]
                  rw [hr1, TensorProduct.tmul_smul, ← algebraMap_smul S r, TensorProduct.smul_tmul'] }
            map_add' := fun x₁ x₂ => by
              apply LinearMap.ext; intro y
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                TensorProduct.tmul_add, TensorProduct.add_tmul]
            map_smul' := fun r x => by
              apply LinearMap.ext; intro y
              change (s ⊗ₜ[R] (r • x)) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y) =
                r • ((s ⊗ₜ[R] x) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] y))
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
                ← TensorProduct.smul_tmul' (algebraMap R S r) s x,
                ← TensorProduct.smul_tmul' (algebraMap R S r) (s ⊗ₜ[R] x) ((1 : S) ⊗ₜ[R] y),
                algebraMap_smul] }
      have hcommA := congrArg liftS (LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul (R := R) (A := A)) a)
      simp only [LinearMap.comp_apply, ← (ℛ R a).eq, map_sum, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul] at hcommA
      have h1 (i) :
          ((1 : S) ⊗ₜ[R] (ℛ R a).right i) ⊗ₜ[S] (s ⊗ₜ[R] (ℛ R a).left i) =
          liftS ((ℛ R a).right i ⊗ₜ[R] (ℛ R a).left i) := by
        have hs1 (u : A) : s ⊗ₜ[R] u = s • ((1 : S) ⊗ₜ[R] u) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        change ((1 : S) ⊗ₜ[R] (ℛ R a).right i) ⊗ₜ[S] (s ⊗ₜ[R] (ℛ R a).left i) =
          (s ⊗ₜ[R] (ℛ R a).right i) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (ℛ R a).left i)
        rw [hs1, hs1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have h2 (i) :
          (s ⊗ₜ[R] (ℛ R a).left i) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (ℛ R a).right i) =
          liftS ((ℛ R a).left i ⊗ₜ[R] (ℛ R a).right i) := rfl
      simpa only [h1, h2] using hcommA
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hcomul, map_sum,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, hsym]

/-- Deligne's theorem: every finite locally free commutative group scheme of rank `n` over any
commutative ring `R` is killed by `n` (matches `killed_by_rank.variants.commutative`). -/
theorem killed_by_rank_commutative (n : ℕ+) (R : Type*) [CommRing R] (A : Type*)
    [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A] [Module.Finite R A]
    [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n := by
  classical
  apply SgaExponent.killed_of_localized_values
  intro P instP x
  let S := Localization.AtPrime P
  let L := LocalizedModule P.primeCompl A
  let B := S ⊗[R] A
  let e : L ≃ₗ[S] B := LocalizedModule.equivTensorProduct P.primeCompl A
  let _ : Module.Finite S L := Module.Finite.of_isLocalizedModule P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl A)
  let _ : Module.Free S L := Module.free_of_flat_of_isLocalRing
  let _ : Coalgebra.IsCocomm S B := baseChange_isCocomm (R := R) (S := S) (A := A)
  have hrank : Module.finrank S L = (n : ℕ) := congrFun hn (⟨P, inferInstance⟩ : PrimeSpectrum R)
  let b := ((Module.finBasis S L).map e).reindex (finCongr hrank)
  have hk := killed_free_of_isCocomm (n := (n : ℕ)) (R := S) (A := B) b
  have he := DFunLike.congr_fun (congrArg WithConv.ofConv hk) ((1 : S) ⊗ₜ[R] x)
  rw [convPow_includeRight] at he
  have hz := convPow_includeRight (k := R) (K := S) (A := A) 0 x
  simp only [pow_zero] at hz
  rw [hz] at he
  have he' := congrArg e.symm he
  have hsymm (y : A) : e.symm ((1 : S) ⊗ₜ[R] y) = LocalizedModule.mkLinearMap P.primeCompl A y := by
    change (LocalizedModule.equivTensorProduct P.primeCompl A).symm
      ((1 : Localization P.primeCompl) ⊗ₜ[R] y) = LocalizedModule.mk y 1
    rw [LocalizedModule.equivTensorProduct_symm_apply_tmul_one]
  simpa only [hsymm] using he'

end Deligne

section ExactSmallRanks

/-- Every finite locally free group scheme of rank `1` over any commutative ring is trivial. -/
theorem isUniversalKillingExponent_one : IsUniversalKillingExponent.{0, 0} 1 1 := by
  intro R _ A _ _ _ _ hr
  apply killed_projective_of_free 1 1 R A hr
  intro S B _ _ _ b
  rw [isKilledBy_one_iff]
  let ε := Bialgebra.counitAlgHom S B
  have h1 : (1 : B) = b.repr 1 0 • b 0 := by
    simpa [Fin.sum_univ_one] using (b.sum_repr (1 : B)).symm
  have hε1 : b.repr 1 0 * ε (b 0) = 1 := by
    have h := congrArg ε h1
    simpa [map_smul, smul_eq_mul] using h.symm
  have hb0 : b 0 = algebraMap S B (ε (b 0)) := by
    calc
      b 0 = (b.repr 1 0 * ε (b 0)) • b 0 := by rw [hε1, one_smul]
      _ = ε (b 0) • (b.repr 1 0 • b 0) := by rw [mul_comm, mul_smul]
      _ = ε (b 0) • (1 : B) := by rw [← h1]
      _ = algebraMap S B (ε (b 0)) := (Algebra.algebraMap_eq_smul_one _).symm
  ext x
  have hx : x = b.repr x 0 • b 0 := by
    simpa [Fin.sum_univ_one] using (b.sum_repr x).symm
  have hεx : ε x = b.repr x 0 * ε (b 0) := by
    have h := congrArg ε hx
    simpa [map_smul, smul_eq_mul] using h
  simp only [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
  change x = algebraMap S B (ε x)
  rw [hεx, map_mul, ← hb0, Algebra.smul_def] at *
  exact hx

theorem optimal_exponent_one :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 1 m} : Set ℕ) = 1 := by
  let T : Set ℕ := (↑) '' {m | IsUniversalKillingExponent.{0, 0} 1 m}
  have h1mem : (1 : ℕ) ∈ T := ⟨1, isUniversalKillingExponent_one, rfl⟩
  have hle : sInf T ≤ 1 := csInf_le' h1mem
  have hne : sInf T ≠ 0 := optimal_exponent_sInf_ne_zero 1
  exact le_antisymm hle (Nat.pos_of_ne_zero hne)

/-- Over a local commutative ring `S`, every free rank-2 commutative Hopf algebra is
automatically cocommutative (since `Δ(x) = x ⊗ 1 + 1 ⊗ x + c (x ⊗ x)` on a generator `x`
of the rank-1 augmentation ideal). -/
private lemma isCocomm_of_rank_two_local {S B : Type*} [CommRing S] [IsLocalRing S]
    [CommRing B] [HopfAlgebra S B] [Module.Finite S B] [Module.Free S B]
    (hr : Module.finrank S B = 2) : Coalgebra.IsCocomm S B := by
  classical
  let ε : B →ₗ[S] S := Coalgebra.counit (R := S)
  let K : Submodule S B := LinearMap.ker ε
  let split : B ≃ₗ[S] S × K :=
    { toFun := fun b => (ε b, ⟨b - algebraMap S B (ε b), by simp [K, ε]⟩)
      map_add' := fun a b => by
        apply Prod.ext
        · simp [map_add]
        · ext; simp [map_add]; ring
      map_smul' := fun r a => by
        apply Prod.ext
        · simp
        · ext
          change r • a - algebraMap S B (ε (r • a)) = r • (a - algebraMap S B (ε a))
          rw [map_smul, smul_eq_mul, map_mul, smul_sub, Algebra.smul_def, Algebra.smul_def]
      invFun := fun p => algebraMap S B p.1 + p.2.1
      left_inv := fun a => by simp
      right_inv := fun ⟨r, ⟨k, hk⟩⟩ => by
        ext
        · simp [ε, LinearMap.mem_ker.mp hk]
        · simp [ε, LinearMap.mem_ker.mp hk] }
  -- `K` is a direct summand of the finitely generated free module `B`, hence finite and free.
  let proj : B →ₗ[S] K := (LinearMap.snd S S K).comp split.toLinearMap
  have hproj_surj : Function.Surjective proj := fun k => ⟨k.1, by
    have hk : ε k.1 = 0 := k.2
    ext; simp [proj, split, hk]⟩
  let _ : Module.Finite S K := Module.Finite.of_surjective proj hproj_surj
  let _ : Module.Projective S K := Module.Projective.of_split K.subtype proj (by
    ext ⟨k, hk⟩
    simp [proj, split, LinearMap.mem_ker.mp hk])
  let _ : Module.Free S K := Module.free_of_flat_of_isLocalRing
  have hfin_split : Module.finrank S B = Module.finrank S S + Module.finrank S K := by
    rw [split.finrank_eq, Module.finrank_prod]
  have hfinK : Module.finrank S K = 1 := by
    rw [hr, Module.finrank_self] at hfin_split
    omega
  let bK : Module.Basis (Fin 1) S K := (Module.finBasis S K).reindex (finCongr hfinK)
  let x : B := (bK 0).1
  have hx_eps : ε x = 0 := (bK 0).2
  -- Build a basis `{1, x}` of `B` indexed by `Fin 2`.
  let e2 : (Fin 2 → S) ≃ₗ[S] S × K :=
    { toFun := fun v => (v 0, v 1 • bK 0)
      map_add' := fun u v => by ext <;> simp [add_smul]
      map_smul' := fun r v => by ext <;> simp [mul_smul]
      invFun := fun p => ![p.1, bK.repr p.2 0]
      left_inv := fun v => by
        ext i
        fin_cases i <;> simp
      right_inv := fun ⟨r, k⟩ => by
        apply Prod.ext
        · simp
        · simpa [Fin.sum_univ_one] using bK.sum_repr k }
  let b : Module.Basis (Fin 2) S B :=
    Module.Basis.ofEquivFun (split.trans e2.symm)
  have hb_eval (i j : Fin 2) : (e2.symm (split (b i))) j = if j = i then 1 else 0 := by
    have hrepr : b.repr (b i) = Finsupp.single i 1 := b.repr_self i
    change (b.repr (b i)) j = _
    rw [hrepr, Finsupp.single_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hb0 : b 0 = 1 := by
    apply split.injective
    apply e2.symm.injective
    funext i
    rw [hb_eval]
    fin_cases i
    · change (1 : S) = ε (1 : B)
      simp [ε]
    · change (0 : S) = bK.repr ⟨1 - algebraMap S B (ε 1), _⟩ 0
      have h0 : (⟨1 - algebraMap S B (ε 1), by simp [K, ε]⟩ : K) = 0 := by ext; simp [ε]
      simp [h0]
  have hb1 : b 1 = x := by
    apply split.injective
    apply e2.symm.injective
    funext i
    rw [hb_eval]
    fin_cases i
    · change (0 : S) = ε x
      simp [hx_eps]
    · change (1 : S) = bK.repr ⟨x - algebraMap S B (ε x), _⟩ 0
      have hsub : (⟨x - algebraMap S B (ε x), by simp [K, ε]⟩ : K) = bK 0 := by
        ext; simp [x, hx_eps]
      simp [hsub]
  -- Expand `Δ x` in the tensor product basis `b ⊗ b`.
  let B2 := b.tensorProduct b
  let c (i j : Fin 2) : S := B2.repr (Coalgebra.comul (R := S) x) (i, j)
  have hdx : Coalgebra.comul (R := S) x =
      c 0 0 • (1 ⊗ₜ[S] 1) + c 0 1 • (1 ⊗ₜ[S] x) +
      c 1 0 • (x ⊗ₜ[S] 1) + c 1 1 • (x ⊗ₜ[S] x) := by
    have h := (B2.sum_repr (Coalgebra.comul (R := S) x)).symm
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, B2, Module.Basis.tensorProduct_apply,
      hb0, hb1, c, add_assoc] using h
  -- Left counit law `(ε ⊗ id)(Δ x) = x` gives `c 0 0 = 0` and `c 0 1 = 1`.
  have hl := congrArg ((TensorProduct.lid S B).toLinearMap ∘ₗ LinearMap.rTensor B ε) hdx
  have hleft_id :
      ((TensorProduct.lid S B).toLinearMap ∘ₗ LinearMap.rTensor B ε)
        (Coalgebra.comul (R := S) x) = x := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
      TensorProduct.lid_tmul, one_smul] using
      congrArg (TensorProduct.lid S B)
        (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := S) (A := B)) x)
  rw [hleft_id] at hl
  simp only [map_add, map_smul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, hx_eps, zero_smul, smul_zero, add_zero] at hl
  have hε_one : ε (1 : B) = 1 := Bialgebra.counit_one
  rw [hε_one, one_smul, one_smul] at hl
  have hc00_c01 : c 0 0 = 0 ∧ c 0 1 = 1 := by
    have h0 := congrArg (fun z => b.repr z 0) hl
    have h1 := congrArg (fun z => b.repr z 1) hl
    rw [← hb0, ← hb1] at h0 h1
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0 h1
    have h10 : (Finsupp.single (1 : Fin 2) (1 : S)) 0 = 0 := by simp
    have h01 : (Finsupp.single (0 : Fin 2) (1 : S)) 1 = 0 := by simp
    rw [h10, mul_zero, add_zero] at h0
    rw [h01, mul_zero, zero_add] at h1
    exact ⟨h0.symm, h1.symm⟩
  -- Right counit law `(id ⊗ ε)(Δ x) = x` gives `c 1 0 = 1`.
  have hr_eq := congrArg ((TensorProduct.rid S B).toLinearMap ∘ₗ LinearMap.lTensor B ε) hdx
  have hright_id :
      ((TensorProduct.rid S B).toLinearMap ∘ₗ LinearMap.lTensor B ε)
        (Coalgebra.comul (R := S) x) = x := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
      TensorProduct.mk_apply, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid S B)
        (LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := S) (A := B)) x)
  rw [hright_id] at hr_eq
  simp only [map_add, map_smul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, hx_eps, zero_smul, smul_zero, add_zero] at hr_eq
  rw [hε_one, one_smul, one_smul] at hr_eq
  have hc10 : c 1 0 = 1 := by
    have h1 := congrArg (fun z => b.repr z 1) hr_eq
    rw [← hb0, ← hb1] at h1
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
    have h01 : (Finsupp.single (0 : Fin 2) (1 : S)) 1 = 0 := by simp
    rw [h01, mul_zero, zero_add] at h1
    exact h1.symm
  -- Therefore `Δ(x)` is symmetric under `TensorProduct.comm`, and `Δ(1) = 1 ⊗ 1` too!
  refine ⟨b.ext fun i => ?_⟩
  fin_cases i
  · change TensorProduct.comm S B B (Coalgebra.comul (R := S) (b 0)) = Coalgebra.comul (R := S) (b 0)
    rw [hb0, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    simp
  · change TensorProduct.comm S B B (Coalgebra.comul (R := S) (b 1)) = Coalgebra.comul (R := S) (b 1)
    rw [hb1, hdx, hc00_c01.1, hc00_c01.2, hc10]
    simp only [zero_smul, zero_add, one_smul, map_add, map_smul, TensorProduct.comm_tmul]
    abel

/-- Every finite locally free group scheme of rank `2` over any commutative ring is killed by `2`. -/
theorem isUniversalKillingExponent_two : IsUniversalKillingExponent.{0, 0} 2 2 := by
  intro R _ A _ _ _ _ hr
  classical
  apply SgaExponent.killed_of_localized_values
  intro P instP x
  let S := Localization.AtPrime P
  let L := LocalizedModule P.primeCompl A
  let B := S ⊗[R] A
  let e : L ≃ₗ[S] B := LocalizedModule.equivTensorProduct P.primeCompl A
  let _ : Module.Finite S L := Module.Finite.of_isLocalizedModule P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl A)
  let _ : Module.Free S L := Module.free_of_flat_of_isLocalRing
  have hrankL : Module.finrank S L = 2 := congrFun hr (⟨P, inferInstance⟩ : PrimeSpectrum R)
  let b := ((Module.finBasis S L).map e).reindex (finCongr hrankL)
  let _ : Module.Finite S B := Module.Finite.of_basis b
  let _ : Module.Free S B := Module.Free.of_basis b
  have hrankB : Module.finrank S B = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let _ : Coalgebra.IsCocomm S B := isCocomm_of_rank_two_local (S := S) (B := B) hrankB
  have hk := killed_free_of_isCocomm (n := 2) (R := S) (A := B) b
  have he := DFunLike.congr_fun (congrArg WithConv.ofConv hk) ((1 : S) ⊗ₜ[R] x)
  rw [convPow_includeRight] at he
  have hz := convPow_includeRight (k := R) (K := S) (A := A) 0 x
  simp only [pow_zero] at hz
  rw [hz] at he
  have he' := congrArg e.symm he
  have hsymm (y : A) : e.symm ((1 : S) ⊗ₜ[R] y) = LocalizedModule.mkLinearMap P.primeCompl A y := by
    change (LocalizedModule.equivTensorProduct P.primeCompl A).symm
      ((1 : Localization P.primeCompl) ⊗ₜ[R] y) = LocalizedModule.mk y 1
    rw [LocalizedModule.equivTensorProduct_symm_apply_tmul_one]
  change LocalizedModule.mkLinearMap P.primeCompl A ((toConv (AlgHom.id R A) ^ 2).ofConv x) =
    LocalizedModule.mkLinearMap P.primeCompl A ((1 : WithConv (A →ₐ[R] A)).ofConv x)
  simpa only [hsymm] using he'

theorem optimal_exponent_two :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 2 m} : Set ℕ) = 2 := by
  let T : Set ℕ := (↑) '' {m | IsUniversalKillingExponent.{0, 0} 2 m}
  have h2mem : (2 : ℕ) ∈ T := ⟨2, isUniversalKillingExponent_two, rfl⟩
  have hle : sInf T ≤ 2 := csInf_le' h2mem
  obtain ⟨a, ha, heq⟩ := csInf_mem ⟨2, h2mem⟩
  have hdvd : (2 : ℕ) ∣ (a : ℕ) := rank_dvd_universal 2 a ha
  have hge : 2 ≤ (a : ℕ) := Nat.le_of_dvd a.pos hdvd
  exact le_antisymm hle (heq ▸ hge)

end ExactSmallRanks

end FiniteLocallyFreeGroupSchemeExponent
