import SgaExponent.Defs

namespace SgaExponent

noncomputable section

variable {n : ℕ} {R : Type*} [CommRing R]

abbrev Tables (n : ℕ) (R : Type*) [CommRing R] :=
  { t : Slot n → R // ∀ e, residual t e = 0 }

def specialize (t : Tables n R) : FramedRing n →+* R :=
  let f := MvPolynomial.eval₂Hom (Int.castRingHom R) t.val
  Ideal.Quotient.lift (lawIdeal n) f (by
    have h : lawIdeal n ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e, rfl⟩
      change f (residual _ e) = 0
      rw [map_residual]
      simpa [f, Function.comp_def, MvPolynomial.eval₂Hom_X'] using t.property e
    exact fun a ha => h ha)

@[simp] theorem specialize_var (t : Tables n R) (i : Slot n) :
    specialize t (universalTable i) = t.val i :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The representing property for solutions of all the structure-constant equations. -/
def tableEquiv : (FramedRing n →+* R) ≃ Tables n R where
  toFun f := ⟨f ∘ universalTable, fun e => by rw [← map_residual, universalTable_law, map_zero]⟩
  invFun := specialize
  left_inv f := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext'
    · apply Subsingleton.elim
    · intro i
      exact specialize_var _ i
  right_inv t := by
    apply Subtype.ext
    funext i
    exact specialize_var t i

open scoped TensorProduct BigOperators

variable {A : Type*} [CommRing A] [HopfAlgebra R A]

/-- Read all five tensors from a Mathlib Hopf algebra with a chosen basis. -/
def framedTable (b : Module.Basis (Fin n) R A) : Slot n → R
  | .mul i j k => b.repr (b i * b j) k
  | .unit i => b.repr 1 i
  | .delta i j k => (b.tensorProduct b).repr (Coalgebra.comul (R := R) (b i)) (j,k)
  | .eps i => Coalgebra.counit (R := R) (b i)
  | .antipode i j => b.repr (HopfAlgebra.antipode R (b i)) j

theorem recover_mul (b : Module.Basis (Fin n) R A) (i j : Fin n) :
    ∑ k, framedTable b (.mul i j k) • b k = b i * b j :=
  b.sum_repr _

theorem recover_unit (b : Module.Basis (Fin n) R A) :
    ∑ i, framedTable b (.unit i) • b i = 1 :=
  b.sum_repr _

theorem recover_delta (b : Module.Basis (Fin n) R A) (i : Fin n) :
    ∑ jk : Fin n × Fin n, framedTable b (.delta i jk.1 jk.2) •
      (b jk.1 ⊗ₜ[R] b jk.2) = Coalgebra.comul (R := R) (b i) := by
  simpa only [framedTable, Module.Basis.tensorProduct_apply'] using
    (b.tensorProduct b).sum_repr (Coalgebra.comul (R := R) (b i))

theorem recover_antipode (b : Module.Basis (Fin n) R A) (i : Fin n) :
    ∑ k, framedTable b (.antipode i k) • b k = HopfAlgebra.antipode R (b i) :=
  b.sum_repr _

/-- An equality of endomorphisms can be audited on the finite table. -/
theorem eq_of_frame_entries {f g : A →ₗ[R] A} (b : Module.Basis (Fin n) R A)
    (h : ∀ i j, b.repr (f (b i)) j = b.repr (g (b i)) j) : f = g := by
  apply b.ext
  intro i
  apply b.repr.injective
  exact Finsupp.ext (h i)


/-- Contract a column against the coordinates of an arbitrary input vector. -/
theorem coord_linear {ι κ : Type*} [Fintype ι] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (b : Module.Basis ι R V) (c : Module.Basis κ R W) (f : V →ₗ[R] W) (x : V) (j : κ) :
    c.coord j (f x) = ∑ i, b.coord i x * c.coord j (f (b i)) := by
  calc
    c.coord j (f x) = c.coord j (f (∑ i, b.repr x i • b i)) := by rw [b.sum_repr x]
    _ = ∑ i, b.repr x i * c.coord j (f (b i)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
    _ = ∑ i, b.coord i x * c.coord j (f (b i)) := rfl

theorem coord_bilinear {ι κ τ : Type*} [Fintype ι] [Fintype κ] {V W Z : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup Z] [Module R Z]
    (b : Module.Basis ι R V) (c : Module.Basis κ R W) (d : Module.Basis τ R Z)
    (f : V →ₗ[R] W →ₗ[R] Z) (x : V) (y : W) (k : τ) :
    d.coord k (f x y) = ∑ i, ∑ j, b.coord i x * c.coord j y * d.coord k (f (b i) (c j)) := by
  calc
    _ = ∑ i, b.coord i x * d.coord k (f (b i) y) := coord_linear b d (f.flip y) x k
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [coord_linear c d (f (b i)) y k, Finset.mul_sum]
      simp only [mul_assoc]

private theorem eval_basis {ι V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (b : Module.Basis ι R V) (f g : V →ₗ[R] W) (x : V)
    (h : ∀ i, f (b i) = g (b i)) : f x = g x :=
  LinearMap.congr_fun (b.ext h) x

private theorem eq_of_coords {ι V : Type*} [AddCommGroup V] [Module R V]
    (b : Module.Basis ι R V) {x y : V} (h : ∀ j, b.coord j x = b.coord j y) : x = y :=
  b.repr.injective (Finsupp.ext h)

/-- The carrier has its own multiplication, with coordinatewise addition. -/
@[ext]
structure TableAlg (t : Tables n R) where
  coords : Fin n → R

namespace TableAlg

variable (t : Tables n R)

instance : AddCommGroup (TableAlg t) where
  add x y := ⟨x.coords + y.coords⟩
  zero := ⟨0⟩
  neg x := ⟨-x.coords⟩
  sub x y := ⟨x.coords - y.coords⟩
  nsmul k x := ⟨k • x.coords⟩
  zsmul k x := ⟨k • x.coords⟩
  add_assoc x y z := TableAlg.ext (add_assoc x.coords y.coords z.coords)
  zero_add x := TableAlg.ext (zero_add x.coords)
  add_zero x := TableAlg.ext (add_zero x.coords)
  nsmul_zero x := TableAlg.ext (zero_nsmul x.coords)
  nsmul_succ k x := TableAlg.ext (succ_nsmul x.coords k)
  zsmul_zero' x := TableAlg.ext (SubNegMonoid.zsmul_zero' x.coords)
  zsmul_succ' k x := TableAlg.ext (SubNegMonoid.zsmul_succ' k x.coords)
  zsmul_neg' k x := TableAlg.ext (SubNegMonoid.zsmul_neg' k x.coords)
  neg_add_cancel x := TableAlg.ext (neg_add_cancel x.coords)
  sub_eq_add_neg x y := TableAlg.ext (sub_eq_add_neg x.coords y.coords)
  add_comm x y := TableAlg.ext (add_comm x.coords y.coords)

instance : Module R (TableAlg t) where
  smul r x := ⟨r • x.coords⟩
  one_smul x := TableAlg.ext (one_smul R x.coords)
  mul_smul r s x := TableAlg.ext (mul_smul r s x.coords)
  smul_zero r := TableAlg.ext (smul_zero r)
  smul_add r x y := TableAlg.ext (smul_add r x.coords y.coords)
  add_smul r s x := TableAlg.ext (add_smul r s x.coords)
  zero_smul x := TableAlg.ext (zero_smul R x.coords)

private def carrierLinearEquiv : TableAlg t ≃ₗ[R] (Fin n → R) where
  toFun := TableAlg.coords
  invFun := TableAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end TableAlg

variable (t : Tables n R)

def tableBasis : Module.Basis (Fin n) R (TableAlg t) :=
  Module.Basis.ofEquivFun (TableAlg.carrierLinearEquiv t)

namespace TableAlg

private def product : TableAlg t →ₗ[R] TableAlg t →ₗ[R] TableAlg t :=
  (tableBasis t).constr R fun i => (tableBasis t).constr R fun j =>
    (tableBasis t).equivFun.symm fun k => t.val (.mul i j k)

private def identityVector : TableAlg t := (tableBasis t).equivFun.symm fun i => t.val (.unit i)

private theorem product_basis (i j k : Fin n) :
    (tableBasis t).coord k (product t (tableBasis t i) (tableBasis t j)) = t.val (.mul i j k) := by
  simp only [product, Module.Basis.constr_basis, Module.Basis.coord_equivFun_symm]

private theorem identity_coord (j : Fin n) :
    (tableBasis t).coord j (identityVector t) = t.val (.unit j) :=
  (tableBasis t).coord_equivFun_symm _ _

private theorem product_comm (x y : TableAlg t) : product t x y = product t y x := by
  let b := tableBasis t
  apply eval_basis b ((product t).flip y) (product t y) x
  intro i
  apply eval_basis b (product t (b i)) ((product t).flip (b i)) y
  intro j
  apply eq_of_coords b
  intro l
  exact (by simpa only [b, product_basis] using
    (sub_eq_zero.mp (t.property (.comm i j l))) :
      b.coord l (product t (b i) (b j)) = b.coord l (product t (b j) (b i)))

private theorem product_assoc (x y z : TableAlg t) :
    product t (product t x y) z = product t x (product t y z) := by
  let b := tableBasis t
  let μ := product t
  apply eval_basis b ((μ.flip z).comp (μ.flip y)) (μ.flip (μ y z)) x
  intro i
  apply eval_basis b ((μ.flip z).comp (μ (b i))) ((μ (b i)).comp (μ.flip z)) y
  intro j
  apply eval_basis b (μ (μ (b i) (b j))) ((μ (b i)).comp (μ (b j))) z
  intro k
  apply eq_of_coords b
  intro l
  calc
    _ = ∑ a, b.coord a (μ (b i) (b j)) * b.coord l (μ (b a) (b k)) :=
      coord_linear b b (μ.flip (b k)) _ l
    _ = ∑ a, b.coord a (μ (b j) (b k)) * b.coord l (μ (b i) (b a)) := by
      simpa only [b, μ, product_basis] using sub_eq_zero.mp (t.property (.assoc i j k l))
    _ = _ := (coord_linear b b (μ (b i)) _ l).symm

private theorem identity_mul (x : TableAlg t) : product t (identityVector t) x = x := by
  let b := tableBasis t
  apply eval_basis b (product t (identityVector t)) LinearMap.id x
  intro i
  apply eq_of_coords b
  intro l
  calc
    _ = ∑ a, b.coord a (identityVector t) * b.coord l (product t (b a) (b i)) :=
      coord_linear b b ((product t).flip (b i)) _ l
    _ = _ := by
      change _ = b.repr (b i) l
      rw [b.repr_self_apply]
      simpa only [b, identity_coord, product_basis] using sub_eq_zero.mp (t.property (.unit i l))

private theorem smul_product_left (r : R) (x y : TableAlg t) :
    product t (r • x) y = r • product t x y := by
  have := ((product t).flip y).map_smul r x
  simpa only [LinearMap.flip_apply] using this

private theorem smul_product_right (r : R) (x y : TableAlg t) :
    product t x (r • y) = r • product t x y :=
  (product t x).map_smul r y

instance : CommRing (TableAlg t) :=
  { (inferInstance : AddCommGroup (TableAlg t)) with
    mul := fun x y => product t x y
    one := identityVector t
    zero_mul := fun x => ((product t).flip x).map_zero
    mul_zero := fun x => (product t x).map_zero
    left_distrib := fun x y z => (product t x).map_add y z
    right_distrib := fun x y z => ((product t).flip z).map_add x y
    mul_comm := product_comm t
    mul_assoc := product_assoc t
    one_mul := identity_mul t
    mul_one := fun x => (product_comm t x _).trans (identity_mul t x) }

instance : Algebra R (TableAlg t) :=
  Algebra.ofModule (smul_product_left t) (smul_product_right t)

end TableAlg


section Coordinates

variable {V : Type*} [CommRing V] [Algebra R V]

private def entries (b : Module.Basis (Fin n) R V) (d : V →ₗ[R] V ⊗[R] V)
    (e : V →ₗ[R] R) (s : V →ₗ[R] V) : Slot n → R
  | .mul i j k => b.coord k (b i * b j)
  | .unit i => b.coord i 1
  | .delta i j k => (b.tensorProduct b).coord (j,k) (d (b i))
  | .eps i => e (b i)
  | .antipode i j => b.coord j (s (b i))

private theorem scalar_column {ι : Type*} [Fintype ι] (b : Module.Basis ι R V)
    (f : V →ₗ[R] R) (x : V) : f x = ∑ i, b.coord i x * f (b i) := by
  calc
    f x = f (∑ i, b.repr x i • b i) := by rw [b.sum_repr x]
    _ = ∑ i, b.repr x i * f (b i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    _ = ∑ i, b.coord i x * f (b i) := rfl

private theorem coord_tmul {ι κ U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Module R U] [Module R W] (b : Module.Basis ι R U) (c : Module.Basis κ R W)
    (x : U) (y : W) (i : ι) (j : κ) :
    (b.tensorProduct c).coord (i,j) (x ⊗ₜ[R] y) = b.coord i x * c.coord j y := by
  simp [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

private theorem coord_assoc_tmul (b : Module.Basis (Fin n) R V) (z : V ⊗[R] V) (y : V)
    (a u v : Fin n) : (b.tensorProduct (b.tensorProduct b)).coord (a,(u,v))
      (TensorProduct.assoc R V V V (z ⊗ₜ[R] y)) =
      (b.tensorProduct b).coord (a,u) z * b.coord v y := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    simp only [TensorProduct.assoc_tmul, coord_tmul]
    ring
  | add x w hx hw =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx, hw, add_mul]

private theorem coord_basis {ι W : Type*} [DecidableEq ι] [AddCommGroup W] [Module R W]
    (b : Module.Basis ι R W) (i j : ι) :
    b.coord j (b i) = if i = j then 1 else 0 := b.repr_self_apply i j

/-- Scalar coordinates of the two sides of each identity in a frame. -/
private def diagram (b : Module.Basis (Fin n) R V) (d : V →ₗ[R] V ⊗[R] V)
    (e : V →ₗ[R] R) (s : V →ₗ[R] V) : Law n → R
  | .assoc i j k l => b.coord l ((b i * b j) * b k) - b.coord l (b i * (b j * b k))
  | .comm i j l => b.coord l (b i * b j) - b.coord l (b j * b i)
  | .unit i l => b.coord l (1 * b i) - b.coord l (b i)
  | .coassoc i a u v =>
    let c := (b.tensorProduct (b.tensorProduct b)).coord (a,(u,v))
    c (TensorProduct.assoc R V V V (d.rTensor V (d (b i)))) - c (d.lTensor V (d (b i)))
  | .leftCounit i j =>
    b.coord j (TensorProduct.lid R V (e.rTensor V (d (b i)))) - b.coord j (b i)
  | .rightCounit i j =>
    b.coord j (TensorProduct.rid R V (e.lTensor V (d (b i)))) - b.coord j (b i)
  | .deltaMul i j a u =>
    let c := (b.tensorProduct b).coord (a,u)
    c (d (b i * b j)) - c (d (b i) * d (b j))
  | .epsMul i j => e (b i * b j) - e (b i) * e (b j)
  | .deltaUnit a u => (b.tensorProduct b).coord (a,u) (d 1) -
      (b.tensorProduct b).coord (a,u) (1 ⊗ₜ[R] 1)
  | .epsUnit => e 1 - 1
  | .leftAntipode i j =>
    b.coord j (LinearMap.mul' R V (s.rTensor V (d (b i)))) - b.coord j (e (b i) • (1 : V))
  | .rightAntipode i j =>
    b.coord j (LinearMap.mul' R V (s.lTensor V (d (b i)))) - b.coord j (e (b i) • (1 : V))

private theorem diagram_eq_residual (b : Module.Basis (Fin n) R V) (d : V →ₗ[R] V ⊗[R] V)
    (e : V →ₗ[R] R) (s : V →ₗ[R] V) (l : Law n) :
    diagram b d e s l = residual (entries b d e s) l := by
  let B := b.tensorProduct b
  let C := b.tensorProduct B
  let μ := LinearMap.mul R V
  have mulL (x : V) (k l : Fin n) :
      b.coord l (x * b k) = ∑ a, b.coord a x * b.coord l (b a * b k) :=
    coord_linear b b (μ.flip (b k)) x l
  have mulR (i : Fin n) (x : V) (l : Fin n) :
      b.coord l (b i * x) = ∑ a, b.coord a x * b.coord l (b i * b a) :=
    coord_linear b b (μ (b i)) x l
  have leftS (a c j : Fin n) := mulL (s (b a)) c j
  have rightS (a c j : Fin n) := mulR a (s (b c)) j
  cases l with
  | assoc i j k l => exact congrArg₂ (· - ·) (mulL _ k l) (mulR i _ l)
  | comm i j l => rfl
  | unit i l => exact congrArg₂ (· - ·) (mulL 1 i l) (coord_basis b i l)
  | epsMul i j => exact congrArg (· - _) (scalar_column b e (b i * b j))
  | epsUnit => exact congrArg (· - 1) (scalar_column b e 1)
  | deltaUnit a u =>
    exact congrArg₂ (· - ·) (coord_linear b B d 1 (a,u)) (coord_tmul b b 1 1 a u)
  | deltaMul i j a u =>
    apply congrArg₂ (· - ·) (coord_linear b B d _ (a,u))
    have h := coord_bilinear B B B (LinearMap.mul R (V ⊗[R] V)) (d (b i)) (d (b j)) (a,u)
    refine h.trans ?_
    simp only [B, entries, Fintype.sum_prod_type, Module.Basis.tensorProduct_apply,
      LinearMap.mul_apply', Algebra.TensorProduct.tmul_mul_tmul, coord_tmul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | coassoc i a u v =>
    have h₁ := coord_linear B C ((TensorProduct.assoc R V V V).toLinearMap.comp (d.rTensor V))
      (d (b i)) (a,(u,v))
    have h₂ := coord_linear B C (d.lTensor V) (d (b i)) (a,(u,v))
    apply congrArg₂ (· - ·)
    · simp only [B, C, Fintype.sum_prod_type, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, coord_assoc_tmul, coord_basis,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h₁
      exact h₁
    · simp only [B, C, Fintype.sum_prod_type,
        Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, coord_tmul, coord_basis,
        ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h₂
      exact h₂
  | leftCounit i j =>
    apply congrArg₂ (· - ·) _ (coord_basis b i j)
    have h := coord_linear B b ((TensorProduct.lid R V).toLinearMap.comp (e.rTensor V)) (d (b i)) j
    simp only [B, Fintype.sum_prod_type, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      map_smul, smul_eq_mul, coord_basis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  | rightCounit i j =>
    apply congrArg₂ (· - ·) _ (coord_basis b i j)
    have h := coord_linear B b ((TensorProduct.rid R V).toLinearMap.comp (e.lTensor V)) (d (b i)) j
    simp only [B, Fintype.sum_prod_type, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      map_smul, smul_eq_mul, coord_basis, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  | leftAntipode i j =>
    apply congrArg₂ (· - ·)
    · have h := coord_linear B b ((LinearMap.mul' R V).comp (s.rTensor V)) (d (b i)) j
      simp only [B, Fintype.sum_prod_type, LinearMap.comp_apply,
        Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        leftS, Finset.mul_sum] at h
      simpa only [entries, mul_assoc] using h
    · simp [entries, smul_eq_mul]
  | rightAntipode i j =>
    apply congrArg₂ (· - ·)
    · have h := coord_linear B b ((LinearMap.mul' R V).comp (s.lTensor V)) (d (b i)) j
      simp only [B, Fintype.sum_prod_type, LinearMap.comp_apply,
        Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        rightS, Finset.mul_sum] at h
      simpa only [entries, mul_assoc] using h
    · simp [entries, smul_eq_mul]

end Coordinates


/-- Extracting the tensors of an existing Hopf algebra gives a solution of all twelve laws. -/
theorem framedTable_law (b : Module.Basis (Fin n) R A) (l : Law n) :
    residual (framedTable b) l = 0 := by
  let d := Coalgebra.comul (R := R) (A := A)
  let e := Coalgebra.counit (R := R) (A := A)
  let s := HopfAlgebra.antipode R (A := A)
  have he : entries b d e s = framedTable b := by funext i; cases i <;> rfl
  rw [← he, ← diagram_eq_residual]
  cases l with
  | assoc i j k l => simp only [diagram, mul_assoc, sub_self]
  | comm i j l => simp only [diagram, mul_comm, sub_self]
  | _ => simp [diagram, d, e, s, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

namespace TableAlg

private def coproduct : TableAlg t →ₗ[R] TableAlg t ⊗[R] TableAlg t :=
  (tableBasis t).constr R fun i =>
    ((tableBasis t).tensorProduct (tableBasis t)).equivFun.symm fun jk =>
      t.val (.delta i jk.1 jk.2)

private def augment : TableAlg t →ₗ[R] R :=
  (tableBasis t).constr R fun i => t.val (.eps i)

private def inverseMap : TableAlg t →ₗ[R] TableAlg t :=
  (tableBasis t).constr R fun i => (tableBasis t).equivFun.symm fun j => t.val (.antipode i j)

private theorem tensors_eq : entries (tableBasis t) (coproduct t) (augment t) (inverseMap t) = t.val := by
  funext k
  cases k with
  | mul i j k => exact product_basis t i j k
  | unit i => exact identity_coord t i
  | delta i j k => simp only [entries, coproduct, Module.Basis.constr_basis, Module.Basis.coord_equivFun_symm]
  | eps i => simp only [entries, augment, Module.Basis.constr_basis]
  | antipode i j => simp only [entries, inverseMap, Module.Basis.constr_basis, Module.Basis.coord_equivFun_symm]

private theorem laws (l : Law n) :
    diagram (tableBasis t) (coproduct t) (augment t) (inverseMap t) l = 0 := by
  rw [diagram_eq_residual, tensors_eq]
  exact t.property l

instance : Coalgebra R (TableAlg t) where
  comul := coproduct t
  counit := augment t
  coassoc := by
    let b := tableBasis t
    apply b.ext
    intro i
    apply eq_of_coords (b.tensorProduct (b.tensorProduct b))
    rintro ⟨a,u,v⟩
    exact sub_eq_zero.mp (laws t (.coassoc i a u v))
  rTensor_counit_comp_comul := by
    apply (tableBasis t).ext
    intro i
    apply (TensorProduct.lid R (TableAlg t)).injective
    apply eq_of_coords (tableBasis t)
    intro j
    simpa only [LinearMap.comp_apply, TensorProduct.lid_tmul, one_smul,
      TensorProduct.mk_apply] using sub_eq_zero.mp (laws t (.leftCounit i j))
  lTensor_counit_comp_comul := by
    apply (tableBasis t).ext
    intro i
    apply (TensorProduct.rid R (TableAlg t)).injective
    apply eq_of_coords (tableBasis t)
    intro j
    simpa only [LinearMap.comp_apply, TensorProduct.rid_tmul, one_smul,
      TensorProduct.mk_apply, LinearMap.flip_apply] using sub_eq_zero.mp (laws t (.rightCounit i j))

/-- Extension from basis pairs of the multiplicativity of a linear map. -/
private theorem multiplicative {V W : Type*} [CommRing V] [Algebra R V]
    [CommRing W] [Algebra R W] (b : Module.Basis (Fin n) R V) (f : V →ₗ[R] W)
    (h : ∀ i j, f (b i * b j) = f (b i) * f (b j)) (x y : V) :
    f (x*y) = f x * f y := by
  apply eval_basis b (f.comp ((LinearMap.mul R V).flip y))
    (((LinearMap.mul R W).flip (f y)).comp f) x
  intro i
  exact eval_basis b (f.comp (LinearMap.mul R V (b i)))
    ((LinearMap.mul R W (f (b i))).comp f) y (h i)

instance : Bialgebra R (TableAlg t) :=
  Bialgebra.mk' R (TableAlg t) (sub_eq_zero.mp (laws t .epsUnit))
    (fun {x y} => multiplicative (tableBasis t) (augment t)
      (fun i j => sub_eq_zero.mp (laws t (.epsMul i j))) x y)
    (by
      apply eq_of_coords ((tableBasis t).tensorProduct (tableBasis t))
      rintro ⟨a,u⟩
      exact sub_eq_zero.mp (laws t (.deltaUnit a u)))
    (fun {x y} => multiplicative (tableBasis t) (coproduct t) (fun i j => by
      apply eq_of_coords ((tableBasis t).tensorProduct (tableBasis t))
      rintro ⟨a,u⟩
      exact sub_eq_zero.mp (laws t (.deltaMul i j a u))) x y)

instance : HopfAlgebra R (TableAlg t) where
  antipode := inverseMap t
  mul_antipode_rTensor_comul := by
    apply (tableBasis t).ext
    intro i
    apply eq_of_coords (tableBasis t)
    intro j
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact sub_eq_zero.mp (laws t (.leftAntipode i j))
  mul_antipode_lTensor_comul := by
    apply (tableBasis t).ext
    intro i
    apply eq_of_coords (tableBasis t)
    intro j
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact sub_eq_zero.mp (laws t (.rightAntipode i j))

end TableAlg

theorem framedTable_tableBasis : framedTable (tableBasis t) = t.val := by
  calc
    _ = entries (tableBasis t) (TableAlg.coproduct t) (TableAlg.augment t) (TableAlg.inverseMap t) := by
      funext i
      cases i <;> rfl
    _ = _ := TableAlg.tensors_eq t

end
end SgaExponent
