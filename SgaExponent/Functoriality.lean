module

public import SgaExponent.Bridge

@[expose] public section

namespace SgaExponent

open scoped BigOperators

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Row i is the image of the i-th basis element. -/
def convolve (t : Slot n → R) (F G : Fin n → Fin n → R) (i j : Fin n) : R :=
  ∑ a, ∑ b, ∑ u, ∑ v, (t (.delta i a b) * t (.mul u v j)) * (F a u * G b v)

def convPowers (t : Slot n → R) (F : Fin n → Fin n → R) : ℕ → Fin n → Fin n → R
  | 0 => fun i j => t (.eps i) * t (.unit j)
  | m + 1 => convolve t (convPowers t F m) F

theorem map_convolve (f : R →+* S) (t : Slot n → R) (F G : Fin n → Fin n → R)
    (i j : Fin n) :
    f (convolve t F G i j) = convolve (f ∘ t) (fun a b => f (F a b))
      (fun a b => f (G a b)) i j := by
  simp [convolve, map_sum]

theorem map_convPowers (f : R →+* S) (t : Slot n → R) (F : Fin n → Fin n → R)
    (m : ℕ) (i j : Fin n) : f (convPowers t F m i j) =
      convPowers (f ∘ t) (fun a b => f (F a b)) m i j := by
  induction m generalizing i j with
  | zero => simp [convPowers]
  | succ m ih => simp only [convPowers, map_convolve, ih]

theorem convolve_mem (t : Slot n → R) (F G : Fin n → Fin n → R) (I J : Ideal R)
    (hF : ∀ a b, F a b ∈ I) (hG : ∀ a b, G a b ∈ J) (i j : Fin n) :
    convolve t F G i j ∈ I * J := by
  unfold convolve
  apply Ideal.sum_mem
  intro a _
  apply Ideal.sum_mem
  intro b _
  apply Ideal.sum_mem
  intro u _
  apply Ideal.sum_mem
  intro v _
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hF _ _) (hG _ _))

theorem convPowers_mem (t : Slot n → R) (Q : Fin n → Fin n → R) (J : Ideal R)
    (hQ : ∀ i j, Q i j ∈ J) (m : ℕ) (i j : Fin n) : convPowers t Q m i j ∈ J ^ m := by
  induction m generalizing i j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact convolve_mem t _ _ _ _ ih hQ i j

/-- Equality of the underlying coordinate maps is detected after localization at maximal ideals. -/
theorem killed_of_localized_values {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (m : ℕ) (h : ∀ (P : Ideal R) [P.IsMaximal] (x : A),
      LocalizedModule.mkLinearMap P.primeCompl A
        ((WithConv.toConv (AlgHom.id R A) ^ m).ofConv x) =
      LocalizedModule.mkLinearMap P.primeCompl A
        ((1 : WithConv (A →ₐ[R] A)).ofConv x)) :
    FiniteLocallyFreeGroupSchemeExponent.IsKilledBy R A m := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  exact Module.eq_of_localization_maximal
    (fun (P : Ideal R) _ => LocalizedModule P.primeCompl A)
    (fun (P : Ideal R) _ => LocalizedModule.mkLinearMap P.primeCompl A) _ _ (fun P _ => h P x)

open WithConv

/-- Postcomposition acts on the monoid of points, even when the target has
only an algebra structure. -/
noncomputable def postPoint {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra R A] [Algebra R B] [Algebra R C] (f : B →ₐ[R] C) :
    WithConv (A →ₐ[R] B) →* WithConv (A →ₐ[R] C) where
  toFun g := toConv (f.comp g.ofConv)
  map_one' := by
    apply WithConv.ext
    ext x
    simp [AlgHom.convOne_def, Algebra.ofId_apply]
  map_mul' g h := WithConv.ext (AlgHom.comp_convMul_distrib f g h)

/-- Multiplication of output ideals under convolution works without a basis. -/
theorem convolution_mem_ideals {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (F G : WithConv (A →ₗ[R] A)) (I J : Ideal A) (hf : ∀ a, F a ∈ I)
    (hg : ∀ a, G a ∈ J) (a : A) : (F*G) a ∈ I*J := by
  rw [(Coalgebra.Repr.arbitrary R a).convMul_apply F G]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_mul (hf _) (hg _))

theorem convolution_pow_mem_ideal {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (F : WithConv (A →ₗ[R] A)) (I : Ideal A) (hf : ∀ a, F a ∈ I) (m : ℕ) (a : A) :
    (F^m) a ∈ I^m := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact convolution_mem_ideals _ _ _ _ ih hf a

theorem identity_error_in_augmentation {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (x : A) : (toConv (LinearMap.id : A →ₗ[R] A) - 1) x ∈
      RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom := by
  let e := Bialgebra.counitAlgHom R A
  change e (x - algebraMap R A (e x)) = 0
  simp


open FiniteLocallyFreeGroupSchemeExponent in
theorem convPowers_eq_coordinatePower {V : Type*} [CommRing V] [HopfAlgebra R V]
    (b : Module.Basis (Fin n) R V) (m : ℕ) (i j : Fin n) :
    b.repr (coordinatePower R V m (b i)) j =
      convPowers (framedTable b) (fun u v => if u = v then 1 else 0) m i j := by
  classical
  let t := framedTable b
  let u := toConv (AlgHom.id R V)
  have succ_matrix (f g : WithConv (V →ₐ[R] V)) (i j : Fin n) :
      b.coord j ((f*g).ofConv (b i)) = convolve t
        (fun a z => b.coord z (f.ofConv (b a))) (fun a z => b.coord z (g.ofConv (b a))) i j := by
    let B := b.tensorProduct b
    let L := Algebra.TensorProduct.lift f.ofConv g.ofConv (fun _ _ => Commute.all ..)
    have h := coord_linear B b L.toLinearMap (Coalgebra.comul (R := R) (b i)) j
    have hmul (a c : Fin n) :
        b.coord j (f.ofConv (b a) * g.ofConv (b c)) =
        ∑ v, ∑ w, b.coord v (f.ofConv (b a)) * b.coord w (g.ofConv (b c)) *
          b.coord j (b v * b w) :=
      coord_bilinear b b b (LinearMap.mul R V) _ _ j
    rw [show (f*g).ofConv (b i) = L (Coalgebra.comul (R := R) (b i)) from
      AlgHom.convMul_apply f g (b i)]
    change b.coord j (L (Coalgebra.comul (R := R) (b i))) =
      ∑ a, ∑ c, ∑ v, ∑ w, (B.coord (a,c) (Coalgebra.comul (R := R) (b i)) *
        b.coord j (b v * b w)) * (b.coord v (f.ofConv (b a)) * b.coord w (g.ofConv (b c)))
    simpa only [B, L, AlgHom.toLinearMap_apply, Fintype.sum_prod_type,
      Module.Basis.tensorProduct_apply, Algebra.TensorProduct.lift_tmul, hmul, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm] using h
  induction m generalizing i j with
  | zero =>
    simp [coordinatePower, convPowers, AlgHom.convOne_def, framedTable, Algebra.ofId_apply,
      Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    change b.coord j ((u^(k+1)).ofConv (b i)) = _
    rw [pow_succ, succ_matrix]
    have F (a z : Fin n) : b.coord z ((u^k).ofConv (b a)) =
        convPowers t (fun v w => if v = w then 1 else 0) k a z := ih a z
    have G (a z : Fin n) : b.coord z (u.ofConv (b a)) = if a = z then 1 else 0 :=
      b.repr_self_apply a z
    simp only [convPowers, F, G, t]

open FiniteLocallyFreeGroupSchemeExponent in
theorem killed_iff_table_powers {V : Type*} [CommRing V] [HopfAlgebra R V]
    (b : Module.Basis (Fin n) R V) (m : ℕ) : IsKilledBy R V m ↔
      ∀ i j, convPowers (framedTable b) (fun a c => if a = c then 1 else 0) m i j =
        convPowers (framedTable b) (fun a c => if a = c then 1 else 0) 0 i j := by
  simp only [← convPowers_eq_coordinatePower]
  constructor
  · intro h i j
    exact congrArg (fun w : WithConv (V →ₐ[R] V) => b.repr (w.ofConv (b i)) j) h
  · intro h
    apply WithConv.ext
    apply AlgHom.toLinearMap_injective
    exact eq_of_frame_entries b h

/-- Scalar specialization of a power matrix, with identity as its initial endomorphism. -/
theorem map_identity_powers (f : R →+* S) (t : Slot n → R) (m : ℕ) (i j : Fin n) :
    f (convPowers t (fun a b => if a = b then 1 else 0) m i j) =
      convPowers (f ∘ t) (fun a b => if a = b then 1 else 0) m i j := by
  have h : (fun a b : Fin n => f (if a = b then 1 else 0)) = (fun a b => if a = b then 1 else 0) := by
    funext a b
    split_ifs <;> simp
  rw [map_convPowers, h]

end SgaExponent

/- Adapted from Left to Solve, PR 4358 (Git blob 02654fca0806b3fc3282225271d36e55c8b7fb72).
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
See licenses/LeftToSolve-LICENSE and licenses/LeftToSolve-NOTICE.
Local changes: standalone imports, base-change lemma shared with descent, public field bound. -/
namespace FiniteLocallyFreeGroupSchemeExponent
open WithConv Coalgebra Bialgebra HopfAlgebra TensorProduct

theorem convPow_includeRight {k K A : Type*} [CommRing k] [CommRing K] [Algebra k K]
    [CommRing A] [HopfAlgebra k A] (m : ℕ) (a : A) :
    (toConv (AlgHom.id K (K ⊗[k] A)) ^ m).ofConv (1 ⊗ₜ[k] a) =
      1 ⊗ₜ[k] ((toConv (AlgHom.id k A) ^ m).ofConv a) := by
  induction m generalizing a with
  | zero =>
    simp [AlgHom.convOne_def, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  | succ m ih =>
    rw [pow_succ, AlgHom.convMul_apply, pow_succ, AlgHom.convMul_apply]
    have hcomul : Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] a) =
        ∑ i ∈ (ℛ k a).index, ((1 : K) ⊗ₜ[k] (ℛ k a).left i) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] (ℛ k a).right i) := by
      change AlgebraTensorModule.tensorTensorTensorComm k K k K K K A A
        ((Coalgebra.comul (R := K) (1 : K)) ⊗ₜ[k] (Coalgebra.comul (R := k) a)) = _
      rw [← (ℛ k a).eq]
      change AlgebraTensorModule.tensorTensorTensorComm k K k K K K A A
        (((1 : K) ⊗ₜ[K] (1 : K)) ⊗ₜ[k] ∑ i ∈ (ℛ k a).index, (ℛ k a).left i ⊗ₜ[k] (ℛ k a).right i) = _
      simp [map_sum, TensorProduct.tmul_sum]
    rw [hcomul, map_sum]
    rw [← (ℛ k a).eq, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ih, Algebra.TensorProduct.tmul_mul_tmul]

/-- A common power identity on free frames descends to a projective algebra of the same rank. -/
theorem killed_projective_of_free (n m : ℕ) (R A : Type) [CommRing R] [CommRing A]
    [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]
    (hr : Module.rankAtStalk (R := R) A = fun _ => n)
    (hf : ∀ (S B : Type) [CommRing S] [CommRing B] [HopfAlgebra S B],
      Module.Basis (Fin n) S B → IsKilledBy S B m) : IsKilledBy R A m := by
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
  have hn : Module.finrank S L = n := congrFun hr (⟨P, inferInstance⟩ : PrimeSpectrum R)
  let b := ((Module.finBasis S L).map e).reindex (finCongr hn)
  have he := DFunLike.congr_fun (congrArg WithConv.ofConv (hf S B b)) ((1 : S) ⊗ₜ[R] x)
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


end FiniteLocallyFreeGroupSchemeExponent
