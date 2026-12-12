module

public import SgaExponent.Deligne

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent

open scoped BigOperators TensorProduct
open WithConv Coalgebra Bialgebra HopfAlgebra TensorProduct SgaExponent

namespace Three

variable {R : Type*} [CommRing R]

private lemma sum3 (f : Fin 3 → R) : ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- The two columns of multiplication by the translating element are multiples of
one vector. The antipode equations would give this matrix a right inverse. -/
private lemma impossible [Nontrivial R] (a b c d X Y p q s t w z : R)
    (h11 : a + X*q = 0) (h12 : b + X*p = 0)
    (h21 : c + Y*q = 0) (h22 : d + Y*p = 0)
    (k11 : 1 + a*s + b*t = 0) (k12 : a*w + b*z = 0)
    (k21 : c*s + d*t = 0) (k22 : 1 + c*w + d*z = 0) : False := by
  have e1 : X*(q*s+p*t) = 1 := by linear_combination s*h11 + t*h12 - k11
  have e2 : X*(q*w+p*z) = 0 := by linear_combination w*h11 + z*h12 - k12
  have e3 : Y*(q*s+p*t) = 0 := by linear_combination s*h21 + t*h22 - k21
  have e4 : Y*(q*w+p*z) = 1 := by linear_combination w*h21 + z*h22 - k22
  apply (one_ne_zero : (1 : R) ≠ 0)
  calc
    (1 : R) = (X*(q*s+p*t))*(Y*(q*w+p*z)) := by rw [e1, e4, one_mul]
    _ = (X*(q*w+p*z))*(Y*(q*s+p*t)) := by ring
    _ = 0 := by rw [e2, e3, zero_mul]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
private lemma exclude [IsDomain R] (t : Slot 3 → R)
    (law : ∀ l, residual t l = 0)
    (hu : ∀ i, t (.unit i) = if i = 0 then 1 else 0)
    (he : ∀ i, t (.eps i) = if i = 0 then 1 else 0)
    (hB : t (.delta 2 1 1) = 0) (hG : t (.delta 1 2 2) = 0)
    (hA : t (.delta 1 1 1) = t (.delta 2 1 2) + t (.delta 2 2 1))
    (hH : t (.delta 2 2 2) = t (.delta 1 1 2) + t (.delta 1 2 1)) : False := by
  have m0 (i j) : t (.mul 0 i j) = if i = j then 1 else 0 := by
    simpa [SgaExponent.residual, sum3, hu, sub_eq_zero] using law (.unit i j)
  have mc (i j k) : t (.mul i j k) = t (.mul j i k) :=
    sub_eq_zero.mp (law (.comm i j k))
  have m1 (i j) : t (.mul i 0 j) = if i = j then 1 else 0 :=
    (mc i 0 j).trans (m0 i j)
  have m2 (i j) : t (.mul i j 0) = t (.eps i) * t (.eps j) := by
    simpa [SgaExponent.residual, sum3, he, sub_eq_zero] using law (.epsMul i j)
  have m21 (i) := mc 2 1 i
  have d0 (i j) : t (.delta 0 i j) = t (.unit i) * t (.unit j) := by
    simpa [SgaExponent.residual, sum3, hu, sub_eq_zero] using law (.deltaUnit i j)
  have dl (i j) : t (.delta i 0 j) = if i = j then 1 else 0 := by
    simpa [SgaExponent.residual, sum3, he, sub_eq_zero] using law (.leftCounit i j)
  have dr (i j) : t (.delta i j 0) = if i = j then 1 else 0 := by
    simpa [SgaExponent.residual, sum3, he, sub_eq_zero] using law (.rightCounit i j)
  have s0 (i) : t (.antipode 0 i) = t (.unit i) := by
    have h := law (.leftAntipode 0 i)
    fin_cases i <;> simpa [SgaExponent.residual, sum3, d0, hu, he, m1, sub_eq_zero] using h
  have s1 (i) : t (.antipode i 0) = t (.eps i) := by
    have h := law (.rightAntipode i 0)
    fin_cases i <;> simpa [SgaExponent.residual, sum3, m2, he, hu, dl, sub_eq_zero] using h
  have hCD : t (.delta 1 1 2) * t (.delta 2 1 2) = 0 := by
    have h := law (.coassoc 1 1 1 2)
    simp [SgaExponent.residual, sum3, d0, hu, hA, hB, hG, hH, -mul_eq_zero] at h
    linear_combination -h
  have hEF : t (.delta 1 2 1) * t (.delta 2 2 1) = 0 := by
    have h := law (.coassoc 1 2 1 1)
    simp [SgaExponent.residual, sum3, d0, hu, hA, hB, hG, hH, -mul_eq_zero] at h
    linear_combination h
  have hDF : t (.delta 2 1 2) * t (.delta 2 2 1) = 0 := by
    have h := law (.coassoc 2 1 1 2)
    simp [SgaExponent.residual, sum3, d0, hu, hA, hB, hG, hH, -mul_eq_zero] at h
    linear_combination h
  have hCE : t (.delta 1 1 2) * t (.delta 1 2 1) = 0 := by
    have h := law (.coassoc 1 1 2 2)
    simp [SgaExponent.residual, sum3, d0, hu, hA, hB, hG, hH, -mul_eq_zero] at h
    linear_combination -h
  have hor : (t (.delta 1 1 2) = 0 ∧ t (.delta 2 2 1) = 0) ∨
      (t (.delta 2 1 2) = 0 ∧ t (.delta 1 2 1) = 0) := by
    rcases mul_eq_zero.mp hCD with hc | hd
    · rcases mul_eq_zero.mp hEF with he' | hf
      · rcases mul_eq_zero.mp hDF with hd | hf
        · exact .inr ⟨hd, he'⟩
        · exact .inl ⟨hc, hf⟩
      · exact .inl ⟨hc, hf⟩
    · rcases mul_eq_zero.mp hCE with hc | he'
      · rcases mul_eq_zero.mp hEF with he' | hf
        · exact .inr ⟨hd, he'⟩
        · exact .inl ⟨hc, hf⟩
      · exact .inr ⟨hd, he'⟩
  rcases hor with ⟨hc, hf⟩ | ⟨hd, he'⟩
  · let u := t (.delta 2 1 2)
    let v := t (.delta 1 2 1)
    let p := t (.mul 1 2 1)
    let q := t (.mul 1 2 2)
    let a := 1 + u*t (.mul 1 1 1) + v*p
    let b := u*p + v*t (.mul 2 2 1)
    let c := u*t (.mul 1 1 2) + v*q
    let d := 1 + u*q + v*t (.mul 2 2 2)
    refine impossible a b c d (a*u+b*v) (c*u+d*v) p q
      (t (.antipode 1 1)) (t (.antipode 1 2)) (t (.antipode 2 1)) (t (.antipode 2 2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := law (.deltaMul 1 2 1 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.deltaMul 1 2 1 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.deltaMul 1 2 2 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.deltaMul 1 2 2 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.rightAntipode 1 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h
    · have h := law (.rightAntipode 2 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h
    · have h := law (.rightAntipode 1 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h
    · have h := law (.rightAntipode 2 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hc, hf] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h
  · let u := t (.delta 2 2 1)
    let v := t (.delta 1 1 2)
    let p := t (.mul 1 2 1)
    let q := t (.mul 1 2 2)
    let a := 1 + u*t (.mul 1 1 1) + v*p
    let b := u*p + v*t (.mul 2 2 1)
    let c := u*t (.mul 1 1 2) + v*q
    let d := 1 + u*q + v*t (.mul 2 2 2)
    refine impossible a b c d (a*u+b*v) (c*u+d*v) p q
      (t (.antipode 1 1)) (t (.antipode 1 2)) (t (.antipode 2 1)) (t (.antipode 2 2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h := law (.deltaMul 1 2 2 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.deltaMul 1 2 1 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.deltaMul 1 2 2 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.deltaMul 1 2 1 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination -h
    · have h := law (.leftAntipode 1 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h
    · have h := law (.leftAntipode 2 1)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h
    · have h := law (.leftAntipode 1 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h
    · have h := law (.leftAntipode 2 2)
      simp [SgaExponent.residual, sum3, d0, dl, dr, m0, m1, m21, s0, s1, hu, he,
        hA, hB, hG, hH, hd, he'] at h
      dsimp only [a, b, c, d, p, q, u, v]
      linear_combination h

/-- A nonzero defect cannot be cancelled. Its annihilator, however, lies
in the maximal ideal, even if the defect itself dies in the residue field. -/
private lemma vanish [IsLocalRing R] (t : Slot 3 → R)
    (law : ∀ l, residual t l = 0)
    (hu : ∀ i, t (.unit i) = if i = 0 then 1 else 0)
    (he : ∀ i, t (.eps i) = if i = 0 then 1 else 0)
    (z : R)
    (hB : z * t (.delta 2 1 1) = 0) (hG : z * t (.delta 1 2 2) = 0)
    (hA : z * (t (.delta 1 1 1) - (t (.delta 2 1 2) + t (.delta 2 2 1))) = 0)
    (hH : z * (t (.delta 2 2 2) - (t (.delta 1 1 2) + t (.delta 1 2 1))) = 0) :
    z = 0 := by
  by_contra hn
  let f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
  have kill (r : R) (h : z * r = 0) : f r = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ¬ IsUnit r
    rintro ⟨u, rfl⟩
    apply hn
    calc
      z = z * (↑u * ↑(u⁻¹) : R) := by simp
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  refine exclude (f ∘ t) (fun l => ?_) (fun i => ?_) (fun i => ?_)
    (kill _ hB) (kill _ hG) ?_ ?_
  · rw [← map_residual, law, map_zero]
  · by_cases hi : i = 0 <;> simp [hu, hi]
  · by_cases hi : i = 0 <;> simp [he, hi]
  · simpa only [map_sub, map_add, sub_eq_zero, Function.comp_apply] using kill _ hA
  · simpa only [map_sub, map_add, sub_eq_zero, Function.comp_apply] using kill _ hH

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
private lemma symm [IsLocalRing R] (t : Slot 3 → R)
    (law : ∀ l, residual t l = 0)
    (hu : ∀ i, t (.unit i) = if i = 0 then 1 else 0)
    (he : ∀ i, t (.eps i) = if i = 0 then 1 else 0) :
    ∀ i j k, t (.delta i j k) = t (.delta i k j) := by
  have d0 (i j) : t (.delta 0 i j) = t (.unit i) * t (.unit j) := by
    simpa [SgaExponent.residual, sum3, hu, sub_eq_zero] using law (.deltaUnit i j)
  have dl (i j) : t (.delta i 0 j) = if i = j then 1 else 0 := by
    simpa [SgaExponent.residual, sum3, he, sub_eq_zero] using law (.leftCounit i j)
  have dr (i j) : t (.delta i j 0) = if i = j then 1 else 0 := by
    simpa [SgaExponent.residual, sum3, he, sub_eq_zero] using law (.rightCounit i j)
  have h1111 := law (.coassoc 1 1 1 1)
  have h1112 := law (.coassoc 1 1 1 2)
  have h1121 := law (.coassoc 1 1 2 1)
  have h1122 := law (.coassoc 1 1 2 2)
  have h1211 := law (.coassoc 1 2 1 1)
  have h1212 := law (.coassoc 1 2 1 2)
  have h1221 := law (.coassoc 1 2 2 1)
  have h1222 := law (.coassoc 1 2 2 2)
  have h2111 := law (.coassoc 2 1 1 1)
  have h2112 := law (.coassoc 2 1 1 2)
  have h2211 := law (.coassoc 2 2 1 1)
  have h2212 := law (.coassoc 2 2 1 2)
  simp [SgaExponent.residual, sum3, d0, hu] at h1111 h1112 h1121 h1122 h1211 h1212 h1221 h1222 h2111 h2112 h2211 h2212
  have h1 : t (.delta 1 1 2) = t (.delta 1 2 1) := by
    apply sub_eq_zero.mp
    apply vanish t law hu he
    · linear_combination -h1111
    · linear_combination h1222
    · linear_combination h1121 + h1112 + h1211
    · linear_combination -h1122 - h1221 - h1212
  have h2 : t (.delta 2 1 2) = t (.delta 2 2 1) := by
    apply sub_eq_zero.mp
    apply vanish t law hu he
    · linear_combination -h2111
    · linear_combination -h1212
    · linear_combination h2112 + h2211 - h1111
    · linear_combination -h2212 + h1112 + h1211
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dl, dr, d0, hu, h1, h2]

end Three

section ExactSmallRanks

/-- A free rank-three commutative Hopf algebra over a local ring is cocommutative. -/
theorem isCocomm_of_rank_three_local {S B : Type*} [CommRing S] [IsLocalRing S]
    [CommRing B] [HopfAlgebra S B] [Module.Finite S B] [Module.Free S B]
    (hr : Module.finrank S B = 3) : Coalgebra.IsCocomm S B := by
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
  have hfinK : Module.finrank S K = 2 := by
    rw [hr, Module.finrank_self] at hfin_split
    omega
  let bK : Module.Basis (Fin 2) S K := (Module.finBasis S K).reindex (finCongr hfinK)
  let e3 : (Fin 3 → S) ≃ₗ[S] S × K :=
    { toFun := fun v => (v 0, v 1 • bK 0 + v 2 • bK 1)
      map_add' := fun u v => by
        apply Prod.ext
        · rfl
        · change (u 1 + v 1) • bK 0 + (u 2 + v 2) • bK 1 =
            (u 1 • bK 0 + u 2 • bK 1) + (v 1 • bK 0 + v 2 • bK 1)
          simp only [add_smul]
          abel
      map_smul' := fun r v => by
        apply Prod.ext
        · rfl
        · simp [smul_add, mul_smul]
      invFun := fun p => ![p.1, bK.repr p.2 0, bK.repr p.2 1]
      left_inv := fun v => by
        ext i
        fin_cases i <;> simp
      right_inv := fun ⟨r, k⟩ => by
        apply Prod.ext
        · rfl
        · have h := bK.sum_repr k
          rw [Fin.sum_univ_two] at h
          exact h }
  let b : Module.Basis (Fin 3) S B := Module.Basis.ofEquivFun (split.trans e3.symm)
  have he (i) : framedTable b (.eps i) = if i = 0 then 1 else 0 := by
    change b.repr (b i) 0 = _
    rw [b.repr_self, Finsupp.single_apply]
  have hb : b 0 = 1 := by
    have h : b.repr 1 = Finsupp.single 0 1 := by
      have h0 : (⟨1 - algebraMap S B (ε 1), by simp [K, ε]⟩ : K) = 0 := by ext; simp [ε]
      ext i
      change e3.symm (split 1) i = _
      change ![ε 1, bK.repr ⟨1 - algebraMap S B (ε 1), _⟩ 0,
        bK.repr ⟨1 - algebraMap S B (ε 1), _⟩ 1] i = _
      rw [h0]
      fin_cases i <;> simp [ε]
    exact b.repr.injective ((b.repr_self 0).trans h.symm)
  have hu (i) : framedTable b (.unit i) = if i = 0 then 1 else 0 := by
    change b.repr 1 i = _
    rw [← hb, b.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hs := Three.symm (framedTable b) (framedTable_law b) hu he
  refine ⟨b.ext fun i => ?_⟩
  change TensorProduct.comm S B B (Coalgebra.comul (R := S) (b i)) =
    Coalgebra.comul (R := S) (b i)
  rw [← recover_delta b i, Fintype.sum_prod_type, map_sum]
  simp only [map_sum, map_smul, TensorProduct.comm_tmul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by rw [hs i k j]

/-- Every finite locally free group scheme of rank `3` over any commutative ring is killed by `3`. -/
theorem isUniversalKillingExponent_three : IsUniversalKillingExponent.{0, 0} 3 3 := by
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
  have hrankL : Module.finrank S L = 3 := congrFun hr (⟨P, inferInstance⟩ : PrimeSpectrum R)
  let b := ((Module.finBasis S L).map e).reindex (finCongr hrankL)
  let _ : Module.Finite S B := Module.Finite.of_basis b
  let _ : Module.Free S B := Module.Free.of_basis b
  have hrankB : Module.finrank S B = 3 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let _ : Coalgebra.IsCocomm S B := isCocomm_of_rank_three_local (S := S) (B := B) hrankB
  have hk := killed_free_of_isCocomm (n := 3) (R := S) (A := B) b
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
  change LocalizedModule.mkLinearMap P.primeCompl A ((toConv (AlgHom.id R A) ^ 3).ofConv x) =
    LocalizedModule.mkLinearMap P.primeCompl A ((1 : WithConv (A →ₐ[R] A)).ofConv x)
  simpa only [hsymm] using he'

theorem optimal_exponent_three :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} 3 m} : Set ℕ) = 3 := by
  let T : Set ℕ := (↑) '' {m | IsUniversalKillingExponent.{0, 0} 3 m}
  have h3mem : (3 : ℕ) ∈ T := ⟨3, isUniversalKillingExponent_three, rfl⟩
  have hle : sInf T ≤ 3 := csInf_le' h3mem
  obtain ⟨a, ha, heq⟩ := csInf_mem ⟨3, h3mem⟩
  have hdvd : (3 : ℕ) ∣ (a : ℕ) := rank_dvd_universal 3 a ha
  have hge : 3 ≤ (a : ℕ) := Nat.le_of_dvd a.pos hdvd
  exact le_antisymm hle (heq ▸ hge)

end ExactSmallRanks

end FiniteLocallyFreeGroupSchemeExponent
