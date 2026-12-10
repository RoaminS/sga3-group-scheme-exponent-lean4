module

public import SgaExponent.Models
public import SgaExponent.Functoriality
public import SgaExponent.FieldPower

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent

open WithConv
open scoped TensorProduct

/-- Fiberwise vanishing puts the ideal of a finite array of entries in the nilradical. -/
theorem entryIdeal_nilpotent {R : Type} [CommRing R] {ι : Type} [Finite ι] (q : ι → R)
    (hf : ∀ (K : Type) [Field K] (f : R →+* K) (i : ι), f (q i) = 0) :
    IsNilpotent (Ideal.span (Set.range q)) := by
  have hfg : (Ideal.span (Set.range q)).FG := Submodule.fg_span (Set.finite_range q)
  apply hfg.isNilpotent_iff_le_nilradical.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply nilpotent_iff_mem_prime.mpr
  intro P hP
  let _ : P.IsPrime := hP
  let f := algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))
  simpa [f] using hf _ (f.comp (Ideal.Quotient.mk P)) i

theorem coordinatePower_comp {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (a b : ℕ) (x : A) :
    coordinatePower R A a (coordinatePower R A b x) = coordinatePower R A (a*b) x := by
  let u := toConv (AlgHom.id R A)
  have he : SgaExponent.postPoint (coordinatePower R A a) u = u^a := by
    apply WithConv.ext
    ext y
    rfl
  have H := (SgaExponent.postPoint (coordinatePower R A a)).map_pow u b
  rw [he, ← pow_mul] at H
  exact congrArg (fun w : WithConv (A →ₐ[R] A) => w.ofConv x) H

/-- Composition raises the order in a nilpotent ideal of the base. Here the
initial power M need only agree with the zero-th power modulo that ideal. -/
theorem killed_of_nilpotent_base_error {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    (M c : ℕ) (J : Ideal R) (hc : J^c = ⊥)
    (hj : ∀ x : A, coordinatePower R A M x - coordinatePower R A 0 x ∈
      J • (⊤ : Submodule R A)) : IsKilledBy R A (M^c) := by
  let P := coordinatePower R A
  let D (a : ℕ) := (P a).toLinearMap - (P 0).toLinearMap
  have mulD (a b : ℕ) (x : A) : D a (D b x) = D (a*b) x := by
    change P a (P b x - P 0 x) - P 0 (P b x - P 0 x) = P (a*b) x - P 0 x
    simp only [map_sub, P, coordinatePower_comp, Nat.mul_zero, Nat.zero_mul, sub_self, sub_zero]
  have hmap : (⊤ : Submodule R A).map (D M) ≤ J • ⊤ := by
    rintro _ ⟨x, _, rfl⟩
    exact hj x
  have H (k : ℕ) (x : A) : D (M^k) x ∈ J^k • (⊤ : Submodule R A) := by
    induction k with
    | zero => simp [Ideal.map_top]
    | succ k ih =>
      rw [pow_succ' M k, ← mulD]
      have h := Submodule.mem_map_of_mem (f := D M) ih
      apply (show (J^k • (⊤ : Submodule R A)).map (D M) ≤ J^(k+1) • ⊤ from ?_) h
      rw [Submodule.map_smul'', pow_succ, Submodule.mul_smul]
      gcongr
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  have h := H c x
  rw [hc, Submodule.bot_smul] at h
  exact sub_eq_zero.mp (show P (M^c) x - P 0 x = 0 from h)

/-- The finite-coordinate reduction needs only pointwise field tests for the
entries of the defect, also in mixed characteristic. -/
theorem free_killed_of_field_tests {R A : Type} [CommRing R] [CommRing A] [HopfAlgebra R A]
    {n : ℕ} (b : Module.Basis (Fin n) R A) (M : ℕ)
    (hf : ∀ (K : Type) [Field K] (f : R →+* K) (i j : Fin n),
      f (b.repr (coordinatePower R A M (b i) - coordinatePower R A 0 (b i)) j) = 0) :
    ∃ c : ℕ, IsKilledBy R A (M^c) := by
  let D := (coordinatePower R A M).toLinearMap - (coordinatePower R A 0).toLinearMap
  let q (ij : Fin n × Fin n) := b.repr (D (b ij.1)) ij.2
  let J := Ideal.span (Set.range q)
  obtain ⟨c, hc⟩ := entryIdeal_nilpotent q (fun K _ f ij => hf K f ij.1 ij.2)
  refine ⟨c, killed_of_nilpotent_base_error M c J hc (fun x => ?_)⟩
  change D x ∈ J • (⊤ : Submodule R A)
  have hb (i : Fin n) : D (b i) ∈ J • (⊤ : Submodule R A) := by
    rw [← b.sum_repr (D (b i))]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem_smul
    · exact Ideal.subset_span ⟨(i,j), rfl⟩
    · trivial
  rw [← b.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hb i)

theorem universal_gcd (n a b : ℕ+) (ha : IsUniversalKillingExponent.{0, 0} n a)
    (hb : IsUniversalKillingExponent.{0, 0} n b) :
    IsUniversalKillingExponent.{0, 0} n
      ⟨Nat.gcd (a : ℕ) (b : ℕ), Nat.gcd_pos_of_pos_left _ a.pos⟩ := by
  intro R _ A _ _ _ _ hr
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (ha R A hr))
    (orderOf_dvd_iff_pow_eq_one.mpr (hb R A hr))

theorem optimal_exponent_sInf_ne_zero_of_exists (n : ℕ+)
    (h : ∃ m, IsUniversalKillingExponent.{0, 0} n m) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ≠ 0 := by
  obtain ⟨m, hm⟩ := h
  let T : Set ℕ := (↑) '' {a | IsUniversalKillingExponent.{0, 0} n a}
  have hT : T.Nonempty := ⟨_, m, hm, rfl⟩
  obtain ⟨a, _, ha⟩ := csInf_mem hT
  exact ha ▸ a.ne_zero

theorem optimal_exponent_prime_dvd_iff_of_power (n : ℕ+) (p : ℕ) (hp : p.Prime)
    (h : ∃ k : ℕ+, IsUniversalKillingExponent.{0, 0} n (n ^ (k : ℕ))) :
    p ∣ sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ↔ p ∣ (n : ℕ) := by
  obtain ⟨k, hk⟩ := h
  let T : Set ℕ := (↑) '' {a | IsUniversalKillingExponent.{0, 0} n a}
  have hT : T.Nonempty := ⟨_, n ^ (k : ℕ), hk, rfl⟩
  obtain ⟨a, ha, heq⟩ := csInf_mem hT
  change p ∣ sInf T ↔ _
  rw [← heq]
  refine ⟨fun hpa => hp.dvd_of_dvd_pow (n := (k : ℕ)) (dvd_trans hpa ?_), fun hpn =>
    dvd_trans hpn (rank_dvd_universal n a ha)⟩
  let b := n ^ (k : ℕ)
  let d : ℕ+ := ⟨Nat.gcd (a : ℕ) (b : ℕ), Nat.gcd_pos_of_pos_left _ a.pos⟩
  have hd : (d : ℕ) ∈ T := ⟨d, universal_gcd n a b ha hk, rfl⟩
  have had : (a : ℕ) ≤ (d : ℕ) := heq.symm ▸ csInf_le' hd
  have he : (a : ℕ) = (d : ℕ) :=
    le_antisymm had (Nat.le_of_dvd a.pos (Nat.gcd_dvd_left _ _))
  have hb : (a : ℕ) ∣ (b : ℕ) := by
    calc
      (a : ℕ) = (d : ℕ) := he
      _ ∣ (b : ℕ) := Nat.gcd_dvd_right (a : ℕ) (b : ℕ)
  simpa [b, PNat.pow_coe] using hb


open SgaExponent in
theorem exists_universal_power_killing_exponent (n : ℕ+) :
    ∃ k : ℕ+, IsUniversalKillingExponent.{0, 0} n (n ^ (k : ℕ)) := by
  classical
  let B := FramedRing (n : ℕ)
  let t : Tables (n : ℕ) B := ⟨universalTable, universalTable_law⟩
  let A₀ := TableAlg t
  let b₀ := tableBasis t
  let M := (n : ℕ)^((n : ℕ)+1)
  have ht : framedTable b₀ = universalTable := framedTable_tableBasis t
  have hf (K : Type) [Field K] (f : B →+* K) (i j : Fin (n : ℕ)) :
      f (b₀.repr (coordinatePower B A₀ M (b₀ i) - coordinatePower B A₀ 0 (b₀ i)) j) = 0 := by
    let tf : Tables (n : ℕ) K := tableEquiv f
    let bf := tableBasis tf
    let _ : Module.Finite K (TableAlg tf) := Module.Finite.of_basis bf
    have hr : Module.finrank K (TableAlg tf) = (n : ℕ) := by
      rw [Module.finrank_eq_card_basis bf, Fintype.card_fin]
    have h := (killed_iff_table_powers bf M).mp (field_killed_pow n K (TableAlg tf) hr) i j
    rw [framedTable_tableBasis tf] at h
    change f (b₀.coord j (coordinatePower B A₀ M (b₀ i) - coordinatePower B A₀ 0 (b₀ i))) = 0
    rw [map_sub (b₀.coord j), RingHom.map_sub, sub_eq_zero]
    change f (b₀.repr (coordinatePower B A₀ M (b₀ i)) j) =
      f (b₀.repr (coordinatePower B A₀ 0 (b₀ i)) j)
    rw [convPowers_eq_coordinatePower, convPowers_eq_coordinatePower, ht,
      map_identity_powers, map_identity_powers]
    exact h
  obtain ⟨c, hc⟩ := free_killed_of_field_tests b₀ M hf
  have hnext : IsKilledBy B A₀ (M^(c+1)) := by
    change (toConv (AlgHom.id B A₀))^(M^(c+1)) = 1
    rw [pow_succ, pow_mul, show toConv (AlgHom.id B A₀)^(M^c) = 1 from hc, one_pow]
  have hu := (killed_iff_table_powers b₀ _).mp hnext
  rw [ht] at hu
  let k : ℕ+ := ⟨((n : ℕ)+1)*(c+1), by positivity⟩
  refine ⟨k, ?_⟩
  intro R _ A _ _ _ _ hr
  have hnum : ((n^(k : ℕ) : ℕ+) : ℕ) = M^(c+1) := by
    rw [PNat.pow_coe]
    exact pow_mul _ _ _
  rw [hnum]
  apply killed_projective_of_free (n : ℕ) _ R A hr
  intro S V _ _ _ b
  let tb : Tables (n : ℕ) S := ⟨framedTable b, framedTable_law b⟩
  let f := specialize tb
  have hspec : f ∘ universalTable = framedTable b := funext (specialize_var tb)
  apply (killed_iff_table_powers b _).mpr
  intro i j
  have h := congrArg f (hu i j)
  simpa only [map_identity_powers, hspec] using h

theorem optimal_exponent_sInf_ne_zero (n : ℕ+) :
    sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_universal_power_killing_exponent n
  exact optimal_exponent_sInf_ne_zero_of_exists n ⟨n ^ (k : ℕ), hk⟩

theorem optimal_exponent_prime_dvd_iff (n : ℕ+) (p : ℕ) (hp : p.Prime) :
    p ∣ sInf ((↑) '' {m | IsUniversalKillingExponent.{0, 0} n m} : Set ℕ) ↔ p ∣ (n : ℕ) :=
  optimal_exponent_prime_dvd_iff_of_power n p hp (exists_universal_power_killing_exponent n)

section ReducedBase

open SgaExponent

/-- Over any reduced commutative ring, every finite locally free group scheme of rank `n` is
killed by `n` (SGA 3, Exp. VIIA, Cor. 8.5.2; matches `killed_by_rank.variants.reduced_base`). -/
theorem killed_by_rank_reduced_base (n : ℕ+) (R : Type*) [CommRing R] [IsReduced R]
    (A : Type*) [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]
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
  have hS_red : IsReduced S := by
    refine ⟨fun z ⟨k, hk⟩ => ?_⟩
    rcases k with _ | k
    · simp only [pow_zero] at hk
      rw [← mul_one z, hk, mul_zero]
    · obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.primeCompl z
      have hrk : algebraMap R S (r ^ (k + 1)) = algebraMap R S 0 := by
        rw [map_pow, ← hrs, mul_pow, hk, zero_mul, map_zero]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl S).mp hrk
      simp only [mul_zero] at ht
      have htr : ((t : R) * r) ^ (k + 1) = 0 := by
        rw [mul_pow, pow_succ, mul_assoc, ht, mul_zero]
      have htr0 : (t : R) * r = 0 := IsReduced.eq_zero _ ⟨k + 1, htr⟩
      have hmul : z * algebraMap R S ((s * t : P.primeCompl) : R) = 0 := by
        rw [Submonoid.coe_mul, map_mul, ← mul_assoc, hrs, ← map_mul, mul_comm, htr0, map_zero]
      exact (IsLocalization.map_units S (s * t)).mul_left_eq_zero.mp hmul
  have hrank : Module.finrank S L = (n : ℕ) := congrFun hn (⟨P, inferInstance⟩ : PrimeSpectrum R)
  let b := ((Module.finBasis S L).map e).reindex (finCongr hrank)
  have hB_killed : IsKilledBy S B n := by
    apply (killed_iff_table_powers b (n : ℕ)).mpr
    intro i j
    set diff := convPowers (framedTable b) (fun a c => if a = c then 1 else 0) (n : ℕ) i j -
      convPowers (framedTable b) (fun a c => if a = c then 1 else 0) 0 i j
    apply sub_eq_zero.mp
    have hnil : IsNilpotent diff := by
      apply nilpotent_iff_mem_prime.mpr
      intro Q hQ
      let _ : Q.IsPrime := hQ
      let K := FractionRing (S ⧸ Q)
      let f : S →+* K := (algebraMap (S ⧸ Q) K).comp (Ideal.Quotient.mk Q)
      let tf : Tables (n : ℕ) K := ⟨f ∘ framedTable b, fun l => by
        rw [← map_residual, framedTable_law b l, map_zero]⟩
      let bf := tableBasis tf
      let _ : Module.Finite K (TableAlg tf) := Module.Finite.of_basis bf
      have hrK : Module.finrank K (TableAlg tf) = (n : ℕ) := by
        rw [Module.finrank_eq_card_basis bf, Fintype.card_fin]
      have hK := (killed_iff_table_powers bf (n : ℕ)).mp
        (killed_by_rank_field n K (TableAlg tf) hrK) i j
      rw [framedTable_tableBasis tf] at hK
      have hf0 : f diff = 0 := by
        dsimp [diff]
        rw [map_sub, map_identity_powers, map_identity_powers, sub_eq_zero]
        exact hK
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply IsFractionRing.injective (S ⧸ Q) K
      simpa [f] using hf0
    exact hS_red.eq_zero diff hnil
  have he := DFunLike.congr_fun (congrArg WithConv.ofConv hB_killed) ((1 : S) ⊗ₜ[R] x)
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

end ReducedBase

end FiniteLocallyFreeGroupSchemeExponent
