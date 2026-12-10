module

public import SgaExponent.Obstruction

@[expose] public section

namespace SgaExponent

/-- Input indices precede output indices in each structure tensor. -/
inductive Slot (n : ℕ) where
  | mul (i j k : Fin n)
  | unit (i : Fin n)
  | delta (i j k : Fin n)
  | eps (i : Fin n)
  | antipode (i j : Fin n)
  deriving DecidableEq, Fintype

inductive Law (n : ℕ) where
  | assoc (i j k l : Fin n)
  | comm (i j l : Fin n)
  | unit (i l : Fin n)
  | coassoc (i a b c : Fin n)
  | leftCounit (i j : Fin n)
  | rightCounit (i j : Fin n)
  | deltaMul (i j a b : Fin n)
  | deltaUnit (a b : Fin n)
  | epsMul (i j : Fin n)
  | epsUnit
  | leftAntipode (i j : Fin n)
  | rightAntipode (i j : Fin n)
  deriving DecidableEq, Fintype

open scoped BigOperators

def residual {n : ℕ} {R : Type*} [CommRing R] (t : Slot n → R) : Law n → R
  | .assoc i j k l =>
    (∑ a, t (.mul i j a) * t (.mul a k l)) - ∑ a, t (.mul j k a) * t (.mul i a l)
  | .comm i j l => t (.mul i j l) - t (.mul j i l)
  | .unit i l => (∑ a, t (.unit a) * t (.mul a i l)) - (if i = l then 1 else 0)
  | .coassoc i a b c =>
    (∑ j, t (.delta i j c) * t (.delta j a b)) - ∑ j, t (.delta i a j) * t (.delta j b c)
  | .leftCounit i j => (∑ a, t (.delta i a j) * t (.eps a)) - (if i = j then 1 else 0)
  | .rightCounit i j => (∑ a, t (.delta i j a) * t (.eps a)) - (if i = j then 1 else 0)
  | .deltaMul i j a b =>
    (∑ k, t (.mul i j k) * t (.delta k a b)) -
      ∑ u, ∑ v, ∑ w, ∑ z, t (.delta i u v) * t (.delta j w z) * t (.mul u w a) * t (.mul v z b)
  | .deltaUnit a b => (∑ i, t (.unit i) * t (.delta i a b)) - t (.unit a) * t (.unit b)
  | .epsMul i j => (∑ a, t (.mul i j a) * t (.eps a)) - t (.eps i) * t (.eps j)
  | .epsUnit => (∑ a, t (.unit a) * t (.eps a)) - 1
  | .leftAntipode i j =>
    (∑ a, ∑ b, ∑ c, t (.delta i a b) * t (.antipode a c) * t (.mul c b j)) -
      t (.eps i) * t (.unit j)
  | .rightAntipode i j =>
    (∑ a, ∑ b, ∑ c, t (.delta i a b) * t (.antipode b c) * t (.mul a c j)) -
      t (.eps i) * t (.unit j)

/-- Each law is an integral polynomial, including the two ordered antipode laws. -/
theorem map_residual {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : Slot n → R) (e : Law n) :
    f (residual t e) = residual (f ∘ t) e := by
  cases e <;> simp [residual]

noncomputable section

abbrev PolynomialRing (n : ℕ) := MvPolynomial (Slot n) ℤ

def lawIdeal (n : ℕ) : Ideal (PolynomialRing n) :=
  Ideal.span (Set.range (residual (MvPolynomial.X : Slot n → PolynomialRing n)))

abbrev FramedRing (n : ℕ) := PolynomialRing n ⧸ lawIdeal n

theorem framedRing_finiteType (n : ℕ) : Algebra.FiniteType ℤ (FramedRing n) := by
  infer_instance

def universalTable {n : ℕ} (i : Slot n) : FramedRing n :=
  Ideal.Quotient.mk (lawIdeal n) (MvPolynomial.X i)

theorem universalTable_law {n : ℕ} (e : Law n) : residual (@universalTable n) e = 0 := by
  change residual ((Ideal.Quotient.mk (lawIdeal n)) ∘ MvPolynomial.X) e = 0
  rw [← map_residual, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨e, rfl⟩

end
end SgaExponent
