module

public import SgaExponent.LogBound

@[expose] public section

/-
Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0
-/

namespace FiniteLocallyFreeGroupSchemeExponent
namespace Orbit

open Finset
noncomputable section
variable {R : Type} [CommRing R] {n p : ℕ} {x : R} {c t : ℕ → R}

/-- Newton induction away from p, with a single denominator prime to p. -/
lemma off_axis (hp : p.Prime) (h : Law n x c t)
    (ht : ∀ i, 0 < i → i < n → ¬ p ∣ i → t i * (x-1) = 0)
    (k : ℕ) (hk : k ≤ n) :
    ∃ a : ℕ, Nat.Coprime p a ∧
      ∀ i, i < k → ¬ p ∣ i → (a:R) * c i * (x-1) = 0 := by
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha, he⟩ := ih (by omega)
    by_cases hd : p ∣ k
    · refine ⟨a, ha, fun i hi hu => he i ?_ hu⟩
      have : i ≠ k := by rintro rfl; contradiction
      omega
    refine ⟨a*k, ha.mul_right (hp.coprime_iff_not_dvd.mpr hd), ?_⟩
    intro i hi hu
    rw [Nat.cast_mul]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with hie|hil
    · subst k
      have e := congrArg (fun z => z * ((a:R)*(x-1))) (h.newton (show i < n by omega))
      simp only [add_mul, sum_mul] at e
      rw [sum_eq_zero (by
        intro j hj
        have hj' := mem_range.mp hj
        by_cases hjp : p ∣ j+1
        · have hb : ¬ p ∣ i-(j+1) := by
            intro hb
            have hsum := dvd_add hb hjp
            rw [Nat.sub_add_cancel (show j+1 ≤ i by omega)] at hsum
            exact hu hsum
          linear_combination t (j+1) * he (i-(j+1)) (by omega) hb
        · linear_combination (a:R) * c (i-(j+1)) * ht (j+1) (by omega) (by omega) hjp),
        add_zero] at e
      linear_combination e
    · linear_combination (k:R) * he i hil hu

lemma prime_factor (hp : p.Prime) {r i : ℕ} (h : Law (p^r) x c t)
    (hi : ¬ p ∣ i) : x^i-1 ∣ x-1 :=
  small_factor h ((hp.coprime_iff_not_dvd.mpr hi).symm.pow_right r)

lemma power_factor (hp : p.Prime) {r i : ℕ} (h : Law (p^r) x c t)
    (hi : 0 < i) (hi' : i ≤ p^r) : x^i-1 ∣ x^(p^r)-1 := by
  apply gcd_factor h
  intro k
  have hd := Nat.gcd_dvd_right i ((p^r)^k)
  rw [← pow_mul] at hd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hle := Nat.le_of_dvd hi (Nat.gcd_dvd_left i ((p^r)^k))
  rw [← pow_mul, hj] at hle ⊢
  exact pow_dvd_pow p ((pow_le_pow_iff_right₀ hp.one_lt).mp (hle.trans hi'))

lemma mult_index {m i : ℕ} (hp : 0 < p) (hi : 0 < i) (hl : i < p*m) (hd : p ∣ i) :
    ∃ j, 0 < j ∧ j < m ∧ i = p*j := by
  obtain ⟨j, rfl⟩ := hd
  exact ⟨j, Nat.pos_of_ne_zero (by rintro rfl; simp at hi), (Nat.mul_lt_mul_left hp).mp hl, rfl⟩

/-- Only indices p, 2p, ... below the rank survive the first elimination. -/
lemma power_nil (hp : p.Prime) {r : ℕ} (h : Law (p^(r+1)) x c t) :
    (x^(p^(r+1))-1)^(p^r) = 0 := by
  let n := p^(r+1)
  let H := x^n-1
  have hn : n = p*p^r := pow_succ' _ _
  have hn' : 0 < p^r := pow_pos hp.pos _
  have hd (i : ℕ) := power_factor hp h (i := i)
  have e : (n:R)*H = 0 := h.ann H hd
  obtain ⟨a, ha, hu⟩ := off_axis hp h (fun i _ _ hi =>
    cancel_factor (h.support i) (prime_factor hp h hi)) n le_rfl
  let s := (range (p^r-1)).image (fun j => p*(j+1))
  have hs : s ⊆ Ico 1 n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have := mem_range.mp hj
    rw [mem_Ico, hn]
    exact ⟨Nat.mul_pos hp.pos (by omega), (Nat.mul_lt_mul_left hp.pos).mpr (by omega)⟩
  have elim := h.eliminate H (a:R) s hs (fun i hi =>
    hd i (mem_Ico.mp (hs hi)).1 (mem_Ico.mp (hs hi)).2.le) (by
      intro i hi hil his
      apply translate
      apply hu i hil
      intro hpi
      obtain ⟨j, hj, hj', rfl⟩ := mult_index hp.pos hi (show i < p*p^r by rw [← hn]; exact hil) hpi
      exact his (mem_image.mpr ⟨j-1, mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hj]⟩))
  have hc : s.card ≤ p^r-1 := le_trans card_image_le (le_of_eq (card_range _))
  have he : H^(s.card+1) = 0 := by
    apply drop_coprime (a := n) (b := a) _ _ (ha.pow_left (r+1))
    · rw [pow_succ', ← mul_assoc, e, zero_mul]
    · rw [pow_succ', ← mul_assoc]
      exact elim
  obtain ⟨u, hu'⟩ := Nat.exists_eq_add_of_le (show s.card+1 ≤ p^r by omega)
  change H^(p^r) = 0
  rw [hu', pow_add, he, zero_mul]

/-- At rank p², every interior trace is supported on the p-th roots. -/
lemma square_ann (hp : p.Prime) (h : Law (p^2) x c t) :
    (p:R)*(x^(p^2)-1) = 0 := by
  let H := x^(p^2)-1
  let b := (p-1).factorial
  have hb : Nat.Coprime p b := hp.coprime_factorial_of_lt (by have := hp.pos; omega)
  have ht (i : ℕ) (_ : 0 < i) (_ : i < p^2) (hi : ¬ p ∣ i) : t i*(x-1) = 0 :=
    cancel_factor (h.support i) (prime_factor hp h hi)
  obtain ⟨a, ha, hu⟩ := off_axis hp h ht (p^2) le_rfl
  have ht' (i : ℕ) (hi : 0 < i) (hil : i < p^2) : t i*(x^p-1) = 0 := by
    by_cases hd : p ∣ i
    · obtain ⟨j, hj, hj', rfl⟩ := mult_index hp.pos hi (show i < p*p by simpa only [sq] using hil) hd
      exact cancel_factor (h.support _) (scaled_factor h p j
        ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hj')).symm.pow_right 2))
    · exact cancel_factor (ht i hi hil hd) (by simpa using factor (x := x) (one_dvd p))
  have elim := h.eliminate H ((↑(a*b):R)*p) ∅ (by simp) (by simp) (by
    intro i hi hil _
    rw [Nat.cast_mul]
    by_cases hd : p ∣ i
    · apply transfer (d := p) (by rw [sq]; exact dvd_mul_right ..) hd
      have he := congrArg (fun z => z*(x^p-1)) (h.newton hil)
      simp only [add_mul, sum_mul, mul_assoc] at he
      rw [sum_eq_zero (by
        intro j hj
        have := mem_range.mp hj
        rw [mul_left_comm, ht' (j+1) (by omega) (by omega), mul_zero]), add_zero] at he
      obtain ⟨j, hj, hj', rfl⟩ := mult_index hp.pos hi (show i < p*p by simpa only [sq] using hil) hd
      obtain ⟨q, hq⟩ := Nat.dvd_factorial hj (show j ≤ p-1 by omega)
      unfold b
      rw [hq, Nat.cast_mul]
      rw [Nat.cast_mul] at he
      linear_combination (a:R) * (q:R) * he
    · apply translate
      linear_combination (b:R) * (p:R) * hu i hil hd)
  simp only [card_empty, pow_zero, mul_one] at elim
  have e := h.ann H (fun _ => power_factor hp h)
  apply drop_coprime (a := p) (b := a*b) _ _ (ha.mul_right hb)
  · rw [Nat.cast_pow, sq (p:R), mul_assoc] at e
    exact e
  · rw [← mul_assoc]
    exact elim

lemma binom_step (hp : p.Prime) (z : R) :
    (p:R)*z ∣ (1+z)^p-1-z^p := by
  rw [add_comm, add_pow, sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [add_sub_right_comm, add_sub_cancel_right]
  have h0 : (0:ℕ) ∈ range p := mem_range.mpr hp.pos
  rw [← sum_erase_add _ _ h0]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨hne, hil⟩ := mem_erase.mp hi
  rw [mul_comm (z^i)]
  apply mul_dvd_mul _ (dvd_pow_self z hne)
  obtain ⟨u, hu⟩ := hp.dvd_choose_self hne (mem_range.mp hil)
  rw [hu, Nat.cast_mul]
  exact dvd_mul_right ..

theorem prime_square_criterion (hp : p.Prime) : Criterion (p^2) (p^3) := by
  intro S _ y c t h
  have e := binom_step hp (y^(p^2)-1)
  have he : (y^(p^2)-1)^p = 0 := by simpa only [pow_one] using power_nil hp (r := 1) h
  rw [square_ann hp h, zero_dvd_iff, he, sub_zero, show 1+(y^(p^2)-1) = y^(p^2) by ring] at e
  rw [show p^3 = p^2*p from pow_succ _ _, pow_mul]
  exact sub_eq_zero.mp e

/-- Frobenius iteration modulo p times the defect. -/
lemma iter_binom (hp : p.Prime) (z : R) (k : ℕ) :
    (p:R)*z ∣ (1+z)^(p^k)-1-z^(p^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let u := (1+z)^(p^k)-1
    have d : z ∣ u := by
      simpa using factor (x := 1+z) (one_dvd (p^k))
    have e := dvd_trans (mul_dvd_mul (dvd_refl (p:R)) d) (binom_step hp u)
    have f : (p:R)*z ∣ u^p-(z^(p^k))^p :=
      dvd_trans ih (sub_dvd_pow_sub_pow u (z^(p^k)) p)
    rw [pow_succ p k, pow_mul (1+z), pow_mul z, ← show 1+u = (1+z)^(p^k) by unfold u; ring]
    convert dvd_add e f using 1
    ring

lemma lift_binom (z : R) (a : R) (d : (p:R)*a ∣ z) (k : ℕ) :
    (p:R)^(k+1)*a ∣ (1+z)^(p^k)-1 := by
  induction k with
  | zero => simpa using d
  | succ k ih =>
    let u := (1+z)^(p^k)-1
    have dp : (p:R) ∣ u := dvd_trans (dvd_mul_of_dvd_left
      (dvd_pow_self _ (Nat.succ_ne_zero k)) a) ih
    have e := remainder u p
    have e' : (p:R)*u ∣ (1+u)^p-1 := by
      have et := dvd_trans (mul_dvd_mul dp (dvd_refl u)) (show u*u ∣ (1+u)^p-1-(p:R)*u by rw [← sq]; exact e)
      simpa only [sub_add_cancel] using dvd_add et (dvd_refl ((p:R)*u))
    rw [pow_succ' (p:R) (k+1), mul_assoc, pow_succ p k, pow_mul,
      ← show 1+u = (1+z)^(p^k) by unfold u; ring]
    exact dvd_trans (mul_dvd_mul (dvd_refl _) ih) e'

/-- The rank is p^(r+1), with r allowed to be zero. -/
theorem prime_power_criterion (hp : p.Prime) (r : ℕ) :
    Criterion (p^(r+1)) (p^(3*r+1)) := by
  intro S _ y c t h
  let H := y^(p^(r+1))-1
  have e := iter_binom hp H r
  have he : H^(p^r) = 0 := power_nil hp h
  rw [he, sub_zero, show 1+H = y^(p^(r+1)) by unfold H; ring] at e
  have f := lift_binom _ _ e r
  have ha := h.ann H (fun _ => power_factor hp h)
  rw [Nat.cast_pow] at ha
  rw [ha, zero_dvd_iff, show 1+((y^(p^(r+1)))^(p^r)-1) = (y^(p^(r+1)))^(p^r) by ring] at f
  rw [show 3*r+1 = r+1+r+r by omega, pow_add, pow_add p (r+1), pow_mul y, pow_mul y]
  exact sub_eq_zero.mp f

end
end Orbit
end FiniteLocallyFreeGroupSchemeExponent
