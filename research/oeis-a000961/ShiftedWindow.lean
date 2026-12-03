import Mathlib

/-! An exact test for the squarefree support equation of OEIS A000961.
The auxiliary modulus uses only factors of the shifted primes. -/

namespace PrimePowerWindow
open Finset

def kernel (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def lowerProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p - 1)
def upperProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p + 1)

theorem telescope (S : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hmin : ∀ p ∈ S, r ≤ p) :
    (r-1) * (kernel S)^2 < r * lowerProduct S * upperProduct S := by
  induction S using Finset.induction_on_min generalizing r with
  | empty => simp [kernel, lowerProduct, upperProduct]; omega
  | insert p T hlarge ih =>
    have hp : r ≤ p := hmin p (mem_insert_self ..)
    have hp2 : 2 ≤ p := by omega
    have hpT : p ∉ T := fun h => (hlarge p h).false
    have ht := ih (p+1) (by omega) (fun q hq => hlarge q hq)
    have ht' : p * (kernel T)^2 < (p+1) * lowerProduct T * upperProduct T := by
      simpa using ht
    have hpp : 0 < p-1 := by omega
    have hstep := Nat.mul_lt_mul_of_pos_left ht' hpp
    simp only [kernel, lowerProduct, upperProduct, prod_insert hpT] at *
    have hpr : p*(r-1) ≤ r*(p-1) := by
      zify [show 1≤r by omega, show 1≤p by omega] at *
      nlinarith
    calc
      _ = (p*(r-1)) * (p*(∏ x ∈ T, x)^2) := by ring
      _ ≤ (r*(p-1)) * (p*(∏ x ∈ T, x)^2) := Nat.mul_le_mul_right _ hpr
      _ = r*((p-1)*(p*(∏ x ∈ T, x)^2)) := by ring
      _ < r*((p-1)*((p+1)*(∏ x ∈ T, (x-1))*(∏ x ∈ T, (x+1)))) :=
        Nat.mul_lt_mul_of_pos_left hstep (by omega)
      _ = _ := by ring

theorem product_lt_sq (S : Finset ℕ) (hne : S.Nonempty)
    (hp : ∀ p ∈ S, 2 ≤ p) : lowerProduct S * upperProduct S < (kernel S)^2 := by
  unfold lowerProduct upperProduct kernel
  rw [← prod_mul_distrib, ← prod_pow]
  apply prod_lt_prod_of_nonempty _ _ hne
  · intro p h
    have := hp p h
    exact Nat.mul_pos (by omega) (by omega)
  · intro p h
    have := hp p h
    zify [show 1 ≤ p by omega]
    nlinarith

/-- In the stated interval, a multiple of A/(r-1) can only be A.
Here A is the product of p-1, and B is the product of p+1. -/
theorem shifted_test (S : Finset ℕ) (r : ℕ) (hr : 2 ≤ r) (hrS : r ∈ S)
    (hmin : ∀ p ∈ S, r ≤ p) (L : ℕ) :
    L = lowerProduct S ↔
      lowerProduct (S.erase r) ∣ L ∧
      (r-1) * (kernel S)^2 < r * L * upperProduct S ∧
      L * upperProduct S < (kernel S)^2 := by
  have ha : (r-1)*lowerProduct (S.erase r) = lowerProduct S :=
    mul_prod_erase S (fun p => p-1) hrS
  have low := telescope S r hr hmin
  have high := product_lt_sq S ⟨r, hrS⟩ (fun p h => hr.trans (hmin p h))
  constructor
  · rintro rfl
    exact ⟨⟨r-1, by rw [← ha, mul_comm]⟩, low, high⟩
  · rintro ⟨⟨j, rfl⟩, h1, h2⟩
    rw [← ha] at low high ⊢
    have hsmall : r - 2 < j := by
      by_contra! hj
      have h := Nat.mul_le_mul_right (lowerProduct (S.erase r)*upperProduct S) hj
      have h' := Nat.mul_lt_mul_of_pos_left high (show 0<r-1 by omega)
      zify [show 1≤r by omega, hr] at *
      nlinarith [mul_nonneg (show (0:ℤ) ≤ r by positivity) (sub_nonneg.mpr h)]
    have hbig : j < r := by
      by_contra! hj
      have h := Nat.mul_le_mul_right (lowerProduct (S.erase r)*upperProduct S) hj
      have h' := Nat.mul_lt_mul_of_pos_left h2 (show 0<r-1 by omega)
      zify [show 1≤r by omega] at *
      nlinarith [mul_nonneg (show (0:ℤ) ≤ (r:ℤ)-1 by omega) (sub_nonneg.mpr h)]
    have he : j = r-1 := by omega
    rw [he, mul_comm]

/-- Take the positive representative of -R modulo the product of the
support. For the power-sum criterion R is the sum of its prime cofactors. -/
theorem support_test (S : Finset ℕ) (r : ℕ) (hr : 2 ≤ r) (hrS : r ∈ S)
    (hmin : ∀ p ∈ S, r ≤ p) (R : ℕ) :
    kernel S ∣ lowerProduct S + R ↔
      let L := kernel S - R % kernel S
      lowerProduct (S.erase r) ∣ L ∧
      (r-1) * (kernel S)^2 < r * L * upperProduct S ∧
      L * upperProduct S < (kernel S)^2 := by
  have hpos : 0 < kernel S := prod_pos fun p hp => by have := hmin p hp; omega
  have hlow : 0 < lowerProduct S := prod_pos fun p hp => by
    change 0 < p-1
    have := hmin p hp
    omega
  have hlt : lowerProduct S < kernel S := by
    apply prod_lt_prod_of_nonempty _ _ ⟨r, hrS⟩
    · intro p hp
      change 0 < p-1
      have := hmin p hp
      omega
    · intro p hp
      change p-1 < p
      have := hmin p hp
      omega
  dsimp only
  rw [← shifted_test S r hr hrS hmin, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.mod_eq_of_lt hlt]
  have hrem := Nat.mod_lt R hpos
  let z := lowerProduct S + R % kernel S
  have hz : z < kernel S + kernel S := by dsimp [z]; omega
  by_cases small : z < kernel S
  · rw [show lowerProduct S + R % kernel S = z by rfl, Nat.mod_eq_of_lt small]
    dsimp [z] at *
    omega
  · have hle : kernel S ≤ z := by omega
    rw [show lowerProduct S + R % kernel S = z by rfl, Nat.mod_eq_sub_mod hle,
      Nat.mod_eq_of_lt (by omega : z-kernel S < kernel S)]
    dsimp [z] at *
    omega

end PrimePowerWindow

#print axioms PrimePowerWindow.shifted_test
#print axioms PrimePowerWindow.support_test
