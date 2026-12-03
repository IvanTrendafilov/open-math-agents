import PrimePowerResidues
import ShiftedWindow

/-! Applies the shifted-product test to the original power sum. The import
`PrimePowerResidues` is the published A000961 checkpoint at git db0c95f. -/

namespace PrimePowerWindow
open Finset OrdowskiResta.RadicalResidue OrdowskiResta.PrimeExtensions

theorem power_sum_window (m r : ℕ) (hm : 0 < m) (hr : r ∈ m.primeFactors)
    (hmin : ∀ p ∈ m.primeFactors, r ≤ p) :
    (powerSum m ≡ m.totient [MOD m]) ↔
      let S := m.primeFactors
      let N := kernel S
      let L := N - (complementarySum N) % N
      lowerProduct (S.erase r) ∣ L ∧
      (r-1) * N^2 < r * L * upperProduct S ∧ L * upperProduct S < N^2 := by
  let S := m.primeFactors
  let N := kernel S
  have hN : 0 < N := prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hS : N.primeFactors = S := Nat.primeFactors_prod_primeFactors m
  have hphi : N.totient = lowerProduct S := by
    rw [Nat.totient_eq_div_primeFactors_mul, hS]
    change (N / N) * lowerProduct S = lowerProduct S
    rw [Nat.div_self hN, one_mul]
  rw [same_support_iff m N hm hN hS.symm, local_test hN (dvd_refl N)]
  change N ∣ N.totient + complementarySum N ↔ _
  rw [hphi]
  exact support_test S r (Nat.prime_of_mem_primeFactors hr).two_le hr hmin _

end PrimePowerWindow

#print axioms PrimePowerWindow.power_sum_window
