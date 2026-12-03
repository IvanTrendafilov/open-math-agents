import Mathlib

/-! Distinct predecessor primes contribute independently to a second totient. -/
namespace PrattChainTotient
open Finset

theorem pow_card_dvd_totient {a r : ℕ} (T : Finset ℕ) (hT : T ⊆ a.primeFactors)
    (hr : ∀ q ∈ T, r ∣ q - 1) : r ^ T.card ∣ a.totient := by
  have h₁ : (∏ _q ∈ T, r) ∣ ∏ q ∈ T, (q - 1) :=
    prod_dvd_prod_of_dvd _ _ hr
  have h₂ := prod_dvd_prod_of_subset T a.primeFactors (fun q => q - 1) hT
  rw [Nat.totient_eq_div_primeFactors_mul]
  simpa using h₁.trans (h₂.trans (dvd_mul_left _ _))

end PrattChainTotient
#print axioms PrattChainTotient.pow_card_dvd_totient
