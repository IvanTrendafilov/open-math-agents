import Mathlib

/-! Prime divisors of integer quotients after deleting one prime. -/
namespace PrimeDeletionExternal

/-- If a divisor of a deletion quotient occurs in the original modulus or its
totient, its prime must occur in the deleted prime or its predecessor. -/
theorem local_or_external {p t a g l : ℕ} (hl : l.Prime) (hta : t.Coprime a)
    (he : p*g+a=t) (hg : l ∣ g) (hlocal : l ∣ (p*t)*((p-1)*a)) :
    l ∣ p*(p-1) := by
  have hpg : l ∣ p*g := dvd_mul_of_dvd_right hg _
  have hnotA : ¬ l ∣ a := by
    intro ha
    have ht : l ∣ t := he ▸ dvd_add hpg ha
    exact (Nat.not_coprime_of_dvd_of_dvd hl.one_lt ht ha) hta
  have hnotT : ¬ l ∣ t := by
    intro ht
    apply hnotA
    exact (Nat.dvd_add_right hpg).mp (he ▸ ht)
  rcases hl.dvd_mul.mp hlocal with hN | hA
  · rcases hl.dvd_mul.mp hN with hp | ht
    · exact dvd_mul_of_dvd_left hp _
    · exact (hnotT ht).elim
  · rcases hl.dvd_mul.mp hA with hd | ha
    · exact dvd_mul_of_dvd_right hd _
    · exact (hnotA ha).elim

/-- The determinant identity transfers a common factor of two deletion
quotients to the distance between their indices. -/
theorem gcd_dvd_distance {C N p q gp gq : ℤ} (hcop : IsCoprime C N)
    (hp : (p-1)*p^2*gp = C*p-N) (hq : (q-1)*q^2*gq = C*q-N)
    {d : ℤ} (hdp : d ∣ gp) (hdq : d ∣ gq) : d ∣ q-p := by
  have hp' : d ∣ C*p-N := hp ▸ dvd_mul_of_dvd_right hdp _
  have hq' : d ∣ C*q-N := hq ▸ dvd_mul_of_dvd_right hdq _
  have hdelta : d ∣ C*(q-p) := by
    rw [show C*(q-p) = (C*q-N)-(C*p-N) by ring]
    exact dvd_sub hq' hp'
  obtain ⟨u,v,huv⟩ := hcop
  have hn : d ∣ N*(q-p) := by
    rw [show N*(q-p) = p*(C*(q-p))-(C*p-N)*(q-p) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdelta p) (dvd_mul_of_dvd_left hp' (q-p))
  calc
    d ∣ u*(C*(q-p))+v*(N*(q-p)) :=
      dvd_add (dvd_mul_of_dvd_right hdelta u) (dvd_mul_of_dvd_right hn v)
    _ = q-p := by linear_combination (q-p)*huv

end PrimeDeletionExternal

#print axioms PrimeDeletionExternal.local_or_external
#print axioms PrimeDeletionExternal.gcd_dvd_distance
