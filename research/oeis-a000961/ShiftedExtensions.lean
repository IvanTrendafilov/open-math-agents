import PrimePowerResidues

/-! Dirichlet's theorem supplies primes meeting both the old power-sum
rows and a separately prescribed shifted-modulus test. -/

namespace PrimeShiftedExtensions
open Finset OrdowskiResta.RadicalResidue OrdowskiResta.PrimeExtensions

private theorem unit_residue (m a b : ℕ) (hm : 0 < m)
    (ha : a.Coprime m) (hb : b.Coprime m) :
    ∃ c : ℕ, c.Coprime m ∧ c*a ≡ b [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let x := ZMod.unitOfCoprime a ha
  let y := ZMod.unitOfCoprime b hb
  let z := y*x⁻¹
  refine ⟨(z : ZMod m).val, ZMod.val_coe_unit_coprime z, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
  change (↑(y*x⁻¹) : ZMod m) * ↑x = ↑y
  rw [← Units.val_mul]; simp

theorem dual_extension (n M K lower : ℕ) (hn : 1 < n) (hM : 0 < M)
    (hnM : n.Coprime M) (hA : n.totient.Coprime n) (hB : (testSum n).Coprime n)
    (hKR : complementarySum n ≤ K*n)
    (hE : (K*n-complementarySum n).Coprime M) :
    ∃ q > max lower n, q.Prime ∧ (powerSum (q*n) ≡ (q*n).totient [MOD n]) ∧
      ¬ (powerSum (q*n) ≡ (q*n).totient [MOD q]) ∧
      K*(q*n) ≡ complementarySum (q*n) [MOD M] := by
  have hn0 : 0 < n := by omega
  obtain ⟨a,ha,hae⟩ := unit_residue n (testSum n) n.totient hn0 hB hA
  obtain ⟨b,hb,hbe⟩ := unit_residue M (K*n-complementarySum n) n hM hE hnM
  let c := Nat.chineseRemainder hnM a b
  have hc : (c : ℕ).Coprime (n*M) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨by simpa only [Nat.Coprime, c.property.1.gcd_eq] using ha,
           by simpa only [Nat.Coprime, c.property.2.gcd_eq] using hb⟩
  obtain ⟨q,hq,hprime,hqc⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max lower n) (Nat.mul_pos hn0 hM).ne' hc
  obtain ⟨hqn,hqM⟩ := Nat.modEq_and_modEq_iff_modEq_mul hnM |>.mpr hqc
  have hqa := ((hqn.trans c.property.1).mul_right _).trans hae
  have hqb := ((hqM.trans c.property.2).mul_right _).trans hbe
  have hgt := (le_max_right lower n).trans_lt hq
  have hcop := hprime.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hn0 h).not_gt hgt)
  have hprod := Nat.mul_pos hprime.pos hn0
  have hC := Nat.totient_lt n hn
  have hAdd := hqa.add_right (n-n.totient)
  rw [Nat.add_sub_of_le hC.le] at hAdd
  refine ⟨q,hq,hprime,?_,?_,?_⟩
  · rw [local_test hprod (dvd_mul_left _ _), insert_testSum n q hn0 hprime hcop]
    exact (hAdd.dvd_iff dvd_rfl).mpr dvd_rfl
  · rw [local_test hprod (dvd_mul_right _ _), insert_testSum n q hn0 hprime hcop,
      Nat.dvd_add_right (dvd_mul_right q (testSum n))]
    intro hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hC) hd
    omega
  · have hnot : q ∉ n.primeFactors := fun h =>
      (hprime.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
    have hcs : complementarySum (q*n) = n + q*complementarySum n := by
      unfold complementarySum
      rw [Nat.primeFactors_mul hprime.ne_zero hn0.ne', hprime.primeFactors, singleton_union,
        sum_insert hnot, Nat.mul_div_cancel_left _ hprime.pos, mul_sum]
      congr 1
      exact sum_congr rfl fun p hp => Nat.mul_div_assoc q (Nat.dvd_of_mem_primeFactors hp)
    rw [hcs]
    have he := hqb.add_right (q*complementarySum n)
    rw [← Nat.mul_add, Nat.sub_add_cancel hKR] at he
    simpa only [Nat.mul_left_comm q K n] using he

end PrimeShiftedExtensions

#print axioms PrimeShiftedExtensions.dual_extension
