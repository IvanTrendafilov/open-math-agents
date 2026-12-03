import Mathlib

/-! Prime completion of an integer gap to any precision at all core primes. -/
namespace PrecisionExtension

theorem prime_gap_approximation {n g c : ℕ} (e lower : ℕ) (hn : 0 < n)
    (hg : g.Coprime n) (hc : c.Coprime n) (hcpos : 0 < c) :
    ∃ q > max lower c, q.Prime ∧ q*g ≡ c [MOD n^(e+1)] ∧ ¬q ∣ c := by
  let m := n^(e+1)
  have hm : 0 < m := pow_pos hn _
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime g (hg.pow_right (e+1))
  let v := ZMod.unitOfCoprime c (hc.pow_right (e+1))
  let a := ((v*u⁻¹ : (ZMod m)ˣ) : ZMod m).val
  have ha : a.Coprime m := ZMod.val_coe_unit_coprime _
  obtain ⟨q,hq,hprime,hqa⟩ := Nat.forall_exists_prime_gt_and_modEq (max lower c) hm.ne' ha
  have hx : a*g ≡ c [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    change (↑(v*u⁻¹) : ZMod m) * ↑u = ↑v
    rw [← Units.val_mul]; simp
  refine ⟨q,hq,hprime,((hqa.mul_right _).trans hx),?_⟩
  exact fun h => (Nat.le_of_dvd hcpos h).not_gt ((le_max_right lower c).trans_lt hq)

end PrecisionExtension
#print axioms PrecisionExtension.prime_gap_approximation
