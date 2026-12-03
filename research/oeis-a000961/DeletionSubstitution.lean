import Mathlib

/-! Local restrictions on prime divisors of deletion quotients. -/
namespace PrimeDeletionSubstitution
open Finset

/-- When all supporting primes are -1 modulo 3 and their number is even,
the deletion congruence forces the quotient to be nonzero modulo 3. -/
theorem three_not_dvd {S : Finset ℕ} {p g : ℕ}
    (hres : ∀ q ∈ S, (q : ZMod 3) = -1) (hodd : Odd (S.erase p).card)
    (he : (p : ZMod 3)*g +
        ∏ q ∈ S.erase p, ((q : ZMod 3)-1) = ∏ q ∈ S.erase p, (q : ZMod 3)) :
    ¬ 3 ∣ g := by
  intro hd
  have hz : (g : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
  have ha : (∏ q ∈ S.erase p, ((q : ZMod 3)-1)) = 1 := by
    apply prod_eq_one
    intro q hq
    rw [hres q (mem_of_mem_erase hq)]
    decide
  have ht : (∏ q ∈ S.erase p, (q : ZMod 3)) = (-1 : ZMod 3)^(S.erase p).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro q hq
    exact hres q (mem_of_mem_erase hq)
  rw [hz,mul_zero,zero_add,ha,ht,hodd.neg_one_pow] at he
  exact (by decide : (1 : ZMod 3) ≠ -1) he

/-- With the common core fixed, preserving its rows is impossible when the
whole proposed substitute is a divisor of the associated deletion quotient. -/
theorem no_divisor_substitution {p v b g t a : ℕ} (hp : 0 < p) (hg : 0 < g)
    (ha : 0 < a) (hb : b ≤ v) (hd : v ∣ g) (hrow : p*g+a=t) (hnew : ¬ p ∣ v) :
    ¬ ((p-1)*v ≡ p*b [MOD t]) := by
  intro he
  have hva := Nat.le_of_dvd hg hd
  have hpt : p*v < t := by nlinarith only [Nat.mul_le_mul_left p hva, hrow,ha]
  have hleft := (Nat.mul_le_mul_right v (Nat.sub_le p 1)).trans_lt hpt
  have hright := (Nat.mul_le_mul_left p hb).trans_lt hpt
  have heq : (p-1)*v=p*b := by
    change ((p-1)*v)%t=(p*b)%t at he
    simpa [Nat.mod_eq_of_lt hleft,Nat.mod_eq_of_lt hright] using he
  apply hnew
  have hel : (p-1)*v+v=p*v := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  exact (Nat.dvd_add_right (show p ∣ (p-1)*v from heq ▸ dvd_mul_right ..)).mp
    (hel ▸ dvd_mul_right ..)

end PrimeDeletionSubstitution
#print axioms PrimeDeletionSubstitution.three_not_dvd
#print axioms PrimeDeletionSubstitution.no_divisor_substitution
