import Mathlib

/-! Local size and spacing for squarefree supports with a fixed inverse multiplier. -/
namespace PrimeInverseMultiplier

/-- At p the two inverse relations reduce to h T = t p + 1 and
j T = s (p-1) + 1. The support size condition gives T > p. -/
theorem prime_cube {p T h j t s : ℤ} (hp : 1 < p) (hT : p < T)
    (hh : 0 < h) (hj : 0 < j) (hjh : j ≤ h)
    (ht : h*T = t*p+1) (hs : j*T = s*(p-1)+1) :
    p^2*(p-1) < h*j*(p*T) := by
  have htge : h ≤ t := by
    by_contra! hlt
    have := mul_le_mul_of_nonneg_right (show t ≤ h-1 by omega) (by omega : 0 ≤ p)
    have := mul_le_mul_of_nonneg_left (show p+1 ≤ T by omega) hh.le
    nlinarith
  have he : j*(t+1)-h=(p-1)*(h*s-j*t) := by
    linear_combination h*hs - j*ht
  have hpos : 0 < j*(t+1)-h := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega)
      (by omega : 0 ≤ t+1)
    omega
  have hd : p-1 ∣ j*(t+1)-h := ⟨_, he⟩
  have hle := Int.le_of_dvd hpos hd
  have hle' : p-1 ≤ j*t := by linarith
  have hm := mul_le_mul_of_nonneg_left hle' (sq_nonneg p)
  have heq : p^2*(j*t) = h*j*(p*T)-p*j := by
    linear_combination -(p*j)*ht
  nlinarith only [hm, heq, mul_pos (by omega : 0<p) hj]

/-- Every solution in a given multiplier pair occupies a single residue
class modulo p squared and a single class modulo p-1 at every support p. -/
theorem prime_spacing {p h j n m : ℕ}
    (hu : h.Coprime (p^2)) (hv : j.Coprime (p-1))
    (hn : h*n ≡ p [MOD p^2]) (hm : h*m ≡ p [MOD p^2])
    (kn : j*n ≡ 1 [MOD p-1]) (km : j*m ≡ 1 [MOD p-1]) :
    n ≡ m [MOD p^2] ∧ n ≡ m [MOD p-1] := by
  exact ⟨Nat.ModEq.cancel_left_of_coprime hu.symm (hn.trans hm.symm),
    Nat.ModEq.cancel_left_of_coprime hv.symm (kn.trans km.symm)⟩

end PrimeInverseMultiplier
#print axioms PrimeInverseMultiplier.prime_cube
#print axioms PrimeInverseMultiplier.prime_spacing
