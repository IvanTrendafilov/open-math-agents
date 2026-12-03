import Mathlib

/-! Simultaneous local tests for two fresh primes with bounded size ratio.
For a squarefree core n, take A=phi(n), C=n-A, R=sum(n/p), B=A+R.
The numerator for the extension by x,q is x*q*B+C*(x+q)+A. -/
namespace PrimeCompletionSlope

/-- After the row at x, the old rows reduce to q*B=A-k modulo n.
This identity is over the integers and does not require prime inputs. -/
theorem old_rows {n A C B x q k : ℤ} (h : n=A+C) (hx : IsCoprime x n)
    (hk : k*x=C*q+A) :
    n ∣ x*q*B+C*(x+q)+A ↔ n ∣ q*B+k-A := by
  have he : x*q*B+C*(x+q)+A = x*(q*B+k-A)+x*n := by
    linear_combination -hk - x*h
  rw [he, dvd_add_left (dvd_mul_left n x)]
  exact ⟨hx.symm.dvd_of_dvd_mul_left, fun e => dvd_mul_of_dvd_right e _⟩

/-- At the last prime, the original multiplicative discrepancy is the
fixed rational number (A-k)/n. Clearing the row at x gives an exact identity. -/
theorem discrepancy {A C x q k : ℤ} (hk : k*x=C*q+A) :
    A*(x-1)-(A-k)*x=C*q := by linarith

/-- The outstanding row is equivalent to q dividing the fixed integer C+k. -/
theorem last_row {A C x q k : ℤ} (hk : k*x=C*q+A)
    (ha : IsCoprime A q) (hkq : IsCoprime k q) :
    q ∣ C*x+A ↔ q ∣ C+k := by
  have he : k*(C*x+A)=C^2*q + A*(C+k) := by linear_combination C*hk
  have hh : q ∣ k*(C*x+A) ↔ q ∣ A*(C+k) := by
    rw [he, dvd_add_right (dvd_mul_left q (C^2))]
  exact ⟨fun h => ha.symm.dvd_of_dvd_mul_left (hh.mp (dvd_mul_of_dvd_right h k)),
    fun h => hkq.symm.dvd_of_dvd_mul_left (hh.mpr (dvd_mul_of_dvd_right h A))⟩

/-- For q>x and q<=Cx+A, all x>A(C+1) give a slope strictly
above C and at most C squared. Thus one fixed core has finitely many slopes. -/
theorem bounded_slope {A C x q k : ℤ} (ha : 0<A) (hc : 0<C) (hlarge : A*(C+1)<x)
    (hlt : x<q) (hcap : q≤C*x+A) (hk : k*x=C*q+A) :
    C<k ∧ k≤C^2 := by
  have hx : 0<x := by nlinarith [mul_pos ha (show 0<C+1 by omega)]
  constructor
  · apply (mul_lt_mul_iff_left₀ hx).mp
    nlinarith only [hk,ha,mul_lt_mul_of_pos_left hlt hc]
  · by_contra! h
    have hl := mul_le_mul_of_nonneg_right (show C^2+1 ≤ k by omega) hx.le
    nlinarith only [hl,hk,mul_le_mul_of_nonneg_left hcap hc.le,hlarge]

/-- If the entire shifted factor x-1 passes as well, it divides a number
fixed by the core, the integer quotient K and the slope. Here E=Kn-R. -/
theorem shifted_row {A C n E x q k : ℤ} (hk : k*x=C*q+A)
    (hs : x-1 ∣ x*q*E-n*(x+q)) :
    x-1 ∣ (n-E)*(k-A)+C*n := by
  have h1 : x-1 ∣ q*(E-n)-n := by
    have he : x*q*E-n*(x+q)=(x-1)*(q*E-n)+(q*(E-n)-n) := by ring
    rwa [he,dvd_add_right (dvd_mul_right (x-1) (q*E-n))] at hs
  have he : (n-E)*(k-A)+C*n = -C*(q*(E-n)-n) + (x-1)*(k*(E-n)) := by
    linear_combination (n-E)*hk
  rw [he]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_right _ _)

end PrimeCompletionSlope
#print axioms PrimeCompletionSlope.old_rows
#print axioms PrimeCompletionSlope.discrepancy
#print axioms PrimeCompletionSlope.last_row
#print axioms PrimeCompletionSlope.bounded_slope
#print axioms PrimeCompletionSlope.shifted_row
