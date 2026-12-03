import Mathlib

/-! Common prime-power rows and the first two moments of the cototient ratio. -/
namespace PrimeLiftSpacing

/-- Two completions passing the same local tests have separated totient ratios. -/
theorem crossed_rows {t a v w av aw modulus : ℤ} (hc : IsCoprime modulus t)
    (hv : modulus ∣ t*v-a*av) (hw : modulus ∣ t*w-a*aw) :
    modulus ∣ v*aw-w*av := by
  apply hc.dvd_of_dvd_mul_left
  rw [show t*(v*aw-w*av) = (t*v-a*av)*aw-(t*w-a*aw)*av by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hw _)

/-- For N=pT and A=(p-1)phi(T), clearing the row at p in the second moment
leaves exactly this numerator before subtracting the other reciprocal squares. -/
theorem second_numerator (p t a : ℤ) :
    (p*t-(p-1)*a)^2-t^2 = (p-1)*(t-a)*(2*t+(p-1)*(t-a)) := by ring

/-- Adding an odd prime while the previous cototient ratio is at most 1/2
strictly increases the second moment difference. -/
theorem second_increases {c x : ℝ} (hc : 0<c) (hhalf : c≤1/2)
    (hx : 0<x) (hthird : x≤1/3) :
    c^2+x^2 < (c+(1-c)*x)^2 := by
  have hc' : 0 < 2*(1-c)-(2-c)*x := by
    nlinarith only [hhalf,hthird,mul_pos hc hx]
  nlinarith only [mul_pos (mul_pos hc hx) hc']

end PrimeLiftSpacing
#print axioms PrimeLiftSpacing.crossed_rows
#print axioms PrimeLiftSpacing.second_numerator
#print axioms PrimeLiftSpacing.second_increases
