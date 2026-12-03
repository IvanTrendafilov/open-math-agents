import Mathlib

/-! Integer determinants for rational points in a thin strip and reduced-slope spacing. -/
namespace ThinStrip

/-- Subtracting a common affine function from the ordinate leaves the determinant unchanged. -/
theorem affine_determinant (x₁ x₂ x₃ y₁ y₂ y₃ a c : ℝ) :
    (x₂-x₁)*(y₃-y₁)-(x₃-x₁)*(y₂-y₁) =
    (x₂-x₁)*((y₃+a*x₃-c)-(y₁+a*x₁-c))-
    (x₃-x₁)*((y₂+a*x₂-c)-(y₁+a*x₁-c)) := by ring

/-- Three rational points with common row denominators clear to one integer determinant. -/
theorem clear_determinant {v w z : ℤ} (av aw az sv sw sz : ℤ)
    (hv : (v : ℝ) ≠ 0) (hw : (w : ℝ) ≠ 0) (hz : (z : ℝ) ≠ 0) :
    ((aw/w : ℝ)-av/v)*((sz/z : ℝ)-sv/v)-
      ((az/z : ℝ)-av/v)*((sw/w : ℝ)-sv/v) =
    ((v*(aw*sz-az*sw) - w*(av*sz-az*sv) + z*(av*sw-aw*sv) : ℤ) : ℝ)/
      ((v*w*z : ℤ) : ℝ) := by
  push_cast
  field_simp
  ring

/-- On one rational line, the difference of the excess numerators is a multiple
of the difference of the reduced coefficients. -/
theorem excess_spacing {b d dr da : ℤ} (h : IsCoprime b d) (hd : d ≠ 0)
    (he : d*dr + b*da = 0) : d-b ∣ dr+da := by
  have hb : d ∣ b*da := ⟨-dr, by linarith⟩
  obtain ⟨t, ht⟩ := h.symm.dvd_of_dvd_mul_left hb
  have heq : dr = -b*t := by
    apply mul_left_cancel₀ hd
    rw [ht] at he
    linear_combination he
  exact ⟨t, by rw [heq,ht]; ring⟩

end ThinStrip
#print axioms ThinStrip.clear_determinant
#print axioms ThinStrip.excess_spacing
