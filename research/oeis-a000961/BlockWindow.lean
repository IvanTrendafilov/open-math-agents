import ShiftedWindow

/-! A mixed-modulus criterion allowing a whole block of primes to be omitted. -/
namespace PrimePowerWindow
open Finset

/-- Integer points in the same multiplicative interval are distinguished by a
modulus as soon as the modulus times `r-1` reaches the reference value. -/
theorem window_modulus {A L B N r D : ℤ} (hr : 2 ≤ r) (ha : 0 < A) (hb : 0 < B)
    (ha₁ : (r-1)*N^2 < r*A*B) (ha₂ : A*B < N^2)
    (hl₁ : (r-1)*N^2 < r*L*B) (hl₂ : L*B < N^2)
    (hd : A ≤ (r-1)*D) (he : D ∣ L-A) : L = A := by
  have hr' : 0 < r-1 := by omega
  have hd' : 0 < D := pos_of_mul_pos_right (ha.trans_le hd) hr'.le
  have upper (x y : ℤ) (hx : x*B < N^2) (hy : (r-1)*N^2 < r*y*B) : (r-1)*x < r*y := by
    apply (mul_lt_mul_iff_left₀ hb).mp
    nlinarith only [mul_lt_mul_of_pos_left hx hr', hy]
  have u := upper L A hl₂ ha₁
  have v := upper A L ha₂ hl₁
  obtain ⟨j,hj⟩ := he
  rcases lt_trichotomy j 0 with hj' | hj' | hj'
  · have h : D*j ≤ -D := by nlinarith only [mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hd'.le]
    have h' : (r-1)*(L-A) ≤ (r-1)*(-D) := mul_le_mul_of_nonneg_left (hj.trans_le h) hr'.le
    nlinarith only [v,h',h,hj,hd,hd']
  · simp [hj'] at hj; omega
  · have h : D ≤ D*j := by nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hd'.le]
    have h' := mul_le_mul_of_nonneg_left (h.trans hj.ge) hr'.le
    nlinarith only [h',hd,u]

/-- Let the retained block have product U and totient F, and the omitted block
have totient G. Old rows impose equality modulo U, and a single shifted test
imposes it modulo F. The two real inequalities then recover equality. -/
theorem retained_block {A L B N r U F G : ℕ} (hr : 2 ≤ r) (ha : 0 < A) (hb : 0 < B)
    (ha₁ : (r-1)*N^2 < r*A*B) (ha₂ : A*B < N^2)
    (hl₁ : (r-1)*N^2 < r*L*B) (hl₂ : L*B < N^2)
    (hprod : A=F*G) (hsize : G ≤ (r-1)*U) (hcop : U.Coprime F)
    (hold : L ≡ A [MOD U]) (hshift : F ∣ L) : L=A := by
  have hf : F ∣ A := hprod ▸ dvd_mul_right F G
  have hboth : L ≡ A [MOD U*F] := Nat.modEq_and_modEq_iff_modEq_mul hcop |>.mp
    ⟨hold, (Nat.modEq_zero_iff_dvd.mpr hshift).trans (Nat.modEq_zero_iff_dvd.mpr hf).symm⟩
  have hd : A ≤ (r-1)*(U*F) := by
    rw [hprod]; nlinarith only [Nat.mul_le_mul_left F hsize]
  have he := Nat.modEq_iff_dvd.mp hboth.symm
  zify [show 1 ≤ r by omega] at hr ha hb ha₁ ha₂ hl₁ hl₂ hd ⊢
  exact window_modulus hr ha hb ha₁ ha₂ hl₁ hl₂ hd (by simpa using he)

end PrimePowerWindow
#print axioms PrimePowerWindow.window_modulus
#print axioms PrimePowerWindow.retained_block
