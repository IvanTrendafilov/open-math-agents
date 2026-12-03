import Mathlib

/-! Divisor spacing and the covering property of the divisors of a prime prefix. -/
namespace FullTotientSpacing

theorem divisor_spacing {n m d h j : ℕ} (hdn : d ∣ n) (hdm : d ∣ m)
    (hn : j*n = h*n.totient+1) (hm : j*m = h*m.totient+1)
    (hs : n ≡ m [MOD d^2]) (hc : (d^2).Coprime (h*d.totient)) :
    n ≡ m [MOD d^2*(h*d.totient)] := by
  have row {a : ℕ} (hd : d ∣ a) (ha : j*a = h*a.totient+1) :
      j*a ≡ 1 [MOD h*d.totient] := by
    obtain ⟨b, hb⟩ := Nat.totient_dvd_of_dvd hd
    rw [ha, hb, ← Nat.mul_assoc, Nat.add_comm]
    exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl 1)
  have rn := row hdn hn
  have rm := row hdm hm
  have hj := Nat.coprime_of_mul_modEq_one n rn
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨hs, Nat.ModEq.cancel_left_of_coprime hj.symm (rn.trans rm.symm)⟩

/-- A positive real target up to the product has a divisor within a factor k below it. -/
def Covers (n : ℕ) (k : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → x ≤ n → ∃ d : ℕ, d ∣ n ∧ (d : ℝ) ≤ x ∧ x ≤ k*d

theorem covers_one {k : ℝ} (hk : 1 ≤ k) : Covers 1 k := by
  intro x hx hx'
  refine ⟨1, dvd_rfl, ?_, ?_⟩ <;> norm_num at * <;> linarith

theorem covers_mul {n p : ℕ} {k : ℝ} (h : Covers n k) (hp : 0 < p)
    (hgap : (p : ℝ) ≤ k*n) : Covers (n*p) k := by
  intro x hx hnp
  by_cases hn : x ≤ n
  · obtain ⟨d, hd, hx₁, hx₂⟩ := h x hx hn
    exact ⟨d, dvd_mul_of_dvd_left hd p, hx₁, hx₂⟩
  by_cases hpx : x < p
  · exact ⟨n, dvd_mul_right n p, le_of_not_ge hn, hpx.le.trans hgap⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlo : 1 ≤ x/p := (le_div_iff₀ hp').mpr (by simpa using le_of_not_gt hpx)
  have hhi : x/p ≤ n := (div_le_iff₀ hp').mpr (by simpa using hnp)
  obtain ⟨d, hd, hx₁, hx₂⟩ := h (x/p) hlo hhi
  refine ⟨d*p, Nat.mul_dvd_mul hd (dvd_rfl : p ∣ p), ?_, ?_⟩
  · simpa using (le_div_iff₀ hp').mp hx₁
  · simpa [mul_assoc] using (div_le_iff₀ hp').mp hx₂

end FullTotientSpacing
#print axioms FullTotientSpacing.divisor_spacing
#print axioms FullTotientSpacing.covers_mul
