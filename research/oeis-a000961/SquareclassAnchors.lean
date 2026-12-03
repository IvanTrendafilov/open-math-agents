import Mathlib

/-! Arithmetic identities for fixed supporting primes in the squareclass argument. -/
namespace SquareclassAnchors
open Finset

/-- An even set of primes sharing a moving squareclass gives a rational
point on a hyperelliptic curve with a fixed twist. -/
theorem even_twist {ι : Type*} (S : Finset ι) (x u v : ι → ℚ) (z t : ℚ)
    (j : ℕ) (hn : S.card = 2*j)
    (h : ∀ i ∈ S, x i-z = u i*t*(v i)^2) :
    ∃ y : ℚ, y^2 = (∏ i ∈ S, u i)*(∏ i ∈ S, (x i-z)) := by
  refine ⟨(∏ i ∈ S, u i)*t^j*(∏ i ∈ S, v i), ?_⟩
  rw [prod_congr rfl h, prod_mul_distrib, prod_mul_distrib, prod_const,
      prod_pow, hn, Nat.mul_comm 2 j, pow_mul]
  ring

/-- Away from its own prime the deletion row gives the prescribed
quadratic character, after discarding a square factor. -/
theorem row_unit {q : ℕ} (p C N g : ZMod q) (hN : N=0)
    (h : p^2*(p-1)*g=C*p-N) (hu : IsUnit p) :
    p*(p-1)*g=C := by
  apply hu.mul_left_cancel
  linear_combination h - hN

end SquareclassAnchors
#print axioms SquareclassAnchors.even_twist
#print axioms SquareclassAnchors.row_unit
