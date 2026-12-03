import Mathlib

/-! A multiplicative relation with disjoint nonnegative exponents forces
one value to divide the product of the other values. -/
namespace PrimeDeletionRank
open Finset

theorem gcd_product_divides {ι : Type*} (S : Finset ι) (v : ι → ℕ) (n : ℕ) :
    Nat.gcd n (∏ j ∈ S, v j) ∣ ∏ j ∈ S, Nat.gcd n (v j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj, prod_insert hj]
    exact (gcd_mul_dvd_mul_gcd n (v j) (∏ i ∈ S, v i)).trans
      (mul_dvd_mul dvd_rfl ih)

theorem power_relation_forces_divisor {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v a b : ι → ℕ) {i : ι} (hi : i ∈ S) (hpos : 0 < a i)
    (hzero : b i = 0) (hmax : ∀ j ∈ S, b j ≤ a i)
    (he : ∏ j ∈ S, (v j)^(a j) = ∏ j ∈ S, (v j)^(b j)) :
    v i ∣ ∏ j ∈ S.erase i, v j := by
  apply (Nat.pow_dvd_pow_iff hpos.ne').mp
  have hd : (v i)^(a i) ∣ ∏ j ∈ S, (v j)^(b j) := he ▸ dvd_prod_of_mem _ hi
  rw [← mul_prod_erase S (fun j => (v j)^(b j)) hi, hzero, pow_zero, one_mul] at hd
  rw [← prod_pow]
  exact hd.trans (prod_dvd_prod_of_dvd _ _ fun j hj =>
    Nat.pow_dvd_pow _ (hmax j (mem_of_mem_erase hj)))

/-- Bounds on pairwise greatest common divisors supply a direct independence
criterion, with no bound on the exponents in the putative relation. -/
theorem no_disjoint_relation {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (v : ι → ℕ) (hv : ∀ i ∈ S, 0 < v i)
    (hsize : ∀ i ∈ S, (∏ j ∈ S.erase i, Nat.gcd (v i) (v j)) < v i)
    (a b : ι → ℕ) (hdis : ∀ i ∈ S, a i = 0 ∨ b i = 0)
    (hpos : ∃ i ∈ S, 0 < max (a i) (b i)) :
    (∏ j ∈ S, (v j)^(a j)) ≠ ∏ j ∈ S, (v j)^(b j) := by
  intro he
  obtain ⟨j,hj,hjpos⟩ := hpos
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun t => max (a t) (b t)) ⟨j,hj⟩
  have hipos := lt_of_lt_of_le hjpos (hmax j hj)
  have hnot : ¬ v i ∣ ∏ t ∈ S.erase i, v t := by
    intro hd
    have hh := gcd_product_divides (S.erase i) v (v i)
    rw [Nat.gcd_eq_left hd] at hh
    have hprod : 0 < ∏ t ∈ S.erase i, Nat.gcd (v i) (v t) :=
      prod_pos fun t _ => Nat.gcd_pos_of_pos_left _ (hv i hi)
    exact (not_le_of_gt (hsize i hi)) (Nat.le_of_dvd hprod hh)
  rcases hdis i hi with ha | hb
  · rw [ha, Nat.zero_max] at hipos
    apply hnot (power_relation_forces_divisor S v b a hi hipos ha _ he.symm)
    intro t ht
    have hh := hmax t ht
    rw [ha, Nat.zero_max] at hh
    exact (le_max_left ..).trans hh
  · rw [hb, Nat.max_zero] at hipos
    apply hnot (power_relation_forces_divisor S v a b hi hipos hb _ he)
    intro t ht
    have hh := hmax t ht
    rw [hb, Nat.max_zero] at hh
    exact (le_max_right ..).trans hh

end PrimeDeletionRank
#print axioms PrimeDeletionRank.no_disjoint_relation
