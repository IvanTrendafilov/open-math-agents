import PrimePowerResidues

/-! A constraint on attempts to satisfy the co-Giuga congruences by pairing
the other primes at each modulus. -/

namespace PrimeReflection
open Finset

private theorem twice_card_le_pow (k : ℕ) (hk : 4 ≤ k) :
    2*k ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have he : k=(k-1)+1 := by omega
    rw [Nat.add_sub_cancel, he, pow_succ]
    omega

theorem sum_le_shifted_product (T : Finset ℕ) (ht : 4 ≤ T.card)
    (hsmall : ∀ q ∈ T, 3 ≤ q) : ∑ q ∈ T, q ≤ ∏ q ∈ T, (q-1) := by
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image T id (card_pos.mp (by omega))
  have hsum : ∑ t ∈ T, t ≤ T.card*q := by
    simpa using sum_le_sum (g := fun _ => q) (fun t ht => hmax t ht)
  have hp : 2^(T.card-1) ≤ ∏ t ∈ T.erase q, (t-1) := by
    rw [← card_erase_of_mem hq, ← prod_const]
    exact prod_le_prod (fun _ _ => by omega) (fun t ht => by
      have := hsmall t (mem_of_mem_erase ht)
      omega)
  have hcard := (twice_card_le_pow _ ht).trans hp
  have hq3 := hsmall q hq
  calc
    _ ≤ T.card*q := hsum
    _ ≤ T.card*(2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*T.card)*(q-1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right (q-1) hcard).trans_eq (prod_erase_mul _ _ hq)

/-- Every deletion cofactor of a passing odd support with at least five
members is at least the sum of *all* its primes. -/
theorem sum_le_cofactor (S : Finset ℕ) (hs : 5 ≤ S.card)
    (hsmall : ∀ q ∈ S, 3 ≤ q) (p : ℕ) (hp : p ∈ S)
    (hlocal : OrdowskiResta.kernelProd (S.erase p) ≡
      OrdowskiResta.DeletionGaps.shiftProd (S.erase p) [MOD p]) :
    ∑ q ∈ S, q ≤ OrdowskiResta.kernelProd (S.erase p) := by
  let T := S.erase p
  have hc : 4 ≤ T.card := by dsimp [T]; rw [card_erase_of_mem hp]; omega
  have hT (q) (hq : q ∈ T) := hsmall q (mem_of_mem_erase hq)
  have hsum := sum_le_shifted_product T hc hT
  have hlt : OrdowskiResta.DeletionGaps.shiftProd T < OrdowskiResta.kernelProd T := by
    apply prod_lt_prod_of_nonempty _ _ (card_pos.mp (by omega))
    · intro q hq
      have := hT q hq
      change 0<q-1
      omega
    · intro q hq
      have := hT q hq
      change q-1<q
      omega
  have hdiv := (Nat.modEq_iff_dvd' hlt.le).mp hlocal.symm
  have hple := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
  have hsplit : (∑ q ∈ T, q)+p = ∑ q ∈ S, q := sum_erase_add _ _ hp
  change (∑ q ∈ T, q) ≤ OrdowskiResta.DeletionGaps.shiftProd T at hsum
  change _ ≤ OrdowskiResta.kernelProd T
  omega

/-- A permutation implementing x ↦ 1-x on the other residues forces their
doubled sum to equal their count modulo p. -/
theorem symmetry_moment (S : Finset ℕ) (p : ℕ) (hp : p ∈ S)
    (σ : ↥(S.erase p) ≃ ↥(S.erase p))
    (hσ : ∀ x, (x.val + (σ x).val : ℕ) ≡ 1 [MOD p]) :
    2*(∑ q ∈ S, q) ≡ S.card-1 [MOD p] := by
  have h := Nat.ModEq.sum (s := (univ : Finset ↥(S.erase p))) fun x _ => hσ x
  rw [sum_add_distrib, Equiv.sum_comp σ (fun x => x.val)] at h
  have hcoe : (∑ x : ↥(S.erase p), x.val) = ∑ q ∈ S.erase p, q :=
    sum_coe_sort (S.erase p) id
  simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one,
    hcoe, card_erase_of_mem hp, ← two_mul] at h
  have hs : (∑ q ∈ S.erase p, q) + p = ∑ q ∈ S, q := sum_erase_add _ _ hp
  rw [← hs, Nat.mul_add]
  exact (Nat.modEq_iff_dvd.mpr (by push_cast; exact ⟨-2, by ring⟩) :
    2*(∑ q ∈ S.erase p, q)+2*p ≡ 2*(∑ q ∈ S.erase p, q) [MOD p]).trans h

/-- In an odd-cardinality passing support, at least two rows violate even
the first-moment consequence of a pairing. The conclusion specifies a
second failing row outside any chosen p. -/
theorem another_asymmetric_row (S : Finset ℕ) (k : ℕ) (hsize : S.card=2*k+1)
    (hs : 5 ≤ S.card) (hpr : ∀ q ∈ S, q.Prime ∧ 3 ≤ q) (p : ℕ) (hp : p ∈ S)
    (hlocal : OrdowskiResta.kernelProd (S.erase p) ≡
      OrdowskiResta.DeletionGaps.shiftProd (S.erase p) [MOD p]) :
    ∃ q ∈ S.erase p, ¬ (2*(∑ a ∈ S, a) ≡ S.card-1 [MOD q]) := by
  have hcount : S.card ≤ ∑ a ∈ S, a := by
    simpa using sum_le_sum (f := fun _ => 1) (g := id)
      (fun a ha => (hpr a ha).1.one_le)
  let H := (∑ a ∈ S, a)-k
  have hpos : 0 < H := by dsimp [H]; omega
  have hlt : H < OrdowskiResta.kernelProd (S.erase p) := by
    have h := sum_le_cofactor S hs (fun q hq => (hpr q hq).2) p hp hlocal
    dsimp [H]; omega
  by_contra! h
  have hdiv (q) (hq : q ∈ S.erase p) : q ∣ H := by
    have hq' := hpr q (mem_of_mem_erase hq)
    have hle : S.card-1 ≤ 2*(∑ a ∈ S, a) := by omega
    have hqdiv := (Nat.modEq_iff_dvd' hle).mp (h q hq).symm
    have heq : 2*(∑ a ∈ S, a) - (S.card-1) = 2*H := by dsimp [H]; omega
    rw [heq] at hqdiv
    exact (hq'.1.dvd_mul.mp hqdiv).resolve_left (fun hh => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega)
  have hprod : OrdowskiResta.kernelProd (S.erase p) ∣ H :=
    prod_dvd_of_isRelPrime (fun q hq r hr hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (hpr q (mem_of_mem_erase hq)).1 (hpr r (mem_of_mem_erase hr)).1).mpr hne)) hdiv
  exact hlt.not_ge (Nat.le_of_dvd hpos hprod)

end PrimeReflection

#print axioms PrimeReflection.sum_le_cofactor
#print axioms PrimeReflection.symmetry_moment
#print axioms PrimeReflection.another_asymmetric_row
