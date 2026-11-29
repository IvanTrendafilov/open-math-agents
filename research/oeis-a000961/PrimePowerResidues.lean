import Mathlib

/-!
# Partial results on the Ordowski–Resta prime-power conjecture

OrdowskiResta.residue_counts constrains the prime factors of a solution
divisible by 5. OrdowskiResta.power_sum_jacobi gives a quadratic-reciprocity
condition on all odd solutions. OrdowskiResta.square_totient_obstruction
specializes it when the totient of the squarefree kernel is a square.
These results allow arbitrary prime exponents.

OrdowskiResta.completion_works proves the converse construction: when the
computed gap divides the cototient of the retained squarefree product,
a prime quotient larger than all retained primes produces a squarefree
solution of the original power-sum congruence. OrdowskiResta.completion_symbol_iff
identifies the exact Jacobi test at any integral candidate with coprimality
of the retained product and its totient.

For a solution with k ≥ 2 distinct prime factors, SupportBound.power_sum_kernel_bound
bounds their product by k^(2^k-1). The next-factor bound gives a finite
search for each fixed k. RadicalResidue.powerSum_mod_scale gives the exact
residue for every choice of exponents from the residue at their squarefree
kernel. PrimeExtensions.two_prime_near_miss constructs two larger primes
so that every test below the largest succeeds for any eligible core.
BlockObstructions.two_witnesses_after_pair_deletion shows that removing
the two largest primes from a squarefree solution leaves at least two
prime factors where the power-sum congruence fails, provided the retained
odd product exceeds two. LocalSeparation.balanced_last_error bounds the
error at the largest prime when the penultimate prime passes and is large
relative to a fixed retained product. PrimeFactorRange.many_above_square
shows that for a solution with at least two distinct prime factors, all at
least P ≥ 5, more than P²/2 of them must exceed P².
Shifted.power_sum_shifted_factors also proves
that the product of p-1 over those k primes has at least four distinct prime
factors, independently of k.

The local power-sum and support lemmas are adapted from the Apache-2.0
Left to Solve project, files proofs/oeis-a000961.R1.H1.lean and
reductions/oeis-a000961.R1.H2.R1.lean, including work by @GarnetCullet
and @Dolcruz. The residue-count deduction begins at namespace OrdowskiResta.
-/

/-! Following @GarnetCullet (#27018), retain the local Euler-power-sum argument.
Count the nonzero residues in each block directly, and use the standard
consecutive-number coprimality equivalence for cancellation. -/

namespace OMA.P_oeis_a000961_R1_H1

/-- Indicator of not being divisible by `p`. -/
def g (p k : ℕ) : ℕ := if p ∣ k then 0 else 1

theorem sum_g_block (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (∑ j ∈ Finset.range p, g p (p * a + j)) = p - 1 := by
  calc
    _ = ∑ j ∈ Finset.range p, if j = 0 then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [g, Nat.dvd_add_right (dvd_mul_right p a), Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
    _ = p - 1 := by simp [Finset.sum_ite, Finset.filter_ne', hp.pos]

theorem sum_g (p : ℕ) (hp : p.Prime) (s : ℕ) :
    (∑ k ∈ Finset.range (p * s), g p k) = (p - 1) * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, sum_g_block p hp s]
    ring

theorem pow_mod (p e t k : ℕ) (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) :
    ((k ^ (p ^ (e + 1) * t).totient : ℕ) : ZMod (p ^ (e + 1))) = (g p k : ZMod (p ^ (e + 1))) := by
  have hq : (p ^ (e + 1)).Coprime t := Nat.Coprime.pow_left _ hc
  rw [Nat.totient_mul hq]
  by_cases hk : p ∣ k
  · simp only [g, hk, if_true, Nat.cast_zero]
    rw [ZMod.natCast_eq_zero_iff]
    have hφt : 0 < t.totient := Nat.totient_pos.mpr ht
    have hle : e + 1 ≤ (p ^ (e + 1)).totient * t.totient := by
      rw [Nat.totient_prime_pow_succ hp]
      have h1 : e < 2 ^ e := Nat.lt_two_pow_self
      have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h3 : 1 ≤ p - 1 := by have := hp.two_le; omega
      calc e + 1 ≤ p ^ e := by omega
        _ = p ^ e * 1 * 1 := by ring
        _ ≤ p ^ e * (p - 1) * t.totient := by gcongr; omega
    exact (pow_dvd_pow_of_dvd hk (e + 1)).trans (pow_dvd_pow k hle)
  · simp only [g, hk, if_false, Nat.cast_one]
    have hkq : k.Coprime (p ^ (e + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk)))
    have := (Nat.ModEq.pow_totient hkq).pow t.totient
    rw [← pow_mul, one_pow] at this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr this |>.trans (by simp)

end OMA.P_oeis_a000961_R1_H1

open OMA.P_oeis_a000961_R1_H1 in
theorem OrdowskiResta.localSum : ∀ (p e t : ℕ), p.Prime → 0 < t → p.Coprime t →
    let m := p ^ (e + 1) * t
    ((∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD p ^ (e + 1)]) ↔
      t ≡ t.totient [MOD p] := by
  intro p e t hp ht hc
  simp only
  have hq : (p ^ (e + 1)).Coprime t := Nat.Coprime.pow_left _ hc
  -- The power sum is congruent to the number of non-multiples of p.
  have hsum : (∑ k ∈ Finset.range (p ^ (e + 1) * t), k ^ (p ^ (e + 1) * t).totient)
      ≡ p ^ e * ((p - 1) * t) [MOD p ^ (e + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
    rw [Finset.sum_congr rfl (fun k _ => pow_mod p e t k hp ht hc), ← Nat.cast_sum]
    congr 1
    rw [show p ^ (e + 1) * t = p * (p ^ e * t) by ring, sum_g p hp]
    ring
  have htot : (p ^ (e + 1) * t).totient = p ^ e * ((p - 1) * t.totient) := by
    rw [Nat.totient_mul hq, Nat.totient_prime_pow_succ hp]; ring
  have hp0 : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcop : Nat.gcd p (p - 1) = 1 :=
    (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
  rw [htot] at hsum ⊢
  constructor
  · intro h
    have h2 := hsum.symm.trans h
    rw [pow_succ] at h2
    have h3 := Nat.ModEq.mul_left_cancel' hp0 h2
    exact Nat.ModEq.cancel_left_of_coprime hcop h3
  · intro h
    refine hsum.trans ?_
    rw [pow_succ]
    exact Nat.ModEq.mul_left' _ (Nat.ModEq.mul_left _ h)

namespace OMA.R_oeis_a000961_R1_H2_R1

open Finset

theorem local_support (m p : ℕ) (hm : 0 < m) (hpS : p ∈ m.primeFactors)
    (h : ∀ q e t : ℕ, q.Prime → q.Coprime t → m = q^(e+1)*t →
      t ≡ t.totient [MOD q]) :
    (∏ q ∈ m.primeFactors.erase p, q) ≡
      (∏ q ∈ m.primeFactors.erase p, (q-1)) [MOD p] := by
  have hp := Nat.prime_of_mem_primeFactors hpS
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,t,ht,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  cases e with
  | zero =>
    simp only [pow_zero,one_mul] at eq
    exact (ht (eq ▸ Nat.dvd_of_mem_primeFactors hpS)).elim
  | succ e =>
    have ht0 : t ≠ 0 := by intro z; simp [z] at eq; omega
    have hc := h p e t hp (hp.coprime_iff_not_dvd.mpr ht) eq
    have ha : t.primeFactors = m.primeFactors.erase p := by
      rw [eq,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ht0,
        Nat.primeFactors_prime_pow (by omega) hp]
      have hn : p ∉ t.primeFactors := fun hq => ht (Nat.dvd_of_mem_primeFactors hq)
      simp [hn]
    have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.totient_mul_prod_primeFactors t)
    push_cast only [Nat.cast_mul] at he
    rw [← (ZMod.natCast_eq_natCast_iff ..).mpr hc,ha] at he
    exact (ZMod.natCast_eq_natCast_iff ..).mp
      (mul_left_cancel₀ ((ZMod.natCast_eq_zero_iff ..).not.mpr ht) he)

theorem support_divisibility (s : Finset ℕ) (primes : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, (∏ q ∈ s.erase p, q) ≡ (∏ q ∈ s.erase p, (q-1)) [MOD p]) :
    (∏ q ∈ s, q) ∣ (∏ q ∈ s, (q-1)) + ∑ p ∈ s, ∏ q ∈ s.erase p, q := by
  apply Finset.prod_primes_dvd _ (fun p hp => (primes p hp).prime)
  intro p hp
  let _ : Fact p.Prime := ⟨primes p hp⟩
  have localEq := (ZMod.natCast_eq_natCast_iff ..).mpr (h p hp)
  have other (q : ℕ) (hq : q ∈ s) (hn : q ≠ p) :
      ((∏ a ∈ s.erase q, a : ℕ) : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    exact dvd_prod_of_mem _ (mem_erase.mpr ⟨hn.symm, hp⟩)
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_sum,Finset.sum_eq_single_of_mem p hp other,
    ← Finset.mul_prod_erase s (fun q => q-1) hp, Nat.cast_mul,
    Nat.cast_sub (primes p hp).one_le,ZMod.natCast_self,Nat.cast_one,localEq]
  ring

theorem integral_support (m : ℕ) (hm : 0 < m)
    (h : ∀ p e t : ℕ, p.Prime → p.Coprime t → m = p^(e+1)*t →
      t ≡ t.totient [MOD p]) :
    (∏ q ∈ m.primeFactors, q) ∣ (∏ q ∈ m.primeFactors, (q-1)) +
      ∑ p ∈ m.primeFactors, ∏ q ∈ m.primeFactors.erase p, q :=
  support_divisibility _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => local_support m p hm hp h)


theorem deletion_sum_insert (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    (∑ r ∈ insert p s, ∏ a ∈ (insert p s).erase r, (a : ℤ)) =
    (∏ a ∈ s, (a : ℤ)) + p * ∑ r ∈ s, ∏ a ∈ s.erase r, (a : ℤ) := by
  rw [sum_insert hp, erase_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have ne : p ≠ r := fun e => hp (e.symm ▸ hr)
  rw [erase_insert_of_ne ne, prod_insert (fun h => hp (mem_of_mem_erase h))]


end OMA.R_oeis_a000961_R1_H2_R1

namespace OrdowskiResta
open Finset

def weight (q : ℕ) : ℕ := (if q % 5 = 2 then 3 else 0) + (if q % 5 = 3 then 2 else 0) +
  (if q % 5 = 4 then 1 else 0)

theorem fifth_prime_test (T : Finset ℕ) (hq : ∀ q ∈ T, 1 ≤ q ∧ ¬ 5 ∣ q)
    (h : (∏ q ∈ T, q) ≡ (∏ q ∈ T, (q-1)) [MOD 5]) :
    (∑ q ∈ T, weight q) % 4 = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he : (↑(∏ q ∈ T, q) : ZMod 5) = ↑(∏ q ∈ T, (q-1)) := (ZMod.natCast_eq_natCast_iff ..).mpr h
  push_cast only [Nat.cast_prod] at he
  have hu : ∏ q ∈ T, (q : ZMod 5) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq' => (ZMod.natCast_eq_zero_iff ..).not.mpr (hq q hq').2
  have hv : ∏ q ∈ T, ((q-1 : ℕ) : ZMod 5) ≠ 0 := he ▸ hu
  have hid (q : ℕ) (hq' : q ∈ T) :
      ((q-1 : ℕ) : ZMod 5) = (q : ZMod 5) * 2 ^ weight q := by
    have hl := (hq q hq').1
    have h0 : q % 5 ≠ 0 := fun hr => (hq q hq').2 (Nat.dvd_of_mod_eq_zero hr)
    have h1 := Finset.prod_ne_zero_iff.mp hv q hq'
    rw [Nat.cast_sub hl, Nat.cast_one] at h1 ⊢
    have heq : (q : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) := by simp
    rw [heq] at h1 ⊢
    have hr : q % 5 < 5 := Nat.mod_lt _ (by decide)
    unfold weight
    interval_cases e : q % 5 <;> simp_all <;> decide
  have hpow : (2 : ZMod 5) ^ (∑ q ∈ T, weight q) = 1 := by
    have hprod := Finset.prod_congr rfl hid
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
    exact mul_left_cancel₀ hu (by simpa using (he.trans hprod).symm)
  let s := ∑ q ∈ T, weight q
  have hmod : (2 : ZMod 5) ^ (s % 4) = 1 := by
    calc
      _ = 2 ^ (s % 4) * ((2 : ZMod 5)^4)^(s/4) := by rw [show (2 : ZMod 5)^4 = 1 by decide, one_pow, mul_one]
      _ = 2 ^ s := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ = 1 := hpow
  have hb := Nat.mod_lt s (by decide : 0 < 4)
  change s % 4 = 0
  have hfin : ∀ i : Fin 4, (2 : ZMod 5) ^ (i : ℕ) = 1 → (i : ℕ) = 0 := by decide
  exact hfin ⟨_, hb⟩ hmod

theorem fifth_prime_power_sum {m : ℕ} (hm : 0 < m) (h5 : 5 ∈ m.primeFactors)
    (hg : (∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD m]) :
    (∑ q ∈ m.primeFactors.erase 5, weight q) % 4 = 0 := by
  apply fifth_prime_test
  · intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have hp := Nat.prime_of_mem_primeFactors hmem
    exact ⟨hp.one_le, fun hd => hne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm⟩
  · apply OMA.R_oeis_a000961_R1_H2_R1.local_support m 5 hm h5
    intro q e t hq hc heq
    subst m
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    exact (OrdowskiResta.localSum q e t hq ht hc).mp
      (Nat.ModEq.of_dvd (dvd_mul_right _ _) hg)

theorem residue_counts {m : ℕ} (hm : 0 < m) (h5 : 5 ∈ m.primeFactors)
    (hg : (∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD m]) :
    let T := m.primeFactors.erase 5
    (3 * (T.filter (fun q => q % 5 = 2)).card + 2 * (T.filter (fun q => q % 5 = 3)).card +
      (T.filter (fun q => q % 5 = 4)).card) % 4 = 0 := by
  simpa [weight, Finset.sum_add_distrib, Finset.sum_ite, Nat.mul_comm] using
    fifth_prime_power_sum hm h5 hg

end OrdowskiResta
#print axioms OrdowskiResta.residue_counts

namespace OrdowskiResta
open Finset
open scoped NumberTheorySymbols

def kernelProd (s : Finset ℕ) := ∏ q ∈ s, q
def negDerivative (s : Finset ℕ) : ℤ := -(∑ p ∈ s, ∏ q ∈ s.erase p, (q : ℤ))
def threeCount (s : Finset ℕ) := (s.filter fun q => q % 4 = 3).card

theorem derivative_sign_coprime (s : Finset ℕ) (hs : ∀ q ∈ s, Odd q)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime i j) :
    jacobiSym (-1) (kernelProd s) = (-1 : ℤ) ^ threeCount s ∧
    jacobiSym (negDerivative s) (kernelProd s) = (-1 : ℤ) ^ (threeCount s + 1).choose 2 := by
  induction s using Finset.induction_on with
  | empty => simp [kernelProd, negDerivative, threeCount]
  | @insert p s hp ih =>
    have hpo := hs p (mem_insert_self ..)
    have hp0 : p ≠ 0 := by rintro rfl; simp at hpo
    have hsub (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    obtain ⟨hchar, hsig⟩ := ih hsub (fun i hi j hj =>
      hpair i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    let D := kernelProd s
    let V := negDerivative s
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
      rintro rfl; simpa using hsub 0 hq
    have hodd : Odd D := by
      dsimp [D, kernelProd]
      exact Finset.prod_induction _ _ (fun a b => Odd.mul) odd_one hsub
    have hcop : p.Coprime D := Nat.coprime_prod_right_iff.mpr fun q hq =>
      hpair p (mem_insert_self ..) q (mem_insert_of_mem hq) (fun e => hp (e ▸ hq))
    have hj2 : jacobiSym (p : ℤ) D ^ 2 = 1 := jacobiSym.sq_one (by simpa using hcop)
    have hin : kernelProd (insert p s) = p * D := Finset.prod_insert hp
    have hv : negDerivative (insert p s) = -(D : ℤ) + p * V := by
      simp only [negDerivative, OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert s p hp]
      dsimp [D, kernelProd, V, negDerivative]
      push_cast
      ring
    have hstep : jacobiSym (negDerivative (insert p s)) (kernelProd (insert p s)) =
        jacobiSym (-1) p * qrSign p D * jacobiSym V D := by
      rw [hin, hv, jacobiSym.mul_right' _ hp0 hD]
      have hleft : jacobiSym (-(D : ℤ) + p * V) p = jacobiSym (-1) p * jacobiSym D p := by
        rw [← jacobiSym.mul_left]
        apply jacobiSym.mod_left'
        simp [Int.add_emod]
      have hright : jacobiSym (-(D : ℤ) + p * V) D = jacobiSym p D * jacobiSym V D := by
        rw [← jacobiSym.mul_left]
        apply jacobiSym.mod_left'
        simp [Int.add_emod]
      rw [hleft, hright, jacobiSym.quadratic_reciprocity' hodd hpo]
      linear_combination jacobiSym (-1) p * qrSign p D * jacobiSym V D * hj2
    rw [hstep, hin, jacobiSym.mul_right' _ hp0 hD]
    change jacobiSym (-1) p * jacobiSym (-1) D = _ ∧ _ = _
    change jacobiSym (-1) D = _ at hchar
    change jacobiSym V D = _ at hsig
    rw [hsig, hchar, jacobiSym.at_neg_one hpo, qrSign]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hpo) with h1 | h3
    · have hc : threeCount (insert p s) = threeCount s := by simp [threeCount, Finset.filter_insert, h1]
      simp [ZMod.χ₄_nat_one_mod_four h1, hc]
    · have hc : threeCount (insert p s) = threeCount s + 1 := by simp [threeCount, Finset.filter_insert, h3, hp]
      rw [ZMod.χ₄_nat_three_mod_four h3, hchar, hc]
      constructor
      · rw [pow_succ]; ring
      · rw [Nat.choose_succ_succ (threeCount s + 1) 1, Nat.choose_one_right, pow_add, pow_succ]
        ring

theorem support_jacobi_coprime (s : Finset ℕ) (hs : ∀ q ∈ s, Odd q)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime i j)
    (hd : kernelProd s ∣ (∏ q ∈ s, (q-1)) + ∑ p ∈ s, ∏ q ∈ s.erase p, q) :
    jacobiSym ((∏ q ∈ s, (q-1) : ℕ) : ℤ) (kernelProd s) =
      (-1 : ℤ) ^ (threeCount s + 1).choose 2 := by
  rw [← (derivative_sign_coprime s hs hpair).2]
  apply jacobiSym.mod_left'
  symm
  apply Int.modEq_iff_dvd.mpr
  simp only [negDerivative, sub_neg_eq_add]
  have hc := (Int.natCast_dvd_natCast.mpr hd)
  simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_prod] using hc

theorem derivative_sign (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ Odd q) :
    jacobiSym (-1) (kernelProd s) = (-1 : ℤ) ^ threeCount s ∧
    jacobiSym (negDerivative s) (kernelProd s) = (-1 : ℤ) ^ (threeCount s + 1).choose 2 := by
  exact derivative_sign_coprime s (fun q hq => (hs q hq).2)
    (fun i hi j hj hne => (Nat.coprime_primes (hs i hi).1 (hs j hj).1).mpr hne)

theorem support_jacobi (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q ∧ Odd q)
    (hd : kernelProd s ∣ (∏ q ∈ s, (q-1)) + ∑ p ∈ s, ∏ q ∈ s.erase p, q) :
    jacobiSym ((∏ q ∈ s, (q-1) : ℕ) : ℤ) (kernelProd s) =
      (-1 : ℤ) ^ (threeCount s + 1).choose 2 := by
  exact support_jacobi_coprime s (fun q hq => (hs q hq).2)
    (fun i hi j hj hne => (Nat.coprime_primes (hs i hi).1 (hs j hj).1).mpr hne) hd

theorem power_sum_jacobi {m : ℕ} (hm : Odd m)
    (hg : (∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD m]) :
    let s := m.primeFactors
    jacobiSym ((∏ q ∈ s, (q-1) : ℕ) : ℤ) (kernelProd s) =
      (-1 : ℤ) ^ (threeCount s + 1).choose 2 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  apply support_jacobi
  · intro q hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)⟩
  · apply OMA.R_oeis_a000961_R1_H2_R1.integral_support m hm0
    intro q e t hq hc heq
    subst m
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
    exact (OrdowskiResta.localSum q e t hq ht hc).mp (Nat.ModEq.of_dvd (dvd_mul_right _ _) hg)

theorem triangular_mod_four : ∀ t : ℕ,
    Even ((t+1).choose 2) ↔ t % 4 = 0 ∨ t % 4 = 3
  | 0 | 1 | 2 | 3 => by decide
  | t + 4 => by
    have hr : (t+4+1).choose 2 = (t+1).choose 2 + 4*t + 10 := by
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
      omega
    have ih := triangular_mod_four t
    rw [hr, Nat.even_iff]
    rw [Nat.even_iff] at ih
    omega

theorem square_totient_obstruction {m : ℕ} (hm : Odd m)
    (hg : (∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD m])
    (hsq : IsSquare (∏ q ∈ m.primeFactors, (q - 1))) :
    threeCount m.primeFactors % 4 = 0 ∨ threeCount m.primeFactors % 4 = 3 := by
  apply (triangular_mod_four _).mp
  have he := power_sum_jacobi hm hg
  dsimp only at he
  obtain ⟨b, hb⟩ := hsq
  rw [hb, Nat.cast_mul, jacobiSym.mul_left, neg_one_pow_eq_ite] at he
  split at he
  · assumption
  · nlinarith [sq_nonneg (jacobiSym (b : ℤ) (kernelProd m.primeFactors))]

end OrdowskiResta
#print axioms OrdowskiResta.power_sum_jacobi
#print axioms OrdowskiResta.square_totient_obstruction

namespace OrdowskiResta
open Finset OMA.P_oeis_a000961_R1_H1 OMA.R_oeis_a000961_R1_H2_R1

theorem power_sum_at_prime {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) :
    ((∑ k ∈ range (p*t), k ^ (p*t).totient : ℕ) : ZMod p) = -(t : ZMod p) := by
  have ha (k : ℕ) : ((k ^ (p*t).totient : ℕ) : ZMod p) =
      (((if p ∣ k then 0 else 1) : ℕ) : ZMod p) := by
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    have hh := (ZMod.natCast_eq_natCast_iff ..).mp (pow_mod p 0 t k hp ht hc)
    simpa only [Nat.zero_add, pow_one, g] using hh
  rw [Nat.cast_sum, sum_congr rfl (fun k _ => ha k), ← Nat.cast_sum]
  change ((∑ k ∈ range (p*t), g p k : ℕ) : ZMod p) = _
  rw [sum_g p hp t]
  rw [Nat.cast_mul, Nat.cast_sub hp.one_le, ZMod.natCast_self]
  simp

theorem squarefree_criterion (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    let d := ∏ p ∈ S, p
    let v := ∑ p ∈ S, ∏ q ∈ S.erase p, q
    ((∑ k ∈ range d, k^d.totient) ≡ d.totient [MOD d]) ↔ d ∣ d.totient + v := by
  intro d v
  have hz : d ∣ (∑ k ∈ range d, k^d.totient) + v := by
    apply Finset.prod_primes_dvd _ (fun p hp => (hs p hp).prime)
    intro p hp
    let T := S.erase p
    let t := ∏ q ∈ T, q
    have hd : d = p*t := (mul_prod_erase S (fun q => q) hp).symm
    have ht : 0 < t := prod_pos fun q hq => (hs q (mem_of_mem_erase hq)).pos
    have hc : p.Coprime t := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (hs p hp) (hs q (mem_of_mem_erase hq))).mpr (mem_erase.mp hq).1.symm
    have hother (q) (hq : q ∈ S) (hne : q ≠ p) :
        ((∏ r ∈ S.erase q, r : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm, hp⟩))
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_add, hd, power_sum_at_prime (hs p hp) ht hc]
    dsimp only [v]; rw [Nat.cast_sum, sum_eq_single_of_mem p hp hother]
    exact neg_add_cancel _
  have he := (Nat.modEq_zero_iff_dvd.mpr hz)
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((h.add_right v).symm.trans he)
  · intro h
    exact Nat.ModEq.add_right_cancel' v (he.trans (Nat.modEq_zero_iff_dvd.mpr h).symm)

theorem totient_prime_product (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).totient = ∏ q ∈ S, (q-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpp := hs p (mem_insert_self ..)
    have hsub (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hpp (hsub q hq)).mpr (fun e => hp (e ▸ hq))
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hc, Nat.totient_prime hpp, ih hsub]

/-- At an integral completion, the Jacobi test detects precisely whether the
retained product is coprime to its totient. This applies to composite candidates. -/
theorem integral_candidate_symbol (T : Finset ℕ) (hpr : ∀ r ∈ T, r.Prime ∧ Odd r)
    (z : ℕ) (hz : Odd z) (hnot : z ∉ T)
    (hd : kernelProd (insert z T) ∣
      (∏ r ∈ insert z T, (r-1)) + ∑ r ∈ insert z T, ∏ t ∈ (insert z T).erase r, t)
    (hc : z ∣ kernelProd T - ∏ r ∈ T, (r-1)) :
    let n := kernelProd T
    let a := ∏ r ∈ T, (r-1)
    jacobiSym (((z-1)*a : ℕ) : ℤ) (z*n) = (-1 : ℤ)^(threeCount (insert z T)+1).choose 2 ↔
      n.Coprime a := by
  intro n a
  have hn : 0 < n := prod_pos fun r hr => (hpr r hr).1.pos
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
  constructor
  · intro he
    have hNZ : jacobiSym (((z-1)*a : ℕ) : ℤ) (z*n) ≠ 0 := he ▸ pow_ne_zero _ (by decide)
    have hgcd : ((z-1)*a).Coprime (z*n) := by
      by_contra h
      apply hNZ
      apply jacobiSym.eq_zero_iff.mpr
      exact ⟨(Nat.mul_pos hz0 hn).ne', by simpa only [Int.gcd_natCast_natCast, Nat.Coprime] using h⟩
    exact (hgcd.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _)).symm
  · intro ha
    have hle : a ≤ n := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le ..)
    have hcop := ((Nat.coprime_self_sub_right hle).mpr ha).of_dvd_right hc
    have hall (r) (h : r ∈ insert z T) : Odd r :=
      (mem_insert.mp h).elim (fun e => e ▸ hz) (fun hh => (hpr r hh).2)
    have hpair (i) (hi : i ∈ insert z T) (j) (hj : j ∈ insert z T) (hne : i ≠ j) : i.Coprime j := by
      rcases mem_insert.mp hi with rfl | hi
      · rcases mem_insert.mp hj with rfl | hj
        · exact (hne rfl).elim
        · exact hcop.symm.of_dvd_right (dvd_prod_of_mem _ hj)
      · rcases mem_insert.mp hj with heq | hj
        · subst j
          exact hcop.of_dvd_left (show i ∣ n from dvd_prod_of_mem (fun r : ℕ => r) hi)
        · exact (Nat.coprime_primes (hpr i hi).1 (hpr j hj).1).mpr hne
    have hj := support_jacobi_coprime _ hall hpair hd
    simpa only [n, a, kernelProd, prod_insert hnot] using hj

/-- Consequences of the quotient and order hypotheses in reduction R2.H2. -/
theorem completion_divisibilities (T : Finset ℕ) (hne : T.Nonempty)
    (hpr : ∀ r ∈ T, Nat.Prime r) :
    let N := ∏ r ∈ T, (r : ℤ)
    let A := ∏ r ∈ T, ((r : ℤ)-1)
    let B := A + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
    let g := (B/N+1)*N-B
    let p := ((N-A)/g).toNat
    g ∣ N-A → (∀ r ∈ T, r < p) →
      p ∣ kernelProd T - ∏ r ∈ T, (r-1) ∧
      kernelProd (insert p T) ∣ (∏ r ∈ insert p T, (r-1)) +
        ∑ r ∈ insert p T, ∏ t ∈ (insert p T).erase r, t := by
  intro N A B g p hdiv hlt
  have hnot : p ∉ T := fun h => (hlt _ h).false
  obtain ⟨r,hr⟩ := hne
  have hp1 : 1 ≤ p := by have := hlt r hr; omega
  have hS (q) (hq : q ∈ insert p T) : 1 ≤ q :=
    (mem_insert.mp hq).elim (fun e => e ▸ hp1) (fun h => (hpr q h).one_le)
  have hN : 0 < N := prod_pos fun r hr => by exact_mod_cast (hpr r hr).pos
  have hc : A < N := by
    apply Finset.prod_lt_prod
    · intro r hr; have := (hpr r hr).two_le; omega
    · intro r _; omega
    · exact ⟨r,hr,by omega⟩
  have hg : 0 < g := by
    dsimp only [g]
    have he := Int.mul_ediv_add_emod B N
    have hm := Int.emod_lt_of_pos B hN
    nlinarith
  have hpg : (p : ℤ) * g = N-A := by
    dsimp only [p]
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hg.le), Int.ediv_mul_cancel hdiv]
  have hcast (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r) :
      ((∏ r ∈ S, (r-1) : ℕ) : ℤ) = ∏ r ∈ S, ((r : ℤ)-1) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun r hr => Nat.cast_sub (hS r hr)
  constructor
  · apply Int.natCast_dvd_natCast.mp
    have hle : ∏ r ∈ T, (r-1) ≤ kernelProd T :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le ..)
    rw [Nat.cast_sub hle, hcast T (fun q h => (hpr q h).one_le)]
    exact ⟨g, by simpa [N, A, kernelProd] using hpg.symm⟩
  · apply Int.natCast_dvd_natCast.mp
    refine ⟨B/N+1, ?_⟩
    rw [Nat.cast_add, hcast _ hS, Nat.cast_sum]
    push_cast only [Nat.cast_prod]
    rw [OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert _ p hnot, prod_insert hnot]
    simp only [kernelProd, prod_insert hnot, Nat.cast_mul, Nat.cast_prod]
    dsimp only [g, B, A, N] at hpg ⊢
    linear_combination -hpg

/-- The exact Jacobi test in R2.H2 reduces to a gcd on the retained product. -/
theorem completion_symbol_iff (T : Finset ℕ) (hne : T.Nonempty)
    (hpr : ∀ r ∈ T, r.Prime ∧ Odd r) :
    let N := ∏ r ∈ T, (r : ℤ)
    let A := ∏ r ∈ T, ((r : ℤ)-1)
    let B := A + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
    let g := (B/N+1)*N-B
    let p := ((N-A)/g).toNat
    let t := ((insert p T).filter fun q => q % 4 = 3).card
    g ∣ N-A → (∀ r ∈ T, r < p) →
      (jacobiSym (((p : ℤ)-1)*A) (p * N.toNat) = (-1 : ℤ)^(t+1).choose 2 ↔
        (kernelProd T).Coprime (kernelProd T).totient) := by
  intro N A B g p t hdiv hlt
  obtain ⟨hc,hd⟩ := completion_divisibilities T hne (fun r hr => (hpr r hr).1) hdiv hlt
  have ho : Odd (kernelProd T) := prod_induction _ _ (fun _ _ => Odd.mul) odd_one (fun r h => (hpr r h).2)
  have htot := totient_prime_product T fun r h => (hpr r h).1
  change (kernelProd T).totient = _ at htot
  obtain ⟨r,hr⟩ := hne
  have h3 : 2 < kernelProd T := by
    have hodd := (hpr r hr).2
    have h2 := (hpr r hr).1.two_le
    have hrD : r ∣ kernelProd T := dvd_prod_of_mem (fun r : ℕ => r) hr
    have hpos : 0 < kernelProd T := prod_pos fun q hq => (hpr q hq).1.pos
    have := Nat.le_of_dvd hpos hrD
    rcases hodd with ⟨u,hu⟩
    omega
  have hc' : p ∣ kernelProd T - (kernelProd T).totient := htot.symm ▸ hc
  have hodd := ((Nat.odd_sub (Nat.totient_le _)).mpr ⟨fun _ => Nat.totient_even h3, fun _ => ho⟩).of_dvd_nat hc'
  have he := integral_candidate_symbol T hpr p hodd (fun h => (hlt _ h).false) hd hc
  have hp1 : 1 ≤ p := by have := hlt r hr; omega
  have hN : (kernelProd T : ℤ) = N := by simp [kernelProd,N]
  have hA : ((∏ q ∈ T, (q-1) : ℕ) : ℤ) = A := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun q hq => Nat.cast_sub (hpr q hq).1.one_le
  simpa only [htot, ← hN, Int.toNat_natCast, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one,
    hA, threeCount, t] using he

theorem completion_works (T : Finset ℕ) (hne : T.Nonempty)
    (hpr : ∀ r ∈ T, Nat.Prime r) :
    let N := ∏ r ∈ T, (r : ℤ)
    let A := ∏ r ∈ T, ((r : ℤ)-1)
    let B := A + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
    let g := (B/N+1)*N-B
    let p := ((N-A)/g).toNat
    let d := p * ∏ r ∈ T, r
    g ∣ N-A → (∀ r ∈ T, r < p) → Nat.Prime p →
    (∑ k ∈ range d, k ^ d.totient) ≡ d.totient [MOD d] := by
  intro N A B g p d hdiv hlt hp
  let S := insert p T
  have hnot : p ∉ T := fun h => (hlt _ h).false
  have hsp (q) (hq : q ∈ S) : Nat.Prime q := by
    rcases mem_insert.mp hq with rfl | h
    · exact hp
    · exact hpr _ h
  have hprod : (∏ q ∈ S, q) = d := prod_insert hnot
  rw [← hprod]
  apply (squarefree_criterion S hsp).mpr
  rw [totient_prime_product S hsp]
  exact (completion_divisibilities T hne hpr hdiv hlt).2

end OrdowskiResta
#print axioms OrdowskiResta.completion_symbol_iff
#print axioms OrdowskiResta.completion_works

namespace OrdowskiResta.SupportBound
open Finset

def prodPrimes (s : Finset ℕ) : ℤ := ∏ p ∈ s, (p : ℤ)
def prodPred (s : Finset ℕ) : ℤ := ∏ p ∈ s, ((p : ℤ) - 1)
def numerator (s : Finset ℕ) : ℤ :=
  prodPred s + ∑ p ∈ s, ∏ q ∈ s.erase p, (q : ℤ)
def ratio (s : Finset ℕ) : ℚ := (numerator s : ℚ) / (prodPrimes s : ℚ)

private theorem product_pos (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) : 0 < prodPrimes s :=
  prod_pos fun q hq => by exact_mod_cast (hs q hq).pos

private theorem pred_bounds (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    0 ≤ prodPred s ∧ prodPred s ≤ prodPrimes s ∧ (s.Nonempty → prodPred s < prodPrimes s) := by
  have hpos (q) (hq : q ∈ s) : 0 ≤ (q : ℤ)-1 := by have := (hs q hq).two_le; omega
  refine ⟨prod_nonneg hpos, prod_le_prod hpos (fun _ _ => by omega), ?_⟩
  rintro ⟨q,hq⟩
  exact prod_lt_prod (fun q hq => by have := (hs q hq).two_le; omega) (fun _ _ => by omega) ⟨q,hq,by omega⟩

private theorem insert_ratio (s : Finset ℕ) {p : ℕ} (hp : p.Prime) (hn : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) :
    ratio (insert p s) - ratio s =
      ((prodPrimes s : ℚ) - (prodPred s : ℚ)) / (p * (prodPrimes s : ℚ)) := by
  have hden : (prodPrimes s : ℚ) ≠ 0 := by exact_mod_cast (product_pos s hs).ne'
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn' : numerator (insert p s) = p*numerator s + (prodPrimes s - prodPred s) := by
    simp only [numerator, prodPred, prodPrimes, prod_insert hn,
      OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert s p hn]
    ring
  rw [ratio, ratio, hn', show prodPrimes (insert p s) = p*prodPrimes s from prod_insert hn]
  push_cast
  field_simp
  ring

private theorem tail_bounds (T U : Finset ℕ) (l : ℕ) (hdis : Disjoint T U)
    (hT : ∀ q ∈ T, q.Prime) (hU : ∀ q ∈ U, q.Prime) (hmin : ∀ q ∈ U, l ≤ q) :
    0 ≤ ratio (T ∪ U) - ratio T ∧
    (l : ℚ) * (ratio (T ∪ U) - ratio T) ≤ U.card ∧
    ((T ∪ U).card ≥ 2 → U.Nonempty → 0 < ratio (T ∪ U) - ratio T) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hn ih =>
    have hsub := fun (q : ℕ) (hq : q ∈ U) => mem_insert_of_mem (b := p) hq
    have hdis' : Disjoint T U := hdis.mono_right (subset_insert p U)
    have hp := hU p (mem_insert_self ..)
    have hl := hmin p (mem_insert_self ..)
    have hP (q) (hq : q ∈ T ∪ U) : q.Prime :=
      (mem_union.mp hq).elim (hT q) (fun h => hU q (hsub _ h))
    have hn' : p ∉ T ∪ U := by
      intro h; exact (mem_union.mp h).elim (fun h => disjoint_left.mp hdis h (mem_insert_self ..)) hn
    obtain ⟨hlo,hhi,_⟩ := ih hdis' (fun q h => hU q (hsub _ h)) (fun q h => hmin q (hsub _ h))
    obtain ⟨ha,hd,hs⟩ := pred_bounds (T ∪ U) hP
    have hN : (0 : ℚ) < prodPrimes (T ∪ U) := by exact_mod_cast product_pos _ hP
    have hA : (0 : ℚ) ≤ prodPred (T ∪ U) := by exact_mod_cast ha
    have hD : (prodPred (T ∪ U) : ℚ) ≤ prodPrimes (T ∪ U) := by exact_mod_cast hd
    have hpp : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have hm : (l : ℚ) ≤ p := by exact_mod_cast hl
    have he := insert_ratio _ hp hn' hP
    set delta := ratio (insert p (T ∪ U)) - ratio (T ∪ U)
    change delta = _ at he
    have hdelta : 0 ≤ delta := he ▸ div_nonneg (sub_nonneg.mpr hD) (mul_pos hpp hN).le
    have hup : (l : ℚ)*delta ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_right hm hdelta)
      rw [he, ← mul_div_assoc]
      apply (div_le_iff₀ (mul_pos hpp hN)).mpr
      nlinarith [mul_nonneg hpp.le hA]
    rw [union_insert, card_insert_of_notMem hn]
    push_cast
    refine ⟨by dsimp [delta] at hdelta; linarith, ?_, ?_⟩
    · dsimp [delta] at hup; linarith
    · intro hcard _
      rw [card_insert_of_notMem hn'] at hcard
      have hlt : (prodPred (T ∪ U) : ℚ) < prodPrimes (T ∪ U) := by
        exact_mod_cast hs (card_pos.mp (by omega))
      have hstrict : 0 < delta := he ▸ div_pos (sub_pos.mpr hlt) (mul_pos hpp hN)
      dsimp [delta] at hstrict; linarith

/-- The smallest missing prime is bounded by the product already selected times
the number still missing. The bound also applies to the empty initial set. -/
theorem next_factor_bound (S T : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime)
    (hcard : 2 ≤ S.card) (hsub : T ⊆ S) (hne : (S \ T).Nonempty)
    (hint : ∃ k : ℤ, ratio S = k) :
    (S \ T).min' hne ≤ (S \ T).card * ∏ q ∈ T, q := by
  let U := S \ T
  let p := U.min' hne
  have hTU : T ∪ U = S := by simp [U, Finset.union_sdiff_of_subset hsub]
  have hT := fun q h => hpr q (hsub h)
  obtain ⟨_,hupper,hpos⟩ := tail_bounds T U p (by dsimp [U]; exact disjoint_sdiff)
    hT (fun q h => hpr q (mem_sdiff.mp h).1) (fun q h => min'_le _ q h)
  rw [hTU] at hupper hpos
  obtain ⟨k,hk⟩ := hint
  have hlt := hpos hcard hne
  have hN : (0 : ℚ) < prodPrimes T := by exact_mod_cast product_pos _ hT
  rw [hk, ratio] at hlt hupper
  have hgap : numerator T < k * prodPrimes T := by
    exact_mod_cast ((div_lt_iff₀ hN).mp (sub_pos.mp hlt))
  have hone : (1 : ℚ) ≤ (k : ℚ) * prodPrimes T - numerator T := by
    exact_mod_cast (show (1 : ℤ) ≤ k * prodPrimes T - numerator T by omega)
  have hmul := mul_le_mul_of_nonneg_right hupper hN.le
  have he : (p : ℚ) * ((k : ℚ) * prodPrimes T - numerator T) ≤ U.card * (prodPrimes T : ℚ) := by
    calc
      _ = (p * ((k : ℚ) - (numerator T : ℚ) / (prodPrimes T : ℚ))) * prodPrimes T := by
        field_simp
      _ ≤ _ := hmul
  have hp : (0 : ℚ) ≤ p := by positivity
  have h := (mul_le_mul_of_nonneg_left hone hp).trans he
  rw [mul_one] at h
  have hprod : (prodPrimes T : ℚ) = ((∏ q ∈ T, q : ℕ) : ℚ) := by simp [prodPrimes]
  rw [hprod] at h
  exact_mod_cast h

theorem product_bound_of_integral (S : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime)
    (hcard : 2 ≤ S.card) (hint : ∃ k : ℤ, ratio S = k) :
    (∏ p ∈ S, p) ≤ S.card ^ (2 ^ S.card - 1) := by
  have bounds (i : ℕ) (hi : i ≤ S.card) :
      ∃ T ⊆ S, T.card = i ∧ (∏ q ∈ T, q) ≤ S.card ^ (2 ^ i - 1) := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
    | succ i ih =>
      obtain ⟨T,hsub,hsize,hprod⟩ := ih (by omega)
      have hdiff := card_sdiff_add_card_eq_card hsub
      have hne : (S \ T).Nonempty := card_pos.mp (by omega)
      let p := (S \ T).min' hne
      have hp := mem_sdiff.mp (min'_mem (S \ T) hne)
      have hnext := next_factor_bound S T hpr hcard hsub hne hint
      have hpp : p ≤ S.card * (∏ q ∈ T, q) :=
        hnext.trans (Nat.mul_le_mul_right _ (by omega))
      refine ⟨insert p T, insert_subset hp.1 hsub, by rw [card_insert_of_notMem hp.2, hsize], ?_⟩
      rw [prod_insert hp.2]
      have hpos : 0 < (2 : ℕ)^i := by positivity
      have hexp : 2 ^ (i+1) - 1 = 1 + (2^i-1) + (2^i-1) := by rw [pow_succ]; omega
      rw [hexp, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (hpp.trans (Nat.mul_le_mul_left _ hprod)) hprod
  obtain ⟨T, hsub, hsize, hprod⟩ := bounds S.card le_rfl
  rwa [eq_of_subset_of_card_le hsub hsize.ge] at hprod

theorem integral_of_power_sum (m : ℕ) (hm : 0 < m)
    (h : (∑ j ∈ range m, j ^ m.totient) ≡ m.totient [MOD m]) :
    ∃ k : ℤ, ratio m.primeFactors = k := by
  have hpr := fun (p : ℕ) (hp : p ∈ m.primeFactors) => Nat.prime_of_mem_primeFactors hp
  have hd := OMA.R_oeis_a000961_R1_H2_R1.integral_support m hm (by
    intro q e t hq hc heq
    subst m
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    exact (OrdowskiResta.localSum q e t hq ht hc).mp (Nat.ModEq.of_dvd (dvd_mul_right _ _) h))
  obtain ⟨k, hk⟩ := hd
  refine ⟨(k : ℤ), ?_⟩
  have hN : (prodPrimes m.primeFactors : ℚ) ≠ 0 := by
    exact_mod_cast (product_pos _ hpr).ne'
  rw [ratio, div_eq_iff hN]
  have hpcast : ((∏ p ∈ m.primeFactors, (p-1) : ℕ) : ℤ) = prodPred m.primeFactors := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun p hp => Nat.cast_sub (hpr p hp).one_le
  have hcast := congrArg (fun a : ℕ => (a : ℤ)) hk
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hpcast, Nat.cast_prod] at hcast
  exact_mod_cast (show numerator m.primeFactors = (k : ℤ) * prodPrimes m.primeFactors by
    rw [mul_comm]; exact hcast)

/-- Every solution with at least two distinct prime factors has an explicitly
bounded squarefree kernel. The exponents in the original input are unrestricted. -/
theorem power_sum_kernel_bound (m : ℕ) (hm : 0 < m) (hcard : 2 ≤ m.primeFactors.card)
    (h : (∑ j ∈ range m, j ^ m.totient) ≡ m.totient [MOD m]) :
    (∏ p ∈ m.primeFactors, p) ≤ m.primeFactors.card ^ (2 ^ m.primeFactors.card - 1) := by
  exact product_bound_of_integral _ (fun _ => Nat.prime_of_mem_primeFactors) hcard
    (integral_of_power_sum m hm h)

theorem two_le_ratio (S : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card)
    (hint : ∃ k : ℤ, ratio S = k) : 2 ≤ ratio S := by
  obtain ⟨k,hk⟩ := hint
  have hb := (tail_bounds ∅ S 0 (by simp) (by simp) hpr (by simp)).2.2
  have hc : (∅ ∪ S).card ≥ 2 := by simpa using hcard
  have hh := hb hc (card_pos.mp (by omega))
  rw [empty_union, hk] at hh
  have h1 : ratio ∅ = 1 := by simp [ratio, numerator, prodPrimes, prodPred]
  rw [h1] at hh
  have hk' : (1 : ℤ) < k := by exact_mod_cast sub_pos.mp hh
  rw [hk]; exact_mod_cast (show (2 : ℤ) ≤ k by omega)

end OrdowskiResta.SupportBound
#print axioms OrdowskiResta.SupportBound.power_sum_kernel_bound

namespace OrdowskiResta.Shifted
open Finset

theorem totient_mul_upper (n d : ℕ) : (d*n).totient ≤ d*n.totient := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    by_cases h : p ∣ a*n
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]; gcongr
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (by omega) ih

theorem reciprocal_divisors (A : ℕ) (hA : 0 < A) :
    (∑ b ∈ A.divisors, (1 : ℚ) / b) ≤ (A : ℚ) / A.totient := by
  have hphi : (0 : ℚ) < A.totient := by exact_mod_cast Nat.totient_pos.mpr hA
  rw [le_div_iff₀ hphi, sum_mul]
  calc
    _ ≤ ∑ b ∈ A.divisors, ((A/b).totient : ℚ) := by
      apply sum_le_sum
      intro b hb
      have hd := Nat.dvd_of_mem_divisors hb
      have hb0 : (0 : ℚ) < b := by exact_mod_cast Nat.pos_of_mem_divisors hb
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hb0]
      have hh := totient_mul_upper (A/b) b
      rw [Nat.mul_div_cancel' hd, mul_comm] at hh
      exact_mod_cast hh
    _ = A := by exact_mod_cast ((Nat.sum_div_divisors A Nat.totient).trans (Nat.sum_totient A))

/-- Map p to (p-1)/2, reserving 1 for the possible prime 3 and 4 for the
composite 9. These two divisors give a uniform correction. -/
theorem shifted_mass_bound (S : Finset ℕ) (A : ℕ) (hA : 0 < A) (h4 : 4 ∣ A)
    (hs : ∀ p ∈ S, p.Prime ∧ Odd p ∧ (p-1) ∣ A) :
    (∑ p ∈ S, (1 : ℚ)/p) + 7/24 ≤ (A : ℚ)/(2*A.totient) := by
  let T := S.erase 3
  let I := T.image (· / 2)
  let V := (A.divisors.erase 1).erase 4
  have hs' (p) (hp : p ∈ T) := hs p (mem_of_mem_erase hp)
  have heq (p) (hp : p ∈ T) : p = 2*(p/2)+1 := by
    obtain ⟨j,hj⟩ := (hs' p hp).2.1; omega
  have hI : I ⊆ V := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have h := heq _ hp
    have h3 := (mem_erase.mp hp).1
    have h9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) (hs' _ hp).1
    have hb : p/2 ∣ p-1 := ⟨2,by omega⟩
    exact mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
      Nat.mem_divisors.mpr ⟨hb.trans (hs' _ hp).2.2, hA.ne'⟩⟩⟩
  have h1 : 1 ∈ A.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hA.ne'⟩
  have h4' : 4 ∈ A.divisors.erase 1 := mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr ⟨h4,hA.ne'⟩⟩
  let f (b : ℕ) := (1 : ℚ)/b
  have hi : (∑ p ∈ T, f (p/2)) = ∑ b ∈ I, f b := by
    symm; apply sum_image
    intro p hp q hq he
    change p/2 = q/2 at he
    have := heq _ hp; have := heq _ hq; omega
  have hle : 2*(∑ p ∈ T, (1 : ℚ)/p) ≤ ∑ b ∈ V, f b := by
    rw [mul_sum]
    refine (sum_le_sum (g := fun p => f (p/2)) ?_).trans (hi ▸ ?_)
    · intro p hp
      have hp0 := (hs' p hp).1.two_le
      have hb0 : (0 : ℚ) < (p/2 : ℕ) := by exact_mod_cast (show 0 < p/2 by omega)
      have hp' : (0 : ℚ) < p := by exact_mod_cast (hs' p hp).1.pos
      dsimp [f]; rw [mul_one_div, div_le_div_iff₀ hp' hb0]
      exact_mod_cast (show 2*(p/2) ≤ 1*p by omega)
    · exact sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by dsimp [f]; positivity)
  have htotal : (∑ p ∈ S, (1 : ℚ)/p) ≤ (∑ p ∈ T, (1 : ℚ)/p) + 1/3 := by
    by_cases h3 : 3 ∈ S
    · exact le_of_eq (by simpa [T] using (sum_erase_add S (fun p : ℕ => (1 : ℚ)/p) h3).symm)
    · simp [T, erase_eq_of_notMem h3]
  have hV : (∑ b ∈ V, f b) + 1/4 + 1 = ∑ b ∈ A.divisors, f b := by
    have he4 := sum_erase_add _ f h4'
    have he1 := sum_erase_add _ f h1
    dsimp [V,f] at *; norm_num at he1 he4 ⊢; linarith
  have hrec := reciprocal_divisors A hA
  change (∑ b ∈ A.divisors, f b) ≤ _ at hrec
  calc
    _ ≤ ((A : ℚ)/A.totient)/2 := by linarith
    _ = _ := by ring

def reciprocalMass (S : Finset ℕ) : ℚ := ∑ p ∈ S, (1 : ℚ)/p
def unitDensity (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1-(1 : ℚ)/p)

theorem ratio_eq_density_add_mass (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    SupportBound.ratio S = unitDensity S + reciprocalMass S := by
  have hpos (p) (h : p ∈ S) : 0 < (p : ℚ) := by exact_mod_cast (hp p h).pos
  unfold SupportBound.ratio SupportBound.numerator SupportBound.prodPred SupportBound.prodPrimes
  push_cast
  rw [add_div, sum_div]
  congr 1
  · unfold unitDensity
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p h; field_simp [(hpos _ h).ne']
  · apply sum_congr rfl
    intro p h
    rw [← mul_prod_erase S (fun q => (q : ℚ)) h]
    have hne : (∏ q ∈ S.erase p, (q : ℚ)) ≠ 0 :=
      (prod_pos (fun q hq => hpos q (mem_of_mem_erase hq))).ne'
    field_simp

theorem density_mass_ineq (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    unitDensity S * (1 + reciprocalMass S) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [unitDensity, reciprocalMass]
  | @insert p S hp ih =>
    have hsub (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have hprod : 0 ≤ unitDensity S := by
      apply prod_nonneg; intro q hq
      have h : (1 : ℚ) ≤ q := by exact_mod_cast (hsub q hq).one_le
      exact sub_nonneg.mpr (by simpa using (div_le_one (by positivity : 0 < (q : ℚ))).mpr h)
    have hsum : 0 ≤ reciprocalMass S := sum_nonneg fun _ _ => by positivity
    have hrec : 0 ≤ (1 : ℚ)/p := by positivity
    have hprev := ih hsub
    change (∏ q ∈ insert p S, _) * (1 + ∑ q ∈ insert p S, _) ≤ _
    rw [prod_insert hp, sum_insert hp]
    change (1-1/(p : ℚ))*unitDensity S*(1+(1/(p : ℚ)+reciprocalMass S)) ≤ 1
    nlinarith only [hprev, mul_nonneg (mul_nonneg hrec hprod) (add_nonneg hrec hsum)]

theorem totient_ratio_obstruction (m : ℕ) (hm : Odd m) (hcard : 2 ≤ m.primeFactors.card)
    (hg : (∑ j ∈ range m, j ^ m.totient) ≡ m.totient [MOD m]) :
    let A := ∏ p ∈ m.primeFactors, (p-1)
    (15 : ℚ)/4 < (A : ℚ)/A.totient := by
  intro A
  let S := m.primeFactors
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have ho (p) (h : p ∈ S) := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have ha : 0 < A := prod_pos (fun p h => by have := (hp p h).two_le; omega)
  have h4 : 4 ∣ A := by
    have hpow : 2^S.card ∣ A := by
      simpa only [prod_const] using prod_dvd_prod_of_dvd (s := S) (fun _ => 2) (fun p => p-1)
        (fun p h => by obtain ⟨u,hu⟩ := ho p h; exact ⟨u,by omega⟩)
    exact (pow_dvd_pow 2 hcard).trans hpow
  have hu := shifted_mass_bound S A ha h4 (fun p h => ⟨hp p h, ho p h, dvd_prod_of_mem _ h⟩)
  have hd := density_mass_ineq S hp
  have hi := SupportBound.two_le_ratio S hp hcard (SupportBound.integral_of_power_sum m hm0 hg)
  rw [ratio_eq_density_add_mass S hp] at hi
  change reciprocalMass S + 7/24 ≤ _ at hu
  by_contra! h
  have hfrac : (A : ℚ)/(2*A.totient) = ((A : ℚ)/A.totient)/2 := by ring
  rw [hfrac] at hu
  have hb : reciprocalMass S ≤ 19/12 := by linarith
  have hnon : 0 ≤ reciprocalMass S := sum_nonneg fun _ _ => by positivity
  have hquad := mul_le_mul_of_nonneg_right
    (show 2 - reciprocalMass S ≤ unitDensity S by linarith) (show 0 ≤ 1+reciprocalMass S by linarith)
  nlinarith only [hquad.trans hd, hnon, mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ reciprocalMass S + 7/12 by linarith)]

theorem density_three_primes (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hc : S.card ≤ 3) :
    4/15 ≤ unitDensity S := by
  let f (p : ℕ) : ℚ := if p=2 then 5/8 else 1
  let g (p : ℕ) : ℚ := if p=3 then 5/6 else 1
  have hfg (p) (h : p ∈ S) : (4/5 : ℚ)*f p*g p ≤ 1-1/p := by
    by_cases h2 : p=2
    · subst p; norm_num [f,g]
    by_cases h3 : p=3
    · subst p; norm_num [f,g]
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) (hp _ h)
    have h5 : (5 : ℚ) ≤ p := by exact_mod_cast (show 5 ≤ p by have := (hp _ h).two_le; omega)
    have hrec := (div_le_div_iff₀ (by linarith : (0 : ℚ) < p) (by norm_num : (0 : ℚ) < 5)).mpr
      (show (1 : ℚ)*5 ≤ 1*p by linarith)
    simp only [f,g,if_neg h2,if_neg h3,mul_one]; linarith
  have h := prod_le_prod (fun p (_ : p ∈ S) => (show (0 : ℚ) ≤ 4/5*f p*g p by
    dsimp [f,g]; split_ifs <;> norm_num)) hfg
  rw [prod_mul_distrib, prod_mul_distrib, prod_const] at h
  have hf : 5/8 ≤ ∏ p ∈ S, f p := by
    classical
    by_cases h2 : 2 ∈ S <;> norm_num [f, prod_ite_eq', h2]
  have hg : 5/6 ≤ ∏ p ∈ S, g p := by
    classical
    by_cases h3 : 3 ∈ S <;> norm_num [g, prod_ite_eq', h3]
  have hpow : (4/5 : ℚ)^3 ≤ (4/5 : ℚ)^S.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  calc
    (4/15 : ℚ) = (4/5 : ℚ)^3*(5/8)*(5/6) := by norm_num
    _ ≤ _ := (mul_le_mul (mul_le_mul hpow hf (by norm_num) (by positivity)) hg (by norm_num)
      (mul_nonneg (by positivity) (by linarith))).trans h

theorem four_shifted_prime_divisors (m : ℕ) (hm : Odd m) (hcard : 2 ≤ m.primeFactors.card)
    (hg : (∑ j ∈ range m, j ^ m.totient) ≡ m.totient [MOD m]) :
    4 ≤ (∏ p ∈ m.primeFactors, (p-1)).primeFactors.card := by
  let A := ∏ p ∈ m.primeFactors, (p-1)
  have ha : 0 < A := prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  change 4 ≤ A.primeFactors.card
  by_contra! hc
  have hd := density_three_primes A.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) (by omega)
  have hn : (A.totient : ℚ) = A * unitDensity A.primeFactors := by
    simpa [unitDensity, one_div] using Nat.totient_eq_mul_prod_factors A
  have hi := totient_ratio_obstruction m hm hcard hg
  change (15 : ℚ)/4 < A/A.totient at hi
  rw [lt_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr ha : (0 : ℚ) < A.totient), hn] at hi
  nlinarith [mul_le_mul_of_nonneg_left hd (show (0 : ℚ) ≤ A by positivity)]

theorem odd_of_two_prime_factors (m : ℕ) (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (hg : (∑ j ∈ range m, j ^ m.totient) ≡ m.totient [MOD m]) : Odd m := by
  by_contra hn
  have h2 : 2 ∣ m := (Nat.not_odd_iff_even.mp hn).two_dvd
  obtain ⟨e,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  cases e with
  | zero =>
    simp at he
    exact ht (he ▸ h2)
  | succ e =>
    subst m
    have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hlocal := (OrdowskiResta.localSum 2 e t Nat.prime_two htpos
      (Nat.prime_two.coprime_iff_not_dvd.mpr ht)).mp (Nat.ModEq.of_dvd (dvd_mul_right _ _) hg)
    have hodd : Odd t := Nat.not_even_iff_odd.mp (fun h => ht h.two_dvd)
    have hf : Odd t.totient := Nat.odd_iff.mpr (Eq.trans (Eq.symm hlocal) (Nat.odd_iff.mp hodd))
    rcases Nat.odd_totient_iff.mp hf with rfl | rfl
    · simp [Nat.primeFactors_prime_pow (by omega : e+1 ≠ 0) Nat.prime_two] at hc
    · exact ht (dvd_refl _)

theorem power_sum_shifted_factors (m : ℕ) (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (hg : (∑ j ∈ range m, j ^ m.totient) ≡ m.totient [MOD m]) :
    4 ≤ (∏ p ∈ m.primeFactors, (p-1)).primeFactors.card :=
  four_shifted_prime_divisors m (odd_of_two_prime_factors m hm hc hg) hc hg

end OrdowskiResta.Shifted
#print axioms OrdowskiResta.Shifted.power_sum_shifted_factors

namespace OrdowskiResta.RadicalResidue
open Finset OMA.P_oeis_a000961_R1_H1

def powerSum (m : ℕ) := ∑ k ∈ range m, k ^ m.totient
def complementarySum (m : ℕ) := ∑ p ∈ m.primeFactors, m / p

/-- The totient exponent specializes the classical Carlitz–von Staudt
power-sum formula. The local counting proof includes m=1 and m=2. -/
theorem characteristic_sum (m : ℕ) (hm : 0 < m) : m ∣ powerSum m + complementarySum m := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p i hp hi
  cases i with
  | zero => simp
  | succ i =>
    have hpd : p ∣ m := (dvd_pow_self p (by omega : i+1 ≠ 0)).trans hi
    have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hm.ne'⟩
    obtain ⟨e,t,ht,hmul⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    cases e with
    | zero => simp at hmul; exact (ht (hmul ▸ hpd)).elim
    | succ e =>
      have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hmul; omega)
      have hcop := hp.coprime_iff_not_dvd.mpr ht
      have hd : p^(i+1) ∣ p^(e+1) :=
        (hcop.pow_left _).dvd_of_dvd_mul_right (hmul ▸ hi)
      apply hd.trans
      have hsingle (q) (hq : q ∈ m.primeFactors) (hne : q ≠ p) :
          ((m/q : ℕ) : ZMod (p^(e+1))) = 0 := by
        have hqpr := Nat.prime_of_mem_primeFactors hq
        have hqt : q ∣ t :=
          (((Nat.coprime_primes hqpr hp).mpr hne).pow_right _).dvd_of_dvd_mul_left
            (hmul ▸ Nat.dvd_of_mem_primeFactors hq)
        rw [ZMod.natCast_eq_zero_iff, hmul, Nat.mul_div_assoc _ hqt]
        exact dvd_mul_right _ _
      have hcomp : ((complementarySum m : ℕ) : ZMod (p^(e+1))) = ((m/p : ℕ) : ZMod (p^(e+1))) := by
        unfold complementarySum; rw [Nat.cast_sum, sum_eq_single_of_mem p hpm hsingle]
      have hmp : m/p = p^e*t := by
        rw [hmul, pow_succ', Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      have hsum : ((powerSum m : ℕ) : ZMod (p^(e+1))) = (((p-1)*(p^e*t) : ℕ) : ZMod (p^(e+1))) := by
        unfold powerSum; rw [hmul, Nat.cast_sum]
        rw [sum_congr rfl (fun k _ => pow_mod p e t k hp ht0 hcop), ← Nat.cast_sum]
        congr 1
        rw [pow_succ', Nat.mul_assoc, sum_g p hp]
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [Nat.cast_add, hsum, hcomp, hmp, ← Nat.cast_add]
      have heq : (p-1)*(p^e*t) + p^e*t = p^(e+1)*t := by
        rw [← Nat.succ_mul, show (p-1).succ = p by have := hp.one_le; omega, pow_succ', Nat.mul_assoc]
      rw [heq, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right _ _

theorem powerSum_mod_scale (m : ℕ) (hm : 0 < m) :
    let r := ∏ p ∈ m.primeFactors, p
    powerSum m % m = (m/r) * (powerSum r % r) := by
  intro r
  let c := m/r
  have hd : r ∣ m := Nat.prod_primeFactors_dvd m
  have heq : c*r = m := Nat.div_mul_cancel hd
  have hr : 0 < r := prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  have hs : r.primeFactors = m.primeFactors := Nat.primeFactors_prod_primeFactors m
  have hsum : complementarySum m = c*complementarySum r := by
    unfold complementarySum
    rw [hs, mul_sum]
    apply sum_congr rfl
    intro p hp
    have hp' : p ∣ r := dvd_prod_of_mem _ hp
    exact heq ▸ Nat.mul_div_assoc c hp'
  have hmod : powerSum m ≡ c*powerSum r [MOD m] := by
    apply Nat.ModEq.add_right_cancel' (complementarySum m)
    refine (Nat.modEq_zero_iff_dvd.mpr (characteristic_sum m hm)).trans ?_
    symm
    rw [hsum, ← Nat.mul_add, ← heq]
    exact Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left _ (characteristic_sum r hr))
  calc
    _ = (c*powerSum r)%m := hmod
    _ = _ := by change _ = c*_; rw [← heq, Nat.mul_mod_mul_left]

theorem same_support_iff (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hs : m.primeFactors = n.primeFactors) :
    (powerSum m ≡ m.totient [MOD m]) ↔ (powerSum n ≡ n.totient [MOD n]) := by
  have kernel_test (a : ℕ) (ha : 0 < a) :
      let r := ∏ p ∈ a.primeFactors, p
      (powerSum a ≡ a.totient [MOD a]) ↔ powerSum r % r = (∏ p ∈ a.primeFactors, (p-1)) % r := by
    intro r
    let c := a/r
    have hc : c*r = a := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd a)
    have hcpos : 0 < c := Nat.pos_of_ne_zero fun hz => ha.ne' (hc.symm.trans (by rw [hz,zero_mul]))
    change powerSum a % a = a.totient % a ↔ _
    rw [powerSum_mod_scale a ha, Nat.totient_eq_div_primeFactors_mul]
    change c * (powerSum r % r) = (c * _) % a ↔ _
    have hmod (v : ℕ) : (c*v) % a = c*(v%r) := by rw [← hc, Nat.mul_mod_mul_left]
    rw [hmod]
    exact Nat.mul_right_inj hcpos.ne'
  have h1 := kernel_test m hm
  have h2 := kernel_test n hn
  dsimp only at h1 h2
  rw [h1,h2,hs]

end OrdowskiResta.RadicalResidue
#print axioms OrdowskiResta.RadicalResidue.powerSum_mod_scale
#print axioms OrdowskiResta.RadicalResidue.same_support_iff

namespace OrdowskiResta.PrimeExtensions
open Finset RadicalResidue

def testSum (n : ℕ) := n.totient + complementarySum n

theorem local_test {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    powerSum n ≡ n.totient [MOD d] ↔ d ∣ testSum n := by
  have h0 := Nat.modEq_zero_iff_dvd.mpr (hd.trans (characteristic_sum n hn))
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((h.add_right _).symm.trans h0)
  · intro h
    exact Nat.ModEq.add_right_cancel' _ (h0.trans (Nat.modEq_zero_iff_dvd.mpr h).symm)

theorem insert_testSum (n q : ℕ) (hn : 0 < n) (hq : q.Prime) (hcop : q.Coprime n) :
    testSum (q*n) = q*testSum n + (n-n.totient) := by
  have hnot : q ∉ n.primeFactors := fun h => (hq.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
  have hcs : complementarySum (q*n) = n + q*complementarySum n := by
    unfold complementarySum
    rw [Nat.primeFactors_mul hq.ne_zero hn.ne', hq.primeFactors, singleton_union,
      sum_insert hnot, Nat.mul_div_cancel_left _ hq.pos, mul_sum]
    congr 1
    exact sum_congr rfl fun p hp => Nat.mul_div_assoc q (Nat.dvd_of_mem_primeFactors hp)
  change (q*n).totient + _ = q * (n.totient + _) + _
  rw [hcs, Nat.totient_mul hcop, Nat.totient_prime hq, Nat.mul_add]
  have hh : (q-1)*n.totient + n.totient = q*n.totient := by
    rw [← Nat.succ_mul, show (q-1).succ=q by have := hq.one_le; omega]
  have := Nat.totient_le n
  omega

/-- The condition at the newly adjoined prime is a divisibility test on n
alone. The old modulus supplies the single linear congruence in q. -/
theorem extension_iff (n q : ℕ) (hn : 0 < n) (hq : q.Prime) (hcop : q.Coprime n) :
    powerSum (q*n) ≡ (q*n).totient [MOD q*n] ↔
      (q ∣ n-n.totient ∧ n ∣ q*testSum n + (n-n.totient)) := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop,
    local_test (Nat.mul_pos hq.pos hn) (dvd_mul_right _ _),
    local_test (Nat.mul_pos hq.pos hn) (dvd_mul_left _ _), insert_testSum n q hn hq hcop,
    Nat.dvd_add_right (dvd_mul_right q (testSum n))]

/-- When the two coefficients are units, there are arbitrarily large primes
which pass the entire old modulus and fail only at the new prime. -/
theorem extensions_missing_last (n : ℕ) (hn : 1 < n)
    (hA : n.totient.Coprime n) (hB : (testSum n).Coprime n) (lower : ℕ) :
    ∃ q > max lower n, q.Prime ∧
      (powerSum (q*n) ≡ (q*n).totient [MOD n]) ∧
      ¬ (powerSum (q*n) ≡ (q*n).totient [MOD q]) := by
  have hn0 : 0 < n := by omega
  let _ : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨b,hb⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hB
  let a : ZMod n := (n.totient : ZMod n) * (↑(b⁻¹) : ZMod n)
  have ha : IsUnit a := ((ZMod.isUnit_iff_coprime ..).mpr hA).mul (b⁻¹).isUnit
  obtain ⟨q,hq,hprime,heq⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha (max lower n)
  have hqn : n < q := (le_max_right _ _).trans_lt hq
  have hcop := hprime.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hn0 h).not_gt hqn)
  have hnq := Nat.mul_pos hprime.pos hn0
  have hC := Nat.totient_lt n hn
  have he : a * (testSum n : ZMod n) = (n.totient : ZMod n) := by
    dsimp [a]; rw [← hb, mul_assoc, ← Units.val_mul]; simp
  refine ⟨q,hq,hprime,?_,?_⟩
  · rw [local_test hnq (dvd_mul_left _ _), insert_testSum n q hn0 hprime hcop]
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hC.le,ZMod.natCast_self,heq,he]
    ring
  · rw [local_test hnq (dvd_mul_right _ _), insert_testSum n q hn0 hprime hcop,
      Nat.dvd_add_right (dvd_mul_right q (testSum n))]
    intro h; have := Nat.le_of_dvd (Nat.sub_pos_of_lt hC) h; omega

private theorem coprime_of_avoid {n x : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, ¬p ∣ x) : x.Coprime n := by
  by_contra hc
  obtain ⟨p,hp,hx,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩) hx

/-- Adjoin an arbitrarily large prime which prepares both coefficients for a
second extension. At each prime p of n at most one of 2 and 3 is forbidden. -/
theorem prepare_extension (n : ℕ) (hn : 1 < n) (hA : n.totient.Coprime n)
    (hsmall : ∀ p ∈ n.primeFactors, 5 ≤ p) (lower : ℕ) :
    ∃ q > max lower n, q.Prime ∧ (q*n).totient.Coprime (q*n) ∧
      (testSum (q*n)).Coprime (q*n) := by
  let B := testSum n
  let C := n-n.totient
  let u (p : ℕ) := if p ∣ 2*B+C then 3 else 2
  have hn0 : 0 < n := by omega
  have hC : 0 < C := Nat.sub_pos_of_lt (Nat.totient_lt n hn)
  have hprime (p) (h : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors h
  have hnon (p) (h : p ∈ n.primeFactors) : ¬ p ∣ C := by
    intro hd
    have hp := hprime _ h
    have hpdiv := Nat.dvd_of_mem_primeFactors h
    have hfdiv : p ∣ n.totient := by
      have hg := Nat.dvd_sub hpdiv hd
      rwa [show n-C = n.totient by dsimp [C]; have := Nat.totient_le n; omega] at hg
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hfdiv hpdiv hA
  have hok (p) (h : p ∈ n.primeFactors) : ¬ p ∣ u p*B+C := by
    by_cases h2 : p ∣ 2*B+C
    · simp only [u, if_pos h2]
      intro h3
      have hd := Nat.dvd_sub h3 h2
      rw [show 3*B+C-(2*B+C)=B by omega] at hd
      exact hnon _ h ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)).mp h2)
    · simp [u,h2]
  let a := Nat.chineseRemainderOfFinset u id n.primeFactors
    (fun p hp => (hprime p hp).ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (hprime _ hp) (hprime _ hq)).mpr hpq)
  have hu (p) : u p = 2 ∨ u p = 3 := by dsimp [u]; split <;> simp
  have ha : (a : ℕ).Coprime n := by
    apply coprime_of_avoid hn0.ne'
    intro p h hd
    have hval : (a : ℕ) ≡ u p [MOD p] := a.property p h
    have he := (hval.dvd_iff (dvd_refl p)).mp hd
    have := Nat.le_of_dvd (show 0 < u p by rcases hu p with h|h <;> omega) he
    have := hsmall _ h
    rcases hu p with h|h <;> omega
  obtain ⟨q,hq,hqp,hqa⟩ := Nat.forall_exists_prime_gt_and_modEq (max lower n) hn0.ne' ha
  have hqn := (le_max_right lower n).trans_lt hq
  have hcop := hqp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hn0 h).not_gt hqn)
  have hres (p) (h : p ∈ n.primeFactors) : q ≡ u p [MOD p] :=
    (Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors h) hqa).trans (a.property p h)
  have hpred : (q-1).Coprime n := by
    apply coprime_of_avoid hn0.ne'
    intro p h hd
    have heq := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
    rw [Nat.sub_add_cancel hqp.one_le, zero_add] at heq
    have he : 1 ≡ u p [MOD p] := heq.symm.trans (hres p h)
    change 1 % p = u p % p at he
    have := hsmall p h
    rcases hu p with hh|hh <;> rw [hh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he <;> omega
  have hnew : (q*B+C).Coprime n := by
    apply coprime_of_avoid hn0.ne'
    intro p h hd
    have he := ((hres p h).mul_right B).add_right C
    exact hok p h ((he.dvd_iff (dvd_refl p)).mp hd)
  have hCq : C.Coprime q := (hqp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd hC h; dsimp only [C] at this; omega)).symm
  have hfq : n.totient.Coprime q := (hqp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (Nat.totient_pos.mpr hn0) h
    have := Nat.totient_le n; omega)).symm
  refine ⟨q,hq,hqp,?_,?_⟩
  · rw [Nat.totient_mul hcop, Nat.totient_prime hqp, Nat.coprime_mul_iff_right]
    refine ⟨?_, hpred.mul_left hA⟩
    apply Nat.Coprime.mul_left _ hfq
    exact (hqp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (show 0 < q-1 by have := hqp.two_le; omega) h; omega).symm
  · rw [insert_testSum n q hn0 hqp hcop, Nat.coprime_mul_iff_right]
    change (q*B+C).Coprime q ∧ (q*B+C).Coprime n
    refine ⟨?_, hnew⟩
    simpa [Nat.Coprime, Nat.gcd_comm, Nat.gcd_add_mul_left_left, add_comm] using hCq

/-- Whatever eligible finite core is selected, two larger primes can make
the original power-sum condition pass on that core and on the first new
prime simultaneously. Only the last prime witnesses failure. -/
theorem two_prime_near_miss (n : ℕ) (hn : 1 < n) (hA : n.totient.Coprime n)
    (hsmall : ∀ p ∈ n.primeFactors, 5 ≤ p) (lower : ℕ) :
    ∃ q > max lower n, ∃ r > q*n, q.Prime ∧ r.Prime ∧
      (powerSum (r*(q*n)) ≡ (r*(q*n)).totient [MOD q*n]) ∧
      ¬ (powerSum (r*(q*n)) ≡ (r*(q*n)).totient [MOD r]) := by
  obtain ⟨q,hq,hqp,ha,hb⟩ := prepare_extension n hn hA hsmall lower
  have hqn : 1 < q*n := by nlinarith [hqp.two_le]
  obtain ⟨r,hr,hrp,hpass,hfail⟩ := extensions_missing_last (q*n) hqn ha hb 0
  exact ⟨q,hq,r,by simpa using hr,hqp,hrp,hpass,hfail⟩

end OrdowskiResta.PrimeExtensions
#print axioms OrdowskiResta.PrimeExtensions.two_prime_near_miss

namespace OrdowskiResta.BlockObstructions
open Finset RadicalResidue PrimeExtensions

theorem complementary_mul (n v : ℕ) (hn : 0 < n) (hv : 0 < v) (hc : n.Coprime v) :
    complementarySum (n*v) = v*complementarySum n + n*complementarySum v := by
  unfold complementarySum
  have hdis : Disjoint n.primeFactors v.primeFactors := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)) hc
  rw [Nat.primeFactors_mul hn.ne' hv.ne', sum_union hdis, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro p hp; rw [mul_comm n v, Nat.mul_div_assoc v (Nat.dvd_of_mem_primeFactors hp)]
  · exact sum_congr rfl fun _ hp => Nat.mul_div_assoc n (Nat.dvd_of_mem_primeFactors hp)

theorem block_test (n v : ℕ) (hn : 0 < n) (hv : 0 < v) (hc : n.Coprime v)
    (hg : powerSum (n*v) ≡ (n*v).totient [MOD n*v]) :
    v*testSum n ≡ n.totient*(v-v.totient) [MOD n] := by
  have h := (local_test (Nat.mul_pos hn hv) (dvd_mul_right n v)).mp
    (Nat.ModEq.of_dvd (dvd_mul_right n v) hg)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have he := (ZMod.natCast_eq_zero_iff ..).mpr h
  change (( (n*v).totient + complementarySum (n*v) : ℕ) : ZMod n) = 0 at he
  rw [Nat.totient_mul hc, complementary_mul n v hn hv hc] at he
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at he
  unfold testSum
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.totient_le v)]
  linear_combination he

/-- The part of the retained modulus where the local test passes is read off
from the cototient of the omitted block. -/
theorem block_gcd (n v : ℕ) (hn : 0 < n) (hv : 0 < v) (hc : n.Coprime v)
    (ha : n.Coprime n.totient) (hg : powerSum (n*v) ≡ (n*v).totient [MOD n*v]) :
    n.gcd (testSum n) = n.gcd (v-v.totient) := by
  have he := block_test n v hn hv hc hg
  have hiff (d : ℕ) (hd : d ∣ n) : d ∣ testSum n ↔ d ∣ v-v.totient := by
    have h1 := he.dvd_iff hd
    have hcv := hc.of_dvd_left hd
    have hca := ha.of_dvd_left hd
    exact ⟨fun h => hca.dvd_of_dvd_mul_left (h1.mp (dvd_mul_of_dvd_right h v)),
      fun h => hcv.dvd_of_dvd_mul_left (h1.mpr (dvd_mul_of_dvd_right h n.totient))⟩
  exact dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    ((hiff _ (Nat.gcd_dvd_left ..)).mp (Nat.gcd_dvd_right ..)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    ((hiff _ (Nat.gcd_dvd_left ..)).mpr (Nat.gcd_dvd_right ..)))

private theorem pair_linear (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpN : p.Coprime n) (hqN : q.Coprime (p*n)) :
    testSum (q*(p*n)) = p*q*testSum n + (n-n.totient)*(p+q) + n.totient := by
  rw [insert_testSum _ _ (Nat.mul_pos hp.pos hn) hq hqN, insert_testSum _ _ hn hp hpN,
    Nat.totient_mul hpN, Nat.totient_prime hp]
  have hpn : (p-1)*n.totient ≤ p*n := Nat.mul_le_mul (by omega) (Nat.totient_le n)
  have he : (p:ℤ) - 1 = ((p-1 : ℕ) : ℤ) := (Nat.cast_sub hp.one_le).symm
  zify [hpn,Nat.totient_le n]
  rw [← he]
  ring

/-- The denominator after deleting any two odd new primes exceeds their
harmonic mean. An odd retained modulus above 1 has even totient. -/
theorem pair_denominator_bound (n p q : ℕ) (hn : 2 < n) (hnodd : Odd n)
    (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpN : p.Coprime n) (hqN : q.Coprime (p*n))
    (hg : powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD q*(p*n)]) :
    2*p*q < (n / n.gcd (testSum n)) * (p+q) := by
  let g := n.gcd (testSum n)
  let w := n/g
  let b := testSum n/g
  have hgw : g*w = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hgb : g*b = testSum n := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hgodd := hnodd.of_dvd_nat (show g ∣ n from Nat.gcd_dvd_left ..)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hn0 : 0 < n := by omega
  have hf0 := Nat.totient_pos.mpr hn0
  have hf := Nat.totient_le n
  obtain ⟨k,hk⟩ := (local_test (Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hn0)) dvd_rfl).mp hg
  rw [pair_linear n p q hn0 hp hq hpN hqN] at hk
  let j : ℤ := (k : ℤ)*w-b
  have hJ : ((g:ℤ)*p*q)*j = ((n:ℤ)-n.totient)*(p+q)+n.totient := by
    have e := congrArg (fun a : ℕ => (a : ℤ)) hk
    push_cast [hf] at e
    have eg : (g:ℤ)*w = n := by exact_mod_cast hgw
    have eb : (g:ℤ)*b = testSum n := by exact_mod_cast hgb
    dsimp [j]
    linear_combination -e + (p:ℤ)*q*k*eg - (p:ℤ)*q*eb
  have hjpos : 0 < j := by
    have hpos : (0:ℤ) < ((n:ℤ)-n.totient)*(p+q)+n.totient := by
      have hc : 0 ≤ (n:ℤ)-n.totient := sub_nonneg.mpr (by exact_mod_cast hf)
      positivity
    rw [← hJ] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  have hjEven : Even j := by
    have heven : Even (((g:ℤ)*p*q)*j) := by
      rw [hJ]
      have hev : Even ((p:ℤ)+q) := (by exact_mod_cast hpodd : Odd (p:ℤ)).add_odd
        (by exact_mod_cast hqodd)
      exact (hev.mul_left _).add (by exact_mod_cast Nat.totient_even hn)
    have ho : Odd ((g:ℤ)*p*q) := ((by exact_mod_cast hgodd : Odd (g:ℤ)).mul
      (by exact_mod_cast hpodd)).mul (by exact_mod_cast hqodd)
    exact (Int.even_mul.mp heven).resolve_left (Int.not_even_iff_odd.mpr ho)
  have hj : 2 ≤ j := by obtain ⟨v,hv⟩ := hjEven; omega
  have hsmall : ((g:ℤ)*p*q)*2 < (g:ℤ)*w*(p+q) := by
    have hw : (g:ℤ)*w = n := by exact_mod_cast hgw
    rw [hw]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj (by positivity))
    rw [hJ]
    have hs : (1:ℤ) < p+q := by have := hp.two_le; omega
    nlinarith [mul_lt_mul_of_pos_left hs (show (0:ℤ) < n.totient by exact_mod_cast hf0)]
  have hc : (g:ℤ) * (2*p*q) < g * (w*(p+q)) := by linarith only [hsmall]
  exact_mod_cast (lt_of_mul_lt_mul_left hc (by positivity : (0:ℤ) ≤ g))

/-- Deleting the two largest primes of a squarefree solution leaves at least
two distinct prime witnesses to failure of the reduced power-sum test. -/
theorem two_witnesses_after_pair_deletion (n p q : ℕ) (hn : 2 < n) (hnodd : Odd n)
    (hsq : Squarefree n) (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpN : p.Coprime n) (hqN : q.Coprime (p*n)) (hpq : p < q)
    (hlt : ∀ r ∈ n.primeFactors, r < p)
    (hg : powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD q*(p*n)]) :
    2 ≤ (n.primeFactors.filter (fun r => ¬ powerSum n ≡ n.totient [MOD r])).card := by
  let w := n / n.gcd (testSum n)
  have hb := pair_denominator_bound n p q hn hnodd hp hq hpodd hqodd hpN hqN hg
  change 2*p*q < w*(p+q) at hb
  have hpw : p < w := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (p+q) h
    have he := Nat.mul_le_mul_left p hpq.le
    nlinarith
  have hwD : w ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have hwSq := hsq.squarefree_of_dvd hwD
  have hpos : 0 < n := by omega
  have hB0 : testSum n ≠ 0 := by
    unfold testSum; have := Nat.totient_pos.mpr hpos; omega
  have hset : n.primeFactors.filter (fun r => ¬ powerSum n ≡ n.totient [MOD r]) = w.primeFactors := by
    change _ = (n / n.gcd (testSum n)).primeFactors
    rw [Nat.primeFactors_div_gcd hsq hB0]
    ext r
    rw [mem_filter, mem_sdiff]
    apply and_congr_right; intro hr
    rw [local_test hpos (Nat.dvd_of_mem_primeFactors hr), Nat.mem_primeFactors_of_ne_zero hB0]
    simp [Nat.prime_of_mem_primeFactors hr]
  rw [hset]
  have hne : w.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by have := hp.two_le; omega)
  by_contra! hl
  have h1 : w.primeFactors.card = 1 := by have := card_pos.mpr hne; omega
  obtain ⟨r,hr⟩ := card_eq_one.mp h1
  have hw := Nat.prod_primeFactors_of_squarefree hwSq
  rw [hr,prod_singleton] at hw
  have hsub := Nat.primeFactors_mono hwD hpos.ne'
  have hmem : r ∈ w.primeFactors := by simp [hr]
  have := hlt r (hsub hmem)
  omega

end OrdowskiResta.BlockObstructions
#print axioms OrdowskiResta.BlockObstructions.two_witnesses_after_pair_deletion

namespace OrdowskiResta.LocalSeparation
open RadicalResidue PrimeExtensions

/-- The test at p among the two fresh primes is a single linear divisibility. -/
theorem first_test (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p.Coprime n) (hqn : q.Coprime (p*n)) :
    (powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD p]) ↔ p ∣ (n-n.totient)*q+n.totient := by
  have hdiv : p ∣ q*(p*n) := (dvd_mul_right p n).trans (dvd_mul_left _ _)
  rw [local_test (Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hn)) hdiv,
    insert_testSum _ _ (Nat.mul_pos hp.pos hn) hq hqn, insert_testSum _ _ hn hp hpn,
    Nat.totient_mul hpn, Nat.totient_prime hp]
  have hl : (p-1)*n.totient ≤ p*n := Nat.mul_le_mul (by omega) (Nat.totient_le _)
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast [hl, Nat.totient_le n, hp.one_le]
  simp only [ZMod.natCast_self, zero_mul, zero_sub, neg_one_mul, sub_neg_eq_add, zero_add]
  constructor <;> intro h <;> linear_combination h

/-- If p divides Cq+A, the cofactor v=(Cq+A)/p is larger than C and is
coprime to C. Therefore vu can never equal C², for any integer u. -/
theorem separation (A C p q : ℕ) (hC : 0 < C) (hA : A.Coprime C)
    (hp : 0 < p) (hpq : p < q) (h : p ∣ C*q+A) (u : ℤ) :
    (p : ℤ) ≤ |(C : ℤ)*((C:ℤ)*p + A - u*q) - (A:ℤ)*(C+u)| := by
  obtain ⟨v,hv⟩ := h
  have hvc : C < v := by
    by_contra! he
    have h1 := Nat.mul_le_mul_left p he
    have h2 := Nat.mul_lt_mul_of_pos_left hpq hC
    nlinarith only [hv,h1,h2,Nat.zero_le A]
  have hcop : v.Coprime C := by
    apply Nat.Coprime.of_dvd_left (show v ∣ C*q+A from ⟨p,by simpa [mul_comm] using hv⟩)
    simpa [Nat.Coprime, Nat.mul_comm C q, Nat.gcd_comm A C] using hA
  have hne : (C:ℤ)^2 - v*u ≠ 0 := by
    intro he
    have hd : (v:ℤ) ∣ (C:ℤ)^2 := ⟨u,by linarith⟩
    have hdn : v ∣ C^2 := by exact_mod_cast hd
    have := (hcop.pow_right 2).eq_one_of_dvd hdn
    omega
  have he : (C:ℤ)*((C:ℤ)*p+A-u*q)-(A:ℤ)*(C+u) = p*((C:ℤ)^2-v*u) := by
    have e : (C:ℤ)*q+A = p*v := by exact_mod_cast hv
    linear_combination -u*e
  rw [he, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ p)]
  have h1 : (1:ℤ) ≤ |(C:ℤ)^2-v*u| := by have := abs_pos.mpr hne; omega
  simpa using mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℤ) ≤ p)

/-- An explicit lower bound on the circular distance from Cp+A to a multiple
of q. The bound grows with p for every fixed positive coprime A,C. -/
theorem remainder_distance (A C p q : ℕ) (hC : 0 < C) (hA : A.Coprime C)
    (hp : 0 < p) (hpq : p < q) (hap : A ≤ p) (h : p ∣ C*q+A) :
    let e := (C*p+A) % q
    p ≤ C * min e (q-e) + A*(2*C+1) := by
  intro e
  let u := (C*p+A)/q
  have hq : 0 < q := by omega
  have hquot : e + q*u = C*p+A := Nat.mod_add_div .. 
  have hsmall : e < q := Nat.mod_lt _ hq
  have huc : u ≤ C := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have := Nat.mul_lt_mul_of_pos_left hpq hC
    nlinarith only [this,hap,hpq]
  have hdist (v : ℤ) (hv : 0 ≤ v) (hvC : v ≤ (C:ℤ)+1) :
      (p:ℤ) ≤ C * |(C:ℤ)*p + A-v*q| + A*(2*(C:ℤ)+1) := by
    have hs := separation A C p q hC hA hp hpq h v
    have htri := abs_sub ((C:ℤ)*((C:ℤ)*p+A-v*q)) ((A:ℤ)*(C+v))
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ C),
      abs_of_nonneg (by positivity : (0:ℤ) ≤ (A:ℤ)*(C+v))] at htri
    have hle : (C:ℤ)+v ≤ 2*(C:ℤ)+1 := by omega
    linarith only [hs,htri,mul_le_mul_of_nonneg_left hle (by positivity : (0:ℤ) ≤ A)]
  have hZ : (e:ℤ)+q*u = (C:ℤ)*p+A := by exact_mod_cast hquot
  have hle : (u:ℤ) ≤ C := by exact_mod_cast huc
  rcases le_total e (q-e) with h1 | h2
  · rw [min_eq_left h1]
    have hs := hdist u (by positivity) (by omega)
    rw [show (C:ℤ)*p+A-(u:ℤ)*q = e by linarith only [hZ], abs_of_nonneg (by positivity)] at hs
    exact_mod_cast hs
  · rw [min_eq_right h2]
    have hs := hdist ((u:ℤ)+1) (by positivity) (by omega)
    have he : (C:ℤ)*p+A-((u:ℤ)+1)*q = -((q-e : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsmall.le]; linarith only [hZ]
    rw [he,abs_neg,abs_of_nonneg (by positivity)] at hs
    exact_mod_cast hs

/-- The cototient remainder gives the signed error of the original power sum
at the largest prime, including its exact size. -/
theorem last_error (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p.Coprime n) (hqn : q.Coprime (p*n)) :
    let m := q*(p*n)
    powerSum m + ((n-n.totient)*p+n.totient) ≡ m.totient [MOD q] := by
  intro m
  have hm : 0 < m := Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hn)
  have hd : q ∣ m := dvd_mul_right q _
  have hch := (ZMod.natCast_eq_zero_iff ..).mpr (hd.trans (characteristic_sum m hm))
  have ins := insert_testSum (p*n) q (Nat.mul_pos hp.pos hn) hq hqn
  have hle : (p-1)*n.totient ≤ p*n := Nat.mul_le_mul (by omega) (Nat.totient_le _)
  have hcast := congrArg (fun k : ℕ => (k : ZMod q)) ins
  change ((m.totient+complementarySum m : ℕ) : ZMod q) = _ at hcast
  rw [Nat.totient_mul hpn, Nat.totient_prime hp] at hcast
  push_cast [hle, hp.one_le] at hcast
  simp only [ZMod.natCast_self, zero_mul, zero_add] at hcast
  push_cast at hch
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast [Nat.totient_le n]
  linear_combination hch - hcast

/-- With a fixed retained product n, if p passes and q is within the
necessary upper bound, the error at q is separated from zero even after
division by q, once p exceeds the indicated threshold. -/
theorem balanced_last_error (n p q : ℕ) (hn : 1 < n) (ha : n.Coprime n.totient)
    (hp : p.Prime) (hq : q.Prime) (hpn : p.Coprime n) (hqn : q.Coprime (p*n))
    (hpq : p < q) :
    let A := n.totient
    let C := n-A
    let m := q*(p*n)
    (powerSum m ≡ m.totient [MOD p]) → 2*A*(2*C+1) ≤ p → q ≤ C*p+A →
    let e := (C*p+A) % q
    (powerSum m+e ≡ m.totient [MOD q]) ∧ q ≤ 2*C*(C+1)*min e (q-e) := by
  intro A C m hpass hlarge hcap e
  have hC : 0 < C := Nat.sub_pos_of_lt (Nat.totient_lt n hn)
  have hcop : A.Coprime C := (Nat.coprime_sub_self_right (Nat.totient_le n)).mpr ha.symm
  have hap : A ≤ p := by nlinarith only [hlarge,Nat.zero_le (A*C)]
  have h := (first_test n p q (by omega) hp hq hpn hqn).mp hpass
  have hsep := remainder_distance A C p q hC hcop hp.pos hpq hap h
  change p ≤ C*min e (q-e)+A*(2*C+1) at hsep
  have hhalf : p ≤ 2*(C*min e (q-e)) := by linarith only [hlarge,hsep]
  have he := last_error n p q (by omega) hp hq hpn hqn
  refine ⟨?_,?_⟩
  · exact ((Nat.ModEq.refl (powerSum m)).add (Nat.mod_modEq ..)).trans he
  · have hqcap : q ≤ (C+1)*p := by nlinarith only [hcap,hap]
    calc
      q ≤ (C+1)*p := hqcap
      _ ≤ (C+1)*(2*(C*min e (q-e))) := Nat.mul_le_mul_left _ hhalf
      _ = _ := by ring

private theorem move_error (x t a b q : ℕ) (h : x+a ≡ t [MOD q])
    (hz : a+b ≡ 0 [MOD q]) : x ≡ t+b [MOD q] := by
  have hh := h.add_right b
  have hl := hz.add_left x
  rw [Nat.add_zero] at hl
  rw [Nat.add_assoc] at hh
  exact hl.symm.trans hh

/-- All three smaller prime factors pass, the largest prime lies below the
retained cototient, and its power-sum error is exactly +725 modulo 45953. -/
theorem balanced_example :
    let n := 35
    let p := 8287
    let q := 45953
    let m := q*(p*n)
    q ≤ p*n-(p*n).totient ∧ (powerSum m ≡ m.totient [MOD p*n]) ∧
      (powerSum m ≡ m.totient+725 [MOD q]) ∧ ¬ (powerSum m ≡ m.totient [MOD q]) := by
  intro n p q m
  have hnt : n.totient = 24 := by decide
  have hB : testSum n = 36 := by
    have h5 : Nat.Prime 5 := by decide
    have h7 : Nat.Prime 7 := by decide
    have hset : n.primeFactors = {5,7} := by
      change (5*7 : ℕ).primeFactors = _
      rw [Nat.primeFactors_mul (by decide) (by decide), h5.primeFactors, h7.primeFactors]
      decide
    norm_num [testSum, complementarySum, hnt, hset, n]
  have hp : p.Prime := by norm_num [p]
  have hq : q.Prime := by norm_num [q]
  have hpn : p.Coprime n := by decide
  have hqn : q.Coprime (p*n) := by decide
  have he := last_error n p q (by decide) hp hq hpn hqn
  change powerSum m + _ ≡ m.totient [MOD q] at he
  rw [hnt] at he
  have h725 : powerSum m ≡ m.totient+725 [MOD q] := by
    exact move_error _ _ ((n-24)*p+24) 725 q he (by decide)
  refine ⟨?_, ?_, h725, ?_⟩
  · rw [Nat.totient_mul hpn, Nat.totient_prime hp, hnt]
    decide
  · rw [local_test (show 0 < m by decide) (dvd_mul_left (p*n) q)]
    change p*n ∣ testSum (q*(p*n))
    rw [insert_testSum _ _ (by decide) hq hqn, insert_testSum _ _ (by decide) hp hpn,
      Nat.totient_mul hpn, Nat.totient_prime hp, hB, hnt]
    decide
  · intro h
    have heq := h.symm.trans h725
    have h0 : 0 ≡ 725 [MOD q] := Nat.ModEq.add_left_cancel' m.totient (by simpa using heq)
    revert h0; decide

end OrdowskiResta.LocalSeparation
#print axioms OrdowskiResta.LocalSeparation.first_test
#print axioms OrdowskiResta.LocalSeparation.remainder_distance
#print axioms OrdowskiResta.LocalSeparation.balanced_last_error
#print axioms OrdowskiResta.LocalSeparation.balanced_example

namespace OrdowskiResta.PrimeFactorRange
open Finset RadicalResidue

theorem mass_lower {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (h : powerSum m ≡ m.totient [MOD m]) :
    (9207:ℝ)/5000 < ∑ p ∈ m.primeFactors, (1:ℝ)/p := by
  let S := m.primeFactors
  have hpr (p) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors hp
  have hr := SupportBound.two_le_ratio S hpr hc (SupportBound.integral_of_power_sum m hm h)
  rw [Shifted.ratio_eq_density_add_mass S hpr] at hr
  have hr' : (2:ℝ) ≤ (∏ p ∈ S, (1-(1:ℝ)/p)) + ∑ p ∈ S, (1:ℝ)/p := by
    dsimp [Shifted.unitDensity, Shifted.reciprocalMass] at hr
    have hh := Rat.cast_le (K := ℝ) |>.mpr hr
    push_cast at hh
    exact hh
  let s := ∑ p ∈ S, (1:ℝ)/p
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => by positivity
  have hprod : (∏ p ∈ S, (1-(1:ℝ)/p)) ≤ Real.exp (-s) := by
    dsimp [s]
    rw [← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod
    · intro p hp
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hpr p hp).one_le
      exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < p)).mpr h1)
    · intro p hp; exact Real.one_sub_le_exp_neg _
  let b : ℝ := 9207/5000
  have hex : 1 < (2-b)*Real.exp b := by
    have ht := Real.sum_le_exp_of_nonneg (show 0 ≤ b by norm_num [b]) 10
    have hlo : 1 < (2-b)*(∑ j ∈ range 10, b^j/(j.factorial:ℝ)) := by
      norm_num [b, sum_range_succ, Nat.factorial]
    exact hlo.trans_le (mul_le_mul_of_nonneg_left ht (by norm_num [b]))
  have hbound : b + Real.exp (-b) < 2 := by
    rw [Real.exp_neg]
    have hl := (div_lt_iff₀ (Real.exp_pos b)).mpr hex
    linarith only [hl, (one_div (Real.exp b))]
  change b < s
  by_contra! hle
  have hE := Real.exp_le_one_iff.mpr (show -s ≤ 0 by linarith)
  have hlo := Real.one_sub_le_exp_neg (b-s)
  have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (-s)).le
  have hstep := mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hle)
  rw [← Real.exp_add, show -s + -(b-s) = -b by ring] at hmul
  change _ + s ≥ 2 at hr'
  nlinarith only [hr',hprod,hbound,hmul,hstep]

/-- Transfers any bound on the contribution through y into a count of prime
factors above y, without a restriction on the exponents of the input. -/
theorem tail_count {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (h : powerSum m ≡ m.totient [MOD m]) {y u : ℝ} (hy : 0 < y)
    (hlo : ∑ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y), (1:ℝ)/p ≤ u) :
    y*(9207/5000-u) < (m.primeFactors.filter (fun p : ℕ => y < (p:ℝ))).card := by
  let S := m.primeFactors
  let T := S.filter fun p : ℕ => y < (p:ℝ)
  have hsplit : (∑ p ∈ S.filter (fun p : ℕ => (p:ℝ) ≤ y), (1:ℝ)/p) +
      (∑ p ∈ T, (1:ℝ)/p) = ∑ p ∈ S, (1:ℝ)/p := by
    simpa [T,not_le] using sum_filter_add_sum_filter_not S (fun p : ℕ => (p:ℝ) ≤ y)
      (fun p => (1:ℝ)/p)
  have hupper : y*(∑ p ∈ T, (1:ℝ)/p) ≤ (T.card:ℝ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ T, (1:ℝ) := ?_
      _ = _ := by simp
    apply sum_le_sum
    intro p hp
    have hlt := (mem_filter.mp hp).2
    change y < (p:ℝ) at hlt
    rw [mul_one_div]
    exact ((div_le_one (hy.trans hlt)).mpr hlt.le)
  have he := mass_lower hm hc h
  change 9207/5000 < ∑ p ∈ S, (1:ℝ)/p at he
  have ht : 9207/5000-u < ∑ p ∈ T, (1:ℝ)/p := by linarith only [hsplit,hlo,he]
  exact (mul_lt_mul_of_pos_left ht hy).trans_le hupper

/-- Each positive integer through P² is divisible by at most one distinct
prime at least P. Each interval [3k,3k+2] contains at most one prime above 3. -/
theorem square_interval_mass (S : Finset ℕ) (P : ℕ) (hP : 5 ≤ P)
    (hs : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p ≤ P^2) :
    (∑ p ∈ S, (1:ℝ)/p) ≤ 4/3 := by
  let X := P^2
  let multiples (p : ℕ) := (range X).filter (fun x => p ∣ x+1)
  have dis : (↑S : Set ℕ).PairwiseDisjoint multiples := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro x hxp hxq
    obtain ⟨hx,hdp⟩ := mem_filter.mp hxp
    obtain ⟨_,hdq⟩ := mem_filter.mp hxq
    have hcop := (Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hpq
    have hh := Nat.le_of_dvd (show 0 < x+1 by omega) (hcop.mul_dvd_of_dvd_of_dvd hdp hdq)
    have hlarge : X < p*q := by
      have h1 := (hs p hp).2.1
      have h2 := (hs q hq).2.1
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · dsimp [X]; rw [sq]
        exact (Nat.mul_le_mul_right _ h1).trans_lt
          (Nat.mul_lt_mul_of_pos_left (h1.trans_lt hlt) (hs p hp).1.pos)
      · have hpgt := h2.trans_lt hgt
        dsimp [X]; rw [sq]
        exact (Nat.mul_le_mul_left P h2).trans_lt (Nat.mul_lt_mul_of_pos_right hpgt (hs q hq).1.pos)
    have hxlt := mem_range.mp hx
    omega
  have hcount : ∑ p ∈ S, X/p ≤ X := by
    have hcard := card_biUnion dis
    have hsub : S.biUnion multiples ⊆ range X := by
      intro x hx
      obtain ⟨p,_,hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hx).1
    simpa [hcard, multiples, Nat.card_multiples] using card_le_card hsub
  have hres (p) (hp : p ∈ S) : p%2=1 ∧ p%3≠0 := by
    have hl := (hs p hp).2.1
    refine ⟨Nat.odd_iff.mp ((hs p hp).1.odd_of_ne_two (by omega)), ?_⟩
    intro h
    have hd := (Nat.dvd_prime (hs p hp).1).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hsize : S.card ≤ X/3 := by
    have hh : S.card ≤ (Icc 1 (X/3)).card := by
      apply card_le_card_of_injOn (fun p : ℕ => p/3)
      · intro p hp
        have h1 := (hs p hp).2.1
        have h2 : p ≤ X := (hs p hp).2.2
        change p/3 ∈ Icc 1 (X/3)
        exact mem_Icc.mpr ⟨by omega,Nat.div_le_div_right h2⟩
      · intro p hp q hq hpq
        have := hres p hp; have := hres q hq
        dsimp at hpq
        omega
    simpa using hh
  have hround (p) (hp : p ∈ S) : (X:ℝ)*(1/(p:ℝ)) ≤ ((X/p:ℕ):ℝ)+1 := by
    rw [mul_one_div]
    have pp := (hs p hp).1.pos
    apply (div_le_iff₀ (by exact_mod_cast pp)).mpr
    have hl := Nat.mod_lt X pp
    have he := Nat.mod_add_div X p
    exact_mod_cast (show X ≤ (X/p+1)*p by nlinarith only [hl,he])
  have hre : (X:ℝ)*(∑ p ∈ S,(1:ℝ)/p) ≤ (X:ℝ)+S.card := by
    rw [mul_sum]
    apply (sum_le_sum hround).trans
    rw [sum_add_distrib, ← Nat.cast_sum]
    simpa using add_le_add_right (show ((∑ p ∈ S,X/p:ℕ):ℝ) ≤ X by exact_mod_cast hcount) (S.card:ℝ)
  have hh : 3*S.card ≤ X := by omega
  have hh' : (3:ℝ)*S.card ≤ X := by exact_mod_cast hh
  have hx : 0 < X := by dsimp [X]; positivity
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  apply le_of_mul_le_mul_left (a := (X:ℝ)) _ hx'
  linarith only [hre,hh']

/-- Arbitrary exponents and arbitrarily many factors are allowed.
More than half of P² distinct prime factors must lie above P². -/
theorem many_above_square {m P : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (h : powerSum m ≡ m.totient [MOD m]) (hP : 5 ≤ P)
    (hmin : ∀ p ∈ m.primeFactors, P ≤ p) :
    P^2 < 2*(m.primeFactors.filter (fun p => P^2 < p)).card := by
  let X := P^2
  have hx : 0 < X := by dsimp [X]; positivity
  have hlo := square_interval_mass (m.primeFactors.filter fun p => p ≤ X) P hP
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      hmin p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hh := tail_count hm hc h (y := (X:ℝ)) (u := 4/3) (by exact_mod_cast hx)
    (by simpa using hlo)
  simp only [Nat.cast_lt] at hh
  have hpos : (0:ℝ) < X := by exact_mod_cast hx
  exact_mod_cast (show (X:ℝ) < 2*((m.primeFactors.filter (fun p => X<p)).card:ℝ) by
    linarith only [hh,hpos])

/-- Arithmetic transfer at the 6.3-power cutoff. The analytic estimate
H(y)-H(P-) ≤ log(6.3)+1/20000 for the admissible primes is supplied separately. -/
theorem count_at_harmonic_bound {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (h : powerSum m ≡ m.totient [MOD m]) {y : ℝ} (hy : 0 < y)
    (hlo : ∑ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y), (1:ℝ)/p ≤
      Real.log (63/10) + 1/20000) :
    y < 1250*((m.primeFactors.filter (fun p : ℕ => y < (p:ℝ))).card:ℝ) := by
  have hlog : Real.log (63/10) < (36811:ℝ)/20000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have hh := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 36811/20000 by norm_num) 13
    apply lt_of_lt_of_le _ hh
    norm_num [sum_range_succ,Nat.factorial]
  have hh := tail_count hm hc h hy hlo
  nlinarith only [hh, mul_lt_mul_of_pos_left hlog hy]

end OrdowskiResta.PrimeFactorRange
#print axioms OrdowskiResta.PrimeFactorRange.mass_lower
#print axioms OrdowskiResta.PrimeFactorRange.tail_count
#print axioms OrdowskiResta.PrimeFactorRange.many_above_square
#print axioms OrdowskiResta.PrimeFactorRange.count_at_harmonic_bound

namespace OrdowskiResta.PrimeFactorRange
open Finset RadicalResidue

/-- The original equivalence holds if at most P²/2 distinct prime factors
exceed P², where P is the least prime factor. -/
theorem square_range_iff (m : ℕ) (hm : 0 < m)
    (hs : 2*(m.primeFactors.filter (fun q => m.minFac^2 < q)).card ≤ m.minFac^2) :
    (m = 1 ∨ IsPrimePow m) ↔ (∑ k ∈ range m, k^m.totient) % m = m.totient % m := by
  constructor
  · rintro (rfl | hh)
    · simp
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hh
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    simpa only [mul_one,Nat.ModEq] using
      (localSum p i 1 hp (by decide) (by simp)).mpr (by simp [Nat.ModEq])
  · intro he
    by_contra! hn
    have hcard := one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ m)).mp hn.2)
    let P := m.minFac
    have hP : P.Prime := Nat.minFac_prime hn.1
    by_cases hbig : 5 ≤ P
    · exact (Nat.not_lt_of_ge hs) (many_above_square hm hcard he hbig
        (fun p hp => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
          (Nat.dvd_of_mem_primeFactors hp)))
    · have hsmall : P ≤ 3 := by
        interval_cases P <;> norm_num at *
      have hP2 : P^2 ≤ 9 := by nlinarith [Nat.pow_le_pow_left hsmall 2]
      let X := P^2
      have hx : 0 < X := by exact pow_pos hP.pos _
      have hs1 : m.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ X) ⊆ {2,3,5,7} := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        have hlim : p ≤ X := by exact_mod_cast (mem_filter.mp hp).2
        change P^2 ≤ 9 at hP2
        have : p ≤ 9 := hlim.trans hP2
        interval_cases p <;> norm_num at *
      have hsum : ∑ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ X), (1:ℝ)/p ≤ 4/3 := by
        apply (sum_le_sum_of_subset_of_nonneg hs1 (fun _ _ _ => by positivity)).trans
        norm_num [Finset.sum_insert]
      have hh := tail_count hm hcard he (y := (X:ℝ)) (by exact_mod_cast hx) hsum
      simp only [Nat.cast_lt] at hh
      change 2*(m.primeFactors.filter (fun p => X<p)).card ≤ X at hs
      have hs' : 2*((m.primeFactors.filter (fun p => X<p)).card:ℝ) ≤ X := by exact_mod_cast hs
      have hx' : (0:ℝ) < X := by exact_mod_cast hx
      linarith only [hh,hs',hx']

end OrdowskiResta.PrimeFactorRange
#print axioms OrdowskiResta.PrimeFactorRange.square_range_iff

/-!
## Written analytic deductions

Prime factors of a hypothetical Ordowski–Resta counterexample

Let S be the set of distinct prime factors of a counterexample, P=min S, and Y=P^(63/10). Then more than Y/1250 members of S exceed Y. This statement allows arbitrary exponents and arbitrarily many prime factors. The proofs of the harmonic mass lower bound and the transfer from an interval bound to a count are in Lean. The explicit estimates over primes in the argument below are used as published mathematical theorems.

Write s=sum_{p in S}1/p. The squarefree support reduction gives an integer s+prod_{p in S}(1-1/p) strictly greater than 1. Consequently s+exp(-s)>=2. This function is increasing for s>=0. At b=9207/5000 its value is below 2, as (2-b) times the sum of b^j/j! from j=0 to 9 exceeds 1 by exact rational arithmetic. Thus s>1.8414. The local test at each r in S gives prod_{p≠r}p = prod_{p≠r}(p-1) mod r. In particular no two different members satisfy r | p-1, and P cannot be 2.

Let H(x)=sum_{p<=x, p prime}1/p, and let B denote the Meissel–Mertens constant. Rosser and Schoenfeld (4.7) gives H(P-) >= log log P+B for 1<P<=10^8 by taking the left limit. Dusart, Theorem 5.6, gives |H(x)-log log x-B| <= 1/(5 log^3 x) for x>=2278383. Throughout, log means the natural logarithm.

For 23<=P<=10^8 we have log P>3 and Y>2278383. Thus H(Y)-H(P-) <= log(6.3)+1/(5*18^3). For P>10^8 use Dusart also at the lower endpoint by a left limit. Since log P>18, the sum of the two errors is at most 1/(5*18^3)+1/(5*108^3)<1/20000.

For P in {3,5,7,11,13,17,19} respectively, the prime r in {7,11,29,23,53,103,191} respectively lies in [P,Y] and satisfies P | r-1, so it is absent. Rosser and Schoenfeld (3.18) applies at Y>=286, with upper error 1/(2 log^2 Y). For P=3, log Y>6 so the omitted 1/7 exceeds this error. For P>=5, log Y>10 and r<=191, so the omitted 1/r again exceeds it. The total contribution through Y in this case is at most log(6.3).

In all cases the contribution from S through Y is at most log(6.3)+1/20000. The inequality log(6.3)<36811/20000 follows by the exponential Taylor polynomial through degree 12, checked in Lean. It leaves more than 1/1250 of reciprocal mass above Y. Each of those primes contributes less than 1/Y, as claimed.

Sources: J. Barkley Rosser and Lowell Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois J. Math. 6 (1962), equations (3.18) and (4.7), https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf. Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), Theorem 5.6, https://doi.org/10.1007/s11139-016-9839-4.

A further bound from the exclusion p does not divide q-1

For sufficiently large least prime P, every counterexample has more than P^7/50 prime factors above P^7. The argument below also gives more than P^(29/4)/500 factors above P^(29/4) for sufficiently large P. These are asymptotic analytic deductions. They supply no numerical transition point.

Fix d=7 or 29/4. Uniformly for subsets S of the primes in [P,P^d] with no distinct p,q satisfying p | q-1, their reciprocal mass has upper limit at most
    log d - L^2/2 + L^3/6,   L=log(d/4),
as P tends to infinity. The upper bounds are 1.818535 and 1.839220 respectively, rounded upwards. The full support of a counterexample has mass greater than 1.8414. The two counting conclusions follow.

To prove the estimate, write delta for the reciprocal mass of omitted primes in [P,P^(d/4)]. These primes lie below P^4. For a fixed subinterval [t,t'] of [4,d] select earlier primes in S through P^a with 1<a<t/4. Skip the first subinterval abutting 4, whose width can be taken arbitrarily small. In the later bin (P^t,P^t'] each prime congruent to 1 modulo at least one of the selected primes is missing. Give each prime reciprocal weight. The first two terms of inclusion-exclusion bound that missing mass below by
    log(t'/t) (W-W^2/2) + o(1),  W=sum_selected 1/(p-1).
Indeed the moduli in the first term are the primes p and in the second the pair products pp'. Each pair product occurs once and is <=P^(2a). This is below (P^t)^(1/2-epsilon) for a fixed positive epsilon. The Bombieri–Vinogradov theorem in the prime-counting form and partial summation give, over both sets of moduli together, o(1) total absolute error from replacing each progression mass by log(t'/t)/phi(modulus). Explicitly, use the theorem at every x in [P^t,P^t'] with error O(x/log^3 x), and weight its endpoint errors by 1/x and its integral by dx/x^2. The integral of the total error tends to zero. This controls every choice of the selected primes. The pair-density sum is at most W^2/2.

Mertens' theorem gives log(a)-delta+o(1) <= W <= log(a)+o(1), since the difference between 1/(p-1) and 1/p sums to O(1/P). The function F(w)=w-w^2/2 is increasing and 1-Lipschitz on [0,1], which contains these masses for large P. Thus the later-bin loss is at least log(t'/t)(F(log a)-delta)+o(1). Sum over a finite partition and add the disjoint earlier loss delta. The coefficient of delta is nonnegative because L<1. First take the upper limit as P grows for this fixed partition, then let a approach t/4 and let the mesh tend to zero. The missing mass is at least the integral of F(log(t/4)) dt/t from 4 to d, which is L^2/2-L^3/6. The full interval has reciprocal mass log d+o(1), yielding the claim.

The progression estimate used here is the classical unconditional Bombieri–Vinogradov theorem. See Dimitris Koukoulopoulos, The Distribution of Prime Numbers, Chapter 26, prime-counting form, https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf, and Kiran Kedlaya, Analytic Number Theory, Theorem 17.1, https://kskedlaya.org/ant/chap-bombieri.html.
-/

/-!
## Counting nontrivial co-Giuga numbers

Theorem `OrdowskiResta.SparseCount.all_two_thirds` gives an absolute upper
bound of order x^(2/3) log^6(2x) for all original exceptions through x,
including all prime exponents. A nontrivial co-Giuga number here has at
least two distinct prime divisors and satisfies the given power sum.
Erick Wong gave the support criterion in his 1997 thesis, section 2.5.2.
`BothEnds.middle_failures` and `DeletionGaps.gcd_gap_dvd` record separate
constraints on attempts to rule out an individual counterexample.
-/

namespace OrdowskiResta.BothEnds
open PrimeExtensions RadicalResidue

private def Data (n a b : ℕ) : Prop :=
  n.totient = a ∧ testSum n = b

private theorem data_step {n a b p : ℕ} (prev : Data n a b)
    (hn : 0 < n) (hp : p.Prime) (hc : p.Coprime n) :
    Data (p*n) ((p-1)*a) (p*b+(n-a)) := by
  obtain ⟨ht, hs⟩ := prev
  constructor
  · rw [Nat.totient_mul hc, Nat.totient_prime hp, ht]
  · rw [insert_testSum n p hn hp hc, hs, ht]

private theorem data_values {n a b p n' a' b' : ℕ} (prev : Data n a b)
    (hn : 0 < n) (hp : p.Prime) (hc : p.Coprime n)
    (en : p*n=n') (ea : (p-1)*a=a') (eb : p*b+(n-a)=b') : Data n' a' b' :=
  en ▸ ea ▸ eb ▸ data_step prev hn hp hc

private theorem data_one : Data 1 1 1 := by
  simp [Data, testSum, complementarySum]

private theorem data5 : Data 5 4 5 :=
  data_values (p := 5) (n := 1) (a := 1) (b := 1) data_one
    (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem data35 : Data 35 24 36 :=
  data_values (p := 7) (n := 5) (a := 4) (b := 5) data5
    (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem data34405 : Data 34405 23568 35399 :=
  data_values (p := 983) (n := 35) (a := 24) (b := 36) data35
    (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem data39668965 : Data 39668965 27150336 40825884 :=
  data_values (p := 1153) (n := 34405) (a := 23568) (b := 35399) data34405
    (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem example_data : Data 52323364835 35784142848 53861859625 :=
  data_values (p := 1319) (n := 39668965) (a := 27150336) (b := 40825884) data39668965
    (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem test_at {n a b d : ℕ} (h : Data n a b) (hn : 0 < n) (hd : d ∣ n) :
    (powerSum n ≡ n.totient [MOD d]) ↔ d ∣ b := by
  rw [local_test hn hd, h.2]

/-- The smallest two and the largest prime pass the original test.
Both middle primes fail, even though both are within a factor two of the largest. -/
theorem middle_failures :
    let m := 52323364835
    (powerSum m ≡ m.totient [MOD 5*7*1319]) ∧
      ¬ (powerSum m ≡ m.totient [MOD 983]) ∧
      ¬ (powerSum m ≡ m.totient [MOD 1153]) := by
  intro m
  exact ⟨(test_at (d := 5*7*1319) example_data (by decide) (by decide)).2 (by decide),
    (test_at (d := 983) example_data (by decide) (by decide)).not.mpr (by decide),
    (test_at (d := 1153) example_data (by decide) (by decide)).not.mpr (by decide)⟩

end OrdowskiResta.BothEnds
#print axioms OrdowskiResta.BothEnds.middle_failures

namespace OrdowskiResta.DeletionGaps
open Finset

def shiftProd (S : Finset ℕ) := ∏ q ∈ S, (q-1)
def gap (S : Finset ℕ) (p : ℕ) := (kernelProd (S.erase p) - shiftProd (S.erase p))/p

private theorem shift_le (S : Finset ℕ) : shiftProd S ≤ kernelProd S :=
  prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le ..)

private theorem support_local {m : ℕ} (hm : 0 < m)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) (p : ℕ) (hp : p ∈ m.primeFactors) :
    kernelProd (m.primeFactors.erase p) ≡ shiftProd (m.primeFactors.erase p) [MOD p] := by
  apply OMA.R_oeis_a000961_R1_H2_R1.local_support m p hm hp
  intro q e t hq hqt hh
  subst m
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  exact (localSum q e t hq ht hqt).mp (Nat.ModEq.of_dvd (dvd_mul_right _ _) he)

private theorem product_normal (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hl : ∀ p ∈ S, kernelProd (S.erase p) ≡ shiftProd (S.erase p) [MOD p]) :
    (kernelProd S).Coprime (shiftProd S) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have hpr := hs p hp
  have hpc : p.Coprime (kernelProd (S.erase p)) := Nat.coprime_prod_right_iff.mpr
    (fun q hq => (Nat.coprime_primes hpr (hs q (mem_of_mem_erase hq))).mpr (mem_erase.mp hq).1.symm)
  have hpa : p.Coprime (shiftProd (S.erase p)) := hpr.coprime_iff_not_dvd.mpr
    (fun hd => (hpr.coprime_iff_not_dvd.mp hpc) (((hl p hp).dvd_iff dvd_rfl).mpr hd))
  have hfac : (p-1)*shiftProd (S.erase p) = shiftProd S := mul_prod_erase S (fun q => q-1) hp
  rw [← hfac, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_self_sub_right hpr.one_le).mpr (Nat.coprime_one_right _),hpa⟩

theorem mul_gap (S : Finset ℕ) (p : ℕ) (hl : kernelProd (S.erase p) ≡ shiftProd (S.erase p) [MOD p]) :
    p*gap S p = kernelProd (S.erase p) - shiftProd (S.erase p) :=
  Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' (shift_le _)).mp hl.symm)

/-- Every cofactor is the value at its prime of one linear polynomial,
after clearing the denominator p²(p-1). -/
theorem gap_linear (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hp1 : 1 ≤ p)
    (hl : kernelProd (S.erase p) ≡ shiftProd (S.erase p) [MOD p]) :
    p^2*(p-1)*gap S p + kernelProd S = (kernelProd S-shiftProd S)*p := by
  have hn : p * kernelProd (S.erase p) = kernelProd S := mul_prod_erase S id hp
  have ha : (p-1)*shiftProd (S.erase p) = shiftProd S := mul_prod_erase S (fun q => q-1) hp
  have hg := mul_gap S p hl
  zify [hp1,shift_le] at hn ha hg ⊢
  linear_combination (p:ℤ)*(p-1)*hg + ((p:ℤ)-1)*hn - (p:ℤ)*ha

private theorem common_divisor (N C p q g h d : ℕ) (hCN : C.Coprime N)
    (hg : g*a+N = C*p) (hh : h*b+N=C*q) (hdg : d ∣ g) (hdh : d ∣ h) :
    d ∣ q-p := by
  have hgp : C*p ≡ N [MOD d] := by
    rw [← hg]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdg a)).add_right N
  have hhq : C*q ≡ N [MOD d] := by
    rw [← hh]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdh b)).add_right N
  have hcd : d.Coprime C := by
    by_contra hc
    obtain ⟨l,hl,hld,hlC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hlN := (hgp.dvd_iff hld).mp (dvd_mul_of_dvd_left hlC p)
    exact (Nat.not_coprime_of_dvd_of_dvd hl.one_lt hlC hlN) hCN
  have hv := (hgp.trans hhq.symm).dvd'
  rw [← Nat.mul_sub] at hv
  exact hcd.dvd_of_dvd_mul_left hv

/-- A shared prime power in two cofactor gaps divides the difference of the
omitted primes. This holds on the support of the original congruence. -/
theorem gcd_gap_dvd {m : ℕ} (hm : 0 < m) (he : RadicalResidue.powerSum m ≡ m.totient [MOD m])
    {p q : ℕ} (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) :
    (gap m.primeFactors p).gcd (gap m.primeFactors q) ∣ q-p := by
  let S := m.primeFactors
  have hl := support_local hm he
  have hnorm := product_normal S (fun _ h => Nat.prime_of_mem_primeFactors h) hl
  have hC := (Nat.coprime_self_sub_left (shift_le S)).mpr hnorm.symm
  have hp' := gap_linear S hp (Nat.prime_of_mem_primeFactors hp).one_le (hl p hp)
  have hq' := gap_linear S hq (Nat.prime_of_mem_primeFactors hq).one_le (hl q hq)
  exact common_divisor _ _ p q _ _ _ hC (by simpa only [mul_comm (p^2*(p-1))] using hp')
    (by simpa only [mul_comm (q^2*(q-1))] using hq') (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

private theorem high_power {g R : ℕ} (L : Finset ℕ) (hR : 1 ≤ R) (hg : R^L.card < g)
    (hL : g.primeFactors ⊆ L) : ∃ l ∈ L, R < l^(g.factorization l) ∧ l^(g.factorization l) ∣ g := by
  have hg0 : g ≠ 0 := by omega
  have he := Nat.prod_primeFactors_pow_factorization hg0
  by_contra! hn
  have hle (l) (hl : l ∈ g.primeFactors) : l^(g.factorization l) ≤ R := by
    have hd : l^(g.factorization l) ∣ g := (dvd_prod_of_mem (fun j => j^(g.factorization j)) hl).trans (dvd_of_eq he.symm)
    by_contra! h; exact hn l (hL hl) h hd
  have hprod := prod_le_prod (fun l (_ : l ∈ g.primeFactors) => Nat.zero_le (l^(g.factorization l))) hle
  rw [← he,prod_const] at hprod
  exact (not_lt_of_ge (hprod.trans (Nat.pow_le_pow_right hR (card_le_card hL)))) hg

private theorem smooth_small_count (U L : Finset ℕ) {g : ℕ → ℕ} {R : ℕ} (hR : 1 ≤ R)
    (hs : ∀ p ∈ U, p ≤ R ∧ R^L.card < g p ∧ (g p).primeFactors ⊆ L)
    (hspace : ∀ p ∈ U, ∀ q ∈ U, (g p).gcd (g q) ∣ q-p) :
    U.card ≤ L.card := by
  classical
  have hex (p) (hp : p ∈ U) := high_power L hR (hs p hp).2.1 (hs p hp).2.2
  choose! f hf hpower hdvd using hex
  apply card_le_card_of_injOn f hf
  intro p hp q hq he
  change p ∈ U at hp
  change q ∈ U at hq
  have pair {i j} (hi : i ∈ U) (hj : j ∈ U) (heq : f i = f j) (hlt : i < j) : False := by
    let l := f i
    let a := (g i).factorization l
    let b := (g j).factorization l
    have hd1 : l^a ∣ g i := hdvd i hi
    have hd2 : l^b ∣ g j := by simpa [l,b,heq] using hdvd j hj
    have h1 : R < l^a := hpower i hi
    have h2 : R < l^b := by simpa [l,b,heq] using hpower j hj
    have hlt' := (hs j hj).1
    have he' : l^(min a b) ∣ j-i := (Nat.dvd_gcd
      ((pow_dvd_pow l (min_le_left ..)).trans hd1)
      ((pow_dvd_pow l (min_le_right ..)).trans hd2)).trans (hspace i hi j hj)
    have hz := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) he'
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at hz; omega
    · rw [min_eq_right hab] at hz; omega
  exact le_antisymm (le_of_not_gt (pair hq hp he.symm)) (le_of_not_gt (pair hp hq he))

private theorem erased_cototient_bound (S : Finset ℕ) {p r : ℕ} (hr : r ∈ S.erase p)
    (hr1 : 1 ≤ r) :
    kernelProd ((S.erase p).erase r) ≤ kernelProd (S.erase p)-shiftProd (S.erase p) := by
  have hn : r*kernelProd ((S.erase p).erase r) = kernelProd (S.erase p) :=
    mul_prod_erase _ id hr
  have ha : (r-1)*shiftProd ((S.erase p).erase r) = shiftProd (S.erase p) :=
    mul_prod_erase _ (fun q => q-1) hr
  have hmul := Nat.mul_le_mul_left (r-1) (shift_le ((S.erase p).erase r))
  rw [ha] at hmul
  have hsum : (r-1)*kernelProd ((S.erase p).erase r)+kernelProd ((S.erase p).erase r) =
      kernelProd (S.erase p) := by rwa [← Nat.succ_mul, show (r-1).succ = r by omega]
  omega

private theorem large_gap {S H U : Finset ℕ} {R h : ℕ} (hR : 1 ≤ R)
    (hpr : ∀ p ∈ S, p.Prime) (hUS : U ⊆ S) (hHS : H ⊆ S) (hcU : 2 ≤ U.card)
    (hUL : ∀ p ∈ U, p ≤ R) (hHU : ∀ q ∈ H, R < q) (hcH : h+1 ≤ H.card)
    (hl : ∀ p ∈ S, kernelProd (S.erase p) ≡ shiftProd (S.erase p) [MOD p]) :
    ∀ p ∈ U, R^h < gap S p := by
  intro p hp
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (U.erase p).card by rw [card_erase_of_mem hp]; omega)
  have hrS : r ∈ S.erase p := mem_erase.mpr ⟨(mem_erase.mp hr).1,hUS (mem_of_mem_erase hr)⟩
  have hS : H ⊆ (S.erase p).erase r := by
    intro q hq
    have htr := hUL r (mem_of_mem_erase hr); have htp := hUL p hp; have hqR := hHU q hq
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hHS hq⟩⟩
  have hprod := Nat.le_of_dvd (show 0 < kernelProd ((S.erase p).erase r) from
    prod_pos fun q hq => (hpr q (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    (prod_dvd_prod_of_subset _ _ id hS)
  have hlower : R^H.card < kernelProd H := by
    rw [← prod_const]
    apply Finset.prod_lt_prod_of_nonempty
    · intro _ _; exact hR
    · exact hHU
    · exact card_pos.mp (by omega)
  have he := (Nat.pow_le_pow_right hR hcH).trans_lt hlower
  have hf := erased_cototient_bound S hrS (hpr _ (hUS (mem_of_mem_erase hr))).one_le
  have hh : R^h * p < p*gap S p := by
    rw [mul_gap S p (hl p (hUS hp))]
    exact (Nat.mul_le_mul_left _ (hUL p hp)).trans_lt ((pow_succ R h) ▸ he |>.trans_le (hprod.trans hf))
  rw [mul_comm p] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

/-- If h≥1 primes are prescribed, at most 2h+1 deletion cofactors of a
solution are composed entirely of those primes. -/
theorem smooth_gap_count {m : ℕ} (hm : 0 < m) (he : RadicalResidue.powerSum m ≡ m.totient [MOD m])
    (L : Finset ℕ) (hne : L.Nonempty) :
    (m.primeFactors.filter (fun p => (gap m.primeFactors p).primeFactors ⊆ L)).card ≤
      2*L.card+1 := by
  classical
  let S := m.primeFactors
  let V := S.filter fun p => (gap S p).primeFactors ⊆ L
  change V.card ≤ 2*L.card+1
  by_contra! h
  have hpos := card_pos.mpr hne
  let i : Fin V.card := ⟨L.card, by omega⟩
  let f := V.orderEmbOfFin rfl
  let R := f i
  let U := (Iic i).map f.toEmbedding
  let H := (Ioi i).map f.toEmbedding
  have hU : U.card = L.card+1 := by simp [U,Fin.card_Iic,i]
  have hH : L.card+1 ≤ H.card := by simp only [H,card_map,Fin.card_Ioi,i]; omega
  have hf (j : Fin V.card) : f j ∈ V := V.orderEmbOfFin_mem rfl j
  have hUS (p) (hp : p ∈ U) : p ∈ V ∧ p ≤ R := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hp
    exact ⟨hf j,f.monotone (mem_Iic.mp hj)⟩
  have hHS (p) (hp : p ∈ H) : p ∈ S ∧ R < p := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hp
    exact ⟨(mem_filter.mp (hf _)).1,f.strictMono (mem_Ioi.mp hj)⟩
  have hR : 1 ≤ R := (Nat.prime_of_mem_primeFactors (mem_filter.mp (hf i)).1).one_le
  have hsub : U ⊆ S := fun p hp => (mem_filter.mp (hUS p hp).1).1
  have hg := large_gap hR (fun p hp => Nat.prime_of_mem_primeFactors hp) hsub
    (fun p hp => (hHS p hp).1) (by omega) (fun p hp => (hUS p hp).2)
    (fun p hp => (hHS p hp).2) hH (support_local hm he)
  have hbound := smooth_small_count U L (g := gap S) hR
    (fun p hp => ⟨(hUS p hp).2,hg p hp,(mem_filter.mp (hUS p hp).1).2⟩)
    (fun _ hp _ hq => gcd_gap_dvd hm he (hsub hp) (hsub hq))
  omega

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.gcd_gap_dvd
#print axioms OrdowskiResta.DeletionGaps.smooth_gap_count

namespace OrdowskiResta.DeletionGaps
open Finset
private theorem density_identity (T : Finset ℕ) (hpr : ∀ r ∈ T, r.Prime) :
    Shifted.unitDensity T * (kernelProd T : ℚ) = shiftProd T := by
  unfold Shifted.unitDensity kernelProd shiftProd
  push_cast
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro r hr
  have hr0 : (r:ℚ) ≠ 0 := by exact_mod_cast (hpr r hr).ne_zero
  rw [Nat.cast_sub (hpr r hr).one_le, Nat.cast_one]
  field_simp

private theorem erase_two_density {m : ℕ} (hm : 0 < m) (he : RadicalResidue.powerSum m ≡ m.totient [MOD m])
    {p q : ℕ} (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hpq : p<q) :
    let T := (m.primeFactors.erase p).erase q
    shiftProd T < kernelProd T - shiftProd T := by
  intro T
  let S := m.primeFactors
  have hpr (r) (hr : r ∈ S) := Nat.prime_of_mem_primeFactors hr
  have hT (r) (hr : r ∈ T) := hpr r (mem_of_mem_erase (mem_of_mem_erase hr))
  have hc := one_lt_card_iff_nontrivial.mpr (show (S : Set ℕ).Nontrivial from ⟨p,hp,q,hq,hpq.ne⟩)
  have hmass := PrimeFactorRange.mass_lower hm hc he
  have hmass' : (9207:ℚ)/5000 < Shifted.reciprocalMass S := by
    have hh : (9207:ℝ)/5000 < ((Shifted.reciprocalMass S : ℚ) : ℝ) := by
      simpa [Shifted.reciprocalMass,S] using hmass
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hh
  have hadd : Shifted.reciprocalMass T + 1/q + 1/p = Shifted.reciprocalMass S := by
    unfold Shifted.reciprocalMass; dsimp [T,S]
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hpq.ne.symm,hq⟩),sum_erase_add _ _ hp]
  have hp2 := (hpr p hp).two_le
  have hq3 : 3≤q := by omega
  have hrp : (1:ℚ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp2)
  have hrq : (1:ℚ)/q ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq3)
  have htm : 1 < Shifted.reciprocalMass T := by linarith
  have hDI := Shifted.density_mass_ineq T hT
  have hden : 0 < Shifted.unitDensity T := prod_pos fun r hr => by
    rw [sub_pos, div_lt_one (by exact_mod_cast (hT r hr).pos)]
    exact_mod_cast (hT r hr).one_lt
  have hhalf : Shifted.unitDensity T * 2 < 1 := by nlinarith [mul_lt_mul_of_pos_left htm hden]
  have hn : 0 < kernelProd T := prod_pos fun r hr => (hT r hr).pos
  have hZ := mul_lt_mul_of_pos_right hhalf (show (0:ℚ) < kernelProd T by exact_mod_cast hn)
  have hA := density_identity T hT
  have hT2 : (2:ℚ)*shiftProd T < kernelProd T := by linarith only [hZ,hA]
  have ht : 2*shiftProd T < kernelProd T := by exact_mod_cast hT2
  omega

private theorem two_gaps_eq (S : Finset ℕ) {p q : ℕ} (_hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) (hq1 : 1 ≤ q) (hl : kernelProd (S.erase p) ≡ shiftProd (S.erase p) [MOD p]) :
    let T := (S.erase p).erase q
    p*gap S p = (kernelProd T-shiftProd T)*q + shiftProd T := by
  intro T
  have hqS : q ∈ S.erase p := mem_erase.mpr ⟨hne.symm,hq⟩
  have hn : q*kernelProd T = kernelProd (S.erase p) := mul_prod_erase _ id hqS
  have ha : (q-1)*shiftProd T = shiftProd (S.erase p) := mul_prod_erase _ (fun r => r-1) hqS
  have hg := mul_gap S p hl
  zify [hq1,shift_le] at hn ha hg ⊢
  linear_combination hg - hn + ha

/-- The quotient for deleting any prime below q exceeds q. In particular
the cofactors for all non-largest omissions exceed the entire support. -/
theorem gap_exceeds_larger_prime {m : ℕ} (hm : 0 < m)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) {p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hpq : p < q) :
    q < gap m.primeFactors p := by
  let S := m.primeFactors
  let T := (S.erase p).erase q
  let A := shiftProd T
  let C := kernelProd T-A
  have hpr (r) (hr : r ∈ S) := Nat.prime_of_mem_primeFactors hr
  have hc := one_lt_card_iff_nontrivial.mpr (show (S:Set ℕ).Nontrivial from ⟨p,hp,q,hq,hpq.ne⟩)
  have ho := Shifted.odd_of_two_prime_factors m hm hc he
  have hodd (r) (hr : r ∈ S) := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  have hAC : A < C := erase_two_density hm he hp hq hpq
  have hqp := two_gaps_eq S hp hq hpq.ne (hpr q hq).one_le (support_local hm he p hp)
  have hpq' := two_gaps_eq S hq hp hpq.ne.symm (hpr p hp).one_le (support_local hm he q hq)
  change p*gap S p = C*q+A at hqp
  dsimp only at hpq'
  have herase : (S.erase q).erase p = (S.erase p).erase q := by
    ext r; simp [and_left_comm]
  rw [herase] at hpq'
  change q*gap S q = C*p+A at hpq'
  have hCp : gap S q < C := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [hpq']
    nlinarith only [hAC,Nat.mul_le_mul_left C (show p+1≤q from hpq)]
  have hrel : p*(gap S p+C)=q*(gap S q+C) := by nlinarith only [hqp,hpq']
  have hd : p ∣ gap S q + C := ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq.ne).dvd_of_dvd_mul_left
    (show p ∣ q*(gap S q+C) from ⟨_, hrel.symm⟩)
  have hT (r) (hr : r ∈ T) := hpr r (mem_of_mem_erase (mem_of_mem_erase hr))
  have hTo (r) (hr : r ∈ T) := hodd r (mem_of_mem_erase (mem_of_mem_erase hr))
  have hnodd : Odd (kernelProd T) := prod_induction _ _ (fun _ _ => Odd.mul) odd_one hTo
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    have hh' : shiftProd T < kernelProd T-shiftProd T := hAC
    simp [hh,shiftProd,kernelProd] at hh'
  obtain ⟨t,ht⟩ := hne
  have hAe : Even A := by
    apply even_iff_two_dvd.mpr
    apply Dvd.dvd.trans _ (dvd_prod_of_mem (fun r => r-1) ht)
    obtain ⟨v,hv⟩ := hTo t ht
    exact ⟨v,by omega⟩
  have hCo : Odd C := (Nat.odd_sub (shift_le T)).mpr ⟨fun _ => hAe, fun _ => hnodd⟩
  have hqo : Odd (gap S q) := ((hCo.mul (hodd p hp)).add_even hAe).of_dvd_nat
    (show gap S q ∣ C*p+A from ⟨q, by rw [← hpq',mul_comm]⟩)
  have he2 := (hqo.add_odd hCo).two_dvd
  have hcop : (2:ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr (hodd p hp).not_two_dvd_nat
  have h2p := Nat.le_of_dvd (show 0 < gap S q+C by omega) (hcop.mul_dvd_of_dvd_of_dvd he2 hd)
  have hpc : p < C := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  rw [hqp]
  nlinarith only [Nat.mul_lt_mul_of_pos_right hpc (hpr q hq).pos, Nat.zero_le A]

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.gap_exceeds_larger_prime

namespace OrdowskiResta.DeletionGaps

/-- The quotients obtained by deleting non-largest divisors form a
divisibility antichain. In particular, two of them cannot both be
powers of the same prime. -/
theorem gaps_incomparable {m : ℕ} (hm : 0 < m) (he : RadicalResidue.powerSum m ≡ m.totient [MOD m])
    {p q r : ℕ} (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hr : r ∈ m.primeFactors)
    (hpq : p<q) (hqr : q<r) :
    ¬ gap m.primeFactors p ∣ gap m.primeFactors q ∧ ¬ gap m.primeFactors q ∣ gap m.primeFactors p := by
  have hd := gcd_gap_dvd hm he hp hq
  have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hpq) hd
  have hpgt := gap_exceeds_larger_prime hm he hp hq hpq
  have hqgt := gap_exceeds_larger_prime hm he hq hr hqr
  constructor
  · intro h
    rw [Nat.gcd_eq_left h] at hl
    omega
  · intro h
    rw [Nat.gcd_eq_right h] at hl
    omega

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.gaps_incomparable

namespace OrdowskiResta.DeletionGaps
open Finset

/-- Odd distinct denominators at least 2k+1 have bounded reciprocal square
sum. The proof sums 1/((2j+1)²-1) by telescoping. -/
private theorem odd_square_sum (S : Finset ℕ) (hs : ∀ p ∈ S, Odd p) (k : ℕ) (hk : 0 < k)
    (hmin : ∀ p ∈ S, 2*k+1 ≤ p) :
    (∑ p ∈ S, (1:ℚ)/(p:ℚ)^2) ≤ 1/(4*k) := by
  induction S using Finset.induction_on_min generalizing k with
  | empty => simp
  | insert p T hlt ih =>
    have hod := hs p (mem_insert_self ..)
    obtain ⟨j,hj⟩ := hod
    have hp := hmin p (mem_insert_self ..)
    have hjk : k≤j := by omega
    have hpT : p∉T := fun h => (hlt p h).false
    have hh := ih (fun q hq => hs q (mem_insert_of_mem hq)) (j+1) (by omega)
      (fun q hq => by
        have := hlt q hq
        obtain ⟨t,ht⟩ := hs q (mem_insert_of_mem hq)
        omega)
    rw [sum_insert hpT]
    apply (add_le_add_right hh _).trans
    have hjpos : (0:ℚ) < j := by exact_mod_cast (show 0<j by omega)
    have heq : (p:ℚ)=2*j+1 := by exact_mod_cast (show p=2*j+1 by omega)
    rw [heq, Nat.cast_add, Nat.cast_one]
    apply le_trans _ (one_div_le_one_div_of_le (a := (4:ℚ)*k) (by positivity)
      (show (4:ℚ)*k ≤ 4*j by exact_mod_cast Nat.mul_le_mul_left 4 hjk))
    field_simp
    nlinarith only [hjpos]

private theorem moment_pos {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) :
    let S := m.primeFactors
    let C := kernelProd S-shiftProd S
    (∑ p ∈ S, kernelProd (S.erase p)^2) < C^2 ∧ C^2 < (kernelProd S)^2 := by
  intro S C
  have hpr (p) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors hp
  have ho := Shifted.odd_of_two_prime_factors m hm hc he
  have hs (p) (hp : p ∈ S) := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hh := odd_square_sum S hs 1 (by decide) (fun p h => by
    have := (hpr p h).two_le; obtain ⟨k,hk⟩ := hs p h; omega)
  have hD : 0 < kernelProd S := prod_pos fun p hp => (hpr p hp).pos
  have hA : 0 < shiftProd S := prod_pos fun p hp => by have := (hpr p hp).two_le; omega
  have hm1 := PrimeFactorRange.mass_lower hm hc he
  have hm2 : (1:ℚ) < Shifted.reciprocalMass S := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    have hcast : ((Shifted.reciprocalMass S:ℚ):ℝ) = ∑ p ∈ S, (1:ℝ)/p := by simp [Shifted.reciprocalMass]
    rw [hcast]; linarith only [hm1]
  have hd := Shifted.density_mass_ineq S hpr
  have ha := density_identity S hpr
  have hu : 0 < Shifted.unitDensity S := prod_pos fun p hp => by
    apply sub_pos.mpr; rw [div_lt_one (by exact_mod_cast (hpr p hp).pos)]; exact_mod_cast (hpr p hp).one_lt
  have htwo : Shifted.unitDensity S*2 < 1 := by nlinarith only [hd,mul_lt_mul_of_pos_left hm2 hu]
  have hD' : (0:ℚ) < kernelProd S := by exact_mod_cast hD
  have hmul := mul_lt_mul_of_pos_right htwo hD'
  have hC : (kernelProd S:ℚ) < 2*C := by
    dsimp only [C]; rw [Nat.cast_sub (shift_le S)]; linarith only [hmul,ha]
  have hsq := mul_le_mul_of_nonneg_right hh (sq_nonneg (kernelProd S:ℚ))
  have hterm (p) (hp : p ∈ S) :
      (1:ℚ)/(p:ℚ)^2*(kernelProd S:ℚ)^2 = (kernelProd (S.erase p):ℚ)^2 := by
    have eq : p*kernelProd (S.erase p) = kernelProd S := mul_prod_erase _ id hp
    rw [← eq,Nat.cast_mul]
    field_simp [(show (p:ℚ) ≠ 0 by exact_mod_cast (hpr p hp).ne_zero)]
  rw [sum_mul, sum_congr rfl hterm] at hsq
  norm_num at hsq
  constructor
  · have hh' : (∑ p ∈ S, (kernelProd (S.erase p):ℚ)^2) < (C:ℚ)^2 := by
      nlinarith only [hsq, mul_self_lt_mul_self hD'.le hC]
    exact_mod_cast hh'
  · have hlt : C < kernelProd S := by dsimp only [C]; omega
    exact Nat.pow_lt_pow_left hlt (by decide)

private theorem local_square {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) {p : ℕ} (hp : p ∈ m.primeFactors) :
    let S := m.primeFactors
    let C := kernelProd S-shiftProd S
    p^2 ∣ C^2 - ∑ q ∈ S, kernelProd (S.erase q)^2 ↔ p ∣ gap S p := by
  intro S C
  have hpr := Nat.prime_of_mem_primeFactors hp
  let x := kernelProd (S.erase p)
  have hN : p*x = kernelProd S := mul_prod_erase _ id hp
  have hh := gap_linear S hp hpr.one_le (support_local hm he _ hp)
  have hlin : p*(p-1)*gap S p+x = C := by
    apply Nat.eq_of_mul_eq_mul_left hpr.pos
    dsimp only [C]
    rw [← hN] at hh ⊢
    nlinarith only [hh]
  have hx : p.Coprime x := Nat.coprime_prod_right_iff.mpr
    (fun q hq => (Nat.coprime_primes hpr (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))).mpr
      (mem_erase.mp hq).1.symm)
  have hsum : (∑ q ∈ S, kernelProd (S.erase q)^2) ≡ x^2 [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_sum, sum_eq_single_of_mem p hp]
    intro q hq hne
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    exact pow_dvd_pow_of_dvd (dvd_prod_of_mem id (mem_erase.mpr ⟨hne.symm,hp⟩)) 2
  have hpos := (moment_pos hm hc he).1
  have hlt := hpr.one_le
  have heq : C^2-x^2 = p*((p-1)*gap S p*(C+x)) := by
    have hxC : x≤C := by omega
    zify [Nat.pow_le_pow_left hxC 2] at *
    linear_combination -(C+x)*hlin
  have hu : p.Coprime (C+x) := by
    have hcc : C+x ≡ 2*x [MOD p] := by
      rw [← hlin]
      have h0 := (Nat.modEq_zero_iff_dvd.mpr (show p ∣ p*(p-1)*gap S p from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).add_right (x+x)
      simpa only [← Nat.add_assoc,zero_add,two_mul] using h0
    have hpOdd := (Shifted.odd_of_two_prime_factors m hm hc he).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact hpr.coprime_iff_not_dvd.mpr (fun hd => (hpr.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes hpr Nat.prime_two).mpr (by rintro rfl; norm_num at hpOdd) |>.mul_right hx))
      ((hcc.dvd_iff dvd_rfl).mp hd))
  have hpp := (Nat.coprime_self_sub_right hpr.one_le).mpr (Nat.coprime_one_right p)
  rw [← Nat.modEq_iff_dvd' hpos.le, show ((∑ q ∈ S, kernelProd (S.erase q)^2) ≡ C^2 [MOD p^2]) ↔
    x^2 ≡ C^2 [MOD p^2] from ⟨hsum.symm.trans, hsum.trans⟩,
    Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : x≤C) 2),heq,pow_two,
    Nat.mul_dvd_mul_iff_left hpr.pos]
  constructor
  · intro hd
    exact hpp.dvd_of_dvd_mul_left (hu.dvd_of_dvd_mul_right hd)
  · intro hd; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

end OrdowskiResta.DeletionGaps

namespace OrdowskiResta.DeletionGaps
open Finset

/-- Some support prime fails the second-order deletion congruence. -/
theorem exists_nonself_gap {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) :
    ∃ p ∈ m.primeFactors, ¬ p ∣ gap m.primeFactors p := by
  by_contra! h
  let S := m.primeFactors
  let C := kernelProd S - shiftProd S
  let W := C^2 - ∑ p ∈ S, kernelProd (S.erase p)^2
  have hd : (kernelProd S)^2 ∣ W := by
    unfold kernelProd
    rw [← prod_pow]
    refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hn => ?_) (fun p hp => (local_square hm hc he hp).mpr (h p hp))
    exact Nat.coprime_iff_isRelPrime.mp ((((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hn).pow_left _).pow_right _)
  obtain ⟨ha,hb⟩ := moment_pos hm hc he
  have ha' : 0<W := Nat.sub_pos_of_lt ha
  have hc' : W ≤ C^2 := Nat.sub_le .. 
  have hb' : C^2 < (kernelProd S)^2 := hb
  have := Nat.le_of_dvd ha' hd
  omega

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.exists_nonself_gap

namespace OrdowskiResta.DeletionGaps
open Finset

/-- The second moment divided by the product of the support. -/
def moment (S : Finset ℕ) :=
  ((kernelProd S - shiftProd S)^2 - ∑ q ∈ S, kernelProd (S.erase q)^2) / kernelProd S

private theorem moment_local' {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) {p : ℕ} (hp : p ∈ m.primeFactors) :
    let S := m.primeFactors
    let D := kernelProd S
    let C := D - shiftProd S
    let W := C^2 - ∑ q ∈ S, kernelProd (S.erase q)^2
    p^2 ∣ W+2*D*gap S p := by
  intro S D C W
  have hpr := Nat.prime_of_mem_primeFactors hp
  let x := kernelProd (S.erase p)
  have hN : p*x = D := mul_prod_erase _ id hp
  have hh := gap_linear S hp hpr.one_le (support_local hm he _ hp)
  have hlin : p*(p-1)*gap S p+x = C := by
    apply Nat.eq_of_mul_eq_mul_left hpr.pos
    change p*(p*(p-1)*gap S p+x) = p*(D-shiftProd S)
    change p^2*(p-1)*gap S p + D = (D-shiftProd S)*p at hh
    rw [← hN] at hh ⊢
    nlinarith only [hh]
  have hsum : (∑ q ∈ S, kernelProd (S.erase q)^2) ≡ x^2 [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_sum, sum_eq_single_of_mem p hp]
    intro q hq hne
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    exact pow_dvd_pow_of_dvd (dvd_prod_of_mem id (mem_erase.mpr ⟨hne.symm,hp⟩)) 2
  have hsumW : W + ∑ q ∈ S, kernelProd (S.erase q)^2 = C^2 :=
    Nat.sub_add_cancel (moment_pos hm hc he).1.le
  have hu : C^2+2*D*gap S p = x^2 + p^2*((p-1)^2*(gap S p)^2+2*x*gap S p) := by
    rw [← hlin,← hN]
    zify [hpr.one_le]
    ring
  have hd : (C^2+2*D*gap S p) ≡ x^2 [MOD p^2] := by
    rw [hu]
    simp
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' (∑ q ∈ S, kernelProd (S.erase q)^2)
  simpa only [zero_add, Nat.add_right_comm W (2*D*gap S p), hsumW] using hd.trans hsum.symm

theorem moment_certificate {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) :
    let S := m.primeFactors
    0 < moment S ∧ moment S + shiftProd S < kernelProd S ∧
      ∀ p ∈ S, p ∣ moment S + 2*gap S p := by
  intro S
  let D := kernelProd S
  let A := shiftProd S
  let C := D-A
  let W := C^2 - ∑ q ∈ S, kernelProd (S.erase q)^2
  have hpr (p) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors hp
  have hl (p) (hp : p ∈ S) : p^2 ∣ W+2*D*gap S p := moment_local' hm hc he hp
  have hd : D ∣ W := by
    apply Finset.prod_dvd_of_isRelPrime (fun p hp q hq hn => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hn))
    intro p hp
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) 2) _)).mpr
    exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hl p hp)
  have hW : D*moment S = W := Nat.mul_div_cancel' hd
  have hWpos : 0 < W := Nat.sub_pos_of_lt (moment_pos hm hc he).1
  have hD : 0 < D := prod_pos fun p hp => (hpr p hp).pos
  have hA : 0 < A := prod_pos fun p hp => by have := (hpr p hp).two_le; omega
  have hCA : C+A=D := Nat.sub_add_cancel (shift_le S)
  have hC : 0<C := by
    have h := (moment_pos hm hc he).1
    change _ < C^2 at h
    by_contra! hh
    rw [show C=0 by omega] at h
    simp at h
  have hHC : moment S < C := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [hW]
    exact (Nat.sub_le ..).trans_lt (by nlinarith only [Nat.mul_lt_mul_of_pos_right (by omega : C<D) hC] : C^2 < D*C)
  refine ⟨by by_contra! h; rw [show moment S=0 by omega,mul_zero] at hW; omega, by omega, ?_⟩
  intro p hp
  let x := kernelProd (S.erase p)
  have hN : p*x = D := mul_prod_erase _ id hp
  have hx : p.Coprime x := Nat.coprime_prod_right_iff.mpr
    (fun q hq => (Nat.coprime_primes (hpr p hp) (hpr q (mem_of_mem_erase hq))).mpr (mem_erase.mp hq).1.symm)
  have hh := hl p hp
  rw [← hW,show D*moment S + 2*D*gap S p = D*(moment S+2*gap S p) by ring, ← hN,pow_two,
    mul_assoc,Nat.mul_dvd_mul_iff_left (hpr p hp).pos] at hh
  exact hx.dvd_of_dvd_mul_left hh

/-- No integer at most half the kernel totient represents every deletion
gap modulo its own prime. -/
theorem no_small_common_residue {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) (t : ℕ)
    (ht : 2*t ≤ shiftProd m.primeFactors) :
    ∃ p ∈ m.primeFactors, ¬ gap m.primeFactors p ≡ t [MOD p] := by
  by_contra! h
  let S := m.primeFactors
  obtain ⟨hpos,hupper,hlocal⟩ := moment_certificate hm hc he
  have hd : kernelProd S ∣ moment S + 2*t := by
    apply Finset.prod_dvd_of_isRelPrime (fun p hp q hq hn => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hn))
    intro p hp
    exact (((h p hp).mul_left 2).add_left (moment S) |>.dvd_iff dvd_rfl).mp (hlocal p hp)
  have hlo : 0 < moment S + 2*t := by change 0 < moment S at hpos; omega
  have hu := Nat.le_of_dvd hlo hd
  change moment S + shiftProd S < kernelProd S at hupper
  change 2*t ≤ shiftProd S at ht
  omega

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.moment_certificate
#print axioms OrdowskiResta.DeletionGaps.no_small_common_residue

namespace OrdowskiResta.DeletionGaps
open Finset

theorem no_other_support_factor {m : ℕ} (hm : 0 < m)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) {p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hne : p≠q) :
    ¬ q ∣ gap m.primeFactors p := by
  let S := m.primeFactors
  have hpr (r) (hr : r ∈ S) := Nat.prime_of_mem_primeFactors hr
  have hnorm := product_normal S hpr (support_local hm he)
  have hdiv := dvd_prod_of_mem id (mem_erase.mpr ⟨hne.symm,hq⟩)
  have hshift : shiftProd (S.erase p) ∣ shiftProd S :=
    dvd_of_mul_left_eq (p-1) (mul_prod_erase S (fun r => r-1) hp)
  intro hg
  have h0 := (dvd_mul_of_dvd_right hg p)
  rw [mul_gap S p (support_local hm he _ hp)] at h0
  have hA := (Nat.dvd_sub_iff_right (shift_le _) hdiv).mp h0
  exact (Nat.not_coprime_of_dvd_of_dvd (hpr q hq).one_lt (dvd_prod_of_mem id hq) (hA.trans hshift)) hnorm

/-- If the deletion quotients introduce no new prime, the largest prime
must have gap one, lie above the square root of half the kernel, and
equal the integer square root of the entire kernel cototient. -/
theorem support_only_gaps {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m])
    (hall : ∀ p ∈ m.primeFactors, (gap m.primeFactors p).primeFactors ⊆ m.primeFactors) :
    let S := m.primeFactors
    let D := kernelProd S
    ∃ q ∈ S, (∀ p ∈ S, p≤q) ∧ gap S q=1 ∧ q^2 < D ∧ D < 2*q^2 ∧
      (D-shiftProd S).sqrt=q ∧ ∀ p ∈ S.erase q, gap S p = p^((gap S p).factorization p) := by
  intro S D
  obtain ⟨q,hq,hqg⟩ := exists_nonself_gap hm hc he
  have hpr (r) (hr : r ∈ S) := Nat.prime_of_mem_primeFactors hr
  have hg : gap S q = 1 := by
    by_contra hh
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hh
    have hrg : r ∈ (gap S q).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hr,hrd,fun hz => hqg (by change q ∣ gap S q; rw [hz]; exact dvd_zero _)⟩
    have hrS := hall q hq hrg
    by_cases heq : q=r
    · exact hqg (heq ▸ hrd)
    · exact no_other_support_factor hm he hq hrS heq hrd
  have htop (p) (hp : p ∈ S) : p≤q := by
    by_contra! h
    have hl := gap_exceeds_larger_prime hm he hq hp h
    change p < gap S q at hl
    rw [hg] at hl
    have := (hpr p hp).two_le
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<(S.erase q).card by rw [card_erase_of_mem (show q ∈ S from hq)]; change 2 ≤ S.card at hc; omega)
  have hpS := mem_of_mem_erase hp
  have hpq : p<q := lt_of_le_of_ne (htop p hpS) (mem_erase.mp hp).1
  let T := S.erase q
  let n := kernelProd T
  let a := shiftProd T
  let U := T.erase p
  have hU := erase_two_density hm he hpS hq hpq
  have hcomm : (S.erase p).erase q = U := by ext r; simp [U,T,and_left_comm]
  change shiftProd ((S.erase p).erase q) < kernelProd ((S.erase p).erase q)-shiftProd ((S.erase p).erase q) at hU
  rw [hcomm] at hU
  have hnn : p*kernelProd U=n := mul_prod_erase T id hp
  have haa : (p-1)*shiftProd U=a := mul_prod_erase T (fun r => r-1) hp
  have ha2 : 2*a < n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 2*shiftProd U<kernelProd U by omega) (hpr p hpS).pos
    have hlow := Nat.mul_le_mul_right (shiftProd U) (Nat.sub_le p 1)
    nlinarith only [h, hlow,hnn,haa]
  have hnD : q*n = D := mul_prod_erase S id hq
  have haS : (q-1)*a = shiftProd S := mul_prod_erase S (fun r => r-1) hq
  have hnq := mul_gap S q (support_local hm he _ hq)
  rw [hg,mul_one] at hnq
  change q=n-a at hnq
  have ha : 0<a := prod_pos fun r hr => by have := (hpr r (mem_of_mem_erase hr)).two_le; omega
  have haq : a<q := by omega
  have heqn : q+a=n := by omega
  have hq0 := (hpr q hq).pos
  have hC : D-shiftProd S = q^2+a := by
    rw [← hnD,← haS,← heqn]
    zify [show (q-1)*a ≤ q*(q+a) by nlinarith [Nat.sub_le q 1, Nat.mul_le_mul_right a (Nat.sub_le q 1)],(hpr q hq).one_le]
    ring
  refine ⟨q,hq,htop,hg,?_,?_,by rw [hC]; exact Nat.sqrt_add_eq' _ (by omega),?_⟩
  · rw [← hnD,pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) hq0
  · rw [← hnD]
    nlinarith only [Nat.mul_lt_mul_of_pos_left (show n<2*q by omega) hq0]
  · intro r hr
    have hrS := mem_of_mem_erase hr
    have hlt := gap_exceeds_larger_prime hm he hrS hq
      (lt_of_le_of_ne (htop r hrS) (mem_erase.mp hr).1)
    let g := gap S r
    have hg0 : g≠0 := by change q<g at hlt; omega
    have hprimes : g.primeFactors ⊆ {r} := by
      intro k hk
      have hd := Nat.dvd_of_mem_primeFactors hk
      have hks := hall r hrS hk
      exact mem_singleton.mpr (by by_contra h; exact no_other_support_factor hm he hrS hks (Ne.symm h) hd)
    have hprod := Nat.prod_primeFactors_pow_factorization hg0
    have hne : g.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by change q<g at hlt; omega)
    rw [eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun k hk => mem_singleton.mp (hprimes hk)⟩,prod_singleton] at hprod
    exact hprod

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.support_only_gaps

namespace OrdowskiResta.DeletionGaps
open Finset SupportBound

/-- The integer divided-difference coefficients on deleting an arbitrary
subset. The argument U is the surviving part of the support. -/
def defect (K : ℤ) (U : Finset ℕ) : ℤ := K*prodPrimes U-numerator U

theorem defect_insert (K : ℤ) (U : Finset ℕ) {p : ℕ} (hp : p∉U) :
    defect K (insert p U) = p*defect K U-(prodPrimes U-prodPred U) := by
  simp only [defect,numerator,prodPrimes,prodPred,prod_insert hp,
    OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert U p hp]
  ring

/-- The Newton divided difference of adjacent coefficients has the
positive sign when the larger argument is in the retained set. -/
theorem defect_secant (K : ℤ) (U : Finset ℕ) {p q : ℕ} (hp : p∉U) (hq : q∉U) :
    defect K (insert q U) - defect K (insert p U) = ((q:ℤ)-p)*defect K U := by
  rw [defect_insert K U hp,defect_insert K U hq]
  ring

private theorem prod_cast (U : Finset ℕ) (hp : ∀ p ∈ U, Nat.Prime p) :
    (kernelProd U:ℤ)=prodPrimes U ∧ (shiftProd U:ℤ)=prodPred U := by
  constructor
  · simp [kernelProd,prodPrimes]
  · simp only [shiftProd,prodPred,Nat.cast_prod]
    exact prod_congr rfl fun p h => Nat.cast_sub (hp p h).one_le

/-- The ordinary cototient gap is the order-zero coefficient. Every
higher coefficient in the deletion recurrence is a positive integer. -/
theorem defect_table {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) :
    let S := m.primeFactors
    ∃ K : ℤ, 2 ≤ K ∧ defect K S = 0 ∧ defect K ∅ = K-1 ∧
      (∀ U ⊂ S, 0 < defect K U) ∧
      ∀ p ∈ S, defect K (S.erase p) = gap S p := by
  intro S
  have hpr (p) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors hp
  obtain ⟨K,hK⟩ := SupportBound.integral_of_power_sum m hm he
  change ratio S=K at hK
  have hK2 := SupportBound.two_le_ratio S hpr hc ⟨K,hK⟩
  rw [hK] at hK2
  have hK2' : 2≤K := by exact_mod_cast hK2
  have hD : 0<prodPrimes S := prod_pos fun p hp => by exact_mod_cast (hpr p hp).pos
  rw [ratio,div_eq_iff (by exact_mod_cast hD.ne')] at hK
  have hK' : numerator S=K*prodPrimes S := by exact_mod_cast hK
  have hzero : defect K S=0 := by simp [defect,hK']
  have hempty : defect K ∅=K-1 := by simp [defect,numerator,prodPrimes,prodPred]
  refine ⟨K,hK2',hzero,hempty,?_,?_⟩
  · have aux (i : ℕ) : ∀ (U : Finset ℕ), U ⊆ S → S.card-U.card=i →
        0 ≤ defect K U ∧ (U ≠ S → 0 < defect K U) := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro U hu hi
        by_cases heq : U=S
        · subst U; simp [hzero]
        have hss : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hu,heq⟩
        obtain ⟨p,hp,hn⟩ := exists_of_ssubset hss
        have hin : insert p U ⊆ S := insert_subset hp hu
        have hcard : S.card-(insert p U).card < i := by
          rw [card_insert_of_notMem hn]
          have := card_lt_card hss
          omega
        have hnext := (ih _ hcard (insert p U) hin rfl).1
        rw [defect_insert K U hn] at hnext
        by_cases hu0 : U.Nonempty
        · have hdelta : prodPred U < prodPrimes U := by
            apply prod_lt_prod (fun r hr => by have := (hpr r (hu hr)).two_le; omega)
              (fun r hr => by omega)
            obtain ⟨r,hr⟩ := hu0
            exact ⟨r,hr,by omega⟩
          have hgt : 0 < defect K U := pos_of_mul_pos_right
            (show 0 < (p:ℤ)*defect K U by omega) (Int.natCast_nonneg p)
          exact ⟨hgt.le,fun _ => hgt⟩
        · rw [not_nonempty_iff_eq_empty.mp hu0,hempty]
          omega
    intro U hu
    exact (aux _ U (Finset.ssubset_iff_subset_ne.mp hu).1 rfl).2 (Finset.ssubset_iff_subset_ne.mp hu).2
  · intro p hp
    let U := S.erase p
    have hn : p∉U := by simp [U]
    have hh := defect_insert K U hn
    rw [show insert p U = S from insert_erase hp,hzero] at hh
    obtain ⟨hn',ha'⟩ := prod_cast U (fun p hp => hpr p (mem_of_mem_erase hp))
    have hg := mul_gap S p (support_local hm he _ hp)
    change p*gap S p = kernelProd U-shiftProd U at hg
    zify [shift_le] at hg
    rw [hn',ha'] at hg
    exact mul_left_cancel₀ (by exact_mod_cast (hpr p hp).ne_zero : (p:ℤ)≠0)
      (show (p:ℤ)*defect K U = p*gap S p by omega)

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.defect_table

namespace OrdowskiResta.DeletionGaps
open Finset

theorem integral_gap_slope {m : ℕ} (hm : 0 < m)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) {p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hpq : p<q) :
    ∃ t : ℕ, 0<t ∧ gap m.primeFactors p = gap m.primeFactors q + (q-p)*t := by
  let S := m.primeFactors
  have hc : 2≤S.card :=
    one_lt_card_iff_nontrivial.mpr (show (S:Set ℕ).Nontrivial from ⟨p,hp,q,hq,hpq.ne⟩)
  obtain ⟨K,_,_,_,hpos,hg⟩ := defect_table hm hc he
  let U := (S.erase p).erase q
  have hpn : p∉U := by simp [U]
  have hqn : q∉U := by simp [U]
  have hU : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hr => mem_of_mem_erase (mem_of_mem_erase hr),
    fun h => hpn (h.symm ▸ hp)⟩
  have hqU : insert q U=S.erase p := insert_erase (mem_erase.mpr ⟨hpq.ne.symm,hq⟩)
  have hpU : insert p U=S.erase q := by
    have hu : U=(S.erase q).erase p := by ext r; simp [U,and_left_comm]
    rw [hu,insert_erase (mem_erase.mpr ⟨hpq.ne,hp⟩)]
  have hs := defect_secant K U hpn hqn
  rw [hqU,hpU,hg p hp,hg q hq] at hs
  have ht := hpos U hU
  let t := (defect K U).toNat
  have hte : (t:ℤ)=defect K U := Int.toNat_of_nonneg ht.le
  rw [← hte] at ht hs
  refine ⟨t,by exact_mod_cast ht,?_⟩
  zify [hpq.le]
  omega

/-- The overlap of the prime powers in two deletion gaps is exactly
computable from either gap and the distance between the omitted primes. -/
theorem gcd_gap_eq {m : ℕ} (hm : 0 < m)
    (he : RadicalResidue.powerSum m ≡ m.totient [MOD m]) {p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hpq : p<q) :
    (gap m.primeFactors p).gcd (gap m.primeFactors q) = (gap m.primeFactors p).gcd (q-p) := by
  apply dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left ..) (gcd_gap_dvd hm he hp hq))
  obtain ⟨t,_,heq⟩ := integral_gap_slope hm he hp hq hpq
  let d := (gap m.primeFactors p).gcd (q-p)
  have h1 : d ∣ gap m.primeFactors p := Nat.gcd_dvd_left ..
  have h2 : d ∣ (q-p)*t := dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) t
  refine Nat.dvd_gcd h1 ?_
  rw [heq] at h1
  exact (Nat.dvd_add_iff_left h2).mpr h1

end OrdowskiResta.DeletionGaps
#print axioms OrdowskiResta.DeletionGaps.integral_gap_slope
#print axioms OrdowskiResta.DeletionGaps.gcd_gap_eq

namespace OrdowskiResta.Counting
open Finset RadicalResidue PrimeExtensions

def passes (m : ℕ) := powerSum m ≡ m.totient [MOD m]

private theorem fresh_data {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hpn : p.Coprime n) (hpass : passes (p*n)) :
    ∃ d, 0 < d ∧ d < n ∧ p*d = n-n.totient ∧ testSum n + d ≡ 0 [MOD n] := by
  have hn0 : 0 < n := by omega
  have hC := Nat.totient_lt n hn
  have hA := Nat.totient_pos.mpr hn0
  obtain ⟨d, hd⟩ := ((extension_iff n p hn0 hp hpn).mp hpass).1
  obtain ⟨k,hk⟩ := (local_test (Nat.mul_pos hp.pos hn0) dvd_rfl).mp hpass
  rw [insert_testSum n p hn0 hp hpn,hd,← Nat.mul_add,Nat.mul_assoc] at hk
  have hkd := Nat.eq_of_mul_eq_mul_left hp.pos hk
  have hdle : d ≤ p*d := Nat.le_mul_of_pos_left d hp.pos
  have hdpos : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    rw [hz,mul_zero] at hd
    omega
  exact ⟨d,hdpos,by omega,hd.symm,Nat.modEq_zero_iff_dvd.mpr ⟨k,hkd⟩⟩

private theorem fresh_core_fails {n p : ℕ} (hn : 1<n) (hp : p.Prime)
    (hpn : p.Coprime n) (hpass : passes (p*n)) : ¬ passes n := by
  obtain ⟨d,hd0,hdn,_,hd⟩ := fresh_data hn hp hpn hpass
  intro hnpass
  have hB := Nat.modEq_zero_iff_dvd.mpr ((local_test (by omega : 0<n) dvd_rfl).mp hnpass)
  have h : d ≡ 0 [MOD n] := hB.add_left_cancel (by simpa using hd)
  have := h.eq_of_lt_of_lt hdn (by omega)
  omega

/-- Dividing a composite passing integer by one copy of its largest prime
factor determines it uniquely, even when that prime is repeated. -/
theorem largest_extension_unique {n p q : ℕ} (hn : 1<n) (hp : p.Prime) (hq : q.Prime)
    (hpm : ∀ r ∈ n.primeFactors, r ≤ p) (hqm : ∀ r ∈ n.primeFactors, r ≤ q)
    (hps : passes (p*n)) (hqs : passes (q*n)) : p = q := by
  have hn0 : 0 < n := by omega
  have rep (r : ℕ) (hr : r.Prime) (hd : r ∣ n) (hs : passes (r*n)) : passes n := by
    apply (same_support_iff (r*n) n (Nat.mul_pos hr.pos hn0) hn0 ?_).mp hs
    rw [Nat.primeFactors_mul hr.ne_zero hn0.ne',hr.primeFactors,singleton_union,
      insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hr,hd,hn0.ne'⟩)]
  by_cases hpD : p ∣ n
  · by_cases hqD : q ∣ n
    · exact le_antisymm (hqm p (Nat.mem_primeFactors.mpr ⟨hp,hpD,hn0.ne'⟩))
        (hpm q (Nat.mem_primeFactors.mpr ⟨hq,hqD,hn0.ne'⟩))
    · exact ((fresh_core_fails hn hq (hq.coprime_iff_not_dvd.mpr hqD) hqs) (rep p hp hpD hps)).elim
  · by_cases hqD : q ∣ n
    · exact ((fresh_core_fails hn hp (hp.coprime_iff_not_dvd.mpr hpD) hps) (rep q hq hqD hqs)).elim
    · obtain ⟨d,hd0,hdn,hd,hdm⟩ := fresh_data hn hp (hp.coprime_iff_not_dvd.mpr hpD) hps
      obtain ⟨e,_,hen,he,hem⟩ := fresh_data hn hq (hq.coprime_iff_not_dvd.mpr hqD) hqs
      have heq := (Nat.ModEq.add_left_cancel' _ (hdm.trans hem.symm)).eq_of_lt_of_lt hdn hen
      rw [← heq] at he
      exact Nat.eq_of_mul_eq_mul_right hd0 (hd.trans he.symm)

/-- Among the passing composite integers up to X with largest prime in
[L,U), there are at most as many as the U-smooth integers up to X/L.
Here a U-smooth integer has every prime divisor strictly below U. -/
theorem count_by_largest (X L U : ℕ) (hLpos : 0 < L) (M : Finset ℕ)
    (hM : ∀ m ∈ M, m ≤ X ∧ passes m ∧
      ∃ p ∈ m.primeFactors, L ≤ p ∧ p < U ∧ p < m ∧ ∀ r ∈ m.primeFactors, r ≤ p) :
    M.card ≤ (Nat.smoothNumbersUpTo (X/L) U).card := by
  classical
  choose! p hp hL hU hlt hmax using fun m hm => (hM m hm).2.2
  let f (m : ℕ) := m / p m
  have reconstruct (m) (hm : m ∈ M) : p m * f m = m :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (hp m hm))
  have fgt (m) (hm : m ∈ M) : 1 < f m := by
    have h := hlt m hm
    by_contra! h'
    have hh := Nat.mul_le_mul_left (p m) h'
    rw [reconstruct m hm,mul_one] at hh
    omega
  have sub (m) (hm : m ∈ M) : (f m).primeFactors ⊆ m.primeFactors := by
    intro r hr
    have e := reconstruct m hm
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans ⟨p m,e.symm.trans (Nat.mul_comm ..)⟩,
      (Nat.mem_primeFactors.mp (hp m hm)).2.2⟩
  apply card_le_card_of_injOn f
  · intro m hm
    refine Nat.mem_smoothNumbersUpTo.mpr ⟨?_,(show 0 < f m by have := fgt m hm; omega).ne',?_⟩
    · apply (Nat.le_div_iff_mul_le hLpos).mpr
      calc
        f m * L ≤ f m * p m := Nat.mul_le_mul_left _ (hL m hm)
        _ = m := (Nat.mul_comm ..).trans (reconstruct m hm)
        _ ≤ X := (hM m hm).1
    · intro r hr
      have hmem : r ∈ (f m).primeFactors := List.mem_toFinset.mpr hr
      exact (hmax m hm r (sub m hm hmem)).trans_lt (hU m hm)
  · intro a ha b hb hab
    change f a = f b at hab
    have arg (m) (hm : m ∈ M) : passes (p m*f m) := (reconstruct m hm).symm ▸ (hM m hm).2.1
    have hbf := arg b hb
    rw [← hab] at hbf
    have hqbound (r) (hr : r ∈ (f a).primeFactors) : r ≤ p b := by
      rw [hab] at hr
      exact hmax b hb r (sub b hb hr)
    have heq := largest_extension_unique (fgt a ha) (Nat.prime_of_mem_primeFactors (hp a ha))
      (Nat.prime_of_mem_primeFactors (hp b hb)) (fun r hr => hmax a ha r (sub a ha hr))
      hqbound (arg a ha) hbf
    calc a = p a * f a := (reconstruct a ha).symm
         _ = p b * f b := congrArg₂ (· * ·) heq hab
         _ = b := reconstruct b hb

end OrdowskiResta.Counting
#print axioms OrdowskiResta.Counting.count_by_largest

namespace OrdowskiResta.SmallCompletion
open RadicalResidue PrimeExtensions BlockObstructions

theorem coprime_totient_of_squarefree_pass {m : ℕ} (hm : Squarefree m)
    (hg : powerSum m ≡ m.totient [MOD m]) : m.Coprime m.totient := by
  by_contra hc
  obtain ⟨p, hp, hpm, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨s, rfl⟩ := hpm
  have hps := Nat.coprime_of_squarefree_mul hm
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => hm.ne_zero (by simp [h])
  have hloc : s ≡ s.totient [MOD p] := by
    apply (by simpa [powerSum] using OrdowskiResta.localSum p 0 s hp hs hps :
      (powerSum (p*s) ≡ (p*s).totient [MOD p]) ↔ s ≡ s.totient [MOD p]).mp
    exact Nat.ModEq.of_dvd (dvd_mul_right p s) hg
  have hpred : p.Coprime (p-1) :=
    (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
  rw [Nat.totient_mul hps, Nat.totient_prime hp] at hpt
  exact hp.coprime_iff_not_dvd.mp hps
    ((hloc.dvd_iff (dvd_refl p)).mpr (hpred.dvd_of_dvd_mul_left hpt))

/-- Retaining the same prime factors forces the two complementary
totient fractions to coincide modulo the retained product. -/
theorem common_core {n v w : ℕ}
    (sv : Squarefree (n*v)) (sw : Squarefree (n*w))
    (gv : powerSum (n*v) ≡ (n*v).totient [MOD n*v])
    (gw : powerSum (n*w) ≡ (n*w).totient [MOD n*w]) :
    (v-v.totient)*w ≡ (w-w.totient)*v [MOD n] := by
  have nv := Nat.coprime_of_squarefree_mul sv
  have nw := Nat.coprime_of_squarefree_mul sw
  have ht := coprime_totient_of_squarefree_pass sv gv
  rw [Nat.totient_mul nv] at ht
  have hn : n.Coprime n.totient :=
    (ht.of_dvd_left (dvd_mul_right n v)).of_dvd_right (dvd_mul_right n.totient v.totient)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => sv.ne_zero (by simp [h])
  have hv0 : 0 < v := Nat.pos_of_ne_zero fun h => sv.ne_zero (by simp [h])
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h => sw.ne_zero (by simp [h])
  have ev := (block_test n v hn0 hv0 nv gv).mul_right w
  have ew := (block_test n w hn0 hw0 nw gw).mul_right v
  apply Nat.ModEq.cancel_left_of_coprime hn
  calc
    n.totient * ((v-v.totient)*w) ≡ v * testSum n * w [MOD n] := by
      simpa only [mul_assoc] using ev.symm
    _ = w * testSum n * v := by ac_rfl
    _ ≡ n.totient * ((w-w.totient)*v) [MOD n] := by
      simpa only [mul_assoc] using ew

theorem unique_of_small_deficits {n v w : ℕ}
    (sv : Squarefree (n*v)) (sw : Squarefree (n*w))
    (gv : powerSum (n*v) ≡ (n*v).totient [MOD n*v])
    (gw : powerSum (n*w) ≡ (n*w).totient [MOD n*w])
    (bv : (v-v.totient)*w < n) (bw : (w-w.totient)*v < n) : v = w := by
  have he := (common_core sv sw gv gw).eq_of_lt_of_lt bv bw
  have cv := coprime_totient_of_squarefree_pass sv gv
  have cw := coprime_totient_of_squarefree_pass sw gw
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul sv)] at cv
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul sw)] at cw
  have hv : v.Coprime v.totient :=
    (cv.of_dvd_left (dvd_mul_left v n)).of_dvd_right (dvd_mul_left v.totient n.totient)
  have hw : w.Coprime w.totient :=
    (cw.of_dvd_left (dvd_mul_left w n)).of_dvd_right (dvd_mul_left w.totient n.totient)
  have h : v.totient*w = w.totient*v := by
    have hv' := Nat.sub_add_cancel (Nat.totient_le v)
    have hw' := Nat.sub_add_cancel (Nat.totient_le w)
    nlinarith [congrArg (· * w) hv', congrArg (· * v) hw']
  apply dvd_antisymm
  · apply hv.dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_left v w.totient
  · apply hw.dvd_of_dvd_mul_left
    rw [← h]
    exact dvd_mul_left w v.totient

/-- At most one squarefree solution with fixed core can have a
complement no larger than the square root of that core. -/
theorem unique_small_completion {n v w : ℕ}
    (sv : Squarefree (n*v)) (sw : Squarefree (n*w))
    (gv : powerSum (n*v) ≡ (n*v).totient [MOD n*v])
    (gw : powerSum (n*w) ≡ (n*w).totient [MOD n*w])
    (bv : v*v ≤ n) (bw : w*w ≤ n) : v = w := by
  have hv : 0 < v := Nat.pos_of_ne_zero fun h => sv.ne_zero (by simp [h])
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => sw.ne_zero (by simp [h])
  have hp : v*w ≤ n := by
    rcases le_total v w with h|h
    · exact (Nat.mul_le_mul_right w h).trans bw
    · exact (Nat.mul_le_mul_left v h).trans bv
  apply unique_of_small_deficits sv sw gv gw
  · exact (Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt hv (Nat.totient_pos.mpr hv)) hw).trans_le hp
  · rw [mul_comm v w] at hp
    exact (Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt hw (Nat.totient_pos.mpr hw)) hv).trans_le hp

end OrdowskiResta.SmallCompletion
#print axioms OrdowskiResta.SmallCompletion.unique_of_small_deficits
#print axioms OrdowskiResta.SmallCompletion.unique_small_completion

namespace OrdowskiResta.FractionPacking
open Finset

/-- Count distinct rational numbers u(v)/v in a short interval when their
integer cross differences are divisible by a common modulus. -/
theorem count (S : Finset ℕ) (u : ℕ → ℕ) (C V : ℕ) (hC : 0 < C) (width : ℚ)
    (hV : ∀ v ∈ S, 0 < v ∧ v ≤ V)
    (hin : ∀ v ∈ S, (u v : ℚ)/v ≤ width)
    (hmod : ∀ v ∈ S, ∀ w ∈ S, u v*w ≡ u w*v [MOD C])
    (hsep : ∀ v ∈ S, ∀ w ∈ S, u v*w = u w*v → v=w) :
    S.card ≤ ⌊width*(V:ℚ)^2/C⌋₊ + 1 := by
  classical
  let scale (v : ℕ) : ℚ := (u v : ℚ) / v * (V : ℚ)^2 / C
  let bin (v : ℕ) := ⌊scale v⌋₊
  suffices S.card ≤ (range (⌊width*(V:ℚ)^2/C⌋₊+1)).card by simpa using this
  apply card_le_card_of_injOn bin
  · intro v hv
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    dsimp [scale]
    gcongr
    exact hin v hv
  · intro v hv w hw heq
    change bin v = bin w at heq
    have hn (a : ℕ) : 0 ≤ scale a := by dsimp [scale]; positivity
    have close {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : bin a = bin b) :
        ¬ u a*b + C ≤ u b*a := by
      intro h
      have ha0 : (0:ℚ)<a := by exact_mod_cast (hV a ha).1
      have hb0 : (0:ℚ)<b := by exact_mod_cast (hV b hb).1
      have hC0 : (0:ℚ)<C := by exact_mod_cast hC
      have hVab : (a:ℚ)*b ≤ (V:ℚ)^2 := by
        rw [pow_two]
        exact_mod_cast Nat.mul_le_mul (hV a ha).2 (hV b hb).2
      have hh : (u a:ℚ)*b + C ≤ (u b:ℚ)*a := by exact_mod_cast h
      have hdelta : (C:ℚ) ≤ (u b:ℚ)*a-u a*b := by linarith
      have hcross := mul_le_mul hdelta hVab (mul_nonneg ha0.le hb0.le) (by linarith)
      have hstep : scale a + 1 ≤ scale b := by
        dsimp only [scale]
        field_simp
        nlinarith only [hcross]
      have htop := Nat.lt_floor_add_one (scale b)
      have hbot := Nat.floor_le (hn a)
      change scale b < (bin b:ℚ)+1 at htop
      change (bin a:ℚ) ≤ scale a at hbot
      rw [← hab] at htop
      linarith
    have hmod' := hmod v hv w hw
    have force {a b : ℕ} (he : a ≡ b [MOD C]) (hn : ¬ a+C ≤ b) : ¬ a < b := by
      intro h
      have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he)
      omega
    exact hsep v hv w hw (le_antisymm (le_of_not_gt (force hmod'.symm (close hw hv heq.symm)))
      (le_of_not_gt (force hmod' (close hv hw heq))))

end OrdowskiResta.FractionPacking
#print axioms OrdowskiResta.FractionPacking.count

namespace OrdowskiResta.SecondOrder
open Finset Shifted RadicalResidue PrimeExtensions BlockObstructions

/-- Integer numerator of the excess of the totient density plus the sum
of prime reciprocals above one. -/
def excess (v : ℕ) := testSum v-v

private theorem ratio_coordinates (v : ℕ) (hv : 0<v) :
    (v.totient:ℚ)/v=unitDensity v.primeFactors ∧
    (complementarySum v:ℚ)/v=reciprocalMass v.primeFactors := by
  have hv' : (v:ℚ)≠0 := by exact_mod_cast hv.ne'
  constructor
  · rw [div_eq_iff hv']
    simpa [unitDensity,one_div,mul_comm] using Nat.totient_eq_mul_prod_factors v
  · unfold complementarySum reciprocalMass
    rw [Nat.cast_sum,sum_div]
    apply sum_congr rfl
    intro p hp
    have hp' : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) hp']
    field_simp

private theorem bonferroni (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    unitDensity S ≤ 1 ∧ 0 ≤ unitDensity S + reciprocalMass S - 1 ∧
    2*(unitDensity S + reciprocalMass S - 1) ≤ (reciprocalMass S)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [unitDensity,reciprocalMass]
  | @insert p S hp ih =>
    have hx : 0 ≤ (1:ℚ)/p := by positivity
    have hsub q (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    obtain ⟨hle,hlo,hhi⟩ := ih hsub
    have hden : 0 ≤ unitDensity S := by
      apply prod_nonneg
      intro q hq
      have hq1 : 1 ≤ (q:ℚ) := by exact_mod_cast (hsub q hq).one_le
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0<(q:ℚ))).mpr hq1)
    have e1 : unitDensity (insert p S) = (1-(1:ℚ)/p)*unitDensity S := prod_insert hp
    have e2 : reciprocalMass (insert p S) = (1:ℚ)/p+reciprocalMass S := sum_insert hp
    rw [e1,e2]
    refine ⟨by nlinarith only [hle,mul_nonneg hx hden],?_,?_⟩
    · nlinarith only [hlo,mul_nonneg hx (sub_nonneg.mpr hle)]
    · nlinarith only [hhi,mul_nonneg hx hlo,sq_nonneg ((1:ℚ)/p)]

private theorem testSum_ge (v : ℕ) (hv : 0<v) : v ≤ testSum v := by
  have h := (bonferroni v.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)).2.1
  obtain ⟨ha,hr⟩ := ratio_coordinates v hv
  rw [← ha, ← hr, ← add_div] at h
  have hvQ : 0<(v:ℚ) := by exact_mod_cast hv
  have he : (1:ℚ) ≤ (v.totient+complementarySum v:ℚ)/v := by linarith
  have hge := (le_div_iff₀ hvQ).mp he
  simpa only [one_mul] using (show (1:ℕ)*v ≤ testSum v by unfold testSum; exact_mod_cast hge)

theorem excess_bound (v Y : ℕ) (hv : 0<v) (hY : 0<Y)
    (hmin : ∀ p ∈ v.primeFactors, Y ≤ p) :
    (excess v:ℚ)/v ≤ ((v.primeFactors.card:ℚ)/Y)^2/2 := by
  obtain ⟨ha,hr⟩ := ratio_coordinates v hv
  have h := (bonferroni v.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)).2.2
  have hm : reciprocalMass v.primeFactors ≤ (v.primeFactors.card:ℚ)/Y := by
    unfold reciprocalMass
    calc
      _ ≤ ∑ _p ∈ v.primeFactors, (1:ℚ)/Y := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by exact_mod_cast hY) (by exact_mod_cast hmin p hp)
      _ = _ := by simp [div_eq_mul_inv]
  have h0 : (0:ℚ) ≤ reciprocalMass v.primeFactors := sum_nonneg (fun _ _ => by positivity)
  have hU := h.trans (sq_le_sq' (by linarith) hm)
  rw [← ha,← hr,← add_div] at hU
  rw [excess,Nat.cast_sub (testSum_ge v hv),testSum,Nat.cast_add,sub_div,
    div_self (show (v:ℚ)≠0 by exact_mod_cast hv.ne')]
  linarith

theorem block_identity (n v : ℕ) (hn : 0<n) (hv : 0<v) (hc : n.Coprime v) :
    testSum (n*v) = v*testSum n + (n-n.totient)*complementarySum v + n.totient*excess v := by
  have hh := testSum_ge v hv
  unfold excess
  unfold testSum at *
  rw [Nat.totient_mul hc,complementary_mul n v hn hv hc]
  zify [Nat.totient_le n,hh]
  ring

private theorem sum_coprime (v : ℕ) (hs : Squarefree v) : v.Coprime (complementarySum v) := by
  by_contra hn
  obtain ⟨p,hp,hv,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨a,rfl⟩ := hv
  have hca := Nat.coprime_of_squarefree_mul hs
  have ha : 0<a := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero)
  have hp1 : complementarySum p = 1 := by simp [complementarySum,hp.primeFactors,Nat.div_self hp.pos]
  rw [complementary_mul p a hp.pos ha hca,hp1,mul_one,Nat.dvd_add_left (dvd_mul_right ..)] at hr
  exact (hp.coprime_iff_not_dvd.mp hca) hr

/-- For a fixed retained core and full quotient K, the numerators of two
completing blocks have congruent cross products modulo the core's cototient.
Equal cross products determine the squarefree completing block uniquely. -/
theorem spacing_inputs {n v w K : ℕ} (hn : 1<n) (hv : Squarefree v) (hw : Squarefree w)
    (hc : n.Coprime n.totient) (hcv : n.Coprime v) (hcw : n.Coprime w)
    (ev : testSum (n*v)=K*(n*v)) (ew : testSum (n*w)=K*(n*w)) :
    (excess v*w ≡ excess w*v [MOD n-n.totient]) ∧
    (excess v*w=excess w*v → v=w) := by
  let C := n-n.totient
  have hC : 0<C := Nat.sub_pos_of_lt (Nat.totient_lt n hn)
  rw [block_identity n v (by omega) (Nat.pos_of_ne_zero hv.ne_zero) hcv] at ev
  rw [block_identity n w (by omega) (Nat.pos_of_ne_zero hw.ne_zero) hcw] at ew
  have e : C*(complementarySum v*w) + n.totient*(excess v*w) =
      C*(complementarySum w*v) + n.totient*(excess w*v) := by
    dsimp [C]
    nlinarith only [congrArg (fun z : ℕ => z*w) ev,congrArg (fun z : ℕ => z*v) ew]
  constructor
  · have hca : C.Coprime n.totient := (Nat.coprime_sub_self_left (Nat.totient_le n)).mpr hc
    have hu := (ZMod.isUnit_iff_coprime ..).mpr hca.symm
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    apply hu.mul_right_inj.mp
    have he := congrArg (fun z : ℕ => (z:ZMod C)) e
    push_cast at he ⊢
    simpa using he
  · intro h
    rw [h,Nat.add_right_cancel_iff] at e
    have e1 := Nat.eq_of_mul_eq_mul_left hC e
    exact dvd_antisymm ((sum_coprime _ hv).dvd_of_dvd_mul_left (e1 ▸ dvd_mul_left _ _))
      ((sum_coprime _ hw).dvd_of_dvd_mul_left (e1.symm ▸ dvd_mul_left _ _))

end OrdowskiResta.SecondOrder
#print axioms OrdowskiResta.SecondOrder.excess_bound
#print axioms OrdowskiResta.SecondOrder.block_identity
#print axioms OrdowskiResta.SecondOrder.spacing_inputs

namespace OrdowskiResta.SecondOrderCounting
open Finset PrimeExtensions SecondOrder

/-- A fixed core n, a fixed value K of the integral quotient and one
dyadic interval for the deleted product have few possible completions. -/
theorem bin_bound (S : Finset ℕ) {n K Z Y L T : ℕ} (hn : 1 < n) (hZ : 0 < Z)
    (hT : 0 < T) (hTn : T ≤ n) (hcore : n ≤ L*(n-n.totient)) (hc : n.Coprime n.totient)
    (hs : ∀ v ∈ S, Squarefree v ∧ n.Coprime v ∧ testSum (n*v)=K*(n*v) ∧
      Z ≤ v ∧ v ≤ 2*Z ∧ v.primeFactors.card ≤ L ∧ v ≤ Y*v.minFac) :
    S.card ≤ (T + 2*L^3*Y^2)/T := by
  let C := n-n.totient
  have hC : 0 < C := Nat.sub_pos_of_lt (Nat.totient_lt n hn)
  let width : ℚ := ((L:ℚ)*Y/Z)^2/2
  have width_nonneg : 0 ≤ width := by dsimp [width]; positivity
  have interval (v) (hv : v ∈ S) : (excess v:ℚ)/v ≤ width := by
    obtain ⟨sv,_,_,hz,_,hcard,hfac⟩ := hs v hv
    have hp := Nat.minFac_pos v
    have hstart := excess_bound v v.minFac (Nat.pos_of_ne_zero sv.ne_zero) hp
      (fun _ h => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le (Nat.dvd_of_mem_primeFactors h))
    have hcross : (v.primeFactors.card:ℚ)*Z ≤ ((L:ℚ)*Y)*v.minFac := by
      exact_mod_cast (Nat.mul_le_mul hcard (hz.trans hfac)).trans_eq (Nat.mul_assoc ..).symm
    have hr := (div_le_div_iff₀ (by exact_mod_cast hp : (0:ℚ)<v.minFac)
      (by exact_mod_cast hZ : (0:ℚ)<Z)).mpr hcross
    apply hstart.trans
    dsimp only [width]
    gcongr
  have hp := FractionPacking.count S excess C (2*Z) hC width
    (fun v hv => ⟨Nat.pos_of_ne_zero (hs v hv).1.ne_zero,(hs v hv).2.2.2.2.1⟩) interval
    (fun v hv w hw => (spacing_inputs hn (hs v hv).1 (hs w hw).1 hc (hs v hv).2.1
      (hs w hw).2.1 (hs v hv).2.2.1 (hs w hw).2.2.1).1)
    (fun v hv w hw => (spacing_inputs hn (hs v hv).1 (hs w hw).1 hc (hs v hv).2.1
      (hs w hw).2.1 (hs v hv).2.2.1 (hs w hw).2.2.1).2)
  have hCr : (0:ℚ)<C := by exact_mod_cast hC
  have hZr : (0:ℚ)<Z := by exact_mod_cast hZ
  have eval : width*((2*Z:ℕ):ℚ)^2/C = 2*((L:ℚ)*Y)^2/C := by
    dsimp [width]
    push_cast
    field_simp
  rw [eval] at hp
  apply (Nat.le_div_iff_mul_le hT).mpr
  have hf := Nat.floor_le (show 0 ≤ 2*((L:ℚ)*Y)^2/C by positivity)
  have hbound : (S.card:ℚ) ≤ (2*((L:ℚ)*Y)^2/C)+1 := by
    exact (by exact_mod_cast hp : (S.card:ℚ) ≤ (⌊2*((L:ℚ)*Y)^2/C⌋₊:ℚ)+1).trans
      (by linarith only [hf])
  have hr : (T:ℚ) ≤ L*C := by exact_mod_cast hTn.trans hcore
  have hscale := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*((L:ℚ)*Y)^2/C by positivity)
  have hsT := mul_le_mul_of_nonneg_right hbound (show (0:ℚ) ≤ T by positivity)
  have heq : (2*((L:ℚ)*Y)^2/C)*(L*C) = 2*L^3*Y^2 := by field_simp
  rw [heq] at hscale
  exact_mod_cast (show (S.card:ℚ)*T ≤ T+2*L^3*Y^2 by linarith)

end OrdowskiResta.SecondOrderCounting
#print axioms OrdowskiResta.SecondOrderCounting.bin_bound

namespace OrdowskiResta.CountingSplit
open Finset RadicalResidue

private theorem support_size {m : ℕ} (hm : 1 < m) (hcom : ¬ m.Prime)
    (hs : Squarefree m) : 2 ≤ m.primeFactors.card := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpS : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd _, by omega⟩
  by_contra! h
  have hcard : m.primeFactors.card = 1 := by
    have := Finset.card_pos.mpr ⟨p,hpS⟩
    omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hcard
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  rw [hq,prod_singleton] at hprod
  have hqp := Nat.prime_of_mem_primeFactors (show q ∈ m.primeFactors by simp [hq])
  exact hcom (hprod ▸ hqp)

theorem minFac_le_card {m : ℕ} (hm : 1 < m) (hcom : ¬ m.Prime)
    (hs : Squarefree m) (hg : powerSum m ≡ m.totient [MOD m]) :
    m.minFac ≤ m.primeFactors.card := by
  have hlo := PrimeFactorRange.mass_lower (by omega : 0 < m) (support_size hm hcom hs) hg
  have hprime := Nat.minFac_prime (by omega : m ≠ 1)
  have hp : 0 < (m.minFac : ℝ) := by exact_mod_cast hprime.pos
  have hhi : (∑ p ∈ m.primeFactors, (1:ℝ)/p) ≤ m.primeFactors.card / (m.minFac : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ m.primeFactors, (1:ℝ)/m.minFac := Finset.sum_le_sum fun q hq =>
        one_div_le_one_div_of_le hp (by
          exact_mod_cast (Nat.minFac_le_of_dvd
            (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq)))
      _ = _ := by simp [div_eq_mul_inv]
  have hratio : 1 ≤ (m.primeFactors.card : ℝ)/m.minFac := by linarith
  exact_mod_cast (by simpa using (le_div_iff₀ hp).mp hratio :
    (m.minFac : ℝ) ≤ m.primeFactors.card)

private theorem card_le_log {m : ℕ} (hm : 0 < m) : m.primeFactors.card ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2^m.primeFactors.card = ∏ _ ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)

private theorem cototient_from_prime {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    n ≤ p*(n-n.totient) := by
  obtain ⟨t,rfl⟩ := hd
  have h := Shifted.totient_mul_upper p t
  rw [Nat.totient_prime hp, mul_comm t p] at h
  have hz := Nat.sub_add_cancel (Nat.totient_le (p*t))
  have hpz := Nat.sub_add_cancel hp.one_le
  nlinarith [congrArg (t * ·) hpz, Nat.mul_le_mul_left p h,
    congrArg (p * ·) hz, congrArg ((p*t) * ·) hpz]

/-- The least eligible divisor of the quotient by the smallest prime gives a
split that retains that prime in the complementary factor. -/
theorem reserve_minFac {m Y : ℕ} (hY : 1 ≤ Y) (hlo : Y^2 < m) (hhi : m ≤ Y^3)
    (hcom : ¬ m.Prime) :
    ∃ n v, 1 < n ∧ 1 < v ∧ n*v=m ∧ n ≤ Y^2 ∧ v ≤ Y*v.minFac ∧ m.minFac ∣ n := by
  have hY' : 1 < Y := by
    by_contra! h
    have : Y=1 := by omega
    simp_all
    omega
  have hm : 1 < m := by nlinarith
  let p := m.minFac
  let u := m/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have em : p*u=m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpu : p ≤ u := Nat.minFac_le_div (by omega) hcom
  have hyu : Y ≤ u := by
    by_contra! h
    have := Nat.mul_le_mul hpu (Nat.le_refl u)
    nlinarith
  have hex : ∃ v, v ∣ u ∧ Y ≤ v := ⟨u,dvd_rfl,hyu⟩
  let v := Nat.find hex
  have hv := Nat.find_spec hex
  change v ∣ u ∧ Y ≤ v at hv
  have hv1 : 1 < v := by omega
  obtain ⟨j,hj⟩ := hv.1
  let n := p*j
  have en : n*v=m := by dsimp [n]; rw [←em,hj]; ring
  have hjpos : 0 < j := Nat.pos_of_ne_zero fun hz => by simp [hj,hz] at em; omega
  have hn : 1 < n := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hjpos)
  have hnY : n ≤ Y^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=Y) _ (by omega)
    calc
      n*Y ≤ n*v := Nat.mul_le_mul_left n hv.2
      _ = m := en
      _ ≤ Y^2*Y := by simpa [pow_succ] using hhi
  have hfactor : v / v.minFac < Y := by
    by_contra! h
    have he := Nat.find_min' hex ⟨(Nat.div_dvd_of_dvd (Nat.minFac_dvd v)).trans hv.1,h⟩
    have hlt := Nat.div_lt_self (by omega : 0 < v) (Nat.minFac_prime (by omega : v ≠ 1)).one_lt
    exact (Nat.not_le_of_lt hlt) he
  have hvY : v ≤ Y*v.minFac := by
    calc
      v = (v / v.minFac)*v.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd _)).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hfactor.le
  exact ⟨n,v,hn,hv1,en,hnY,hvY,dvd_mul_right p j⟩

theorem split {m Y : ℕ} (hY : 1 ≤ Y) (hlo : Y^2 < m) (hhi : m ≤ Y^3)
    (hcom : ¬ m.Prime) (hs : Squarefree m) (hg : powerSum m ≡ m.totient [MOD m]) :
    ∃ n v, 1 < n ∧ 1 < v ∧ n*v=m ∧ n ≤ Y^2 ∧ v ≤ Y*v.minFac ∧
      n ≤ (Nat.log 2 (Y^3)+1)*(n-n.totient) := by
  obtain ⟨n,v,hn,hv1,en,hnY,hvY,hpd⟩ := reserve_minFac hY hlo hhi hcom
  have hm : 1 < m := by nlinarith
  have hpL : m.minFac ≤ Nat.log 2 (Y^3)+1 :=
    (minFac_le_card hm hcom hs hg).trans (((card_le_log (by omega : 0 < m)).trans
      (Nat.log_mono_right hhi)).trans (Nat.le_succ _))
  exact ⟨n,v,hn,hv1,en,hnY,hvY,(cototient_from_prime (Nat.minFac_prime (by omega)) hpd).trans
    (Nat.mul_le_mul_right _ hpL)⟩

/-- Split the variable squarefree part s while retaining the smallest
prime of the full solution R*s in R*c. -/
theorem split_fixed {R s Y L : ℕ} (hR : 0 < R) (hY : 1 ≤ Y) (hlo : Y^2 < s) (hhi : s ≤ Y^3)
    (hcom : ¬ s.Prime) (hs : Squarefree (R*s))
    (hg : powerSum (R*s) ≡ (R*s).totient [MOD R*s]) (hcard : (R*s).primeFactors.card ≤ L) :
    ∃ c v, 1 < c ∧ 1 < v ∧ c*v=s ∧ c ≤ Y^2 ∧ v ≤ Y*v.minFac ∧
      1 < R*c ∧ R*c ≤ L*(R*c-(R*c).totient) := by
  obtain ⟨c,v,hc,hv,ec,hcY,hvY,hsc⟩ := reserve_minFac hY hlo hhi hcom
  have hs1 : 1 < s := by nlinarith
  have hRs : 1 < R*s := hs1.trans_le (Nat.le_mul_of_pos_left _ hR)
  have hRc : 1 < R*c := hc.trans_le (Nat.le_mul_of_pos_left _ hR)
  have hcom' : ¬ (R*s).Prime := by
    intro h
    have eq := (Nat.dvd_prime h).mp (dvd_mul_left s R)
    exact eq.elim (by omega) (fun he => hcom (he.symm ▸ h))
  let p := (R*s).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p ∣ R*c := by
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (R*s)) with hr|hs'
    · exact dvd_mul_of_dvd_left hr c
    · have he : p = s.minFac := le_antisymm
        (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
          ((Nat.minFac_dvd s).trans (dvd_mul_left s R)))
        (Nat.minFac_le_of_dvd hp.two_le hs')
      exact dvd_mul_of_dvd_right (he ▸ hsc) R
  have hpL : p ≤ L := (minFac_le_card hRs hcom' hs hg).trans hcard
  exact ⟨c,v,hc,hv,ec,hcY,hvY,hRc,
    (cototient_from_prime hp hdiv).trans (Nat.mul_le_mul_right _ hpL)⟩

end OrdowskiResta.CountingSplit
#print axioms OrdowskiResta.CountingSplit.split

#print axioms OrdowskiResta.CountingSplit.split_fixed

namespace OrdowskiResta.SparseCount
open Finset RadicalResidue PrimeExtensions

private theorem fibers {α β : Type*} [DecidableEq β] {M : Finset α} {J : Finset β}
    {label : α → β} {B : ℕ} (hJ : ∀ m ∈ M, label m ∈ J)
    (hB : ∀ j ∈ J, (M.filter (fun m => label m = j)).card ≤ B) :
    M.card ≤ J.card * B := by
  rw [card_eq_sum_card_fiberwise (f:=label) (t:=J) hJ]
  simpa using sum_le_sum hB

/-- The fixed part R can contain all primes which occur with exponent at
least two in the original input. We count only the variable factor s=c*v. -/
theorem fixed_part (M : Finset ℕ) (R Y L : ℕ) (c v K : ℕ → ℕ)
    (hlog : Nat.log 2 (Y^3) < L)
    (hM : ∀ s ∈ M, c s * v s = s ∧ 0<c s ∧ c s ≤ Y^2 ∧ v s ≤ Y^3 ∧ K s ≤ L ∧
      1 < R*c s ∧ R*c s ≤ L*(R*c s-(R*c s).totient) ∧ (R*c s).Coprime (R*c s).totient ∧
      Squarefree (v s) ∧ (R*c s).Coprime (v s) ∧ testSum (R*c s*v s) = K s*(R*c s*v s) ∧
      (v s).primeFactors.card ≤ L ∧ v s ≤ Y*(v s).minFac) :
    M.card ≤ (L+1)*L^2*(Y^2 + 2*L^3*Y^2) := by
  classical
  by_cases hY : Y=0
  · subst Y
    have he : M=∅ := eq_empty_iff_forall_notMem.mpr (fun s hs => by
      obtain ⟨_,h1,h2,_⟩ := hM s hs
      simp at h2
      omega)
    simp [he]
  have hYpow := Nat.pow_le_pow_right (by omega : 1 ≤ Y) (by decide : 2 ≤ 3)
  let label (s : ℕ) := (K s,Nat.log 2 (c s),Nat.log 2 (v s))
  let J := (range (L+1)) ×ˢ ((range L) ×ˢ (range L))
  have hJ (s) (hs : s∈M) : label s ∈ J := by
    obtain ⟨_,_,hc, hv,hk,_⟩ := hM s hs
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),mem_product.mpr
      ⟨mem_range.mpr ((Nat.log_mono_right (b:=2) (hc.trans hYpow)).trans_lt hlog),
       mem_range.mpr ((Nat.log_mono_right (b:=2) hv).trans_lt hlog)⟩⟩
  have hbound (j) (_hj : j ∈ J) :
      (M.filter (fun s => label s=j)).card ≤ Y^2+2*L^3*Y^2 := by
    obtain ⟨k,i,a⟩ := j
    let B := M.filter fun s => label s=(k,i,a)
    change B.card ≤ _
    by_cases he : B.Nonempty
    · let T := 2^i
      let Z := 2^a
      have hT : 0<T := by dsimp [T]; positivity
      have hZ : 0<Z := by dsimp [Z]; positivity
      have dataB (s) (hs : s ∈ B) :
          s ∈ M ∧ K s=k ∧ T ≤ c s ∧ c s < 2*T ∧ Z ≤ v s ∧ v s ≤ 2*Z := by
        obtain ⟨hs,e⟩ := mem_filter.mp hs
        change (K s,Nat.log 2 (c s),Nat.log 2 (v s)) = (k,i,a) at e
        simp only [Prod.mk.injEq] at e
        obtain ⟨ek,ei,ea⟩ := e
        obtain ⟨_,hc,_,_,_,_,_,_,sv,_⟩ := hM s hs
        refine ⟨hs,ek,?_,?_,?_,?_⟩
        · simpa [T,ei] using (Nat.pow_log_le_self 2 hc.ne')
        · simpa [T,ei,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) (c s)
        · simpa [Z,ea] using (Nat.pow_log_le_self 2 sv.ne_zero)
        · exact (by simpa [Z,ea,pow_succ,mul_comm] using
                    Nat.lt_pow_succ_log_self (by decide : 1<2) (v s) : v s < 2*Z).le
      have hcore (b) (hb : b ∈ Ico T (2*T)) :
          (B.filter (fun s => c s=b)).card ≤ (T+2*L^3*Y^2)/T := by
        let F := B.filter fun s => c s=b
        change F.card ≤ _
        by_cases hF : F.Nonempty
        · let S := F.image v
          have info (s) (hs : s∈F) :=
            dataB s (mem_filter.mp hs).1
          obtain ⟨b0,h0⟩ := hF
          obtain ⟨_,hR1,hR2,hR3,_⟩ := (hM b0 (info b0 h0).1).2.2.2.2
          rw [(mem_filter.mp h0).2] at hR1 hR2 hR3
          have hbR : b ≤ R*b := Nat.le_mul_of_pos_left b
            (by
              by_contra! hh
              have hr0 : R=0 := by omega
              simp [hr0] at hR1)
          have hdata (w) (hw : w∈S) :
              Squarefree w ∧ (R*b).Coprime w ∧ testSum (R*b*w)=k*(R*b*w) ∧
              Z≤w ∧ w≤2*Z ∧ w.primeFactors.card≤L ∧ w≤Y*w.minFac := by
            obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
            obtain ⟨hm,hk,_,_,hz1,hz2⟩ := info s hs
            obtain ⟨_,_,_,_,_,_,_,_,sv,hcv,hk0,hL,hYv⟩ := hM s hm
            rw [(mem_filter.mp hs).2] at hcv hk0
            exact ⟨sv,hcv,hk ▸ hk0,hz1,hz2,hL,hYv⟩
          have himg : F.card ≤ S.card := by
            apply card_le_card_of_injOn v (fun s hs => mem_image_of_mem v hs)
            intro u hu w hw ev
            have hau := (hM u (info u hu).1).1
            have haw := (hM w (info w hw).1).1
            rw [(mem_filter.mp hu).2] at hau
            rw [(mem_filter.mp hw).2,←ev] at haw
            exact hau.symm.trans haw
          exact himg.trans (SecondOrderCounting.bin_bound S hR1 hZ hT
            ((mem_Ico.mp hb).1.trans hbR) hR2 hR3 hdata)
        · simp [not_nonempty_iff_eq_empty.mp hF]
      obtain ⟨s,hs⟩ := he
      have hTY := (dataB s hs).2.2.1.trans (hM s (dataB s hs).1).2.2.1
      have hh := fibers (M:=B) (J:=Ico T (2*T)) (label:=c)
        (fun s hs => mem_Ico.mpr ⟨(dataB s hs).2.2.1,(dataB s hs).2.2.2.1⟩) hcore
      rw [Nat.card_Ico,show 2*T-T=T by omega] at hh
      exact hh.trans ((Nat.mul_div_le _ _).trans (by omega))
    · simp [not_nonempty_iff_eq_empty.mp he]
  simpa [J,card_product,pow_two,mul_assoc] using fibers hJ hbound

end OrdowskiResta.SparseCount
#print axioms OrdowskiResta.SparseCount.fixed_part

namespace OrdowskiResta.SparseCount
open Finset RadicalResidue PrimeExtensions

private theorem card_le_log {m : ℕ} (hm : 0 < m) : m.primeFactors.card ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2^m.primeFactors.card = ∏ _ ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)

private theorem quotient_le {m k : ℕ} (hm : 0 < m) (hk : testSum m=k*m) :
    k ≤ m.primeFactors.card+1 := by
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [←hk,add_mul,one_mul]
  have h : complementarySum m ≤ m.primeFactors.card*m := by
    unfold complementarySum
    simpa using (sum_le_sum (s:=m.primeFactors)
      (fun (p : ℕ) _ => Nat.div_le_self m p))
  unfold testSum
  linarith only [h,Nat.totient_le m]

/-- Explicit finite bound for the original power sum on all squarefree
composites through Y³. The right side grows as Y² times six powers of log Y. -/
theorem squarefree_two_thirds (M : Finset ℕ) {Y : ℕ} (hY : 1 ≤ Y)
    (hs : ∀ m ∈ M, 1 < m ∧ ¬m.Prime ∧ Squarefree m ∧ m ≤ Y^3 ∧
      powerSum m ≡ m.totient [MOD m]) :
    let L := Nat.log 2 (Y^3)+1
    M.card ≤ Y^2 + (L+1)*L^2*(Y^2+2*L^3*Y^2) := by
  intro L
  let B := M.filter fun m => Y^2 < m
  have split (m) (hm : m∈B) := by
    obtain ⟨hm',hl⟩ := mem_filter.mp hm
    obtain ⟨_,hc,hsf,hi,hg⟩ := hs m hm'
    exact CountingSplit.split hY hl hi hc hsf hg
  choose! c v hc hv heq hsize hmin hratio using split
  let K (m : ℕ) := testSum m / m
  have hbox (m) (hm : m∈B) :
      c m*v m=m ∧ 0<c m ∧ c m≤Y^2 ∧ v m≤Y^3 ∧ K m≤L ∧
      1<1*c m ∧ 1*c m≤L*(1*c m-(1*c m).totient) ∧
      (1*c m).Coprime (1*c m).totient ∧ Squarefree (v m) ∧ (1*c m).Coprime (v m) ∧
      testSum (1*c m*v m)=K m*(1*c m*v m) ∧ (v m).primeFactors.card≤L ∧
      v m ≤ Y*(v m).minFac := by
    obtain ⟨h1,_,hsf,hhi,hg⟩ := hs m (mem_filter.mp hm).1
    have hpos : 0 < m := by omega
    have hcs : Squarefree (c m*v m) := (heq m hm).symm ▸ hsf
    have hcv := Nat.coprime_of_squarefree_mul hcs
    have hvpos : 0<v m := (hv m hm).le
    have hvm : v m ≤ m := (Nat.le_mul_of_pos_left _ (hc m hm).le).trans_eq (heq m hm)
    have hks : testSum m = K m*m := (Nat.div_mul_cancel ((local_test hpos dvd_rfl).mp hg)).symm
    have hkbound := (quotient_le hpos hks).trans (Nat.succ_le_succ
      ((card_le_log hpos).trans (Nat.log_mono_right hhi)))
    have hnormal := SmallCompletion.coprime_totient_of_squarefree_pass hsf hg
    rw [←heq m hm,Nat.totient_mul hcv] at hnormal
    simp only [one_mul]
    refine ⟨heq m hm,(hc m hm).le,hsize m hm,hvm.trans hhi,hkbound,hc m hm,hratio m hm,
      hnormal.of_dvd (dvd_mul_right ..) (dvd_mul_right ..),
      hcs.squarefree_of_dvd (dvd_mul_left ..),hcv,?_,?_,hmin m hm⟩
    · rwa [heq m hm]
    · exact ((card_le_log hvpos).trans (Nat.log_mono_right (hvm.trans hhi))).trans (Nat.le_succ _)
  have hb := fixed_part B 1 Y L c v K (Nat.lt_succ_self _) hbox
  have hsmall : (M \ B).card ≤ Y^2 := by
    calc
      _ ≤ (Icc 1 (Y^2)).card := card_le_card (by
        intro m hm
        have hh := mem_sdiff.mp hm
        have hpos := (hs m hh.1).1
        exact mem_Icc.mpr ⟨by omega,le_of_not_gt (fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩))⟩)
      _ = _ := by simp
  have he := card_sdiff_add_card_eq_card (show B ⊆ M from filter_subset ..)
  omega

end OrdowskiResta.SparseCount
#print axioms OrdowskiResta.SparseCount.squarefree_two_thirds

namespace OrdowskiResta.PowerfulFactor
open Finset RadicalResidue

def repeatedPart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p ≠ 1), p^m.factorization p

def singlePart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def radical (h : ℕ) : ℕ := ∏ p ∈ h.primeFactors, p

private theorem prod_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hne)
  · intro p hp
    exact (hS p hp).squarefree

/-- Separate all prime powers of exponent ≥2 from the primes of exponent one. -/
theorem decompose {m : ℕ} (hm : 0 < m) :
    let h := repeatedPart m
    let s := singlePart m
    h*s = m ∧ 0 < h ∧ 0 < s ∧ h.Coprime s ∧ Squarefree s ∧
      ∀ p ∈ h.primeFactors, 2 ≤ h.factorization p := by
  intro h s
  let T := m.primeFactors.filter (fun p => m.factorization p = 1)
  let D := m.primeFactors.filter (fun p => m.factorization p ≠ 1)
  have ht (p : ℕ) (hp : p ∈ T) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hd (p : ℕ) (hp : p ∈ D) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have he : h*s = m := by
    change (∏ p ∈ D, p^m.factorization p)*(∏ p ∈ T, p) = m
    have heq : (∏ p ∈ T, p) = ∏ p ∈ T, p^m.factorization p := by
      apply prod_congr rfl
      intro p hp
      simp [(mem_filter.mp hp).2]
    rw [heq,mul_comm,Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have sq : Squarefree s := prod_squarefree ht
  have hpos : 0 < h := Nat.pos_of_ne_zero fun hz => by simp [hz] at he; omega
  have spos : 0 < s := Nat.pos_of_ne_zero sq.ne_zero
  have hc : h.Coprime s := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hd p hp) (ht q hq)).mpr
    rintro rfl
    exact (mem_filter.mp hp).2 (mem_filter.mp hq).2
  refine ⟨he,hpos,spos,hc,sq,?_⟩
  intro p hph
  have prime := Nat.prime_of_mem_primeFactors hph
  have dvdh := Nat.dvd_of_mem_primeFactors hph
  have hps : ¬p ∣ s := prime.coprime_iff_not_dvd.mp (hc.of_dvd_left dvdh)
  have hdvd : h ∣ m := ⟨s,he.symm⟩
  have hpm := Nat.mem_primeFactors.mpr ⟨prime,dvdh.trans hdvd,hm.ne'⟩
  have hs0 := Nat.factorization_eq_zero_of_not_dvd hps
  have hsval : m.factorization p = h.factorization p := by
    rw [←he,Nat.factorization_mul hpos.ne' spos.ne',Finsupp.add_apply,hs0,add_zero]
  have hne : m.factorization p ≠ 1 := by
    intro he1
    apply hps
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) (show p ∈ T from mem_filter.mpr ⟨hpm,he1⟩)
  have hpos' := prime.factorization_pos_of_dvd hm.ne' (dvdh.trans hdvd)
  omega

/-- Replacing the powerful component by its radical preserves the original
power-sum test and makes the complete product squarefree. -/
theorem transfer {m : ℕ} (hm : 0 < m) :
    let h := repeatedPart m
    let s := singlePart m
    let R := radical h
    0 < R ∧ R.Coprime s ∧ Squarefree (R*s) ∧ (R*s).primeFactors = m.primeFactors ∧
      ((powerSum m ≡ m.totient [MOD m]) ↔ powerSum (R*s) ≡ (R*s).totient [MOD R*s]) := by
  intro h s R
  obtain ⟨he,hpos,spos,hc,sq,_⟩ := decompose hm
  have Rdiv : R ∣ h := Nat.prod_primeFactors_dvd _
  have Rsq : Squarefree R := prod_squarefree (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have Rpos : 0 < R := Nat.pos_of_ne_zero Rsq.ne_zero
  have Rcop := hc.of_dvd_left Rdiv
  have hps : (R*s).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul Rpos.ne' spos.ne']
    have hR : R.primeFactors = h.primeFactors := Nat.primeFactors_prod_primeFactors _
    rw [hR, ← Nat.primeFactors_mul hpos.ne' spos.ne']
    exact congrArg Nat.primeFactors he
  exact ⟨Rpos,Rcop,Nat.squarefree_mul_iff.mpr ⟨Rcop,Rsq,sq⟩,hps,
    same_support_iff m (R*s) hm (Nat.mul_pos Rpos spos) hps.symm⟩

end OrdowskiResta.PowerfulFactor
#print axioms OrdowskiResta.PowerfulFactor.decompose
#print axioms OrdowskiResta.PowerfulFactor.transfer

namespace OrdowskiResta.FixedPowerfulCount
open Finset RadicalResidue PrimeExtensions PowerfulFactor

private theorem prime_completion {R p q : ℕ} (hR : 1 < R) (hp : p.Prime) (hq : q.Prime)
    (sp : Squarefree (R*p)) (sq : Squarefree (R*q))
    (gp : powerSum (R*p) ≡ (R*p).totient [MOD R*p])
    (gq : powerSum (R*q) ≡ (R*q).totient [MOD R*q]) : p = q := by
  have row := SmallCompletion.common_core sp sq gp gq
  rw [Nat.totient_prime hp, Nat.totient_prime hq, Nat.sub_sub_self hp.one_le,
    Nat.sub_sub_self hq.one_le, one_mul, one_mul] at row
  have small (r : ℕ) (hr : r.Prime) (sr : Squarefree (R*r))
      (gr : powerSum (R*r) ≡ (R*r).totient [MOD R*r]) : r < R := by
    have hc := Nat.coprime_of_squarefree_mul sr
    rw [Nat.mul_comm R r] at gr
    have hd := ((extension_iff R r (by omega) hr hc.symm).mp gr).1
    have hpos := Nat.totient_pos.mpr (by omega : 0 < R)
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.totient_lt R hR)) hd).trans_lt (by omega)
  exact (row.eq_of_lt_of_lt (small q hq sq gq) (small p hp sp gp)).symm

private theorem quotient_le_card {m k : ℕ} (hm : 0 < m) (hk : testSum m = k*m) :
    k ≤ m.primeFactors.card+1 := by
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [←hk,add_mul,one_mul]
  have h : complementarySum m ≤ m.primeFactors.card*m := by
    unfold complementarySum
    simpa using (sum_le_sum (s:=m.primeFactors)
      (fun (p : ℕ) _ => Nat.div_le_self m p))
  unfold testSum
  linarith only [h,Nat.totient_le m]

/-- Uniform count for the variable prime factors, for a given
squarefree radical R of the powerful part. -/
theorem variable_factors (S : Finset ℕ) {R Y L : ℕ} (hY : 1 ≤ Y)
    (hlog : Nat.log 2 (Y^3) < L)
    (hs : ∀ s ∈ S, 0 < R ∧ 0 < s ∧ s ≤ Y^3 ∧ Squarefree (R*s) ∧
      (powerSum (R*s) ≡ (R*s).totient [MOD R*s]) ∧
      2 ≤ (R*s).primeFactors.card ∧ (R*s).primeFactors.card+1 ≤ L) :
    S.card ≤ (Y^2+1)+(L+1)*L^2*(Y^2+2*L^3*Y^2) := by
  classical
  let P := S.filter Nat.Prime
  let N := S \ P
  let B := N.filter fun s => Y^2 < s
  have hP : P.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨pm,pp⟩ := mem_filter.mp hp
    obtain ⟨qm,qp⟩ := mem_filter.mp hq
    obtain ⟨hr,_,_,sp,gp,hcard,_⟩ := hs p pm
    obtain ⟨_,_,_,sq,gq,_,_⟩ := hs q qm
    have hr1 : 1 < R := by
      by_contra! h
      have hz : R = 1 := by omega
      simp [hz,pp.primeFactors] at hcard
    exact prime_completion hr1 pp qp sp sq gp gq
  have info (s) (hm : s ∈ B) : s ∈ S ∧ ¬ s.Prime ∧ Y^2 < s := by
    obtain ⟨hN,hgt⟩ := mem_filter.mp hm
    obtain ⟨hS,hn⟩ := mem_sdiff.mp hN
    exact ⟨hS,fun hp => hn (mem_filter.mpr ⟨hS,hp⟩),hgt⟩
  have splitter (s) (hm : s ∈ B) := by
    obtain ⟨hS,hcom,hgt⟩ := info s hm
    obtain ⟨hr,_,hlim,hsf,hg,_,hcard⟩ := hs s hS
    exact CountingSplit.split_fixed hr hY hgt hlim hcom hsf hg (by omega : (R*s).primeFactors.card ≤ L)
  choose! c v hc hv he hcy hvy hrc hdr using splitter
  let K (s : ℕ) := testSum (R*s)/(R*s)
  have box (s) (hm : s ∈ B) :
      c s*v s = s ∧ 0 < c s ∧ c s ≤ Y^2 ∧ v s ≤ Y^3 ∧ K s ≤ L ∧
      1 < R*c s ∧ R*c s ≤ L*(R*c s-(R*c s).totient) ∧ (R*c s).Coprime (R*c s).totient ∧
      Squarefree (v s) ∧ (R*c s).Coprime (v s) ∧
      testSum (R*c s*v s) = K s*(R*c s*v s) ∧ (v s).primeFactors.card ≤ L ∧
      v s ≤ Y*(v s).minFac := by
    obtain ⟨hr,hs0,hlim,hsf,hg,hcard,hbound⟩ := hs s (info s hm).1
    have hpos := Nat.mul_pos hr hs0
    have equ : R*c s*v s = R*s := by rw [mul_assoc,he s hm]
    have hsq : Squarefree (R*c s*v s) := equ.symm ▸ hsf
    have hcop := Nat.coprime_of_squarefree_mul hsq
    have hnorm := SmallCompletion.coprime_totient_of_squarefree_pass hsf hg
    have hrcop : (R*c s).Coprime (R*c s).totient := by
      rw [←equ,Nat.totient_mul hcop] at hnorm
      exact hnorm.of_dvd (dvd_mul_right ..) (dvd_mul_right ..)
    have hks : testSum (R*s) = K s*(R*s) := (Nat.div_mul_cancel ((local_test hpos dvd_rfl).mp hg)).symm
    have hdv : v s ∣ R*s := ⟨R*c s,equ.symm.trans (mul_comm ..)⟩
    have hsub := Nat.primeFactors_mono hdv hpos.ne'
    have hsv : v s ≤ s := (Nat.le_mul_of_pos_left _ (hc s hm).le).trans_eq (he s hm)
    exact ⟨he s hm,(hc s hm).le,hcy s hm,hsv.trans hlim,(quotient_le_card hpos hks).trans hbound,
      hrc s hm,hdr s hm,hrcop,hsq.squarefree_of_dvd (dvd_mul_left ..),hcop,
      equ.symm ▸ hks,(card_le_card hsub).trans (by omega),hvy s hm⟩
  have hb := SparseCount.fixed_part B R Y L c v K hlog box
  have small : (N \ B).card ≤ Y^2 := by
    calc
      _ ≤ (Icc 1 (Y^2)).card := card_le_card (by
        intro s hm
        obtain ⟨hn,nb⟩ := mem_sdiff.mp hm
        have hh := (hs s (mem_sdiff.mp hn).1).2.1
        exact mem_Icc.mpr ⟨hh,le_of_not_gt (fun h => nb (mem_filter.mpr ⟨hn,h⟩))⟩)
      _ = _ := by simp
  have hbN := card_sdiff_add_card_eq_card (show B ⊆ N from filter_subset ..)
  have hpS := card_sdiff_add_card_eq_card (show P ⊆ S from filter_subset ..)
  change N.card + P.card = S.card at hpS
  omega

/-- The original integers sharing the same powerful part satisfy the
same uniform bound with scale determined by the remaining factor m/h. -/
theorem fixed_powerful (M : Finset ℕ) {h Y L : ℕ} (hY : 1 ≤ Y)
    (hlog : Nat.log 2 (Y^3) < L) (hM : ∀ m ∈ M, 0 < m ∧ repeatedPart m = h ∧
      m/h ≤ Y^3 ∧ (powerSum m ≡ m.totient [MOD m]) ∧ 2 ≤ m.primeFactors.card ∧
      m.primeFactors.card+1 ≤ L) :
    M.card ≤ (Y^2+1)+(L+1)*L^2*(Y^2+2*L^3*Y^2) := by
  classical
  let S := M.image singlePart
  have args (m) (hm : m ∈ M) : h*singlePart m = m :=
    (hM m hm).2.1 ▸ (decompose (hM m hm).1).1
  have hcard : M.card ≤ S.card := by
    apply card_le_card_of_injOn singlePart (fun m hm => mem_image_of_mem _ hm)
    intro a ha b hb he
    rw [←args a ha,←args b hb,he]
  apply hcard.trans
  apply variable_factors (R:=radical h) S hY hlog
  intro s hs
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
  obtain ⟨hm0,he,hlim,hg,hcard,hbound⟩ := hM m hm
  obtain ⟨em,hp,sp,_,_,_⟩ := decompose hm0
  obtain ⟨rpos,_,hsq,hps,hiff⟩ := transfer hm0
  rw [he] at em hp rpos hsq hps hiff
  have hd : m/h = singlePart m := (congrArg (fun x => x/h) em.symm).trans (Nat.mul_div_cancel_left _ hp)
  refine ⟨rpos,sp,hd ▸ hlim,hsq,hiff.mp hg,?_,?_⟩ <;> rwa [hps]

end OrdowskiResta.FixedPowerfulCount
#print axioms OrdowskiResta.FixedPowerfulCount.fixed_powerful

namespace OrdowskiResta.PowerfulSum
open Finset

/-- Positive integers in which each prime divisor occurs at least twice.
The empty support gives the powerful integer one. -/
def Powerful (h : ℕ) : Prop := 0<h ∧ ∀ p ∈ h.primeFactors, 2 ≤ h.factorization p

private def bases (h : ℕ) : ℕ × ℕ :=
  (∏ p ∈ h.primeFactors, p^((h.factorization p-3*(h.factorization p%2))/2),
   ∏ p ∈ h.primeFactors, p^(h.factorization p%2))

private theorem bases_spec {h : ℕ} (hh : Powerful h) :
    (bases h).1^2*(bases h).2^3=h := by
  dsimp [bases]
  rw [← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hh.1.ne').symm
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul,← pow_mul,← pow_add]
  congr 1
  have := hh.2 p hp
  omega

theorem powerful_representation {h : ℕ} (hh : Powerful h) : ∃ a b : ℕ, a^2*b^3=h :=
  ⟨_,_,bases_spec hh⟩

/-- The series over all powerful positive integers converges in the
half-plane of real exponents s > 1/2. -/
theorem summable_powerful {s : ℝ} (hs : 1/2<s) :
    Summable (fun h : {h : ℕ // Powerful h} => (h.val:ℝ)^(-s)) := by
  let f (h : {h : ℕ // Powerful h}) := bases h.val
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact (bases_spec x.property).symm.trans
      ((congrArg (fun z : ℕ × ℕ => z.1^2*z.2^3) he).trans (bases_spec y.property))
  have h2 := Real.summable_nat_rpow.mpr (by linarith : 2*(-s) < -1)
  have h3 := Real.summable_nat_rpow.mpr (by linarith : 3*(-s) < -1)
  have h := (h2.mul_of_nonneg h3 (fun _ => by positivity) (fun _ => by positivity)).comp_injective hf
  apply h.congr
  intro x
  change ((f x).1:ℝ)^(2*(-s)) * ((f x).2:ℝ)^(3*(-s)) = (x.val:ℝ)^(-s)
  have he : (f x).1^2*(f x).2^3 = x.val := bases_spec x.property
  have hcast := congrArg (fun n : ℕ => (n:ℝ)) he
  push_cast at hcast
  rw [←hcast,Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_natCast_mul (by positivity) 2,←Real.rpow_natCast_mul (by positivity) 3]
  norm_num

/-- Uniform bound for every finite collection of powerful numbers at the
weight h^(-2/3), including h=1. -/
theorem partial_sum_bound :
    ∃ C : ℝ, 0<C ∧ ∀ H : Finset ℕ, (∀ h ∈ H, 0<h ∧ ∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
      ∑ h ∈ H, (h:ℝ)^(-(2/3:ℝ)) ≤ C := by
  classical
  let A : Set ℕ := {h | Powerful h}
  let F := A.indicator (fun h : ℕ => (h:ℝ)^(-(2/3:ℝ)))
  have hsum : Summable F := summable_subtype_iff_indicator.mp (summable_powerful (s:=2/3) (by norm_num))
  have hpos (h : ℕ) : 0 ≤ F h := by
    by_cases hh : h∈A
    · simp only [F,Set.indicator_of_mem hh]; positivity
    · simp [F,hh]
  refine ⟨(∑' h, F h)+1, by have hsum0 : 0 ≤ ∑' h, F h := tsum_nonneg hpos; linarith, ?_⟩
  intro H hH
  have hident : ∑ h ∈ H, (h:ℝ)^(-(2/3:ℝ)) = ∑ h ∈ H, F h :=
    sum_congr rfl (fun h hh => (Set.indicator_of_mem (show h∈A from hH h hh) (fun t : ℕ => (t:ℝ)^(-(2/3:ℝ)))).symm)
  rw [hident]
  linarith only [hsum.sum_le_tsum H (fun h _ => hpos h)]

end OrdowskiResta.PowerfulSum
#print axioms OrdowskiResta.PowerfulSum.summable_powerful
#print axioms OrdowskiResta.PowerfulSum.partial_sum_bound

namespace OrdowskiResta.CountingScale

/-- Round a positive real cube root upwards with uniform control of the
square and cube of the rounded cutoff. -/
theorem cube_scale {x h : ℕ} (hh : 0<h) (hx : h≤x) :
    ∃ Y : ℕ, 1≤Y ∧ x ≤ h*Y^3 ∧ Y^3 ≤ 8*x ∧
      (Y:ℝ)^2 ≤ 4*(x:ℝ)^(2/3:ℝ)*(h:ℝ)^(-(2/3:ℝ)) := by
  let t : ℝ := (x:ℝ)/h
  have hhr : (0:ℝ)<h := by exact_mod_cast hh
  have h1 : 1 ≤ t := (one_le_div hhr).mpr (by exact_mod_cast hx)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one h1
  let u : ℝ := t^(1/3:ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow h1 (by norm_num)
  let Y : ℕ := ⌈u⌉₊
  have hlu : u ≤ (Y:ℝ) := Nat.le_ceil _
  have hhu : (Y:ℝ) ≤ 2*u := by
    have := Nat.ceil_lt_add_one (by linarith : 0≤u)
    dsimp only [Y]
    linarith
  have hc : u^3=t := by
    dsimp [u]
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    norm_num
  have hsq : u^2=t^(2/3:ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    norm_num
  have hY : (1:ℝ) ≤ Y := hu.trans hlu
  have hlo : t ≤ (Y:ℝ)^3 := hc ▸ pow_le_pow_left₀ (by linarith) hlu 3
  have hhi := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ Y) hhu 3
  have hhi2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ Y) hhu 2
  rw [mul_pow,hc] at hhi
  rw [mul_pow,hsq] at hhi2
  refine ⟨Y,by exact_mod_cast hY,?_,?_,?_⟩
  · have e := (div_le_iff₀ hhr).mp hlo
    exact_mod_cast (by simpa only [mul_comm] using e : (x:ℝ) ≤ h*(Y:ℝ)^3)
  · have hx0 : (0:ℝ) ≤ x := by positivity
    have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
    have htx : t ≤ x := div_le_self hx0 hh1
    exact_mod_cast (hhi.trans (show (2:ℝ)^3*t≤8*x by linarith))
  · dsimp only [t] at hhi2
    rw [Real.div_rpow (by positivity) hhr.le] at hhi2
    rw [Real.rpow_neg hhr.le]
    simpa only [div_eq_mul_inv,mul_assoc,show (2:ℝ)^2=4 by norm_num] using hhi2

theorem box_growth (Y L : ℕ) (hY : 1≤Y) (hL : 1≤L) :
    Y^2+1+(L+1)*L^2*(Y^2+2*L^3*Y^2) ≤ 8*L^6*Y^2 := by
  have ha : Y^2+1 ≤ 2*Y^2 := by have := Nat.one_le_pow 2 Y hY; omega
  have hb : L+1 ≤ 2*L := by omega
  have hc : Y^2 ≤ L^3 *Y^2 := Nat.le_mul_of_pos_left _ (pow_pos hL 3)
  have hd : Y^2+2*L^3*Y^2 ≤ 3*L^3*Y^2 := by linarith
  have he := Nat.mul_le_mul (Nat.mul_le_mul_right (L^2) hb) hd
  have hf : 2*Y^2 ≤ 2*L^6*Y^2 := by
    have := Nat.mul_le_mul_left (2*Y^2) (Nat.one_le_pow 6 L hL)
    simpa [mul_assoc,mul_left_comm,mul_comm] using this
  calc
    _ ≤ 2*L^6*Y^2+(2*L*L^2)*(3*L^3*Y^2) := Nat.add_le_add (ha.trans hf) he
    _ = _ := by ring

end OrdowskiResta.CountingScale

namespace OrdowskiResta.SparseCount
open Finset RadicalResidue PowerfulFactor

/-- Uniform two-thirds counting bound on all original exceptional integers,
including arbitrary prime exponents, with an absolute constant. -/
theorem all_two_thirds :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℕ, 0 < x → ∀ M : Finset ℕ,
    (∀ m ∈ M, 0 < m ∧ m ≤ x ∧ 2 ≤ m.primeFactors.card ∧ powerSum m ≡ m.totient [MOD m]) →
    (M.card : ℝ) ≤ D*(x:ℝ)^(2/3:ℝ)*(Nat.log 2 (8*x)+2 : ℝ)^6 := by
  classical
  obtain ⟨C,hC,hseries⟩ := PowerfulSum.partial_sum_bound
  refine ⟨32*C,by positivity,?_⟩
  intro x hx M hM
  let L := Nat.log 2 (8*x)+2
  have hL : 1≤L := by dsimp [L]; omega
  let H := M.image repeatedPart
  let F (h : ℕ) := M.filter (fun m => repeatedPart m=h)
  have hd (m) (hm : m ∈ M) := decompose (hM m hm).1
  have ph (h) (hh : h ∈ H) : 0<h ∧ h≤x ∧ ∀ p∈h.primeFactors, 2≤h.factorization p := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hh
    obtain ⟨he,hp,hs,_,_,hpow⟩ := hd m hm
    exact ⟨hp,((Nat.le_mul_of_pos_right _ hs).trans_eq he).trans (hM m hm).2.1,hpow⟩
  have fiber (h) (hh : h∈H) :
      ((F h).card:ℝ) ≤ (32*(x:ℝ)^(2/3:ℝ)*(L:ℝ)^6)*(h:ℝ)^(-(2/3:ℝ)) := by
    obtain ⟨hp,hx',_⟩ := ph h hh
    obtain ⟨Y,hY,hs,hYx,hyr⟩ := CountingScale.cube_scale hp hx'
    have hl : Nat.log 2 (Y^3)<L := (Nat.log_mono_right hYx).trans_lt (by dsimp [L]; omega)
    have hb := FixedPowerfulCount.fixed_powerful (F h) (h:=h) hY hl (by
      intro m hm
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      obtain ⟨hm0,hmx,hcard,hg⟩ := hM m hm
      have hmdiv : m/h≤Y^3 := Nat.div_le_of_le_mul (by simpa only [mul_comm] using hmx.trans hs)
      have hc : m.primeFactors.card ≤ Nat.log 2 m := by
        apply Nat.le_log_of_pow_le (by decide)
        calc
          2^m.primeFactors.card = ∏ _ ∈ m.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ m := Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd _)
      have hlog := Nat.log_mono_right (b:=2) (hmx.trans (show x≤8*x by omega))
      exact ⟨hm0, he, hmdiv, hg, hcard, by dsimp [L]; omega⟩)
    have hc : ((F h).card:ℝ) ≤ 8*(L:ℝ)^6*(Y:ℝ)^2 := by
      exact_mod_cast hb.trans (CountingScale.box_growth Y L hY hL)
    have hr := mul_le_mul_of_nonneg_left hyr (show (0:ℝ) ≤ 8*(L:ℝ)^6 by positivity)
    nlinarith only [hc,hr]
  have e := card_eq_sum_card_fiberwise (s:=M) (t:=H) (f:=repeatedPart)
    (fun m hm => mem_image_of_mem repeatedPart hm)
  have hs := hseries H (fun h hh => ⟨(ph h hh).1,(ph h hh).2.2⟩)
  change (M.card:ℝ) ≤ 32*C*(x:ℝ)^(2/3:ℝ)*(Nat.log 2 (8*x)+2:ℝ)^6
  have el : (Nat.log 2 (8*x)+2:ℝ)=(L:ℝ) := by simp [L]
  rw [el,e,Nat.cast_sum]
  have hsum := sum_le_sum fiber
  rw [← mul_sum] at hsum
  have hpos : (0:ℝ) ≤ 32*(x:ℝ)^(2/3:ℝ)*(L:ℝ)^6 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hs hpos
  exact hsum.trans (hscaled.trans_eq (by ring))

end OrdowskiResta.SparseCount
#print axioms OrdowskiResta.SparseCount.all_two_thirds
