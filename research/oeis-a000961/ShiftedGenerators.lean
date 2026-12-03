import Mathlib

/-! A minimal generating family for an lcm admits distinct witness primes.
This is the algebraic part of the shifted-prime matching argument. -/
namespace PrimeShiftedGenerators
open Finset

theorem representative_primes {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℕ)
    (hp : ∀ i ∈ S, v i≠0) (hmin : ∀ i ∈ S, ¬ v i ∣ (S.erase i).lcm v) :
    ∃ f : S → ℕ, Function.Injective f ∧ ∀ i, (f i).Prime ∧ f i ∣ v i := by
  have hex (i : S) : ∃ p : ℕ, p.Prime ∧ p∣v i ∧
      ∀ j ∈ S, j≠i → (v j).factorization p < (v i).factorization p := by
    have hl : (S.erase i.val).lcm v ≠ 0 := lcm_ne_zero_iff.mpr fun j hj => hp j (mem_of_mem_erase hj)
    have hbad := mt (Nat.factorization_le_iff_dvd (hp i i.property) hl).mp (hmin i i.property)
    change ¬ ∀ p : ℕ, (v i).factorization p ≤ ((S.erase i.val).lcm v).factorization p at hbad
    push Not at hbad
    obtain ⟨p,hp'⟩ := hbad
    have hpos : 0<(v i).factorization p := by omega
    have hm : p ∈ (v i).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    refine ⟨p,Nat.prime_of_mem_primeFactors hm,Nat.dvd_of_mem_primeFactors hm,?_⟩
    intro j hj hji
    have he : j ∈ S.erase i.val := mem_erase.mpr ⟨hji,hj⟩
    exact lt_of_le_of_lt ((Nat.factorization_le_iff_dvd (hp j hj) hl).mpr (dvd_lcm he) p) hp'
  choose f hprime hd hmax using hex
  refine ⟨f,?_,fun i => ⟨hprime i,hd i⟩⟩
  intro i j he
  by_contra hn
  have hne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
  have hi := hmax i j j.property hne.symm
  have hj := hmax j i i.property hne
  rw [←he] at hj
  omega

/-- Hall's strict inequality on some subset follows whenever no distinct
assignment of prime factors of the specified integers exists. -/
theorem deficient_subfamily {ι : Type*} [Fintype ι] (v : ι → ℕ)
    (hn : ¬ ∃ f : ι → ℕ, Function.Injective f ∧ ∀ i, (f i).Prime ∧ f i∣v i)
    : ∃ J : Finset ι, (J.biUnion fun i => (v i).primeFactors).card < J.card := by
  by_contra! h
  obtain ⟨f,hf,hm⟩ := HallMarriageTheorem.hall_hard_inductive (t := fun i => (v i).primeFactors) h
  exact hn ⟨f,hf,fun i => ⟨Nat.prime_of_mem_primeFactors (hm i),Nat.dvd_of_mem_primeFactors (hm i)⟩⟩

end PrimeShiftedGenerators
#print axioms PrimeShiftedGenerators.representative_primes
#print axioms PrimeShiftedGenerators.deficient_subfamily
