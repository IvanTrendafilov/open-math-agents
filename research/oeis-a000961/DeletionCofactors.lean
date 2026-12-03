import PrimePowerResidues

/-! Deleting different primes gives an exact difference of scaled quotients.
A common prime-to-base part at three primes then gives a three-term S-unit equation. -/
namespace PrimeDeletionCofactors
open Finset OrdowskiResta OrdowskiResta.DeletionGaps

private theorem shifted_le (S : Finset ℕ) : shiftProd S ≤ kernelProd S :=
  prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le ..)

theorem coordinate {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hp1 : 1 ≤ p)
    (hl : kernelProd (S.erase p) ≡ shiftProd (S.erase p) [MOD p]) :
    p^2 * gap S p + shiftProd (S.erase p) = kernelProd S - shiftProd S := by
  have hn : p * kernelProd (S.erase p) = kernelProd S := mul_prod_erase S id hp
  have ha : (p-1)*shiftProd (S.erase p) = shiftProd S := mul_prod_erase S (fun x => x-1) hp
  have hg := mul_gap S p hl
  zify [hp1, shifted_le] at hn ha hg ⊢
  linear_combination (p:ℤ)*hg + hn - ha

theorem pair_difference {S : Finset ℕ} {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (hp1 : 1 ≤ p) (hpq : p < q)
    (hl : ∀ t ∈ S, kernelProd (S.erase t) ≡ shiftProd (S.erase t) [MOD t]) :
    q^2 * gap S q = p^2 * gap S p + (q-p)*shiftProd ((S.erase p).erase q) := by
  have hqp : q ∈ S.erase p := mem_erase.mpr ⟨hpq.ne',hq⟩
  have hpq' : p ∈ S.erase q := mem_erase.mpr ⟨hpq.ne,hp⟩
  have ha : (q-1)*shiftProd ((S.erase p).erase q) = shiftProd (S.erase p) :=
    mul_prod_erase (S.erase p) (fun x => x-1) hqp
  have hb : (p-1)*shiftProd ((S.erase q).erase p) = shiftProd (S.erase q) :=
    mul_prod_erase (S.erase q) (fun x => x-1) hpq'
  have hcomm : (S.erase q).erase p = (S.erase p).erase q := by
    ext x; simp [and_left_comm]
  rw [hcomm] at hb
  have hx := coordinate hp hp1 (hl p hp)
  have hy := coordinate hq (by omega) (hl q hq)
  zify [hp1, show 1≤q by omega, hpq.le] at ha hb ⊢
  exact_mod_cast (show (q:ℤ)^2 * gap S q = (p:ℤ)^2 * gap S p +
      (q-p)*shiftProd ((S.erase p).erase q) by
    have he : (q:ℤ)^2*gap S q + shiftProd (S.erase q) = (p:ℤ)^2*gap S p + shiftProd (S.erase p) := by
      exact_mod_cast hy.trans hx.symm
    linear_combination he - ha + hb)

theorem shifted_twos (S : Finset ℕ) (ho : ∀ p ∈ S, Odd p) : 2^S.card ∣ shiftProd S := by
  change 2^S.card ∣ ∏ p ∈ S, (p-1)
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨u,hu⟩ := ho p hp
  exact ⟨u,by omega⟩

/-- The factor d cancels from the equation even when it is arbitrarily large. -/
theorem three_term {C N d p q r P Q R : ℤ} (hd : d ≠ 0)
    (hp : (p-1)*d*P+N=C*p) (hq : (q-1)*d*Q+N=C*q)
    (hr : (r-1)*d*R+N=C*r) :
    (r-q)*(p-1)*P+(q-p)*(r-1)*R=(r-p)*(q-1)*Q := by
  apply mul_left_cancel₀ hd
  linear_combination (r-q)*hp + (q-p)*hr - (r-p)*hq

end PrimeDeletionCofactors
#print axioms PrimeDeletionCofactors.coordinate
#print axioms PrimeDeletionCofactors.pair_difference
#print axioms PrimeDeletionCofactors.shifted_twos
#print axioms PrimeDeletionCofactors.three_term
