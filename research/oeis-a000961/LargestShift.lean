import ShiftedWindow

/-! Replacing the largest-prime test by one shifted modulus.
No bound on the proposed largest prime and no real window are needed. -/
namespace PrimePowerWindow
open Finset

theorem lower_density (S : Finset ℕ) {q : ℕ} (hq : 2≤q)
    (hp : ∀ p ∈ S, 2≤p ∧ p<q) : kernel S ≤ (q-1)*lowerProduct S := by
  induction S using Finset.induction_on_max generalizing q with
  | empty => simp [kernel,lowerProduct]; omega
  | insert p T hmax ih =>
    have h := hp p (mem_insert_self ..)
    have hn : p ∉ T := fun ht => (hmax p ht).false
    have ht := ih h.1 fun t hT => ⟨(hp t (mem_insert_of_mem hT)).1,hmax t hT⟩
    simp only [kernel,lowerProduct,prod_insert hn] at *
    calc
      _ ≤ p*((p-1)*∏ t ∈ T, (t-1)) := Nat.mul_le_mul_left p ht
      _ ≤ (q-1)*((p-1)*∏ t ∈ T, (t-1)) := Nat.mul_le_mul_right _ (by omega)

/-- The residue of A modulo D occurs once in the open interval (0,N)
when the neighboring representatives straddle its endpoints. -/
theorem isolate_residue {N A D L : ℕ} (ha : A≤D) (hn : N≤A+D) (hL : 0<L) (hl : L<N)
    (h : L ≡ A [MOD D]) : L=A := by
  rcases lt_trichotomy L A with h' | h' | h'
  · have := Nat.le_of_dvd (show 0<A-L by omega) ((Nat.modEq_iff_dvd' h'.le).mp h)
    omega
  · exact h'
  · have := Nat.le_of_dvd (show 0<L-A by omega) ((Nat.modEq_iff_dvd' h'.le).mp h.symm)
    omega

/-- Retaining the rows at T and substituting the whole shifted factor q-1
for the last row characterizes equality at the canonical representative. -/
theorem largest_shift (S : Finset ℕ) {q L : ℕ} (hq : 2≤q)
    (hp : ∀ p ∈ S, 2≤p ∧ p<q) (hc : (kernel S).Coprime (q-1))
    (hL : 0<L) (hl : L<q*kernel S) :
    L=(q-1)*lowerProduct S ↔
      L ≡ (q-1)*lowerProduct S [MOD kernel S] ∧ q-1 ∣ L := by
  constructor
  · rintro rfl; exact ⟨Nat.ModEq.refl _,dvd_mul_right _ _⟩
  · rintro ⟨hu, hf⟩
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hu,(Nat.modEq_zero_iff_dvd.mpr hf).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (q-1) (lowerProduct S))).symm⟩
    have hs : lowerProduct S ≤ kernel S := Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
    have hm := lower_density S hq hp
    apply isolate_residue (D := kernel S*(q-1)) _ _ hL hl hh
    · simpa only [Nat.mul_comm (kernel S)] using Nat.mul_le_mul_left (q-1) hs
    · have hq' : q=(q-1)+1 := by omega
      calc
        q*kernel S = (q-1)*kernel S+kernel S := by conv_lhs => lhs; rw [hq']
                                                   ring
        _ ≤ _ := by linarith only [hm,Nat.mul_comm (q-1) (kernel S)]

/-- If the entire shifted product A divides L, all passing primes divide
L/A-1 unless L=A. In particular the largest original row suffices. -/
theorem full_shift_one_row {L A N q : ℕ} (ha : 0<A) (hL : 0<L) (hl : L<N)
    (hsize : N≤q*A) (hc : q.Coprime A) (hf : A ∣ L) (hp : L ≡ A [MOD q]) : L=A := by
  obtain ⟨j,rfl⟩ := hf
  have h : j ≡ 1 [MOD q] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    simpa using hp
  have hj : j<q := by
    apply (Nat.mul_lt_mul_left ha).mp
    simpa [Nat.mul_comm q A] using hl.trans_le hsize
  have hj0 : j ≠ 0 := by intro hj0; simp [hj0] at hL
  have hq : 1<q := by omega
  have h1 : j=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hq] using h
  simp [h1]

end PrimePowerWindow
#print axioms PrimePowerWindow.largest_shift
#print axioms PrimePowerWindow.full_shift_one_row
