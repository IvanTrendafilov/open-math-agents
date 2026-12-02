import OMAReductions.R_oeis_a000961_R1

/-! Following @GarnetCullet's local power-sum argument, sum the congruences
in the naturals and cancel the two common factors. -/

open Finset

private lemma countNonmultiples (p s : ℕ) (hp : 0 < p) :
    (∑ k ∈ range (p * s), if p ∣ k then 0 else 1) = (p - 1) * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.mul_succ]
    congr 1
    calc
      _ = ∑ j ∈ range p, if j = 0 then 0 else 1 := by
        apply sum_congr rfl
        intro j hj
        simp [Nat.dvd_add_right (dvd_mul_right p s), Nat.dvd_iff_mod_eq_zero,
          Nat.mod_eq_of_lt (mem_range.mp hj)]
      _ = _ := by simp [sum_ite, filter_ne', hp]

theorem OMA.solution : OMA.R_oeis_a000961_R1.H1 := by
  intro p e t hp ht hc
  dsimp only
  rw [Nat.totient_mul (hc.pow_left _)]
  let q := p ^ (e + 1)
  have he : e + 1 ≤ q.totient * t.totient := by
    have h₁ := (Nat.lt_two_pow_self (n := e)).trans_le (Nat.pow_le_pow_left hp.two_le e)
    have h₂ := hp.two_le
    have h₃ := Nat.totient_pos.mpr ht
    dsimp [q]
    rw [Nat.totient_prime_pow_succ hp]
    calc e + 1 ≤ p ^ e := h₁
      _ ≤ p ^ e * (p - 1) * t.totient := by
        simpa using Nat.mul_le_mul (Nat.le_mul_of_pos_right (p ^ e) (by omega : 0 < p - 1)) h₃
  have term (k : ℕ) : k ^ (q.totient * t.totient) ≡
      (if p ∣ k then 0 else 1) [MOD q] := by
    split_ifs with hk
    · exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow_of_dvd hk _).trans (pow_dvd_pow k he))
    · have h := (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right (e+1))).pow t.totient
      simpa only [← pow_mul, one_pow] using h
  have hsum := Nat.ModEq.sum (s := range (q * t)) (fun k _ => term k)
  change (_ ≡ q.totient * t.totient [MOD q]) ↔ _
  refine Iff.trans ⟨fun h => hsum.symm.trans h, fun h => hsum.trans h⟩ ?_
  have hcount : q * t = p * (p ^ e * t) := by dsimp [q]; ring
  rw [hcount, countNonmultiples _ _ hp.pos]
  dsimp [q]
  rw [Nat.totient_prime_pow_succ hp, pow_succ,
    show (p - 1) * (p ^ e * t) = p ^ e * ((p - 1) * t) by ring,
    Nat.mul_assoc, Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ hp.ne_zero)]
  exact ⟨Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)), Nat.ModEq.mul_left _⟩
