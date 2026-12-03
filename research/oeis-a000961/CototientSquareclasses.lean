import Mathlib

/-! Separating squareclasses using a large prime factor of the cototient. -/
namespace CototientSquareclasses

theorem distinct_at_large_prime {c n d u v p q l : ℕ} (hl : Nat.Prime l)
    (hdiv : l ∣ c) (hd : l.Coprime d) (hc : 0<c)
    (hu : 0<u) (hv : 0<v) (hshort : u+v<l) (hp : c*p=n+d*u^2)
    (hq : c*q=n+d*v^2) : p=q := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hc0 : (c : ZMod l)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hdiv
  have hd0 : (d : ZMod l)≠0 := by
    intro hh
    exact (hl.coprime_iff_not_dvd.mp hd) ((ZMod.natCast_eq_zero_iff ..).mp hh)
  have he : (d : ZMod l)*((u:ZMod l)^2-(v:ZMod l)^2)=0 := by
    have h1 := congrArg (fun x : ℕ => (x : ZMod l)) hp
    have h2 := congrArg (fun x : ℕ => (x : ZMod l)) hq
    push_cast at h1 h2
    rw [hc0,zero_mul] at h1 h2
    linear_combination h2-h1
  have hf : ((u:ZMod l)-(v:ZMod l))*((u:ZMod l)+(v:ZMod l))=0 := by
    linear_combination (mul_eq_zero.mp he).resolve_left hd0
  have huv : u=v := by
    rcases mul_eq_zero.mp hf with h | h
    · have h' := (ZMod.natCast_eq_natCast_iff ..).mp (sub_eq_zero.mp h)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : u<l),
        Nat.mod_eq_of_lt (by omega : v<l)] using h'
    · have h' : ((u+v:ℕ):ZMod l)=0 := by push_cast; exact h
      have hh := Nat.le_of_dvd (by omega : 0<u+v) ((ZMod.natCast_eq_zero_iff ..).mp h')
      omega
  apply Nat.eq_of_mul_eq_mul_left hc
  rw [hp,hq,huv]

end CototientSquareclasses
#print axioms CototientSquareclasses.distinct_at_large_prime
