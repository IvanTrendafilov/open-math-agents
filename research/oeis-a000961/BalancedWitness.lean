import PrimePowerResidues

/-! A squarefree example passing the original congruence at every prime except
its largest. It obeys the largest-prime size bound and the real window. -/
namespace PrimeBalancedWitness
open OrdowskiResta.RadicalResidue OrdowskiResta.PrimeExtensions

private theorem cert_2 : Nat.Prime 2 := by norm_num

private theorem cert_3 : Nat.Prime 3 := by norm_num

private theorem cert_5 : Nat.Prime 5 := by norm_num

private theorem cert_7 : Nat.Prime 7 := by norm_num

private theorem cert_3797 : Nat.Prime 3797 := by norm_num

private theorem cert_212633 : Nat.Prime 212633 := by
  apply lucas_primality 212633 3
  · change (3 : ZMod 212633)^212632=1
    reduce_mod_char
  · intro r hr hd
    rw [show 212633-1=2*(2*(2*(7*(3797)))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_7, Nat.prime_dvd_prime_iff_eq hr cert_3797] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_36643 : Nat.Prime 36643 := by norm_num

private theorem cert_317 : Nat.Prime 317 := by norm_num

private theorem cert_27893 : Nat.Prime 27893 := by norm_num

private theorem cert_557861 : Nat.Prime 557861 := by
  apply lucas_primality 557861 3
  · change (3 : ZMod 557861)^557860=1
    reduce_mod_char
  · intro r hr hd
    rw [show 557861-1=2*(2*(5*(27893))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_5, Nat.prime_dvd_prime_iff_eq hr cert_27893] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_23430163 : Nat.Prime 23430163 := by
  apply lucas_primality 23430163 3
  · change (3 : ZMod 23430163)^23430162=1
    reduce_mod_char
  · intro r hr hd
    rw [show 23430163-1=2*(3*(7*(557861))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_3, Nat.prime_dvd_prime_iff_eq hr cert_7, Nat.prime_dvd_prime_iff_eq hr cert_557861] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_843485869 : Nat.Prime 843485869 := by
  apply lucas_primality 843485869 2
  · change (2 : ZMod 843485869)^843485868=1
    reduce_mod_char
  · intro r hr hd
    rw [show 843485869-1=2*(2*(3*(3*(23430163)))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_3, Nat.prime_dvd_prime_iff_eq hr cert_23430163] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_534770040947 : Nat.Prime 534770040947 := by
  apply lucas_primality 534770040947 2
  · change (2 : ZMod 534770040947)^534770040946=1
    reduce_mod_char
  · intro r hr hd
    rw [show 534770040947-1=2*(317*(843485869)) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_317, Nat.prime_dvd_prime_iff_eq hr cert_843485869] at hd
    rcases hd with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_391911572208418421 : Nat.Prime 391911572208418421 := by
  apply lucas_primality 391911572208418421 2
  · change (2 : ZMod 391911572208418421)^391911572208418420=1
    reduce_mod_char
  · intro r hr hd
    rw [show 391911572208418421-1=2*(2*(5*(36643*(534770040947)))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_5, Nat.prime_dvd_prime_iff_eq hr cert_36643, Nat.prime_dvd_prime_iff_eq hr cert_534770040947] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_10000000000007116093499161 : Nat.Prime 10000000000007116093499161 := by
  apply lucas_primality 10000000000007116093499161 13
  · change (13 : ZMod 10000000000007116093499161)^10000000000007116093499160=1
    reduce_mod_char
  · intro r hr hd
    rw [show 10000000000007116093499161-1=2*(2*(2*(3*(5*(212633*(391911572208418421)))))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_3, Nat.prime_dvd_prime_iff_eq hr cert_5, Nat.prime_dvd_prime_iff_eq hr cert_212633, Nat.prime_dvd_prime_iff_eq hr cert_391911572208418421] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_11 : Nat.Prime 11 := by norm_num

private theorem cert_76649 : Nat.Prime 76649 := by norm_num

private theorem cert_17 : Nat.Prime 17 := by norm_num

private theorem cert_43 : Nat.Prime 43 := by norm_num

private theorem cert_83 : Nat.Prime 83 := by norm_num

private theorem cert_433 : Nat.Prime 433 := by norm_num

private theorem cert_907 : Nat.Prime 907 := by norm_num

private theorem cert_41 : Nat.Prime 41 := by norm_num

private theorem cert_24179 : Nat.Prime 24179 := by norm_num

private theorem cert_499634857 : Nat.Prime 499634857 := by
  apply lucas_primality 499634857 5
  · change (5 : ZMod 499634857)^499634856=1
    reduce_mod_char
  · intro r hr hd
    rw [show 499634857-1=2*(2*(2*(3*(3*(7*(41*(24179))))))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_3, Nat.prime_dvd_prime_iff_eq hr cert_7, Nat.prime_dvd_prime_iff_eq hr cert_41, Nat.prime_dvd_prime_iff_eq hr cert_24179] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_2285833592210973367873 : Nat.Prime 2285833592210973367873 := by
  apply lucas_primality 2285833592210973367873 5
  · change (5 : ZMod 2285833592210973367873)^2285833592210973367872=1
    reduce_mod_char
  · intro r hr hd
    rw [show 2285833592210973367873-1=2*(2*(2*(2*(2*(2*(3*(17*(43*(83*(433*(907*(499634857)))))))))))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_3, Nat.prime_dvd_prime_iff_eq hr cert_17, Nat.prime_dvd_prime_iff_eq hr cert_43, Nat.prime_dvd_prime_iff_eq hr cert_83, Nat.prime_dvd_prime_iff_eq hr cert_433, Nat.prime_dvd_prime_iff_eq hr cert_907, Nat.prime_dvd_prime_iff_eq hr cert_499634857] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_7709101796412671497660293389 : Nat.Prime 7709101796412671497660293389 := by
  apply lucas_primality 7709101796412671497660293389 2
  · change (2 : ZMod 7709101796412671497660293389)^7709101796412671497660293388=1
    reduce_mod_char
  · intro r hr hd
    rw [show 7709101796412671497660293389-1=2*(2*(11*(76649*(2285833592210973367873)))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_11, Nat.prime_dvd_prime_iff_eq hr cert_76649, Nat.prime_dvd_prime_iff_eq hr cert_2285833592210973367873] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_120000000000085393121989933 : Nat.Prime 120000000000085393121989933 := by
  apply lucas_primality 120000000000085393121989933 5
  · change (5 : ZMod 120000000000085393121989933)^120000000000085393121989932=1
    reduce_mod_char
  · intro r hr hd
    rw [show 120000000000085393121989933-1=2*(2*(3*(10000000000007116093499161))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_3, Nat.prime_dvd_prime_iff_eq hr cert_10000000000007116093499161] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem cert_15418203592825342995320586779 : Nat.Prime 15418203592825342995320586779 := by
  apply lucas_primality 15418203592825342995320586779 2
  · change (2 : ZMod 15418203592825342995320586779)^15418203592825342995320586778=1
    reduce_mod_char
  · intro r hr hd
    rw [show 15418203592825342995320586779-1=2*(7709101796412671497660293389) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr cert_2, Nat.prime_dvd_prime_iff_eq hr cert_7709101796412671497660293389] at hd
    rcases hd with rfl | rfl <;> reduce_mod_char <;> decide

abbrev X : ℕ := 120000000000085393121989933
abbrev Q : ℕ := 15418203592825342995320586779
abbrev U : ℕ := 10000000000007116093499161
abbrev V : ℕ := 7709101796412671497660293389
abbrev T : ℕ := X*455
abbrev N : ℕ := Q*T
abbrev A : ℕ := 288*(X-1)*(Q-1)
abbrev R : ℕ := 191*X*Q+455*(X+Q)
abbrev L : ℕ := N-R%N
abbrev B : ℕ := 6*8*14*(X+1)*(Q+1)

private theorem core_totient : (455:ℕ).totient=288 := by
  rw [show (455:ℕ)=5*(7*13) by decide, Nat.totient_mul (by decide : Nat.Coprime 5 (7*13)),
    Nat.totient_mul (by decide : Nat.Coprime 7 13),Nat.totient_prime (by decide : Nat.Prime 5),
    Nat.totient_prime (by decide : Nat.Prime 7),Nat.totient_prime (by decide : Nat.Prime 13)]

private theorem core : testSum 455=479 := by
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h13 : Nat.Prime 13 := by decide
  have hset : (455:ℕ).primeFactors = {5,7,13} := by
    change (5*(7*13) : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      h5.primeFactors, h7.primeFactors, h13.primeFactors]
    decide
  norm_num [testSum,complementarySum,hset,core_totient]

private theorem step (n p a b : ℕ) (hn : 0<n) (hp : p.Prime) (hc : p.Coprime n)
    (h : n.totient=a ∧ testSum n=b) :
    (p*n).totient=(p-1)*a ∧ testSum (p*n)=p*b+(n-a) := by
  rw [Nat.totient_mul hc,Nat.totient_prime hp,insert_testSum n p hn hp hc,h.1,h.2]
  exact ⟨rfl,rfl⟩

private theorem state : T.totient=288*(X-1) ∧ testSum N=A+R := by
  have ht := step 455 X 288 479 (by decide) cert_120000000000085393121989933 (by decide) ⟨core_totient,core⟩
  have hq := step T Q ((X-1)*288) (X*479+(455-288)) (by decide) cert_15418203592825342995320586779 (by decide) ht
  exact ⟨ht.1.trans (Nat.mul_comm _ _),hq.2.trans (by decide)⟩

/-- The factor left untested by the power condition has prime order V.
Consequently every exponent smaller than V admits a root. -/
theorem bounded_powers (d : ℕ) (hd : 0<d) (hdv : d<V) :
    ∃ a : ZMod Q, a^d*(T:ZMod Q)=(T.totient:ZMod Q) := by
  let z : ZMod Q := 14604935711005984243919061276
  have he : z*(T:ZMod Q)=(T.totient:ZMod Q) := by
    rw [state.1]; dsimp [z,T,X,Q]; reduce_mod_char
  have ho : orderOf z = V := by
    let _ : Fact V.Prime := ⟨cert_7709101796412671497660293389⟩
    apply orderOf_eq_prime
    · dsimp [z,V,Q]; reduce_mod_char
    · dsimp [z,Q]; decide
  have hcop : d.Coprime (orderOf z) := by
    rw [ho,Nat.coprime_comm,cert_7709101796412671497660293389.coprime_iff_not_dvd]
    exact fun h => hdv.not_ge (Nat.le_of_dvd hd h)
  obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨z^a,?_⟩
  rw [←pow_mul,Nat.mul_comm a d,pow_mul,ha,he]

/-- The entire totient is 6912*U*V. Both excluded factors are prime and
larger than 10^25, while 6912 itself divides the prescribed target L. -/
theorem joint_witness : X.Prime ∧ Q.Prime ∧ U.Prime ∧ V.Prime ∧
    10^25 < U ∧ 10^25 < V ∧ A=6912*U*V ∧ 6912∣L ∧
    X<Q ∧ Q≤T-T.totient ∧ 4*N^2<5*L*B ∧ L*B<N^2 ∧
    (powerSum N ≡ N.totient [MOD T]) ∧ ¬ (powerSum N ≡ N.totient [MOD Q]) := by
  refine ⟨cert_120000000000085393121989933,cert_15418203592825342995320586779,cert_10000000000007116093499161,cert_7709101796412671497660293389,by decide,by decide,by decide,by decide,
    by decide,by rw [state.1]; decide,by decide,by decide,?_,?_⟩
  · rw [local_test (by decide) (dvd_mul_left T Q),state.2]; decide
  · rw [local_test (by decide) (dvd_mul_right Q T),state.2]; decide

end PrimeBalancedWitness
#print axioms PrimeBalancedWitness.joint_witness
#print axioms PrimeBalancedWitness.bounded_powers
