import PrimePowerResidues

namespace OrdowskiResta.CompletionSieve
open Finset SupportBound

def gapAt (k : ℤ) (s : Finset ℕ) := k*prodPrimes s - numerator s
def cot (s : Finset ℕ) := prodPrimes s - prodPred s
def del (s : Finset ℕ) := ∑ p ∈ s, ∏ q ∈ s.erase p, (q:ℤ)

theorem insert_gap (k : ℤ) (T : Finset ℕ) (q : ℕ) (hq : q ∉ T) :
    gapAt k (insert q T) = q * gapAt k T - cot T ∧
      cot (insert q T) = q*cot T + prodPred T := by
  simp only [gapAt, cot, numerator,prodPrimes,prodPred,prod_insert hq,
    OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert T q hq]
  constructor <;> ring

/-- If changing one retained prime from q to the smaller p crosses k, the
real completion at the larger-prime support exceeds pq/(q-p). The gap for
this k is the gap computed by the integer division in reduction R2. -/
theorem exchange_crossing (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime)
    (p q : ℕ) (hp : p.Prime) (hpq : p < q) (hpT : p ∉ T) (hqT : q ∉ T)
    (k : ℤ) (hi : gapAt k (insert p T) ≤ 0) (hlo : 0 < gapAt k (insert q T)) :
    let S := insert q T
    let g := (numerator S / prodPrimes S + 1)*prodPrimes S - numerator S
    g = gapAt k S ∧ 0 < g ∧ (p:ℤ)*q*g < ((q:ℤ)-p)*cot S := by
  intro S g
  obtain ⟨h1,_⟩ := insert_gap k T p hpT
  obtain ⟨h2,h3⟩ := insert_gap k T q hqT
  have hA : 0 < prodPred T := prod_pos fun t ht => by have := (hT t ht).two_le; omega
  have hN : 0 < prodPrimes T := prod_pos fun t ht => by exact_mod_cast (hT t ht).pos
  have hp' : (1:ℤ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℤ) < p := by omega
  have hpq' : (p:ℤ) < q := by exact_mod_cast hpq
  have hq0 : (0:ℤ) < q := by omega
  have hpr : prodPrimes S = q*prodPrimes T := prod_insert hqT
  have hNQ : 0 < prodPrimes S := hpr ▸ mul_pos hq0 hN
  have hcN : cot T < prodPrimes T := by unfold cot; omega
  have hGle : gapAt k T < prodPrimes T := by
    by_contra! hh
    have hmul := mul_le_mul_of_nonneg_left hh hp0.le
    have hmul' := mul_le_mul_of_nonneg_right hp' hN.le
    linarith only [hmul,hmul',hi,h1,hcN]
  have hC0 : 0 ≤ cot T := by
    unfold cot; apply sub_nonneg.mpr
    exact prod_le_prod (fun t ht => by have := (hT t ht).one_le; omega) (fun _ _ => by omega)
  have hsmall : gapAt k S < prodPrimes S := by
    change gapAt k (insert q T) < _
    rw [h2,hpr]
    linarith only [mul_lt_mul_of_pos_left hGle hq0,hC0]
  have hdiv : numerator S / prodPrimes S = k-1 := by
    apply (Int.ediv_eq_iff_of_pos hNQ).mpr
    change 0 < k*prodPrimes S-numerator S at hlo
    change k*prodPrimes S-numerator S < prodPrimes S at hsmall
    constructor <;> linarith
  have hge : g = gapAt k S := by dsimp [g,gapAt]; rw [hdiv]; ring
  refine ⟨hge, hge.symm ▸ hlo, ?_⟩
  rw [hge]; change _ * _ * gapAt k (insert q T) < _ * cot (insert q T)
  rw [h2,h3]
  have hz : (p:ℤ)*gapAt k T ≤ cot T := by omega
  have he := mul_le_mul_of_nonneg_left hz (sq_nonneg (q:ℤ))
  nlinarith only [he,mul_pos (sub_pos.mpr hpq') hA]

/-- Roots of the exact completion equation modulo a fixed integer after
adjoining primes congruent to one modulo that integer. -/
theorem padding_state (M : ℕ) (T U : Finset ℕ) (hdis : Disjoint T U)
    (hres : ∀ p ∈ U, (p : ZMod M) = 1) :
    ((prodPrimes (T∪U) : ℤ) : ZMod M) = prodPrimes T ∧
    ((del (T∪U) : ℤ) : ZMod M) = (del T : ZMod M) + U.card * (prodPrimes T : ZMod M) ∧
    (U.Nonempty → ((prodPred (T∪U) : ℤ) : ZMod M) = 0) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    have hd := hdis.mono_right (subset_insert p U)
    obtain ⟨hpn,hdn,_⟩ := ih hd (fun q hq => hres q (mem_insert_of_mem hq))
    have hpt : p ∉ T∪U := by
      intro h; rcases mem_union.mp h with h | h
      · exact disjoint_left.mp hdis h (mem_insert_self ..)
      · exact hp h
    have hv := hres p (mem_insert_self ..)
    have hP : prodPrimes (insert p (T∪U)) = p*prodPrimes (T∪U) := prod_insert hpt
    have hA : prodPred (insert p (T∪U)) = ((p:ℤ)-1)*prodPred (T∪U) := prod_insert hpt
    have hD : del (insert p (T∪U)) = prodPrimes (T∪U)+p*del (T∪U) :=
      OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert _ _ hpt
    rw [union_insert,hP,hA,hD]
    push_cast
    rw [hv,hpn,hdn,card_insert_of_notMem hp]
    push_cast
    constructor
    · ring
    constructor
    · ring
    · intro _; ring

theorem padding_equation (M : ℕ) (T U : Finset ℕ) (hdis : Disjoint T U)
    (hne : U.Nonempty) (hres : ∀ p ∈ U, (p : ZMod M) = 1) (k z : ℤ) :
    ((z * gapAt k (T∪U) - cot (T∪U) : ℤ) : ZMod M) =
      (((z:ZMod M)*((k:ZMod M)-U.card)-1)*(prodPrimes T:ZMod M) - z*(del T:ZMod M)) := by
  obtain ⟨hn,hd,ha⟩ := padding_state M T U hdis hres
  change ((z*(k*prodPrimes (T∪U)-(prodPred (T∪U)+del (T∪U))) -
    (prodPrimes (T∪U)-prodPred (T∪U)) : ℤ) : ZMod M) = _
  push_cast
  rw [hn,hd,ha hne]
  ring

end OrdowskiResta.CompletionSieve
#print axioms OrdowskiResta.CompletionSieve.exchange_crossing
#print axioms OrdowskiResta.CompletionSieve.padding_equation

namespace OrdowskiResta.Sidon
open Finset Shifted RadicalResidue

/-- Passing at each retained prime of a squarefree number forces its
totient to be a unit modulo the whole retained part. -/
theorem coprime_totient_of_local {m d : ℕ} (hs : Squarefree m) (hd : d ∣ m)
    (h : powerSum m ≡ m.totient [MOD d]) : d.Coprime m.totient := by
  by_contra hn
  obtain ⟨p,hp,hpd,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨t,ht⟩ := hpd.trans hd
  subst m
  have hct := Nat.coprime_of_squarefree_mul hs
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
  have hh := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hpd h)
  change ((∑ k ∈ range (p*t), k^(p*t).totient : ℕ) : ZMod p) = _ at hh
  rw [power_sum_at_prime hp ht0 hct, (ZMod.natCast_eq_zero_iff ..).mpr hpt] at hh
  exact (hp.coprime_iff_not_dvd.mp hct) ((ZMod.natCast_eq_zero_iff ..).mp (neg_eq_zero.mp hh))

private theorem density_eq (n : ℕ) (hn : 0 < n) :
    unitDensity n.primeFactors = (n.totient:ℚ)/n := by
  rw [eq_div_iff (by exact_mod_cast hn.ne')]
  simpa [unitDensity,mul_comm,one_div] using (Nat.totient_eq_mul_prod_factors n).symm

private theorem density_unique {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (ha1 : a.Coprime a.totient) (hb1 : b.Coprime b.totient)
    (h : unitDensity a.primeFactors = unitDensity b.primeFactors) : a=b := by
  rw [density_eq a ha, density_eq b hb,
    div_eq_div_iff (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')] at h
  have he : a.totient*b = b.totient*a := by exact_mod_cast h
  exact dvd_antisymm (ha1.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _))
    (hb1.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left _ _))

private theorem normalized (m : ℕ) (hm : 0 < m) (hg : powerSum m ≡ m.totient [MOD m]) :
    ∃ k : ℤ, unitDensity m.primeFactors + reciprocalMass m.primeFactors = k := by
  obtain ⟨k,hk⟩ := SupportBound.integral_of_power_sum m hm hg
  exact ⟨k, by rwa [ratio_eq_density_add_mass _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)] at hk⟩

private theorem factor_inter_of_product {a b c d : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (h : a*b = c*d) :
    a.primeFactors ∩ b.primeFactors = c.primeFactors ∩ d.primeFactors := by
  ext p
  have he := congrArg (fun n : ℕ => n.factorization p) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul hc.ne_zero hd.ne_zero,
    Finsupp.add_apply] at he
  have hh (n : ℕ) : p ∈ n.primeFactors ↔ 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
  simp only [mem_inter, hh]
  have := ha.natFactorization_le_one p; have := hb.natFactorization_le_one p
  have := hc.natFactorization_le_one p; have := hd.natFactorization_le_one p
  omega

/-- If two pairs of squarefree solutions have the same product,
the two unordered pairs coincide. -/
theorem multiplicative_sidon {a b c d : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (hga : powerSum a ≡ a.totient [MOD a]) (hgb : powerSum b ≡ b.totient [MOD b])
    (hgc : powerSum c ≡ c.totient [MOD c]) (hgd : powerSum d ≡ d.totient [MOD d])
    (h : a*b=c*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ha0 := Nat.pos_of_ne_zero ha.ne_zero; have hb0 := Nat.pos_of_ne_zero hb.ne_zero
  have hc0 := Nat.pos_of_ne_zero hc.ne_zero; have hd0 := Nat.pos_of_ne_zero hd.ne_zero
  have hu : a.primeFactors ∪ b.primeFactors = c.primeFactors ∪ d.primeFactors := by
    rw [← Nat.primeFactors_mul ha.ne_zero hb.ne_zero, h, Nat.primeFactors_mul hc.ne_zero hd.ne_zero]
  have hi := factor_inter_of_product ha hb hc hd h
  have hs : reciprocalMass a.primeFactors + reciprocalMass b.primeFactors =
      reciprocalMass c.primeFactors + reciprocalMass d.primeFactors := by
    unfold reciprocalMass
    rw [← sum_union_inter, hu, hi, sum_union_inter]
  let f (n : ℕ) := unitDensity n.primeFactors
  have hm : f a*f b=f c*f d := by
    dsimp [f,unitDensity]
    rw [← prod_union_inter,hu,hi,prod_union_inter]
  have hbound (n : ℕ) (hn : 0 < n) : 0 < f n ∧ f n ≤ 1 := by
    dsimp [f]; rw [density_eq n hn]
    have hh : (0:ℚ)<n := by exact_mod_cast hn
    exact ⟨div_pos (by exact_mod_cast Nat.totient_pos.mpr hn) hh,
      (div_le_one hh).mpr (by exact_mod_cast Nat.totient_le n)⟩
  obtain ⟨ap,al⟩ := hbound a ha0; obtain ⟨bp,bl⟩ := hbound b hb0
  obtain ⟨cp,cl⟩ := hbound c hc0; obtain ⟨dp,dl⟩ := hbound d hd0
  obtain ⟨ka,kae⟩ := normalized a ha0 hga; obtain ⟨kb,kbe⟩ := normalized b hb0 hgb
  obtain ⟨kc,kce⟩ := normalized c hc0 hgc; obtain ⟨kd,kde⟩ := normalized d hd0 hgd
  have he : f a + f b - f c - f d = ((ka+kb-kc-kd : ℤ):ℚ) := by
    dsimp [f]; push_cast; linarith only [kae,kbe,kce,kde,hs]
  have hlt : f a+f b-f c-f d < 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr al) (sub_nonneg.mpr bl),hm,
      mul_nonneg (sub_nonneg.mpr cl) dp.le,cp]
  have hgt : -1 < f a+f b-f c-f d := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr cl) (sub_nonneg.mpr dl),hm,
      mul_nonneg (sub_nonneg.mpr al) bp.le,ap]
  rw [he] at hlt hgt
  have e1 : ka+kb-kc-kd < 1 := by exact_mod_cast hlt
  have e2 : -1 < ka+kb-kc-kd := by exact_mod_cast hgt
  rw [show ka+kb-kc-kd=0 by omega, Int.cast_zero] at he
  have hroots : (f a-f c)*(f a-f d)=0 := by linear_combination (f a)*he-hm
  have ha1 := coprime_totient_of_local ha dvd_rfl hga
  rcases mul_eq_zero.mp hroots with hac | had
  · have heq := density_unique ha0 hc0 ha1 (coprime_totient_of_local hc dvd_rfl hgc) (sub_eq_zero.mp hac)
    subst c
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left ha0 h⟩
  · have heq := density_unique ha0 hd0 ha1 (coprime_totient_of_local hd dvd_rfl hgd) (sub_eq_zero.mp had)
    subst d
    rw [mul_comm c a] at h
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left ha0 h⟩

end OrdowskiResta.Sidon
#print axioms OrdowskiResta.Sidon.multiplicative_sidon

namespace OrdowskiResta.Sidon
open RadicalResidue PrimeExtensions BlockObstructions

private theorem old_core {d a : ℕ} (hd : 0 < d) (ha : 0 < a) (hda : d.Coprime a)
    (h : powerSum (d*a) ≡ (d*a).totient [MOD d]) :
    (d.totient:ZMod d)*a.totient+a*complementarySum d = 0 := by
  have he := (ZMod.natCast_eq_zero_iff ..).mpr
    ((local_test (Nat.mul_pos hd ha) (dvd_mul_right d a)).mp h)
  unfold testSum at he
  rw [Nat.totient_mul hda, complementary_mul _ _ hd ha hda] at he
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using he

/-- When two inputs both pass at their common squarefree block d, their
complementary totient ratios coincide modulo d. -/
theorem overlap_congruence {d a b : ℕ} (hsa : Squarefree (d*a)) (hsb : Squarefree (d*b))
    (ha : powerSum (d*a) ≡ (d*a).totient [MOD d])
    (hb : powerSum (d*b) ≡ (d*b).totient [MOD d]) :
    a.totient*b ≡ b.totient*a [MOD d] := by
  have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul hsa.ne_zero)
  have hap := Nat.pos_of_ne_zero (right_ne_zero_of_mul hsa.ne_zero)
  have hbp := Nat.pos_of_ne_zero (right_ne_zero_of_mul hsb.ne_zero)
  have hda := Nat.coprime_of_squarefree_mul hsa
  have hdb := Nat.coprime_of_squarefree_mul hsb
  have hcop := coprime_totient_of_local hsa (dvd_mul_right d a) ha
  rw [Nat.totient_mul hda] at hcop
  have hu := (ZMod.isUnit_iff_coprime ..).mpr (hcop.of_dvd_right (dvd_mul_right _ _)).symm
  have he := old_core hd hap hda ha
  have hf := old_core hd hbp hdb hb
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  apply hu.mul_right_inj.mp
  linear_combination (b:ZMod d)*he-(a:ZMod d)*hf

/-- The common block multiplied by the common factor of both complementary
totients is smaller than the product of the distinct complementary blocks. -/
theorem overlap_bound {d a b : ℕ} (hsa : Squarefree (d*a)) (hsb : Squarefree (d*b))
    (ha : powerSum (d*a) ≡ (d*a).totient [MOD d*a])
    (hb : powerSum (d*b) ≡ (d*b).totient [MOD d*b]) (hne : a ≠ b) :
    d*Nat.gcd a.totient b.totient < a*b := by
  have ha1 := coprime_totient_of_local hsa dvd_rfl ha
  have hb1 := coprime_totient_of_local hsb dvd_rfl hb
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hsa)] at ha1
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hsb)] at hb1
  have hca : a.Coprime a.totient := ha1.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hcb : b.Coprime b.totient := hb1.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _)
  have ha0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hsa.ne_zero)
  have hb0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hsb.ne_zero)
  have hat := Nat.totient_pos.mpr ha0
  have hbt := Nat.totient_pos.mpr hb0
  have hxne : a.totient*b ≠ b.totient*a := by
    intro e
    exact hne (dvd_antisymm (hca.dvd_of_dvd_mul_left (e ▸ dvd_mul_left _ _))
      (hcb.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_left _ _)))
  let g := Nat.gcd a.totient b.totient
  have hcg : d.Coprime g := ha1.of_dvd (dvd_mul_right _ _) ((Nat.gcd_dvd_left ..).trans (dvd_mul_left _ _))
  have hg1 : g ∣ a.totient*b := (Nat.gcd_dvd_left ..).trans (dvd_mul_right _ _)
  have hg2 : g ∣ b.totient*a := (Nat.gcd_dvd_right ..).trans (dvd_mul_right _ _)
  have he := overlap_congruence hsa hsb (ha.of_dvd (dvd_mul_right _ _)) (hb.of_dvd (dvd_mul_right _ _))
  have bound (x y : ℕ) (hxy : x < y) (heq : x ≡ y [MOD d]) (hx : g ∣ x) (hy : g ∣ y)
      (hpos : 0<x) (hymax : y ≤ a*b) : d*g < a*b := by
    have hgxy := hcg.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hxy.le).mp heq) (Nat.dvd_sub hy hx)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hgxy
    omega
  rcases lt_or_gt_of_ne hxne with h | h
  · exact bound _ _ h he hg1 hg2 (Nat.mul_pos hat hb0)
      (by simpa [mul_comm] using Nat.mul_le_mul_left a (Nat.totient_le b))
  · exact bound _ _ h he.symm hg2 hg1 (Nat.mul_pos hbt ha0) (Nat.mul_le_mul_right b (Nat.totient_le _))

end OrdowskiResta.Sidon
#print axioms OrdowskiResta.Sidon.overlap_bound

namespace OrdowskiResta.Padding
open Finset RadicalResidue PrimeExtensions BlockObstructions

/-- A coprime block with the same size and totient modulo d preserves a
passing power-sum test on any divisor d of the old input. -/
theorem preserve_old {a v d : ℕ} (ha : 0 < a) (hv : 0 < v)
    (hc : a.Coprime v) (hd : d ∣ a) (he : v.totient ≡ v [MOD d])
    (hp : powerSum a ≡ a.totient [MOD d]) :
    powerSum (a*v) ≡ (a*v).totient [MOD d] := by
  have hold := (ZMod.natCast_eq_zero_iff ..).mpr ((local_test ha hd).mp hp)
  change ((a.totient+complementarySum a : ℕ):ZMod d) = 0 at hold
  rw [Nat.cast_add] at hold
  apply (local_test (Nat.mul_pos ha hv) (hd.trans (dvd_mul_right a v))).mpr
  apply (ZMod.natCast_eq_zero_iff ..).mp
  unfold testSum
  rw [Nat.totient_mul hc,complementary_mul _ _ ha hv hc]
  push_cast
  rw [(ZMod.natCast_eq_natCast_iff ..).mpr he,(ZMod.natCast_eq_zero_iff ..).mpr hd]
  linear_combination (v:ZMod d)*hold

/-- An even number of primes with 2q ≡ 1 mod n yields a block with
totient equal to its size modulo n. -/
theorem even_half_class (U : Finset ℕ) {n : ℕ}
    (hpr : ∀ q ∈ U, q.Prime) (he : Even U.card)
    (hhalf : ∀ q ∈ U, 2*q ≡ 1 [MOD n]) :
    (∏ q ∈ U, q).totient ≡ (∏ q ∈ U, q) [MOD n] := by
  rw [totient_prime_product U hpr]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast only [Nat.cast_prod]
  calc
    _ = ∏ q ∈ U, (-1:ZMod n)*(q:ZMod n) := by
      apply prod_congr rfl
      intro q hq
      rw [Nat.cast_sub (hpr q hq).one_le,Nat.cast_one]
      have hh := (ZMod.natCast_eq_natCast_iff ..).mpr (hhalf q hq)
      push_cast at hh
      linear_combination hh
    _ = _ := by rw [prod_mul_distrib,prod_const,he.neg_one_pow,one_mul]

/-- Passing the original core and the chosen largest prime after adjoining
an even set of distinct fresh primes. The final equality takes place in
the prime field of size z. The padding primes' own tests are unrestricted. -/
theorem prime_padding {n z : ℕ} [Fact z.Prime] (hn : 0 < n)
    (hzN : z.Coprime n) (hzA : ¬ z ∣ n.totient) (U : Finset ℕ)
    (hpr : ∀ q ∈ U, q.Prime) (hqn : ∀ q ∈ U, q.Coprime n)
    (hsmall : ∀ q ∈ U, q < z) (he : Even U.card)
    (hhalf : ∀ q ∈ U, 2*q ≡ 1 [MOD n])
    (hold : powerSum (z*n) ≡ (z*n).totient [MOD n]) :
    let v := ∏ q ∈ U, q
    let m := z*n*v
    (powerSum m ≡ m.totient [MOD n]) ∧
      ((powerSum m ≡ m.totient [MOD z]) ↔
       (∏ q ∈ U, (((q:ZMod z)-1)/(q:ZMod z))) = (n:ZMod z)/n.totient) := by
  intro v m
  have hz : z.Prime := Fact.out
  have hv : 0 < v := prod_pos fun q hq => (hpr q hq).pos
  have hcv : n.Coprime v := Nat.coprime_prod_right_iff.mpr (fun q hq => (hqn q hq).symm)
  have hqz (q) (hq : q ∈ U) := (Nat.coprime_primes hz (hpr q hq)).mpr (hsmall q hq).ne'
  have hzv : z.Coprime v := Nat.coprime_prod_right_iff.mpr hqz
  have hcast (q) (hq : q ∈ U) : (q:ZMod z) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr (hz.coprime_iff_not_dvd.mp (hqz q hq))
  have hvz : (v:ZMod z) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr (hz.coprime_iff_not_dvd.mp hzv)
  have hAz : (n.totient:ZMod z) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hzA
  constructor
  · exact preserve_old (Nat.mul_pos hz.pos hn) hv (Nat.Coprime.mul_left hzv hcv) (dvd_mul_left ..)
      (even_half_class U hpr he hhalf) hold
  · have heq : (∏ q ∈ U, (((q:ZMod z)-1)/(q:ZMod z))) = (v.totient:ZMod z)/v := by
      rw [prod_div_distrib]
      have hvT : (v.totient:ZMod z) = ∏ q ∈ U, ((q:ZMod z)-1) := by
        dsimp only [v]; rw [totient_prime_product U hpr,Nat.cast_prod]
        exact prod_congr rfl fun q hq => by rw [Nat.cast_sub (hpr q hq).one_le,Nat.cast_one]
      rw [hvT]; dsimp [v]; push_cast; rfl
    have hnew := localSum z 0 (n*v) hz (Nat.mul_pos hn hv) (Nat.Coprime.mul_right hzN hzv)
    change (powerSum (z*n*v) ≡ (z*n*v).totient [MOD z]) ↔ _
    rw [mul_assoc,heq,div_eq_div_iff hvz hAz]
    simp only [Nat.zero_add,pow_one] at hnew
    rw [show (powerSum (z*(n*v)) ≡ (z*(n*v)).totient [MOD z]) ↔ _ from hnew,
      Nat.totient_mul hcv, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,Nat.cast_mul]
    constructor <;> intro h <;> linear_combination -h

end OrdowskiResta.Padding
#print axioms OrdowskiResta.Padding.prime_padding

namespace OrdowskiResta.RowSieve
open Finset

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

abbrev NontrivialLetter (G : Type*) [One G] := {g : G // g ≠ 1}

def wordCount (t : ℕ) (a : G) : ℕ :=
  Fintype.card {w : Fin t → NontrivialLetter G // (∏ i, (w i : G)) = a}

private def tailEquiv (t : ℕ) (a : G) :
    {w : Fin (t+1) → NontrivialLetter G // (∏ i, (w i : G)) = a} ≃
    {w : Fin t → NontrivialLetter G // ¬ (∏ i, (w i : G)) = a} where
  toFun w := ⟨fun i => w.val i.succ, by
    intro h
    have he := w.property
    rw [Fin.prod_univ_succ, h] at he
    exact (w.val 0).property (mul_right_cancel (b := a) (by simpa only [one_mul] using he : (w.val 0 : G)*a=1*a))⟩
  invFun w := ⟨Fin.cons ⟨a/(∏ i, (w.val i : G)), by
      intro he
      exact w.property ((div_eq_one.mp he).symm)⟩ w.val, by
    simp [Fin.prod_univ_succ]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · apply Subtype.ext
      change a / (∏ i : Fin t, (w.val i.succ : G)) = w.val 0
      apply (div_eq_iff_eq_mul).mpr
      simpa only [Fin.prod_univ_succ] using w.property.symm
    · rfl
  right_inv w := by apply Subtype.ext; funext i; rfl

theorem wordCount_recurrence (t : ℕ) (a : G) :
    wordCount (t+1) a + wordCount t a = (Fintype.card G - 1)^t := by
  classical
  unfold wordCount
  rw [Fintype.card_congr (tailEquiv t a), Fintype.card_subtype_compl]
  have hc := Fintype.card_subtype_le (fun w : Fin t → NontrivialLetter G => (∏ i, (w i : G)) = a)
  rw [Nat.sub_add_cancel hc]
  simp [NontrivialLetter, Fintype.card_subtype_compl]

private theorem wordCount_zero (a : G) : wordCount 0 a = if a = 1 then 1 else 0 := by
  classical
  by_cases h : a = 1
  · subst a; simp [wordCount]
  · simp [wordCount, h, Ne.symm h]

/-- Exact number of ordered products of nonidentity elements with prescribed
product. Taking the group to be the units of a prime residue field counts the
possible residue tuples for the old prime's test. -/
theorem wordCount_formula (t : ℕ) (a : G) :
    (Fintype.card G : ℤ) * wordCount t a =
      ((Fintype.card G : ℤ) - 1)^t + (-1:ℤ)^t *
        (if a = 1 then (Fintype.card G : ℤ)-1 else -1) := by
  have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
  induction t with
  | zero => rw [wordCount_zero]; split <;> simp_all
  | succ t ih =>
    have hr := congrArg (fun k : ℕ => (k:ℤ)) (wordCount_recurrence t a)
    push_cast [h1] at hr
    rw [pow_succ, pow_succ]
    linear_combination (Fintype.card G : ℤ)*hr - ih

end OrdowskiResta.RowSieve
#print axioms OrdowskiResta.RowSieve.wordCount_formula

namespace OrdowskiResta.ProductSieve
open Finset

private theorem double_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (i : α → α)
    (hi : ∀ u ∈ S, i u ∈ S) (hii : ∀ u ∈ S, i (i u) = u)
    (hf : ∀ u ∈ S, ∀ v ∈ S, f u = f v ↔ u = v ∨ u = i v) :
    2*(S.image f).card = S.card + (S.filter (fun u => i u = u)).card := by
  classical
  let F := S.filter (fun u => i u = u)
  let I := S.image f
  have hsub : (F : Set α).MapsTo f I := fun _ hu => mem_image_of_mem _ (mem_filter.mp hu).1
  have hcS := card_eq_sum_card_image f S
  have hcF := card_eq_sum_card_fiberwise hsub
  change 2*I.card = S.card + F.card
  rw [hcS,hcF, ← sum_add_distrib]
  have he (b) (hb : b ∈ I) :
      (S.filter (fun u => f u = b)).card + (F.filter (fun u => f u = b)).card = 2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have hs : S.filter (fun u => f u = f v) = {v,i v} := by
      ext u
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hu,he⟩; exact (hf u hu v hv).mp he
      · rintro (rfl | rfl)
        · exact ⟨hv,rfl⟩
        · exact ⟨hi v hv,(hf _ (hi v hv) v hv).mpr (Or.inr rfl)⟩
    have hF : F.filter (fun u => f u = f v) =
        (S.filter (fun u => f u = f v)).filter (fun u => i u = u) := by
      ext; simp [F,and_left_comm,and_comm]
    rw [hF,hs]
    by_cases hfix : i v = v
    · simp [Finset.filter_singleton, hfix]
    · simp [Finset.filter_insert, Finset.filter_singleton, hfix, hii v hv, Ne.symm hfix]
  rw [sum_congr rfl he]
  simp [Nat.mul_comm]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def eligible (h : K) : Finset K := ((univ.erase 0).erase 1).erase h

def products (h : K) : Finset K :=
  (eligible h).image (fun u => (1+h-(u+h/u))⁻¹)

private theorem eligible_iff (h u : K) :
    u ∈ eligible h ↔ u ≠ h ∧ u ≠ 1 ∧ u ≠ 0 := by simp [eligible]

private theorem prod_count (h : K) (hh : h ≠ 0) :
    2*(products h).card = (eligible h).card +
      ((eligible h).filter (fun u => u^2 = h)).card := by
  let f (u : K) := (1+h-(u+h/u))⁻¹
  let i (u : K) := h/u
  have hi (u) (hu : u ∈ eligible h) : i u ∈ eligible h := by
    obtain ⟨hna,h1,h0⟩ := (eligible_iff _ _).mp hu
    apply (eligible_iff _ _).mpr
    dsimp [i]
    refine ⟨?_,(fun hdiv => hna ((div_eq_one_iff_eq h0).mp hdiv).symm), div_ne_zero hh h0⟩
    intro he
    have e := (div_eq_iff h0).mp he
    apply h1
    exact mul_left_cancel₀ hh (by simpa only [mul_one] using e.symm : h*u=h*1)
  have hii (u) (hu : u ∈ eligible h) : i (i u) = u := by
    have h0 := ((eligible_iff _ _).mp hu).2.2
    dsimp [i]; field_simp
  have hf (u) (hu : u ∈ eligible h) (v) (hv : v ∈ eligible h) :
      f u = f v ↔ u=v ∨ u=i v := by
    have hu0 := ((eligible_iff _ _).mp hu).2.2
    have hv0 := ((eligible_iff _ _).mp hv).2.2
    dsimp [f,i]
    rw [inv_inj,sub_right_inj]
    constructor
    · intro e
      field_simp at e
      have he : (u-v)*(u*v-h)=0 := by linear_combination e
      rcases mul_eq_zero.mp he with e | e
      · exact Or.inl (sub_eq_zero.mp e)
      · exact Or.inr ((eq_div_iff hv0).mpr (sub_eq_zero.mp e))
    · rintro (rfl | rfl)
      · rfl
      · field_simp; ring
  have hd := double_count (eligible h) f i hi hii hf
  convert hd using 2
  congr 1
  apply congrArg Finset.card
  apply filter_congr
  intro u hu
  have hu0 := ((eligible_iff _ _).mp hu).2.2
  simp [i,div_eq_iff hu0,pow_two,eq_comm]

/-- Precisely the product residue classes of two nonzero fresh prime residues
whose joint contribution to an old prime's test equals h. -/
theorem mem_products_iff (h M : K) (hh : h ≠ 0) :
    M ∈ products h ↔ ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ x*y=M ∧ (x-1)*(y-1)=h*M := by
  constructor
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨huH,hu1,hu0⟩ := (eligible_iff _ _).mp hu
    have hx0 : 1-u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    have hv1 : h/u ≠ 1 := fun e => huH (by field_simp at e; exact e.symm)
    have hy0 : 1-h/u ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
    have hj : 1+h-(u+h/u)=(1-u)*(1-h/u) := by field_simp; ring
    rw [hj]
    refine ⟨(1-u)⁻¹,(1-h/u)⁻¹,inv_ne_zero hx0,inv_ne_zero hy0,by simp [mul_comm],?_⟩
    rw [mul_inv]
    field_simp
    ring
  · rintro ⟨x,y,hx,hy,rfl,he⟩
    let u := (x-1)/x
    let v := (y-1)/y
    have huV : u*v=h := by dsimp [u,v]; field_simp; simpa only [mul_comm h] using he
    have hn0 := mul_ne_zero_iff.mp (show u*v ≠ 0 from huV ▸ hh)
    have h1u : u ≠ 1 := by dsimp [u]; intro h1; field_simp at h1; simp_all
    have h1v : v ≠ 1 := by dsimp [v]; intro h1; field_simp at h1; simp_all
    have huH : u ≠ h := by
      intro e
      have heq : u*v=u*1 := by rw [huV,mul_one,e]
      exact h1v (mul_left_cancel₀ hn0.1 heq)
    refine mem_image.mpr ⟨u,(eligible_iff _ _).mpr ⟨huH,h1u,hn0.1⟩,?_⟩
    have hv : h/u=v := by apply (div_eq_iff hn0.1).mpr; rw [mul_comm,huV]
    rw [hv, ← huV]
    have hd : 1+u*v-(u+v)=(x*y)⁻¹ := by dsimp [u,v]; field_simp; ring
    rw [hd,inv_inv]

/-- The surviving product classes occupy exactly one half of all units for
square h, and one fewer class for nonsquare h. -/
theorem count_products (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h : ZMod p) (hh : h ≠ 0) :
    2*((products h).card:ℤ) = (p:ℤ)-2 + quadraticChar (ZMod p) h := by
  classical
  let R := univ.filter (fun u : ZMod p => u^2=h)
  have hr := quadraticChar_card_sqrts (F:=ZMod p) ((ZMod.ringChar_zmod_n p).substr hp) h
  have hr' : (R.card:ℤ) = quadraticChar (ZMod p) h + 1 := by simpa only [R,Set.toFinset_ofPred] using hr
  have hd := prod_count h hh
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  by_cases he : h=1
  · subst h
    have hs : (eligible (1:ZMod p)).card = p-2 := by
      simp [eligible, card_erase_of_mem, one_ne_zero, Nat.sub_sub]
    have hf : (eligible (1:ZMod p)).filter (fun u => u^2=1)=R.erase 1 := by
      ext u
      simp only [eligible_iff,mem_filter,mem_erase,R,mem_univ,true_and]
      by_cases hz : u=0 <;> simp_all
    have h1 : (1:ZMod p) ∈ R := by simp [R]
    rw [hf,hs,card_erase_of_mem h1] at hd
    have hpR : 0 < R.card := Finset.card_pos.mpr ⟨1,h1⟩
    omega
  · have hs : (eligible h).card = p-3 := by
      simp [eligible, card_erase_of_mem, hh, he, Nat.sub_sub]
    have hf : (eligible h).filter (fun u => u^2=h)=R := by
      ext u
      simp only [eligible_iff, mem_filter, R, mem_univ, true_and, and_iff_right_iff_imp]
      intro hu
      have hu0 : u≠0 := fun e => hh (by simpa [e] using hu.symm)
      have hu1 : u≠1 := fun e => he (by simpa [e] using hu.symm)
      refine ⟨?_,hu1,hu0⟩
      intro e
      have heh : u*u=u*1 := by simpa [← sq, ← e] using hu
      exact hu1 (mul_left_cancel₀ hu0 heh)
    rw [hf,hs] at hd
    omega

/-- Passing the original row at an old odd prime r puts the actual
product of the two added primes in its set of admissible product classes. -/
theorem old_row_product {r a p q : ℕ} [Fact r.Prime]
    (ha : 0 < a) (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hpqa : (p*q).Coprime a) (hc : r.Coprime ((p*q)*a))
    (hphi : r.Coprime a.totient)
    (hrow : RadicalResidue.powerSum (r*((p*q)*a)) ≡ (r*((p*q)*a)).totient [MOD r]) :
    (p:ZMod r)*q ∈ products ((a:ZMod r)/(a.totient:ZMod r)) := by
  have hr := (Fact.out : r.Prime)
  have hmod := (localSum r 0 ((p*q)*a) hr (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) ha) hc).mp (by simpa [RadicalResidue.powerSum] using hrow)
  rw [Nat.totient_mul hpqa,Nat.totient_mul hpq,Nat.totient_prime hp,Nat.totient_prime hq] at hmod
  have he := (ZMod.natCast_eq_natCast_iff ..).mpr hmod
  push_cast [hp.one_le,hq.one_le] at he
  have hnd : ¬r ∣ (p*q)*a := hr.coprime_iff_not_dvd.mp hc
  have hNZ := (ZMod.natCast_eq_zero_iff ((p*q)*a) r).not.mpr hnd
  push_cast at hNZ
  have h1 := mul_ne_zero_iff.mp hNZ
  have h2 := mul_ne_zero_iff.mp h1.1
  have hA := (ZMod.natCast_eq_zero_iff a.totient r).not.mpr (hr.coprime_iff_not_dvd.mp hphi)
  apply (mem_products_iff _ _ (div_ne_zero h1.2 hA)).mpr
  refine ⟨p,q,h2.1,h2.2,rfl,?_⟩
  field_simp
  linear_combination -he

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.count_products
#print axioms OrdowskiResta.ProductSieve.mem_products_iff
#print axioms OrdowskiResta.ProductSieve.old_row_product

namespace OrdowskiResta.ProductSieve

open Finset
open scoped Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every vector of local classes is represented exactly once below the product
of its pairwise coprime moduli. Here each factor is allowed its own row set. -/
theorem crt_class_count (m : ι → ℕ) [∀ i, NeZero (m i)]
    (cop : Pairwise (Nat.Coprime on m)) (A : ∀ i, Finset (ZMod (m i))) :
    (univ.filter (fun M : Fin (∏ i, m i) => ∀ i, (M.val : ZMod (m i)) ∈ A i)).card =
      ∏ i, (A i).card := by
  classical
  let f (M : Fin (∏ i, m i)) (i : ι) : ZMod (m i) := M.val
  have sur : Function.Surjective f := by
    intro v
    let a (i : ι) := (v i).val
    have hm (i : ι) (_ : i ∈ univ) : m i ≠ 0 := NeZero.ne _
    have hc : Set.Pairwise (univ : Finset ι) (Nat.Coprime on m) :=
      fun i _ j _ hij => cop hij
    let c := Nat.chineseRemainderOfFinset a m univ hm hc
    refine ⟨⟨c, Nat.chineseRemainderOfFinset_lt_prod a m hm hc⟩,?_⟩
    funext i
    calc
      (c.val : ZMod (m i)) = (a i : ZMod (m i)) :=
        (ZMod.natCast_eq_natCast_iff ..).mpr (c.prop i (mem_univ _))
      _ = v i := ZMod.natCast_zmod_val _
  have same : Fintype.card (Fin (∏ i, m i)) = Fintype.card (∀ i, ZMod (m i)) := by simp
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,same⟩)
  let k := Equiv.subtypeEquivOfSubtype (p := fun v => ∀ i, v i ∈ A i) e
  let j := k.trans Equiv.subtypePiEquivPi
  have h := Fintype.card_congr j
  rw [← Fintype.card_subtype]
  simpa [e,f] using h

/-- Exact product of the surviving counts from the distinct old odd primes. -/
theorem crt_product_count (m : ι → ℕ) [∀ i, Fact (m i).Prime]
    (cop : Pairwise (Nat.Coprime on m)) (odd : ∀ i, m i ≠ 2)
    (h : ∀ i, ZMod (m i)) (nz : ∀ i, h i ≠ 0) :
    (2:ℤ)^Fintype.card ι *
      ((univ.filter (fun M : Fin (∏ i, m i) => ∀ i, (M.val : ZMod (m i)) ∈ products (h i))).card : ℤ) =
      ∏ i, ((m i:ℤ) - 2 + quadraticChar (ZMod (m i)) (h i)) := by
  rw [crt_class_count m cop (fun i => products (h i)), Nat.cast_prod]
  simp_rw [← count_products _ (odd _) _ (nz _)]
  simp [prod_mul_distrib]

/-- Each independent old prime removes at least half of the unit product classes. -/
theorem crt_product_bound (m : ι → ℕ) [∀ i, Fact (m i).Prime]
    (cop : Pairwise (Nat.Coprime on m)) (odd : ∀ i, m i ≠ 2)
    (h : ∀ i, ZMod (m i)) (nz : ∀ i, h i ≠ 0) :
    2^Fintype.card ι *
      (univ.filter (fun M : Fin (∏ i, m i) => ∀ i, (M.val : ZMod (m i)) ∈ products (h i))).card ≤
      ∏ i, (m i - 1) := by
  rw [crt_class_count m cop (fun i => products (h i))]
  have hl (i : ι) : 2*(products (h i)).card ≤ m i - 1 := by
    have he := count_products _ (odd i) _ (nz i)
    rcases quadraticChar_dichotomy (nz i) with hp|hp <;> omega
  simpa [prod_mul_distrib] using (prod_le_prod' (fun i (_ : i ∈ univ) => hl i))

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.crt_class_count
#print axioms OrdowskiResta.ProductSieve.crt_product_count
#print axioms OrdowskiResta.ProductSieve.crt_product_bound

namespace OrdowskiResta.ProductSieve
open RadicalResidue LocalSeparation

/-- Two large fresh primes separated by a small relative gap both fail
their individual tests, independently of the tests at the retained primes. -/
theorem narrow_pair_failure (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p.Coprime n) (hqn : q.Coprime (p*n)) (hpq : p < q)
    (hd₁ : n.totient < (n-n.totient)*(q-p))
    (hd₂ : (n-n.totient)*(q-p)+n.totient < p) :
    ¬ (powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD p]) ∧
    ¬ (powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD q]) := by
  let C := n-n.totient
  let A := n.totient
  change A < C*(q-p) at hd₁
  change C*(q-p)+A < p at hd₂
  have hA : 0 < A := Nat.totient_pos.mpr hn
  have hqp := hqn.of_dvd_right (dvd_mul_right p n)
  have hqN := hqn.of_dvd_right (dvd_mul_left n p)
  have hpqn := Nat.Coprime.mul_right hqp.symm hpn
  rw [first_test n p q hn hp hq hpn hqn]
  have hsub : C*q=C*p+C*(q-p) := by rw [← Nat.mul_add, Nat.add_sub_of_le hpq.le]
  constructor
  · intro hd
    change p ∣ C*q+A at hd
    rw [hsub,Nat.add_assoc,Nat.dvd_add_right (dvd_mul_left p C)] at hd
    exact (Nat.le_of_dvd (by omega : 0<C*(q-p)+A) hd).not_gt hd₂
  · intro h
    rw [show q*(p*n)=p*(q*n) by ring,first_test n q p hn hq hp hqN hpqn] at h
    change q ∣ C*p+A at h
    have hmul : q ∣ C*q := dvd_mul_left q C
    have heq : ((C*q)-(C*p+A))=C*(q-p)-A := by omega
    have hx := Nat.dvd_sub hmul h
    rw [heq] at hx
    exact (Nat.le_of_dvd (by omega : 0<C*(q-p)-A) hx).not_gt (by omega)

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.narrow_pair_failure

namespace OrdowskiResta.ProductSieve

variable {K : Type*} [Field K]
def tripleDiscriminant (M h x : K) : K :=
  ((x-1)*(x+M)-h*M*x)^2-4*M*x*(x-1)^2

/-- With the first new residue fixed, the two prescribed products of a
triple are attainable exactly when this quartic value is square. -/
theorem triple_iff [NeZero (2:K)] (M h x : K) (hx : x ≠ 0) (hx1 : x ≠ 1) :
    (∃ y z : K, x*y*z=M ∧ (x-1)*(y-1)*(z-1)=h*M) ↔
      ∃ w : K, w^2=tripleDiscriminant M h x := by
  let B := (x-1)*(x+M)-h*M*x
  let d := x*(x-1)
  have hd : d≠0 := mul_ne_zero hx (sub_ne_zero.mpr hx1)
  have hM : 4*(M/x)*d^2=4*M*x*(x-1)^2 := by dsimp [d]; field_simp
  have hD : B^2 - 4*(M/x)*d^2=tripleDiscriminant M h x := by
    rw [hM]; rfl
  constructor
  · rintro ⟨y,z,hp,hv⟩
    refine ⟨d*(y-z),?_⟩
    unfold tripleDiscriminant
    rw [← hp] at hv ⊢
    have he : (x-1)*(x+x*y*z)-h*(x*y*z)*x = d*(y+z) := by
      dsimp [d]
      linear_combination x*hv
    rw [he]; dsimp [d]; ring
  · rintro ⟨w,hw⟩
    let y := (B+w)/(2*d)
    let z := (B-w)/(2*d)
    have h2 := (NeZero.ne (2:K))
    have hsum : y+z=B/d := by dsimp [y,z]; field_simp;ring
    have hp : y*z=M/x := by
      dsimp [y,z]
      rw [← hD] at hw
      field_simp at hw ⊢
      linear_combination -hw
    refine ⟨y,z,?_,?_⟩
    · rw [mul_assoc,hp]; field_simp
    · have he : (x-1)*(y-1)*(z-1)=(x-1)*(y*z-(y+z)+1) := by ring
      rw [he,hp,hsum]
      dsimp [B,d];field_simp;ring

theorem obstruction_eleven :
    ¬ ∃ x y z : ZMod 11, x*y*z=5 ∧ (x-1)*(y-1)*(z-1)=1 := by decide

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.triple_iff
#print axioms OrdowskiResta.ProductSieve.obstruction_eleven

namespace OrdowskiResta.ProductSieve
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def jointProducts (K : Type*) [Field K] [Fintype K] [DecidableEq K] : ℕ → Finset (K × K)
  | 0 => {(1,1)}
  | t+1 => image₂ (fun a x => (a.1*x,a.2*(x-1))) (jointProducts K t) ((univ.erase 0).erase 1)

/-- The two coordinates are the ordinary and shifted products of the same word. -/
theorem mem_joint (t : ℕ) (v : K × K) :
    v ∈ jointProducts K t ↔ ∃ L : List K, L.length = t ∧
      (∀ x ∈ L, x ≠ 0 ∧ x ≠ 1) ∧ L.prod = v.1 ∧ (L.map (fun x => x-1)).prod = v.2 := by
  induction t generalizing v with
  | zero =>
    simp [jointProducts,Prod.ext_iff,eq_comm]
  | succ t ih =>
    rw [jointProducts,mem_image₂]
    constructor
    · rintro ⟨a,ha,x,hx,rfl⟩
      obtain ⟨L,hl,hL,hu,hv⟩ := (ih a).mp ha
      simp only [mem_erase,mem_univ,and_true] at hx
      refine ⟨x::L,by simp [hl],?_,by simp [hu,mul_comm],by simp [hv,mul_comm]⟩
      simpa [and_comm] using And.intro ⟨hx.2,hx.1⟩ hL
    · rintro ⟨L,hl,hL,hu,hv⟩
      cases L with
      | nil => simp at hl
      | cons x L =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        have h0 := hL x (by simp)
        refine ⟨(L.prod,(L.map (fun y => y-1)).prod),
          (ih _).mpr ⟨L,hl,(fun y hy => hL y (by simp [hy])),rfl,rfl⟩,x,by simp [h0],?_⟩
        apply Prod.ext
        · simpa [mul_comm] using hu
        · simpa [mul_comm] using hv

def unitPairs (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (K × K) :=
  (univ.erase 0) ×ˢ (univ.erase 0)

/-- Once all unit pairs occur, multiplying by the word letter 2 keeps them all. -/
theorem saturated (t : ℕ) (ht : jointProducts K t = unitPairs K)
    (h2 : (2 : K) ≠ 0) (l : ℕ) : jointProducts K (t+l) = unitPairs K := by
  induction l with
  | zero => simpa using ht
  | succ l ih =>
    rw [Nat.add_succ,jointProducts,ih]
    ext ⟨u,v⟩
    simp only [unitPairs,mem_product,mem_erase,mem_univ,and_true,mem_image₂]
    constructor
    · rintro ⟨a,⟨ha,hb⟩,x,⟨hx1,hx0⟩,e⟩
      rcases Prod.mk.inj e with ⟨e1,e2⟩
      exact ⟨e1 ▸ mul_ne_zero ha hx0,e2 ▸ mul_ne_zero hb (sub_ne_zero.mpr hx1)⟩
    · rintro ⟨hu,hv⟩
      refine ⟨(u/2,v),⟨div_ne_zero hu h2,hv⟩,2,⟨?_,h2⟩,?_⟩
      · intro e
        exact one_ne_zero (show (1:K)=0 by linear_combination e)
      · simp [div_mul_cancel₀ _ h2,show (2:K)-1 = 1 by ring]

private theorem three_letters : ((univ.erase (0:ZMod 3)).erase 1) = {2} := by decide

/-- Modulo three the only possible fresh unit distinct from one is two. -/
theorem joint_three (t : ℕ) : jointProducts (ZMod 3) t = {(2^t,1)} := by
  induction t with
  | zero => simp [jointProducts]
  | succ t ih =>
    rw [jointProducts,ih,three_letters,image₂_singleton]
    simp [pow_succ,show (2:ZMod 3)-1 = 1 by decide]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem sharp_five : jointProducts (ZMod 5) 5 ≠ unitPairs (ZMod 5) ∧
    jointProducts (ZMod 5) 6 = unitPairs (ZMod 5) := by decide

theorem sharp_seven : jointProducts (ZMod 7) 3 ≠ unitPairs (ZMod 7) ∧
    jointProducts (ZMod 7) 4 = unitPairs (ZMod 7) := by decide

theorem sharp_eleven : jointProducts (ZMod 11) 3 ≠ unitPairs (ZMod 11) ∧
    jointProducts (ZMod 11) 4 = unitPairs (ZMod 11) := by decide

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.mem_joint
#print axioms OrdowskiResta.ProductSieve.saturated
#print axioms OrdowskiResta.ProductSieve.joint_three
#print axioms OrdowskiResta.ProductSieve.sharp_five
#print axioms OrdowskiResta.ProductSieve.sharp_seven
#print axioms OrdowskiResta.ProductSieve.sharp_eleven

namespace OrdowskiResta.ProductSieve
open RadicalResidue PrimeExtensions

/-- The positive distance from B to the next strictly larger multiple of n. -/
def nextGap (n B : ℕ) := n - B % n

private theorem single_multiple (n B E m : ℕ) (hn : 0 < n)
    (hE : 0 < E) (hlt : E < m*n) :
    m*n ∣ m*B+E ↔ m*nextGap n B = E := by
  have hrem := Nat.mod_lt B hn
  have hd := Nat.mod_add_div B n
  have hg : B + nextGap n B = (B/n+1)*n := by
    unfold nextGap
    rw [Nat.add_mul,Nat.one_mul, Nat.mul_comm (B/n) n]
    omega
  have hlo : B/n*n ≤ B := Nat.div_mul_le_self B n
  have hhi : B < (B/n+1)*n := by
    rw [← hg]; unfold nextGap; omega
  constructor
  · rintro ⟨k,hk⟩
    have hk0 : k=B/n+1 := by
      rcases lt_trichotomy k (B/n+1) with h | e | h
      · have hl := Nat.mul_le_mul_left m ((Nat.mul_le_mul_right n (show k ≤ B/n by omega)).trans hlo)
        nlinarith only [hl,hk,hE]
      · exact e
      · have hu := Nat.mul_le_mul_right n (show B/n+1+1 ≤ k by omega)
        rw [Nat.add_mul,Nat.one_mul] at hu
        have he := Nat.mul_le_mul_left m (show B+n ≤ k*n by omega)
        nlinarith only [he,hk,hlt]
    rw [hk0] at hk
    have he := congrArg (fun a : ℕ => m*a) hg
    nlinarith only [he,hk]
  · intro h
    refine ⟨B/n+1,?_⟩
    have he := congrArg (fun a : ℕ => m*a) hg
    nlinarith only [he,h]

private theorem two_insertions (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpN : p.Coprime n) (hqN : q.Coprime (p*n)) :
    testSum (q*(p*n)) = p*q*testSum n + (n-n.totient)*(p+q) + n.totient := by
  rw [insert_testSum _ _ (Nat.mul_pos hp.pos hn) hq hqN,insert_testSum _ _ hn hp hpN,
    Nat.totient_mul hpN,Nat.totient_prime hp]
  have hpn : (p-1)*n.totient ≤ p*n := Nat.mul_le_mul (by omega) (Nat.totient_le n)
  have he : (p:ℤ)-1=((p-1:ℕ):ℤ) := (Nat.cast_sub hp.one_le).symm
  zify [hpn,Nat.totient_le n]
  rw [← he]
  ring

/-- All power-sum rows are equivalent to one equality, with gap determined by
the retained input alone. -/
theorem pair_gap_iff (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpN : p.Coprime n) (hqN : q.Coprime (p*n)) :
    (powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD q*(p*n)]) ↔
    (p*q)*nextGap n (testSum n) = (n-n.totient)*(p+q)+n.totient := by
  let A := n.totient
  let C := n-A
  have hA : 0 < A := Nat.totient_pos.mpr hn
  have hsum : C+A=n := Nat.sub_add_cancel (Nat.totient_le _)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hl : p+q ≤ p*q := by nlinarith [Nat.mul_le_mul_right q hp2,Nat.mul_le_mul_right p hq2]
  have hpq : 1 < p*q := by nlinarith
  have hE : C*(p+q)+A < (p*q)*n := by
    have h1 := Nat.mul_le_mul_left C hl
    have h2 := Nat.mul_lt_mul_of_pos_left hpq hA
    rw [← hsum]
    nlinarith only [h1,h2]
  rw [local_test (Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hn)) dvd_rfl, two_insertions n p q hn hp hq hpN hqN]
  convert single_multiple n (testSum n) (C*(p+q)+A) (p*q) hn
    (by omega) hE using 2 <;> ring

/-- Exactly the two-prime completions of any fixed positive core n. Both
displayed factors are positive, and their product depends only on n. -/
theorem pair_factorization_iff (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpN : p.Coprime n) (hqN : q.Coprime (p*n)) :
    let g : ℤ := nextGap n (testSum n)
    let C : ℤ := n-n.totient
    let A : ℤ := n.totient
    (powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD q*(p*n)]) ↔
      0 < g*p-C ∧ 0 < g*q-C ∧ (g*p-C)*(g*q-C)=C^2+g*A := by
  intro g C A
  rw [pair_gap_iff n p q hn hp hq hpN hqN]
  have hg0 : 0 < nextGap n (testSum n) := Nat.sub_pos_of_lt (Nat.mod_lt _ hn)
  have hg : (0:ℤ) < g := by dsimp [g]; exact_mod_cast hg0
  have hA : (0:ℤ) < A := by dsimp [A]; exact_mod_cast (Nat.totient_pos.mpr hn)
  have hC : (0:ℤ) ≤ C := by dsimp [C]; exact sub_nonneg.mpr (by exact_mod_cast Nat.totient_le n)
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℤ) < q := by exact_mod_cast hq.pos
  have eqv : (p*q)*nextGap n (testSum n) = (n-n.totient)*(p+q)+n.totient ↔
      ((p:ℤ)*q)*g=C*(p+q)+A := by
    dsimp [g,C,A]
    rw [← Nat.cast_sub (Nat.totient_le n)]
    exact_mod_cast Iff.rfl
  rw [eqv]
  constructor
  · intro e
    refine ⟨?_,?_,?_⟩
    · apply pos_of_mul_pos_left (b := (q:ℤ)) _ hq0.le
      nlinarith only [e,hA,mul_nonneg hC hp0.le]
    · apply pos_of_mul_pos_left (b := (p:ℤ)) _ hp0.le
      nlinarith only [e,hA,mul_nonneg hC hq0.le]
    · linear_combination g*e
  · rintro ⟨_,_,e⟩
    apply mul_left_cancel₀ hg.ne'
    linear_combination e

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.pair_gap_iff
#print axioms OrdowskiResta.ProductSieve.pair_factorization_iff

namespace OrdowskiResta.ProductSieve
open RadicalResidue PrimeExtensions

/-- With the core n fixed, every completion is read from a divisor u of D.
The complementary divisor is D/u. Both coordinates recover the primes. -/
theorem pair_divisor_iff (n p q : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpN : p.Coprime n) (hqN : q.Coprime (p*n)) :
    let A := n.totient
    let C := n-A
    let g := nextGap n (testSum n)
    let D := C^2+g*A
    (powerSum (q*(p*n)) ≡ (q*(p*n)).totient [MOD q*(p*n)]) ↔
    ∃ u ∈ D.divisors, u+C=g*p ∧ D/u+C=g*q := by
  intro A C g D
  have hg0 : 0 < g := Nat.sub_pos_of_lt (Nat.mod_lt _ hn)
  have hA0 : 0 < A := Nat.totient_pos.mpr hn
  have hD0 : 0 < D := by dsimp only [D]; positivity
  have hc : (C:ℤ)=(n:ℤ)-n.totient := Nat.cast_sub (Nat.totient_le _)
  have e := pair_factorization_iff n p q hn hp hq hpN hqN
  dsimp only at e
  rw [← hc] at e
  change _ ↔ 0 < (g:ℤ)*p-C ∧ 0 < (g:ℤ)*q-C ∧
    ((g:ℤ)*p-C)*((g:ℤ)*q-C)=(C:ℤ)^2+(g:ℤ)*A at e
  rw [e]
  constructor
  · rintro ⟨hp0,hq0,h⟩
    have hpC : C < g*p := by exact_mod_cast (sub_pos.mp hp0)
    have hqC : C < g*q := by exact_mod_cast (sub_pos.mp hq0)
    let u := g*p-C
    let v := g*q-C
    have hu0 : 0 < u := Nat.sub_pos_of_lt hpC
    have hu : u+C=g*p := Nat.sub_add_cancel hpC.le
    have hv : v+C=g*q := Nat.sub_add_cancel hqC.le
    have huv : u*v=D := by
      unfold D
      have hu' : (u:ℤ)=(g:ℤ)*p-C := by dsimp [u]; rw [Nat.cast_sub hpC.le,Nat.cast_mul]
      have hv' : (v:ℤ)=(g:ℤ)*q-C := by dsimp [v]; rw [Nat.cast_sub hqC.le,Nat.cast_mul]
      rw [← hu',← hv'] at h
      exact_mod_cast h
    refine ⟨u,Nat.mem_divisors.mpr ⟨⟨v,huv.symm⟩,hD0.ne'⟩,hu,?_⟩
    rw [← huv,Nat.mul_div_cancel_left _ hu0,hv]
  · rintro ⟨u,hd,hu,hv⟩
    have hd1 := (Nat.mem_divisors.mp hd).1
    have huv : u*(D/u)=D := Nat.mul_div_cancel' hd1
    have hu0 : 0<u := Nat.pos_of_dvd_of_pos hd1 hD0
    have hv0 : 0<D/u := Nat.div_pos (Nat.le_of_dvd hD0 hd1) hu0
    have hu' : (g:ℤ)*p-C=u := by
      have e : (u:ℤ)+C=(g:ℤ)*p := by exact_mod_cast hu
      linarith
    have hv' : (g:ℤ)*q-C=((D/u:ℕ):ℤ) := by
      have e : ((D/u:ℕ):ℤ)+C=(g:ℤ)*q := by exact_mod_cast hv
      linarith
    rw [hu',hv']
    refine ⟨by exact_mod_cast hu0,by exact_mod_cast hv0,?_⟩
    exact_mod_cast huv

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.pair_divisor_iff

namespace OrdowskiResta.ProductSieve
open PrimeExtensions

/-- The integer whose divisors enumerate pairs of fresh primes. -/
def completionNumber (n : ℕ) :=
  (n-n.totient)^2 + nextGap n (testSum n)*n.totient

private theorem nextGap_mod (n B r : ℕ) (hn : 0<n) (hr : r ∣ n) :
    (nextGap n B:ZMod r)= -(B:ZMod r) := by
  have he := congrArg (fun k : ℕ => (k:ZMod r)) (Nat.mod_add_div B n)
  have hr0 := (ZMod.natCast_eq_zero_iff ..).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,hr0,zero_mul,add_zero] at he
  rw [nextGap,Nat.cast_sub (Nat.mod_lt _ hn).le,hr0,he,zero_sub]

/-- Modulo an old prime r, the pair-completion integer is the product of
the cofactor a=n/r and its totient. The statement allows arbitrary exponents in a. -/
theorem completionNumber_mod (r a : ℕ) [Fact r.Prime] (ha : 0<a) (hc : r.Coprime a) :
    (completionNumber (r*a):ZMod r) = (a:ZMod r)*a.totient := by
  have hr := (Fact.out : r.Prime)
  have he := nextGap_mod (r*a) (testSum (r*a)) r (Nat.mul_pos hr.pos ha) (dvd_mul_right ..)
  have ht : (((r*a).totient:ℕ):ZMod r) = -(a.totient:ZMod r) := by
    rw [Nat.totient_mul hc,Nat.totient_prime hr,Nat.cast_mul,Nat.cast_sub hr.one_le]
    simp
  have hb : ((testSum (r*a):ℕ):ZMod r)=(a:ZMod r)-a.totient := by
    rw [insert_testSum a r ha hr hc,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.totient_le _)]
    simp
  rw [completionNumber,Nat.cast_add,Nat.cast_pow,Nat.cast_sub (Nat.totient_le _),Nat.cast_mul,Nat.cast_mul,he,ht,hb]
  simp
  ring

/-- Every local sign in the exact global product count is the character
of the same integer that is factored to complete the retained core. -/
theorem completionNumber_char (r a : ℕ) [Fact r.Prime] (ha : 0<a) (hc : r.Coprime a)
    (ht : r.Coprime a.totient) :
    quadraticChar (ZMod r) (completionNumber (r*a)) =
      quadraticChar (ZMod r) ((a:ZMod r)/(a.totient:ZMod r)) := by
  have hA := (ZMod.natCast_eq_zero_iff a.totient r).not.mpr ((Fact.out : r.Prime).coprime_iff_not_dvd.mp ht)
  have he : (a:ZMod r)*a.totient = ((a:ZMod r)/(a.totient:ZMod r))*(a.totient:ZMod r)^2 := by
    field_simp
  rw [completionNumber_mod r a ha hc,he,map_mul, quadraticChar_sq_one' hA,mul_one]

end OrdowskiResta.ProductSieve
#print axioms OrdowskiResta.ProductSieve.completionNumber_mod
#print axioms OrdowskiResta.ProductSieve.completionNumber_char

namespace OrdowskiResta.ShiftClasses

open Finset

private theorem tail_squares (s : Finset ℕ) (b : ℕ) (hb : 0 < b) (h : ∀ a ∈ s, b ≤ a) :
    ∑ a ∈ s, (1:ℝ)/(a:ℝ)^2 ≤ 2/b := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp; positivity
  | insert a s hmin ih =>
    have ha := h a (mem_insert_self ..)
    have hap : (0:ℝ) < a := by exact_mod_cast (hb.trans_le ha)
    have hA : (1:ℝ) ≤ a := by exact_mod_cast (hb.trans_le ha)
    have hstep : 1/(a:ℝ)^2 + 2/((a:ℝ)+1) ≤ 2/a := by
      field_simp; nlinarith
    rw [sum_insert (fun hm => (hmin a hm).false)]
    have hsub := ih (a+1) (by omega) fun t ht => hmin t ht
    push_cast at hsub
    have hdec : (2:ℝ)/a ≤ 2/b := by gcongr
    linarith

private theorem root_moment (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d) :
    (∑ d ∈ D, 1/Real.sqrt d) ≤ 2 * Real.sqrt D.card := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a D hmax ih =>
    have hap := hd a (mem_insert_self ..)
    have hnot : a ∉ D := fun h => (hmax _ h).false
    have hsub := ih fun d h => hd d (mem_insert_of_mem h)
    have hcount : D.card+1 ≤ a := by
      have ht : insert a D ⊆ Icc 1 a := by
        intro x hx
        exact mem_Icc.mpr ⟨hd x hx,(mem_insert.mp hx).elim (fun e => e.le) (fun h => (hmax x h).le)⟩
      have he := card_le_card ht
      simpa [hnot] using he
    let k : ℝ := D.card
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have h0 : 0 < Real.sqrt (k+1) := Real.sqrt_pos.mpr (by linarith)
    have hra : Real.sqrt (k+1) ≤ Real.sqrt a := Real.sqrt_le_sqrt (by dsimp [k]; exact_mod_cast hcount)
    have hstep : 1/Real.sqrt (k+1) ≤ 2*(Real.sqrt (k+1) - Real.sqrt k) := by
      apply (div_le_iff₀ h0).mpr
      have he1 := Real.sq_sqrt (by linarith : 0 ≤ k+1)
      have he2 := Real.sq_sqrt hk
      nlinarith [sq_nonneg (Real.sqrt (k+1) - Real.sqrt k)]
    rw [sum_insert hnot, card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    change _ ≤ 2*Real.sqrt (k+1)
    change _ ≤ 2*Real.sqrt k at hsub
    have hdec := one_div_le_one_div_of_le h0 hra
    linarith

private theorem class_bound (U : Finset ℕ) (d P : ℕ) (a : ℕ → ℕ) (hd : 0 < d)
    (hP : 1 ≤ P) (hu : ∀ p ∈ U, P ≤ p ∧ 0 < a p ∧ p = 2*d*(a p)^2+1) :
    Real.sqrt (((P:ℝ)-1)/2) * (∑ p ∈ U, (1:ℝ)/p) ≤ 1 / Real.sqrt d := by
  by_cases hn : U.Nonempty
  · let V := U.image a
    have hv : V.Nonempty := hn.image a
    let b := V.min' hv
    obtain ⟨p0,hp0,he0⟩ := mem_image.mp (min'_mem V hv)
    change a p0 = b at he0
    have hb : 0 < b := he0 ▸ (hu p0 hp0).2.1
    have hle : (P:ℝ)-1 ≤ 2*d*(b:ℝ)^2 := by
      have h1 := (hu p0 hp0).1
      rw [(hu p0 hp0).2.2,he0] at h1
      exact_mod_cast (show (P:ℝ)-1 ≤ 2*d*(b:ℝ)^2 by
        have he : (P:ℝ) ≤ 2*d*(b:ℝ)^2+1 := by exact_mod_cast h1
        linarith)
    have hdr : (0:ℝ) < d := by exact_mod_cast hd
    have hbr : (0:ℝ) < b := by exact_mod_cast hb
    have hrd := Real.sqrt_pos.mpr hdr

    have hroot : Real.sqrt (((P:ℝ)-1)/2) ≤ Real.sqrt d*b := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow,Real.sq_sqrt hdr.le]
      linarith
    have hsum : (∑ p ∈ U,(1:ℝ)/p) ≤ (1/(2*(d:ℝ))) * (2/b) := by
      have hinj : Set.InjOn a ↑U := by
        intro x hx y hy he; rw [(hu x hx).2.2,(hu y hy).2.2,he]
      calc
        _ ≤ ∑ p ∈ U, (1/(2*(d:ℝ)))*(1/(a p:ℝ)^2) := by
          apply sum_le_sum; intro p hp
          have hap : (0:ℝ) < a p := by exact_mod_cast (hu p hp).2.1
          rw [one_div_mul_one_div, (show (p:ℝ) = 2*(d:ℝ)*(a p:ℝ)^2+1 by exact_mod_cast (hu p hp).2.2)]
          apply one_div_le_one_div_of_le (by positivity); linarith
        _ = (1/(2*(d:ℝ))) * (∑ k ∈ V,(1:ℝ)/(k:ℝ)^2) := by rw [show V=U.image a from rfl, sum_image hinj,mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (tail_squares V b hb fun x h => min'_le _ x h) (by positivity)
    have h := mul_le_mul hroot hsum (sum_nonneg fun _ _ => by positivity) (by positivity)
    apply h.trans
    have hs := Real.sq_sqrt hdr.le
    field_simp
    nlinarith
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- A cover of the shifted prime factors by quadratic sequences must use many
distinct coefficients. The coefficients need not be squarefree. -/
theorem many_shift_classes {m P : ℕ} (hm : 0 < m) (hcard : 2 ≤ m.primeFactors.card)
    (has : RadicalResidue.powerSum m ≡ m.totient [MOD m]) (hP : 1 < P)
    (low : ∀ p ∈ m.primeFactors, P ≤ p) (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d)
    (cover : ∀ p ∈ m.primeFactors, ∃ d ∈ D, ∃ a : ℕ, 0 < a ∧ p = 2*d*a^2+1) :
    (9207:ℝ)^2*((P:ℝ)-1) < 8*5000^2*D.card := by
  classical
  choose! c hc a ha he using cover
  let S := m.primeFactors
  let K := Real.sqrt (((P:ℝ)-1)/2)
  have hK : 0 < K := by
    dsimp [K]; apply Real.sqrt_pos.mpr
    have : (1:ℝ) < P := by exact_mod_cast hP
    linarith
  have hmul : K*(∑ p ∈ S,(1:ℝ)/p) ≤ 2*Real.sqrt D.card := by
    rw [← sum_fiberwise_of_maps_to hc (fun p : ℕ => (1:ℝ)/p),mul_sum]
    apply (sum_le_sum (g:= fun d : ℕ => 1/Real.sqrt d) ?_).trans (root_moment D hd)
    intro d h
    apply class_bound _ d P a (hd d h) hP.le
    intro p hp
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    exact ⟨low p hp,ha p hp,eq ▸ he p hp⟩
  have hl := PrimeFactorRange.mass_lower hm hcard has
  have hstrict := (mul_lt_mul_of_pos_left hl hK).trans_le hmul
  have hsq := sq_lt_sq' (show -(2*Real.sqrt D.card) < K*(9207/5000) by
    have hpos : 0 < K*(9207/5000) := by positivity
    have := Real.sqrt_nonneg D.card
    linarith) hstrict
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg D.card)] at hsq
  have hke : K^2 = ((P:ℝ)-1)/2 := Real.sq_sqrt (Real.sqrt_pos.mp hK).le
  rw [hke] at hsq
  linarith

end OrdowskiResta.ShiftClasses
#print axioms OrdowskiResta.ShiftClasses.many_shift_classes

namespace OrdowskiResta.CharacterBarrier
open Finset RadicalResidue PrimeExtensions

private theorem choose_prime (D lower : ℕ) :
    ∃ r > max lower 1000, r.Prime ∧ r % 3360 = 479 ∧ (r/2).Coprime D.factorial := by
  let T := D.factorial.primeFactors.erase 7
  let M := 480 * ∏ p ∈ T,p
  have hp7 : Nat.Prime 7 := by decide
  have hMT : 0 < M := Nat.mul_pos (by decide) <| prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos
  have h7 : (7:ℕ).Coprime M := by
    apply Nat.Coprime.mul_right (by decide : (7:ℕ).Coprime 480)
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.coprime_primes hp7 (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))).mpr
      (mem_erase.mp hp).1.symm
  obtain ⟨b,hb7,hbM⟩ := Nat.chineseRemainder h7 3 (M-1)
  have hbunit : b.Coprime (7*M) := by
    apply Nat.Coprime.mul_right
    · simpa only [Nat.Coprime,hb7.gcd_eq] using (by decide : (3:ℕ).Coprime 7)
    · have hm1 : (M-1).Coprime M := ((Nat.coprime_self_sub_right hMT).mpr (Nat.coprime_one_right M)).symm
      simpa only [Nat.Coprime,hbM.gcd_eq] using hm1
  obtain ⟨r,hr,hrp,hbr⟩ := Nat.forall_exists_prime_gt_and_modEq (max lower 1000)
    (by positivity : 7*M ≠ 0) hbunit
  have hr7 := (hbr.of_dvd (dvd_mul_right 7 M)).trans hb7
  have hrM := (hbr.of_dvd (dvd_mul_left M 7)).trans hbM
  have hM : M ∣ r+1 := Nat.modEq_zero_iff_dvd.mp (by
    have ht := hrM.add_right 1
    rw [Nat.sub_add_cancel hMT] at ht
    exact ht.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hc480 : 480 ∣ r+1 := (dvd_mul_right 480 _).trans hM
  have hr7' : r%7 = 3 := hr7
  have hr3360 : r%3360 = 479 := by omega
  refine ⟨r,hr,hrp,hr3360,?_⟩
  by_contra hn
  obtain ⟨l,hl,hlr,hlD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hr2 : r+1 = 2*(r/2+1) := by omega
  by_cases h7l : l=7
  · subst l; omega
  have hlM : l ∣ M := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p : ℕ => p)
    (mem_erase.mpr ⟨h7l,Nat.mem_primeFactors.mpr ⟨hl,hlD,Nat.factorial_ne_zero D⟩⟩)) 480
  have hld := hlM.trans hM
  rw [hr2] at hld
  rcases hl.dvd_mul.mp hld with hlo | hsucc
  · have := hl.two_le
    have := Nat.le_of_dvd (by decide : 0<2) hlo
    have he : l=2 := by omega
    subst l; omega
  · have h1 := Nat.dvd_sub hsucc hlr
    simp at h1
    have := hl.ne_one
    contradiction

/-- With all old local conditions exact, the multiplicative discrepancy at the
last prime can have order coprime to any prescribed factorial. -/
theorem unbounded_character_test (D lower : ℕ) :
    ∃ r > max lower 1000, r.Prime ∧
      (powerSum (r*35) ≡ (r*35).totient [MOD 35]) ∧
      ¬ (powerSum (r*35) ≡ (r*35).totient [MOD r]) ∧
      (orderOf ((24:ZMod r) * (35:ZMod r)⁻¹)).Coprime D.factorial := by
  obtain ⟨r,hr,hrp,hres,hcop⟩ := choose_prime D lower
  have hr0 := (le_max_right lower 1000).trans_lt hr
  have h35 : r.Coprime 35 := hrp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.le_of_dvd (by decide : 0<35) h).not_gt (by omega)
  have ht : Nat.totient 35=24 := by decide
  have hB : testSum 35=36 := by
    have h5 : Nat.Prime 5 := by decide
    have h7 : Nat.Prime 7 := by decide
    have hset : (35:ℕ).primeFactors = {5,7} := by
      change (5*7 : ℕ).primeFactors = _
      rw [Nat.primeFactors_mul (by decide) (by decide), h5.primeFactors, h7.primeFactors]
      decide
    norm_num [testSum,complementarySum,ht,hset]
  have hm : 0 < r*35 := Nat.mul_pos hrp.pos (by decide)
  refine ⟨r,hr,hrp,?_,?_,?_⟩
  · rw [local_test hm (dvd_mul_left 35 r),insert_testSum 35 r (by decide) hrp h35,ht,hB]
    omega
  · rw [local_test hm (dvd_mul_right r 35),insert_testSum 35 r (by decide) hrp h35,ht,hB,
      Nat.dvd_add_right (dvd_mul_right r 36)]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 35-24) h
    omega
  · let _ : Fact r.Prime := ⟨hrp⟩
    have hj : jacobiSym 840 r = 1 := by
      rw [jacobiSym.mod_right (840:ℤ) (hrp.odd_of_ne_two (by omega))]
      change jacobiSym 840 (r%3360) = 1
      rw [hres]; norm_num
    have hz35 : (35:ZMod r) ≠ 0 := by
      change ((35:ℕ):ZMod r) ≠ 0
      exact (ZMod.natCast_eq_zero_iff ..).not.mpr (hrp.coprime_iff_not_dvd.mp h35)
    have hz24 : (24:ZMod r) ≠ 0 := by
      change ((24:ℕ):ZMod r) ≠ 0
      exact (ZMod.natCast_eq_zero_iff ..).not.mpr fun h =>
        (Nat.le_of_dvd (by decide : 0<24) h).not_gt (by omega)
    obtain ⟨s,hs⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
    have hsq : IsSquare ((24:ZMod r)*(35:ZMod r)⁻¹) := by
      refine ⟨s*(35:ZMod r)⁻¹, ?_⟩
      norm_num at hs
      field_simp
      linear_combination hs
    exact hcop.of_dvd_left <| orderOf_dvd_iff_pow_eq_one.mpr <|
      (ZMod.euler_criterion r (mul_ne_zero hz24 (inv_ne_zero hz35))).mp hsq

/-- The false local equality can survive all k-th power tests up through D
simultaneously, with an arbitrarily large genuinely prime last factor. -/
theorem false_local_ratio_is_power (D lower : ℕ) :
    ∃ r > max lower 1000, r.Prime ∧
      (powerSum (r*35) ≡ (r*35).totient [MOD 35]) ∧
      ¬ (powerSum (r*35) ≡ (r*35).totient [MOD r]) ∧
      (∀ k : ℕ, 0 < k → k ≤ D → ∃ x : ZMod r, x^k * 35 = 24) := by
  obtain ⟨r,hr,hrp,hpass,hfail,hcop⟩ := unbounded_character_test D lower
  refine ⟨r,hr,hrp,hpass,hfail,?_⟩
  intro k hk hkD
  let _ : Fact r.Prime := ⟨hrp⟩
  let u := (24:ZMod r)*(35:ZMod r)⁻¹
  have hc : k.Coprime (orderOf u) := hcop.symm.of_dvd_left (Nat.dvd_factorial hk hkD)
  obtain ⟨v,hv⟩ := exists_pow_eq_self_of_coprime hc
  have hr0 := (le_max_right lower 1000).trans_lt hr
  have h35 : (35:ZMod r) ≠ 0 := by
    change ((35:ℕ):ZMod r) ≠ 0
    exact (ZMod.natCast_eq_zero_iff ..).not.mpr fun h =>
      (Nat.le_of_dvd (by decide : 0 < 35) h).not_gt (by omega)
  refine ⟨u^v, ?_⟩
  rw [← pow_mul, Nat.mul_comm v k, pow_mul, hv]
  dsimp [u]
  field_simp

end OrdowskiResta.CharacterBarrier
#print axioms OrdowskiResta.CharacterBarrier.unbounded_character_test
#print axioms OrdowskiResta.CharacterBarrier.false_local_ratio_is_power

namespace OrdowskiResta.DeletionBarrier
open Finset RadicalResidue PrimeExtensions

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_65699 : Nat.Prime 65699 := by norm_num

private theorem prime_1576777 : Nat.Prime 1576777 := by
  apply lucas_primality 1576777 10
  · change (10:ZMod 1576777)^1576776 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 1576777-1 = 2*(2*(2*(3*(65699)))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_3, Nat.prime_dvd_prime_iff_eq hr prime_65699] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_2273 : Nat.Prime 2273 := by norm_num

private theorem prime_137 : Nat.Prime 137 := by norm_num

private theorem prime_74489 : Nat.Prime 74489 := by norm_num

private theorem prime_40819973 : Nat.Prime 40819973 := by
  apply lucas_primality 40819973 2
  · change (2:ZMod 40819973)^40819972 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 40819973-1 = 2*(2*(137*(74489))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_137, Nat.prime_dvd_prime_iff_eq hr prime_74489] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_927837986291 : Nat.Prime 927837986291 := by
  apply lucas_primality 927837986291 2
  · change (2:ZMod 927837986291)^927837986290 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 927837986291-1 = 2*(5*(2273*(40819973))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_5, Nat.prime_dvd_prime_iff_eq hr prime_2273, Nat.prime_dvd_prime_iff_eq hr prime_40819973] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_1855675972583 : Nat.Prime 1855675972583 := by
  apply lucas_primality 1855675972583 5
  · change (5:ZMod 1855675972583)^1855675972582 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 1855675972583-1 = 2*(927837986291) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_927837986291] at hd
    rcases hd with rfl | rfl <;> reduce_mod_char <;> decide

private theorem all_powers {q L : ℕ} (z N A : ZMod q) (hL : L.Prime) (hpow : z^L=1)
    (hne : z≠1) (he : z*N=A) : ∀ k : ℕ, 0<k → k<L → ∃ x : ZMod q, x^k*N=A := by
  intro k hk hkL
  let _ : Fact L.Prime := ⟨hL⟩
  have hz : orderOf z = L := orderOf_eq_prime hpow hne
  have hc : k.Coprime (orderOf z) := by
    rw [hz, Nat.coprime_comm, hL.coprime_iff_not_dvd]
    exact fun h => hkL.not_ge (Nat.le_of_dvd hk h)
  obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime hc
  refine ⟨z^a, ?_⟩
  rw [←pow_mul, Nat.mul_comm a k, pow_mul, ha, he]


private theorem extend_state {n p A B : ℕ} (hn : 0 < n) (hp : p.Prime) (hc : p.Coprime n)
    (h : n.totient = A ∧ testSum n = B) :
    (p*n).totient = (p-1)*A ∧ testSum (p*n) = p*B+(n-A) := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp, insert_testSum n p hn hp hc, h.1, h.2]
  exact ⟨rfl,rfl⟩

private theorem state_values {n p A B N U V : ℕ} (hn : 0<n) (hp : p.Prime) (hc : p.Coprime n)
    (h : n.totient=A ∧ testSum n=B) (e : p*n=N) (eA : (p-1)*A=U) (eB : p*B+(n-A)=V) :
    N.totient = U ∧ testSum N = V := e ▸ eA ▸ eB ▸ extend_state hn hp hc h

private theorem state_1 : Nat.totient 1=1 ∧ testSum 1=1 := by simp [testSum,complementarySum]
private theorem state_5 : Nat.totient 5=4 ∧ testSum 5=5 :=
  state_values (n := 1) (p := 5) (A := 1) (B := 1) (by decide) prime_5 (by decide) state_1 (by decide) (by decide) (by decide)

private theorem state_35 : Nat.totient 35=24 ∧ testSum 35=36 :=
  state_values (n := 5) (p := 7) (A := 4) (B := 5) (by decide) prime_7 (by decide) state_5 (by decide) (by decide) (by decide)

private theorem state_455 : Nat.totient 455=288 ∧ testSum 455=479 :=
  state_values (n := 35) (p := 13) (A := 24) (B := 36) (by decide) prime_13 (by decide) state_35 (by decide) (by decide) (by decide)

private theorem state_8645 : Nat.totient 8645=5184 ∧ testSum 8645=9268 :=
  state_values (n := 455) (p := 19) (A := 288) (B := 479) (by decide) prime_19 (by decide) state_455 (by decide) (by decide) (by decide)

private theorem state_198835 : Nat.totient 198835=114048 ∧ testSum 198835=216625 :=
  state_values (n := 8645) (p := 23) (A := 5184) (B := 9268) (by decide) prime_23 (by decide) state_8645 (by decide) (by decide) (by decide)

private theorem state_7356895 : Nat.totient 7356895=4105728 ∧ testSum 7356895=8099912 :=
  state_values (n := 198835) (p := 37) (A := 114048) (B := 216625) (by decide) prime_37 (by decide) state_198835 (by decide) (by decide) (by decide)

private theorem state_11600182827415 : Nat.totient 11600182827415=6473813372928 ∧ testSum 11600182827415=12771758194791 :=
  state_values (n := 7356895) (p := 1576777) (A := 4105728) (B := 8099912) (by decide) prime_1576777 (by decide) state_7356895 (by decide) (by decide) (by decide)

private theorem state_21526180550403944960762945 : Nat.totient 21526180550403944960762945=12013299927122524269060096 ∧ testSum 21526180550403944960762945=23700244809718815658869640 :=
  state_values (n := 11600182827415) (p := 1855675972583) (A := 6473813372928) (B := 12771758194791) (by decide) prime_1855675972583 (by decide) state_11600182827415 (by decide) (by decide) (by decide)

private theorem old_pass (h : testSum (1855675972583*11600182827415)=23700244809718815658869640) :
    powerSum (1855675972583*11600182827415) ≡ (1855675972583*11600182827415).totient [MOD 11600182827415] := by
  rw [local_test (by decide) (dvd_mul_left 11600182827415 1855675972583),h]
  decide

private theorem new_fails (h : testSum (1855675972583*11600182827415)=23700244809718815658869640) :
    ¬ powerSum (1855675972583*11600182827415) ≡ (1855675972583*11600182827415).totient [MOD 1855675972583] := by
  rw [local_test (by decide) (dvd_mul_right 1855675972583 11600182827415),h]
  decide

private theorem zn : (1668259593751 : ZMod 1855675972583)*11600182827415=6473813372928 := by decide
private theorem zp : (1668259593751 : ZMod 1855675972583)^927837986291=1 := by reduce_mod_char
private theorem zu : (1668259593751 : ZMod 1855675972583)≠1 := by decide

theorem old_tests_and_characters :
    let q := 1855675972583
    let N := 11600182827415
    let m := q*N
    q.Prime ∧ (powerSum m ≡ m.totient [MOD N]) ∧ ¬ (powerSum m ≡ m.totient [MOD q]) ∧
    (∀ k : ℕ, 0<k → k<927837986291 → ∃ x : ZMod q, x^k*(N:ZMod q) = (N.totient:ZMod q)) := by
  intro q N m
  refine ⟨prime_1855675972583, old_pass state_21526180550403944960762945.2, new_fails state_21526180550403944960762945.2, ?_⟩
  rw [state_11600182827415.1]
  exact all_powers _ _ _ prime_927837986291 zp zu zn

def support : Finset ℕ := {5,7,13,19,23,37,1576777,1855675972583}

theorem actual_support : Nat.primeFactors (1855675972583*11600182827415) = support := by
  rw [Nat.primeFactors_mul (by decide) (by decide), prime_1855675972583.primeFactors]
  rw [show 11600182827415 = 1576777*7356895 by decide, Nat.primeFactors_mul (by decide) (by decide), prime_1576777.primeFactors]
  rw [show 7356895 = 37*198835 by decide, Nat.primeFactors_mul (by decide) (by decide), prime_37.primeFactors]
  rw [show 198835 = 23*8645 by decide, Nat.primeFactors_mul (by decide) (by decide), prime_23.primeFactors]
  rw [show 8645 = 19*455 by decide, Nat.primeFactors_mul (by decide) (by decide), prime_19.primeFactors]
  rw [show 455 = 13*35 by decide, Nat.primeFactors_mul (by decide) (by decide), prime_13.primeFactors]
  rw [show 35 = 7*5 by decide, Nat.primeFactors_mul (by decide) (by decide), prime_7.primeFactors]
  rw [show 5 = 5*1 by decide, Nat.primeFactors_mul (by decide) (by decide), prime_5.primeFactors]
  rw [Nat.primeFactors_one]
  decide

def reduced_product (S : Finset ℕ) := ∏ i ∈ S,i
def reduced_totient (S : Finset ℕ) := ∏ i ∈ S,(i-1)
def reduced_denominator (S : Finset ℕ) :=
  let m := reduced_product S
  m / m.gcd (reduced_totient S + ∑ i ∈ S,(m/i))

/-- Every possible single omission and pair omission passes its necessary size bound. -/
theorem all_deletion_bounds :
    (∀ p : support, let T := support.erase p.val
                    p.val ≤ reduced_product T-reduced_totient T) ∧
    (∀ p q : support, p≠q →
      2*p.val*q.val < reduced_denominator ((support.erase p.val).erase q.val)*(p.val+q.val)) := by
  decide

end OrdowskiResta.DeletionBarrier
#print axioms OrdowskiResta.DeletionBarrier.actual_support
#print axioms OrdowskiResta.DeletionBarrier.old_tests_and_characters
#print axioms OrdowskiResta.DeletionBarrier.all_deletion_bounds

namespace OrdowskiResta.SafePrimeBarrier
open RadicalResidue PrimeExtensions

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem prime_61 : Nat.Prime 61 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_131 : Nat.Prime 131 := by norm_num

private theorem prime_184711 : Nat.Prime 184711 := by
  apply lucas_primality 184711 3
  · change (3:ZMod 184711)^184710 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 184711-1 = 2*(3*(5*(47*(131)))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_3, Nat.prime_dvd_prime_iff_eq hr prime_5, Nat.prime_dvd_prime_iff_eq hr prime_47, Nat.prime_dvd_prime_iff_eq hr prime_131] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_250000427749 : Nat.Prime 250000427749 := by
  apply lucas_primality 250000427749 2
  · change (2:ZMod 250000427749)^250000427748 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 250000427749-1 = 2*(2*(3*(43*(43*(61*(184711)))))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_3, Nat.prime_dvd_prime_iff_eq hr prime_43, Nat.prime_dvd_prime_iff_eq hr prime_61, Nat.prime_dvd_prime_iff_eq hr prime_184711] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_1000001710997 : Nat.Prime 1000001710997 := by
  apply lucas_primality 1000001710997 2
  · change (2:ZMod 1000001710997)^1000001710996 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 1000001710997-1 = 2*(2*(250000427749)) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_250000427749] at hd
    rcases hd with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_149 : Nat.Prime 149 := by norm_num

private theorem prime_479 : Nat.Prime 479 := by norm_num

private theorem prime_6212131841 : Nat.Prime 6212131841 := by
  apply lucas_primality 6212131841 6
  · change (6:ZMod 6212131841)^6212131840 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 6212131841-1 = 2*(2*(2*(2*(2*(2*(2*(2*(2*(2*(5*(17*(149*(479))))))))))))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_5, Nat.prime_dvd_prime_iff_eq hr prime_17, Nat.prime_dvd_prime_iff_eq hr prime_149, Nat.prime_dvd_prime_iff_eq hr prime_479] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_186363955231 : Nat.Prime 186363955231 := by
  apply lucas_primality 186363955231 3
  · change (3:ZMod 186363955231)^186363955230 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 186363955231-1 = 2*(3*(5*(6212131841))) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_3, Nat.prime_dvd_prime_iff_eq hr prime_5, Nat.prime_dvd_prime_iff_eq hr prime_6212131841] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_1863639552311 : Nat.Prime 1863639552311 := by
  apply lucas_primality 1863639552311 17
  · change (17:ZMod 1863639552311)^1863639552310 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 1863639552311-1 = 2*(5*(186363955231)) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_5, Nat.prime_dvd_prime_iff_eq hr prime_186363955231] at hd
    rcases hd with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime_3727279104623 : Nat.Prime 3727279104623 := by
  apply lucas_primality 3727279104623 5
  · change (5:ZMod 3727279104623)^3727279104622 = 1
    reduce_mod_char
  · intro r hr hd
    rw [show 3727279104623-1 = 2*(1863639552311) by decide] at hd
    simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr prime_2, Nat.prime_dvd_prime_iff_eq hr prime_1863639552311] at hd
    rcases hd with rfl | rfl <;> reduce_mod_char <;> decide

private theorem discrepancy_ne_one : (3620785415919 : ZMod 3727279104623) ≠ 1 := by decide
private theorem discrepancy_mul : (3620785415919 : ZMod 3727279104623)*35000059884895 = 24000041063904 := by decide
private theorem discrepancy_power : (3620785415919 : ZMod 3727279104623)^1863639552311 = 1 := by reduce_mod_char

private theorem all_powers {q L : ℕ} (z N A : ZMod q) (hL : L.Prime) (hpow : z^L=1)
    (hne : z≠1) (he : z*N=A) : ∀ k : ℕ, 0<k → k<L → ∃ x : ZMod q, x^k*N=A := by
  intro k hk hkL
  let _ : Fact L.Prime := ⟨hL⟩
  have hz : orderOf z = L := orderOf_eq_prime hpow hne
  have hc : k.Coprime (orderOf z) := by
    rw [hz, Nat.coprime_comm, hL.coprime_iff_not_dvd]
    exact fun h => hkL.not_ge (Nat.le_of_dvd hk h)
  obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime hc
  refine ⟨z^a, ?_⟩
  rw [←pow_mul, Nat.mul_comm a k, pow_mul, ha, he]

private theorem character_test : ∀ k : ℕ, 0<k → k<1863639552311 → ∃ x : ZMod 3727279104623,
    x^k * ((35*1000001710997 : ℕ) : ZMod 3727279104623) = ((24*(1000001710997-1) : ℕ) : ZMod 3727279104623) :=
  all_powers 3620785415919 _ _ prime_1863639552311 discrepancy_power discrepancy_ne_one discrepancy_mul

/-- A size-compatible false local equality passing every bounded-power test below L. -/
theorem balanced_safe_example :
    let p := 1000001710997
    let q := 3727279104623
    let L := 1863639552311
    let n := 35*p
    let m := q*n
    p.Prime ∧ q.Prime ∧ L.Prime ∧ p<q ∧ q≤n-n.totient ∧
      (powerSum m ≡ m.totient [MOD n]) ∧ ¬ (powerSum m ≡ m.totient [MOD q]) ∧
      (∀ k : ℕ, 0<k → k<L → ∃ x : ZMod q, x^k * (n:ZMod q) = (n.totient:ZMod q)) := by
  intro p q L n m
  have hp : p.Prime := prime_1000001710997
  have hq : q.Prime := prime_3727279104623
  have hL : L.Prime := prime_1863639552311
  have hp35 : (35:ℕ).Coprime p := by decide
  have hpn : p.Coprime 35 := hp35.symm
  have hqn : q.Coprime n := by decide
  have hcnt : (35:ℕ).totient = 24 := by decide
  have hnt : n.totient = 24*(p-1) := by
    rw [show n=35*p from rfl, Nat.totient_mul hp35, Nat.totient_prime hp, hcnt]
  have hB : testSum 35 = 36 := by
    have h5 : Nat.Prime 5 := by decide
    have h7 : Nat.Prime 7 := by decide
    have hset : (35:ℕ).primeFactors = {5,7} := by
      change (5*7 : ℕ).primeFactors = _
      rw [Nat.primeFactors_mul (by decide) (by decide), h5.primeFactors, h7.primeFactors]
      decide
    norm_num [testSum, complementarySum, hcnt, hset]
  have htest : testSum m = q*(p*36+11)+(n-24*(p-1)) := by
    have hBn : testSum n = p*36+11 := by
      rw [show n=p*35 by simp [n, Nat.mul_comm], insert_testSum 35 p (by decide) hp hpn, hcnt, hB]
    rw [show m=q*n from rfl, insert_testSum n q (by decide) hq hqn, hnt, hBn]
  refine ⟨hp,hq,hL,by decide,by rw [hnt]; decide, ?_, ?_, ?_⟩
  · rw [local_test (by decide) (dvd_mul_left n q), htest]
    decide
  · rw [local_test (by decide) (dvd_mul_right q n), htest]
    decide
  · rw [hnt]
    exact character_test

end OrdowskiResta.SafePrimeBarrier
#print axioms OrdowskiResta.SafePrimeBarrier.balanced_safe_example

namespace OrdowskiResta.PrattTransfer
open Finset

/-- Primes whose Pratt tree contains 3, with 3 included at depth zero. -/
inductive FromThree : ℕ → Prop
  | three : FromThree 3
  | step {p q : ℕ} : FromThree p → q.Prime → p ∣ q - 1 → FromThree q

theorem FromThree.prime {p : ℕ} (h : FromThree p) : p.Prime := by
  cases h with
  | three => decide
  | step _ h _ => exact h

def K : Finset ℕ := {2,5,11,17,23,41,47,83,101,137,167}

set_option maxRecDepth 20000 in
private theorem Kclosed : ∀ q ∈ K, ∀ p ∈ range 168,
    p.Prime → p ∣ q - 1 → p ∈ K := by decide

private theorem Kreach {p : ℕ} (hr : FromThree p) : p ∉ K := by
  induction hr with
  | three => decide
  | @step p q h hq hd ih =>
    intro hK
    have hbound : ∀ r ∈ K, r < 168 := by decide
    have hpq := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega) hd
    exact ih (Kclosed q hK p (mem_range.mpr (by have := hbound q hK; omega)) h.prime hd)

def oddK := K.erase 2
def Normal (S : Finset ℕ) := ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q - 1
def massQ (S : Finset ℕ) := ∑ p ∈ S, (1:ℚ)/p

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
private theorem finite_omits : ∀ T ∈ oddK.powerset, Normal T →
    (1597:ℚ)/10000 < massQ (oddK \ T) := by
  unfold Normal massQ oddK K
  decide +kernel

open scoped Classical
noncomputable def mass (S : Finset ℕ) := ∑ p ∈ S, (1:ℝ)/p

set_option maxRecDepth 10000 in
private theorem omitted_mass (S : Finset ℕ)
    (hodd : ∀ p ∈ S, p ≠ 2) (hpr : ∀ p ∈ S, p.Prime)
    (hn : Normal S)
    (bound : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ FromThree p) →
      mass T ≤ 2/3) :
    mass S < mass (S.filter (fun p => FromThree p)) + (2/3 - 1597/10000) := by
  let A := S.filter (fun p => ¬ FromThree p)
  let D := oddK \ (oddK ∩ S)
  have hDsub : D ⊆ oddK := sdiff_subset
  have hn' : Normal (oddK ∩ S) :=
    fun p hp q hq => hn p (mem_inter.mp hp).2 q (mem_inter.mp hq).2
  have hDq := finite_omits (oddK ∩ S) (mem_powerset.mpr inter_subset_left) hn'
  have hD : (1597:ℝ)/10000 < mass D := by
    unfold massQ at hDq
    dsimp only [mass, D]
    have hc := (Rat.cast_lt (K := ℝ)).mpr hDq
    push_cast at hc
    exact hc
  have hdis : Disjoint A D := disjoint_left.mpr (by
    intro p hp hp'
    exact (mem_sdiff.mp hp').2 (mem_inter.mpr ⟨hDsub hp', (mem_filter.mp hp).1⟩))
  have hKpr : ∀ p ∈ K, Nat.Prime p := by decide
  have htot := bound (A ∪ D) (by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hs,hf⟩ := mem_filter.mp h
      exact ⟨hpr p hs, hodd p hs, hf⟩
    · obtain ⟨h2,hk⟩ := mem_erase.mp (hDsub h)
      exact ⟨hKpr p hk, h2, fun hr => Kreach hr hk⟩)
  have hsplit : mass (A ∪ D) = mass A + mass D := sum_union hdis
  have hfull : mass (S.filter (fun p => FromThree p)) + mass A = mass S :=
    sum_filter_add_sum_filter_not ..
  linarith

private theorem two_thirds (S : Finset ℕ)
    (hodd : ∀ p ∈ S, p ≠ 2) (hpr : ∀ p ∈ S, p.Prime)
    (hn : Normal S)
    (bound : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ FromThree p) →
      mass T ≤ 2/3)
    (hg : (9207:ℝ)/5000 < mass S) :
    (4:ℝ)/3 < mass (S.filter (fun p => FromThree p)) := by
  have hh := omitted_mass S hodd hpr hn bound
  linarith

/-- The finite-product consequence of Ford, Konyagin and Luca, Theorem 3.
Every finite product exceeds or equals their infinite-product lower bound. -/
def FKLBound := ∀ V : Finset ℕ, (∀ p ∈ V, p.Prime ∧ ¬ FromThree p) →
    (157:ℝ)/625 ≤ ∏ p ∈ V, (1-(1:ℝ)/p)

private theorem odd_mass_bound (hFKL : FKLBound) (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ FromThree p) : mass T ≤ 2/3 := by
  let S := insert 5 T
  let U := S.erase 5
  have h5 : 5 ∈ S := mem_insert_self _ _
  have h2 : 2 ∉ S := by
    intro h
    rcases mem_insert.mp h with h | h
    · omega
    · exact (ht _ h).2.1 rfl
  have hs (p) (hp : p ∈ S) : p.Prime ∧ ¬ FromThree p := by
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨by decide, fun h => Kreach h (by decide)⟩
    · exact ⟨(ht _ hp).1, (ht _ hp).2.2⟩
  have hb := hFKL (insert 2 S) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨by decide, fun h => Kreach h (by decide)⟩
    · exact hs _ hp)
  rw [prod_insert h2, ← mul_prod_erase S _ h5] at hb
  change (157:ℝ)/625 ≤ (1-1/2)*((1-1/5)*(∏ p ∈ U, (1-(1:ℝ)/p))) at hb
  have hprod : (∏ p ∈ U, (1-(1:ℝ)/p)) ≤ Real.exp (-(mass U)) := by
    rw [mass, ← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod
    · intro p hp
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hs p (mem_of_mem_erase hp)).1.one_le
      exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < p)).mpr h1)
    · intro p hp; exact Real.one_sub_le_exp_neg _
  have hu : mass U ≤ (7:ℝ)/15 := by
    by_contra! hh
    have he := Real.exp_lt_exp.mpr (neg_lt_neg hh)
    rw [Real.exp_neg (7/15)] at he
    have he' : (250:ℝ)/157 < Real.exp (7/15) := by
      have hh := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 7/15 by norm_num) 6
      refine lt_of_lt_of_le ?_ hh
      norm_num [sum_range_succ, Nat.factorial]
    have he'' : (Real.exp (7/15))⁻¹ < (157:ℝ)/250 := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      linarith
    linarith
  have hsplit : 1/(5:ℝ) + mass U = mass S := by
    simpa [mass, U] using add_sum_erase S (fun p : ℕ => (1:ℝ)/p) h5
  have hsub : T ⊆ S := subset_insert _ _
  have hmono : mass T ≤ mass S := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  linarith

private lemma not_dvd_pred (S : Finset ℕ) (hprime : ∀ r ∈ S, Nat.Prime r)
    (hdiv : (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a) :
    ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ (s - 1) := by
  intro r hr s hs hdvd
  have hpr : r.Prime := hprime r hr
  have hne : s ≠ r := by
    rintro rfl
    have h1 : 1 ≤ s := hpr.one_le
    have hsub : s ∣ s - (s - 1) := Nat.dvd_sub (dvd_refl s) hdvd
    rw [show s - (s - 1) = 1 by omega] at hsub
    exact hpr.not_dvd_one hsub
  have hdvd_tot : r ∣ (∏ a ∈ S, (a - 1)) + ∑ a ∈ S, ∏ b ∈ S.erase a, b :=
    (dvd_prod_of_mem _ hr).trans hdiv
  have hdvd_phi : r ∣ ∏ a ∈ S, (a - 1) := hdvd.trans (dvd_prod_of_mem _ hs)
  have hdvd_sum : r ∣ ∑ a ∈ S, ∏ b ∈ S.erase a, b :=
    (Nat.dvd_add_right hdvd_phi).mp hdvd_tot
  rw [← Finset.add_sum_erase _ _ hr] at hdvd_sum
  have hdvd_rest : r ∣ ∑ a ∈ S.erase r, ∏ b ∈ S.erase a, b := by
    apply Finset.dvd_sum
    intro a ha
    have har : r ∈ S.erase a := mem_erase.mpr ⟨(mem_erase.mp ha).1.symm, hr⟩
    exact dvd_prod_of_mem _ har
  have hdvd_self : r ∣ ∏ b ∈ S.erase r, b := (Nat.dvd_add_left hdvd_rest).mp hdvd_sum
  obtain ⟨b, hb, hrb⟩ := hpr.prime.dvd_finsetProd_iff _ |>.mp hdvd_self
  have hpb : b.Prime := hprime b (mem_of_mem_erase hb)
  have heq : r = b := (Nat.prime_dvd_prime_iff_eq hpr hpb).mp hrb
  exact (mem_erase.mp hb).1 heq.symm

/-- Any composite-support solution has reciprocal mass exceeding 4/3 on
primes whose Pratt trees contain 3, assuming the published FKL Euler bound. -/
theorem pratt_mass (hFKL : FKLBound) {m : ℕ} (hm : 0 < m)
    (hc : 2 ≤ m.primeFactors.card)
    (h : RadicalResidue.powerSum m ≡ m.totient [MOD m]) :
    (4:ℝ)/3 < mass (m.primeFactors.filter (fun p => FromThree p)) := by
  have hOdd := Shifted.odd_of_two_prime_factors m hm hc h
  apply two_thirds
  · intro p hp heq
    subst p
    exact (Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  · exact fun _ hp => Nat.prime_of_mem_primeFactors hp
  · apply not_dvd_pred _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    apply OMA.R_oeis_a000961_R1_H2_R1.integral_support m hm
    intro q e t hq hc' heq
    subst m
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    exact (OrdowskiResta.localSum q e t hq ht hc').mp
      (Nat.ModEq.of_dvd (dvd_mul_right _ _) h)
  · exact odd_mass_bound hFKL
  · exact PrimeFactorRange.mass_lower hm hc h

#print axioms pratt_mass
-- The following parity lemma is from Left to Solve reduction R1.H2.R1.H2.R1.
private lemma odd_card_of_three_mem (S : Finset ℕ) (hprime : ∀ r ∈ S, Nat.Prime r) (h3 : 3 ∈ S)
    (hdiv : (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a)
    (hndvd : ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ (s - 1)) :
    Odd S.card := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmod2 : ∀ b ∈ S.erase 3, (b : ZMod 3) = 2 ∧ ((b - 1 : ℕ) : ZMod 3) = 1 := by
    intro b hb
    obtain ⟨hne, hbS⟩ := mem_erase.mp hb
    have hpb : b.Prime := hprime b hbS
    have hnd0 : ¬ 3 ∣ b := fun hd => hne ((Nat.prime_dvd_prime_iff_eq (by decide) hpb).mp hd).symm
    have hnd1 : ¬ 3 ∣ (b - 1) := hndvd 3 h3 b hbS
    have hb2 : b % 3 = 2 := by
      have h1 : 1 ≤ b := hpb.one_le
      omega
    have hbm1 : (b - 1) % 3 = 1 := by
      have h1 : 1 ≤ b := hpb.one_le
      omega
    constructor
    · rw [← ZMod.natCast_mod b 3, hb2]; rfl
    · rw [← ZMod.natCast_mod (b - 1) 3, hbm1]; rfl
  have h3dvd : 3 ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a :=
    (dvd_prod_of_mem _ h3).trans hdiv
  have hz : (((∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a : ℕ) : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 3).mpr h3dvd
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_prod] at hz
  have hsum_eq : (∑ r ∈ S, ((∏ a ∈ S.erase r, a : ℕ) : ZMod 3)) =
      ((∏ a ∈ S.erase 3, a : ℕ) : ZMod 3) := by
    apply Finset.sum_eq_single_of_mem 3 h3
    intro r hr hne
    exact (ZMod.natCast_eq_zero_iff _ 3).mpr (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm, h3⟩))
  rw [hsum_eq, ← Finset.mul_prod_erase S (fun r => ((r - 1 : ℕ) : ZMod 3)) h3] at hz
  have hphi_eq : (∏ r ∈ S.erase 3, ((r - 1 : ℕ) : ZMod 3)) = 1 := by
    rw [Finset.prod_congr rfl (fun b hb => (hmod2 b hb).2), Finset.prod_const_one]
  have hprod_eq : ((∏ a ∈ S.erase 3, a : ℕ) : ZMod 3) = (2 : ZMod 3) ^ (S.erase 3).card := by
    rw [Nat.cast_prod, Finset.prod_congr rfl (fun b hb => (hmod2 b hb).1), Finset.prod_const]
  rw [hphi_eq, mul_one, hprod_eq] at hz
  have hpow : (2 : ZMod 3) ^ (S.erase 3).card = 1 := by
    have h2 : ((3 - 1 : ℕ) : ZMod 3) = 2 := rfl
    have h30 : (3 : ZMod 3) = 0 := rfl
    rw [h2] at hz
    linear_combination hz - h30
  have heven : Even (S.erase 3).card := by
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
    have hsq : (2 : ZMod 3) ^ 2 = 1 := rfl
    rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
    have h21 : (2 : ZMod 3) ≠ 1 := fun h => by
      have hv : (2 : ℕ) = 1 := congrArg ZMod.val h
      omega
    exact h21 hpow
  obtain ⟨k, hk⟩ := heven
  have hcard : S.card = (S.erase 3).card + 1 := (Finset.card_erase_add_one h3).symm
  exact ⟨k, by omega⟩

/-- With 3 in the support the integral quotient is odd, hence at least three. -/
theorem three_le_ratio {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (h : RadicalResidue.powerSum m ≡ m.totient [MOD m]) (h3 : 3 ∈ m.primeFactors) :
    (3:ℚ) ≤ SupportBound.ratio m.primeFactors := by
  let S := m.primeFactors
  have hp (p) (hr : p ∈ S) : Nat.Prime p := Nat.prime_of_mem_primeFactors hr
  have hi := SupportBound.integral_of_power_sum m hm h
  have htwo := SupportBound.two_le_ratio S hp hc hi
  obtain ⟨k,hk⟩ := hi
  change SupportBound.ratio S = k at hk
  rw [hk] at htwo ⊢
  by_contra! hf
  have htwo' : (2:ℤ) ≤ k := by exact_mod_cast htwo
  have hthree' : k < (3:ℤ) := by exact_mod_cast hf
  have he : k = 2 := by omega
  subst k
  have hNpos : 0 < SupportBound.prodPrimes S :=
    prod_pos fun p hr => by exact_mod_cast (hp p hr).pos
  have hn : (SupportBound.prodPrimes S : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hnumeq : SupportBound.numerator S = 2*SupportBound.prodPrimes S := by
    rw [SupportBound.ratio, div_eq_iff hn] at hk
    exact_mod_cast hk
  have hdiv := OMA.R_oeis_a000961_R1_H2_R1.integral_support m hm (by
    intro q e t hq hcp heq
    subst m
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    exact (OrdowskiResta.localSum q e t hq ht hcp).mp
      (Nat.ModEq.of_dvd (dvd_mul_right _ _) h))
  have hcard := odd_card_of_three_mem S hp h3 hdiv (not_dvd_pred S hp hdiv)
  have hOdd := Shifted.odd_of_two_prime_factors m hm hc h
  have h1 (p) (hr : p ∈ S) : (p : ZMod 2) = 1 := by
    have hodd : Odd p := Odd.of_dvd_nat hOdd (Nat.dvd_of_mem_primeFactors hr)
    rw [← ZMod.natCast_mod p 2, Nat.odd_iff.mp hodd]
    rfl
  have hNzero := congrArg (fun z : ℤ => (z : ZMod 2)) hnumeq
  have hpred : ((SupportBound.prodPred S : ℤ) : ZMod 2) = 0 := by
    rw [SupportBound.prodPred, Int.cast_prod]
    apply prod_eq_zero h3
    decide
  have hcard1 : (S.card : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod S.card 2, Nat.odd_iff.mp hcard]
    rfl
  have hsum (p) : (∏ r ∈ S.erase p, (((r:ℤ):ZMod 2))) = 1 := by
    exact prod_eq_one (fun r hr => by simpa using h1 r (mem_of_mem_erase hr))
  change ((SupportBound.numerator S : ℤ) : ZMod 2) = ((2*SupportBound.prodPrimes S : ℤ) : ZMod 2) at hNzero
  simp only [SupportBound.numerator, Int.cast_add, Int.cast_sum, Int.cast_prod, Int.cast_mul,
    Int.cast_ofNat, hpred, hsum, sum_const, nsmul_eq_mul, mul_one, zero_add, hcard1] at hNzero
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at hNzero
  exact one_ne_zero hNzero

/-- Reserving 3's Euler factor gives reciprocal mass greater than 2.95. -/
theorem three_mass {m : ℕ} (hm : 0 < m) (hc : 2 ≤ m.primeFactors.card)
    (h : RadicalResidue.powerSum m ≡ m.totient [MOD m]) (h3 : 3 ∈ m.primeFactors) :
    (59:ℝ)/20 < mass m.primeFactors := by
  let S := m.primeFactors
  let U := S.erase 3
  have hp (p) (hr : p ∈ S) : Nat.Prime p := Nat.prime_of_mem_primeFactors hr
  have hratio := three_le_ratio hm hc h h3
  change (3:ℚ) ≤ SupportBound.ratio S at hratio
  rw [Shifted.ratio_eq_density_add_mass S hp] at hratio
  have hr : (3:ℝ) ≤ (1-1/3)*(∏ p ∈ U,(1-(1:ℝ)/p)) + mass S := by
    dsimp [Shifted.unitDensity, Shifted.reciprocalMass] at hratio
    have hh := Rat.cast_le (K := ℝ) |>.mpr hratio
    push_cast at hh
    rw [← mul_prod_erase S (fun p : ℕ => (1-(1:ℝ)/p)) h3] at hh
    exact hh
  have hprod : (∏ p ∈ U, (1-(1:ℝ)/p)) ≤ Real.exp (-(mass U)) := by
    rw [mass, ← sum_neg_distrib, Real.exp_sum]
    apply prod_le_prod
    · intro p hr
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hp p (mem_of_mem_erase hr)).one_le
      exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < p)).mpr h1)
    · intro p hr; exact Real.one_sub_le_exp_neg _
  let b : ℝ := 59/20-1/3
  have hb : 2/3 < (3-59/20)*Real.exp b := by
    have ht := Real.sum_le_exp_of_nonneg (show 0 ≤ b by norm_num [b]) 10
    have hlo : 2/3 < (3-59/20)*(∑ j ∈ range 10, b^j/(j.factorial:ℝ)) := by
      norm_num [b, sum_range_succ, Nat.factorial]
    exact hlo.trans_le (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hbound : (2/3)*Real.exp (-b) + (59:ℝ)/20 < 3 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    linarith only [(div_lt_iff₀ (Real.exp_pos _)).mpr hb]
  have hsplit : 1/(3:ℝ) + mass U = mass S := by
    simpa [mass, U] using add_sum_erase S (fun p : ℕ => (1:ℝ)/p) h3
  have hs0 : 0 ≤ mass U := sum_nonneg fun _ _ => by positivity
  by_contra! hle
  change mass S ≤ 59/20 at hle
  have hUb : mass U ≤ b := by dsimp [b]; linarith
  have hE := Real.exp_le_one_iff.mpr (show -(mass U) ≤ 0 by linarith)
  have hlo := Real.one_sub_le_exp_neg (b-mass U)
  have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (-(mass U))).le
  have hstep := mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hUb)
  rw [← Real.exp_add, show -(mass U) + -(b-mass U) = -b by ring] at hmul
  dsimp only [b] at hstep hmul
  nlinarith only [hr,hprod,hbound,hmul,hstep,hsplit,hle]

/-- The proper descendants alone contribute more than 2.1 when 3 divides m. -/
theorem three_proper_pratt_mass (hFKL : FKLBound) {m : ℕ} (hm : 0 < m)
    (hc : 2 ≤ m.primeFactors.card) (h : RadicalResidue.powerSum m ≡ m.totient [MOD m])
    (h3 : 3 ∈ m.primeFactors) :
    (21:ℝ)/10 < mass ((m.primeFactors.filter (fun p => FromThree p)).erase 3) := by
  let S := m.primeFactors
  have hOdd := Shifted.odd_of_two_prime_factors m hm hc h
  have hodd (p) (hp : p ∈ S) : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hp (p) (hr : p ∈ S) := Nat.prime_of_mem_primeFactors hr
  have hdiv := OMA.R_oeis_a000961_R1_H2_R1.integral_support m hm (by
    intro q e t hq hcp heq
    subst m
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    exact (OrdowskiResta.localSum q e t hq ht hcp).mp
      (Nat.ModEq.of_dvd (dvd_mul_right _ _) h))
  have hu := omitted_mass S hodd hp (not_dvd_pred S hp hdiv) (odd_mass_bound hFKL)
  have htotal := three_mass hm hc h h3
  let R := S.filter (fun p => FromThree p)
  have hr : 3 ∈ R := mem_filter.mpr ⟨h3,FromThree.three⟩
  have he : 1/(3:ℝ) + mass (R.erase 3) = mass R := by
    simpa [mass] using add_sum_erase R (fun p : ℕ => (1:ℝ)/p) hr
  change mass S < mass R + _ at hu
  change (59:ℝ)/20 < mass S at htotal
  change (21:ℝ)/10 < mass (R.erase 3)
  linarith

#print axioms three_proper_pratt_mass
#print axioms three_le_ratio
#print axioms three_mass

end OrdowskiResta.PrattTransfer

namespace OrdowskiResta.CompletionPacking

private theorem at_least_six {m : ℕ} (L : List ℕ) (hm : 1 < m) (he : L.prod = m)
    (hsmall : ∀ x ∈ L, x^5 < m) : 6 ≤ L.length := by
  cases L with
  | nil => simp_all
  | cons a L =>
    let T := (a :: L).toFinset
    have hT : T.Nonempty := ⟨a, by simp [T]⟩
    let b := T.max' hT
    have hb : b ∈ a :: L := List.mem_toFinset.mp (Finset.max'_mem _ _)
    have hprod := List.prod_le_pow_card (a :: L) b
      (fun x hx => Finset.le_max' T x (List.mem_toFinset.mpr hx))
    by_contra h
    have hlen : (a :: L).length ≤ 5 := by omega
    by_cases hzero : b = 0
    · simp only [hzero, List.length_cons, zero_pow (Nat.succ_ne_zero _), he] at hprod
      omega
    · have hpow := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hzero) hlen
      exact (Nat.not_le_of_lt (hsmall b hb)) (he ▸ hprod.trans hpow)

private theorem one_pair {a b c r m : ℕ} (hr : 0 < r) (em : a*b*c*r=m) :
    a^3 ≤ m ∨ b^3 ≤ m ∨ c^3 ≤ m := by
  by_contra hn
  push Not at hn
  obtain ⟨ha,hb,hc⟩ := hn
  have hprod : m*m*m < (a^3*b^3*c^3) :=
    Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le ha hb.le (by omega)) hc.le (by omega)
  have hl : a*b*c ≤ m := em ▸ Nat.le_mul_of_pos_right _ hr
  have hp := Nat.pow_le_pow_left hl 3
  rw [mul_pow,mul_pow] at hp
  nlinarith

private theorem merge_pair {m : ℕ} (L : List ℕ) (hm : 1 < m) (he : L.prod=m)
    (hsmall : ∀ x ∈ L, x^5 < m) :
    ∃ (v : ℕ) (T : List ℕ), v*T.prod=m ∧ v^3 ≤ m ∧ (∀ x ∈ T, x^5 < m) ∧ T.length+2=L.length := by
  have hl := at_least_six L hm he hsmall
  obtain ⟨a,L,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
  obtain ⟨b,L,rfl⟩ := List.exists_cons_of_length_pos (by simp at hl; omega : 0 < L.length)
  obtain ⟨c,L,rfl⟩ := List.exists_cons_of_length_pos (by simp at hl; omega : 0 < L.length)
  obtain ⟨d,L,rfl⟩ := List.exists_cons_of_length_pos (by simp at hl; omega : 0 < L.length)
  obtain ⟨e,L,rfl⟩ := List.exists_cons_of_length_pos (by simp at hl; omega : 0 < L.length)
  obtain ⟨f,L,rfl⟩ := List.exists_cons_of_length_pos (by simp at hl; omega : 0 < L.length)
  simp only [List.prod_cons] at he
  have hr : 0 < L.prod := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at he
    simp only [mul_zero] at he
    omega
  have hp := one_pair (a:=a*b) (b:=c*d) (c:=e*f) hr (by simpa only [mul_assoc] using he)
  simp only [List.mem_cons, forall_eq_or_imp] at hsmall
  rcases hp with h | h | h
  · refine ⟨a*b, c::d::e::f::L, ?_, h, ?_, ?_⟩
    · simpa only [List.prod_cons, mul_assoc] using he
    · simp_all
    · simp
  · refine ⟨c*d, a::b::e::f::L, ?_, h, ?_, ?_⟩
    · simpa only [List.prod_cons, mul_comm, mul_left_comm, mul_assoc] using he
    · simp_all
    · simp
  · refine ⟨e*f, a::b::c::d::L, ?_, h, ?_, ?_⟩
    · simpa only [List.prod_cons, mul_comm, mul_left_comm, mul_assoc] using he
    · simp_all
    · simp

/-- Among factors each smaller than the fifth root, a divisor
has size between the fifth and cube roots of the whole product. -/
theorem divisor_between {m : ℕ} (L : List ℕ) (hm : 1 < m) (he : L.prod=m)
    (hsmall : ∀ x ∈ L, x^5 < m) : ∃ v, v ∣ m ∧ m ≤ v^5 ∧ v^3 ≤ m := by
  induction len : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain ⟨v,T,hv,hu,ht,hl⟩ := merge_pair L hm he hsmall
    by_cases h : m ≤ v^5
    · exact ⟨v,⟨T.prod,hv.symm⟩,h,hu⟩
    · apply ih (v::T).length (by simp; omega) (v::T) (by simpa using hv) _ rfl
      simpa [Nat.lt_of_not_ge h] using ht

end OrdowskiResta.CompletionPacking
#print axioms OrdowskiResta.CompletionPacking.divisor_between

namespace OrdowskiResta.PolynomialCount
open Finset Counting RadicalResidue

private def certificate (m n : ℕ) : Bool → Prop
  | true => ∃ p, p.Prime ∧ 1 < n ∧ (∀ r ∈ n.primeFactors, r ≤ p) ∧ p*n = m
  | false => ∃ v, v*v ≤ n ∧ n*v = m

private theorem core_bound {n v m Y : ℕ} (h : n*v = m) (h0 : 0 < v) (hbig : m ≤ v^5)
    (hY : m ≤ Y^5) : n ≤ Y^4 := by
  have he : n^5*v^5 ≤ m^4*v^5 := calc
    n^5*v^5 = m^4*m := by rw [←h]; ring
    _ ≤ m^4*v^5 := Nat.mul_le_mul_left _ hbig
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  exact (Nat.le_of_mul_le_mul_right he (pow_pos h0 _)).trans
    (by simpa only [←pow_mul] using Nat.pow_le_pow_left hY 4)

private theorem exists_certificate {m Y : ℕ} (hm : 1 < m) (hcomp : ¬m.Prime)
    (hY : m ≤ Y^5) : ∃ t n, (0 < n ∧ n ≤ Y^4) ∧ certificate m n t := by
  have hm0 : 0 < m := by omega
  by_cases hp : ∃ p ∈ m.primeFactors, m ≤ p^5
  · obtain ⟨p,hp,hpow⟩ := hp
    let nonempty : m.primeFactors.Nonempty := ⟨p,hp⟩
    let q := m.primeFactors.max' nonempty
    have hq := Finset.max'_mem m.primeFactors nonempty
    have hqq : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨n,he⟩ := hd
    have hn : 1 < n := by
      by_contra! h
      interval_cases n <;> simp_all
    have hqn : n*q = m := (mul_comm ..).trans he.symm
    have hmax (r) (hr : r ∈ n.primeFactors) : r ≤ q := by
      apply Finset.le_max'
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
        (Nat.dvd_of_mem_primeFactors hr).trans ⟨q,hqn.symm⟩,hm0.ne'⟩
    exact ⟨true,n,⟨by omega,core_bound hqn hqq.pos
      (hpow.trans (Nat.pow_le_pow_left (Finset.le_max' _ _ hp) 5)) hY⟩,
      q,hqq,hn,hmax,he.symm⟩
  · have allsmall : ∀ p ∈ m.primeFactorsList, p^5 < m := by
      intro p hp'
      exact Nat.lt_of_not_ge (fun h => hp ⟨p,List.mem_toFinset.mpr hp',h⟩)
    obtain ⟨v,hd,hb,hs⟩ := CompletionPacking.divisor_between m.primeFactorsList hm
      (Nat.prod_primeFactorsList hm0.ne') allsmall
    obtain ⟨n,he⟩ := hd
    have hv : 0 < v := Nat.pos_of_ne_zero fun hz => by simp [hz] at he; omega
    have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by simp [hz] at he; omega
    have hnv : n*v = m := (mul_comm ..).trans he.symm
    have hsq : v*v ≤ n := Nat.le_of_mul_le_mul_right
      (show (v*v)*v ≤ n*v by simpa only [←hnv, pow_succ, pow_zero, one_mul] using hs) hv
    exact ⟨false,n,⟨hn,core_bound hnv hv hb hY⟩,v,hsq,hnv⟩

private theorem same_certificate {a b n : ℕ} {t : Bool} (ha : certificate a n t)
    (hb : certificate b n t) (sa : Squarefree a) (sb : Squarefree b)
    (ga : passes a) (gb : passes b) : a = b := by
  cases t with
  | true =>
    obtain ⟨p,hp,hn,hm,rfl⟩ := ha
    obtain ⟨q,hq,_,hk,rfl⟩ := hb
    rw [largest_extension_unique hn hp hq hm hk ga gb]
  | false =>
    obtain ⟨v,hv,rfl⟩ := ha
    obtain ⟨w,hw,rfl⟩ := hb
    rw [SmallCompletion.unique_small_completion sa sb ga gb hv hw]

/-- There are at most twice Y⁴ squarefree passing composites up to Y⁵. -/
theorem squarefree_count (Y : ℕ) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 1 < m ∧ ¬m.Prime ∧ Squarefree m ∧ passes m ∧ m ≤ Y^5) :
    M.card ≤ 2*Y^4 := by
  classical
  have cert (m) (hm : m ∈ M) := exists_certificate (hM m hm).1 (hM m hm).2.1 (hM m hm).2.2.2.2
  choose! t n hbounds hcert using cert
  let f (m : ℕ) := (t m,n m)
  have hcard : M.card ≤ ((univ : Finset Bool) ×ˢ Icc 1 (Y^4)).card := by
    apply card_le_card_of_injOn f
    · intro m hm
      exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr (hbounds m hm)⟩
    · intro a ha b hb he
      have ht := congrArg Prod.fst he
      have hn := congrArg Prod.snd he
      change t a = t b at ht
      change n a = n b at hn
      have hb' := hcert b hb
      rw [←hn,←ht] at hb'
      exact same_certificate (hcert a ha) hb' (hM _ ha).2.2.1 (hM _ hb).2.2.1
        (hM _ ha).2.2.2.1 (hM _ hb).2.2.2.1
  simpa using hcard

end OrdowskiResta.PolynomialCount
#print axioms OrdowskiResta.PolynomialCount.squarefree_count

namespace OrdowskiResta.ExponentLifting
open Finset

/-- The integer m is reconstructed from its kth-power part and all
prime-exponent remainders from a fixed prime support. -/
theorem fixed_support_count {U k : ℕ} (hk : 0 < k) (S : Finset ℕ) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 0 < m ∧ m ≤ U^k ∧ m.primeFactors = S) :
    M.card ≤ U * k^S.card := by
  classical
  let a (m : ℕ) := ∏ p ∈ S, p^(m.factorization p / k)
  let digits (m : ℕ) (p : S) : Fin k := ⟨m.factorization p % k, Nat.mod_lt _ hk⟩
  let b (f : S → Fin k) := ∏ p : S, (p : ℕ)^(f p : ℕ)
  have decode (m) (hm : m ∈ M) : a m ^ k * b (digits m) = m := by
    dsimp only [a,b,digits]
    rw [Finset.prod_coe_sort S (fun p : ℕ => p^(m.factorization p % k)), ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hrec := Nat.prod_primeFactors_pow_factorization (hM m hm).1.ne'
    rw [(hM m hm).2.2] at hrec
    apply Eq.trans _ hrec.symm
    apply prod_congr rfl
    intro p hp
    rw [←pow_mul, ←pow_add, Nat.div_add_mod' (m.factorization p) k]
  let f (m : ℕ) := (a m, digits m)
  have hcard : M.card ≤ (Icc 1 U ×ˢ (univ : Finset (S → Fin k))).card := by
    apply card_le_card_of_injOn f
    · intro m hm
      have hposb : 0 < b (digits m) := Nat.pos_of_ne_zero fun hz => by
        have he := decode m hm
        rw [hz,mul_zero] at he
        exact (hM m hm).1.ne' he.symm
      have hposa : 0 < a m := Nat.pos_of_ne_zero fun hz => by
        have he := decode m hm
        rw [hz,zero_pow hk.ne',zero_mul] at he
        exact (hM m hm).1.ne' he.symm
      have hlim : a m ^ k ≤ U^k := calc
        _ ≤ a m ^ k * b (digits m) := Nat.le_mul_of_pos_right _ hposb
        _ = m := decode m hm
        _ ≤ U^k := (hM m hm).2.1
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hposa,(Nat.pow_le_pow_iff_left hk.ne').mp hlim⟩,
        mem_univ _⟩
    · intro x hx y hy he
      calc x = (f x).1^k * b (f x).2 := (decode x hx).symm
           _ = (f y).1^k * b (f y).2 := by rw [he]
           _ = y := decode y hy
  simpa using hcard

private theorem digit_bound {U k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hprod : (∏ p ∈ S, p) ≤ U^k) :
    k^S.card ≤ k^(k^k) * U := by
  let small := S.filter (· < k^k)
  let big := S.filter (fun p => ¬ p < k^k)
  have hsplit : small.card + big.card = S.card :=
    S.card_filter_add_card_filter_not (· < k^k)
  have hsc : small.card ≤ k^k := by
    apply (Finset.card_le_card (s:=small) (t:=range (k^k)) _).trans (by simp)
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  have hbc : k^big.card ≤ U := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    calc
      (k^big.card)^k = ∏ _ ∈ big, k^k := by simp [←pow_mul,Nat.mul_comm]
      _ ≤ ∏ p ∈ big, p := prod_le_prod' fun p hp => Nat.le_of_not_gt (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le' (filter_subset ..)
        intro p hp hnot
        exact hpos p hp
      _ ≤ U^k := hprod
  rw [←hsplit,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hk hsc) hbc

/-- For each fixed k, a given support has O_k(U²) representatives up to Uᵏ. -/
theorem uniform_support_count {U k : ℕ} (hk : 0 < k) (S : Finset ℕ) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 0 < m ∧ m ≤ U^k ∧ m.primeFactors = S) :
    M.card ≤ k^(k^k)*U^2 := by
  by_cases hn : M.Nonempty
  · obtain ⟨a,ha⟩ := hn
    have data := hM a ha
    have db : k^S.card ≤ k^(k^k)*U := by
      rw [← data.2.2]
      exact digit_bound hk _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
        ((Nat.le_of_dvd data.1 (Nat.prod_primeFactors_dvd _)).trans data.2.1)
    calc
      M.card ≤ U*k^S.card := fixed_support_count hk S M hM
      _ ≤ U*(k^(k^k)*U) := Nat.mul_le_mul_left _ db
      _ = _ := by ring
  · simp_all

/-- Transfer a count of distinct prime supports to all choices of exponents. -/
theorem transfer {U k : ℕ} (hk : 0 < k) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 0 < m ∧ m ≤ U^k) :
    M.card ≤ (M.image Nat.primeFactors).card * (k^(k^k)*U^2) := by
  classical
  rw [Finset.card_eq_sum_card_image (f:=Nat.primeFactors)]
  calc
    _ ≤ ∑ _ ∈ M.image Nat.primeFactors, k^(k^k)*U^2 := by
      apply sum_le_sum
      intro S hS
      apply uniform_support_count hk S
      intro m hm
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      exact ⟨(hM m hm).1,(hM m hm).2,he⟩
    _ = _ := by simp

/-- Any upper bound on squarefree passing composites at a given cutoff
extends to arbitrary exponents with the fixed-support multiplicity factor. -/
theorem lift_squarefree {U k X B : ℕ} (hk : 0 < k) (hX : X ≤ U^k) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 0 < m ∧ m ≤ X ∧ 2 ≤ m.primeFactors.card ∧
      RadicalResidue.powerSum m ≡ m.totient [MOD m])
    (bound : ∀ R : Finset ℕ, (∀ r ∈ R, 1 < r ∧ ¬ r.Prime ∧ Squarefree r ∧
      (RadicalResidue.powerSum r ≡ r.totient [MOD r]) ∧ r ≤ X) → R.card ≤ B) :
    M.card ≤ B*(k^(k^k)*U^2) := by
  classical
  let rad (m : ℕ) := ∏ p ∈ m.primeFactors, p
  let R := M.image rad
  have he (m : ℕ) : (rad m).primeFactors = m.primeFactors :=
    Nat.primeFactors_prod_primeFactors _
  have hr (m) : Squarefree (rad m) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).squarefree
  have hbound : R.card ≤ B := by
    apply bound
    intro r hmem
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hmem
    obtain ⟨hm0,hlim,hcard,hpass⟩ := hM m hm
    have hsize : 2 ≤ (rad m).primeFactors.card := he m ▸ hcard
    have hrad : 0 < rad m := Nat.pos_of_ne_zero (hr m).ne_zero
    have hgt : 1 < rad m := by
      by_contra! h
      have hz : rad m = 1 := by omega
      simp [hz] at hsize
    have hnp : ¬(rad m).Prime := fun h => by simp [h.primeFactors] at hsize
    exact ⟨hgt,hnp,hr m,(RadicalResidue.same_support_iff m (rad m) hm0 hrad (he m).symm).mp hpass,
      (Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd _)).trans hlim⟩
  have hsub : (M.image Nat.primeFactors).card ≤ R.card := by
    apply (Finset.card_le_card (s:=M.image Nat.primeFactors) (t:=R.image Nat.primeFactors) _).trans
      Finset.card_image_le
    intro S hS
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hS
    exact mem_image.mpr ⟨rad m,mem_image_of_mem _ hm,he m⟩
  exact (transfer hk M (fun m hm => ⟨(hM m hm).1,(hM m hm).2.1.trans hX⟩)).trans
    (Nat.mul_le_mul_right _ (hsub.trans hbound))

end OrdowskiResta.ExponentLifting
#print axioms OrdowskiResta.ExponentLifting.transfer

#print axioms OrdowskiResta.ExponentLifting.lift_squarefree
