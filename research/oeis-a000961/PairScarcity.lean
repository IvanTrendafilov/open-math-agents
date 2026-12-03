import Mathlib

/-! A bound on the number of modular rows that can be explained by pairs
whose contributions (q-1)/q are multiplicative inverses. -/

namespace PrimePairScarcity
open Finset

def hasPartner (S : Finset ℕ) (p q : ℕ) : Prop :=
  ∃ r ∈ S.erase p, q+r ≡ 1 [MOD p]

noncomputable def missing (S : Finset ℕ) (p : ℕ) : Finset ℕ := by
  classical
  exact (S.erase p).filter (fun q => ¬ hasPartner S p q)

private theorem no_high_hit {p q r M : ℕ} (hoddQ : Odd q) (hoddR : Odd r)
    (hpq : p < q) (hr : 2 ≤ r) (hqM : q ≤ M) (hrM : r ≤ M) (hM : 2*M < 3*p) :
    ¬ q+r ≡ 1 [MOD p] := by
  intro h
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q+r)).mp h.symm
  have hlo : p*1 < p*j := by omega
  have hhi : p*j < p*3 := by omega
  have h1 := Nat.lt_of_mul_lt_mul_left hlo
  have h3 := Nat.lt_of_mul_lt_mul_left hhi
  have h2 : j=2 := by omega
  obtain ⟨a,ha⟩ := hoddQ
  obtain ⟨b,hb⟩ := hoddR
  rw [h2] at hj
  omega

private theorem count_partners (S D E : Finset ℕ) (p u : ℕ)
    (hD : D ⊆ S.erase p) (hmiss : (missing S p).card ≤ u)
    (hres : ∀ a ∈ D, ∀ b ∈ D, a ≡ b [MOD p] → a=b)
    (htarget : ∀ q ∈ D, ∀ r ∈ S.erase p, q+r ≡ 1 [MOD p] → r ∈ E) :
    D.card ≤ E.card + u := by
  classical
  let V := D \ missing S p
  have hex (q : ℕ) (hq : q ∈ V) : ∃ r ∈ E, q+r ≡ 1 [MOD p] := by
    obtain ⟨hqd,hn⟩ := mem_sdiff.mp hq
    have h : hasPartner S p q := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hD hqd,h⟩)
    obtain ⟨r,hr,he⟩ := h
    exact ⟨r,htarget q hqd r hr he,he⟩
  choose! f hf hr using hex
  have inj : V.card ≤ E.card := by
    apply card_le_card_of_injOn f (fun q hq => hf q hq)
    intro a ha b hb heq
    have h := (hr a ha).trans (hr b hb).symm
    rw [heq] at h
    exact hres a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 (Nat.ModEq.add_right_cancel' _ h)
  have hcount := card_le_card (show D ∩ missing S p ⊆ missing S p from inter_subset_right)
  have hsplit := card_sdiff_add_card_inter D (missing S p)
  change (D \ missing S p).card ≤ E.card at inj
  omega

/-- In a band 2M/3 < p ≤ M the smallest good row must match every
larger member outside the set bounded by M, or lose that member. -/
private theorem band (S T B : Finset ℕ) (M u : ℕ) (hTS : T ⊆ S) (hBT : B ⊆ T)
    (hod : ∀ q ∈ S, Odd q ∧ 3 ≤ q) (hbound : ∀ q ∈ T, q ≤ M)
    (hband : ∀ p ∈ B, 2*M < 3*p)
    (hmiss : ∀ p ∈ B, (missing S p).card ≤ u) :
    B.card ≤ (S \ T).card + u + 1 := by
  classical
  by_cases hn : B.Nonempty
  · let p := B.min' hn
    have hp : p ∈ B := min'_mem _ _
    have hD : B.erase p ⊆ S.erase p := erase_subset_erase p (hBT.trans hTS)
    have hgt (q) (hq : q ∈ B.erase p) : p<q := by
      have h := B.min'_le q (mem_of_mem_erase hq)
      exact lt_of_le_of_ne h (mem_erase.mp hq).1.symm
    have hc := count_partners S (B.erase p) (S \ T) p u hD (hmiss p hp)
      (by
        intro a ha b hb hab
        have h1 := hgt a ha
        have h2 := hgt b hb
        have h3 := hbound a (hBT (mem_of_mem_erase ha))
        have h4 := hbound b (hBT (mem_of_mem_erase hb))
        have h5 := hband p hp
        apply hab.eq_of_abs_lt
        rw [abs_lt]
        omega)
      (by
        intro q hq r hr he
        have hqT := hBT (mem_of_mem_erase hq)
        refine mem_sdiff.mpr ⟨mem_of_mem_erase hr, fun hrT => ?_⟩
        exact no_high_hit (hod q (hTS hqT)).1 (hod r (hTS hrT)).1 (hgt q hq)
          (by have := (hod r (hTS hrT)).2; omega) (hbound q hqT) (hbound r hrT)
          (hband p hp) he)
    rw [card_erase_of_mem hp] at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- If h rows are excepted and each other row has at most u entries
without a partner, the entire set has at most 8h+7u+5 elements.
A partner is allowed to be the entry itself. Primality is unnecessary. -/
theorem bound (S G : Finset ℕ) (u : ℕ) (hG : G ⊆ S)
    (hod : ∀ q ∈ S, Odd q ∧ 3 ≤ q)
    (hmiss : ∀ p ∈ G, (missing S p).card ≤ u) :
    S.card ≤ 8*(S \ G).card + 7*u + 5 := by
  classical
  by_cases hn : G.Nonempty
  · let P := G.max' hn
    have hP : P ∈ G := max'_mem G hn
    have hP3 : 3 ≤ P := (hod P (hG hP)).2
    have hmax (q) (hq : q ∈ G) : q ≤ P := le_max' G q hq
    let A := G.filter (fun q => 2*P < 3*q)
    let T := G \ A
    let B := T.filter (fun q => P ≤ 2*q)
    let U := G.filter (fun q => P ≤ 2*q)
    have hAG : A ⊆ G := filter_subset ..
    have hTG : T ⊆ G := sdiff_subset
    have hBT : B ⊆ T := filter_subset ..
    have hUG : U ⊆ G := filter_subset ..
    have hA := band S G A P u hG hAG hod hmax
      (fun _ h => (mem_filter.mp h).2) (fun q h => hmiss q (hAG h))
    have hTB (q) (hq : q ∈ T) : q ≤ 2*P/3 := by
      obtain ⟨hg,ha⟩ := mem_sdiff.mp hq
      by_contra! h
      exact ha (mem_filter.mpr ⟨hg,by omega⟩)
    have hB := band S T B (2*P/3) u (hTG.trans hG) hBT hod hTB
      (fun q h => by have hz : P ≤ 2*q := (mem_filter.mp h).2; omega)
      (fun q h => hmiss q (hTG (hBT h)))
    have hST : S \ T ⊆ (S \ G) ∪ A := by
      intro q hq
      obtain ⟨hs,hnT⟩ := mem_sdiff.mp hq
      by_cases hg : q ∈ G
      · exact mem_union_right _ (by by_contra ha; exact hnT (mem_sdiff.mpr ⟨hg,ha⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hs,hg⟩)
    have hU : U ⊆ A ∪ B := by
      intro q hq
      by_cases ha : q ∈ A
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hUG hq,ha⟩,(mem_filter.mp hq).2⟩)
    have hSTcard := (card_le_card hST).trans (card_union_le ..)
    have hUcard := (card_le_card hU).trans (card_union_le ..)
    have hPU : P ∈ U := mem_filter.mpr ⟨hP,by omega⟩
    have hL (q) (hq : q ∈ G \ U) : 2*q < P := by
      obtain ⟨hg,hnu⟩ := mem_sdiff.mp hq
      by_contra! h
      exact hnu (mem_filter.mpr ⟨hg,h⟩)
    have hc := count_partners S (G \ U) ((S \ G) ∪ U.erase P) P u
      (by
        intro q hq
        exact mem_erase.mpr ⟨by have := hL q hq; omega,hG (mem_sdiff.mp hq).1⟩)
      (hmiss P hP)
      (by
        intro a ha b hb hab
        exact hab.eq_of_lt_of_lt (by have := hL a ha; omega) (by have := hL b hb; omega))
      (by
        intro q hq r hr he
        by_cases hg : r ∈ G
        · apply mem_union_right
          refine mem_erase.mpr ⟨(mem_erase.mp hr).1,?_⟩
          by_contra hnu
          have h1 := hL q hq
          have h2 := hL r (mem_sdiff.mpr ⟨hg,hnu⟩)
          have h3 := (hod q (hG (mem_sdiff.mp hq).1)).2
          have heq := he.eq_of_lt_of_lt (by omega) (by omega)
          omega
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_of_mem_erase hr,hg⟩))
    have hlast := card_union_le (S \ G) (U.erase P)
    rw [card_erase_of_mem hPU] at hlast
    have hnU := card_pos.mpr (show U.Nonempty from ⟨P,hPU⟩)
    have hparts := card_sdiff_add_card_eq_card hUG
    have hall := card_sdiff_add_card_eq_card hG
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]
    omega

end PrimePairScarcity

#print axioms PrimePairScarcity.bound
