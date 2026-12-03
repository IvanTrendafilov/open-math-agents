import Mathlib

/-! A bound on the excess of the reciprocal sum over the Euler product
which uses two distinct prime factors. -/
namespace PrimePairExcess
open Finset

theorem pair_bound {ι : Type*} (S : Finset ι) (f : ι → ℚ) (M : ℚ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i * f j ≤ M) :
    (∏ i ∈ S, (1-f i)) ≤ 1 ∧
    0 ≤ (∏ i ∈ S, (1-f i)) + (∑ i ∈ S, f i) - 1 ∧
    2*((∏ i ∈ S, (1-f i)) + (∑ i ∈ S, f i) - 1)
      ≤ (S.card:ℚ)*((S.card:ℚ)-1)*M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hu, hz, he⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun a ha b hb hn => hpair a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hn)
    obtain ⟨h0,h1⟩ := hf i (mem_insert_self ..)
    have hd : 0 ≤ ∏ j ∈ S, (1-f j) := by
      exact prod_nonneg (fun j hj => sub_nonneg.mpr (hf j (mem_insert_of_mem hj)).2)
    have hp : f i*(∑ j ∈ S, f j) ≤ (S.card:ℚ)*M := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _j ∈ S, M := sum_le_sum (fun j hj =>
          hpair i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun e => hi (e ▸ hj)))
        _ = _ := by simp
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact ⟨by nlinarith only [hu,mul_nonneg h0 hd],
      by nlinarith only [hz,mul_nonneg h0 (sub_nonneg.mpr hu)],
      by nlinarith only [he,hp,mul_nonneg h0 hz]⟩

/-- Exchanging the crossing prime for a supporting prime in the indicated
interval retains the required block size and bounds the packing weight. -/
theorem exchange {u r q Y B : ℝ} (hu : 0 ≤ u)
    (hB : 0 < B) (hq : 0 < q) (hlo : Y ≤ u*B^2) (hup : u ≤ Y)
    (hra : B^2 ≤ r) (hrb : r*B^4 ≤ q) :
    Y ≤ u*r ∧ (u*r)^2/(r*q) ≤ Y^2/B^4 := by
  have hr : 0 < r := (sq_pos_of_pos hB).trans_le hra
  refine ⟨hlo.trans (mul_le_mul_of_nonneg_left hra hu), ?_⟩
  apply (div_le_div_iff₀ (mul_pos hr hq) (pow_pos hB 4)).mpr
  have ha := mul_le_mul_of_nonneg_left hrb (sq_nonneg u)
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hup 2) hq.le
  calc
    (u*r)^2*B^4 = r*(u^2*(r*B^4)) := by ring
    _ ≤ r*(Y^2*q) := mul_le_mul_of_nonneg_left (ha.trans hc) hr.le
    _ = Y^2*(r*q) := by ring

end PrimePairExcess
#print axioms PrimePairExcess.pair_bound
#print axioms PrimePairExcess.exchange
