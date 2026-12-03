import Mathlib

/-! A prime chain of length j ending at a factor of n starts at a factor
of the j-th iterate of Euler's totient. -/
namespace IteratedTotientChains

inductive Chain (r : ℕ) : ℕ → ℕ → Prop
  | start : Chain r 0 r
  | step {j p q} : Chain r j p → q.Prime → p ∣ q-1 → Chain r (j+1) q

theorem dvd_iterate {r j p : ℕ} (h : Chain r j p) :
    ∀ {n : ℕ}, p ∣ n → r ∣ Nat.totient^[j] n := by
  induction h with
  | start => exact fun hn => hn
  | @step j p q _ hq hp ih =>
    intro n hn
    have hqn : q - 1 ∣ n.totient := by
      simpa only [Nat.totient_prime hq] using Nat.totient_dvd_of_dvd hn
    rw [Function.iterate_succ_apply]
    exact ih (hp.trans hqn)

end IteratedTotientChains
#print axioms IteratedTotientChains.dvd_iterate
