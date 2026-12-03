# Counting possible exceptions to OEIS A000961

The full Ordowski–Resta conjecture remains open here. The [progress index](A000961-progress.txt) covers the written proofs, Lean lemmas and reproducible certificates on this branch. The [character-product bound](CharacterProducts.txt) gives the restrictions on every hypothetical radical. The [squareclass finiteness argument](SquareclassFiniteness.txt) gives the separate result for the parts of the deletion quotients coprime to the radical and its totient.

## Earlier checkpoint

Let E(x) count integers up to x having at least two distinct prime factors whose power sum with exponent φ(m) is congruent to φ(m) modulo m. Lean verifies that E(x) is at most a constant times x^(2/3) log^6(2x). The theorem includes integers with repeated prime factors. Whether E(x) is zero for every x remains open.

- [Written proof](Counterexample-count.txt) gives the counting argument and its consequence that the sum of m^(−s) over all exceptions converges for every s > 2/3.
- [Main Lean file](PrimePowerResidues.lean) contains the end-to-end theorem `OrdowskiResta.SparseCount.all_two_thirds`, the squarefree version, and earlier partial results. `BothEnds.middle_failures` gives a concrete failure of checking only the smallest two and the largest prime. `DeletionGaps.gcd_gap_dvd` restricts common divisors of the quotients obtained by deleting individual primes.
- [Further results](FurtherResults.lean) includes the exact divisor test for completing a set with two primes, local residue counts, congruences for overlapping solutions, and explicit examples. In `PrattTransfer` the analytic Euler-product estimate is an explicit hypothesis in the relevant Lean statements.

Erick Wong studied these numbers under the name *co-Giuga numbers*. Section 2.5.2 of his 1997 thesis gives the local characterization, the criterion involving the reciprocal sum and Euler product, and the reduction to squarefree supports. The OEIS entry records the subsequent Ordowski–Resta formulation. [Wong’s thesis](https://www.nlc-bnc.ca/obj/s4/f2/dsk2/ftp04/mq24272.pdf#page=23) · [OEIS A000961](https://oeis.org/A000961)

## Reproduce the check

Use the prepared formal-conjectures checkout at revision `9097e2f90e66` with its pinned Lean and Mathlib. From this directory run `bash check.sh /path/to/formal-conjectures`. The script checks both files and prints the axiom audits. The principal counting theorem uses `propext`, `Classical.choice` and `Quot.sound`.

Research checkpoint prepared with Codex. The main file credits the upstream authors for reused lemmas. The repository's Apache 2.0 license applies. [Left to Solve problem](https://lefttosolve.com/p/oeis-a000961) · [Earlier reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/117539)
