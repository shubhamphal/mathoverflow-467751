module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

namespace Mathoverflow467751

/-- The set of positive integers `n` satisfying `n = c * (Nat.divisors n).card` (whose cardinality
is the `c`-th term of OEIS A051521). -/
def solutions (c : ℕ) : Set ℕ := {n | 0 < n ∧ n = c * (Nat.divisors n).card}

/-- The squareful part of a natural number `n`, defined as the product of `p ^ v_p(n)` over all
prime factors `p` of `n` with `v_p(n) ≥ 2`. -/
def squarefulPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p

/-- For every positive integer `c`, the solution set `solutions c` is finite. -/
theorem finite_solutions (c : ℕ) (hc : 0 < c) : (solutions c).Finite := by
  sorry

/-- Universal Fermat-exponent squareful obstruction. -/
theorem two_pow_lt_squarefulPart_pow_four (m A B : ℕ) (hm : 0 < m) (hA : Odd A) (hB : Odd B)
    (h : 2 ^ (m + 1) * B * (Nat.divisors A).card = (2 ^ m + 1) * A * (Nat.divisors B).card) :
    2 ^ m < squarefulPart A ^ 4 := by
  sorry

/-- Every nonnegative integer occurs infinitely often in OEIS A051521 (Wilson, 1999). -/
theorem infinite_solutions_ncard_eq (k : ℕ) :
    {c : ℕ | 0 < c ∧ (solutions c).ncard = k}.Infinite := by
  sorry

/-- Affirmative resolution of MathOverflow 467751 (Lingling Tong, 2024). -/
theorem mathoverflow_467751 : ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ (solutions c).ncard = k := by
  sorry

end Mathoverflow467751

end
