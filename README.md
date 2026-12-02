# Every Nonnegative Integer Is a Divisor-Quotient Multiplicity (MathOverflow 467751, OEIS A051521/A051522)

This repository contains a self-contained Lean 4 formalization (`Mathoverflow467751.lean`, 9,010 lines) and companion AMS LaTeX paper (`paper/mathoverflow_467751.tex`, `paper/mathoverflow_467751.pdf`, 22 pages) affirmatively resolving [MathOverflow question 467751](https://mathoverflow.net/questions/467751) (posed by Lingling Tong on March 26, 2024), establishing that every nonnegative integer appears infinitely often in David W. Wilson's 1999 divisor-quotient multiplicity sequence [OEIS A051521](https://oeis.org/A051521) and that the least-inverse sequence [OEIS A051522](https://oeis.org/A051522) is defined for all `k ≥ 0`.

## Main Results

For a positive integer `c`, define the divisor-quotient fiber

```lean
def solutions (c : ℕ) : Set ℕ := {n | 0 < n ∧ n = c * (Nat.divisors n).card}
```

and the squareful part `squarefulPart (n : ℕ) : ℕ`. We prove:

- `Mathoverflow467751.finite_solutions` (line 169, Proposition 2.1): `(solutions c).Finite` for every `c > 0`.
- `Mathoverflow467751.two_pow_lt_squarefulPart_pow_four` (line 756, Theorem 1.3): for all `m > 0` and odd `A, B`, `2 ^ (m + 1) * B * τ(A) = (2 ^ m + 1) * A * τ(B)` implies `2 ^ m < squarefulPart A ^ 4`.
- `Mathoverflow467751.infinite_solutions_ncard_eq` (line 8778, Theorem 1.1): for every `k : ℕ`, `{c : ℕ | 0 < c ∧ (solutions c).ncard = k}.Infinite`.
- `Mathoverflow467751.mathoverflow_467751` (line 8976, Corollary 1.2): `∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ (solutions c).ncard = k`.

Section 7 of the companion paper also exhibits concrete positive integers `c` achieving exact fiber sizes `8, 9, 10, 11`. All four theorems are proved over five selective `mathlib` imports with zero `sorry`, zero computational decision tactics (`decide` / `native_decide`), zero heartbeat overrides, and depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Repository Layout

- `Mathoverflow467751.lean` — single-module Lean 4 formalization (including a self-contained dyadic Selberg sieve in arithmetic progressions).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — pure-Mathlib challenge specification and `comparator` configuration across all four exported theorems.
- `paper/mathoverflow_467751.tex`, `paper/mathoverflow_467751.pdf` — self-contained 22-page `amsart` manuscript.
- `formalization.yaml` — Palomar schema v0.4 metadata and declaration alignment.

## Building and Verification

Requires `leanprover/lean4:v4.35.0-rc2` and `mathlib4` at `v4.35.0-rc2`:

```bash
lake exe cache get
lake build
```

## Authors and License

- Shubham Milind Phal
- Gemini (Google DeepMind)

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
