module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# MathOverflow 467751: Every nonnegative integer appears in OEIS A051521

We resolve MathOverflow question 467751 (asked by Lingling Tong on March 26, 2024) in the
affirmative and establish the totality of OEIS sequence A051522 (David W. Wilson, December 11,
1999): for every nonnegative integer `k`, there exist infinitely many positive integers `c` such
that the divisor-quotient equation `n = c * (Nat.divisors n).card` has exact positive-integer
solution count `k`.

## Proof outline

1. **Zero-solution family (`k = 0`).** For every prime `p ≥ 11`, elementary valuation bounds on
   `p` and `3` show that `solutions (9 * p) = ∅`.
2. **Universal Fermat-exponent squareful obstruction.** For every positive integer `m` and all
   odd positive integers `A` and `B`, the cross-multiplied ratio identity
   `2 ^ (m + 1) * B * τ(A) = (2 ^ m + 1) * A * τ(B)` forces `2 ^ m < squarefulPart(A) ^ 4`,
   obtained by comparing the exact `2`-adic jump `v_2(τ(B)) - v_2(τ(A)) = m + 1` with the
   prime-by-prime rational product of `p ^ e / (e + 1)`.
3. **Shifted-odd-squarefree primes with superincreasing weights.** Combining the pole lower bound
   for Dirichlet's residue-class `L`-series as `x → 1⁺` with a self-contained elementary Selberg
   `λ²` upper-bound sieve on dyadic intervals `(2 ^ r, 2 ^ (r + 1)]`, we inductively construct for
   `t = 20 * k` primes `q_0 < q_1 < ⋯ < q_{t - 1}` such that each `q_i - 1 = 2 ^ a_i * U_i` has
   odd squarefree `U_i` with all prime divisors exceeding `20000 * t`, pairwise coprime `U_i`
   coprime to `6 * ∏_j q_j`, reciprocal sum `∑_{ℓ ∣ U_i} 1 / ℓ ≤ 1 / (100 * t)`, and strictly
   superincreasing exponents `a_i > ∑_{j < i} (a_j + ω(U_j))`.
4. **Singleton shift clusters and Paley-Zygmund selection.** Setting `M = ∏_i q_i ^ (q_i - 2)`,
   we partition `solutions (2 ^ e * M)` into shift clusters `C_s` indexed by `s = v_2(n) - e`.
   Every squarefree `u` coprime to `6 * M * ∏_i U_i` creates a singleton cluster `|C_s| = 1` at
   `e = u - (a_j + ω(U_j) + ω(u)) - 1`. Over `e ∈ [X, 2 * X]` at the doubly exponential scale
   `X = 2 ^ (2 ^ N)`, a first- and second-moment argument paired with Markov bounds on the total
   solution count, squareful tails, square-divisor windows, and smooth odd parts yields exponents
   `e` with at least `k` singleton clusters such that every nonempty cluster `C_s` has a private
   large prime `z_s` of valuation `1` and bounded squareful part.
5. **Zero-parasite sequential cluster deletion.** Iteratively replacing `c` with
   `(z_s ^ (2 ^ m - 1) / 2 ^ m) * c` across all nonempty clusters except `k` chosen singletons
   eliminates each targeted cluster and leaves all remaining clusters in bijection without creating
   any parasitic solutions with `v_{z_s}(n) ≥ 2 ^ m`, yielding `c` arbitrarily large with
   `(solutions c).ncard = k`.
-/

@[expose] public section

namespace Mathoverflow467751

open Finset

/-! ### Public definitions -/

/-- The set of positive integers `n` satisfying `n = c * (Nat.divisors n).card` (whose cardinality
is the `c`-th term of OEIS A051521). -/
def solutions (c : ℕ) : Set ℕ := {n | 0 < n ∧ n = c * (Nat.divisors n).card}

/-- The squareful part of a natural number `n`, defined as the product of `p ^ v_p(n)` over all
prime factors `p` of `n` with `v_p(n) ≥ 2`. -/
def squarefulPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p

/-! ### Section 1: Divisor-count, valuation, and squareful-part preliminaries -/

private abbrev tau (n : ℕ) : ℕ := n.divisors.card

private lemma prime_five : Nat.Prime 5 := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm1 hm2 hd => ?_⟩
  interval_cases m <;> omega

private lemma not_prime_four : ¬ Nat.Prime 4 := fun h =>
  absurd (h.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩) (by omega)

private lemma factorization_le_one_of_sf {n p : ℕ} (hn : Squarefree n) :
    n.factorization p ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ n.factorization p := by omega
  have hp : p.Prime := by
    by_contra hnp; simp [Nat.factorization_eq_zero_of_not_prime n hnp] at h2
  have hd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne_zero).mpr h2
  rw [sq] at hd
  exact hp.not_isUnit (hn p hd)

private lemma dvd_of_fact_ne_zero {n p : ℕ} (h : n.factorization p ≠ 0) : p ∣ n := by
  have hm := Finsupp.mem_support_iff.mpr h
  rw [Nat.support_factorization] at hm
  exact Nat.dvd_of_mem_primeFactors hm

private lemma prod_le_prod_of_nonneg {ι R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {s : Finset ι} {f g : ι → R}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact le_trans (mul_le_mul_of_nonneg_right (hfg a (Finset.mem_insert_self a s)) hfs)
      (mul_le_mul_of_nonneg_left hih hga)

private lemma tau_pos {n : ℕ} (hn : 0 < n) : 0 < tau n :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

private lemma tau_le_self {n : ℕ} (hn : 0 < n) : tau n ≤ n := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
  calc tau n ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    _ = n := by simp

private lemma tau_le_two_mul_sqrt (n : ℕ) : tau n ≤ 2 * Nat.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tau]
  have hsplit : tau n =
      ({d ∈ n.divisors | d ≤ Nat.sqrt n}).card +
      ({d ∈ n.divisors | ¬ d ≤ Nat.sqrt n}).card :=
    (Finset.card_filter_add_card_filter_not (fun d => d ≤ Nat.sqrt n)).symm
  have h1 : ({d ∈ n.divisors | d ≤ Nat.sqrt n}).card ≤ Nat.sqrt n := by
    have hsub : {d ∈ n.divisors | d ≤ Nat.sqrt n} ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
    simpa using Finset.card_le_card hsub
  have h2 : ({d ∈ n.divisors | ¬ d ≤ Nat.sqrt n}).card ≤ Nat.sqrt n := by
    have hmap : ∀ d ∈ ({d ∈ n.divisors | ¬ d ≤ Nat.sqrt n}), n / d ∈ Finset.Icc 1 (Nat.sqrt n) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd.1
      have hgt : Nat.sqrt n < d := Nat.lt_of_not_le hd.2
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
        (Nat.pos_of_mem_divisors hd.1)
      have hqle : n / d ≤ Nat.sqrt n := by
        by_contra hlt
        have hqgt : Nat.sqrt n + 1 ≤ n / d := by omega
        have hdgt : Nat.sqrt n + 1 ≤ d := by omega
        have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ n := by
          calc (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ d * (n / d) := Nat.mul_le_mul hdgt hqgt
            _ = n := Nat.mul_div_cancel' hdvd
        exact absurd hmul (Nat.not_le.mpr (Nat.lt_succ_sqrt n))
      exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
    have hinj : Set.InjOn (fun d => n / d) ↑({d ∈ n.divisors | ¬ d ≤ Nat.sqrt n}) := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      have h1d := Nat.dvd_of_mem_divisors hd₁.1
      have h2d := Nat.dvd_of_mem_divisors hd₂.1
      have h1p := Nat.pos_of_mem_divisors hd₁.1
      have hq : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1d) h1p
      have heq' : n / d₁ = n / d₂ := heq
      have hm : d₁ * (n / d₁) = d₂ * (n / d₁) := by
        rw [Nat.mul_div_cancel' h1d, heq', Nat.mul_div_cancel' h2d]
      exact Nat.eq_of_mul_eq_mul_right hq hm
    have hcard := Finset.card_le_card_of_injOn (fun d => n / d) hmap hinj
    simpa using hcard
  omega

/-- For every positive integer `c`, the solution set `solutions c` is finite. -/
theorem finite_solutions (c : ℕ) (hc : 0 < c) : (solutions c).Finite := by
  have _ := hc.ne'
  refine (Set.finite_le_nat (4 * c ^ 2)).subset ?_
  intro n hn
  rcases hn with ⟨hnpos, heq⟩
  have h1 : n ≤ 2 * c * Nat.sqrt n := by
    calc n = c * tau n := heq
      _ ≤ c * (2 * Nat.sqrt n) := Nat.mul_le_mul_left c (tau_le_two_mul_sqrt n)
      _ = 2 * c * Nat.sqrt n := by ring
  have h2 : n * n ≤ 4 * c ^ 2 * n := by
    calc n * n ≤ (2 * c * Nat.sqrt n) * (2 * c * Nat.sqrt n) := Nat.mul_le_mul h1 h1
      _ = 4 * c ^ 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
      _ ≤ 4 * c ^ 2 * n := Nat.mul_le_mul_left _ (Nat.sqrt_le n)
  exact Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using h2) hnpos

private lemma tau_mul {a b : ℕ} (h : a.Coprime b) : tau (a * b) = tau a * tau b :=
  h.card_divisors_mul

private lemma tau_prime_pow {p k : ℕ} (hp : p.Prime) : tau (p ^ k) = k + 1 := by
  simp [tau, Nat.divisors_prime_pow hp]

private lemma tau_eq_prod {n : ℕ} (hn : n ≠ 0) :
    tau n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors hn

private lemma tau_squarefree {n : ℕ} (hn : Squarefree n) :
    tau n = 2 ^ n.primeFactors.card := by
  have hne : n ≠ 0 := hn.ne_zero
  rw [tau_eq_prod hne]
  have h1 : ∀ p ∈ n.primeFactors, n.factorization p + 1 = 2 := by
    intro p hp
    have hle : n.factorization p ≤ 1 := factorization_le_one_of_sf hn
    have hpos : 0 < n.factorization p :=
      Finsupp.mem_support_iff.mp (by simpa using hp) |> Nat.pos_of_ne_zero
    omega
  rw [Finset.prod_congr rfl h1, Finset.prod_const]

private def squarefreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with n.factorization p = 1, p

private lemma squarefulPart_pos (n : ℕ) : 0 < squarefulPart n := by
  unfold squarefulPart
  refine Finset.prod_pos ?_
  intro p hp
  exact Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma squarefreePart_pos (n : ℕ) : 0 < squarefreePart n := by
  unfold squarefreePart
  refine Finset.prod_pos ?_
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma eq_squarefulPart_mul_squarefreePart {n : ℕ} (hn : n ≠ 0) :
    n = squarefulPart n * squarefreePart n := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hsplit := (Finset.prod_filter_mul_prod_filter_not n.primeFactors
    (fun p => 2 ≤ n.factorization p) (fun p => p ^ n.factorization p)).symm
  rw [hfac] at hsplit
  refine hsplit.trans ?_
  congr 1
  unfold squarefreePart
  have hfilt : {p ∈ n.primeFactors | ¬ 2 ≤ n.factorization p} =
      {p ∈ n.primeFactors | n.factorization p = 1} := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hp
    have hpos : 1 ≤ n.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) hn).mp
        (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [hfilt]
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [(Finset.mem_filter.mp hp).2, pow_one]

private lemma coprime_squarefulPart_squarefreePart (n : ℕ) :
    (squarefulPart n).Coprime (squarefreePart n) := by
  unfold squarefulPart squarefreePart
  refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
  refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  rw [Finset.mem_filter] at hp hq
  have hpp := Nat.prime_of_mem_primeFactors hp.1
  have hqp := Nat.prime_of_mem_primeFactors hq.1
  have hne : p ≠ q := by
    intro h
    subst h
    omega
  exact ((Nat.coprime_primes hpp hqp).mpr hne).pow_left _

private lemma squarefree_squarefreePart (n : ℕ) : Squarefree (squarefreePart n) := by
  unfold squarefreePart
  have h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hpp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hcop : p.Coprime (∏ q ∈ s, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hq))).mpr
            (fun heq => hps (heq ▸ hq))
      exact (Nat.squarefree_mul hcop).mpr
        ⟨hpp.squarefree, ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))⟩
  exact h _ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)

private lemma squarefulPart_dvd (n : ℕ) : squarefulPart n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact ⟨squarefreePart n, eq_squarefulPart_mul_squarefreePart hn⟩

private lemma squarefulPart_mul {a b : ℕ} (h : a.Coprime b) :
    squarefulPart (a * b) = squarefulPart a * squarefulPart b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.coprime_zero_left _ |>.mp h, squarefulPart]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [Nat.coprime_zero_right _ |>.mp h, squarefulPart]
  unfold squarefulPart
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    h.primeFactors_mul
  have hdisj : Disjoint a.primeFactors b.primeFactors := h.disjoint_primeFactors
  have hfa : ∀ p ∈ a.primeFactors, (a * b).factorization p = a.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hnb : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have h0 : b.factorization p = 0 := by
      by_contra hne
      exact hnb (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, dvd_of_fact_ne_zero hne, hb⟩)
    omega
  have hfb : ∀ p ∈ b.primeFactors, (a * b).factorization p = b.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hna : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have h0 : a.factorization p = 0 := by
      by_contra hne
      exact hna (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, dvd_of_fact_ne_zero hne, ha⟩)
    omega
  rw [hpf, Finset.filter_union,
    Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
  congr 1
  · refine Finset.prod_congr ?_ (fun p hp => by rw [hfa p (Finset.mem_filter.mp hp).1])
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hp
    rw [hfa p hp]
  · refine Finset.prod_congr ?_ (fun p hp => by rw [hfb p (Finset.mem_filter.mp hp).1])
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hp
    rw [hfb p hp]

private lemma squarefulPart_eq_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    squarefulPart n = 1 := by
  unfold squarefulPart
  refine Finset.prod_eq_one fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hle : n.factorization p ≤ 1 := factorization_le_one_of_sf hn
  omega

private lemma squarefulPart_le_self {n : ℕ} (hn : 0 < n) : squarefulPart n ≤ n :=
  Nat.le_of_dvd hn (squarefulPart_dvd n)

private def isSquareful (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p

private lemma isSquareful_squarefulPart (n : ℕ) : isSquareful (squarefulPart n) := by
  refine ⟨(squarefulPart_pos n).ne', fun p hp => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [squarefulPart] at hp
  have hdecomp := eq_squarefulPart_mul_squarefreePart hn
  have hcop := coprime_squarefulPart_squarefreePart n
  have h1 := (squarefulPart_pos n).ne'
  have h2 := (squarefreePart_pos n).ne'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hndvd : ¬ p ∣ squarefreePart n := fun hd =>
    hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
  have hf0 : (squarefreePart n).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  have hfn : n.factorization p = (squarefulPart n).factorization p := by
    conv_lhs => rw [hdecomp]
    rw [Nat.factorization_mul h1 h2, Finsupp.add_apply, hf0, add_zero]
  have hdvd_prod : p ∣ ∏ q ∈ n.primeFactors with 2 ≤ n.factorization q, q ^ n.factorization q :=
    Nat.dvd_of_mem_primeFactors hp
  rw [Prime.dvd_finsetProd_iff hpp.prime] at hdvd_prod
  rcases hdvd_prod with ⟨q, hq, hpq⟩
  rw [Finset.mem_filter] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
  subst heq
  omega

private def extractFactor (n p : ℕ) : ℕ := n / p ^ n.factorization p

private lemma eq_pow_mul_extractFactor {n p : ℕ} (_hn : n ≠ 0) :
    n = p ^ n.factorization p * extractFactor n p :=
  (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm

private lemma coprime_extractFactor {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p.Coprime (extractFactor n p) :=
  (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hp hn)

private lemma extractFactor_pos {n p : ℕ} (hn : 0 < n) : 0 < extractFactor n p := by
  have h := eq_pow_mul_extractFactor (p := p) hn.ne'
  by_contra h0
  have hz : extractFactor n p = 0 := by omega
  rw [hz, mul_zero] at h
  omega

/-! ### Section 2: Zero-solution family (`k = 0`) -/

private lemma three_mul_three_pow_ge (b : ℕ) : b + 3 ≤ 3 * 3 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    calc b + 1 + 3 ≤ 3 * (b + 3) := by omega
      _ ≤ 3 * (3 * 3 ^ b) := Nat.mul_le_mul_left 3 ih
      _ = 3 * 3 ^ (b + 1) := by ring

private lemma eleven_pow_gt_three_mul {a : ℕ} (ha : 1 ≤ a) : 3 * (a + 2) < 11 ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc 3 * (1 + (d + 1) + 2) ≤ 11 * (3 * (1 + d + 2)) := by omega
      _ < 11 * 11 ^ (1 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 11 ^ (1 + (d + 1)) := by ring

private lemma three_pow_gt_two_mul {b : ℕ} (hb : 3 ≤ b) : 2 * (b + 3) < 3 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc 2 * (3 + (d + 1) + 3) ≤ 3 * (2 * (3 + d + 3)) := by omega
      _ < 3 * 3 ^ (3 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 3 ^ (3 + (d + 1)) := by ring

private lemma three_mul_two_pow_gt {k : ℕ} (hk : 1 ≤ k) : k + 4 < 3 * 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => norm_num
  | succ d ih =>
    calc 1 + (d + 1) + 4 ≤ 2 * (1 + d + 4) := by omega
      _ < 2 * (3 * 2 ^ (1 + d)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 3 * 2 ^ (1 + (d + 1)) := by ring

private lemma three_mul_two_pow_ge (k : ℕ) : k + 2 ≤ 3 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    calc k + 1 + 2 ≤ 2 * (k + 2) := by omega
      _ ≤ 2 * (3 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
      _ = 3 * 2 ^ (k + 1) := by ring

private lemma three_mul_five_pow_gt (k : ℕ) : k + 2 < 3 * 5 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    calc k + 1 + 2 ≤ 5 * (k + 2) := by omega
      _ < 5 * (3 * 5 ^ k) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 3 * 5 ^ (k + 1) := by ring

private lemma solutions_nine_mul_prime_empty {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    solutions (9 * p) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
  rcases hn with ⟨hnpos, heq⟩
  set m := tau n
  have hmpos : 0 < m := tau_pos hnpos
  set a := m.factorization p
  set u := extractFactor m p
  have hupos : 0 < u := extractFactor_pos hmpos
  have hcpu : p.Coprime u := coprime_extractFactor hp hmpos.ne'
  have hmu : m = p ^ a * u := eq_pow_mul_extractFactor hmpos.ne'
  set b := u.factorization 3
  set y := extractFactor u 3
  have hypos : 0 < y := extractFactor_pos hupos
  have hc3y : (3 : ℕ).Coprime y := coprime_extractFactor Nat.prime_three hupos.ne'
  have huy : u = 3 ^ b * y := eq_pow_mul_extractFactor hupos.ne'
  have hcpy : p.Coprime y := hcpu.coprime_dvd_right ⟨3 ^ b, by rw [huy, mul_comm]⟩
  have hcp3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have hn_eq : n = p ^ (a + 1) * (3 ^ (b + 2) * y) := by
    calc n = 9 * p * m := heq
      _ = 9 * p * (p ^ a * (3 ^ b * y)) := by rw [hmu, huy]
      _ = p ^ (a + 1) * (3 ^ (b + 2) * y) := by ring
  have htau_n : m = (a + 2) * (b + 3) * tau y := by
    have hcop1 : (p ^ (a + 1)).Coprime (3 ^ (b + 2) * y) :=
      (hcp3.pow_right (b + 2)).mul_right hcpy |>.pow_left (a + 1)
    have hcop2 : (3 ^ (b + 2)).Coprime y := hc3y.pow_left (b + 2)
    calc m = tau n := rfl
      _ = tau (p ^ (a + 1) * (3 ^ (b + 2) * y)) := by rw [hn_eq]
      _ = tau (p ^ (a + 1)) * (tau (3 ^ (b + 2)) * tau y) := by
          rw [tau_mul hcop1, tau_mul hcop2]
      _ = (a + 2) * (b + 3) * tau y := by
          rw [tau_prime_pow hp, tau_prime_pow Nat.prime_three]; ring
  have hmain : p ^ a * 3 ^ b * y = (a + 2) * (b + 3) * tau y := by
    calc p ^ a * 3 ^ b * y = p ^ a * (3 ^ b * y) := by ring
      _ = m := by rw [← huy, ← hmu]
      _ = (a + 2) * (b + 3) * tau y := htau_n
  have hineq : p ^ a * 3 ^ b ≤ (a + 2) * (b + 3) := by
    have h1 : p ^ a * 3 ^ b * y ≤ (a + 2) * (b + 3) * y := by
      rw [hmain]
      exact Nat.mul_le_mul_left _ (tau_le_self hypos)
    exact Nat.le_of_mul_le_mul_right h1 hypos
  have ha0 : a = 0 := by
    by_contra hane
    have ha1 : 1 ≤ a := by omega
    have hpa : 3 * (a + 2) < p ^ a :=
      lt_of_lt_of_le (eleven_pow_gt_three_mul ha1) (Nat.pow_le_pow_left hp11 a)
    have h3b : b + 3 ≤ 3 * 3 ^ b := three_mul_three_pow_ge b
    have hmul : 3 * (a + 2) * (b + 3) < p ^ a * (3 * 3 ^ b) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ h3b)
        (Nat.mul_lt_mul_of_pos_right hpa (by positivity))
    have hmul' : (a + 2) * (b + 3) < p ^ a * 3 ^ b := by linarith
    omega
  rw [ha0] at hmain hineq
  simp only [pow_zero, one_mul, zero_add] at hmain hineq
  have hb2 : b ≤ 2 := by
    by_contra hbgt
    have := three_pow_gt_two_mul (show 3 ≤ b by omega)
    omega
  have h3ny : ¬ 3 ∣ y := (Nat.prime_three.coprime_iff_not_dvd).mp hc3y
  interval_cases b
  · -- b = 0: y = 6 * tau y contradicts 3 ∤ y
    exact h3ny ⟨2 * tau y, by linarith⟩
  · -- b = 1: 3 * y = 8 * tau y
    have hy_eq : 3 * y = 8 * tau y := by linarith
    set c := y.factorization 2
    set z := extractFactor y 2
    have hzpos : 0 < z := extractFactor_pos hypos
    have hc2z : (2 : ℕ).Coprime z := coprime_extractFactor Nat.prime_two hypos.ne'
    have hyz : y = 2 ^ c * z := eq_pow_mul_extractFactor hypos.ne'
    have h8y : 2 ^ 3 ∣ y := by
      have h8 : (2 ^ 3 : ℕ).Coprime 3 := by norm_num
      exact h8.dvd_of_dvd_mul_left ⟨tau y, by linarith⟩
    have hc3 : 3 ≤ c :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hypos.ne').mp h8y
    have hty : tau y = (c + 1) * tau z := by
      rw [hyz, tau_mul (hc2z.pow_left c), tau_prime_pow Nat.prime_two]
    obtain ⟨k, hck⟩ := Nat.exists_eq_add_of_le hc3
    rw [hck] at hyz hty
    have hzk : 3 * 2 ^ k * z = (k + 4) * tau z := by
      have : 8 * (3 * 2 ^ k * z) = 8 * ((k + 4) * tau z) := by
        calc 8 * (3 * 2 ^ k * z) = 3 * (2 ^ (3 + k) * z) := by ring
          _ = 3 * y := by rw [← hyz]
          _ = 8 * tau y := hy_eq
          _ = 8 * ((k + 4) * tau z) := by rw [hty]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : 3 * 2 ^ k * z ≤ (k + 4) * z := by
        rw [hzk]; exact Nat.mul_le_mul_left _ (tau_le_self hzpos)
      have h2 : 3 * 2 ^ k ≤ k + 4 := Nat.le_of_mul_le_mul_right h1 hzpos
      have h3 := three_mul_two_pow_gt (show 1 ≤ k by omega)
      omega
    rw [hk0] at hzk
    have h2z : 2 ∣ z := by
      have : 2 ∣ 3 * z := ⟨2 * tau z, by linarith⟩
      exact (show (2 : ℕ).Coprime 3 by norm_num).dvd_of_dvd_mul_left this
    exact ((Nat.prime_two.coprime_iff_not_dvd).mp hc2z) h2z
  · -- b = 2: 9 * y = 10 * tau y
    have hy_eq : 9 * y = 10 * tau y := by linarith
    set c := y.factorization 2
    set u₂ := extractFactor y 2
    have hu₂pos : 0 < u₂ := extractFactor_pos hypos
    have hc2u : (2 : ℕ).Coprime u₂ := coprime_extractFactor Nat.prime_two hypos.ne'
    have hyu : y = 2 ^ c * u₂ := eq_pow_mul_extractFactor hypos.ne'
    set d := u₂.factorization 5
    set z := extractFactor u₂ 5
    have hzpos : 0 < z := extractFactor_pos hu₂pos
    have hc5z : (5 : ℕ).Coprime z := coprime_extractFactor prime_five hu₂pos.ne'
    have huz : u₂ = 5 ^ d * z := eq_pow_mul_extractFactor hu₂pos.ne'
    have h2y : 2 ∣ y :=
      (show (2 : ℕ).Coprime 9 by norm_num).dvd_of_dvd_mul_left ⟨5 * tau y, by linarith⟩
    have hc1 : 1 ≤ c :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hypos.ne').mp h2y
    have h5y : 5 ∣ y :=
      (show (5 : ℕ).Coprime 9 by norm_num).dvd_of_dvd_mul_left ⟨2 * tau y, by linarith⟩
    have h5u : 5 ∣ u₂ := by
      rw [hyu] at h5y
      exact ((show (5 : ℕ).Coprime 2 by norm_num).pow_right c).dvd_of_dvd_mul_left h5y
    have hd1 : 1 ≤ d :=
      (Nat.Prime.dvd_iff_one_le_factorization prime_five hu₂pos.ne').mp h5u
    have hty : tau y = (c + 1) * (d + 1) * tau z := by
      rw [hyu, tau_mul (hc2u.pow_left c), huz, tau_mul (hc5z.pow_left d),
        tau_prime_pow Nat.prime_two, tau_prime_pow prime_five]
      ring
    obtain ⟨k₁, hck₁⟩ := Nat.exists_eq_add_of_le hc1
    obtain ⟨k₂, hdk₂⟩ := Nat.exists_eq_add_of_le hd1
    rw [hck₁] at hyu hty; rw [hdk₂] at huz hty
    have hzk : 9 * 2 ^ k₁ * 5 ^ k₂ * z = (k₁ + 2) * (k₂ + 2) * tau z := by
      have : 10 * (9 * 2 ^ k₁ * 5 ^ k₂ * z) = 10 * ((k₁ + 2) * (k₂ + 2) * tau z) := by
        calc 10 * (9 * 2 ^ k₁ * 5 ^ k₂ * z) = 9 * (2 ^ (1 + k₁) * (5 ^ (1 + k₂) * z)) := by ring
          _ = 9 * y := by rw [← huz, ← hyu]
          _ = 10 * tau y := hy_eq
          _ = 10 * ((k₁ + 2) * (k₂ + 2) * tau z) := by rw [hty]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hle : 9 * 2 ^ k₁ * 5 ^ k₂ ≤ (k₁ + 2) * (k₂ + 2) := by
      have h1 : 9 * 2 ^ k₁ * 5 ^ k₂ * z ≤ (k₁ + 2) * (k₂ + 2) * z := by
        rw [hzk]; exact Nat.mul_le_mul_left _ (tau_le_self hzpos)
      exact Nat.le_of_mul_le_mul_right h1 hzpos
    have hgt : (k₁ + 2) * (k₂ + 2) < (3 * 2 ^ k₁) * (3 * 5 ^ k₂) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (three_mul_two_pow_ge k₁))
        (Nat.mul_lt_mul_of_pos_left (three_mul_five_pow_gt k₂) (by positivity))
    linarith

private lemma infinite_solutions_ncard_zero :
    {c : ℕ | 0 < c ∧ (solutions c).ncard = 0}.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr fun N => ?_
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (max 11 (N + 1))
  have hp11 : 11 ≤ p := le_trans (le_max_left _ _) hpge
  have hpN : N < p := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_right _ _) hpge)
  refine ⟨9 * p, ⟨by omega, ?_⟩, by omega⟩
  rw [solutions_nine_mul_prime_empty hpp hp11, Set.ncard_empty]

/-! ### Section 3: Universal Fermat-exponent squareful obstruction -/

private lemma five_pow_ge_succ_sq {d : ℕ} (hd : 1 ≤ d) : (d + 1) ^ 2 ≤ 5 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc (1 + (k + 1) + 1) ^ 2 ≤ 5 * (1 + k + 1) ^ 2 := by ring_nf; omega
      _ ≤ 5 * 5 ^ (1 + k) := Nat.mul_le_mul_left 5 ih
      _ = 5 ^ (1 + (k + 1)) := by ring

private lemma two_mul_five_pow_ge_add_two_sq {d : ℕ} (hd : 1 ≤ d) : (d + 2) ^ 2 ≤ 2 * 5 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc (1 + (k + 1) + 2) ^ 2 ≤ 5 * (1 + k + 2) ^ 2 := by ring_nf; omega
      _ ≤ 5 * (2 * 5 ^ (1 + k)) := Nat.mul_le_mul_left 5 ih
      _ = 2 * 5 ^ (1 + (k + 1)) := by ring

private lemma three_mul_three_pow_ge_two_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    2 * (d + 1) ^ 2 ≤ 3 * 3 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · calc 2 * (1 + (k + 1) + 1) ^ 2 ≤ 3 * (2 * (1 + k + 1) ^ 2) := by ring_nf; nlinarith
        _ ≤ 3 * (3 * 3 ^ (1 + k)) := Nat.mul_le_mul_left 3 ih
        _ = 3 * 3 ^ (1 + (k + 1)) := by ring

private lemma three_mul_three_pow_ge_add_two_sq {d : ℕ} (hd : 1 ≤ d) :
    (d + 2) ^ 2 ≤ 3 * 3 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc (1 + (k + 1) + 2) ^ 2 ≤ 3 * (1 + k + 2) ^ 2 := by ring_nf; omega
      _ ≤ 3 * (3 * 3 ^ (1 + k)) := Nat.mul_le_mul_left 3 ih
      _ = 3 * 3 ^ (1 + (k + 1)) := by ring

private lemma succ_le_three_pow (a : ℕ) : a + 1 ≤ 3 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    calc a + 1 + 1 ≤ 3 * (a + 1) := by omega
      _ ≤ 3 * 3 ^ a := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (a + 1) := by ring

private lemma two_pow_val_two_le {n : ℕ} (hn : 0 < n) : 2 ^ n.factorization 2 ≤ n :=
  Nat.le_of_dvd hn (Nat.ordProj_dvd n 2)

private lemma pointwise_ratio_bound {p a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hab : a < b) :
    ((b + 1 : ℕ) : ℚ) ≤
      (if p = 3 then (3 / 2 : ℚ) else 1) *
      (if 2 ≤ a then ((a + 1 : ℕ) : ℚ) else 1) *
      (((p : ℚ) ^ b / (b + 1 : ℕ)) / ((p : ℚ) ^ a / (a + 1 : ℕ))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have hd : 1 ≤ d + 1 := by omega
  set k := d + 1
  have hab_eq : a + 1 + d = a + k := by omega
  rw [hab_eq]
  have hpq : (0 : ℚ) < p := by positivity
  have haq : (0 : ℚ) < (a + 1 : ℕ) := by positivity
  have hbq : (0 : ℚ) < (a + k + 1 : ℕ) := by positivity
  have hsimp : ((p : ℚ) ^ (a + k) / (a + k + 1 : ℕ)) / ((p : ℚ) ^ a / (a + 1 : ℕ)) =
      (p : ℚ) ^ k * (a + 1 : ℕ) / (a + k + 1 : ℕ) := by
    rw [pow_add]
    field_simp
  rw [hsimp]
  rcases eq_or_ne p 3 with rfl | hpne
  · simp only [↓reduceIte]
    rcases a with _ | _ | a'
    · simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, zero_add, Nat.cast_one, mul_one]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℚ) < ((k + 1 : ℕ) : ℚ))]
      have hnat : 2 * (k + 1) ^ 2 ≤ 3 * 3 ^ k := three_mul_three_pow_ge_two_mul_sq hd
      have hq : (2 : ℚ) * ((k + 1 : ℕ) : ℚ) ^ 2 ≤ 3 * (3 : ℚ) ^ k := by exact_mod_cast hnat
      linarith
    · simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, mul_one]
      rw [← mul_div_assoc, le_div_iff₀ hbq]
      have hnat : (k + 2) ^ 2 ≤ 3 * 3 ^ k := three_mul_three_pow_ge_add_two_sq hd
      have hq : ((1 + k + 1 : ℕ) : ℚ) ^ 2 ≤ 3 * (3 : ℚ) ^ k := by
        have : 1 + k + 1 = k + 2 := by omega
        rw [this]; exact_mod_cast hnat
      have hc2 : ((1 + 1 : ℕ) : ℚ) = 2 := by norm_num
      rw [hc2]
      linarith
    · simp only [show 2 ≤ a' + 2 by omega, ↓reduceIte]
      rw [← mul_div_assoc, le_div_iff₀ hbq]
      have hnat : 2 * (k + 1) ^ 2 ≤ 3 * 3 ^ k := three_mul_three_pow_ge_two_mul_sq hd
      have hmul : 2 * (a' + 2 + k + 1) ^ 2 ≤ 2 * ((a' + 2 + 1) * (k + 1)) ^ 2 := by
        have : a' + 2 + k + 1 ≤ (a' + 2 + 1) * (k + 1) := by nlinarith
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left this 2)
      have hmul2 : 2 * ((a' + 2 + 1) * (k + 1)) ^ 2 ≤ 3 * 3 ^ k * (a' + 2 + 1) ^ 2 := by
        calc 2 * ((a' + 2 + 1) * (k + 1)) ^ 2
            = (2 * (k + 1) ^ 2) * (a' + 2 + 1) ^ 2 := by ring
          _ ≤ (3 * 3 ^ k) * (a' + 2 + 1) ^ 2 := Nat.mul_le_mul_right _ hnat
      have hq : (2 : ℚ) * ((a' + 2 + k + 1 : ℕ) : ℚ) ^ 2 ≤
          3 * (3 : ℚ) ^ k * ((a' + 2 + 1 : ℕ) : ℚ) ^ 2 := by
        exact_mod_cast le_trans hmul hmul2
      linarith
  · have hp5 : 5 ≤ p := by
      by_contra hlt
      have hp4 : p = 4 := by omega
      exact absurd (hp.eq_one_or_self_of_dvd 2 ⟨2, by omega⟩) (by omega)
    simp only [hpne, ↓reduceIte, one_mul]
    rcases a with _ | _ | a'
    · simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, zero_add, Nat.cast_one, one_mul, mul_one]
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((k + 1 : ℕ) : ℚ))]
      have hnat : (k + 1) ^ 2 ≤ p ^ k :=
        le_trans (five_pow_ge_succ_sq hd) (Nat.pow_le_pow_left hp5 k)
      have hq : ((k + 1 : ℕ) : ℚ) ^ 2 ≤ (p : ℚ) ^ k := by exact_mod_cast hnat
      linarith
    · simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, one_mul]
      rw [le_div_iff₀ hbq]
      have hnat : (k + 2) ^ 2 ≤ 2 * p ^ k :=
        le_trans (two_mul_five_pow_ge_add_two_sq hd)
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp5 k))
      have hq : ((1 + k + 1 : ℕ) : ℚ) ^ 2 ≤ 2 * (p : ℚ) ^ k := by
        have : 1 + k + 1 = k + 2 := by omega
        rw [this]; exact_mod_cast hnat
      have hc2 : ((1 + 1 : ℕ) : ℚ) = 2 := by norm_num
      rw [hc2]
      linarith
    · simp only [show 2 ≤ a' + 2 by omega, ↓reduceIte]
      rw [← mul_div_assoc, le_div_iff₀ hbq]
      have hnat : (k + 1) ^ 2 ≤ p ^ k :=
        le_trans (five_pow_ge_succ_sq hd) (Nat.pow_le_pow_left hp5 k)
      have hcomb : (a' + 2 + k + 1) ^ 2 ≤ p ^ k * (a' + 2 + 1) ^ 2 := by
        calc (a' + 2 + k + 1) ^ 2 ≤ ((a' + 2 + 1) * (k + 1)) ^ 2 :=
            Nat.pow_le_pow_left (by nlinarith) 2
          _ = (k + 1) ^ 2 * (a' + 2 + 1) ^ 2 := by ring
          _ ≤ p ^ k * (a' + 2 + 1) ^ 2 := Nat.mul_le_mul_right _ hnat
      have hq : ((a' + 2 + k + 1 : ℕ) : ℚ) ^ 2 ≤
          (p : ℚ) ^ k * ((a' + 2 + 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast hcomb
      linarith

private lemma prod_factorization_superset {n : ℕ} (hn : n ≠ 0) {F : Finset ℕ}
    (hF : n.primeFactors ⊆ F) :
    (∏ p ∈ F, p ^ n.factorization p = n) ∧
    (∏ p ∈ F, (n.factorization p + 1) = tau n) := by
  constructor
  · rw [← Finset.prod_subset hF (fun p _ hp => ?_)]
    · exact Nat.prod_factorization_pow_eq_self hn
    · have h0 : n.factorization p = 0 := by
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact hp hmem
      simp [h0]
  · rw [← Finset.prod_subset hF (fun p _ hp => ?_)]
    · exact (tau_eq_prod hn).symm
    · have h0 : n.factorization p = 0 := by
        by_contra hne
        have hm := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hm
        exact hp hm
      simp [h0]

/-- **Universal Fermat-exponent squareful obstruction.** For every positive integer `m` and all
odd integers `A` and `B`, if `2 ^ (m + 1) * B * τ(A) = (2 ^ m + 1) * A * τ(B)`, then
`2 ^ m < squarefulPart A ^ 4`. In particular, no such pair exists when `A` is squarefree. -/
theorem two_pow_lt_squarefulPart_pow_four (m A B : ℕ) (hm : 0 < m) (hA : Odd A) (hB : Odd B)
    (h : 2 ^ (m + 1) * B * (Nat.divisors A).card = (2 ^ m + 1) * A * (Nat.divisors B).card) :
    2 ^ m < squarefulPart A ^ 4 := by
  have hApos : 0 < A := hA.pos
  have hBpos : 0 < B := hB.pos
  set F := A.primeFactors ∪ B.primeFactors
  have hFprime : ∀ p ∈ F, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hpp : p.Prime := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Nat.prime_of_mem_primeFactors h1
      · exact Nat.prime_of_mem_primeFactors h2
    refine ⟨hpp, ?_⟩
    have hne2 : p ≠ 2 := by
      intro heq
      subst heq
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Nat.not_even_iff_odd.mpr hA) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h1))
      · exact (Nat.not_even_iff_odd.mpr hB) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h2))
    have := hpp.two_le
    omega
  set a : ℕ → ℕ := fun p => A.factorization p
  set b : ℕ → ℕ := fun p => B.factorization p
  set g : ℕ → ℕ → ℚ := fun p e => (p : ℚ) ^ e / (e + 1 : ℕ)
  have hgpos : ∀ p ∈ F, ∀ e : ℕ, 0 < g p e := fun p hp _ => by
    have := (hFprime p hp).1.pos
    positivity
  have ⟨hAp, hAt⟩ := prod_factorization_superset hApos.ne' Finset.subset_union_left (F := F)
  have ⟨hBp, hBt⟩ := prod_factorization_superset hBpos.ne' Finset.subset_union_right (F := F)
  set S := squarefulPart A
  have hS_eq : S = ∏ p ∈ F with 2 ≤ a p, p ^ a p := by
    unfold S squarefulPart
    refine Finset.prod_subset (Finset.filter_subset_filter _ Finset.subset_union_left) ?_
    intro p hp hnp
    rw [Finset.mem_filter] at hp hnp
    exfalso
    apply hnp
    refine ⟨?_, hp.2⟩
    have hne : A.factorization p ≠ 0 := by change a p ≠ 0; omega
    have hm' := Finsupp.mem_support_iff.mpr hne
    rwa [Nat.support_factorization] at hm'
  set T := ∏ p ∈ F with 2 ≤ a p, (a p + 1)
  have hT_le_S : T ≤ S := by
    rw [hS_eq]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp3 : 3 ≤ p := (hFprime p (Finset.mem_filter.mp hp).1).2
    exact le_trans (succ_le_three_pow (a p)) (Nat.pow_le_pow_left hp3 (a p))
  -- Exact rational ratio identity over F
  have hprod_g : ∏ p ∈ F, (g p (b p) / g p (a p)) =
      ((2 ^ m + 1 : ℕ) : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) := by
    have hBg : ∏ p ∈ F, g p (b p) = (B : ℚ) / (tau B : ℚ) := by
      simp only [g, b, Finset.prod_div_distrib]
      congr 1
      · conv_rhs => rw [← hBp]
        push_cast; rfl
      · rw [← hBt]; push_cast; rfl
    have hAg : ∏ p ∈ F, g p (a p) = (A : ℚ) / (tau A : ℚ) := by
      simp only [g, a, Finset.prod_div_distrib]
      congr 1
      · conv_rhs => rw [← hAp]
        push_cast; rfl
      · rw [← hAt]; push_cast; rfl
    rw [Finset.prod_div_distrib, hBg, hAg]
    have htA : (0 : ℚ) < tau A := by exact_mod_cast tau_pos hApos
    have htB : (0 : ℚ) < tau B := by exact_mod_cast tau_pos hBpos
    have hAq : (0 : ℚ) < A := by exact_mod_cast hApos
    have h2q : (0 : ℚ) < ((2 ^ (m + 1) : ℕ) : ℚ) := by positivity
    have hq : ((2 ^ (m + 1) : ℕ) : ℚ) * B * tau A = ((2 ^ m + 1 : ℕ) : ℚ) * A * tau B := by
      exact_mod_cast h
    field_simp
    linarith
  have hratio_lt_one : ((2 ^ m + 1 : ℕ) : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) < 1 := by
    rw [div_lt_one (by positivity)]
    have hlt : 2 ^ m + 1 < 2 ^ (m + 1) := by
      have : 2 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hm)
      rw [pow_succ]
      omega
    exact_mod_cast hlt
  -- Bound the product over a p < b p by S * Q
  set Fpos := {p ∈ F | a p < b p}
  set Fneg := {p ∈ F | b p < a p}
  set Q := ∏ p ∈ F with a p = 1 ∧ b p = 0, p
  have hpos_lt : ∏ p ∈ Fpos, (g p (b p) / g p (a p)) <
      ∏ p ∈ Fneg, (g p (a p) / g p (b p)) := by
    have hsplit1 := (Finset.prod_filter_mul_prod_filter_not F (fun p => a p < b p)
      (fun p => g p (b p) / g p (a p))).symm
    have hrest : ∏ p ∈ F with ¬ a p < b p, (g p (b p) / g p (a p)) =
        ∏ p ∈ Fneg, (g p (b p) / g p (a p)) := by
      refine (Finset.prod_subset ?_ ?_).symm
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, by omega⟩
      · intro p hp hnp
        simp only [Fneg, Finset.mem_filter] at hp hnp
        have h1 : ¬ a p < b p := hp.2
        have h2 : ¬ b p < a p := fun h => hnp ⟨hp.1, h⟩
        have heq : a p = b p := by omega
        rw [heq, div_self (hgpos p hp.1 (b p)).ne']
    rw [hrest] at hsplit1
    have hinv : ∏ p ∈ Fneg, (g p (b p) / g p (a p)) =
        (∏ p ∈ Fneg, (g p (a p) / g p (b p)))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [inv_div]
    have hlt1 : (∏ p ∈ Fpos, (g p (b p) / g p (a p))) *
        (∏ p ∈ Fneg, (g p (a p) / g p (b p)))⁻¹ < 1 := by
      rw [← hinv]; change (∏ p ∈ F with a p < b p, _) * _ < 1
      rw [← hsplit1, hprod_g]; exact hratio_lt_one
    have hneg_pos : 0 < ∏ p ∈ Fneg, (g p (a p) / g p (b p)) :=
      Finset.prod_pos fun p hp =>
        div_pos (hgpos p (Finset.mem_filter.mp hp).1 _) (hgpos p (Finset.mem_filter.mp hp).1 _)
    have := mul_lt_mul_of_pos_right hlt1 hneg_pos
    rwa [inv_mul_cancel_right₀ hneg_pos.ne', one_mul] at this
  have hneg_le : ∏ p ∈ Fneg, (g p (a p) / g p (b p)) ≤ (S : ℚ) * (Q : ℚ) := by
    have hsp := (Finset.prod_filter_mul_prod_filter_not Fneg (fun p => 2 ≤ a p)
      (fun p => g p (a p) / g p (b p))).symm
    rw [hsp]
    have h1 : ∏ p ∈ Fneg with 2 ≤ a p, (g p (a p) / g p (b p)) ≤ (S : ℚ) := by
      calc ∏ p ∈ Fneg with 2 ≤ a p, (g p (a p) / g p (b p))
          ≤ ∏ p ∈ Fneg with 2 ≤ a p, ((p : ℚ) ^ a p) := by
            refine prod_le_prod_of_nonneg (fun p hp => ?_) (fun p hp => ?_)
            · have hpF := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
              exact (div_pos (hgpos p hpF _) (hgpos p hpF _)).le
            · have hp1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
              have hpp := (hFprime p hp1.1).1
              have hlt : b p < a p := hp1.2
              simp only [g]
              have hsimp : ((p : ℚ) ^ a p / (a p + 1 : ℕ)) / ((p : ℚ) ^ b p / (b p + 1 : ℕ)) =
                  ((p : ℚ) ^ a p / (p : ℚ) ^ b p) * (((b p + 1 : ℕ) : ℚ) / (a p + 1 : ℕ)) := by
                field_simp
              rw [hsimp]
              have hpb : (1 : ℚ) ≤ (p : ℚ) ^ b p :=
                one_le_pow₀ (by exact_mod_cast hpp.one_lt.le)
              have hba : ((b p + 1 : ℕ) : ℚ) / (a p + 1 : ℕ) ≤ 1 :=
                div_le_one_of_le₀ (by exact_mod_cast (show b p + 1 ≤ a p + 1 by omega))
                  (by positivity)
              calc ((p : ℚ) ^ a p / (p : ℚ) ^ b p) * (((b p + 1 : ℕ) : ℚ) / (a p + 1 : ℕ))
                  ≤ (p : ℚ) ^ a p * 1 :=
                    mul_le_mul (div_le_self (by positivity) hpb) hba (by positivity) (by positivity)
                _ = (p : ℚ) ^ a p := mul_one _
        _ ≤ ∏ p ∈ F with 2 ≤ a p, ((p : ℚ) ^ a p) := by
            have hnat : ∏ p ∈ Fneg with 2 ≤ a p, p ^ a p ≤ ∏ p ∈ F with 2 ≤ a p, p ^ a p :=
              Finset.prod_le_prod_of_subset_of_one_le'
                (fun p hp => by simp only [Fneg, Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩)
                (fun p hp _ => Nat.one_le_pow _ _
                  (hFprime p (Finset.mem_filter.mp hp).1).1.pos)
            exact_mod_cast hnat
        _ = (S : ℚ) := by rw [hS_eq]; push_cast; rfl
    have h2 : ∏ p ∈ Fneg with ¬ 2 ≤ a p, (g p (a p) / g p (b p)) ≤ (Q : ℚ) := by
      have hfeq : {p ∈ Fneg | ¬ 2 ≤ a p} = {p ∈ F | a p = 1 ∧ b p = 0} := by
        ext p
        simp only [Fneg, Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨hp, h1, h2⟩ => ⟨hp, by omega, by omega⟩,
          fun ⟨hp, h1, h2⟩ => ⟨hp, by omega, by omega⟩⟩
      rw [hfeq]
      calc ∏ p ∈ F with a p = 1 ∧ b p = 0, (g p (a p) / g p (b p))
          ≤ ∏ p ∈ F with a p = 1 ∧ b p = 0, (p : ℚ) := by
            refine prod_le_prod_of_nonneg (fun p hp => ?_) (fun p hp => ?_)
            · have hpF := (Finset.mem_filter.mp hp).1
              exact (div_pos (hgpos p hpF _) (hgpos p hpF _)).le
            · rw [Finset.mem_filter] at hp
              have hpp := (hFprime p hp.1).1.pos
              simp only [g, hp.2.1, hp.2.2, pow_one, pow_zero, zero_add, Nat.cast_one, div_one]
              have hc : ((1 + 1 : ℕ) : ℚ) = 2 := by norm_num
              rw [hc]
              linarith
        _ = (Q : ℚ) := by unfold Q; push_cast; rfl
    have h1nn : 0 ≤ ∏ p ∈ Fneg with 2 ≤ a p, (g p (a p) / g p (b p)) :=
      Finset.prod_nonneg fun p hp =>
        (div_pos (hgpos p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1 _)
          (hgpos p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1 _)).le
    have h2nn : 0 ≤ ∏ p ∈ Fneg with ¬ 2 ≤ a p, (g p (a p) / g p (b p)) :=
      Finset.prod_nonneg fun p hp =>
        (div_pos (hgpos p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1 _)
          (hgpos p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1 _)).le
    exact le_trans (mul_le_mul_of_nonneg_right h1 h2nn)
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- Divisibility Q ∣ T, hence Q ≤ S
  have hQ_dvd_T : Q ∣ T := by
    have hper : ∀ p ∈ ({p ∈ F | a p = 1 ∧ b p = 0}), p ∣ T := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have ⟨hpp, hp3⟩ := hFprime p hp.1
      have hpA : p ∣ A := dvd_of_fact_ne_zero (show a p ≠ 0 by omega)
      have hplhs : p ∣ 2 ^ (m + 1) * B * tau A := by
        rw [h]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpA _) _
      have hcp2 : p.Coprime (2 ^ (m + 1)) :=
        ((Nat.coprime_primes hpp Nat.prime_two).mpr (by omega)).pow_right _
      have hcpB : p.Coprime B := (hpp.coprime_iff_not_dvd).mpr fun hd => by
        have hpos := (Nat.Prime.dvd_iff_one_le_factorization hpp hBpos.ne').mp hd
        change 1 ≤ b p at hpos; omega
      have hptA : p ∣ tau A := (hcp2.mul_right hcpB).dvd_of_dvd_mul_left hplhs
      rw [← hAt, ← Finset.prod_filter_mul_prod_filter_not F (fun q => 2 ≤ a q)] at hptA
      rcases hpp.dvd_mul.mp hptA with hd1 | hd2
      · exact hd1
      · rw [Prime.dvd_finsetProd_iff hpp.prime] at hd2
        rcases hd2 with ⟨q, hq, hpq⟩
        rw [Finset.mem_filter] at hq
        have hle2 : a q + 1 ≤ 2 := by have := hq.2; omega
        have hple : p ≤ a q + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpq
        omega
    have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ T) → (∏ p ∈ s, p) ∣ T := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have ⟨hpp, hpt⟩ := hs p (Finset.mem_insert_self p s)
        have hcop : p.Coprime (∏ q ∈ s, q) :=
          Nat.coprime_prod_right_iff.mpr fun q hq =>
            (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hq)).1).mpr
              (fun heq => hps (heq ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hpt
          (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)))
    exact hind _ (fun p hp => ⟨(hFprime p (Finset.mem_filter.mp hp).1).1, hper p hp⟩)
  have hTpos : 0 < T := Finset.prod_pos (fun _ _ => by omega)
  have hQ_le_S : Q ≤ S := le_trans (Nat.le_of_dvd hTpos hQ_dvd_T) hT_le_S
  -- Bound Ppos := ∏_{p ∈ Fpos} (b p + 1) < (3 / 2) * S ^ 3
  set Ppos := ∏ p ∈ Fpos, (b p + 1)
  have hPpos_le : (Ppos : ℚ) ≤ (3 / 2 : ℚ) * (T : ℚ) *
      ∏ p ∈ Fpos, (g p (b p) / g p (a p)) := by
    have h1 : (Ppos : ℚ) ≤
        (∏ p ∈ Fpos, (if p = 3 then (3 / 2 : ℚ) else 1)) *
        (∏ p ∈ Fpos, (if 2 ≤ a p then ((a p + 1 : ℕ) : ℚ) else 1)) *
        (∏ p ∈ Fpos, (g p (b p) / g p (a p))) := by
      rw [show (Ppos : ℚ) = ∏ p ∈ Fpos, ((b p + 1 : ℕ) : ℚ) by simp [Ppos],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine prod_le_prod_of_nonneg (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
      have hpF := Finset.mem_filter.mp hp
      simpa only [mul_assoc] using
        pointwise_ratio_bound (hFprime p hpF.1).1 (hFprime p hpF.1).2 hpF.2
    have hc3 : ∏ p ∈ Fpos, (if p = 3 then (3 / 2 : ℚ) else 1) ≤ (3 / 2 : ℚ) := by
      by_cases h3 : 3 ∈ Fpos
      · rw [Finset.prod_ite_eq' Fpos 3 (fun _ => (3 / 2 : ℚ))]
        simp [h3]
      · rw [Finset.prod_eq_one (fun p hp => if_neg (fun he : p = 3 => h3 (he ▸ hp)))]
        norm_num
    have hs2 : ∏ p ∈ Fpos, (if 2 ≤ a p then ((a p + 1 : ℕ) : ℚ) else 1) ≤ (T : ℚ) := by
      rw [← Finset.prod_filter]
      have hnat : ∏ p ∈ Fpos with 2 ≤ a p, (a p + 1) ≤ T :=
        Finset.prod_le_prod_of_subset_of_one_le'
          (fun p hp => by
            simp only [Fpos, Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩)
          (fun p _ _ => Nat.succ_pos _)
      exact_mod_cast hnat
    have hg_nn : 0 ≤ ∏ p ∈ Fpos, (g p (b p) / g p (a p)) :=
      Finset.prod_nonneg fun p hp =>
        (div_pos (hgpos p (Finset.mem_filter.mp hp).1 _)
          (hgpos p (Finset.mem_filter.mp hp).1 _)).le
    have hs2_nn : 0 ≤ ∏ p ∈ Fpos, (if 2 ≤ a p then ((a p + 1 : ℕ) : ℚ) else 1) :=
      Finset.prod_nonneg fun p _ => by split_ifs <;> positivity
    refine le_trans h1 ?_
    refine mul_le_mul_of_nonneg_right ?_ hg_nn
    exact le_trans (mul_le_mul_of_nonneg_right hc3 hs2_nn)
      (mul_le_mul_of_nonneg_left hs2 (by norm_num))
  have hSpos : (0 : ℚ) < S := by exact_mod_cast squarefulPart_pos A
  have hPpos_lt : (Ppos : ℚ) < (3 / 2 : ℚ) * (S : ℚ) ^ 3 := by
    have hTS : (T : ℚ) ≤ (S : ℚ) := by exact_mod_cast hT_le_S
    have hQS : (Q : ℚ) ≤ (S : ℚ) := by exact_mod_cast hQ_le_S
    have hpg_lt : ∏ p ∈ Fpos, (g p (b p) / g p (a p)) < (S : ℚ) ^ 2 := by
      calc ∏ p ∈ Fpos, (g p (b p) / g p (a p))
          < (S : ℚ) * (Q : ℚ) := lt_of_lt_of_le hpos_lt hneg_le
        _ ≤ (S : ℚ) * (S : ℚ) := mul_le_mul_of_nonneg_left hQS hSpos.le
        _ = (S : ℚ) ^ 2 := by ring
    have hTpos_q : (0 : ℚ) < T := by exact_mod_cast hTpos
    calc (Ppos : ℚ) ≤ (3 / 2 : ℚ) * (T : ℚ) * ∏ p ∈ Fpos, (g p (b p) / g p (a p)) := hPpos_le
      _ < (3 / 2 : ℚ) * (T : ℚ) * (S : ℚ) ^ 2 :=
          mul_lt_mul_of_pos_left hpg_lt (by positivity)
      _ ≤ (3 / 2 : ℚ) * (S : ℚ) * (S : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTS (by norm_num)) (by positivity)
      _ = (3 / 2 : ℚ) * (S : ℚ) ^ 3 := by ring
  -- 2-adic valuation identity: m + 1 + v_2(tau A) = v_2(tau B)
  have hv2 : m + 1 + (tau A).factorization 2 = (tau B).factorization 2 := by
    have hodd_2m1 : Odd (2 ^ m + 1) := ⟨2 ^ (m - 1), by
      cases m with | zero => omega | succ k => simp [pow_succ']⟩
    have hvB : B.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        (Nat.not_even_iff_odd.mpr hB) (even_iff_two_dvd.mpr hd))
    have hvA : A.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        (Nat.not_even_iff_odd.mpr hA) (even_iff_two_dvd.mpr hd))
    have hv2m : (2 ^ m + 1).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        (Nat.not_even_iff_odd.mpr hodd_2m1) (even_iff_two_dvd.mpr hd))
    have hlhs : (2 ^ (m + 1) * B * tau A).factorization 2 = m + 1 + (tau A).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) (tau_pos hApos).ne',
        Nat.factorization_mul (by positivity) hBpos.ne',
        Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one, hvB, add_zero]
    have hrhs : ((2 ^ m + 1) * A * tau B).factorization 2 = (tau B).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) (tau_pos hBpos).ne',
        Nat.factorization_mul (by positivity) hApos.ne',
        Finsupp.add_apply, Finsupp.add_apply, hv2m, hvA, zero_add, zero_add]
    rw [← hlhs, h, hrhs]
  have hv2_prod : ∀ e : ℕ → ℕ, (∏ p ∈ F, (e p + 1)).factorization 2 =
      ∑ p ∈ F, (e p + 1).factorization 2 := by
    intro e
    have : ∀ s : Finset ℕ, (∏ p ∈ s, (e p + 1)).factorization 2 =
        ∑ p ∈ s, (e p + 1).factorization 2 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        rw [Finset.prod_insert hps, Finset.sum_insert hps,
          Nat.factorization_mul (by omega) (Finset.prod_pos (fun _ _ => by omega)).ne',
          Finsupp.add_apply, ih]
    exact this F
  have h2pow_eq : ((2 ^ (m + 1) : ℕ) : ℚ) =
      ∏ p ∈ F, (((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) /
        ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ)) := by
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← hv2_prod b, ← hv2_prod a, hBt, hAt, ← hv2,
      pow_add 2 (m + 1) ((tau A).factorization 2), Nat.cast_mul,
      mul_div_cancel_right₀ _ (by positivity)]
  have h2pow_le : ((2 ^ (m + 1) : ℕ) : ℚ) ≤ (Ppos : ℚ) * (S : ℚ) := by
    rw [h2pow_eq]
    have hsp := (Finset.prod_filter_mul_prod_filter_not F (fun p => a p < b p)
      (fun p => ((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) /
        ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ))).symm
    rw [hsp]
    have h1 : ∏ p ∈ Fpos, (((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) /
        ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ)) ≤ (Ppos : ℚ) := by
      rw [show (Ppos : ℚ) = ∏ p ∈ Fpos, ((b p + 1 : ℕ) : ℚ) by simp [Ppos]]
      refine prod_le_prod_of_nonneg (fun _ _ => by positivity) fun p _ => ?_
      have hden : (1 : ℚ) ≤ ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ) := by
        exact_mod_cast Nat.one_le_two_pow
      have hnum : ((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) ≤ ((b p + 1 : ℕ) : ℚ) := by
        exact_mod_cast two_pow_val_two_le (show 0 < b p + 1 by omega)
      exact le_trans (div_le_self (Nat.cast_nonneg _) hden) hnum
    have h2 : ∏ p ∈ F with ¬ a p < b p, (((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) /
        ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ)) ≤ (S : ℚ) := by
      have hsub1 : ∏ p ∈ F with ¬ a p < b p, (((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) /
          ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ)) ≤
          ∏ p ∈ ({p ∈ F | ¬ a p < b p}) with 2 ≤ a p,
            (((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) /
              ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not ({p ∈ F | ¬ a p < b p}) (fun p => 2 ≤ a p)]
        refine mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => by positivity)) ?_
        refine (prod_le_prod_of_nonneg (fun _ _ => by positivity) ?_).trans Finset.prod_const_one.le
        intro p hp; simp only [Finset.mem_filter] at hp
        rcases eq_or_ne (b p) (a p) with heq | hne
        · rw [heq, div_self (by positivity)]
        · have ha1 : a p = 1 := by omega
          have hb0 : b p = 0 := by omega
          rw [ha1, hb0]
          have hf1 : (0 + 1 : ℕ).factorization 2 = 0 := by simp
          have hf2 : (1 + 1 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
          rw [hf1, hf2]
          norm_num
      refine le_trans hsub1 ?_
      calc ∏ p ∈ ({p ∈ F | ¬ a p < b p}) with 2 ≤ a p,
            (((2 ^ (b p + 1).factorization 2 : ℕ) : ℚ) /
              ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ))
          ≤ ∏ p ∈ ({p ∈ F | ¬ a p < b p}) with 2 ≤ a p, ((p ^ a p : ℕ) : ℚ) := by
            refine prod_le_prod_of_nonneg (fun _ _ => by positivity) fun p hp => ?_
            simp only [Finset.mem_filter] at hp
            have hp3 : 3 ≤ p := (hFprime p hp.1.1).2
            have hden : (1 : ℚ) ≤ ((2 ^ (a p + 1).factorization 2 : ℕ) : ℚ) := by
              exact_mod_cast Nat.one_le_two_pow
            have hnum : 2 ^ (b p + 1).factorization 2 ≤ p ^ a p :=
              le_trans (two_pow_val_two_le (by omega))
                (le_trans (show b p + 1 ≤ a p + 1 by omega)
                  (le_trans (succ_le_three_pow (a p)) (Nat.pow_le_pow_left hp3 (a p))))
            exact le_trans (div_le_self (by positivity) hden) (by exact_mod_cast hnum)
        _ ≤ ∏ p ∈ F with 2 ≤ a p, ((p ^ a p : ℕ) : ℚ) := by
            have hnat : ∏ p ∈ ({p ∈ F | ¬ a p < b p}) with 2 ≤ a p, p ^ a p ≤
                ∏ p ∈ F with 2 ≤ a p, p ^ a p :=
              Finset.prod_le_prod_of_subset_of_one_le'
                (fun p hp => by simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩)
                (fun p hp _ => Nat.one_le_pow _ _
                  (hFprime p (Finset.mem_filter.mp hp).1).1.pos)
            exact_mod_cast hnat
        _ = (S : ℚ) := by rw [hS_eq]; push_cast; rfl
    exact le_trans (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hfinal_q : (2 : ℚ) * ((2 ^ m : ℕ) : ℚ) < (2 : ℚ) * ((S ^ 4 : ℕ) : ℚ) := by
    have hlhs : (2 : ℚ) * ((2 ^ m : ℕ) : ℚ) = ((2 ^ (m + 1) : ℕ) : ℚ) := by
      push_cast; ring
    rw [hlhs]
    calc ((2 ^ (m + 1) : ℕ) : ℚ) ≤ (Ppos : ℚ) * (S : ℚ) := h2pow_le
      _ < (3 / 2 : ℚ) * (S : ℚ) ^ 3 * (S : ℚ) := mul_lt_mul_of_pos_right hPpos_lt hSpos
      _ = (3 / 2 : ℚ) * (S : ℚ) ^ 4 := by ring
      _ < (2 : ℚ) * ((S ^ 4 : ℕ) : ℚ) := by
          have : (0 : ℚ) < (S : ℚ) ^ 4 := by positivity
          push_cast; linarith
  have hlt_q : ((2 ^ m : ℕ) : ℚ) < ((S ^ 4 : ℕ) : ℚ) := by linarith
  exact_mod_cast hlt_q

/-! ### Section 4: Selberg `λ²` upper-bound sieve and shifted-squarefree prime tuples -/

private lemma card_modEq_Ioc_le {A B M r : ℕ} (_hM : 0 < M) (hAB : A ≤ B) :
    ({n ∈ Finset.Ioc A B | n ≡ r [MOD M]}).card ≤ (B - A) / M + 1 := by
  set S := {n ∈ Finset.Ioc A B | n ≡ r [MOD M]}
  rcases Finset.eq_empty_or_nonempty S with h0 | hne
  · simp [h0]
  set n₀ := S.min' hne
  have hn₀ : n₀ ∈ S := Finset.min'_mem S hne
  have hn₀_mod : n₀ ≡ r [MOD M] := (Finset.mem_filter.mp hn₀).2
  have hn₀_gt : A < n₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₀).1).1
  have hmap : ∀ n ∈ S, (n - n₀) / M ∈ Finset.range ((B - A) / M + 1) := by
    intro n hn
    have hn_le : n₀ ≤ n := Finset.min'_le S n hn
    have hn_B : n ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    have hsub : n - n₀ ≤ B - A := by omega
    have hq : (n - n₀) / M ≤ (B - A) / M := Nat.div_le_div_right hsub
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun n => (n - n₀) / M) ↑S := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe] at hn₁ hn₂
    have h1le : n₀ ≤ n₁ := Finset.min'_le S n₁ hn₁
    have h2le : n₀ ≤ n₂ := Finset.min'_le S n₂ hn₂
    have h1m : n₁ ≡ n₀ [MOD M] := (Finset.mem_filter.mp hn₁).2.trans hn₀_mod.symm
    have h2m : n₂ ≡ n₀ [MOD M] := (Finset.mem_filter.mp hn₂).2.trans hn₀_mod.symm
    have h1d : M ∣ n₁ - n₀ := (Nat.modEq_iff_dvd' h1le).mp h1m.symm
    have h2d : M ∣ n₂ - n₀ := (Nat.modEq_iff_dvd' h2le).mp h2m.symm
    have heq' : (n₁ - n₀) / M = (n₂ - n₀) / M := heq
    have hsub_eq : n₁ - n₀ = n₂ - n₀ := by
      rw [← Nat.mul_div_cancel' h1d, heq', Nat.mul_div_cancel' h2d]
    omega
  simpa using Finset.card_le_card_of_injOn (fun n => (n - n₀) / M) hmap hinj

private lemma card_modEq_Ioc_ge {A B M r : ℕ} (hM : 0 < M) (hAB : A ≤ B) :
    (B - A) / M ≤ ({n ∈ Finset.Ioc A B | n ≡ r [MOD M]}).card := by
  set q := (B - A) / M
  set rem := (r % M + M - (A + 1) % M) % M
  have hrem_lt : rem < M := Nat.mod_lt _ hM
  set n₀ := A + 1 + rem
  have hn₀_mod : n₀ ≡ r [MOD M] := by
    change n₀ % M = r % M
    have h1 : (A + 1) % M < M := Nat.mod_lt _ hM
    have h2 : r % M < M := Nat.mod_lt _ hM
    have hsum : ((A + 1) % M + rem) % M = r % M := by
      dsimp only [rem]; rw [Nat.add_mod_mod]
      have : (A + 1) % M + (r % M + M - (A + 1) % M) = r % M + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_mod]
    calc (A + 1 + rem) % M = ((A + 1) % M + rem % M) % M := Nat.add_mod _ _ _
      _ = ((A + 1) % M + rem) % M := by rw [Nat.mod_mod]
      _ = r % M := hsum
  have hmap : ∀ k ∈ Finset.range q, n₀ + k * M ∈ {n ∈ Finset.Ioc A B | n ≡ r [MOD M]} := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have hk1 : (k + 1) * M ≤ B - A := by
        calc (k + 1) * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
          _ ≤ B - A := Nat.div_mul_le_self (B - A) M
      have : rem + 1 ≤ M := by omega
      have : (k + 1) * M = k * M + M := by ring
      omega
    · calc n₀ + k * M ≡ n₀ + 0 [MOD M] := by
            change (n₀ + k * M) % M = (n₀ + 0) % M
            simp [Nat.add_mul_mod_self_right]
        _ ≡ r [MOD M] := by simpa using hn₀_mod
  have hinj : Set.InjOn (fun k => n₀ + k * M) ↑(Finset.range q) := by
    intro k₁ _ k₂ _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel heq)
  simpa using Finset.card_le_card_of_injOn (fun k => n₀ + k * M) hmap hinj

private lemma abs_card_modEq_dvd_Ioc_sub {A B M r L : ℕ} (hM : 0 < M) (hL : 0 < L)
    (hcop : M.Coprime L) (hAB : A ≤ B) :
    |((({n ∈ Finset.Ioc A B | n ≡ r [MOD M] ∧ L ∣ n}).card : ℕ) : ℝ) -
      ((B - A : ℕ) : ℝ) / ((M * L : ℕ) : ℝ)| ≤ 1 := by
  set cr := Nat.chineseRemainder hcop r 0
  have hfilt : {n ∈ Finset.Ioc A B | n ≡ r [MOD M] ∧ L ∣ n} =
      {n ∈ Finset.Ioc A B | n ≡ cr.val [MOD (M * L)]} := by
    ext n
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : n ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr h2
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨h1.trans cr.prop.1.symm, h2'.trans cr.prop.2.symm⟩
    · intro hml
      have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hml
      exact ⟨h1.trans cr.prop.1, Nat.modEq_zero_iff_dvd.mp (h2.trans cr.prop.2)⟩
  rw [hfilt]
  have hML : 0 < M * L := Nat.mul_pos hM hL
  set c := ({n ∈ Finset.Ioc A B | n ≡ cr.val [MOD (M * L)]}).card
  set q := (B - A) / (M * L)
  have hle : c ≤ q + 1 := card_modEq_Ioc_le hML hAB
  have hge : q ≤ c := card_modEq_Ioc_ge hML hAB
  have hq1 : (q : ℝ) ≤ ((B - A : ℕ) : ℝ) / ((M * L : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hML)]
    exact_mod_cast Nat.div_mul_le_self (B - A) (M * L)
  have hq2 : ((B - A : ℕ) : ℝ) / ((M * L : ℕ) : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hML)]
    have hlt : B - A < (q + 1) * (M * L) := by
      calc B - A = M * L * q + (B - A) % (M * L) := (Nat.div_add_mod (B - A) (M * L)).symm
        _ < M * L * q + M * L := Nat.add_lt_add_left (Nat.mod_lt (B - A) hML) _
        _ = (q + 1) * (M * L) := by ring
    exact_mod_cast hlt
  have hcle : (c : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hle
  have hcge : (q : ℝ) ≤ (c : ℝ) := by exact_mod_cast hge
  rw [abs_le]
  constructor <;> linarith

private noncomputable def muReal (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

private lemma muReal_mul {a b : ℕ} (_ha : a ≠ 0) (_hb : b ≠ 0) (hcop : a.Coprime b) :
    muReal (a * b) = muReal a * muReal b := by
  unfold muReal
  rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

private lemma sum_muReal_divisors_squarefree {u : ℕ} (hu : Squarefree u) :
    ∑ d ∈ u.divisors, muReal d = if u = 1 then 1 else 0 := by
  classical
  have hne : u ≠ 0 := hu.ne_zero
  have hbij : ∑ d ∈ u.divisors, muReal d =
      ∑ s ∈ u.primeFactors.powerset, (-1 : ℝ) ^ s.card := by
    refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hne)
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsf1 : Squarefree d₁ := hu.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁)
      have hsf2 : Squarefree d₂ := hu.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂)
      rw [← Nat.prod_primeFactors_of_squarefree hsf1, heq, Nat.prod_primeFactors_of_squarefree hsf2]
    · intro s hs
      rw [Finset.mem_powerset] at hs
      refine ⟨∏ p ∈ s, p, Nat.mem_divisors.mpr ⟨?_, hne⟩, ?_⟩
      · rw [← Nat.prod_primeFactors_of_squarefree hu]
        exact Finset.prod_dvd_prod_of_subset s u.primeFactors id hs
      · exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))
    · intro d _
      rfl
  rw [hbij]
  have hbinom : ∑ s ∈ u.primeFactors.powerset, (-1 : ℝ) ^ s.card =
      ((1 : ℝ) + (-1 : ℝ)) ^ u.primeFactors.card := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_powerset]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∀ t ∈ u.primeFactors.powersetCard k, (-1 : ℝ) ^ t.card = (-1 : ℝ) ^ k :=
      fun t ht => by rw [(Finset.mem_powersetCard.mp ht).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, mul_comm]
  rw [hbinom]
  rcases eq_or_ne u 1 with rfl | hu1
  · simp
  · have hpos : 0 < u.primeFactors.card :=
      Finset.card_pos.mpr ⟨u.minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hu1, Nat.minFac_dvd u, hne⟩⟩
    simp [hu1, zero_pow hpos.ne']

private lemma sum_inv_totient_divisors_squarefree {d : ℕ} (hd : Squarefree d) :
    ∑ e ∈ d.divisors, ((e.totient : ℕ) : ℝ)⁻¹ = (d : ℝ) / ((d.totient : ℕ) : ℝ) := by
  classical
  have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∑ e ∈ (∏ p ∈ s, p).divisors, ((e.totient : ℕ) : ℝ)⁻¹ =
        ((∏ p ∈ s, p : ℕ) : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      have hpp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      set m := ∏ q ∈ s, q
      have hcop : p.Coprime m := Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hpp (hs' q hq)).mpr (fun he => hps (he ▸ hq))
      rw [Finset.prod_insert hps]
      have hdiv_eq : (p * m).divisors =
          m.divisors ∪ m.divisors.image (p * ·) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨hd, hne⟩
          have hm0 : m ≠ 0 := right_ne_zero_of_mul hne
          by_cases hpx : p ∣ x
          · rcases hpx with ⟨b, rfl⟩
            exact Or.inr ⟨b, ⟨(mul_dvd_mul_iff_left hpp.ne_zero).mp hd, hm0⟩, rfl⟩
          · exact Or.inl ⟨((hpp.coprime_iff_not_dvd).mpr hpx).symm.dvd_of_dvd_mul_left hd, hm0⟩
        · rintro (⟨hx, hm0⟩ | ⟨b, ⟨hb, hm0⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right hx p, mul_ne_zero hpp.ne_zero hm0⟩
          · exact ⟨mul_dvd_mul_left p hb, mul_ne_zero hpp.ne_zero hm0⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
        refine Finset.disjoint_left.mpr fun x hx hxi => ?_
        rw [Finset.mem_image] at hxi
        rcases hxi with ⟨b, _, rfl⟩
        exact ((hpp.coprime_iff_not_dvd).mp hcop)
          (dvd_trans (dvd_mul_right p b) (Nat.dvd_of_mem_divisors hx))
      rw [hdiv_eq, Finset.sum_union hdisj,
        Finset.sum_image (fun b₁ _ b₂ _ he => Nat.eq_of_mul_eq_mul_left hpp.pos he)]
      have hpm : ∑ b ∈ m.divisors, (((p * b).totient : ℕ) : ℝ)⁻¹ =
          ((p.totient : ℕ) : ℝ)⁻¹ * ∑ b ∈ m.divisors, ((b.totient : ℕ) : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hc := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)
        rw [Nat.totient_mul hc, Nat.cast_mul, mul_inv]
      rw [hpm, ih hs', Nat.totient_mul hcop, Nat.totient_prime hpp]
      have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have := hpp.two_le; exact_mod_cast (show 0 < p - 1 by omega)
      have hmpos : 0 < m := Finset.prod_pos (fun q hq => (hs' q hq).pos)
      have hmt : (0 : ℝ) < ((m.totient : ℕ) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hmpos
      have hpc : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
        have := hpp.two_le; exact_mod_cast (show p - 1 + 1 = p by omega)
      have hm_eq : (∏ x ∈ s, x) = m := rfl
      rw [hm_eq, Nat.cast_mul, Nat.cast_mul]; field_simp; linarith
  have heq := Nat.prod_primeFactors_of_squarefree hd
  have hres := hind d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rwa [heq] at hres

/-- **Elementary Selberg `λ²` upper-bound sieve on `(Y, 2 * Y]`.** For any positive modulus `M`,
residue `r`, and sieve level `1 ≤ z ≤ Y`, the number of primes `p ∈ (Y, 2 * Y]` satisfying
`p ≡ r [MOD M]` is at most `Y / (M * G) + z ^ 2`, where `G = ∑_{d ∈ 𝒟} φ(d)⁻¹` over squarefree
`d ≤ z` coprime to `M`. -/
private lemma selberg_sieve_dyadic {M r Y z : ℕ} (hM : 0 < M) (hz : 1 ≤ z) (hzY : z ≤ Y) :
    ((({p ∈ Finset.Ioc Y (2 * Y) | p.Prime ∧ p ≡ r [MOD M]}).card : ℕ) : ℝ) ≤
      (Y : ℝ) / ((M : ℝ) *
        (∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime M, ((d.totient : ℕ) : ℝ)⁻¹)) +
      (z : ℝ) ^ 2 := by
  classical
  set D := {d ∈ Finset.Icc 1 z | Squarefree d ∧ d.Coprime M}
  set G : ℝ := ∑ d ∈ D, ((d.totient : ℕ) : ℝ)⁻¹
  have h1D : 1 ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left M⟩
  have hG_ge : 1 ≤ G := by
    have h1 : ((Nat.totient 1 : ℕ) : ℝ)⁻¹ ≤ G :=
      Finset.single_le_sum (f := fun d : ℕ => ((d.totient : ℕ) : ℝ)⁻¹)
        (fun d _ => by positivity) h1D
    simpa using h1
  have hGpos : 0 < G := lt_of_lt_of_le zero_lt_one hG_ge
  have hD_closed : ∀ {d e : ℕ}, d ∈ D → e ∣ d → e ∈ D := by
    intro d e hd hed
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos hed hd.1.1
    exact ⟨⟨hepos, le_trans (Nat.le_of_dvd hd.1.1 hed) hd.1.2⟩,
      hd.2.1.squarefree_of_dvd hed, hd.2.2.coprime_dvd_left hed⟩
  set lam : ℕ → ℝ := fun d =>
    muReal d * (d : ℝ) / G * ∑ m ∈ D with d ∣ m, ((m.totient : ℕ) : ℝ)⁻¹
  have hlam1 : lam 1 = 1 := by
    have hf : {m ∈ D | 1 ∣ m} = D := Finset.filter_true_of_mem (fun m _ => one_dvd m)
    simp [lam, muReal, G, inv_mul_cancel₀ hGpos.ne']
  -- Selberg's pointwise bound |lam d| ≤ 1 for all d ∈ D
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    have hd_mem := Finset.mem_filter.mp hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd_mem.1).1
    have hdsf : Squarefree d := hd_mem.2.1
    have hsum_nn : 0 ≤ ∑ m ∈ D with d ∣ m, ((m.totient : ℕ) : ℝ)⁻¹ :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hmu_abs : |muReal d| = 1 := by simp [muReal]
    rw [abs_mul, abs_div, abs_mul, hmu_abs, one_mul, Nat.abs_cast, abs_of_pos hGpos,
      abs_of_nonneg hsum_nn, div_mul_eq_mul_div, div_le_one hGpos]
    set S := ∑ m ∈ D with d ∣ m, ((m.totient : ℕ) : ℝ)⁻¹
    have hpart : G = ∑ e ∈ d.divisors,
        ∑ m ∈ D with Nat.gcd m d = e, ((m.totient : ℕ) : ℝ)⁻¹ := by
      symm
      refine Finset.sum_fiberwise_of_maps_to
        (fun m _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m d, hdpos.ne'⟩) _
    have hlow : ∀ e ∈ d.divisors,
        ((e.totient : ℕ) : ℝ)⁻¹ * (((d.totient : ℕ) : ℝ) * S) ≤
        ∑ m ∈ D with Nat.gcd m d = e, ((m.totient : ℕ) : ℝ)⁻¹ := by
      intro e he
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      have hle_ed : e ≤ d := Nat.le_of_dvd hdpos hed
      rw [← mul_assoc, Finset.mul_sum]
      have hinj_map : ∀ m ∈ ({m ∈ D | d ∣ m}), e * (m / d) ∈ ({r ∈ D | Nat.gcd r d = e}) := by
        intro m hm
        simp only [D, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        obtain ⟨⟨⟨hm1, hmz⟩, hmsf, hmcop⟩, hdm⟩ := hm
        set u := m / d
        have hmu : m = d * u := (Nat.mul_div_cancel' hdm).symm
        have hupos : 0 < u := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hmu; omega
        have hcdu : d.Coprime u := by
          rw [hmu] at hmsf
          exact Nat.coprime_of_squarefree_mul hmsf
        have hceu : e.Coprime u := hcdu.coprime_dvd_left hed
        have hesf : Squarefree e := hdsf.squarefree_of_dvd hed
        have husf : Squarefree u := hmsf.squarefree_of_dvd ⟨d, by rw [hmu, mul_comm]⟩
        have hecop : e.Coprime M := hd_mem.2.2.coprime_dvd_left hed
        have hucop : u.Coprime M := hmcop.coprime_dvd_left ⟨d, by rw [hmu, mul_comm]⟩
        have heu_le : e * u ≤ z :=
          le_trans (Nat.mul_le_mul_right u hle_ed) (by rw [← hmu]; exact hmz)
        have hgcd : Nat.gcd (e * u) d = e := by
          obtain ⟨k, hk⟩ := hed
          calc Nat.gcd (e * u) d = Nat.gcd (e * u) (e * k) := by rw [hk]
            _ = e * Nat.gcd u k := Nat.gcd_mul_left e u k
            _ = e * 1 := by
                congr 1
                exact (hcdu.symm.coprime_dvd_right ⟨e, by rw [hk, mul_comm]⟩).gcd_eq_one
            _ = e := mul_one e
        exact ⟨⟨⟨Nat.mul_pos hepos hupos, heu_le⟩,
          (Nat.squarefree_mul hceu).mpr ⟨hesf, husf⟩, hecop.mul_left hucop⟩, hgcd⟩
      have hterm : ∀ m ∈ ({m ∈ D | d ∣ m}),
          ((e.totient : ℕ) : ℝ)⁻¹ * ((d.totient : ℕ) : ℝ) * ((m.totient : ℕ) : ℝ)⁻¹ =
          (((e * (m / d)).totient : ℕ) : ℝ)⁻¹ := by
        intro m hm
        have hmD := Finset.mem_filter.mp hm
        have hmsf : Squarefree m := (Finset.mem_filter.mp hmD.1).2.1
        have hmu : m = d * (m / d) := (Nat.mul_div_cancel' hmD.2).symm
        have hcdu : d.Coprime (m / d) := by
          rw [hmu] at hmsf; exact Nat.coprime_of_squarefree_mul hmsf
        have hceu : e.Coprime (m / d) := hcdu.coprime_dvd_left hed
        have htm : m.totient = d.totient * (m / d).totient := by
          conv_lhs => rw [hmu]; exact Nat.totient_mul hcdu
        have hte : (e * (m / d)).totient = e.totient * (m / d).totient := Nat.totient_mul hceu
        have hdt : (0 : ℝ) < ((d.totient : ℕ) : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hdpos
        rw [htm, hte, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
        field_simp
      have hinj : Set.InjOn (fun m => e * (m / d)) ↑({m ∈ D | d ∣ m}) := by
        intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have hq : m₁ / d = m₂ / d := Nat.eq_of_mul_eq_mul_left hepos heq
        rw [← Nat.mul_div_cancel' hm₁.2, hq, Nat.mul_div_cancel' hm₂.2]
      calc ∑ m ∈ D with d ∣ m,
            ((e.totient : ℕ) : ℝ)⁻¹ * ((d.totient : ℕ) : ℝ) * ((m.totient : ℕ) : ℝ)⁻¹
          = ∑ m ∈ D with d ∣ m, (((e * (m / d)).totient : ℕ) : ℝ)⁻¹ :=
            Finset.sum_congr rfl hterm
        _ = ∑ r ∈ ({m ∈ D | d ∣ m}).image (fun m => e * (m / d)),
            ((r.totient : ℕ) : ℝ)⁻¹ := (Finset.sum_image (f :=
              fun r => ((r.totient : ℕ) : ℝ)⁻¹) hinj).symm
        _ ≤ ∑ r ∈ D with Nat.gcd r d = e, ((r.totient : ℕ) : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hinj_map) (fun _ _ _ => by positivity)
    have hdt : (0 : ℝ) < ((d.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdpos
    calc (d : ℝ) * S
        = ((d : ℝ) / ((d.totient : ℕ) : ℝ)) * (((d.totient : ℕ) : ℝ) * S) := by field_simp
      _ = (∑ e ∈ d.divisors, ((e.totient : ℕ) : ℝ)⁻¹) * (((d.totient : ℕ) : ℝ) * S) := by
          rw [sum_inv_totient_divisors_squarefree hdsf]
      _ = ∑ e ∈ d.divisors, ((e.totient : ℕ) : ℝ)⁻¹ * (((d.totient : ℕ) : ℝ) * S) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ e ∈ d.divisors, ∑ m ∈ D with Nat.gcd m d = e, ((m.totient : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum hlow
      _ = G := hpart.symm
  -- Inner diagonalized sum: for e ∈ D, ∑_{d ∈ D, e ∣ d} lam d / d = muReal e / (G * φ(e))
  have hinner : ∀ e ∈ D, ∑ d ∈ D with e ∣ d, lam d / (d : ℝ) =
      muReal e / (G * ((e.totient : ℕ) : ℝ)) := by
    intro e he
    have he_mem := Finset.mem_filter.mp he
    have hepos : 0 < e := (Finset.mem_Icc.mp he_mem.1).1
    have hsimp : ∀ d ∈ ({d ∈ D | e ∣ d}),
        lam d / (d : ℝ) = (1 / G) * ∑ m ∈ D with d ∣ m, muReal d * ((m.totient : ℕ) : ℝ)⁻¹ := by
      intro d hd
      have hdpos : (0 : ℝ) < (d : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      simp only [lam, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by field_simp
    rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum]
    have hswap : ∑ d ∈ D with e ∣ d, ∑ m ∈ D with d ∣ m, muReal d * ((m.totient : ℕ) : ℝ)⁻¹ =
        ∑ m ∈ D with e ∣ m, ((m.totient : ℕ) : ℝ)⁻¹ *
          ∑ d ∈ D with e ∣ d ∧ d ∣ m, muReal d := by
      calc ∑ d ∈ D with e ∣ d, ∑ m ∈ D with d ∣ m, muReal d * ((m.totient : ℕ) : ℝ)⁻¹
          = ∑ d ∈ D with e ∣ d, ∑ m ∈ D with e ∣ m,
              if d ∣ m then muReal d * ((m.totient : ℕ) : ℝ)⁻¹ else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext m
            simp only [Finset.mem_filter]
            have hed := (Finset.mem_filter.mp hd).2
            exact ⟨fun h => ⟨⟨h.1, dvd_trans hed h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
        _ = ∑ m ∈ D with e ∣ m, ∑ d ∈ D with e ∣ d,
              if d ∣ m then muReal d * ((m.totient : ℕ) : ℝ)⁻¹ else 0 := Finset.sum_comm
        _ = ∑ m ∈ D with e ∣ m, ((m.totient : ℕ) : ℝ)⁻¹ *
              ∑ d ∈ D with e ∣ d ∧ d ∣ m, muReal d := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
            ext d; simp [Finset.mem_filter, and_assoc]
    rw [hswap]
    have hmob : ∀ m ∈ ({m ∈ D | e ∣ m}),
        ∑ d ∈ D with e ∣ d ∧ d ∣ m, muReal d = if m = e then muReal e else 0 := by
      intro m hm
      have ⟨hmD, hem⟩ := Finset.mem_filter.mp hm
      have hmsf : Squarefree m := (Finset.mem_filter.mp hmD).2.1
      have hmpos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmD).1).1
      set u := m / e
      have hmu : m = e * u := (Nat.mul_div_cancel' hem).symm
      have husf : Squarefree u := hmsf.squarefree_of_dvd ⟨e, by rw [hmu, mul_comm]⟩
      have hceu : e.Coprime u := by rw [hmu] at hmsf; exact Nat.coprime_of_squarefree_mul hmsf
      have hbij : ∑ d ∈ D with e ∣ d ∧ d ∣ m, muReal d =
          muReal e * ∑ k ∈ u.divisors, muReal k := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun k _ => e * k) ?_ ?_ ?_ ?_
        · intro k hk
          have hku : k ∣ u := Nat.dvd_of_mem_divisors hk
          have hkm : e * k ∣ m := by rw [hmu]; exact Nat.mul_dvd_mul_left e hku
          exact Finset.mem_filter.mpr ⟨hD_closed hmD hkm, dvd_mul_right e k, hkm⟩
        · intro k₁ _ k₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left hepos heq
        · intro d hd
          simp only [Finset.mem_filter] at hd
          obtain ⟨k, rfl⟩ := hd.2.1
          have hku : k ∣ u := (Nat.mul_dvd_mul_iff_left hepos).mp (hmu ▸ hd.2.2)
          exact ⟨k, Nat.mem_divisors.mpr ⟨hku, husf.ne_zero⟩, rfl⟩
        · intro k hk
          have hku : k ∣ u := Nat.dvd_of_mem_divisors hk
          exact (muReal_mul hepos.ne' (Nat.pos_of_mem_divisors hk).ne'
            (hceu.coprime_dvd_right hku)).symm
      rw [hbij, sum_muReal_divisors_squarefree husf]
      have hueq : u = 1 ↔ m = e := by
        constructor
        · intro h1; rw [hmu, h1, mul_one]
        · intro hme
          have : e * u = e * 1 := by rw [← hmu, hme, mul_one]
          exact Nat.eq_of_mul_eq_mul_left hepos this
      by_cases hme : m = e
      · simp [hme, hueq.mpr hme]
      · have hne1 : u ≠ 1 := fun h1 => hme (hueq.mp h1)
        simp [hme, hne1]
    have hev : ∑ m ∈ D with e ∣ m, ((m.totient : ℕ) : ℝ)⁻¹ *
        (∑ d ∈ D with e ∣ d ∧ d ∣ m, muReal d) =
        ((e.totient : ℕ) : ℝ)⁻¹ * muReal e := by
      have h1 : ∀ m ∈ ({m ∈ D | e ∣ m}),
          ((m.totient : ℕ) : ℝ)⁻¹ * (∑ d ∈ D with e ∣ d ∧ d ∣ m, muReal d) =
          if m = e then ((e.totient : ℕ) : ℝ)⁻¹ * muReal e else 0 := by
        intro m hm
        rw [hmob m hm]
        split_ifs with hme
        · rw [hme]
        · ring
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [Finset.mem_filter.mpr ⟨he, dvd_rfl⟩]
    rw [hev]
    ring
  -- Exact quadratic form identity: ∑_{d₁, d₂ ∈ D} lam d₁ * lam d₂ / lcm(d₁, d₂) = 1 / G
  have hquad : ∑ d₁ ∈ D, ∑ d₂ ∈ D,
      lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) = 1 / G := by
    have hlcm : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        ∑ e ∈ D, if e ∣ d₁ ∧ e ∣ d₂ then
          ((e.totient : ℕ) : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁p : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
      have hd₂p : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
      set g := Nat.gcd d₁ d₂
      have hgp : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁p
      have hgl : (g : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hlpos : (0 : ℝ) < ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁p.ne' hd₂p.ne')
      have hrewrite : lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
          (g : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) := by
        have hd₁r : (0 : ℝ) < d₁ := by exact_mod_cast hd₁p
        have hd₂r : (0 : ℝ) < d₂ := by exact_mod_cast hd₂p
        rw [div_eq_iff hlpos.ne']
        symm
        calc (g : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
            = ((g : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
              ((lam d₁ * lam d₂) / ((d₁ : ℝ) * (d₂ : ℝ))) := by ring
          _ = lam d₁ * lam d₂ := by
              rw [hgl, mul_div_cancel₀ _ (mul_pos hd₁r hd₂r).ne']
      have hgtot : (g : ℝ) = ∑ e ∈ g.divisors, ((e.totient : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sum_totient g).symm
      have hfeq : {e ∈ D | e ∣ d₁ ∧ e ∣ d₂} = g.divisors := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors, hgp.ne', ne_eq, not_false_eq_true,
          and_true]
        exact ⟨fun h => Nat.dvd_gcd h.2.1 h.2.2,
          fun h => ⟨hD_closed hd₁ (h.trans (Nat.gcd_dvd_left d₁ d₂)),
            h.trans (Nat.gcd_dvd_left d₁ d₂), h.trans (Nat.gcd_dvd_right d₁ d₂)⟩⟩
      rw [hrewrite, hgtot, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter, hfeq]
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
        = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ e ∈ D,
            if e ∣ d₁ ∧ e ∣ d₂ then
              ((e.totient : ℕ) : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl (fun d₁ hd₁ => Finset.sum_congr rfl (fun d₂ hd₂ =>
            hlcm d₁ hd₁ d₂ hd₂))
      _ = ∑ e ∈ D, ((e.totient : ℕ) : ℝ) *
            (∑ d ∈ D with e ∣ d, lam d / (d : ℝ)) ^ 2 := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext d₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hfl : (∑ d ∈ D with e ∣ d, lam d / (d : ℝ)) =
              ∑ d ∈ D, if e ∣ d then lam d / (d : ℝ) else 0 := by rw [Finset.sum_filter]
          rw [sq, hfl, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          by_cases h1 : e ∣ d₁ <;> by_cases h2 : e ∣ d₂ <;> simp only [h1, h2,
            and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
          ring
      _ = ∑ e ∈ D, ((e.totient : ℕ) : ℝ)⁻¹ / G ^ 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have het : (0 : ℝ) < ((e.totient : ℕ) : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr
              (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
          have hmu2 : muReal e ^ 2 = 1 := by unfold muReal; rw [← pow_mul, mul_comm]; simp
          rw [hinner e he, div_pow, hmu2, mul_pow]
          field_simp
      _ = 1 / G := by
          rw [← Finset.sum_div]
          change G / G ^ 2 = 1 / G
          field_simp
  -- Apply λ² majorization over {n ∈ Ioc Y (2 * Y) | n ≡ r [MOD M]}
  set A := {n ∈ Finset.Ioc Y (2 * Y) | n ≡ r [MOD M]}
  set P := {p ∈ Finset.Ioc Y (2 * Y) | p.Prime ∧ p ≡ r [MOD M]}
  have hP_le : ((P.card : ℕ) : ℝ) ≤ ∑ n ∈ A, (∑ d ∈ D with d ∣ n, lam d) ^ 2 := by
    have hsub : P ⊆ A := fun p hp => by
      simp only [P, A, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    have hone : ∀ p ∈ P, (1 : ℝ) = (∑ d ∈ D with d ∣ p, lam d) ^ 2 := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hfeq : {d ∈ D | d ∣ p} = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hdp⟩
          have hdz : d ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
          rcases hp.2.1.eq_one_or_self_of_dvd d hdp with rfl | rfl
          · rfl
          · omega
        · rintro rfl; exact ⟨h1D, one_dvd p⟩
      rw [hfeq, Finset.sum_singleton, hlam1, one_pow]
    calc ((P.card : ℕ) : ℝ) = ∑ _p ∈ P, (1 : ℝ) := by simp
      _ = ∑ p ∈ P, (∑ d ∈ D with d ∣ p, lam d) ^ 2 := Finset.sum_congr rfl hone
      _ ≤ ∑ n ∈ A, (∑ d ∈ D with d ∣ n, lam d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ n ∈ A, (∑ d ∈ D with d ∣ n, lam d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ((({n ∈ Finset.Ioc Y (2 * Y) | n ≡ r [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n}).card : ℕ) : ℝ) := by
    have hsq : ∀ n ∈ A, (∑ d ∈ D with d ∣ n, lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfe : {n ∈ A | Nat.lcm d₁ d₂ ∣ n} =
        {n ∈ Finset.Ioc Y (2 * Y) | n ≡ r [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n} := by
      ext n; simp only [A, Finset.mem_filter, and_assoc]
    rw [hfe]
  have hmain_bound : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
      ((({n ∈ Finset.Ioc Y (2 * Y) | n ≡ r [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n}).card : ℕ) : ℝ) ≤
      ((Y : ℝ) / (M : ℝ)) *
        (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) +
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) := by
    have hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        lam d₁ * lam d₂ *
          ((({n ∈ Finset.Ioc Y (2 * Y) | n ≡ r [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n}).card : ℕ) : ℝ) ≤
        lam d₁ * lam d₂ * ((Y : ℝ) / ((M * Nat.lcm d₁ d₂ : ℕ) : ℝ)) + 1 := by
      intro d₁ hd₁ d₂ hd₂
      have hm1 := Finset.mem_filter.mp hd₁
      have hm2 := Finset.mem_filter.mp hd₂
      set L := Nat.lcm d₁ d₂
      have hLp : 0 < L := Nat.pos_of_ne_zero
        (Nat.lcm_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hm1.1).1)
          (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hm2.1).1))
      have hcopL : M.Coprime L :=
        (hm1.2.2.symm.mul_right hm2.2.2.symm).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂)
      have herr := abs_card_modEq_dvd_Ioc_sub (r := r) hM hLp hcopL (show Y ≤ 2 * Y by omega)
      have hsubY : 2 * Y - Y = Y := by omega
      rw [hsubY] at herr
      set rem := ((({n ∈ Finset.Ioc Y (2 * Y) | n ≡ r [MOD M] ∧ L ∣ n}).card : ℕ) : ℝ) -
        (Y : ℝ) / ((M * L : ℕ) : ℝ)
      have habs_prod : |lam d₁ * lam d₂ * rem| ≤ 1 := by
        rw [abs_mul, abs_mul]
        have h12 : |lam d₁| * |lam d₂| ≤ 1 :=
          mul_le_one₀ (hlam_abs d₁ hd₁) (abs_nonneg _) (hlam_abs d₂ hd₂)
        exact mul_le_one₀ h12 (abs_nonneg _) herr
      have hle_prod : lam d₁ * lam d₂ * rem ≤ 1 := le_trans (le_abs_self _) habs_prod
      linarith
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          ((({n ∈ Finset.Ioc Y (2 * Y) | n ≡ r [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n}).card : ℕ) : ℝ)
        ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          (lam d₁ * lam d₂ * ((Y : ℝ) / ((M * Nat.lcm d₁ d₂ : ℕ) : ℝ)) + 1) :=
          Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hdiff d₁ hd₁ d₂ hd₂))
      _ = ((Y : ℝ) / (M : ℝ)) *
            (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) +
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          push_cast; ring
  have hDcard : ((D.card : ℕ) : ℝ) ≤ (z : ℝ) := by
    have : D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast (by simpa using this : D.card ≤ z)
  have herr_z : ∑ _d₁ ∈ D, ∑ _d₂ ∈ D, (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [sq]
    exact mul_le_mul hDcard hDcard (by positivity) (by positivity)
  calc ((P.card : ℕ) : ℝ) ≤ ∑ n ∈ A, (∑ d ∈ D with d ∣ n, lam d) ^ 2 := hP_le
    _ = _ := hexpand
    _ ≤ ((Y : ℝ) / (M : ℝ)) * (1 / G) + (z : ℝ) ^ 2 := by
        rw [← hquad]; linarith [hmain_bound, herr_z]
    _ = (Y : ℝ) / ((M : ℝ) * G) + (z : ℝ) ^ 2 := by ring

private lemma selberg_G_lower_bound_base {D z : ℕ} (hD : 0 < D) (hz : D ≤ z) :
    (((D.totient : ℕ) : ℝ) / (D : ℝ)) * Real.log (((z / D : ℕ) : ℝ) + 1) ≤
      ∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime D, ((d.totient : ℕ) : ℝ)⁻¹ := by
  classical
  set D₀ := {d ∈ Finset.Icc 1 z | Squarefree d ∧ d.Coprime D}
  set rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ ({n ∈ Finset.Icc 1 z | n.Coprime D}), rad n ∈ D₀ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hnpos : 0 < n := hn.1.1
    have hsf : Squarefree (rad n) := by
      have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert p s hps ih =>
          rw [Finset.prod_insert hps]
          have hpp := hs p (Finset.mem_insert_self p s)
          have hcop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
            (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hq))).mpr
              (fun he => hps (he ▸ hq))
          exact (Nat.squarefree_mul hcop).mpr
            ⟨hpp.squarefree, ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))⟩
      exact hind n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have hdvd : rad n ∣ n := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hnpos.ne']
      refine Finset.prod_dvd_prod_of_dvd id (fun p => p ^ n.factorization p) ?_
      intro p hp
      have h1 : 1 ≤ n.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) hnpos.ne').mp
          (Nat.dvd_of_mem_primeFactors hp)
      simpa using Nat.pow_dvd_pow p h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hnpos,
      le_trans (Nat.le_of_dvd hnpos hdvd) hn.1.2⟩, hsf, hn.2.coprime_dvd_left hdvd⟩
  -- Step 1: For each d ∈ D₀, ∑_{n ≤ z, rad n = d} n⁻¹ ≤ φ(d)⁻¹
  have hfiber : ∀ d ∈ D₀,
      ∑ n ∈ ({n ∈ Finset.Icc 1 z | n.Coprime D}) with rad n = d, (n : ℝ)⁻¹ ≤
      ((d.totient : ℕ) : ℝ)⁻¹ := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp hdm.1).1
    have hdsf : Squarefree d := hdm.2.1
    set S := d.primeFactors
    have hd_prod : ∏ p ∈ S, p = d := Nat.prod_primeFactors_of_squarefree hdsf
    -- Every n in the fiber has n = ∏_{p ∈ S} p ^ (1 + e_p) with e_p ≤ z
    have hsub_sum : ∑ n ∈ ({n ∈ Finset.Icc 1 z | n.Coprime D}) with rad n = d, (n : ℝ)⁻¹ ≤
        ∏ p ∈ S, ∑ k ∈ Finset.range z, ((p : ℝ)⁻¹) ^ (k + 1) := by
      rw [Finset.prod_sum]
      set F := {n ∈ ({n ∈ Finset.Icc 1 z | n.Coprime D}) | rad n = d}
      set idx : ℕ → (∀ p ∈ S, ℕ) := fun n p _ => n.factorization p - 1
      have hmaps : ∀ n ∈ F, idx n ∈ S.pi (fun _ => Finset.range z) := by
        intro n hn
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
        refine Finset.mem_pi.mpr fun p hp => ?_
        have hpf_eq : n.primeFactors = S := by
          have h1 : (rad n).primeFactors = n.primeFactors :=
            Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors hq)
          rw [← h1, hn.2]
        rw [← hpf_eq] at hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have h1 : 1 ≤ n.factorization p :=
          (Nat.Prime.dvd_iff_one_le_factorization hpp (Nat.pos_iff_ne_zero.mp hn.1.1.1)).mp
            (Nat.dvd_of_mem_primeFactors hp)
        have hlt : n.factorization p ≤ z := by
          have hpow : 2 ^ n.factorization p ≤ n :=
            le_trans (Nat.pow_le_pow_left hpp.two_le _)
              (Nat.le_of_dvd hn.1.1.1 (Nat.ordProj_dvd n p))
          have hlt2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
          have hnz : n ≤ z := hn.1.1.2
          omega
        exact Finset.mem_range.mpr (show n.factorization p - 1 < z by omega)
      have hval : ∀ n ∈ F, (n : ℝ)⁻¹ =
          ∏ p : S, ((p.1 : ℝ)⁻¹) ^ (idx n p.1 p.2 + 1) := by
        intro n hn
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
        have hpf_eq : n.primeFactors = S := by
          have h1 : (rad n).primeFactors = n.primeFactors :=
            Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors hq)
          rw [← h1, hn.2]
        have hn_eq : n = ∏ p ∈ S, p ^ (n.factorization p) := by
          rw [← hpf_eq]; exact (Nat.prod_factorization_pow_eq_self (Nat.pos_iff_ne_zero.mp
            hn.1.1.1)).symm
        have h1 : ∀ p (hp : p ∈ S), n.factorization p - 1 + 1 = n.factorization p := by
          intro p hp
          have hp' : p ∈ n.primeFactors := hpf_eq ▸ hp
          have hge := (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp')
            (Nat.pos_iff_ne_zero.mp hn.1.1.1)).mp (Nat.dvd_of_mem_primeFactors hp')
          omega
        rw [Finset.prod_coe_sort S (fun p => ((p : ℝ)⁻¹) ^ (n.factorization p - 1 + 1))]
        have hcongr : ∏ p ∈ S, ((p : ℝ)⁻¹) ^ (n.factorization p - 1 + 1) =
            ∏ p ∈ S, (((p ^ n.factorization p : ℕ) : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [h1 p hp, inv_pow, Nat.cast_pow]
        rw [hcongr, show (n : ℝ) = ∏ p ∈ S, ((p ^ n.factorization p : ℕ) : ℝ) by
          conv_lhs => rw [hn_eq]; rw [Nat.cast_prod]]
        rw [Finset.prod_inv_distrib]
      have hinj : Set.InjOn idx ↑F := by
        intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_coe] at hn₁ hn₂
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
        have hpf1 : n₁.primeFactors = S := by
          rw [← Nat.primeFactors_prod (s := n₁.primeFactors)
            (fun q hq => Nat.prime_of_mem_primeFactors hq)]
          exact congrArg Nat.primeFactors hn₁.2
        have hpf2 : n₂.primeFactors = S := by
          rw [← Nat.primeFactors_prod (s := n₂.primeFactors)
            (fun q hq => Nat.prime_of_mem_primeFactors hq)]
          exact congrArg Nat.primeFactors hn₂.2
        have he1 : n₁ = ∏ p ∈ S, p ^ n₁.factorization p := by
          rw [← hpf1]
          exact (Nat.prod_factorization_pow_eq_self (Nat.pos_iff_ne_zero.mp hn₁.1.1.1)).symm
        have he2 : n₂ = ∏ p ∈ S, p ^ n₂.factorization p := by
          rw [← hpf2]
          exact (Nat.prod_factorization_pow_eq_self (Nat.pos_iff_ne_zero.mp hn₂.1.1.1)).symm
        rw [he1, he2]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hfp : idx n₁ p hp = idx n₂ p hp := congrFun (congrFun heq p) hp
        have hg1 : 1 ≤ n₁.factorization p :=
          (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors (hpf1 ▸ hp))
            (Nat.pos_iff_ne_zero.mp hn₁.1.1.1)).mp (Nat.dvd_of_mem_primeFactors (hpf1 ▸ hp))
        have hg2 : 1 ≤ n₂.factorization p :=
          (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors (hpf2 ▸ hp))
            (Nat.pos_iff_ne_zero.mp hn₂.1.1.1)).mp (Nat.dvd_of_mem_primeFactors (hpf2 ▸ hp))
        simp only [idx] at hfp
        congr 1; omega
      calc ∑ n ∈ F, (n : ℝ)⁻¹
          = ∑ n ∈ F, ∏ p : S, ((p.1 : ℝ)⁻¹) ^ (idx n p.1 p.2 + 1) :=
            Finset.sum_congr rfl hval
        _ = ∑ f ∈ F.image idx,
            ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2 + 1) :=
            (Finset.sum_image
              (f := fun f : (a : ℕ) → a ∈ S → ℕ =>
                ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2 + 1)) hinj).symm
        _ ≤ ∑ f ∈ S.pi (fun _ => Finset.range z),
            ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2 + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ =>
                Finset.prod_nonneg (fun _ _ => by positivity))
    have hgeom : ∏ p ∈ S, ∑ k ∈ Finset.range z, ((p : ℝ)⁻¹) ^ (k + 1) ≤
        ((d.totient : ℕ) : ℝ)⁻¹ := by
      have htot : ((d.totient : ℕ) : ℝ)⁻¹ = ∏ p ∈ S, (((p - 1 : ℕ) : ℝ))⁻¹ := by
        have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
            (((∏ p ∈ s, p).totient : ℕ) : ℝ)⁻¹ = ∏ p ∈ s, (((p - 1 : ℕ) : ℝ))⁻¹ := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert p s hps ih =>
            have hpp := hs p (Finset.mem_insert_self p s)
            have hcop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
              (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hq))).mpr
                (fun he => hps (he ▸ hq))
            rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
              Nat.totient_prime hpp, Nat.cast_mul, mul_inv,
              ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
        rw [← hd_prod]
        exact hind S (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [htot]
      refine prod_le_prod_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
        fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        have : 1 ≤ p := by exact hpp.one_lt.le
        rw [Nat.cast_sub this, Nat.cast_one]
      have hgs : ∑ k ∈ Finset.range z, ((p : ℝ)⁻¹) ^ (k + 1) =
          (p : ℝ)⁻¹ * ((1 - ((p : ℝ)⁻¹) ^ z) / (1 - (p : ℝ)⁻¹)) := by
        have h1 : ∑ k ∈ Finset.range z, ((p : ℝ)⁻¹) ^ (k + 1) =
            (p : ℝ)⁻¹ * ∑ k ∈ Finset.range z, ((p : ℝ)⁻¹) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, geom_sum_eq hpinv.ne, ← neg_div_neg_eq]; ring
      rw [hgs, hp1]
      have hnum : 1 - ((p : ℝ)⁻¹) ^ z ≤ 1 := by
        have : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ z := by positivity
        linarith
      have hden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      calc (p : ℝ)⁻¹ * ((1 - ((p : ℝ)⁻¹) ^ z) / (1 - (p : ℝ)⁻¹))
          ≤ (p : ℝ)⁻¹ * (1 / (1 - (p : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hden.le) (by positivity)
        _ = ((p : ℝ) - 1)⁻¹ := by
            have hpr : (0 : ℝ) < p := by linarith
            have hp1r : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            field_simp
    exact le_trans hsub_sum hgeom
  have hstep1 : ∑ n ∈ Finset.Icc 1 z with n.Coprime D, (n : ℝ)⁻¹ ≤
      ∑ d ∈ D₀, ((d.totient : ℕ) : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    exact Finset.sum_le_sum hfiber
  -- Step 2: Block lower bound on ∑_{n ≤ z, n.Coprime D} n⁻¹
  set Q := z / D
  have hQpos : 1 ≤ Q := Nat.div_pos hz hD
  have hblocks : (((D.totient : ℕ) : ℝ) / (D : ℝ)) *
      ∑ k ∈ Finset.range Q, (((k + 1 : ℕ) : ℝ))⁻¹ ≤
      ∑ n ∈ Finset.Icc 1 z with n.Coprime D, (n : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    have hdisj : (↑(Finset.range Q) : Set ℕ).PairwiseDisjoint
        (fun k => {n ∈ Finset.Ioc (k * D) ((k + 1) * D) | n.Coprime D}) := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ + 1) * D ≤ k₂ * D := Nat.mul_le_mul_right D (by omega)
        omega
      · have : (k₂ + 1) * D ≤ k₁ * D := Nat.mul_le_mul_right D (by omega)
        omega
    have hsub : (Finset.range Q).biUnion
        (fun k => {n ∈ Finset.Ioc (k * D) ((k + 1) * D) | n.Coprime D}) ⊆
        {n ∈ Finset.Icc 1 z | n.Coprime D} := by
      intro n hn
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc,
        Finset.mem_Icc] at hn ⊢
      rcases hn with ⟨k, hk, ⟨hn1, hn2⟩, hcop⟩
      have hkz : (k + 1) * D ≤ z :=
        le_trans (Nat.mul_le_mul_right D (show k + 1 ≤ Q by omega)) (Nat.div_mul_le_self z D)
      exact ⟨⟨by omega, by omega⟩, hcop⟩
    have hper : ∀ k ∈ Finset.range Q,
        (((D.totient : ℕ) : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ))⁻¹ ≤
        ∑ n ∈ Finset.Ioc (k * D) ((k + 1) * D) with n.Coprime D, (n : ℝ)⁻¹ := by
      intro k _
      set B := {n ∈ Finset.Ioc (k * D) ((k + 1) * D) | n.Coprime D}
      have hBcard : B.card = D.totient := by
        rw [Nat.totient_eq_card_coprime]
        refine Finset.card_bij (fun n _ => n % D) ?_ ?_ ?_
        · intro n hn
          simp only [B, Finset.mem_filter] at hn
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hD),
            (by have hc := hn.2; rw [← Nat.mod_add_div n D, mul_comm D] at hc
                exact ((Nat.coprime_add_mul_right_left (n % D) D (n / D)).mp hc).symm)⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
          have hd1 := Nat.div_add_mod n₁ D
          have hd2 := Nat.div_add_mod n₂ D
          rw [heq] at hd1
          rcases eq_or_ne (n₁ / D) (n₂ / D) with hq | hq
          · rw [hq] at hd1; omega
          · exfalso
            rcases lt_or_gt_of_ne hq with hlt | hgt
            · have : D * (n₁ / D + 1) ≤ D * (n₂ / D) := Nat.mul_le_mul_left D (by omega)
              have : n₂ - n₁ ≥ D := by nlinarith
              have : (k + 1) * D = k * D + D := by ring
              omega
            · have : D * (n₂ / D + 1) ≤ D * (n₁ / D) := Nat.mul_le_mul_left D (by omega)
              have : n₁ - n₂ ≥ D := by nlinarith
              have : (k + 1) * D = k * D + D := by ring
              omega
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_range] at ha
          rcases eq_or_ne a 0 with rfl | ha0
          · refine ⟨(k + 1) * D, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by nlinarith, le_rfl⟩,
              ?_⟩, Nat.mul_mod_left (k + 1) D⟩
            have hD1 : D = 1 := Nat.coprime_zero_right _ |>.mp ha.2
            simp [hD1]
          · refine ⟨k * D + a, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by nlinarith⟩,
              ?_⟩, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha.1]⟩
            have hc : D.Coprime (a + k * D) :=
              (Nat.coprime_add_mul_right_right D a k).mpr ha.2
            rw [add_comm] at hc; exact hc.symm
      have hterm : ∀ n ∈ B, ((((k + 1) * D : ℕ) : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ := by
        intro n hn
        simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hn
        exact inv_anti₀ (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn.1.2)
      calc (((D.totient : ℕ) : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ))⁻¹
          = ((B.card : ℕ) : ℝ) * ((((k + 1) * D : ℕ) : ℝ))⁻¹ := by
            rw [hBcard]; push_cast; field_simp
        _ = ∑ _n ∈ B, ((((k + 1) * D : ℕ) : ℝ))⁻¹ := by simp
        _ ≤ ∑ n ∈ B, (n : ℝ)⁻¹ := Finset.sum_le_sum hterm
    calc ∑ k ∈ Finset.range Q, (((D.totient : ℕ) : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ))⁻¹
        ≤ ∑ k ∈ Finset.range Q,
            ∑ n ∈ Finset.Ioc (k * D) ((k + 1) * D) with n.Coprime D, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum hper
      _ = ∑ n ∈ (Finset.range Q).biUnion
            (fun k => {n ∈ Finset.Ioc (k * D) ((k + 1) * D) | n.Coprime D}), (n : ℝ)⁻¹ :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ n ∈ Finset.Icc 1 z with n.Coprime D, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  -- Step 3: Harmonic sum lower bound ∑_{k < Q} (k + 1)⁻¹ ≥ log(Q + 1)
  have hharm : Real.log ((Q : ℝ) + 1) ≤ ∑ k ∈ Finset.range Q, (((k + 1 : ℕ) : ℝ))⁻¹ := by
    have hind : ∀ m : ℕ, Real.log ((m : ℝ) + 1) ≤
        ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ))⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep : Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤
            (((m + 1 : ℕ) : ℝ))⁻¹ := by
          have hq : (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) = 1 + (((m + 1 : ℕ) : ℝ))⁻¹ := by
            push_cast; field_simp
          have hpos1 : (0 : ℝ) < 1 + (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
          rw [← Real.log_div (by positivity) hm1.ne', hq]
          linarith [Real.log_le_sub_one_of_pos hpos1]
        linarith
    exact hind Q
  exact le_trans (le_trans (mul_le_mul_of_nonneg_left hharm (by positivity)) hblocks) hstep1

private lemma selberg_G_drop_prime {D p z : ℕ} (hp : p.Prime) :
    (((p - 1 : ℕ) : ℝ) / (p : ℝ)) *
      (∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime D, ((d.totient : ℕ) : ℝ)⁻¹) ≤
    ∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime D ∧ p.Coprime d,
      ((d.totient : ℕ) : ℝ)⁻¹ := by
  classical
  set D₀ := {d ∈ Finset.Icc 1 z | Squarefree d ∧ d.Coprime D}
  set D₁ := {d ∈ Finset.Icc 1 z | Squarefree d ∧ d.Coprime D ∧ p.Coprime d}
  set G₁ := ∑ d ∈ D₁, ((d.totient : ℕ) : ℝ)⁻¹
  have hsplit : ∑ d ∈ D₀, ((d.totient : ℕ) : ℝ)⁻¹ =
      (∑ d ∈ D₀ with p.Coprime d, ((d.totient : ℕ) : ℝ)⁻¹) +
      (∑ d ∈ D₀ with ¬ p.Coprime d, ((d.totient : ℕ) : ℝ)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not D₀ (fun d => p.Coprime d) _).symm
  have h1 : {d ∈ D₀ | p.Coprime d} = D₁ := by
    ext d; simp [D₀, D₁, Finset.mem_filter, and_assoc]
  have h2 : ∑ d ∈ D₀ with ¬ p.Coprime d, ((d.totient : ℕ) : ℝ)⁻¹ ≤
      (((p - 1 : ℕ) : ℝ))⁻¹ * G₁ := by
    rw [Finset.mul_sum]
    have hmap : ∀ d ∈ ({d ∈ D₀ | ¬ p.Coprime d}), d / p ∈ D₁ := by
      intro d hd
      simp only [D₀, D₁, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      have hpd : p ∣ d := by
        by_contra hnd; exact hd.2 ((hp.coprime_iff_not_dvd).mpr hnd)
      set u := d / p
      have hdu : d = p * u := (Nat.mul_div_cancel' hpd).symm
      have hup : 0 < u := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hdu; have := hd.1.1.1; omega
      have hcpu : p.Coprime u := by
        rw [hdu] at hd; exact Nat.coprime_of_squarefree_mul hd.1.2.1
      have hule : u ≤ z := le_trans (Nat.div_le_self d p) hd.1.1.2
      have hud : u ∣ d := ⟨p, by rw [hdu, mul_comm]⟩
      exact ⟨⟨hup, hule⟩, hd.1.2.1.squarefree_of_dvd hud,
        hd.1.2.2.coprime_dvd_left hud, hcpu⟩
    have hval : ∀ d ∈ ({d ∈ D₀ | ¬ p.Coprime d}),
        ((d.totient : ℕ) : ℝ)⁻¹ = (((p - 1 : ℕ) : ℝ))⁻¹ * (((d / p).totient : ℕ) : ℝ)⁻¹ := by
      intro d hd
      simp only [D₀, Finset.mem_filter] at hd
      have hpd : p ∣ d := by
        by_contra hnd; exact hd.2 ((hp.coprime_iff_not_dvd).mpr hnd)
      have hdu : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
      have hcpu : p.Coprime (d / p) := by
        have hsf := hd.1.2.1; rw [hdu] at hsf; exact Nat.coprime_of_squarefree_mul hsf
      have htot : d.totient = (p - 1) * (d / p).totient := by
        conv_lhs => rw [hdu]; rw [Nat.totient_mul hcpu, Nat.totient_prime hp]
      rw [htot, Nat.cast_mul, mul_inv]
    have hinj : Set.InjOn (fun d => d / p) ↑({d ∈ D₀ | ¬ p.Coprime d}) := by
      intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      have hp1 : p ∣ d₁ := by by_contra h; exact hd₁.2 ((hp.coprime_iff_not_dvd).mpr h)
      have hp2 : p ∣ d₂ := by by_contra h; exact hd₂.2 ((hp.coprime_iff_not_dvd).mpr h)
      have heq' : d₁ / p = d₂ / p := heq
      rw [← Nat.mul_div_cancel' hp1, heq', Nat.mul_div_cancel' hp2]
    calc ∑ d ∈ D₀ with ¬ p.Coprime d, ((d.totient : ℕ) : ℝ)⁻¹
        = ∑ d ∈ D₀ with ¬ p.Coprime d,
            (((p - 1 : ℕ) : ℝ))⁻¹ * (((d / p).totient : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl hval
      _ = ∑ u ∈ ({d ∈ D₀ | ¬ p.Coprime d}).image (fun d => d / p),
            (((p - 1 : ℕ) : ℝ))⁻¹ * ((u.totient : ℕ) : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun u : ℕ =>
            (((p - 1 : ℕ) : ℝ))⁻¹ * ((u.totient : ℕ) : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ u ∈ D₁, (((p - 1 : ℕ) : ℝ))⁻¹ * ((u.totient : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => by positivity)
  have hle : ∑ d ∈ D₀, ((d.totient : ℕ) : ℝ)⁻¹ ≤
      ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * G₁ := by
    rw [hsplit, h1]
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have := hp.two_le; exact_mod_cast (show 0 < p - 1 by omega)
    have hcoeff : 1 + (((p - 1 : ℕ) : ℝ))⁻¹ = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      have hpc : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
        have := hp.two_le; exact_mod_cast (show p - 1 + 1 = p by omega)
      field_simp; linarith
    calc G₁ + ∑ d ∈ D₀ with ¬ p.Coprime d, ((d.totient : ℕ) : ℝ)⁻¹
        ≤ G₁ + (((p - 1 : ℕ) : ℝ))⁻¹ * G₁ := by linarith
      _ = (1 + (((p - 1 : ℕ) : ℝ))⁻¹) * G₁ := by ring
      _ = ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * G₁ := by rw [hcoeff]
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have := hp.two_le; exact_mod_cast (show 0 < p - 1 by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  calc (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ d ∈ D₀, ((d.totient : ℕ) : ℝ)⁻¹
      ≤ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * (((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * G₁) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = G₁ := by field_simp

/-- Uniform Selberg upper bound on dyadic block `(2 ^ (4 * m), 2 ^ (4 * m + 1)]` (or any
`(2 ^ n, 2 ^ (n + 1)]` with `z = 2 ^ (n / 4)`) for `q ≡ r₀ [MOD D]` and `q ≡ 1 [MOD p ^ e]`
(`e ∈ {1, 2}`, `p` prime not dividing `D`). -/
private lemma selberg_dyadic_prime_pow {D r₀ p e n : ℕ} (hD : 0 < D) (hp : p.Prime)
    (hpD : ¬ p ∣ D) (he : e = 1 ∨ e = 2) (hDn : D ^ 5 ≤ 2 ^ (n / 4)) (hn4 : 16 ≤ n) :
    ((({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) |
        q.Prime ∧ q ≡ r₀ [MOD D] ∧ q ≡ 1 [MOD p ^ e]}).card : ℕ) : ℝ) ≤
      (6 : ℝ) * ((2 ^ n : ℕ) : ℝ) /
        (((D.totient : ℕ) : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) *
          Real.log ((2 ^ n : ℕ) : ℝ)) +
      ((2 ^ (2 * (n / 4)) : ℕ) : ℝ) := by
  have hcop : D.Coprime (p ^ e) := ((hp.coprime_iff_not_dvd).mpr hpD).symm.pow_right e
  set cr := Nat.chineseRemainder hcop r₀ 1
  have hfilt : {q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) |
      q.Prime ∧ q ≡ r₀ [MOD D] ∧ q ≡ 1 [MOD p ^ e]} =
      {q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | q.Prime ∧ q ≡ cr.val [MOD (D * p ^ e)]} := by
    ext q
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _ _
    constructor
    · rintro ⟨h1, h2⟩
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨h1.trans cr.prop.1.symm, h2.trans cr.prop.2.symm⟩
    · intro h
      have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr h
      exact ⟨h1.trans cr.prop.1, h2.trans cr.prop.2⟩
  rw [hfilt]
  set z := 2 ^ (n / 4)
  have hz1 : 1 ≤ z := Nat.one_le_two_pow
  have hzY : z ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 4)
  have hM : 0 < D * p ^ e := Nat.mul_pos hD (Nat.pow_pos hp.pos)
  have hsieve := selberg_sieve_dyadic (r := cr.val) hM hz1 hzY
  have hD_le_z : D ≤ z := le_trans (by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 5 := Nat.pow_le_pow_right hD (by omega)) hDn
  have he_pos : 1 ≤ e := by rcases he with rfl | rfl <;> omega
  have hDset : {d ∈ Finset.Icc 1 z | Squarefree d ∧ d.Coprime (D * p ^ e)} =
      {d ∈ Finset.Icc 1 z | Squarefree d ∧ d.Coprime D ∧ p.Coprime d} := by
    ext d
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _ _
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega : 0 < e)]
    exact and_congr_right fun _ => Nat.coprime_comm
  rw [hDset] at hsieve
  have hGlow : (((p - 1 : ℕ) : ℝ) / (p : ℝ)) *
      ((((D.totient : ℕ) : ℝ) / (D : ℝ)) * Real.log (((z / D : ℕ) : ℝ) + 1)) ≤
      ∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime D ∧ p.Coprime d,
        ((d.totient : ℕ) : ℝ)⁻¹ :=
    le_trans (mul_le_mul_of_nonneg_left (selberg_G_lower_bound_base hD hD_le_z) (by positivity))
      (selberg_G_drop_prime hp)
  -- Lower bound log(z / D + 1) ≥ (1 / 6) * log(2 ^ n)
  have hlog : Real.log ((2 ^ n : ℕ) : ℝ) / 6 ≤ Real.log (((z / D : ℕ) : ℝ) + 1) := by
    have hzD : (z : ℝ) / (D : ℝ) < ((z / D : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by exact_mod_cast hD)]
      have h1 := Nat.div_add_mod z D
      have h2 := Nat.mod_lt z hD
      have hlt : z < (z / D + 1) * D := by
        have : (z / D + 1) * D = D * (z / D) + D := by ring
        omega
      exact_mod_cast hlt
    have hD5 : (D : ℝ) ^ 5 ≤ (z : ℝ) := by exact_mod_cast hDn
    have hpow : (z : ℝ) ^ 4 ≤ ((z : ℝ) / (D : ℝ)) ^ 5 := by
      have hDr : (0 : ℝ) < D := by exact_mod_cast hD
      rw [div_pow, le_div_iff₀ (pow_pos hDr 5)]
      calc (z : ℝ) ^ 4 * (D : ℝ) ^ 5 ≤ (z : ℝ) ^ 4 * (z : ℝ) :=
            mul_le_mul_of_nonneg_left hD5 (by positivity)
        _ = (z : ℝ) ^ 5 := by ring
    have hlog1 : (4 : ℝ) * Real.log (z : ℝ) ≤ (5 : ℝ) * Real.log (((z / D : ℕ) : ℝ) + 1) := by
      have h1 : Real.log ((z : ℝ) ^ 4) ≤ Real.log (((z : ℝ) / (D : ℝ)) ^ 5) :=
        Real.log_le_log (by positivity) hpow
      have h2 : Real.log ((z : ℝ) / (D : ℝ)) ≤ Real.log (((z / D : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) hzD.le
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hn_le : (n : ℝ) ≤ (24 : ℝ) / 5 * ((n / 4 : ℕ) : ℝ) := by
      have hle : 5 * n ≤ 24 * (n / 4) := by omega
      have hr : (5 : ℝ) * (n : ℝ) ≤ 24 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz : Real.log (z : ℝ) = ((n / 4 : ℕ) : ℝ) * Real.log 2 := by
      simp [z, Nat.cast_pow, Real.log_pow]
    have hlogY : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
      simp [Nat.cast_pow, Real.log_pow]
    rw [hlogY]
    rw [hlogz] at hlog1
    nlinarith
  have hMG : (((D.totient : ℕ) : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) *
      Real.log ((2 ^ n : ℕ) : ℝ)) / 6 ≤
      ((D * p ^ e : ℕ) : ℝ) *
        (∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime D ∧ p.Coprime d,
          ((d.totient : ℕ) : ℝ)⁻¹) := by
    have hpe : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * (p : ℝ) := by
      rcases he with rfl | rfl <;> simp [sq]
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hstep1 : (((p - 1 : ℕ) : ℝ) / (p : ℝ)) *
        ((((D.totient : ℕ) : ℝ) / (D : ℝ)) * (Real.log ((2 ^ n : ℕ) : ℝ) / 6)) ≤
        ∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime D ∧ p.Coprime d,
          ((d.totient : ℕ) : ℝ)⁻¹ :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)) hGlow
    calc (((D.totient : ℕ) : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) *
            Real.log ((2 ^ n : ℕ) : ℝ)) / 6
        = ((D * p ^ e : ℕ) : ℝ) * ((((p - 1 : ℕ) : ℝ) / (p : ℝ)) *
            ((((D.totient : ℕ) : ℝ) / (D : ℝ)) * (Real.log ((2 ^ n : ℕ) : ℝ) / 6))) := by
          push_cast; rw [hpe]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep1 (by positivity)
  have hpos_lhs : 0 < (((D.totient : ℕ) : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) *
      Real.log ((2 ^ n : ℕ) : ℝ)) / 6 := by
    have hdt : 0 < D.totient := Nat.totient_pos.mpr hD
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hly : 0 < Real.log ((2 ^ n : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < 2 ^ n by
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)))
    have hd1 : (0 : ℝ) < ((D.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
    have hd2 : (0 : ℝ) < ((p ^ (e - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hp.pos
    have hd3 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
    exact div_pos (mul_pos (mul_pos (mul_pos hd1 hd2) hd3) hly) (by norm_num)
  have hdiv : ((2 ^ n : ℕ) : ℝ) / (((D * p ^ e : ℕ) : ℝ) *
      (∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime D ∧ p.Coprime d,
        ((d.totient : ℕ) : ℝ)⁻¹)) ≤
      (6 : ℝ) * ((2 ^ n : ℕ) : ℝ) /
        (((D.totient : ℕ) : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) *
          Real.log ((2 ^ n : ℕ) : ℝ)) := by
    calc ((2 ^ n : ℕ) : ℝ) / _
        ≤ ((2 ^ n : ℕ) : ℝ) / ((((D.totient : ℕ) : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) *
            ((p - 1 : ℕ) : ℝ) * Real.log ((2 ^ n : ℕ) : ℝ)) / 6) :=
          div_le_div_of_nonneg_left (by positivity) hpos_lhs hMG
      _ = _ := by ring
  have hz2 : (z : ℝ) ^ 2 = ((2 ^ (2 * (n / 4)) : ℕ) : ℝ) := by
    simp only [z, Nat.cast_pow, ← pow_mul, mul_comm 2 (n / 4)]
  linarith

/-- Quantitative Dirichlet prime L-series lower bound: for coprime `r₀` and `D ≥ 1`, there exists
`C` such that `(φ(D))⁻¹ / (x - 1) - C ≤ ∑'_{q prime, q ≡ r₀ [MOD D]} log q / q ^ x` for all
`x ∈ (1, 2]`. -/
private lemma dirichlet_prime_lseries_lower {D r₀ : ℕ} (hD : 0 < D) (hcop : r₀.Coprime D) :
    ∃ C : ℝ, ∀ x : ℝ, 1 < x → x ≤ 2 →
      (((D.totient : ℕ) : ℝ))⁻¹ / (x - 1) - C ≤
        ∑' q : ℕ, if q.Prime ∧ q ≡ r₀ [MOD D] then Real.log (q : ℝ) / (q : ℝ) ^ x else 0 := by
  have hD_inst : NeZero D := ⟨hD.ne'⟩
  set a : ZMod D := (r₀ : ZMod D)
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime r₀ D).mpr hcop
  obtain ⟨C₁, hC₁⟩ :=
    @ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound D hD_inst a ha
  have hnonp := @ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div D a
  set C₂ : ℝ := ∑' n : ℕ,
    (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  refine ⟨C₁ + C₂, fun x hx1 hx2 => ?_⟩
  have hsum_all : Summable fun n : ℕ =>
      ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
        (by exact_mod_cast hx1)
  have hnn : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt.residueClass a n :=
    ArithmeticFunction.vonMangoldt.residueClass_nonneg a
  have hnonp_x : Summable fun n : ℕ =>
      (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt.residueClass a n) /
        (n : ℝ) ^ x :=
    hsum_all.of_nonneg_of_le (fun n => by split_ifs <;> positivity [hnn n])
      (fun n => by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs <;> [exact hnn n; exact le_rfl])
  have hpr_x : Summable fun n : ℕ =>
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x :=
    hsum_all.of_nonneg_of_le (fun n => by split_ifs <;> positivity [hnn n])
      (fun n => by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs <;> [exact le_rfl; exact hnn n])
  have hsplit : (∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) =
      (∑' n : ℕ, (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) /
        (n : ℝ) ^ x) +
      (∑' n : ℕ, (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt.residueClass a n) /
        (n : ℝ) ^ x) := by
    rw [← hpr_x.tsum_add hnonp_x]
    refine tsum_congr fun n => ?_
    split_ifs <;> simp
  have hnonp_le : (∑' n : ℕ,
      (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt.residueClass a n) /
        (n : ℝ) ^ x) ≤ C₂ := by
    refine hnonp_x.tsum_le_tsum (fun n => ?_) hnonp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · split_ifs
      · simp
      · refine div_le_div_of_nonneg_left (hnn n) (by exact_mod_cast Nat.pos_of_ne_zero hn) ?_
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hx1.le
  have hcongr : (∑' n : ℕ,
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x) =
      ∑' q : ℕ, if q.Prime ∧ q ≡ r₀ [MOD D] then Real.log (q : ℝ) / (q : ℝ) ^ x else 0 := by
    refine tsum_congr fun q => ?_
    by_cases hqp : q.Prime
    · have hmod : ((q : ZMod D) = a) ↔ q ≡ r₀ [MOD D] := by
        simp [a, ZMod.natCast_eq_natCast_iff]
      simp only [hqp, ↓reduceIte, true_and, ArithmeticFunction.vonMangoldt.residueClass]
      by_cases hm : q ≡ r₀ [MOD D]
      · have hza : q ∈ {n : ℕ | (n : ZMod D) = a} := hmod.mpr hm
        simp [hm, Set.indicator_of_mem hza, ArithmeticFunction.vonMangoldt_apply_prime hqp]
      · have hza : q ∉ {n : ℕ | (n : ZMod D) = a} := fun h => hm (hmod.mp h)
        simp [hm, Set.indicator_of_notMem hza]
    · simp [hqp]
  have hlow := hC₁ (Set.mem_Ioc.mpr ⟨hx1, hx2⟩)
  rw [← hcongr]
  linarith

private lemma sum_inv_mul_pred_gt (L : ℕ) (hL : 1 ≤ L) :
    ∀ B : ℕ, ∑ p ∈ Finset.Ioc L B, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ 1 / (L : ℝ) := by
  intro B
  rcases le_or_gt B L with hBL | hLB
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hLB.le
  induction k with
  | zero => simp
  | succ k ih =>
    have hIoc : Finset.Ioc L (L + (k + 1)) = insert (L + k + 1) (Finset.Ioc L (L + k)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : L + k + 1 ∉ Finset.Ioc L (L + k) := by simp
    -- Handle directly by telescoping induction on k: sum = 1/L - 1/(L+k)
    clear ih hIoc hnot
    have htel : ∀ m : ℕ,
        ∑ p ∈ Finset.Ioc L (L + m), (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) =
        1 / (L : ℝ) - 1 / ((L + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.add_succ, Finset.sum_Ioc_succ_top (by omega), ihm]
        have h1 : ((L + m + 1 - 1 : ℕ) : ℝ) = ((L + m : ℕ) : ℝ) := by
          exact_mod_cast (show L + m + 1 - 1 = L + m by omega)
        rw [h1]
        have ha : (0 : ℝ) < ((L + m : ℕ) : ℝ) := by positivity
        have hb : (0 : ℝ) < ((L + m + 1 : ℕ) : ℝ) := by positivity
        push_cast
        field_simp
        ring
    rw [htel (k + 1)]
    have : (0 : ℝ) ≤ 1 / ((L + (k + 1) : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_inv_sq_gt {L B : ℕ} (hL : 1 ≤ L) :
    ∑ p ∈ Finset.Ioc L B, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
  calc ∑ p ∈ Finset.Ioc L B, (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ p ∈ Finset.Ioc L B, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpL : L < p := (Finset.mem_Ioc.mp hp).1
        have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < p - 1 by omega)
        have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show p - 1 ≤ p by omega)
        have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hpr hp1) ?_
        rw [sq]; exact mul_le_mul_of_nonneg_left hle hpr.le
    _ ≤ 1 / (L : ℝ) := sum_inv_mul_pred_gt L hL B

private lemma two_div_three_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h3 : Real.exp ((2 : ℝ) / 3) < 2 := by
    by_contra hge
    have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp ((2 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (le_of_not_gt hge) 3
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add] at hpow; nlinarith
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h3.le

private lemma geom_two_rpow_tsum_le {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) :
    (∑' n : ℕ, ((2 : ℝ) ^ (-(x - 1))) ^ n) ≤ (3 : ℝ) / (x - 1) := by
  set r : ℝ := (2 : ℝ) ^ (-(x - 1))
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [tsum_geometric_of_lt_one hr_nn hr_lt]
  -- Since r = exp(-(x - 1) * log 2) and 0 < (x - 1) * log 2 ≤ log 2 < 1:
  -- 1 / (1 - r) ≤ 3 / (x - 1)  ↔  x - 1 ≤ 3 * (1 - r)
  rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
  have h1 : 1 + (x - 1) * Real.log 2 ≤ (2 : ℝ) ^ (x - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    linarith [Real.add_one_le_exp ((x - 1) * Real.log 2)]
  have hr_inv : r = ((2 : ℝ) ^ (x - 1))⁻¹ := Real.rpow_neg (by norm_num) (x - 1)
  have h2le : (2 : ℝ) ^ (x - 1) ≤ 2 := by
    calc (2 : ℝ) ^ (x - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (x - 1) := by positivity
  have h1mr : ((x - 1) * Real.log 2) / 2 ≤ 1 - r := by
    rw [hr_inv]
    have hsub : 1 - ((2 : ℝ) ^ (x - 1))⁻¹ = ((2 : ℝ) ^ (x - 1) - 1) / (2 : ℝ) ^ (x - 1) := by
      field_simp
    rw [hsub]
    calc ((x - 1) * Real.log 2) / 2 ≤ ((2 : ℝ) ^ (x - 1) - 1) / 2 := by linarith
      _ ≤ ((2 : ℝ) ^ (x - 1) - 1) / (2 : ℝ) ^ (x - 1) :=
          div_le_div_of_nonneg_left (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
            h2pos h2le
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    -- log 2 > 0.6931 > 2/3 = 0.6667 (since exp(2/3) < 2, i.e. exp(2) < 8; or 1 - log 2)
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ),
      Real.exp_one_gt_d9]
    have h8 : Real.exp 2 < (8 : ℝ) := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have he0 : 0 < Real.exp 1 := Real.exp_pos 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have h3 : Real.exp ((2 : ℝ) / 3) < 2 := by
      by_contra hge
      have h2le' : (2 : ℝ) ≤ Real.exp ((2 : ℝ) / 3) := le_of_not_gt hge
      have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp ((2 : ℝ) / 3)) ^ 3 := by gcongr
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr h3.le
  have hxpos : 0 < x - 1 := by linarith
  have : (x - 1) / 3 ≤ ((x - 1) * Real.log 2) / 2 := by nlinarith
  have hfin : (x - 1) / 3 ≤ 1 - r := le_trans this h1mr
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Existence of arbitrarily large good primes in a prescribed progression.** Let `t ≥ 1`,
`L₀ = 20000 * t`, and let `D ≥ 1` be divisible by every prime `p ≤ L₀`. For any `r₀` coprime to
`D` and any bound `N`, there exists a prime `q > N` with `q ≡ r₀ [MOD D]`, no prime `p ∤ D`
satisfying `p ^ 2 ∣ (q - 1)`, and `∑_{p ∈ (q - 1).primeFactors, ¬ p ∣ D} (1 / p) ≤ 1 / (100 * t)`.
-/
private lemma dyadic_B2_weight_le {t D r₀ n : ℕ} (ht : 1 ≤ t) (hD : 0 < D)
    (hDL : ∀ p : ℕ, p.Prime → p ≤ 20000 * t → p ∣ D) (hn : 4 ≤ n)
    (hw_nn : 0 ≤ Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
    (hsel_one : ∀ p : ℕ, p.Prime → ¬ p ∣ D →
      ((({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) |
          (q.Prime ∧ q ≡ r₀ [MOD D]) ∧ p ∣ q - 1}).card : ℕ) : ℝ) *
        (Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤
      (7 : ℝ) / (((D.totient : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) +
      (n : ℝ) / ((2 ^ (n / 4) : ℕ) : ℝ)) :
    ((((Finset.Ioc (2 ^ n) (2 * 2 ^ n)).filter (fun q : ℕ =>
        (q.Prime ∧ q ≡ r₀ [MOD D]) ∧ (1 : ℝ) / ((200 * t : ℕ) : ℝ) <
          ∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D ∧ p ≤ 2 ^ (n / 4),
            (1 : ℝ) / (p : ℝ))).card : ℕ) : ℝ) *
      (Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤
    ((200 * t : ℕ) : ℝ) * ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * ((20000 * t : ℕ) : ℝ)) +
      (7 : ℝ) / ((n : ℝ) ^ 2) + (2 : ℝ) * (n : ℝ) ^ 2 / ((2 ^ (n / 4) : ℕ) : ℝ)) := by
  classical
  set L₀ := 20000 * t
  have hL₀ : 1 ≤ L₀ := by omega
  have hn1 : 1 ≤ n := by omega
  have hdt_pos : (0 : ℝ) < ((D.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
  set Y := 2 ^ n
  set z := 2 ^ (n / 4)
  set w : ℝ := Real.log ((2 * Y : ℕ) : ℝ) / (Y : ℝ)
  set All : ℕ → Prop := fun q => q.Prime ∧ q ≡ r₀ [MOD D]
  set B2 := {q ∈ Finset.Ioc Y (2 * Y) |
    All q ∧ (1 : ℝ) / ((200 * t : ℕ) : ℝ) <
      ∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D ∧ p ≤ z, (1 : ℝ) / (p : ℝ)}
  set Pz := {p ∈ Finset.Ioc L₀ z | p.Prime ∧ ¬ p ∣ D}
  have hmarkov : ((B2.card : ℕ) : ℝ) * w ≤ ((200 * t : ℕ) : ℝ) *
      ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
        (((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ) * w) := by
    have h1 : ((B2.card : ℕ) : ℝ) * ((1 : ℝ) / ((200 * t : ℕ) : ℝ)) ≤
        ∑ q ∈ Finset.Ioc Y (2 * Y) with All q,
          ∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D ∧ p ≤ z, (1 : ℝ) / (p : ℝ) := by
      calc ((B2.card : ℕ) : ℝ) * ((1 : ℝ) / ((200 * t : ℕ) : ℝ))
          = ∑ _q ∈ B2, (1 : ℝ) / ((200 * t : ℕ) : ℝ) := by simp
        _ ≤ ∑ q ∈ B2, ∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D ∧ p ≤ z, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun q hq => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩)
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    have hswap : (∑ q ∈ Finset.Ioc Y (2 * Y) with All q,
        ∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D ∧ p ≤ z, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
          ((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ) := by
      have hrew : ∀ q ∈ ({q ∈ Finset.Ioc Y (2 * Y) | All q}),
          (∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D ∧ p ≤ z, (1 : ℝ) / (p : ℝ)) =
          ∑ p ∈ Pz, if p ∣ q - 1 then (1 : ℝ) / (p : ℝ) else 0 := by
        intro q hq
        have hqp := (Finset.mem_filter.mp hq).2.1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Pz, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hpp, hpd, _⟩, hpD, hpz⟩
          have hpL : L₀ < p := by by_contra hle; exact hpD (hDL p hpp (by omega))
          exact ⟨⟨⟨hpL, hpz⟩, hpp, hpD⟩, hpd⟩
        · rintro ⟨⟨⟨_, hpz⟩, hpp, hpD⟩, hpd⟩
          exact ⟨⟨hpp, hpd, by have := hqp.two_le; omega⟩, hpD, hpz⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.filter_filter]
    rw [hswap] at h1
    have htpos : (0 : ℝ) < ((200 * t : ℕ) : ℝ) := by positivity
    have h2 : ((B2.card : ℕ) : ℝ) ≤ ((200 * t : ℕ) : ℝ) *
        ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
          ((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 htpos.le
      have hcan : ((200 * t : ℕ) : ℝ) * (((B2.card : ℕ) : ℝ) *
          ((1 : ℝ) / ((200 * t : ℕ) : ℝ))) = ((B2.card : ℕ) : ℝ) := by
        rw [mul_left_comm, one_div, mul_inv_cancel₀ htpos.ne', mul_one]
      linarith
    calc ((B2.card : ℕ) : ℝ) * w ≤
          (((200 * t : ℕ) : ℝ) * ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
            ((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ)) * w :=
          mul_le_mul_of_nonneg_right h2 hw_nn
      _ = ((200 * t : ℕ) : ℝ) * ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
            (((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ) * w) := by
          rw [mul_assoc, Finset.sum_mul]
          exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
  have hsel_sum : ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
      (((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ) * w) ≤
      (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) +
      (2 : ℝ) * (n : ℝ) ^ 2 / (z : ℝ) := by
    calc ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
          (((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ) * w)
        ≤ ∑ p ∈ Pz, ((1 : ℝ) / (p : ℝ)) *
          ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) + (n : ℝ) / (z : ℝ)) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (hsel_one p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)
            (by positivity)
      _ = ((7 : ℝ) / ((D.totient : ℕ) : ℝ)) *
            (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) +
          ((n : ℝ) / (z : ℝ)) * (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> (refine Finset.sum_congr rfl fun p _ => by ring)
      _ ≤ (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) +
          (2 : ℝ) * (n : ℝ) ^ 2 / (z : ℝ) := by
          refine add_le_add ?_ ?_
          · have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset (fun p : ℕ => p.Prime ∧ ¬ p ∣ D) (Finset.Ioc L₀ z))
              (fun _ _ _ => by positivity))
              (sum_inv_mul_pred_gt L₀ hL₀ z)
            calc ((7 : ℝ) / ((D.totient : ℕ) : ℝ)) * _
                ≤ ((7 : ℝ) / ((D.totient : ℕ) : ℝ)) * (1 / (L₀ : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = _ := by ring
          · -- Crude bound ∑_{p ∈ Ioc L₀ z} 1/p ≤ 1 + log z ≤ 2 * n
            have hlog_inv : ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ≤ (2 : ℝ) * (n : ℝ) := by
              have hsub : Pz ⊆ Finset.Icc 2 z := fun p hp => by
                have hm := Finset.mem_filter.mp hp
                exact Finset.mem_Icc.mpr ⟨hm.2.1.two_le, (Finset.mem_Ioc.mp hm.1).2⟩
              have hle1 : ∑ p ∈ Finset.Icc 2 z, (1 : ℝ) / (p : ℝ) ≤ Real.log (z : ℝ) := by
                have hind : ∀ m : ℕ, 1 ≤ m →
                    ∑ p ∈ Finset.Icc 2 m, (1 : ℝ) / (p : ℝ) ≤ Real.log (m : ℝ) := by
                  intro m hm
                  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
                  clear hm
                  induction k with
                  | zero => simp
                  | succ k ih =>
                    have hI : Finset.Icc 2 (1 + (k + 1)) =
                        insert (1 + k + 1) (Finset.Icc 2 (1 + k)) := by
                      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hI, Finset.sum_insert (by simp)]
                    have hstep : (1 : ℝ) / ((1 + k + 1 : ℕ) : ℝ) ≤
                        Real.log ((1 + (k + 1) : ℕ) : ℝ) - Real.log ((1 + k : ℕ) : ℝ) := by
                      have hpos : (0 : ℝ) < ((1 + k : ℕ) : ℝ) := by positivity
                      have hpos2 : (0 : ℝ) < ((1 + (k + 1) : ℕ) : ℝ) := by positivity
                      rw [← Real.log_div hpos2.ne' hpos.ne']
                      have hlog_inv' := Real.log_le_sub_one_of_pos
                        (div_pos hpos hpos2)
                      rw [Real.log_div hpos.ne' hpos2.ne'] at hlog_inv'
                      have hdiff : 1 - ((1 + k : ℕ) : ℝ) / ((1 + (k + 1) : ℕ) : ℝ) =
                          (1 : ℝ) / ((1 + k + 1 : ℕ) : ℝ) := by
                        have h1k : ((1 + (k + 1) : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
                        have h2k : ((1 + k + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
                        have h0k : ((1 + k : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
                        rw [h1k, h2k, h0k]; field_simp; ring
                      have hswap_lg : Real.log (((1 + k : ℕ) : ℝ) / ((1 + (k + 1) : ℕ) : ℝ)) =
                          -Real.log (((1 + (k + 1) : ℕ) : ℝ) / ((1 + k : ℕ) : ℝ)) := by
                        rw [Real.log_div hpos.ne' hpos2.ne',
                          Real.log_div hpos2.ne' hpos.ne']; ring
                      rw [Real.log_div hpos2.ne' hpos.ne'] at hswap_lg ⊢
                      linarith
                    linarith
                exact hind z Nat.one_le_two_pow
              have hlz : Real.log (z : ℝ) ≤ (2 : ℝ) * (n : ℝ) := by
                simp only [z, Nat.cast_pow, Real.log_pow]
                have hl2 : Real.log 2 ≤ 1 :=
                  le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
                have hnd : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 4
                nlinarith
              exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun _ _ _ => by positivity)) (le_trans hle1 hlz)
            calc ((n : ℝ) / (z : ℝ)) * (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ))
                ≤ ((n : ℝ) / (z : ℝ)) * ((2 : ℝ) * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_inv (by positivity)
              _ = (2 : ℝ) * (n : ℝ) ^ 2 / (z : ℝ) := by ring
  refine le_trans hmarkov (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have : (0 : ℝ) ≤ (7 : ℝ) / ((n : ℝ) ^ 2) := by positivity
  linarith

open scoped Classical in
private lemma dyadic_B1_weight_le {t D r₀ n : ℕ} {w : ℝ} (ht : 1 ≤ t) (hD : 0 < D)
    (hDL : ∀ p : ℕ, p.Prime → p ≤ 20000 * t → p ∣ D)
    (hn : 4 * (5 * D + 200 * t + 10) ≤ n) (hw_nn : 0 ≤ w)
    (hw_le : w ≤ (n : ℝ) / ((2 ^ n : ℕ) : ℝ))
    (hsel_sq : ∀ p : ℕ, p.Prime → ¬ p ∣ D →
      ((({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | (q.Prime ∧ q ≡ r₀ [MOD D]) ∧ p ^ 2 ∣ q - 1}).card :
        ℕ) : ℝ) * w ≤ (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) +
        (n : ℝ) / ((2 ^ (n / 4) : ℕ) : ℝ)) :
    ((({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | (q.Prime ∧ q ≡ r₀ [MOD D]) ∧
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ D ∧ p ^ 2 ∣ q - 1}).card : ℕ) : ℝ) * w ≤
      (7 : ℝ) / (((D.totient : ℕ) : ℝ) * ((20000 * t : ℕ) : ℝ)) +
      (3 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 4 / ((2 ^ (n / 4) : ℕ) : ℝ) := by
  classical
  set L₀ := 20000 * t
  have hL₀ : 1 ≤ L₀ := by omega
  have hn1 : 1 ≤ n := by omega
  set Y := 2 ^ n
  set z := 2 ^ (n / 4)
  set All : ℕ → Prop := fun q => q.Prime ∧ q ≡ r₀ [MOD D]
  set B1 := {q ∈ Finset.Ioc Y (2 * Y) | All q ∧ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ D ∧ p ^ 2 ∣ q - 1}
  have hdt_pos : (0 : ℝ) < ((D.totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hD
  set B1a := (Finset.Ioc L₀ (n ^ 3)).filter (fun p => p.Prime ∧ ¬ p ∣ D) |>.biUnion
    (fun p => {q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ^ 2 ∣ q - 1})
  set B1b := (Finset.Ioc (n ^ 3) (2 * Y)).filter (fun p => p.Prime ∧ ¬ p ∣ D) |>.biUnion
    (fun p => {q ∈ Finset.Ioc Y (2 * Y) | p ^ 2 ∣ q - 1})
  have hB1_sub : B1 ⊆ B1a ∪ B1b := by
    intro q hq
    simp only [B1, Finset.mem_filter, Finset.mem_Ioc] at hq
    rcases hq with ⟨⟨hq1, hq2⟩, hqA, p, hpp, hpD, hpsq⟩
    have hpL : L₀ < p := by by_contra hle; exact hpD (hDL p hpp (by omega))
    have hq1_pos : 0 < q - 1 := by have := hqA.1.two_le; omega
    have hp2Y : p ≤ 2 * Y := by
      have := Nat.le_of_dvd hq1_pos hpsq
      have : p ≤ p ^ 2 := Nat.le_self_pow (by omega) p
      omega
    by_cases hpn : p ≤ n ^ 3
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpL, hpn⟩, hpp, hpD⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq1, hq2⟩, hqA, hpsq⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp2Y⟩, hpp, hpD⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq1, hq2⟩, hpsq⟩⟩)
  set Pa := (Finset.Ioc L₀ (n ^ 3)).filter (fun p => p.Prime ∧ ¬ p ∣ D)
  have hB1a : ((B1a.card : ℕ) : ℝ) * w ≤
      (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) + (n : ℝ) ^ 4 / (z : ℝ) := by
    have hcb : ((B1a.card : ℕ) : ℝ) * w ≤
        ∑ p ∈ Pa, ((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ^ 2 ∣ q - 1}).card : ℕ) : ℝ) * w :=
          by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) hw_nn
    have hsum1 : ∑ p ∈ Pa,
        (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤
        (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) := by
      have h1 : ∑ p ∈ Pa, (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) =
          ((7 : ℝ) / ((D.totient : ℕ) : ℝ)) *
            ∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1]
      have h2 : ∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ 1 / (L₀ : ℝ) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)) (sum_inv_mul_pred_gt L₀ hL₀ (n ^ 3))
      calc ((7 : ℝ) / ((D.totient : ℕ) : ℝ)) * _
          ≤ ((7 : ℝ) / ((D.totient : ℕ) : ℝ)) * (1 / (L₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hPa_card : ((Pa.card : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
      have h1 : Pa.card ≤ (Finset.Ioc L₀ (n ^ 3)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Ioc L₀ (n ^ 3)).card ≤ n ^ 3 := by simp
      exact_mod_cast le_trans h1 h2
    have hsum2 : ∑ _p ∈ Pa, (n : ℝ) / (z : ℝ) ≤ (n : ℝ) ^ 4 / (z : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc ((Pa.card : ℕ) : ℝ) * ((n : ℝ) / (z : ℝ))
          ≤ (n : ℝ) ^ 3 * ((n : ℝ) / (z : ℝ)) :=
            mul_le_mul_of_nonneg_right hPa_card (by positivity)
        _ = (n : ℝ) ^ 4 / (z : ℝ) := by ring
    calc ((B1a.card : ℕ) : ℝ) * w
        ≤ ∑ p ∈ Pa, ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) +
            (n : ℝ) / (z : ℝ)) :=
          le_trans hcb (Finset.sum_le_sum fun p hp =>
            hsel_sq p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hsum1 hsum2
  have hB1b : ((B1b.card : ℕ) : ℝ) * w ≤ (3 : ℝ) / ((n : ℝ) ^ 2) := by
    set Pb := {p ∈ Finset.Ioc (n ^ 3) (Nat.sqrt (2 * Y)) | p.Prime ∧ ¬ p ∣ D}
    have htrim : B1b ⊆ Pb.biUnion
        (fun p => {q ∈ Finset.Ioc Y (2 * Y) | q ≡ 1 [MOD p ^ 2]}) := by
      intro q hq
      simp only [B1b, Pb, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
      rcases hq with ⟨p, ⟨⟨hp1, _⟩, hpp, hpD⟩, ⟨hq1, hq2⟩, hpsq⟩
      have hp_sq : p ≤ Nat.sqrt (2 * Y) := Nat.le_sqrt.mpr (by
        have hqpos : 0 < q - 1 := by omega
        have := Nat.le_of_dvd hqpos hpsq
        rw [← sq]; omega)
      exact ⟨p, ⟨⟨hp1, hp_sq⟩, hpp, hpD⟩, ⟨hq1, hq2⟩,
        ((Nat.modEq_iff_dvd' (by omega)).mpr hpsq).symm⟩
    have hper : ∀ p ∈ Pb,
        ((({q ∈ Finset.Ioc Y (2 * Y) | q ≡ 1 [MOD p ^ 2]}).card : ℕ) : ℝ) ≤
        (Y : ℝ) / ((p : ℝ) ^ 2) + 1 := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2.1
      have hc := card_modEq_Ioc_le (r := 1) (Nat.pow_pos hpp.pos : 0 < p ^ 2)
        (show Y ≤ 2 * Y by omega)
      have hsubY : 2 * Y - Y = Y := by omega
      rw [hsubY] at hc
      have hq : (((Y / p ^ 2 : ℕ) : ℝ)) ≤ (Y : ℝ) / ((p : ℝ) ^ 2) := by
        have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        rw [le_div_iff₀ (sq_pos_of_pos hpr)]
        exact_mod_cast Nat.div_mul_le_self Y (p ^ 2)
      have hcr : ((({q ∈ Finset.Ioc Y (2 * Y) | q ≡ 1 [MOD p ^ 2]}).card : ℕ) : ℝ) ≤
          ((Y / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      linarith
    have hcb : ((B1b.card : ℕ) : ℝ) ≤
        (Y : ℝ) / ((n : ℝ) ^ 3) + ((Nat.sqrt (2 * Y) : ℕ) : ℝ) := by
      calc ((B1b.card : ℕ) : ℝ)
          ≤ ∑ p ∈ Pb, ((({q ∈ Finset.Ioc Y (2 * Y) | q ≡ 1 [MOD p ^ 2]}).card : ℕ) : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card htrim) Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Pb, ((Y : ℝ) / ((p : ℝ) ^ 2) + 1) := Finset.sum_le_sum hper
        _ = (Y : ℝ) * (∑ p ∈ Pb, (1 : ℝ) / ((p : ℝ) ^ 2)) + ((Pb.card : ℕ) : ℝ) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
        _ ≤ (Y : ℝ) * (1 / ((n ^ 3 : ℕ) : ℝ)) + ((Nat.sqrt (2 * Y) : ℕ) : ℝ) := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
            · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
                (sum_inv_sq_gt (Nat.one_le_pow 3 n (by omega)))
            · have h1 : Pb.card ≤ (Finset.Ioc (n ^ 3) (Nat.sqrt (2 * Y))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
              have h2 : (Finset.Ioc (n ^ 3) (Nat.sqrt (2 * Y))).card ≤ Nat.sqrt (2 * Y) := by
                simp
              exact_mod_cast le_trans h1 h2
        _ = (Y : ℝ) / ((n : ℝ) ^ 3) + ((Nat.sqrt (2 * Y) : ℕ) : ℝ) := by
            push_cast; ring
    have hsqrt_le : ((Nat.sqrt (2 * Y) : ℕ) : ℝ) * ((n : ℝ) / (Y : ℝ)) ≤
        (2 : ℝ) / ((n : ℝ) ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      -- Squaring: (sqrt(2Y) * n^3)^2 ≤ 2Y * n^6 ≤ 4 * Y^2 ↔ n^6 ≤ 2 * 2^n (true for n ≥ 40!)
      have hn6 : n ^ 6 ≤ 2 * Y := by
        -- n ≥ 40: n ≤ 2 ^ (n / 7) so n ^ 6 ≤ 2 ^ (6 * (n / 7)) ≤ 2 ^ n ≤ 2 * Y
        have h40 : 40 ≤ n := by omega
        have hsub7 : ∀ k : ℕ, 40 ≤ k → k ^ 6 ≤ 2 ^ k := by
          intro k hk
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          clear hk
          induction m with
          | zero => norm_num
          | succ m ihm =>
            calc (40 + (m + 1)) ^ 6 ≤ 2 * (40 + m) ^ 6 := by
                  have h1 : (40 + m + 1) ^ 2 ≤ (40 + m) ^ 2 + 3 * (40 + m) := by nlinarith
                  -- (1 + 1/40)^6 < 1.16 < 2: (40*(a+1))^6 = (40a + 40)^6 ≤ (41a)^6 < 2*(40a)^6
                  have ha : 40 ≤ 40 + m := by omega
                  have h41 : 40 * (40 + (m + 1)) ≤ 41 * (40 + m) := by omega
                  have hp6 : (40 * (40 + (m + 1))) ^ 6 ≤ (41 * (40 + m)) ^ 6 :=
                    Nat.pow_le_pow_left h41 6
                  have hnum : (41 : ℕ) ^ 6 < 2 * (40 : ℕ) ^ 6 := by norm_num
                  have hpos6 : 0 < (40 + m) ^ 6 := by positivity
                  nlinarith [mul_pow 40 (40 + (m + 1)) 6, mul_pow 41 (40 + m) 6]
              _ ≤ 2 * 2 ^ (40 + m) := Nat.mul_le_mul_left 2 ihm
              _ = 2 ^ (40 + (m + 1)) := by ring
        exact le_trans (hsub7 n h40) (by omega)
      have hsq : (((Nat.sqrt (2 * Y) : ℕ) : ℝ) * (n : ℝ) ^ 3) ^ 2 ≤
        ((2 : ℝ) * (Y : ℝ)) ^ 2 := by
        have hs1 : ((Nat.sqrt (2 * Y) : ℕ) : ℝ) ^ 2 ≤ ((2 * Y : ℕ) : ℝ) := by
          rw [sq]; exact_mod_cast Nat.sqrt_le (2 * Y)
        have hs2 : (n : ℝ) ^ 6 ≤ (2 : ℝ) * (Y : ℝ) := by exact_mod_cast hn6
        push_cast at hs1
        calc (((Nat.sqrt (2 * Y) : ℕ) : ℝ) * (n : ℝ) ^ 3) ^ 2
            = ((Nat.sqrt (2 * Y) : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
          _ ≤ (2 * (Y : ℝ)) * (2 * (Y : ℝ)) :=
              mul_le_mul hs1 hs2 (by positivity) (by positivity)
          _ = ((2 : ℝ) * (Y : ℝ)) ^ 2 := by ring
      linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]
    calc ((B1b.card : ℕ) : ℝ) * w
        ≤ ((Y : ℝ) / ((n : ℝ) ^ 3) + ((Nat.sqrt (2 * Y) : ℕ) : ℝ)) * ((n : ℝ) / (Y : ℝ)) :=
          mul_le_mul hcb hw_le hw_nn (by positivity)
      _ = (1 : ℝ) / ((n : ℝ) ^ 2) +
          ((Nat.sqrt (2 * Y) : ℕ) : ℝ) * ((n : ℝ) / (Y : ℝ)) := by
          have hYr : (0 : ℝ) < Y := by positivity
          have hnr : (0 : ℝ) < n := by positivity
          rw [add_mul]; congr 1; field_simp
      _ ≤ (3 : ℝ) / ((n : ℝ) ^ 2) := by
          have : (1 : ℝ) / ((n : ℝ) ^ 2) + (2 : ℝ) / ((n : ℝ) ^ 2) =
            (3 : ℝ) / ((n : ℝ) ^ 2) := by ring
          linarith [hsqrt_le]
  have hcard_u : ((B1.card : ℕ) : ℝ) ≤ ((B1a.card : ℕ) : ℝ) + ((B1b.card : ℕ) : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hB1_sub) (Finset.card_union_le B1a B1b)
  calc ((B1.card : ℕ) : ℝ) * w ≤ (((B1a.card : ℕ) : ℝ) + ((B1b.card : ℕ) : ℝ)) * w :=
        mul_le_mul_of_nonneg_right hcard_u hw_nn
    _ = ((B1a.card : ℕ) : ℝ) * w + ((B1b.card : ℕ) : ℝ) * w := add_mul _ _ _
    _ ≤ ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) + (n : ℝ) ^ 4 / (z : ℝ)) +
          (3 : ℝ) / ((n : ℝ) ^ 2) := add_le_add hB1a hB1b
    _ = (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) +
          (3 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 4 / (z : ℝ) := by ring

open scoped Classical in
private lemma dyadic_bad_prime_weight_le {t D r₀ n : ℕ} (ht : 1 ≤ t) (hD : 0 < D)
    (hDL : ∀ p : ℕ, p.Prime → p ≤ 20000 * t → p ∣ D)
    (hn : 4 * (5 * D + 200 * t + 10) ≤ n) (hD5_in : D ^ 5 ≤ 2 ^ (n / 4))
    (htail_in : (4 : ℝ) / ((2 ^ (n / 4) : ℕ) : ℝ) ≤ (1 : ℝ) / ((200 * t : ℕ) : ℝ)) :
    ((((Finset.Ioc (2 ^ n) (2 * 2 ^ n)).filter (fun q : ℕ => (q.Prime ∧ q ≡ r₀ [MOD D]) ∧
        ¬ (q.Prime ∧ q ≡ r₀ [MOD D] ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ D → ¬ p ^ 2 ∣ q - 1) ∧
          (∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D, (1 : ℝ) / (p : ℝ)) ≤
            (1 : ℝ) / ((100 * t : ℕ) : ℝ)))).card : ℕ) : ℝ) *
      (Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤
    (1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ)) +
    (1400 * (t : ℝ) + 10) * (1 / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / ((2 : ℝ) ^ (n / 4))) := by
  classical
  set L₀ := 20000 * t
  have hL₀ : 1 ≤ L₀ := by omega
  set isGood : ℕ → Prop := fun q =>
    q.Prime ∧ q ≡ r₀ [MOD D] ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ D → ¬ p ^ 2 ∣ q - 1) ∧
    (∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D, (1 : ℝ) / (p : ℝ)) ≤
      (1 : ℝ) / ((100 * t : ℕ) : ℝ)
  set All : ℕ → Prop := fun q => q.Prime ∧ q ≡ r₀ [MOD D]
  set Bad : ℕ → Prop := fun q => All q ∧ ¬ isGood q
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  set Y := 2 ^ n
  set z := 2 ^ (n / 4)
  have hD5 : D ^ 5 ≤ z := hD5_in
  set B1 := {q ∈ Finset.Ioc Y (2 * Y) |
    All q ∧ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ D ∧ p ^ 2 ∣ q - 1}
  set B2 := {q ∈ Finset.Ioc Y (2 * Y) |
    All q ∧ (1 : ℝ) / ((200 * t : ℕ) : ℝ) <
      ∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D ∧ p ≤ z, (1 : ℝ) / (p : ℝ)}
  have hBad_sub : {q ∈ Finset.Ioc Y (2 * Y) | Bad q} ⊆ B1 ∪ B2 := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_union, Bad, All, isGood, B1, B2] at hq ⊢
    rcases hq with ⟨hqI, ⟨hqp, hqr⟩, hng⟩
    by_cases h1 : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ D ∧ p ^ 2 ∣ q - 1
    · exact Or.inl ⟨hqI, ⟨hqp, hqr⟩, h1⟩
    · right
      refine ⟨hqI, ⟨hqp, hqr⟩, ?_⟩
      have h1' : ∀ p : ℕ, p.Prime → ¬ p ∣ D → ¬ p ^ 2 ∣ q - 1 := fun p hp hd hs =>
        h1 ⟨p, hp, hd, hs⟩
      have hsum_gt : (1 : ℝ) / ((100 * t : ℕ) : ℝ) <
          ∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D, (1 : ℝ) / (p : ℝ) := by
        by_contra hle
        exact hng ⟨hqp, hqr, h1', le_of_not_gt hle⟩
      have hsp := (Finset.sum_filter_add_sum_filter_not
        ({p ∈ (q - 1).primeFactors | ¬ p ∣ D}) (fun p => p ≤ z)
        (fun p => (1 : ℝ) / (p : ℝ))).symm
      -- At most 4 primes p > z divide q - 1 (since z ^ 5 > 2 * Y ≥ q > q - 1)
      set Shi := {p ∈ ({p ∈ (q - 1).primeFactors | ¬ p ∣ D}) | ¬ p ≤ z}
      have hShi_card : Shi.card ≤ 4 := by
        by_contra hgt
        have h5 : 5 ≤ Shi.card := by omega
        have hprod_dvd : (∏ p ∈ Shi, p) ∣ q - 1 := by
          have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ q - 1) →
              (∏ p ∈ s, p) ∣ q - 1 := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert p s hps ih =>
              rw [Finset.prod_insert hps]
              have ⟨hpp, hpd⟩ := hs p (Finset.mem_insert_self p s)
              have hc : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
                (Nat.coprime_primes hpp (hs r (Finset.mem_insert_of_mem hr)).1).mpr
                  (fun he => hps (he ▸ hr))
              exact hc.mul_dvd_of_dvd_of_dvd hpd
                (ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)))
          exact hind Shi (fun p hp => by
            have hpf := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            exact ⟨Nat.prime_of_mem_primeFactors hpf, Nat.dvd_of_mem_primeFactors hpf⟩)
        have hq1_pos : 0 < q - 1 := by have := hqp.two_le; omega
        have hprod_le : ∏ p ∈ Shi, p ≤ 2 * Y :=
          le_trans (Nat.le_of_dvd hq1_pos hprod_dvd)
            (le_trans (Nat.sub_le q 1) (Finset.mem_Ioc.mp hqI).2)
        have hprod_ge : (z + 1) ^ 5 ≤ ∏ p ∈ Shi, p := by
          calc (z + 1) ^ 5 ≤ (z + 1) ^ Shi.card := Nat.pow_le_pow_right (by omega) h5
            _ = ∏ _p ∈ Shi, (z + 1) := (Finset.prod_const (z + 1)).symm
            _ ≤ ∏ p ∈ Shi, p := Finset.prod_le_prod' fun p hp => by
                have := (Finset.mem_filter.mp hp).2; omega
        have hz5 : 2 * Y < (z + 1) ^ 5 := by
          have hlt_exp : n + 1 < 5 * (n / 4) := by omega
          calc 2 * Y = 2 ^ (n + 1) := by simp [Y, pow_succ, mul_comm]
            _ ≤ 2 ^ (5 * (n / 4)) := Nat.pow_le_pow_right (by omega) hlt_exp.le
            _ = z ^ 5 := by simp [z, ← pow_mul, mul_comm 5]
            _ < (z + 1) ^ 5 := Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      have hShi_sum : ∑ p ∈ Shi, (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((200 * t : ℕ) : ℝ) := by
        calc ∑ p ∈ Shi, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Shi, (1 : ℝ) / (z : ℝ) := Finset.sum_le_sum fun p hp => by
              have hpz : z < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
              exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast
                hpz.le)
          _ = ((Shi.card : ℕ) : ℝ) / (z : ℝ) := by simp [div_eq_mul_inv]
          _ ≤ (4 : ℝ) / (z : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hShi_card) (by positivity)
          _ ≤ (1 : ℝ) / ((200 * t : ℕ) : ℝ) := htail_in
      have hfeq : {p ∈ ({p ∈ (q - 1).primeFactors | ¬ p ∣ D}) | p ≤ z} =
          {p ∈ (q - 1).primeFactors | ¬ p ∣ D ∧ p ≤ z} := by
        ext p; simp [Finset.mem_filter, and_assoc]
      rw [hfeq] at hsp
      have hhalf : (1 : ℝ) / ((100 * t : ℕ) : ℝ) =
          (1 : ℝ) / ((200 * t : ℕ) : ℝ) + (1 : ℝ) / ((200 * t : ℕ) : ℝ) := by
        have htpos : (0 : ℝ) < t := by exact_mod_cast ht
        push_cast; field_simp; ring
      linarith
  have hlog_ratio : Real.log ((2 * Y : ℕ) : ℝ) / Real.log (Y : ℝ) ≤ (7 : ℝ) / 6 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlY : Real.log (Y : ℝ) = (n : ℝ) * Real.log 2 := by
      simp [Y, Nat.cast_pow, Real.log_pow]
    have hl2Y : Real.log ((2 * Y : ℕ) : ℝ) = ((n : ℝ) + 1) * Real.log 2 := by
      have : 2 * Y = 2 ^ (n + 1) := by simp [Y, pow_succ, mul_comm]
      rw [this, Nat.cast_pow, Real.log_pow]; push_cast; ring
    rw [hlY, hl2Y, div_le_iff₀ (by positivity)]
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    nlinarith
  set w : ℝ := Real.log ((2 * Y : ℕ) : ℝ) / (Y : ℝ)
  have hw_nn : 0 ≤ w := by
    have hY1 : 1 ≤ Y := Nat.one_le_two_pow
    have : (1 : ℝ) ≤ ((2 * Y : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * Y by omega)
    exact div_nonneg (Real.log_nonneg this) (by positivity)
  have hw_le : w ≤ (n : ℝ) / (Y : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 2 * Y = 2 ^ (n + 1) := by simp [Y, pow_succ, mul_comm]
    rw [this, Nat.cast_pow, Real.log_pow]
    have hl2 : Real.log 2 ≤ 0.7 := le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    push_cast; nlinarith
  have hdt_pos : (0 : ℝ) < ((D.totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hD
  have hz2_w : ((2 ^ (2 * (n / 4)) : ℕ) : ℝ) * w ≤ (n : ℝ) / (z : ℝ) := by
    calc ((2 ^ (2 * (n / 4)) : ℕ) : ℝ) * w
        ≤ ((2 ^ (2 * (n / 4)) : ℕ) : ℝ) * ((n : ℝ) / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ (n : ℝ) / (z : ℝ) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hexp : 3 * (n / 4) ≤ n := by omega
          have hpow : 2 ^ (2 * (n / 4)) * z ≤ Y := by
            calc 2 ^ (2 * (n / 4)) * 2 ^ (n / 4) = 2 ^ (3 * (n / 4)) := by
                  rw [← pow_add]; congr 1; omega
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hexp
          have hpr : ((2 ^ (2 * (n / 4)) : ℕ) : ℝ) * (z : ℝ) ≤ (Y : ℝ) := by
            exact_mod_cast hpow
          nlinarith
  -- Helper: weighted Selberg bound for a single prime p ∤ D (e = 1 or 2)
  have hsel_one : ∀ p : ℕ, p.Prime → ¬ p ∣ D →
      ((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1}).card : ℕ) : ℝ) * w ≤
      (7 : ℝ) / (((D.totient : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) + (n : ℝ) / (z : ℝ) := by
    intro p hp hpD
    have hfeq : {q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ∣ q - 1} =
        {q ∈ Finset.Ioc Y (2 * Y) | q.Prime ∧ q ≡ r₀ [MOD D] ∧ q ≡ 1 [MOD p ^ 1]} := by
      ext q; simp only [Finset.mem_filter, All, pow_one, and_assoc, and_congr_right_iff]
      intro _ hqp _
      exact ⟨fun h => ((Nat.modEq_iff_dvd' hqp.one_lt.le).mpr h).symm,
        fun h => (Nat.modEq_iff_dvd' hqp.one_lt.le).mp h.symm⟩
    rw [hfeq]
    have hs := selberg_dyadic_prime_pow (r₀ := r₀) hD hp hpD (Or.inl rfl) hD5 (by omega)
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one] at hs
    have hmul := mul_le_mul_of_nonneg_right hs hw_nn
    rw [add_mul] at hmul
    have hmain : (6 : ℝ) * (Y : ℝ) /
        (((D.totient : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) * w ≤
        (7 : ℝ) / (((D.totient : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
      have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have := hp.two_le; exact_mod_cast (show 0 < p - 1 by omega)
      have hYr : (0 : ℝ) < Y := by positivity
      have heq : (6 : ℝ) * (Y : ℝ) /
          (((D.totient : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) * w =
          ((6 : ℝ) * (Real.log ((2 * Y : ℕ) : ℝ) / Real.log (Y : ℝ))) /
            (((D.totient : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
        simp only [w]; field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hsel_sq : ∀ p : ℕ, p.Prime → ¬ p ∣ D →
      ((({q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ^ 2 ∣ q - 1}).card : ℕ) : ℝ) * w ≤
      (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) +
      (n : ℝ) / (z : ℝ) := by
    intro p hp hpD
    have hfeq : {q ∈ Finset.Ioc Y (2 * Y) | All q ∧ p ^ 2 ∣ q - 1} =
        {q ∈ Finset.Ioc Y (2 * Y) | q.Prime ∧ q ≡ r₀ [MOD D] ∧ q ≡ 1 [MOD p ^ 2]} := by
      ext q; simp only [Finset.mem_filter, All, and_assoc, and_congr_right_iff]
      intro _ hqp _
      exact ⟨fun h => ((Nat.modEq_iff_dvd' hqp.one_lt.le).mpr h).symm,
        fun h => (Nat.modEq_iff_dvd' hqp.one_lt.le).mp h.symm⟩
    rw [hfeq]
    have hs := selberg_dyadic_prime_pow (r₀ := r₀) hD hp hpD (Or.inr rfl) hD5 (by omega)
    simp only [show 2 - 1 = 1 by omega, pow_one] at hs
    have hmul := mul_le_mul_of_nonneg_right hs hw_nn
    rw [add_mul] at hmul
    have hmain : (6 : ℝ) * (Y : ℝ) /
        (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) * w ≤
        (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
      have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have := hp.two_le; exact_mod_cast (show 0 < p - 1 by omega)
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hYr : (0 : ℝ) < Y := by positivity
      have heq : (6 : ℝ) * (Y : ℝ) /
          (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) * w =
          ((6 : ℝ) * (Real.log ((2 * Y : ℕ) : ℝ) / Real.log (Y : ℝ))) /
            (((D.totient : ℕ) : ℝ) * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
        simp only [w]; field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Bound B1.card * w: split at n ^ 3 (small p ≤ n ^ 3 via Selberg, large p > n ^ 3 trivial)
  have hB1 : ((B1.card : ℕ) : ℝ) * w ≤
      (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) +
      (3 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 4 / (z : ℝ) :=
    dyadic_B1_weight_le ht hD hDL hn hw_nn hw_le hsel_sq
  -- Bound B2.card * w via Markov's inequality + Selberg (e = 1) over L₀ < p ≤ z
  have hB2 : ((B2.card : ℕ) : ℝ) * w ≤
      ((200 * t : ℕ) : ℝ) * ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) +
        (7 : ℝ) / ((n : ℝ) ^ 2) + (2 : ℝ) * (n : ℝ) ^ 2 / (z : ℝ)) :=
    dyadic_B2_weight_le ht hD hDL hn4 hw_nn hsel_one
  -- Combine B1 and B2!
  have hcoeff : (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ)) +
      ((200 * t : ℕ) : ℝ) * ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ))) ≤
      (1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ)) := by
    have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hL_r : (L₀ : ℝ) = 20000 * (t : ℝ) := by simp [L₀]
    rw [hL_r]
    have htr_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hlhs : (7 : ℝ) / (((D.totient : ℕ) : ℝ) * (20000 * (t : ℝ))) +
        ((200 * t : ℕ) : ℝ) * ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * (20000 * (t : ℝ)))) =
        ((7 + 1400 * (t : ℝ)) / (20000 * (t : ℝ))) / ((D.totient : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [hlhs, show (1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ)) =
      ((1 : ℝ) / 9) / ((D.totient : ℕ) : ℝ) by ring]
    refine div_le_div_of_nonneg_right ?_ hdt_pos.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  -- Also bound n ^ 4 / z ≤ n ^ 2 / 2 ^ (n / 4) is NOT true, wait: bound n ^ 4 / z ≤ 4 * n ^ 2 /
  -- 2 ^ (n / 8)!
  -- Actually split n ^ 4 / 2 ^ (n / 4) ≤ 1 / n ^ 2 for n ≥ 40!! (40^6 = 4.096e9 > 2^10; check n
  -- ≥ 160: 160^6 = 1.67e13 > 2^40 = 1.09e12; n ≥ 200: 200^6 = 6.4e13 < 2^50 = 1.12e15!! And n₀ ≥
  -- 4*(200*1 + 10) = 840 >> 200!!)
  have hn4_z : (n : ℝ) ^ 4 / (z : ℝ) ≤ (1 : ℝ) / ((n : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hn800 : 800 ≤ n := by omega
    have hpow6 : n ^ 6 ≤ 2 ^ (n / 4) := by
      have hk : 200 ≤ n / 4 := by omega
      have h1 : n ≤ 4 * (n / 4) + 3 := by omega
      have h2 : ∀ m : ℕ, 200 ≤ m → (4 * m + 3) ^ 6 ≤ 2 ^ m := by
        intro m hm
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction j with
        | zero => norm_num
        | succ j ihj =>
          have hstep : (4 * (200 + (j + 1)) + 3) ^ 6 ≤ 2 * (4 * (200 + j) + 3) ^ 6 := by
            set a := 4 * (200 + j) + 3
            have ha : 803 ≤ a := by omega
            have hlin : 200 * (4 * (200 + (j + 1)) + 3) ≤ 201 * a := by omega
            have hp6 := Nat.pow_le_pow_left hlin 6
            have hnum : (201 : ℕ) ^ 6 < 2 * (200 : ℕ) ^ 6 := by norm_num
            set b := 4 * (200 + (j + 1)) + 3
            have h1' : 200 ^ 6 * b ^ 6 ≤ 201 ^ 6 * a ^ 6 := by
              rw [← mul_pow, ← mul_pow]; exact hp6
            have h2' : 201 ^ 6 * a ^ 6 ≤ 200 ^ 6 * (2 * a ^ 6) := by
              rw [show 200 ^ 6 * (2 * a ^ 6) = (2 * 200 ^ 6) * a ^ 6 by ring]
              exact Nat.mul_le_mul_right _ hnum.le
            exact Nat.le_of_mul_le_mul_left (le_trans h1' h2') (by norm_num)
          calc (4 * (200 + (j + 1)) + 3) ^ 6 ≤ 2 * (4 * (200 + j) + 3) ^ 6 := hstep
            _ ≤ 2 * 2 ^ (200 + j) := Nat.mul_le_mul_left 2 ihj
            _ = 2 ^ (200 + (j + 1)) := by ring
      exact le_trans (Nat.pow_le_pow_left h1 6) (h2 (n / 4) hk)
    have hr : (n : ℝ) ^ 6 ≤ (z : ℝ) := by exact_mod_cast hpow6
    calc (n : ℝ) ^ 4 * (n : ℝ) ^ 2 = (n : ℝ) ^ 6 := by ring
      _ ≤ (z : ℝ) := hr
  have hcard_bad : ((({q ∈ Finset.Ioc Y (2 * Y) | Bad q}).card : ℕ) : ℝ) ≤
      ((B1.card : ℕ) : ℝ) + ((B2.card : ℕ) : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hBad_sub) (Finset.card_union_le B1 B2)
  have hz_eq : (z : ℝ) = (2 : ℝ) ^ (n / 4) := by simp [z]
  have hnn_z : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4) := by positivity
  have hnn_n2 : (0 : ℝ) ≤ (1 : ℝ) / ((n : ℝ) ^ 2) := by positivity
  calc ((({q ∈ Finset.Ioc Y (2 * Y) | Bad q}).card : ℕ) : ℝ) * w
      ≤ ((B1.card : ℕ) : ℝ) * w + ((B2.card : ℕ) : ℝ) * w := by
        have := mul_le_mul_of_nonneg_right hcard_bad hw_nn; linarith
    _ ≤ (1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ)) +
        (1400 * (t : ℝ) + 10) * (1 / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4)) := by
        rw [hz_eq] at hB1 hB2 hn4_z
        have h200 : ((200 * t : ℕ) : ℝ) = (200 : ℝ) * (t : ℝ) := by push_cast; ring
        rw [h200] at hB2 hcoeff
        have htr : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have hB2' : ((B2.card : ℕ) : ℝ) * w ≤
            200 * (t : ℝ) * ((7 : ℝ) / (((D.totient : ℕ) : ℝ) * (L₀ : ℝ))) +
            1400 * (t : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2)) +
            400 * (t : ℝ) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4)) := by
          refine le_trans hB2 (le_of_eq (by ring))
        have h10a : 3 / ((n : ℝ) ^ 2) + 1 / ((n : ℝ) ^ 2) +
            1400 * (t : ℝ) * (1 / ((n : ℝ) ^ 2)) ≤
            (1400 * (t : ℝ) + 10) * (1 / ((n : ℝ) ^ 2)) := by
          rw [show 3 / ((n : ℝ) ^ 2) + 1 / ((n : ℝ) ^ 2) + 1400 * (t : ℝ) * (1 / ((n : ℝ) ^ 2)) =
            (1400 * (t : ℝ) + 4) * (1 / ((n : ℝ) ^ 2)) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) hnn_n2
        have h10b : 400 * (t : ℝ) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4)) ≤
            (1400 * (t : ℝ) + 10) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn_z
        rw [mul_add]
        linarith

private lemma exists_good_prime_in_ap {t D r₀ : ℕ} (ht : 1 ≤ t) (hD : 0 < D)
    (hDL : ∀ p : ℕ, p.Prime → p ≤ 20000 * t → p ∣ D) (hcop : r₀.Coprime D) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ q ≡ r₀ [MOD D] ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ D → ¬ p ^ 2 ∣ q - 1) ∧
      (∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D, (1 : ℝ) / (p : ℝ)) ≤
        (1 : ℝ) / ((100 * t : ℕ) : ℝ) := by
  classical
  set L₀ := 20000 * t
  have hL₀ : 1 ≤ L₀ := by omega
  set isGood : ℕ → Prop := fun q =>
    q.Prime ∧ q ≡ r₀ [MOD D] ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ D → ¬ p ^ 2 ∣ q - 1) ∧
    (∑ p ∈ (q - 1).primeFactors with ¬ p ∣ D, (1 : ℝ) / (p : ℝ)) ≤
      (1 : ℝ) / ((100 * t : ℕ) : ℝ)
  suffices hinf : {q : ℕ | isGood q}.Infinite by
    obtain ⟨q, hq, hgt⟩ := hinf.exists_gt N
    exact ⟨q, hgt, hq⟩
  by_contra hfin
  have hfin' : {q : ℕ | isGood q}.Finite := Set.not_infinite.mp hfin
  -- Choose dyadic cutoff n₀ large enough that D ^ 5 ≤ 2 ^ (n / 4) and 4 / 2 ^ (n / 4) ≤ 1 / (200*t)
  obtain ⟨n₀, hn₀_eq⟩ : ∃ n₀ : ℕ, n₀ = 4 * (5 * D + 200 * t + 10) := ⟨_, rfl⟩
  have hn₀_D : ∀ n : ℕ, n₀ ≤ n → D ^ 5 ≤ 2 ^ (n / 4) := by
    intro n hn
    have hk : 5 * D ≤ n / 4 := by omega
    calc D ^ 5 ≤ (2 ^ D) ^ 5 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5
      _ = 2 ^ (5 * D) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by omega) hk
  have hn₀_tail : ∀ n : ℕ, n₀ ≤ n →
      (4 : ℝ) / ((2 ^ (n / 4) : ℕ) : ℝ) ≤ (1 : ℝ) / ((200 * t : ℕ) : ℝ) := by
    intro n hn
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hk : 4 * (200 * t) ≤ 2 ^ (n / 4) := by
      have h1 : 200 * t + 4 ≤ n / 4 := by omega
      calc 4 * (200 * t) = 2 ^ 2 * (200 * t) := by norm_num
        _ ≤ 2 ^ 2 * 2 ^ (200 * t) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2 ^ (2 + 200 * t) := (pow_add 2 2 (200 * t)).symm
        _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hk
  -- Dyadic bad-set weight bound for every n ≥ n₀ and x ∈ (1, 2]
  set All : ℕ → Prop := fun q => q.Prime ∧ q ≡ r₀ [MOD D]
  set Bad : ℕ → Prop := fun q => All q ∧ ¬ isGood q
  have hdyadic : ∀ n : ℕ, n₀ ≤ n →
      ((({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | Bad q}).card : ℕ) : ℝ) *
        (Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤
      (1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ)) +
      (1400 * (t : ℝ) + 10) * (1 / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / ((2 : ℝ) ^ (n / 4))) :=
    fun n hn => dyadic_bad_prime_weight_le ht hD hDL (hn₀_eq ▸ hn) (hn₀_D n hn) (hn₀_tail n hn)
  -- Sum dyadic upper bound over all q and contradict dirichlet_prime_lseries_lower as x → 1⁺!
  obtain ⟨C₀, hC₀⟩ := dirichlet_prime_lseries_lower hD hcop
  set Sgood : Finset ℕ := hfin'.toFinset
  set Cgood : ℝ := ∑ q ∈ Sgood, Real.log (q : ℝ)
  set Cinit : ℝ := ∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ n₀), Real.log (q : ℝ)
  have hsum_err : Summable fun n : ℕ =>
      (1 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4) := by
    refine Summable.add ?_ ?_
    · simp [one_div]
    · have hdom : ∀ n : ℕ, n₀ ≤ n →
          (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4) ≤ (1 : ℝ) / ((n : ℝ) ^ 2) := by
        intro n hn
        have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hnr), one_mul]
        have hk : 200 ≤ n / 4 := by omega
        have h1 : n ^ 4 ≤ 2 ^ (n / 4) := by
          have hle : n ≤ 4 * (n / 4) + 3 := by omega
          have h2 : ∀ m : ℕ, 200 ≤ m → (4 * m + 3) ^ 4 ≤ 2 ^ m := by
            intro m hm
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
            clear hm
            induction j with
            | zero => norm_num
            | succ j ihj =>
              set a := 4 * (200 + j) + 3
              have hlin : 200 * (4 * (200 + (j + 1)) + 3) ≤ 201 * a := by omega
              have hp4 := Nat.pow_le_pow_left hlin 4
              have hnum : (201 : ℕ) ^ 4 < 2 * (200 : ℕ) ^ 4 := by norm_num
              have hap : 0 < a ^ 4 := by positivity
              have hstep : (4 * (200 + (j + 1)) + 3) ^ 4 ≤ 2 * a ^ 4 := by
                set b := 4 * (200 + (j + 1)) + 3
                have h1' : 200 ^ 4 * b ^ 4 ≤ 201 ^ 4 * a ^ 4 := by
                  calc 200 ^ 4 * b ^ 4 = (200 * b) ^ 4 := (mul_pow 200 b 4).symm
                    _ ≤ (201 * a) ^ 4 := hp4
                    _ = 201 ^ 4 * a ^ 4 := mul_pow 201 a 4
                have h2' : 201 ^ 4 * a ^ 4 ≤ 200 ^ 4 * (2 * a ^ 4) := by
                  rw [show 200 ^ 4 * (2 * a ^ 4) = (2 * 200 ^ 4) * a ^ 4 by ring]
                  exact Nat.mul_le_mul_right _ hnum.le
                exact Nat.le_of_mul_le_mul_left (le_trans h1' h2') (by norm_num)
              calc (4 * (200 + (j + 1)) + 3) ^ 4 ≤ 2 * a ^ 4 := hstep
                _ ≤ 2 * 2 ^ (200 + j) := Nat.mul_le_mul_left 2 ihj
                _ = 2 ^ (200 + (j + 1)) := by ring
          exact le_trans (Nat.pow_le_pow_left hle 4) (h2 (n / 4) hk)
        have hr : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (n / 4) := by exact_mod_cast h1
        calc (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 := by ring
          _ ≤ (2 : ℝ) ^ (n / 4) := hr
      have hmaj : Summable fun n : ℕ =>
          if n < n₀ then (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4) else (1 : ℝ) / ((n : ℝ) ^ 2) := by
        refine (((Real.summable_nat_pow_inv.mpr (by omega : 1 < 2)).congr
          (fun _ => (one_div _).symm)).indicator {n : ℕ | n₀ ≤ n}).congr_atTop ?_
        filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
        have hmem : n ∈ {m : ℕ | n₀ ≤ m} := hn
        simp [show ¬ n < n₀ by omega, Set.indicator_of_mem hmem]
      exact Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun n => by split_ifs with h <;> [exact le_rfl; exact hdom n (by omega)]) hmaj
  set Cerr : ℝ := (1400 * (t : ℝ) + 10) *
    ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4))
  -- For every x ∈ (1, 2], upper bound the full All-prime L-series by (1/(3*φ(D)))/(x-1) + Ctot
  have hupper : ∀ x : ℝ, 1 < x → x ≤ 2 →
      (∑' q : ℕ, if All q then Real.log (q : ℝ) / (q : ℝ) ^ x else 0) ≤
      (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / (x - 1) + (Cgood + Cinit + Cerr) := by
    intro x hx1 hx2
    set f : ℕ → ℝ := fun q => if All q then Real.log (q : ℝ) / (q : ℝ) ^ x else 0
    have hf_nn : ∀ q : ℕ, 0 ≤ f q := fun q => by
      simp only [f]; split_ifs with h
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)) (by positivity)
      · exact le_rfl
    have hf_fin : ∀ M : ℕ, ∑ q ∈ Finset.range M, f q ≤
        (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / (x - 1) + (Cgood + Cinit + Cerr) := by
      intro M
      set fbad : ℕ → ℝ := fun q =>
        if 2 ^ n₀ < q ∧ Bad q then Real.log (q : ℝ) / (q : ℝ) ^ x else 0
      have hpoint : ∀ q ∈ Finset.range M, f q ≤
          (if q ∈ Sgood then Real.log (q : ℝ) else 0) +
          (if q ∈ Finset.Icc 1 (2 ^ n₀) then Real.log (q : ℝ) else 0) + fbad q := by
        intro q _
        by_cases hA : All q
        · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hA.1.one_lt.le
          have hqx : (1 : ℝ) ≤ (q : ℝ) ^ x := Real.one_le_rpow hq1 (by linarith)
          have hfq_le : f q ≤ Real.log (q : ℝ) := by
            simp only [f, hA, ↓reduceIte]
            exact div_le_self (Real.log_nonneg hq1) hqx
          have hlq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
          by_cases hG : isGood q
          · have hmem : q ∈ Sgood := hfin'.mem_toFinset.mpr hG
            have hfb_nn : 0 ≤ fbad q := by
              simp only [fbad]; split_ifs <;> positivity
            have hi_nn : 0 ≤ (if q ∈ Finset.Icc 1 (2 ^ n₀) then Real.log (q : ℝ) else 0) := by
              split_ifs <;> linarith
            simp only [hmem, ↓reduceIte]; linarith
          · by_cases hle : q ≤ 2 ^ n₀
            · have hmem : q ∈ Finset.Icc 1 (2 ^ n₀) :=
                Finset.mem_Icc.mpr ⟨hA.1.pos, hle⟩
              have hg_nn : 0 ≤ (if q ∈ Sgood then Real.log (q : ℝ) else 0) := by
                split_ifs <;> linarith
              have hfb_nn : 0 ≤ fbad q := by simp only [fbad]; split_ifs <;> positivity
              simp only [hmem, ↓reduceIte]; linarith
            · have hfb : fbad q = f q := by
                have hB : Bad q := ⟨hA, hG⟩
                have hgt : 2 ^ n₀ < q := by omega
                simp [fbad, f, hgt, hB, hA]
              have hg_nn : 0 ≤ (if q ∈ Sgood then Real.log (q : ℝ) else 0) := by
                split_ifs <;> linarith
              have hi_nn : 0 ≤ (if q ∈ Finset.Icc 1 (2 ^ n₀) then Real.log (q : ℝ) else 0) := by
                split_ifs <;> linarith
              linarith
        · have h1 : 0 ≤ (if q ∈ Sgood then Real.log (q : ℝ) else 0) := by
            split_ifs with hs
            · have hG : isGood q := hfin'.mem_toFinset.mp hs
              exact Real.log_nonneg (by exact_mod_cast hG.1.one_lt.le)
            · exact le_rfl
          have h2 : 0 ≤ (if q ∈ Finset.Icc 1 (2 ^ n₀) then Real.log (q : ℝ) else 0) := by
            split_ifs with hi
            · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
            · exact le_rfl
          have h3 : 0 ≤ fbad q := by
            simp only [fbad]; split_ifs with hb
            · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hb.2.1.1.one_lt.le))
                (by positivity)
            · exact le_rfl
          simp only [f, hA, ↓reduceIte]; linarith
      have hsg : ∑ q ∈ Finset.range M, (if q ∈ Sgood then Real.log (q : ℝ) else 0) ≤ Cgood := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
          (fun q hq _ => Real.log_nonneg (by exact_mod_cast (hfin'.mem_toFinset.mp hq).1.one_lt.le))
      have hsi : ∑ q ∈ Finset.range M,
          (if q ∈ Finset.Icc 1 (2 ^ n₀) then Real.log (q : ℝ) else 0) ≤ Cinit := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
          (fun q hq _ => Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hq).1))
      -- Cover {q < M | 2 ^ n₀ < q} by ⋃_{n ∈ Icc n₀ (n₀ + M)} Ioc (2 ^ n) (2 * 2 ^ n)
      have hsbad : ∑ q ∈ Finset.range M, fbad q ≤
          (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / (x - 1) + Cerr := by
        have hcov : {q ∈ Finset.range M | 2 ^ n₀ < q ∧ Bad q} ⊆
            (Finset.Icc n₀ (n₀ + M)).biUnion
              (fun n => {q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | Bad q}) := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc,
            Finset.mem_Ioc] at hq ⊢
          set n := Nat.log 2 (q - 1)
          have hq1_pos : 0 < q - 1 := by have : 1 ≤ 2 ^ n₀ := Nat.one_le_two_pow; omega
          have hlo : 2 ^ n ≤ q - 1 := Nat.pow_log_le_self 2 hq1_pos.ne'
          have hhi : q - 1 < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by omega) (q - 1)
          have hge_n₀ : n₀ ≤ n := by
            by_contra hlt
            have : 2 ^ (n + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hle_M : n ≤ n₀ + M := by
            have : n < 2 ^ n := Nat.lt_two_pow_self
            omega
          have h2p : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
          exact ⟨n, ⟨hge_n₀, hle_M⟩, ⟨by omega, by omega⟩, hq.2.2⟩
        have hblock : ∀ n ∈ Finset.Icc n₀ (n₀ + M),
            ∑ q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) with Bad q,
              Real.log (q : ℝ) / (q : ℝ) ^ x ≤
            (((2 : ℝ) ^ (-(x - 1))) ^ n) * ((1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ))) +
            (1400 * (t : ℝ) + 10) *
              ((1 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4)) := by
          intro n hn
          have hn₀_le : n₀ ≤ n := (Finset.mem_Icc.mp hn).1
          have hper : ∀ q ∈ ({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | Bad q}),
              Real.log (q : ℝ) / (q : ℝ) ^ x ≤
              (((2 : ℝ) ^ (-(x - 1))) ^ n) *
                (Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
            intro q hq
            have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
            have hlog_le : Real.log (q : ℝ) ≤ Real.log ((2 * 2 ^ n : ℕ) : ℝ) :=
              Real.log_le_log (by
                have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
                exact_mod_cast (show 0 < q by omega))
                (by exact_mod_cast hqI.2)
            have hpow_ge : ((2 ^ n : ℕ) : ℝ) ^ x ≤ (q : ℝ) ^ x :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqI.1.le) (by linarith)
            have hpow_eq : (((2 : ℝ) ^ (-(x - 1))) ^ n) / ((2 ^ n : ℕ) : ℝ) =
                (((2 ^ n : ℕ) : ℝ) ^ x)⁻¹ := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(x - 1))) n,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
                rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
              rw [h2n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            calc Real.log (q : ℝ) / (q : ℝ) ^ x
                ≤ Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ x :=
                  div_le_div₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤
                    2 * 2 ^ n by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega)))
                    hlog_le (by positivity) hpow_ge
              _ = Real.log ((2 * 2 ^ n : ℕ) : ℝ) * (((2 ^ n : ℕ) : ℝ) ^ x)⁻¹ :=
                  div_eq_mul_inv _ _
              _ = _ := by rw [← hpow_eq]; ring
          have hr1 : ((2 : ℝ) ^ (-(x - 1))) ^ n ≤ 1 :=
            pow_le_one₀ (by positivity)
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
          calc ∑ q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) with Bad q,
                Real.log (q : ℝ) / (q : ℝ) ^ x
              ≤ ((({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | Bad q}).card : ℕ) : ℝ) *
                ((((2 : ℝ) ^ (-(x - 1))) ^ n) *
                  (Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by
                simpa using Finset.sum_le_card_nsmul _ _ _ hper
            _ = (((2 : ℝ) ^ (-(x - 1))) ^ n) *
                (((({q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | Bad q}).card : ℕ) : ℝ) *
                  (Real.log ((2 * 2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by ring
            _ ≤ (((2 : ℝ) ^ (-(x - 1))) ^ n) *
                ((1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ)) +
                  (1400 * (t : ℝ) + 10) *
                    ((1 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4))) :=
                mul_le_mul_of_nonneg_left (hdyadic n hn₀_le) (by positivity)
            _ ≤ _ := by
                have hnn : 0 ≤ (1400 * (t : ℝ) + 10) *
                    ((1 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4)) := by positivity
                nlinarith
        have hgeom_part : (∑ n ∈ Finset.Icc n₀ (n₀ + M), ((2 : ℝ) ^ (-(x - 1))) ^ n) *
            ((1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ))) ≤
            (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / (x - 1) := by
          have hgs : Summable fun n : ℕ => ((2 : ℝ) ^ (-(x - 1))) ^ n :=
            summable_geometric_of_lt_one (by positivity)
              (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
          have h1 : ∑ n ∈ Finset.Icc n₀ (n₀ + M), ((2 : ℝ) ^ (-(x - 1))) ^ n ≤
              (3 : ℝ) / (x - 1) :=
            le_trans (hgs.sum_le_tsum _ (fun _ _ => by positivity))
              (geom_two_rpow_tsum_le hx1 hx2)
          calc _ ≤ ((3 : ℝ) / (x - 1)) * ((1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / (x - 1) := by ring
        have herr_part : (1400 * (t : ℝ) + 10) *
            (∑ n ∈ Finset.Icc n₀ (n₀ + M),
              ((1 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4))) ≤ Cerr :=
          mul_le_mul_of_nonneg_left
            (hsum_err.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
        calc ∑ q ∈ Finset.range M, fbad q
            = ∑ q ∈ Finset.range M with 2 ^ n₀ < q ∧ Bad q,
                Real.log (q : ℝ) / (q : ℝ) ^ x := by simp [fbad, Finset.sum_filter]
          _ ≤ ∑ q ∈ (Finset.Icc n₀ (n₀ + M)).biUnion
                (fun n => {q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) | Bad q}),
                Real.log (q : ℝ) / (q : ℝ) ^ x :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov (fun q hq _ => by
                simp only [Finset.mem_biUnion, Finset.mem_filter] at hq
                rcases hq with ⟨_, _, _, hB⟩
                exact div_nonneg (Real.log_nonneg (by exact_mod_cast hB.1.1.one_lt.le))
                  (by positivity))
          _ = ∑ n ∈ Finset.Icc n₀ (n₀ + M),
                ∑ q ∈ Finset.Ioc (2 ^ n) (2 * 2 ^ n) with Bad q,
                  Real.log (q : ℝ) / (q : ℝ) ^ x := by
              refine Finset.sum_biUnion fun n₁ _ n₂ _ hne => ?_
              refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hq₁ hq₂
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : 2 * 2 ^ n₁ ≤ 2 ^ n₂ := by
                  calc 2 * 2 ^ n₁ = 2 ^ (n₁ + 1) := by rw [pow_succ, mul_comm]
                    _ ≤ 2 ^ n₂ := Nat.pow_le_pow_right (by omega) hlt
                omega
              · have : 2 * 2 ^ n₂ ≤ 2 ^ n₁ := by
                  calc 2 * 2 ^ n₂ = 2 ^ (n₂ + 1) := by rw [pow_succ, mul_comm]
                    _ ≤ 2 ^ n₁ := Nat.pow_le_pow_right (by omega) hgt
                omega
          _ ≤ _ := by
              calc _ ≤ (∑ n ∈ Finset.Icc n₀ (n₀ + M), ((2 : ℝ) ^ (-(x - 1))) ^ n) *
                      ((1 : ℝ) / (9 * ((D.totient : ℕ) : ℝ))) +
                    (1400 * (t : ℝ) + 10) *
                      (∑ n ∈ Finset.Icc n₀ (n₀ + M),
                        ((1 : ℝ) / ((n : ℝ) ^ 2) + (n : ℝ) ^ 2 / (2 : ℝ) ^ (n / 4))) := by
                    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] using
                      Finset.sum_le_sum hblock
                _ ≤ _ := add_le_add hgeom_part herr_part
      calc ∑ q ∈ Finset.range M, f q
          ≤ (∑ q ∈ Finset.range M, if q ∈ Sgood then Real.log (q : ℝ) else 0) +
            (∑ q ∈ Finset.range M, if q ∈ Finset.Icc 1 (2 ^ n₀) then Real.log (q : ℝ) else 0) +
            (∑ q ∈ Finset.range M, fbad q) := by
            simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum hpoint
        _ ≤ _ := by linarith
    have hf_sum : Summable f :=
      summable_of_sum_range_le hf_nn hf_fin
    exact Real.tsum_le_of_sum_range_le hf_nn hf_fin
  -- Choose x ∈ (1, 2] close enough to 1 to contradict hC₀ and hupper!
  have hdt_pos : (0 : ℝ) < ((D.totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hD
  set K : ℝ := max 1 (C₀ + (Cgood + Cinit + Cerr))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set δ : ℝ := min 1 ((1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ) * K))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hlow := hC₀ (1 + δ) (by linarith) (by linarith)
  have hup := hupper (1 + δ) (by linarith) (by linarith)
  have hdiff : (2 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / δ ≤ K := by
    have hKge : C₀ + (Cgood + Cinit + Cerr) ≤ K := le_max_right _ _
    have hsub : (1 + δ) - 1 = δ := by ring
    rw [hsub] at hlow hup
    have h1 : (((D.totient : ℕ) : ℝ))⁻¹ / δ -
        (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / δ =
        (2 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) / δ := by field_simp; ring
    linarith
  have hδ_ub : δ ≤ (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ) * K) := min_le_right _ _
  have hmul : (2 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) ≤ K * δ :=
    (div_le_iff₀ hδ_pos).mp hdiff
  have hmul2 : K * δ ≤ (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) := by
    calc K * δ ≤ K * ((1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ) * K)) :=
          mul_le_mul_of_nonneg_left hδ_ub hK.le
      _ = (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) := by field_simp
  have h23 : (2 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) -
      (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) =
      (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) := by ring
  have : (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) ≤ 0 := by linarith
  linarith [show (0 : ℝ) < (1 : ℝ) / (3 * ((D.totient : ℕ) : ℝ)) by positivity]

/-- Simultaneous CRT construction: for any `W ≥ 1` and finite set `S` of odd primes, letting
`D = 2 ^ W * ∏_{p ∈ S} p`, there exists `r₀` coprime to `D` with `r₀ ≡ 1 [MOD 2 ^ W]` and
`r₀ ≡ 2 [MOD p]` for every `p ∈ S`. -/
private lemma exists_crt_one_two (W : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ∃ r₀ : ℕ, r₀.Coprime (2 ^ W * ∏ p ∈ S, p) ∧
      r₀ ≡ 1 [MOD 2 ^ W] ∧ ∀ p ∈ S, r₀ ≡ 2 [MOD p] := by
  classical
  have hprod : ∃ r₁ : ℕ, ∀ p ∈ S, r₁ ≡ 2 [MOD p] := by
    induction S using Finset.induction_on with
    | empty => exact ⟨2, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert q s hqs ih =>
      obtain ⟨r₁, hr₁⟩ := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
      have hqp := (hS q (Finset.mem_insert_self q s)).1
      have hcop : q.Coprime (∏ p ∈ s, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes hqp (hS p (Finset.mem_insert_of_mem hp)).1).mpr
          (fun he => hqs (he ▸ hp))
      set cr := Nat.chineseRemainder hcop 2 r₁
      refine ⟨cr.val, fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact cr.prop.1
      · exact (cr.prop.2.of_dvd (Finset.dvd_prod_of_mem _ hps)).trans (hr₁ p hps)
  obtain ⟨r₁, hr₁⟩ := hprod
  have hcop2 : (2 ^ W).Coprime (∏ p ∈ S, p) :=
    (Nat.coprime_prod_right_iff.mpr fun p hp => by
      have ⟨hpp, hp3⟩ := hS p hp
      exact (Nat.coprime_primes Nat.prime_two hpp).mpr (by omega)).pow_left W
  set cr := Nat.chineseRemainder hcop2 1 r₁
  refine ⟨cr.val, ?_, cr.prop.1, fun p hp =>
    (cr.prop.2.of_dvd (Finset.dvd_prod_of_mem _ hp)).trans (hr₁ p hp)⟩
  refine Nat.coprime_mul_iff_right.mpr ⟨?_, Nat.coprime_prod_right_iff.mpr fun p hp => ?_⟩
  · rcases eq_or_ne W 0 with rfl | hW
    · simp
    · refine Nat.Coprime.pow_right W ?_
      have hm : cr.val ≡ 1 [MOD 2] :=
        cr.prop.1.of_dvd (by simpa using Nat.pow_dvd_pow 2 (Nat.one_le_iff_ne_zero.mpr hW))
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      intro hd
      have : cr.val % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
      have : cr.val % 2 = 1 % 2 := hm
      omega
  · have ⟨hpp, hp3⟩ := hS p hp
    have hm : cr.val ≡ 2 [MOD p] :=
      (cr.prop.2.of_dvd (Finset.dvd_prod_of_mem _ hp)).trans (hr₁ p hp)
    rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
    intro hd
    have h0 : cr.val % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have h2 : cr.val % p = 2 % p := hm
    rw [Nat.mod_eq_of_lt (by omega : 2 < p)] at h2
    omega

/-- Structure recording a `t`-tuple of shifted-odd-squarefree primes with superincreasing
weights and pairwise coprime large-prime odd parts. -/
private structure GoodPrimeTuple (t : ℕ) where
  q : Fin t → ℕ
  a : Fin t → ℕ
  U : Fin t → ℕ
  q_prime : ∀ i, (q i).Prime
  q_gt : ∀ i, 20000 * t < q i
  q_strictMono : StrictMono q
  q_sub_one : ∀ i, q i - 1 = 2 ^ a i * U i
  a_pos : ∀ i, 1 ≤ a i
  U_odd : ∀ i, Odd (U i)
  U_sqfree : ∀ i, Squarefree (U i)
  a_super : ∀ i : Fin t,
    (∑ j : Fin t with j < i, (a j + (U j).primeFactors.card)) < a i
  U_prime_gt : ∀ i, ∀ p ∈ (U i).primeFactors, 20000 * t < p
  U_coprime_q : ∀ i j, (U i).Coprime (q j)
  U_pairwise_coprime : ∀ i j, i ≠ j → (U i).Coprime (U j)
  U_inv_sum : ∀ i,
    (∑ p ∈ (U i).primeFactors, (1 : ℝ) / (p : ℝ)) ≤ (1 : ℝ) / ((100 * t : ℕ) : ℝ)

private lemma exists_goodPrimeTuple (t : ℕ) (ht : 1 ≤ t) : Nonempty (GoodPrimeTuple t) := by
  classical
  set L₀ := 20000 * t
  -- Build first m primes q_0, ..., q_{m-1} by induction on m ≤ t
  have hind : ∀ m : ℕ, m ≤ t →
      ∃ (q a U : ℕ → ℕ),
        (∀ i < m, (q i).Prime) ∧
        (∀ i < m, L₀ < q i) ∧
        (∀ i j, i < j → j < m → q i < q j) ∧
        (∀ i < m, q i - 1 = 2 ^ a i * U i) ∧
        (∀ i < m, 1 ≤ a i) ∧
        (∀ i < m, Odd (U i)) ∧
        (∀ i < m, Squarefree (U i)) ∧
        (∀ i < m, (∑ j ∈ Finset.range i, (a j + (U j).primeFactors.card)) < a i) ∧
        (∀ i < m, ∀ p ∈ (U i).primeFactors, L₀ < p) ∧
        (∀ i < m, ∀ j < m, (U i).Coprime (q j)) ∧
        (∀ i < m, ∀ j < m, i ≠ j → (U i).Coprime (U j)) ∧
        (∀ i < m, (∑ p ∈ (U i).primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          (1 : ℝ) / ((100 * t : ℕ) : ℝ)) := by
    intro m _
    induction m with
    | zero =>
      refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
      simp
    | succ m ih =>
      obtain ⟨q, a, U, hqp, hqgt, hqmono, hqsub, hapos, hUodd, hUsf, hasup,
        hUp, hUcq, hUpair, hUinv⟩ := ih (by omega)
      set W : ℕ := 1 + ∑ j ∈ Finset.range m, (a j + (U j).primeFactors.card)
      have hW1 : 1 ≤ W := by omega
      set S : Finset ℕ :=
        ({p ∈ Finset.Icc 3 L₀ | p.Prime}) ∪
        ((Finset.range m).image q) ∪
        ((Finset.range m).biUnion (fun j => (U j).primeFactors))
      have hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := by
        intro p hp
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
          Finset.mem_range, Finset.mem_biUnion] at hp
        rcases hp with ((⟨⟨hp3, _⟩, hpp⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, hpf⟩)
        · exact ⟨hpp, hp3⟩
        · exact ⟨hqp j hj, by have := hqgt j hj; omega⟩
        · exact ⟨Nat.prime_of_mem_primeFactors hpf, by have := hUp j hj p hpf; omega⟩
      set D : ℕ := 2 ^ W * ∏ p ∈ S, p
      have hDpos : 0 < D :=
        Nat.mul_pos (by positivity) (Finset.prod_pos (fun p hp => (hS p hp).1.pos))
      have hDL : ∀ p : ℕ, p.Prime → p ≤ L₀ → p ∣ D := by
        intro p hpp hpL
        rcases eq_or_ne p 2 with rfl | hp2
        · exact dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 hW1) _
        · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
          have hpS : p ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpL⟩, hpp⟩))
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) _
      obtain ⟨r₀, hcop, hr2, hrS⟩ := exists_crt_one_two W S hS
      set Ntop : ℕ := L₀ + ∑ j ∈ Finset.range m, q j
      obtain ⟨qm, hqm_gt, hqm_p, hqm_mod, hqm_sq, hqm_inv⟩ :=
        exists_good_prime_in_ap ht hDpos hDL hcop Ntop
      set am : ℕ := (qm - 1).factorization 2
      set Um : ℕ := extractFactor (qm - 1) 2
      have hqm1_pos : 0 < qm - 1 := by have := hqm_p.two_le; omega
      have hqm_sub : qm - 1 = 2 ^ am * Um := eq_pow_mul_extractFactor hqm1_pos.ne'
      have hc2U : (2 : ℕ).Coprime Um := coprime_extractFactor Nat.prime_two hqm1_pos.ne'
      have hUm_odd : Odd Um := Nat.odd_iff.mpr (by
        have hnd := (Nat.prime_two.coprime_iff_not_dvd).mp hc2U
        omega)
      have h2W_dvd : 2 ^ W ∣ qm - 1 :=
        (Nat.modEq_iff_dvd' hqm_p.one_lt.le).mp
          ((hqm_mod.of_dvd (dvd_mul_right (2 ^ W) _)).trans hr2).symm
      have ham_ge : W ≤ am :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hqm1_pos.ne').mp h2W_dvd
      have hUm_not_S : ∀ p ∈ S, ¬ p ∣ Um := by
        intro p hp hd
        have ⟨hpp, hp3⟩ := hS p hp
        have hd1 : p ∣ qm - 1 := dvd_trans hd ⟨2 ^ am, by rw [hqm_sub, mul_comm]⟩
        have hm1 : qm ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hqm_p.one_lt.le).mpr hd1).symm
        have hm2 : qm ≡ 2 [MOD p] :=
          (hqm_mod.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _)).trans (hrS p hp)
        have h12 : (1 : ℕ) ≡ 2 [MOD p] := hm1.symm.trans hm2
        change 1 % p = 2 % p at h12
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h12
        omega
      have hUm_not_D : ∀ p ∈ Um.primeFactors, ¬ p ∣ D := by
        intro p hp hdD
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rcases hpp.dvd_mul.mp hdD with hd2 | hdS
        · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp
            (hpp.dvd_of_dvd_pow hd2)
          subst hp2
          exact ((Nat.prime_two.coprime_iff_not_dvd).mp hc2U) hpd
        · rw [Prime.dvd_finsetProd_iff hpp.prime] at hdS
          rcases hdS with ⟨s, hs, hps⟩
          have heq : p = s := (Nat.prime_dvd_prime_iff_eq hpp (hS s hs).1).mp hps
          exact hUm_not_S s hs (heq ▸ hpd)
      have hUm_sf : Squarefree Um := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hpp hpsq
        have hpU : p ∈ Um.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hpp, dvd_trans (dvd_mul_left p p) hpsq, hUm_odd.pos.ne'⟩
        have hpd1 : p * p ∣ qm - 1 := dvd_trans hpsq ⟨2 ^ am, by rw [hqm_sub, mul_comm]⟩
        exact hqm_sq p hpp (hUm_not_D p hpU) (by rwa [sq])
      have hUm_L : ∀ p ∈ Um.primeFactors, L₀ < p := by
        intro p hp
        by_contra hle
        exact hUm_not_D p hp (hDL p (Nat.prime_of_mem_primeFactors hp) (by omega))
      have hUm_inv : (∑ p ∈ Um.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          (1 : ℝ) / ((100 * t : ℕ) : ℝ) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
          hqm_inv
        intro p hp
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            dvd_trans (Nat.dvd_of_mem_primeFactors hp) ⟨2 ^ am, by rw [hqm_sub, mul_comm]⟩,
            hqm1_pos.ne'⟩, hUm_not_D p hp⟩
      set q' : ℕ → ℕ := fun i => if i = m then qm else q i
      set a' : ℕ → ℕ := fun i => if i = m then am else a i
      set U' : ℕ → ℕ := fun i => if i = m then Um else U i
      have hqm_gt_prev : ∀ j < m, q j < qm := fun j hj => by
        have hle : q j ≤ ∑ k ∈ Finset.range m, q k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
        omega
      refine ⟨q', a', U', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; simp only [q']; split_ifs with h <;> [exact hqm_p; exact hqp i (by omega)]
      · intro i hi; simp only [q']; split_ifs with h <;> [omega; exact hqgt i (by omega)]
      · intro i j hij hjm
        simp only [q']
        split_ifs with h1 h2 h2
        · omega
        · omega
        · exact hqm_gt_prev i (by omega)
        · exact hqmono i j hij (by omega)
      · intro i hi; simp only [q', a', U']
        split_ifs with h <;> [exact hqm_sub; exact hqsub i (by omega)]
      · intro i hi; simp only [a']
        split_ifs with h <;> [omega; exact hapos i (by omega)]
      · intro i hi; simp only [U']
        split_ifs with h <;> [exact hUm_odd; exact hUodd i (by omega)]
      · intro i hi; simp only [U']
        split_ifs with h <;> [exact hUm_sf; exact hUsf i (by omega)]
      · intro i hi
        have hsum_eq : ∑ j ∈ Finset.range i, (a' j + (U' j).primeFactors.card) =
            ∑ j ∈ Finset.range i, (a j + (U j).primeFactors.card) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≠ m := by rw [Finset.mem_range] at hj; omega
          simp [a', U', hjm]
        rw [hsum_eq]; simp only [a']
        split_ifs with h
        · subst h; omega
        · exact hasup i (by omega)
      · intro i hi; simp only [U']
        split_ifs with h <;> [exact hUm_L; exact hUp i (by omega)]
      · intro i hi j hj; simp only [U', q']
        split_ifs with h1 h2 h2
        · refine (Nat.coprime_comm.mp ((hqm_p.coprime_iff_not_dvd).mpr fun hd => ?_))
          have := Nat.le_of_dvd hUm_odd.pos hd
          have : Um ≤ qm - 1 := Nat.le_of_dvd hqm1_pos ⟨2 ^ am, by rw [hqm_sub, mul_comm]⟩
          omega
        · have hqjS : q j ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
          exact Nat.coprime_comm.mp (((hqp j (by omega)).coprime_iff_not_dvd).mpr
            (hUm_not_S (q j) hqjS))
        · refine Nat.coprime_comm.mp ((hqm_p.coprime_iff_not_dvd).mpr fun hd => ?_)
          have h1 : qm ≤ U i := Nat.le_of_dvd (hUodd i (by omega)).pos hd
          have h2 : U i ≤ q i - 1 := Nat.le_of_dvd
            (by have := (hqp i (by omega)).two_le; omega)
            ⟨2 ^ a i, by rw [hqsub i (by omega), mul_comm]⟩
          have h3 := hqm_gt_prev i (by omega)
          omega
        · exact hUcq i (by omega) j (by omega)
      · intro i hi j hj hne; simp only [U']
        have hcop_new : ∀ k < m, Um.Coprime (U k) := fun k hk => by
          refine Nat.coprime_of_dvd' fun p hpp hp1 hp2 => ?_
          have hpS : p ∈ S := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_range.mpr hk,
              Nat.mem_primeFactors.mpr ⟨hpp, hp2, (hUodd k hk).pos.ne'⟩⟩)
          exact absurd hp1 (hUm_not_S p hpS)
        split_ifs with h1 h2 h2
        · omega
        · exact hcop_new j (by omega)
        · exact (hcop_new i (by omega)).symm
        · exact hUpair i (by omega) j (by omega) hne
      · intro i hi; simp only [U']
        split_ifs with h <;> [exact hUm_inv; exact hUinv i (by omega)]
  obtain ⟨q, a, U, hqp, hqgt, hqmono, hqsub, hapos, hUodd, hUsf, hasup,
    hUp, hUcq, hUpair, hUinv⟩ := hind t le_rfl
  refine ⟨⟨fun i => q i.1, fun i => a i.1, fun i => U i.1,
    fun i => hqp i.1 i.2, fun i => hqgt i.1 i.2,
    fun i j hij => hqmono i.1 j.1 hij j.2,
    fun i => hqsub i.1 i.2, fun i => hapos i.1 i.2,
    fun i => hUodd i.1 i.2, fun i => hUsf i.1 i.2,
    fun i => ?_, fun i => hUp i.1 i.2,
    fun i j => hUcq i.1 i.2 j.1 j.2,
    fun i j hne => hUpair i.1 i.2 j.1 j.2 (fun h => hne (Fin.ext h)),
    fun i => hUinv i.1 i.2⟩⟩
  have hsum : (∑ j : Fin t with j < i, (a j.1 + (U j.1).primeFactors.card)) =
      ∑ j ∈ Finset.range i.1, (a j + (U j).primeFactors.card) := by
    refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, lt_trans hk i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hsum]
  exact hasup i.1 i.2

/-! ### Section 5: Shift clusters, singleton rigidity, and zero-parasite deletion -/

private def baseOdd {t : ℕ} (G : GoodPrimeTuple t) : ℕ :=
  ∏ i : Fin t, G.q i ^ (G.q i - 2)

private lemma q_ge_five {t : ℕ} (G : GoodPrimeTuple t) (i : Fin t) : 5 ≤ G.q i := by
  have := G.q_gt i
  rcases eq_or_ne t 0 with rfl | _
  · exact Fin.elim0 i
  · omega

private lemma baseOdd_odd {t : ℕ} (G : GoodPrimeTuple t) : Odd (baseOdd G) := by
  unfold baseOdd
  have hind : ∀ s : Finset (Fin t), Odd (∏ i ∈ s, G.q i ^ (G.q i - 2)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.prod_insert his]
      have hqi_odd : Odd (G.q i) :=
        (G.q_prime i).odd_of_ne_two (by
          have hq := G.q_gt i; have ht0 := (G.q_prime i).two_le
          rcases eq_or_ne t 0 with rfl | ht1
          · exact Fin.elim0 i
          · omega)
      exact hqi_odd.pow.mul ih
  exact hind Finset.univ

private lemma baseOdd_pos {t : ℕ} (G : GoodPrimeTuple t) : 0 < baseOdd G :=
  (baseOdd_odd G).pos

private def shiftCluster (e M s : ℕ) : Set ℕ :=
  {n ∈ solutions (2 ^ e * M) | n.factorization 2 = e + s}

private lemma mem_solutions_two_pow_mul_iff {e M n : ℕ} (hM : Odd M) :
    n ∈ solutions (2 ^ e * M) ↔
      ∃ s y : ℕ, Odd y ∧ n = 2 ^ (e + s) * M * y ∧
        2 ^ s * y = (e + s + 1) * tau (M * y) := by
  have hMpos : 0 < M := hM.pos
  have hc2M : (2 : ℕ).Coprime M := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.not_even_iff_odd.mpr hM) (even_iff_two_dvd.mpr hd))
  constructor
  · rintro ⟨hnpos, heq⟩
    set m := tau n
    have hmpos : 0 < m := tau_pos hnpos
    set s := m.factorization 2
    set y := extractFactor m 2
    have hmy : m = 2 ^ s * y := eq_pow_mul_extractFactor hmpos.ne'
    have hc2y : (2 : ℕ).Coprime y := coprime_extractFactor Nat.prime_two hmpos.ne'
    have hyodd : Odd y := Nat.odd_iff.mpr (by
      have hnd := (Nat.prime_two.coprime_iff_not_dvd).mp hc2y; omega)
    have hneq : n = 2 ^ (e + s) * M * y := by
      calc n = 2 ^ e * M * (2 ^ s * y) := by rw [heq, ← hmy]
        _ = 2 ^ (e + s) * M * y := by rw [pow_add]; ring
    have htn : tau n = (e + s + 1) * tau (M * y) := by
      have hn' : n = 2 ^ (e + s) * (M * y) := by rw [hneq, mul_assoc]
      have hcop : (2 ^ (e + s)).Coprime (M * y) := (hc2M.mul_right hc2y).pow_left (e + s)
      rw [hn', tau_mul hcop, tau_prime_pow Nat.prime_two]
    exact ⟨s, y, hyodd, hneq, by rw [← hmy, ← htn]⟩
  · rintro ⟨s, y, hyodd, rfl, hsy⟩
    have hypos : 0 < y := hyodd.pos
    have hc2y : (2 : ℕ).Coprime y := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => (Nat.not_even_iff_odd.mpr hyodd) (even_iff_two_dvd.mpr hd))
    refine ⟨by positivity, ?_⟩
    have hcop : (2 ^ (e + s)).Coprime (M * y) := (hc2M.mul_right hc2y).pow_left (e + s)
    have htn : (2 ^ (e + s) * M * y).divisors.card = (e + s + 1) * tau (M * y) := by
      change tau _ = _; rw [mul_assoc, tau_mul hcop, tau_prime_pow Nat.prime_two]
    rw [htn, ← hsy, pow_add]; ring

private lemma factorization_two_of_odd_mul (a : ℕ) {w : ℕ} (hw : Odd w) :
    (2 ^ a * w).factorization 2 = a := by
  have hvw : w.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (Nat.not_even_iff_odd.mpr hw) (even_iff_two_dvd.mpr hd))
  rw [Nat.factorization_mul (by positivity) hw.pos.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
    smul_eq_mul, mul_one, hvw, add_zero]

private lemma mem_shiftCluster_iff {e M s n : ℕ} (hM : Odd M) :
    n ∈ shiftCluster e M s ↔
      ∃ y : ℕ, Odd y ∧ n = 2 ^ (e + s) * M * y ∧
        2 ^ s * y = (e + s + 1) * tau (M * y) := by
  simp only [shiftCluster, mem_solutions_two_pow_mul_iff hM]
  constructor
  · rintro ⟨⟨s', y, hy, rfl, hsy⟩, hv⟩
    rw [mul_assoc, factorization_two_of_odd_mul (e + s') (hM.mul hy)] at hv
    have hs : s' = s := by omega
    subst hs
    exact ⟨y, hy, rfl, hsy⟩
  · rintro ⟨y, hy, rfl, hsy⟩
    refine ⟨⟨s, y, hy, rfl, hsy⟩, ?_⟩
    rw [mul_assoc, factorization_two_of_odd_mul (e + s) (hM.mul hy)]

private lemma superincreasing_subset_eq_singleton {t : ℕ} {w : Fin t → ℕ}
    (hw : ∀ i : Fin t, (∑ j : Fin t with j < i, w j) < w i)
    (B : Finset (Fin t)) (j : Fin t) (hsum : ∑ i ∈ B, w i = w j) :
    B = {j} := by
  classical
  have hle : ∀ i ∈ B, i ≤ j := by
    intro i hi
    by_contra hgt
    have hji : j < i := lt_of_not_ge hgt
    have h1 : w j < w i := lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)) (hw i)
    have h2 : w i ≤ ∑ k ∈ B, w k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    omega
  have hjB : j ∈ B := by
    by_contra hnj
    have hsub : B ⊆ Finset.univ.filter (fun i : Fin t => i < j) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hle i hi) (fun he : i = j =>
        hnj (he ▸ hi))⟩
    have hlt : ∑ i ∈ B, w i < w j :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
        (hw j)
    omega
  ext i
  simp only [Finset.mem_singleton]
  refine ⟨fun hi => ?_, fun hi => hi ▸ hjB⟩
  by_contra hne
  have hpos : 0 < w i := lt_of_le_of_lt (Nat.zero_le _) (hw i)
  have hpair : w i + w j ≤ ∑ k ∈ B, w k := by
    have hsub : ({i, j} : Finset (Fin t)) ⊆ B := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · exact (Finset.mem_singleton.mp hk') ▸ hjB
    simpa [Finset.sum_pair hne] using
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

private def forbProd {t : ℕ} (G : GoodPrimeTuple t) : ℕ :=
  6 * (∏ i : Fin t, G.q i) * (∏ i : Fin t, G.U i)

private lemma prime_pow_gt_add_of_ge_two {q b : ℕ} (hq : 5 ≤ q) (hb : 2 ≤ b) :
    q - 1 + b < q ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction k with
  | zero => simp only [Nat.add_zero, sq]; have : 5 * q ≤ q * q := Nat.mul_le_mul_right q hq; omega
  | succ k ih =>
    calc q - 1 + (2 + (k + 1)) ≤ 5 * (q - 1 + (2 + k)) := by omega
      _ ≤ q * (q - 1 + (2 + k)) := Nat.mul_le_mul_right _ hq
      _ < q * q ^ (2 + k) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = q ^ (2 + (k + 1)) := by ring

private lemma prime_pow_pred_gt_succ {r e : ℕ} (hr : 5 ≤ r) (he : 2 ≤ e) :
    e + 1 < r ^ (e - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  have hsub : 2 + k - 1 = 1 + k := by omega
  rw [hsub]; clear he hsub
  induction k with
  | zero => simp; omega
  | succ k ih =>
    calc 2 + (k + 1) + 1 ≤ 5 * (2 + k + 1) := by omega
      _ < 5 * r ^ (1 + k) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ r * r ^ (1 + k) := Nat.mul_le_mul_right _ hr
      _ = r ^ (1 + (k + 1)) := by ring

private lemma factor_out_primes {t : ℕ} (G : GoodPrimeTuple t) {y : ℕ} (hy : 0 < y) :
    ∃ (b : Fin t → ℕ) (w : ℕ),
      0 < w ∧ (∀ i, w.Coprime (G.q i)) ∧
      y = (∏ i : Fin t, G.q i ^ b i) * w ∧
      tau (baseOdd G * y) = (∏ i : Fin t, (G.q i - 1 + b i)) * tau w := by
  classical
  set b : Fin t → ℕ := fun i => y.factorization (G.q i)
  have hq_inj : Function.Injective G.q := G.q_strictMono.injective
  have hdvd : (∏ i : Fin t, G.q i ^ b i) ∣ y := by
    have hind : ∀ s : Finset (Fin t), (∏ i ∈ s, G.q i ^ b i) ∣ y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.prod_insert his]
        have hcop : (G.q i ^ b i).Coprime (∏ j ∈ s, G.q j ^ b j) :=
          (Nat.coprime_prod_right_iff.mpr fun j hj =>
            ((Nat.coprime_primes (G.q_prime i) (G.q_prime j)).mpr
              (fun he => his (hq_inj he ▸ hj))).pow_right _).pow_left _
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd y (G.q i)) ih
    exact hind Finset.univ
  set w := y / ∏ i : Fin t, G.q i ^ b i
  have hprod_pos : 0 < ∏ i : Fin t, G.q i ^ b i :=
    Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos)
  have hy_eq : y = (∏ i : Fin t, G.q i ^ b i) * w := (Nat.mul_div_cancel' hdvd).symm
  have hwpos : 0 < w := by
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
  have hwcop : ∀ i : Fin t, w.Coprime (G.q i) := by
    intro i
    rw [Nat.coprime_comm, (G.q_prime i).coprime_iff_not_dvd]
    intro hqw
    have hpow : G.q i ^ (b i + 1) ∣ y := by
      rw [hy_eq, pow_succ]
      exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun j => G.q j ^ b j) (Finset.mem_univ i)) hqw
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (G.q_prime i) hy.ne').mp hpow
    change b i + 1 ≤ b i at hle; omega
  have hMy : baseOdd G * y = (∏ i : Fin t, G.q i ^ (G.q i - 2 + b i)) * w := by
    rw [hy_eq, ← mul_assoc]; congr 1
    unfold baseOdd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
  have hcop_all : (∏ i : Fin t, G.q i ^ (G.q i - 2 + b i)).Coprime w :=
    Nat.coprime_prod_left_iff.mpr fun i _ => (hwcop i).symm.pow_left _
  have htau_prod : tau (∏ i : Fin t, G.q i ^ (G.q i - 2 + b i)) =
      ∏ i : Fin t, (G.q i - 1 + b i) := by
    have hind : ∀ s : Finset (Fin t),
        tau (∏ i ∈ s, G.q i ^ (G.q i - 2 + b i)) = ∏ i ∈ s, (G.q i - 1 + b i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [tau]
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.prod_insert his]
        have hcop : (G.q i ^ (G.q i - 2 + b i)).Coprime
            (∏ j ∈ s, G.q j ^ (G.q j - 2 + b j)) :=
          (Nat.coprime_prod_right_iff.mpr fun j hj =>
            ((Nat.coprime_primes (G.q_prime i) (G.q_prime j)).mpr
              (fun he => his (hq_inj he ▸ hj))).pow_right _).pow_left _
        rw [tau_mul hcop, tau_prime_pow (G.q_prime i), ih]
        have hq2 : 2 ≤ G.q i := (G.q_prime i).two_le
        congr 1; omega
    exact hind Finset.univ
  exact ⟨b, w, hwpos, hwcop, hy_eq, by rw [hMy, tau_mul hcop_all, htau_prod]⟩

/-- **Singleton shift-cluster rigidity.** For every `j : Fin t` and every squarefree `u ≥ 1`
coprime to `forbProd G`, letting `s = G.a j + ω(G.U j) + ω(u)`, if `u = e + s + 1` then the
shift cluster `shiftCluster e (baseOdd G) s` has exact cardinality `1`. -/
private lemma designed_shiftCluster_ncard_eq_one {t : ℕ} (ht : 1 ≤ t) (G : GoodPrimeTuple t)
    (e : ℕ) (j : Fin t) {u : ℕ} (husf : Squarefree u) (hucop : u.Coprime (forbProd G))
    (hs_eq : u = e + (G.a j + (G.U j).primeFactors.card + u.primeFactors.card) + 1) :
    (shiftCluster e (baseOdd G)
      (G.a j + (G.U j).primeFactors.card + u.primeFactors.card)).ncard = 1 := by
  classical
  set M := baseOdd G
  set s := G.a j + (G.U j).primeFactors.card + u.primeFactors.card
  have hupos : 0 < u := Nat.pos_of_ne_zero husf.ne_zero
  have hu_c2 : u.Coprime 2 := hucop.coprime_dvd_right (by
    unfold forbProd; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _)
  have hu_c3 : u.Coprime 3 := hucop.coprime_dvd_right (by
    unfold forbProd; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _)
  have hu_cq : ∀ i, u.Coprime (G.q i) := fun i => hucop.coprime_dvd_right (by
    unfold forbProd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      _) _)
  have hu_cU : ∀ i, u.Coprime (G.U i) := fun i => hucop.coprime_dvd_right (by
    unfold forbProd
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  have hu_odd : Odd u := Nat.odd_iff.mpr (by
    have hnd := (Nat.prime_two.coprime_iff_not_dvd).mp hu_c2.symm; omega)
  -- Define the canonical witness y₀ := (∏_{i ≠ j} q_i) * (U_j * u)
  set y₀ : ℕ := (∏ i : Fin t with i ≠ j, G.q i) * (G.U j * u)
  set n₀ : ℕ := 2 ^ (e + s) * M * y₀
  suffices hset : shiftCluster e M s = {n₀} by
    rw [hset, Set.ncard_singleton]
  ext n
  rw [Set.mem_singleton_iff, mem_shiftCluster_iff (baseOdd_odd G)]
  constructor
  · rintro ⟨y, hyodd, hny, hsy⟩
    rw [hny]
    rw [← hs_eq] at hsy
    obtain ⟨b, w, hwpos, hwcop, hy_eq, htau_eq⟩ := factor_out_primes G hyodd.pos
    rw [htau_eq, hy_eq] at hsy
    have hw_odd : Odd w := hyodd.of_dvd_nat ⟨_, by rw [hy_eq, mul_comm]⟩
    -- Prove Shi = {i | 2 ≤ b i} and Whi = {p ∈ w.primeFactors | 2 ≤ w.factorization p} are empty
    set Shi : Finset (Fin t) := {i : Fin t | 2 ≤ b i}
    set Whi : Finset ℕ := {p ∈ w.primeFactors | 2 ≤ w.factorization p}
    set LHS : ℕ := (∏ i ∈ Shi, G.q i ^ b i) *
      (∏ p ∈ Whi, p ^ (w.factorization p - 1 + if p = 3 then 1 else 0))
    set RHS : ℕ := (∏ i ∈ Shi, (G.q i - 1 + b i)) *
      (∏ p ∈ Whi, (w.factorization p + 1))
    have hRHS_pos : 0 < RHS := Nat.mul_pos
      (Finset.prod_pos (fun i _ => by have := (G.q_prime i).two_le; omega))
      (Finset.prod_pos (fun _ _ => Nat.succ_pos _))
    have hq_inj : Function.Injective G.q := G.q_strictMono.injective
    have hLHS_dvd_RHS : LHS ∣ RHS := by
      -- Pairwise coprime prime-power factors of LHS each divide RHS
      have hq_dvd : ∀ i ∈ Shi, G.q i ^ b i ∣ RHS := by
        intro i hi
        have hqi := G.q_prime i
        have hd_lhs : G.q i ^ b i ∣ 2 ^ s * ((∏ k : Fin t, G.q k ^ b k) * w) :=
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
            (Finset.dvd_prod_of_mem (fun k => G.q k ^ b k) (Finset.mem_univ i)) _) _
        rw [hsy] at hd_lhs
        -- Split ∏_k (q_k - 1 + b_k) into k ∈ Shi and k ∉ Shi, and tau w into p ∈ Whi and p ∉ Whi
        have h1 : ∏ k : Fin t, (G.q k - 1 + b k) =
            (∏ k ∈ Shi, (G.q k - 1 + b k)) * (∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k)) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => 2 ≤ b k) _).symm
        have h2 : tau w = (∏ p ∈ Whi, (w.factorization p + 1)) *
            (∏ p ∈ w.primeFactors with ¬ 2 ≤ w.factorization p, (w.factorization p + 1)) := by
          rw [tau_eq_prod hwpos.ne']
          exact (Finset.prod_filter_mul_prod_filter_not w.primeFactors _ _).symm
        have hrearr : u * ((∏ k : Fin t, (G.q k - 1 + b k)) * tau w) =
            (u * (∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k)) *
              (∏ p ∈ w.primeFactors with ¬ 2 ≤ w.factorization p, (w.factorization p + 1))) *
            RHS := by
          rw [h1, h2]; unfold RHS; ring
        rw [hrearr] at hd_lhs
        have hcop_front : (G.q i).Coprime
            (u * (∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k)) *
              (∏ p ∈ w.primeFactors with ¬ 2 ≤ w.factorization p, (w.factorization p + 1))) := by
          refine ((hu_cq i).symm.mul_right ?_).mul_right ?_
          · refine Nat.coprime_prod_right_iff.mpr fun k hk => ?_
            rw [Finset.mem_filter] at hk
            have hbk : b k = 0 ∨ b k = 1 := by omega
            rcases hbk with h0 | h1'
            · rw [h0, add_zero, G.q_sub_one k]
              refine (((Nat.coprime_primes hqi Nat.prime_two).mpr
                (by have := q_ge_five G i; rcases eq_or_ne t 0 with rfl | _ <;> [exact Fin.elim0 i;
                  omega])).pow_right _).mul_right (G.U_coprime_q k i).symm
            · have hki : k ≠ i := by
                intro he; subst he
                have := (Finset.mem_filter.mp hi).2; omega
              have heq_q : G.q k - 1 + b k = G.q k := by
                have := (G.q_prime k).two_le; omega
              rw [heq_q]
              exact (Nat.coprime_primes hqi (G.q_prime k)).mpr (fun he => hki (hq_inj he.symm))
          · refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
            rw [Finset.mem_filter] at hp
            have hle2 : w.factorization p + 1 ≤ 2 := by omega
            refine (hqi.coprime_iff_not_dvd).mpr fun hd => ?_
            have := Nat.le_of_dvd (by omega) hd
            have := q_ge_five G i
            omega
        exact (hcop_front.pow_left (b i)).dvd_of_dvd_mul_left hd_lhs
      have hp_dvd : ∀ p ∈ Whi, p ^ (w.factorization p - 1 + if p = 3 then 1 else 0) ∣ RHS := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hpp := Nat.prime_of_mem_primeFactors hp.1
        have hp3 : 3 ≤ p := by
          have hne2 : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hw_odd)
            (even_iff_two_dvd.mpr (he ▸ Nat.dvd_of_mem_primeFactors hp.1))
          have := hpp.two_le; omega
        have hp_nq : ∀ k : Fin t, p ≠ G.q k := fun k he =>
          hpp.not_dvd_one ((hwcop k).gcd_eq_one ▸
            Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp.1) (he ▸ dvd_rfl))
        set e_p := w.factorization p
        have hpw : p ^ e_p ∣ 2 ^ s * ((∏ k : Fin t, G.q k ^ b k) * w) :=
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.ordProj_dvd w p) _) _
        rw [hsy] at hpw
        have h1 : ∏ k : Fin t, (G.q k - 1 + b k) =
            (∏ k ∈ Shi, (G.q k - 1 + b k)) * (∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k)) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => 2 ≤ b k) _).symm
        have h2 : tau w = (∏ r ∈ Whi, (w.factorization r + 1)) *
            (∏ r ∈ w.primeFactors with ¬ 2 ≤ w.factorization r, (w.factorization r + 1)) := by
          rw [tau_eq_prod hwpos.ne']
          exact (Finset.prod_filter_mul_prod_filter_not w.primeFactors _ _).symm
        set F0 := u * (∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k)) *
          (∏ r ∈ w.primeFactors with ¬ 2 ≤ w.factorization r, (w.factorization r + 1))
        have hrearr : u * ((∏ k : Fin t, (G.q k - 1 + b k)) * tau w) = F0 * RHS := by
          rw [h1, h2]; unfold F0 RHS; ring
        rw [hrearr] at hpw
        have hF0_pos : 0 < F0 := by
          refine Nat.mul_pos (Nat.mul_pos hupos (Finset.prod_pos fun k _ => ?_))
            (Finset.prod_pos fun _ _ => by omega)
          have := (G.q_prime k).two_le; omega
        -- Bound v_p(F0): = 0 if p = 3, and ≤ 1 if p ≥ 5!
        have hvF0 : F0.factorization p ≤ (if p = 3 then 0 else 1) := by
          have hv_tail : (∏ r ∈ w.primeFactors with ¬ 2 ≤ w.factorization r,
              (w.factorization r + 1)).factorization p = 0 := by
            refine Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
            rw [Prime.dvd_finsetProd_iff hpp.prime] at hd
            rcases hd with ⟨r, hr, hpr⟩
            rw [Finset.mem_filter] at hr
            have := Nat.le_of_dvd (by omega) hpr
            omega
          have hmid_pos : 0 < ∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k) :=
            Finset.prod_pos fun k _ => by have := (G.q_prime k).two_le; omega
          have htail_pos : 0 < ∏ r ∈ w.primeFactors with ¬ 2 ≤ w.factorization r,
              (w.factorization r + 1) := Finset.prod_pos (fun _ _ => by omega)
          rw [Nat.factorization_mul (Nat.mul_pos hupos hmid_pos).ne' htail_pos.ne',
            Nat.factorization_mul hupos.ne' hmid_pos.ne',
            Finsupp.add_apply, Finsupp.add_apply, hv_tail, add_zero]
          split_ifs with hp_eq3
          · subst hp_eq3
            have hvu : u.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
              ((Nat.prime_three.coprime_iff_not_dvd).mp hu_c3.symm)
            have hvm : (∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k)).factorization 3 = 0 := by
              refine Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
              rw [Prime.dvd_finsetProd_iff Nat.prime_three.prime] at hd
              rcases hd with ⟨k, hk, h3k⟩
              rw [Finset.mem_filter] at hk
              rcases (show b k = 0 ∨ b k = 1 by omega) with h0 | h1'
              · rw [h0, add_zero, G.q_sub_one k] at h3k
                rcases Nat.prime_three.dvd_mul.mp h3k with h32 | h3U
                · have := Nat.prime_three.dvd_of_dvd_pow h32; omega
                · have h3f : 3 ∈ (G.U k).primeFactors :=
                    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3U, (G.U_odd k).pos.ne'⟩
                  have := G.U_prime_gt k 3 h3f; omega
              · have heq_q : G.q k - 1 + b k = G.q k := by
                  have := (G.q_prime k).two_le; omega
                rw [heq_q] at h3k
                have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (G.q_prime k)).mp h3k
                have := q_ge_five G k; omega
            omega
          · -- p ≠ 3: u and all U_k are pairwise coprime and squarefree!
            have hnodup : ¬ p ^ 2 ∣ u * ∏ k : Fin t with ¬ 2 ≤ b k, (G.q k - 1 + b k) := by
              -- Divides u * (∏_{b k = 0} 2^(a k) * U_k) * (∏_{b k = 1} q_k); p coprime to 2 and q_k
              have hsf_all : Squarefree (u * ∏ k : Fin t, G.U k) := by
                have hsfU : ∀ s : Finset (Fin t), Squarefree (∏ k ∈ s, G.U k) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert k s hks ih =>
                    rw [Finset.prod_insert hks]
                    have hc : (G.U k).Coprime (∏ l ∈ s, G.U l) :=
                      Nat.coprime_prod_right_iff.mpr fun l hl =>
                        G.U_pairwise_coprime k l (fun he => hks (he ▸ hl))
                    exact (Nat.squarefree_mul hc).mpr ⟨G.U_sqfree k, ih⟩
                exact (Nat.squarefree_mul (Nat.coprime_prod_right_iff.mpr fun k _ =>
                  hu_cU k)).mpr ⟨husf, hsfU Finset.univ⟩
              intro hpsq
              set S0 : Finset (Fin t) := Finset.univ.filter (fun k : Fin t => ¬ 2 ≤ b k)
              have hcop_extra : ∀ k ∈ S0,
                  ∃ d : ℕ, p.Coprime d ∧ G.q k - 1 + b k ∣ d * G.U k := by
                intro k hk
                have hk' : ¬ 2 ≤ b k := (Finset.mem_filter.mp hk).2
                rcases (show b k = 0 ∨ b k = 1 by omega) with h0 | h1'
                · exact ⟨2 ^ G.a k, ((Nat.coprime_primes hpp Nat.prime_two).mpr
                    (by omega)).pow_right _, by rw [h0, add_zero, G.q_sub_one k]⟩
                · refine ⟨G.q k, (Nat.coprime_primes hpp (G.q_prime k)).mpr (hp_nq k), ?_⟩
                  have heq_q : G.q k - 1 + b k = G.q k := by
                    have := (G.q_prime k).two_le; omega
                  rw [heq_q]; exact dvd_mul_right _ _
              choose d hd_cop hd_dvd using hcop_extra
              have hprod_dvd : (∏ k ∈ S0, (G.q k - 1 + b k)) ∣
                  (∏ k ∈ S0.attach, d k.1 k.2) * (∏ k : Fin t, G.U k) := by
                have h1 : (∏ k ∈ S0, (G.q k - 1 + b k)) ∣
                    ∏ k ∈ S0.attach, (d k.1 k.2 * G.U k.1) := by
                  rw [← Finset.prod_attach S0 (fun k => G.q k - 1 + b k)]
                  exact Finset.prod_dvd_prod_of_dvd _ _ (fun k _ => hd_dvd k.1 k.2)
                rw [Finset.prod_mul_distrib, Finset.prod_attach S0 (fun k => G.U k)] at h1
                exact dvd_trans h1 (Nat.mul_dvd_mul_left _
                  (Finset.prod_dvd_prod_of_subset S0 Finset.univ G.U (Finset.subset_univ _)))
              have hpsq2 : p ^ 2 ∣ (∏ k ∈ S0.attach, d k.1 k.2) * (u * ∏ k : Fin t, G.U k) := by
                have := dvd_trans hpsq (Nat.mul_dvd_mul_left u hprod_dvd)
                rwa [← mul_assoc, mul_comm u, mul_assoc] at this
              have hcp_d : (p ^ 2).Coprime (∏ k ∈ S0.attach, d k.1 k.2) :=
                (Nat.coprime_prod_right_iff.mpr fun k _ => hd_cop k.1 k.2).pow_left 2
              have hpsq3 : p * p ∣ u * ∏ k : Fin t, G.U k := by
                rw [← sq]; exact hcp_d.dvd_of_dvd_mul_left hpsq2
              exact hpp.not_isUnit (hsf_all p hpsq3)
            have hle1 : (u * ∏ k : Fin t with ¬ 2 ≤ b k,
              (G.q k - 1 + b k)).factorization p ≤ 1 := by
              by_contra hgt
              exact hnodup ((Nat.Prime.pow_dvd_iff_le_factorization hpp
                (Nat.mul_pos hupos hmid_pos).ne').mpr (by omega))
            rwa [← Finsupp.add_apply, ← Nat.factorization_mul hupos.ne' hmid_pos.ne']
        have hvr : e_p ≤ F0.factorization p + RHS.factorization p := by
          have := (Nat.Prime.pow_dvd_iff_le_factorization hpp
            (Nat.mul_pos hF0_pos hRHS_pos).ne').mp hpw
          rwa [Nat.factorization_mul hF0_pos.ne' hRHS_pos.ne', Finsupp.add_apply] at this
        refine (Nat.Prime.pow_dvd_iff_le_factorization hpp hRHS_pos.ne').mpr ?_
        have he2 : 2 ≤ e_p := hp.2
        split_ifs at hvF0 ⊢ <;> omega
      -- Combine coprime products over Shi and Whi
      have hd1 : (∏ i ∈ Shi, G.q i ^ b i) ∣ RHS := by
        have hind : ∀ s : Finset (Fin t), s ⊆ Shi → (∏ i ∈ s, G.q i ^ b i) ∣ RHS := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s his ih =>
            rw [Finset.prod_insert his]
            have hc : (G.q i ^ b i).Coprime (∏ k ∈ s, G.q k ^ b k) :=
              (Nat.coprime_prod_right_iff.mpr fun k hk =>
                ((Nat.coprime_primes (G.q_prime i) (G.q_prime k)).mpr
                  (fun he => his (hq_inj he ▸ hk))).pow_right _).pow_left _
            exact hc.mul_dvd_of_dvd_of_dvd (hq_dvd i (hs (Finset.mem_insert_self i s)))
              (ih (fun k hk => hs (Finset.mem_insert_of_mem hk)))
        exact hind Shi Finset.Subset.rfl
      have hd2 : (∏ p ∈ Whi, p ^ (w.factorization p - 1 + if p = 3 then 1 else 0)) ∣ RHS := by
        have hind : ∀ s : Finset ℕ, s ⊆ Whi →
            (∏ p ∈ s, p ^ (w.factorization p - 1 + if p = 3 then 1 else 0)) ∣ RHS := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert p s hps ih =>
            rw [Finset.prod_insert hps]
            have hpp := Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (hs (Finset.mem_insert_self p s))).1
            have hc : (p ^ (w.factorization p - 1 + if p = 3 then 1 else 0)).Coprime
                (∏ r ∈ s, r ^ (w.factorization r - 1 + if r = 3 then 1 else 0)) :=
              (Nat.coprime_prod_right_iff.mpr fun r hr =>
                ((Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors
                  (Finset.mem_filter.mp (hs (Finset.mem_insert_of_mem hr))).1)).mpr
                    (fun he => hps (he ▸ hr))).pow_right _).pow_left _
            exact hc.mul_dvd_of_dvd_of_dvd (hp_dvd p (hs (Finset.mem_insert_self p s)))
              (ih (fun r hr => hs (Finset.mem_insert_of_mem hr)))
        exact hind Whi Finset.Subset.rfl
      have hc12 : (∏ i ∈ Shi, G.q i ^ b i).Coprime
          (∏ p ∈ Whi, p ^ (w.factorization p - 1 + if p = 3 then 1 else 0)) :=
        Nat.coprime_prod_left_iff.mpr fun i _ => Nat.coprime_prod_right_iff.mpr fun p hp => by
          have hp_w := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          exact ((hwcop i).symm.coprime_dvd_right hp_w).pow _ _
      exact hc12.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hLHS_le_RHS : LHS ≤ RHS := Nat.le_of_dvd hRHS_pos hLHS_dvd_RHS
    have hterm_q : ∀ i ∈ Shi, G.q i - 1 + b i < G.q i ^ b i := fun i hi =>
      prime_pow_gt_add_of_ge_two (by have := q_ge_five G i; omega)
        (Finset.mem_filter.mp hi).2
    have hterm_p : ∀ p ∈ Whi,
        w.factorization p + 1 < p ^ (w.factorization p - 1 + if p = 3 then 1 else 0) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp.1
      have he2 : 2 ≤ w.factorization p := hp.2
      rcases eq_or_ne p 3 with rfl | hp3
      · simp only [↓reduceIte, show w.factorization 3 - 1 + 1 = w.factorization 3 by omega]
        obtain ⟨k, hwk⟩ := Nat.exists_eq_add_of_le he2
        rw [hwk]; clear he2 hwk
        induction k with
          | zero => norm_num
          | succ k ih =>
            calc 2 + (k + 1) + 1 ≤ 3 * (2 + k + 1) := by omega
              _ < 3 * 3 ^ (2 + k) := Nat.mul_lt_mul_of_pos_left ih (by omega)
              _ = 3 ^ (2 + (k + 1)) := by ring
      · simp only [hp3, ↓reduceIte, add_zero]
        have hp5 : 5 ≤ p := by
          have hne2 : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hw_odd)
            (even_iff_two_dvd.mpr (he ▸ Nat.dvd_of_mem_primeFactors hp.1))
          have hne4 : p ≠ 4 := fun he => not_prime_four (he ▸ hpp)
          have := hpp.two_le; omega
        exact prime_pow_pred_gt_succ hp5 he2
    have hq_le : ∏ i ∈ Shi, (G.q i - 1 + b i) ≤ ∏ i ∈ Shi, G.q i ^ b i :=
      Finset.prod_le_prod' (fun i hi => (hterm_q i hi).le)
    have hp_le : ∏ p ∈ Whi, (w.factorization p + 1) ≤
        ∏ p ∈ Whi, p ^ (w.factorization p - 1 + if p = 3 then 1 else 0) :=
      Finset.prod_le_prod' (fun p hp => (hterm_p p hp).le)
    have hShi_empty : Shi = ∅ := by
      by_contra hne
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hlt : ∏ i ∈ Shi, (G.q i - 1 + b i) < ∏ i ∈ Shi, G.q i ^ b i := by
        rw [← Finset.mul_prod_erase Shi _ hi₀, ← Finset.mul_prod_erase Shi (fun i =>
          G.q i ^ b i) hi₀]
        have hrest : ∏ i ∈ Shi.erase i₀, (G.q i - 1 + b i) ≤ ∏ i ∈ Shi.erase i₀, G.q i ^ b i :=
          Finset.prod_le_prod'
            (fun i hi => (hterm_q i (Finset.mem_of_mem_erase hi)).le)
        have hrpos : 0 < ∏ i ∈ Shi.erase i₀, G.q i ^ b i :=
          Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest)
          (Nat.mul_lt_mul_of_pos_right (hterm_q i₀ hi₀) hrpos)
      have hRlt : RHS < LHS := lt_of_le_of_lt (Nat.mul_le_mul_left _ hp_le)
        (Nat.mul_lt_mul_of_pos_right hlt
          (Finset.prod_pos fun p hp => Nat.pow_pos
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos))
      omega
    have hWhi_empty : Whi = ∅ := by
      by_contra hne
      obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hlt : ∏ p ∈ Whi, (w.factorization p + 1) <
          ∏ p ∈ Whi, p ^ (w.factorization p - 1 + if p = 3 then 1 else 0) := by
        rw [← Finset.mul_prod_erase Whi _ hp₀,
          ← Finset.mul_prod_erase Whi
            (fun p => p ^ (w.factorization p - 1 + if p = 3 then 1 else 0)) hp₀]
        have hrest := prod_le_prod_of_nonneg (s := Whi.erase p₀) (fun _ _ => Nat.zero_le _)
          (fun p hp => (hterm_p p (Finset.mem_of_mem_erase hp)).le)
        have hrpos : 0 < ∏ p ∈ Whi.erase p₀,
            p ^ (w.factorization p - 1 + if p = 3 then 1 else 0) :=
          Finset.prod_pos fun p hp => Nat.pow_pos
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase
              hp)).1).pos
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest)
          (Nat.mul_lt_mul_of_pos_right (hterm_p p₀ hp₀) hrpos)
      have hRlt : RHS < LHS := lt_of_le_of_lt (Nat.mul_le_mul_right _ hq_le)
        (Nat.mul_lt_mul_of_pos_left hlt
          (Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos)))
      omega
    -- Now every b i ∈ {0, 1} and w is squarefree!
    have hbi_le : ∀ i : Fin t, b i ≤ 1 := fun i => by
      by_contra hgt
      have : i ∈ Shi := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      simp [hShi_empty] at this
    have hwsf : Squarefree w := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hpp hpsq
      have h2 : 2 ≤ w.factorization p :=
        (Nat.Prime.pow_dvd_iff_le_factorization hpp hwpos.ne').mp (by rwa [sq])
      have hmem : p ∈ Whi := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans (dvd_mul_left p p) hpsq, hwpos.ne'⟩, h2⟩
      simp [hWhi_empty] at hmem
    set B : Finset (Fin t) := {i : Fin t | b i = 0}
    have hcancel_q : 2 ^ s * w =
        2 ^ ((∑ i ∈ B, G.a i) + w.primeFactors.card) * ((∏ i ∈ B, G.U i) * u) := by
      set P1 := ∏ i : Fin t with b i = 1, G.q i
      have hP1_pos : 0 < P1 := Finset.prod_pos (fun i _ => (G.q_prime i).pos)
      have hprod_b : ∏ i : Fin t, G.q i ^ b i = P1 := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => b i = 1)]
        have h1 : ∏ i : Fin t with b i = 1, G.q i ^ b i = P1 :=
          Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2, pow_one])
        have h2 : ∏ i : Fin t with ¬ b i = 1, G.q i ^ b i = 1 :=
          Finset.prod_eq_one (fun i hi => by
            have := hbi_le i; have := (Finset.mem_filter.mp hi).2
            rw [show b i = 0 by omega, pow_zero])
        rw [h1, h2, mul_one]
      have hprod_t : ∏ i : Fin t, (G.q i - 1 + b i) =
          P1 * (2 ^ (∑ i ∈ B, G.a i) * ∏ i ∈ B, G.U i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => b i = 1)]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
          have := (G.q_prime i).two_le; omega
        · have hB_eq : Finset.univ.filter (fun i : Fin t => ¬ b i = 1) = B := by
            ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => by have h1 := hbi_le i; omega, fun h => by omega⟩
          rw [hB_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2, add_zero, G.q_sub_one i]
      rw [hprod_b, hprod_t, tau_squarefree hwsf] at hsy
      have hmul : P1 * (2 ^ s * w) =
          P1 * (2 ^ ((∑ i ∈ B, G.a i) + w.primeFactors.card) * ((∏ i ∈ B, G.U i) * u)) := by
        calc P1 * (2 ^ s * w) = 2 ^ s * (P1 * w) := by ring
          _ = u * (P1 * (2 ^ (∑ i ∈ B, G.a i) * ∏ i ∈ B, G.U i) * 2 ^ w.primeFactors.card) := hsy
          _ = P1 * (2 ^ ((∑ i ∈ B, G.a i) + w.primeFactors.card) * ((∏ i ∈ B, G.U i) * u)) := by
              rw [pow_add]; ring
      exact Nat.eq_of_mul_eq_mul_left hP1_pos hmul
    have hprodU_odd : Odd (∏ i ∈ B, G.U i) := by
      have hind : ∀ r : Finset (Fin t), Odd (∏ i ∈ r, G.U i) := by
        intro r
        induction r using Finset.induction_on with
        | empty => simp
        | insert i r hir ih => rw [Finset.prod_insert hir]; exact (G.U_odd i).mul ih
      exact hind B
    have hs_val : s = (∑ i ∈ B, G.a i) + w.primeFactors.card := by
      have h1 := congrArg (fun x => x.factorization 2) hcancel_q
      rwa [factorization_two_of_odd_mul s hw_odd,
        factorization_two_of_odd_mul _ (hprodU_odd.mul hu_odd)] at h1
    have hw_val : w = (∏ i ∈ B, G.U i) * u := by
      rw [hs_val] at hcancel_q
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hcancel_q
    have hw_card : w.primeFactors.card =
        (∑ i ∈ B, (G.U i).primeFactors.card) + u.primeFactors.card := by
      rw [hw_val]
      have hcopu : (∏ i ∈ B, G.U i).Coprime u :=
        Nat.coprime_prod_left_iff.mpr (fun i _ => (hu_cU i).symm)
      rw [hcopu.primeFactors_mul, Finset.card_union_of_disjoint hcopu.disjoint_primeFactors]
      congr 1
      have hind : ∀ r : Finset (Fin t),
          (∏ i ∈ r, G.U i).primeFactors.card = ∑ i ∈ r, (G.U i).primeFactors.card := by
        intro r
        induction r using Finset.induction_on with
        | empty => simp
        | insert i r hir ih =>
          rw [Finset.prod_insert hir, Finset.sum_insert hir]
          have hc : (G.U i).Coprime (∏ k ∈ r, G.U k) :=
            Nat.coprime_prod_right_iff.mpr (fun k hk =>
              G.U_pairwise_coprime i k (fun he => hir (he ▸ hk)))
          rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, ih]
      exact hind B
    have hweight : ∑ i ∈ B, (G.a i + (G.U i).primeFactors.card) =
        G.a j + (G.U j).primeFactors.card := by
      rw [Finset.sum_add_distrib]
      have : s = G.a j + (G.U j).primeFactors.card + u.primeFactors.card := rfl
      omega
    have hB_eq : B = {j} := superincreasing_subset_eq_singleton
      (fun i => lt_of_lt_of_le (G.a_super i) (Nat.le_add_right _ _)) B j hweight
    have hy_y₀ : y = y₀ := by
      rw [hy_eq, hw_val, hB_eq, Finset.prod_singleton]
      congr 1
      have hfeq : Finset.univ.filter (fun i : Fin t => i ≠ j) =
          Finset.univ.filter (fun i : Fin t => b i = 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi0 : i ∈ B ↔ i = j := by rw [hB_eq]; simp
        have hi0' : b i = 0 ↔ i = j := by
          simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hi0
        have := hbi_le i
        have hle1 : b i ≤ 1 := hbi_le i
        exact ⟨fun hne => by have h0 : b i ≠ 0 := mt hi0'.mp hne; omega,
          fun h1 he => by have h0 : b i = 0 := hi0'.mpr he; omega⟩
      rw [hfeq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => b i = 1)]
      have h1 : ∏ i : Fin t with b i = 1, G.q i ^ b i = ∏ i : Fin t with b i = 1, G.q i :=
        Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2, pow_one])
      have h2 : ∏ i : Fin t with ¬ b i = 1, G.q i ^ b i = 1 :=
        Finset.prod_eq_one (fun i hi => by
          have := hbi_le i; have := (Finset.mem_filter.mp hi).2
          rw [show b i = 0 by omega, pow_zero])
      rw [h1, h2, mul_one]
    rw [hy_y₀]
  · rintro rfl
    refine ⟨y₀, ?_, rfl, ?_⟩
    · have hp1 : Odd (∏ i : Fin t with i ≠ j, G.q i) := by
        have hind : ∀ r : Finset (Fin t), Odd (∏ i ∈ r, G.q i) := by
          intro r
          induction r using Finset.induction_on with
          | empty => simp
          | insert i r hir ih =>
            rw [Finset.prod_insert hir]
            exact ((G.q_prime i).odd_of_ne_two (by have := q_ge_five G i; omega)).mul ih
        exact hind _
      exact hp1.mul ((G.U_odd j).mul hu_odd)
    · rw [← hs_eq]
      have hMy₀ : M * y₀ =
          (G.q j ^ (G.q j - 2) * ∏ i : Fin t with i ≠ j, G.q i ^ (G.q i - 1)) *
          (G.U j * u) := by
        dsimp only [M, baseOdd, y₀]
        rw [← mul_assoc]
        refine congrArg (· * (G.U j * u)) ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun i => G.q i ^ (G.q i - 2)) (Finset.mem_univ j)]
        have herase : (Finset.univ.erase j : Finset (Fin t)) =
            Finset.univ.filter (fun i : Fin t => i ≠ j) := by
          ext i; simp
        rw [herase, mul_assoc]
        refine congrArg (G.q j ^ (G.q j - 2) * ·) ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_succ]
        have := (G.q_prime i).two_le
        congr 1; omega
      have hq_inj : Function.Injective G.q := G.q_strictMono.injective
      have hcop_big : (G.q j ^ (G.q j - 2) *
          ∏ i : Fin t with i ≠ j, G.q i ^ (G.q i - 1)).Coprime (G.U j * u) := by
        refine Nat.Coprime.mul_left ?_ ?_
        · exact ((G.U_coprime_q j j).symm.mul_right (hu_cq j).symm).pow_left _
        · exact Nat.coprime_prod_left_iff.mpr fun i _ =>
            ((G.U_coprime_q j i).symm.mul_right (hu_cq i).symm).pow_left _
      have hcop_qj : (G.q j ^ (G.q j - 2)).Coprime
          (∏ i : Fin t with i ≠ j, G.q i ^ (G.q i - 1)) :=
        (Nat.coprime_prod_right_iff.mpr fun i hi =>
          ((Nat.coprime_primes (G.q_prime j) (G.q_prime i)).mpr
            (fun he => (show i ≠ j from (Finset.mem_filter.mp hi).2)
              (hq_inj he.symm))).pow_right _).pow_left _
      have htau_rest : tau (∏ i : Fin t with i ≠ j, G.q i ^ (G.q i - 1)) =
          ∏ i : Fin t with i ≠ j, G.q i := by
        have hind : ∀ r : Finset (Fin t),
            tau (∏ i ∈ r, G.q i ^ (G.q i - 1)) = ∏ i ∈ r, G.q i := by
          intro r
          induction r using Finset.induction_on with
          | empty => simp [tau]
          | insert i r hir ih =>
            rw [Finset.prod_insert hir, Finset.prod_insert hir]
            have hc : (G.q i ^ (G.q i - 1)).Coprime (∏ k ∈ r, G.q k ^ (G.q k - 1)) :=
              (Nat.coprime_prod_right_iff.mpr fun k hk =>
                ((Nat.coprime_primes (G.q_prime i) (G.q_prime k)).mpr
                  (fun he => hir (hq_inj he ▸ hk))).pow_right _).pow_left _
            rw [tau_mul hc, tau_prime_pow (G.q_prime i), ih]
            have := (G.q_prime i).two_le; congr 1; omega
        exact hind _
      have htau_qj : tau (G.q j ^ (G.q j - 2)) = 2 ^ G.a j * G.U j := by
        rw [tau_prime_pow (G.q_prime j)]
        have h1 : G.q j - 2 + 1 = G.q j - 1 := by have := (G.q_prime j).two_le; omega
        rw [h1, G.q_sub_one j]
      have htau_Uu : tau (G.U j * u) = 2 ^ (G.U j).primeFactors.card * 2 ^ u.primeFactors.card := by
        rw [tau_mul (hu_cU j).symm, tau_squarefree (G.U_sqfree j), tau_squarefree husf]
      rw [hMy₀, tau_mul hcop_big, tau_mul hcop_qj, htau_qj, htau_rest, htau_Uu]
      simp only [y₀, s, pow_add]
      ring

private lemma three_pow_div_succ_mono {a b : ℕ} (hab : a ≤ b) :
    (b + 1) * 3 ^ a ≤ (a + 1) * 3 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    calc (a + (d + 1) + 1) * 3 ^ a ≤ 3 * ((a + d + 1) * 3 ^ a) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 3 * ((a + 1) * 3 ^ (a + d)) := Nat.mul_le_mul_left 3 ih
      _ = (a + 1) * 3 ^ (a + (d + 1)) := by ring

private lemma odd_div_tau_lower_of_prime_pow {y p k : ℕ} (hy : Odd y) (hp : p.Prime)
    (hk : k ≤ y.factorization p) :
    3 ^ k * tau y ≤ (k + 1) * y := by
  have hypos : 0 < y := hy.pos
  set a := y.factorization p
  set u := extractFactor y p
  have hyu : y = p ^ a * u := eq_pow_mul_extractFactor hypos.ne'
  have hcpu : p.Coprime u := coprime_extractFactor hp hypos.ne'
  have hupos : 0 < u := extractFactor_pos hypos
  have hty : tau y = (a + 1) * tau u := by
    rw [hyu, tau_mul (hcpu.pow_left a), tau_prime_pow hp]
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using tau_le_self hypos
  have ha1 : 1 ≤ a := by omega
  have hp3 : 3 ≤ p := by
    have hne2 : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hy)
      (even_iff_two_dvd.mpr (he ▸ dvd_of_fact_ne_zero (show a ≠ 0 by omega)))
    have := hp.two_le; omega
  have hpa : (a + 1) * 3 ^ k ≤ (k + 1) * p ^ a :=
    le_trans (three_pow_div_succ_mono hk)
      (Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left hp3 a))
  calc 3 ^ k * tau y = ((a + 1) * 3 ^ k) * tau u := by rw [hty]; ring
    _ ≤ ((k + 1) * p ^ a) * u := Nat.mul_le_mul hpa (tau_le_self hupos)
    _ = (k + 1) * y := by rw [hyu]; ring

private lemma z_pow_ge_two_pow_add {z m j : ℕ} (hz : 2 ^ (2 * m + 4) ≤ z) (hj : 1 ≤ j) :
    (2 ^ m + j) * 3 ^ j ≤ z ^ j := by
  have hz3 : 3 * 2 ^ (m + 1) ≤ z := by
    calc 3 * 2 ^ (m + 1) ≤ 2 ^ 2 * 2 ^ (m + 1) := by gcongr; norm_num
      _ = 2 ^ (m + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ z := hz
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d with
  | zero =>
    simp only [add_zero, pow_one]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    nlinarith
  | succ d ih =>
    have hstep : 2 ^ m + (1 + (d + 1)) ≤ 2 * (2 ^ m + (1 + d)) := by omega
    have h6 : 6 ≤ z := le_trans (by
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow; omega) hz3
    calc (2 ^ m + (1 + (d + 1))) * 3 ^ (1 + (d + 1))
        = 3 * ((2 ^ m + (1 + (d + 1))) * 3 ^ (1 + d)) := by ring
      _ ≤ 6 * ((2 ^ m + (1 + d)) * 3 ^ (1 + d)) := by
          have h2 : 2 ^ m + (1 + (d + 1)) ≤ 2 * (2 ^ m + (1 + d)) := by omega
          calc 3 * ((2 ^ m + (1 + (d + 1))) * 3 ^ (1 + d))
              ≤ 3 * (2 * (2 ^ m + (1 + d)) * 3 ^ (1 + d)) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h2)
            _ = 6 * ((2 ^ m + (1 + d)) * 3 ^ (1 + d)) := by ring
      _ ≤ z * z ^ (1 + d) := Nat.mul_le_mul h6 ih
      _ = z ^ (1 + (d + 1)) := by ring

/-- **Zero-parasite sequential shift-cluster deletion.** Given `2 ^ e * M` (`M` odd) whose shift
clusters all carry private large primes `z_s ≥ Z` without square divisors in `[e - R₀ * m, e + S]`
and with bounded squareful parts `squarefulPart (M * y) ^ 4 ≤ 2 ^ m`, keeping any subset `K` of
shift indices and deleting `I = Sigma \ K` via `c = 2 ^ (e - |I| * m) * M * ∏_{s ∈ I} z_s ^ (2^m-1)`
yields `(solutions c).ncard = ∑_{s ∈ K} (shiftCluster e M s).ncard`. -/
private lemma no_parasitic_solution_step {M e m Z R₀ Smax s₀ ν z N j W : ℕ} {I : Finset ℕ}
    {zfn : ℕ → ℕ}
    (hM : Odd M) (hMpos : 0 < M) (hm : 1 ≤ m) (h2m_pos : 1 ≤ 2 ^ m)
    (hR₀_lt : R₀ * m < e) (hcard_R : ν ≤ R₀) (hν_eq : ν = I.card + 1) (hνm_lt : ν * m < e)
    (hZ_pow : 2 ^ (2 * m + 4) ≤ Z) (hZ_M : 2 * (M + 1) < Z)
    (hZ_shift : R₀ * m + Smax + 2 < Z)
    (hZ_exp : (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M * Z < 3 ^ (Z / 2))
    (hs₀ : s₀ ∉ I)
    (hSqful : ∀ s y : ℕ, Odd y → 2 ^ s * y = (e + s + 1) * tau (M * y) →
      squarefulPart (M * y) ^ 4 ≤ 2 ^ m)
    (hNoSq : ∀ u ∈ Finset.Icc (e - R₀ * m) (e + Smax + 1),
      ∀ q : ℕ, q.Prime → Z ≤ q → ¬ q ^ 2 ∣ u)
    (hshift_cap : ∀ σ : ℕ, 2 ^ σ ≤ (e + σ + 1) * (2 ^ (R₀ * m) * tau M) → σ ≤ Smax)
    (htau_le_mul : ∀ a b : ℕ, 0 < a → 0 < b → tau (a * b) ≤ tau a * tau b)
    (hno_z_tau : ∀ y q : ℕ, Odd y → q.Prime → Z ≤ q →
      y ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y) → ¬ q ∣ tau (M * y))
    (hz_I : ∀ s ∈ I, (zfn s).Prime ∧ Z ≤ zfn s ∧ zfn s ∣ e + s + 1)
    (hz_I_le : ∀ s ∈ I, s ≤ Smax)
    (hz_I_inj : ∀ s₁ ∈ I, ∀ s₂ ∈ I, zfn s₁ = zfn s₂ → s₁ = s₂)
    (hzp : z.Prime) (hzZ : Z ≤ z) (hzd₀ : z ∣ e + s₀ + 1) (hs₀_le : s₀ ≤ Smax)
    (hz_wit₀ : ∃ y₀ : ℕ, Odd y₀ ∧ 2 ^ s₀ * y₀ = (e + s₀ + 1) * tau (M * y₀))
    (hz_ne2 : z ≠ 2) (hz_cM : z.Coprime M) (hz_neI : ∀ s ∈ I, z ≠ zfn s)
    (hj1 : 1 ≤ j) (hWpos : 0 < W) (_hz_cW : z.Coprime W)
    (hNW : N = z ^ (2 ^ m - 1 + j) * W)
    (hNeq : N = (2 ^ (e - ν * m) * M *
      (z ^ (2 ^ m - 1) * ∏ s ∈ I, zfn s ^ (2 ^ m - 1))) * N.divisors.card)
    (hW_rel : 2 ^ m * z ^ j * W = (2 ^ m + j) *
      (2 ^ (e - I.card * m) * M * ∏ s ∈ I, zfn s ^ (2 ^ m - 1)) * tau W) : False := by
  classical
  set P_I : ℕ := ∏ s ∈ I, zfn s ^ (2 ^ m - 1)
  have hPI_pos : 0 < P_I := Finset.prod_pos fun s hs => Nat.pow_pos (hz_I s hs).1.pos
  have hz_cPI : z.Coprime P_I := Nat.coprime_prod_right_iff.mpr fun s hs =>
    ((Nat.coprime_primes hzp (hz_I s hs).1).mpr (hz_neI s hs)).pow_right _
  set c_prev : ℕ := 2 ^ (e - I.card * m) * M * P_I
  set c_new : ℕ := 2 ^ (e - ν * m) * M * (z ^ (2 ^ m - 1) * P_I)
  set Bmul : ℕ := 2 ^ (R₀ * m) * tau M
  -- Extract 2 ^ (e - ν * m + σ), ∏_{s ∈ I} zfn s ^ (2^m - 1 + js s), and M * y from W
  have hbase_W : 2 ^ (e - ν * m) * M * P_I ∣ W := by
    have hd : 2 ^ (e - ν * m) * M * P_I ∣ z ^ (2 ^ m - 1 + j) * W := by
      rw [← hNW, hNeq]
      refine dvd_mul_of_dvd_left ?_ _
      simp only [c_new]; exact ⟨z ^ (2 ^ m - 1), by ring⟩
    have hcop_z : (2 ^ (e - ν * m) * M * P_I).Coprime (z ^ (2 ^ m - 1 + j)) :=
      ((((Nat.coprime_primes Nat.prime_two hzp).mpr hz_ne2.symm).pow_left _).mul_left
        hz_cM.symm |>.mul_left hz_cPI.symm).pow_right _
    exact hcop_z.dvd_of_dvd_mul_left hd
  have hv2W : e - ν * m ≤ W.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hWpos.ne').mp
      (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hbase_W)
  obtain ⟨σ, hσ_eq⟩ := Nat.exists_eq_add_of_le hv2W
  have hjs_ge : ∀ s ∈ I, 2 ^ m - 1 ≤ W.factorization (zfn s) := fun s hs =>
    (Nat.Prime.pow_dvd_iff_le_factorization (hz_I s hs).1 hWpos.ne').mp
      (dvd_trans (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun r => zfn r ^ (2 ^ m - 1)) hs) _) hbase_W)
  set js : ℕ → ℕ := fun s => W.factorization (zfn s) - (2 ^ m - 1)
  set Pfull : ℕ := ∏ s ∈ I, zfn s ^ (2 ^ m - 1 + js s)
  have hPfull_pos : 0 < Pfull := Finset.prod_pos fun s hs =>
    Nat.pow_pos (hz_I s hs).1.pos
  have hPfull_dvd_W : Pfull ∣ W := by
    have hind : ∀ r : Finset ℕ, r ⊆ I →
        (∏ s ∈ r, zfn s ^ (2 ^ m - 1 + js s)) ∣ W := by
      intro r hr
      induction r using Finset.induction_on with
      | empty => simp
      | insert s r hsr ihr =>
        rw [Finset.prod_insert hsr]
        have hsI := hr (Finset.mem_insert_self s r)
        have hsp := (hz_I s hsI).1
        have hc : (zfn s ^ (2 ^ m - 1 + js s)).Coprime
            (∏ u ∈ r, zfn u ^ (2 ^ m - 1 + js u)) :=
          (Nat.coprime_prod_right_iff.mpr fun u hu =>
            ((Nat.coprime_primes hsp (hz_I u (hr (Finset.mem_insert_of_mem hu))).1).mpr
              (fun he => hsr (hz_I_inj _ hsI _ (hr (Finset.mem_insert_of_mem hu)) he ▸
                hu))).pow_right
                  _).pow_left _
        have hexp : 2 ^ m - 1 + js s = W.factorization (zfn s) := by
          have := hjs_ge s hsI; simp only [js]; omega
        exact hc.mul_dvd_of_dvd_of_dvd (hexp ▸ Nat.ordProj_dvd W (zfn s))
          (ihr (fun u hu => hr (Finset.mem_insert_of_mem hu)))
    exact hind I Finset.Subset.rfl
  have h2_cPf : (2 ^ (e - ν * m + σ)).Coprime Pfull :=
    (Nat.coprime_prod_right_iff.mpr fun s hs => by
      have ⟨hsp, hsZ, _⟩ := hz_I s hs
      exact ((Nat.coprime_primes Nat.prime_two hsp).mpr
        (fun he => by omega)).pow_right _).pow_left _
  have hM_cPf : M.Coprime Pfull := Nat.coprime_prod_right_iff.mpr fun s hs => by
    have ⟨hsp, hsZ, _⟩ := hz_I s hs
    exact ((hsp.coprime_iff_not_dvd).mpr
      (fun hd => by have := Nat.le_of_dvd hMpos hd; omega)).symm.pow_right _
  have h2_cM : (2 ^ (e - ν * m + σ)).Coprime M :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hd => (Nat.not_even_iff_odd.mpr hM) (even_iff_two_dvd.mpr hd))).pow_left _
  have h3_dvd : 2 ^ (e - ν * m + σ) * Pfull * M ∣ W := by
    have h12 : 2 ^ (e - ν * m + σ) * Pfull ∣ W :=
      h2_cPf.mul_dvd_of_dvd_of_dvd (hσ_eq ▸ Nat.ordProj_dvd W 2) hPfull_dvd_W
    have hMd : M ∣ W := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hbase_W
    exact (h2_cM.mul_left hM_cPf.symm).mul_dvd_of_dvd_of_dvd h12 hMd
  set y := W / (2 ^ (e - ν * m + σ) * Pfull * M)
  have hW_fac : W = 2 ^ (e - ν * m + σ) * Pfull * (M * y) := by
    rw [← mul_assoc]; exact (Nat.mul_div_cancel' h3_dvd).symm
  have hypos : 0 < y := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero, mul_zero] at hW_fac; omega
  have hy_odd : Odd y := Nat.odd_iff.mpr (by
    by_contra hev
    have h2y : 2 ∣ y := by omega
    have hpow : 2 ^ (e - ν * m + σ + 1) ∣ W := by
      rcases h2y with ⟨k, hyk⟩
      rw [hW_fac, hyk, pow_succ]
      exact ⟨Pfull * M * k, by ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hWpos.ne').mp hpow
    omega)
  have hy_cI : ∀ s ∈ I, (zfn s).Coprime y := fun s hs => by
    have hsp := (hz_I s hs).1
    refine (hsp.coprime_iff_not_dvd).mpr fun hsy => ?_
    have hpow : zfn s ^ (2 ^ m - 1 + js s + 1) ∣ W := by
      rw [hW_fac, pow_succ]
      have hsd : zfn s ^ (2 ^ m - 1 + js s) ∣ Pfull :=
        Finset.dvd_prod_of_mem (fun r => zfn r ^ (2 ^ m - 1 + js r)) hs
      rcases hsd with ⟨k₁, hk₁⟩; rcases hsy with ⟨k₂, hk₂⟩
      exact ⟨2 ^ (e - ν * m + σ) * k₁ * M * k₂, by rw [hk₁, hk₂]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hsp hWpos.ne').mp hpow
    have := hjs_ge s hs; simp only [js] at hle; omega
  have htW : tau W = (e - ν * m + σ + 1) *
      (∏ s ∈ I, (2 ^ m + js s)) * tau (M * y) := by
    have hc_My : (2 ^ (e - ν * m + σ) * Pfull).Coprime (M * y) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine h2_cM.mul_right ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
          (Nat.not_even_iff_odd.mpr hy_odd) (even_iff_two_dvd.mpr hd)).pow_left _)
      · exact hM_cPf.symm.mul_right (Nat.coprime_prod_left_iff.mpr fun s hs =>
          (hy_cI s hs).pow_left _)
    have htPf : tau Pfull = ∏ s ∈ I, (2 ^ m + js s) := by
      have hind : ∀ r : Finset ℕ, r ⊆ I →
          tau (∏ s ∈ r, zfn s ^ (2 ^ m - 1 + js s)) = ∏ s ∈ r, (2 ^ m + js s) := by
        intro r hr
        induction r using Finset.induction_on with
        | empty => simp [tau]
        | insert s r hsr ihr =>
          rw [Finset.prod_insert hsr, Finset.prod_insert hsr]
          have hsI := hr (Finset.mem_insert_self s r)
          have hsp := (hz_I s hsI).1
          have hc : (zfn s ^ (2 ^ m - 1 + js s)).Coprime
              (∏ u ∈ r, zfn u ^ (2 ^ m - 1 + js u)) :=
            (Nat.coprime_prod_right_iff.mpr fun u hu =>
              ((Nat.coprime_primes hsp (hz_I u (hr (Finset.mem_insert_of_mem hu))).1).mpr
                (fun he => hsr (hz_I_inj _ hsI _ (hr (Finset.mem_insert_of_mem hu)) he ▸
                  hu))).pow_right
                    _).pow_left _
          rw [tau_mul hc, tau_prime_pow hsp,
            ihr (fun u hu => hr (Finset.mem_insert_of_mem hu))]
          congr 1; omega
      exact hind I Finset.Subset.rfl
    rw [hW_fac, tau_mul hc_My, tau_mul h2_cPf, tau_prime_pow Nat.prime_two, htPf]
  -- Reduced parasite equation!
  have hpar : 2 ^ σ * z ^ j * (∏ s ∈ I, zfn s ^ js s) * y =
      (e - ν * m + σ + 1) * (2 ^ m + j) *
        (∏ s ∈ I, (2 ^ m + js s)) * tau (M * y) := by
    have hPf_eq : Pfull = P_I * ∏ s ∈ I, zfn s ^ js s := by
      simp only [Pfull, P_I, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => pow_add _ _ _
    have hexp : e - ν * m + m = e - I.card * m := by
      have hnm : ν * m = I.card * m + m := by rw [hν_eq, add_mul, one_mul]
      omega
    have hcommon : 0 < 2 ^ (e - I.card * m) * M * P_I := by positivity
    have hmul : (2 ^ (e - I.card * m) * M * P_I) *
        (2 ^ σ * z ^ j * (∏ s ∈ I, zfn s ^ js s) * y) =
        (2 ^ (e - I.card * m) * M * P_I) *
        ((e - ν * m + σ + 1) * (2 ^ m + j) *
          (∏ s ∈ I, (2 ^ m + js s)) * tau (M * y)) := by
      calc (2 ^ (e - I.card * m) * M * P_I) *
            (2 ^ σ * z ^ j * (∏ s ∈ I, zfn s ^ js s) * y)
          = 2 ^ (e - ν * m) * 2 ^ m * 2 ^ σ * z ^ j *
            (P_I * ∏ s ∈ I, zfn s ^ js s) * (M * y) := by
            rw [← hexp, pow_add]; ring
        _ = 2 ^ m * z ^ j * W := by rw [hW_fac, hPf_eq, pow_add]; ring
        _ = (2 ^ m + j) * c_prev * tau W := hW_rel
        _ = _ := by rw [htW]; simp only [c_prev]; ring
    exact Nat.eq_of_mul_eq_mul_left hcommon hmul
  -- Auxiliary domination: ∏_{s ∈ I} (2^m + js s) ≤ 2 ^ (I.card * m) * ∏_{s ∈ I} zfn s ^ js
  -- s
  have hI_dom : ∏ s ∈ I, (2 ^ m + js s) ≤
      2 ^ (I.card * m) * ∏ s ∈ I, zfn s ^ js s := by
    have h1 : ∀ s ∈ I, 2 ^ m + js s ≤ 2 ^ m * zfn s ^ js s := by
      intro s hs
      rcases eq_or_ne (js s) 0 with h0 | hne
      · simp [h0]
      · have hz3 := z_pow_ge_two_pow_add
          (le_trans hZ_pow (hz_I s hs).2.1) (show 1 ≤ js s by omega)
        have h3pos : 1 ≤ 3 ^ js s := Nat.one_le_pow _ 3 (by omega)
        calc 2 ^ m + js s ≤ (2 ^ m + js s) * 3 ^ js s :=
              Nat.le_mul_of_pos_right _ h3pos
          _ ≤ zfn s ^ js s := hz3
          _ ≤ 2 ^ m * zfn s ^ js s := Nat.le_mul_of_pos_left _ (by positivity)
    calc ∏ s ∈ I, (2 ^ m + js s) ≤ ∏ s ∈ I, (2 ^ m * zfn s ^ js s) :=
          Finset.prod_le_prod' h1
      _ = 2 ^ (I.card * m) * ∏ s ∈ I, zfn s ^ js s := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, mul_comm m]
  have hzj_dom : (2 ^ m + j) * 3 ^ j ≤ z ^ j :=
    z_pow_ge_two_pow_add (le_trans hZ_pow hzZ) hj1
  have hIm_le : 2 ^ (I.card * m) ≤ 2 ^ (R₀ * m) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by omega))
  have hprod_ge : 2 ^ σ * 3 ^ j * y ≤
      (e - ν * m + σ + 1) * 2 ^ (R₀ * m) * tau (M * y) := by
    set Pz := ∏ s ∈ I, zfn s ^ js s
    have hPz_pos : 0 < Pz := Finset.prod_pos fun s hs =>
      Nat.pow_pos (hz_I s hs).1.pos
    set K0 := (2 ^ m + j) * Pz
    have hK0 : 0 < K0 := Nat.mul_pos (by omega) hPz_pos
    have hmul : K0 * (2 ^ σ * 3 ^ j * y) ≤
        K0 * ((e - ν * m + σ + 1) * 2 ^ (R₀ * m) * tau (M * y)) := by
      calc K0 * (2 ^ σ * 3 ^ j * y)
          = 2 ^ σ * ((2 ^ m + j) * 3 ^ j) * Pz * y := by simp only [K0]; ring
        _ ≤ 2 ^ σ * z ^ j * Pz * y := by gcongr
        _ = (e - ν * m + σ + 1) * (2 ^ m + j) *
            (∏ s ∈ I, (2 ^ m + js s)) * tau (M * y) := hpar
        _ ≤ (e - ν * m + σ + 1) * (2 ^ m + j) *
            (2 ^ (R₀ * m) * Pz) * tau (M * y) := by
            gcongr
            exact le_trans hI_dom (Nat.mul_le_mul_right Pz hIm_le)
        _ = K0 * ((e - ν * m + σ + 1) * 2 ^ (R₀ * m) * tau (M * y)) := by
            simp only [K0]; ring
    exact Nat.le_of_mul_le_mul_left hmul hK0
  -- Step 1: Bound σ ≤ Smax!
  have hσ_le : σ ≤ Smax := by
    refine hshift_cap σ ?_
    have h1 : 2 ^ σ * y ≤ (e + σ + 1) * Bmul * y := by
      have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
      calc 2 ^ σ * y ≤ 2 ^ σ * 3 ^ j * y := by
            rw [mul_assoc (2 ^ σ)]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left y
              h3j)
        _ ≤ (e - ν * m + σ + 1) * 2 ^ (R₀ * m) * tau (M * y) := hprod_ge
        _ ≤ (e + σ + 1) * 2 ^ (R₀ * m) * (tau M * y) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
              (le_trans (htau_le_mul M y hMpos hypos)
                (Nat.mul_le_mul_left _ (tau_le_self hypos)))
        _ = (e + σ + 1) * Bmul * y := by simp only [Bmul]; ring
    exact Nat.le_of_mul_le_mul_right h1 hypos
  set U := e - ν * m + σ + 1
  have hU_mem : U ∈ Finset.Icc (e - R₀ * m) (e + Smax + 1) := by
    have : ν * m ≤ R₀ * m := Nat.mul_le_mul_right m hcard_R
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hU_le : U ≤ 2 * e + Smax + 1 := by omega
  have hy_bound : y ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y) := by
    calc y ≤ 2 ^ σ * 3 ^ j * y :=
          Nat.le_mul_of_pos_left y (by positivity)
      _ ≤ U * 2 ^ (R₀ * m) * tau (M * y) := hprod_ge
      _ ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y) := by gcongr
  -- Step 2: Upper bound j < Z / 2 and js s < Z / 2 for all s ∈ I
  have h3_cap : ∀ k : ℕ, 3 ^ k ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M →
      k < Z / 2 := by
    intro k hk
    by_contra hge
    have h1 : 3 ^ (Z / 2) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hZ1 : 1 ≤ Z := by omega
    have h2 : (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M ≤
        (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M * Z :=
      Nat.le_mul_of_pos_right _ hZ1
    omega
  have hj_lt : j < Z / 2 := by
    refine h3_cap j ?_
    have h1 : 3 ^ j * y ≤ ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M) * y := by
      calc 3 ^ j * y ≤ 2 ^ σ * 3 ^ j * y := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ U * 2 ^ (R₀ * m) * tau (M * y) := hprod_ge
        _ ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * (tau M * y) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hU_le)
              (le_trans (htau_le_mul M y hMpos hypos)
                (Nat.mul_le_mul_left _ (tau_le_self hypos)))
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 hypos
  have hjs_lt : ∀ s ∈ I, js s < Z / 2 := by
    intro s₀' hs₀'
    rcases eq_or_ne (js s₀') 0 with h0 | hne
    · rw [h0]; omega
    refine h3_cap (js s₀') ?_
    have hdom_s : (2 ^ m + js s₀') * 3 ^ js s₀' ≤ zfn s₀' ^ js s₀' :=
      z_pow_ge_two_pow_add (le_trans hZ_pow (hz_I s₀' hs₀').2.1) (by omega)
    have hI_dom' : 3 ^ js s₀' * ∏ s ∈ I, (2 ^ m + js s) ≤
        2 ^ (R₀ * m) * ∏ s ∈ I, zfn s ^ js s := by
      rw [← Finset.mul_prod_erase I (fun s => 2 ^ m + js s) hs₀',
        ← Finset.mul_prod_erase I (fun s => zfn s ^ js s) hs₀']
      have hrest : ∏ s ∈ I.erase s₀', (2 ^ m + js s) ≤
          2 ^ (I.card * m) * ∏ s ∈ I.erase s₀', zfn s ^ js s := by
        calc ∏ s ∈ I.erase s₀', (2 ^ m + js s)
            ≤ ∏ s ∈ I.erase s₀', (2 ^ m * zfn s ^ js s) :=
              Finset.prod_le_prod' fun s hs => by
                have hsI := Finset.mem_of_mem_erase hs
                rcases eq_or_ne (js s) 0 with h0 | h1
                · simp [h0]
                · have hz3 := z_pow_ge_two_pow_add (j := js s)
                    (le_trans hZ_pow (hz_I s hsI).2.1) (by omega)
                  have h3p : 1 ≤ 3 ^ js s := Nat.one_le_pow _ _ (by omega)
                  have h2p : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                  exact le_trans (Nat.le_mul_of_pos_right _ h3p)
                    (le_trans hz3 (Nat.le_mul_of_pos_left _ h2p))
          _ = 2 ^ ((I.erase s₀').card * m) * ∏ s ∈ I.erase s₀', zfn s ^ js s := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, mul_comm m]
          _ ≤ 2 ^ (I.card * m) * ∏ s ∈ I.erase s₀', zfn s ^ js s :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_right m (Finset.card_erase_le)))
      calc 3 ^ js s₀' * ((2 ^ m + js s₀') * ∏ s ∈ I.erase s₀', (2 ^ m + js s))
          = ((2 ^ m + js s₀') * 3 ^ js s₀') * ∏ s ∈ I.erase s₀', (2 ^ m + js s) := by ring
        _ ≤ zfn s₀' ^ js s₀' * (2 ^ (R₀ * m) * ∏ s ∈ I.erase s₀', zfn s ^ js s) :=
            Nat.mul_le_mul hdom_s (le_trans hrest (Nat.mul_le_mul_right _ hIm_le))
        _ = 2 ^ (R₀ * m) * (zfn s₀' ^ js s₀' * ∏ s ∈ I.erase s₀', zfn s ^ js s) := by ring
    set K1 := (2 ^ m + j) * (∏ s ∈ I, zfn s ^ js s) * y
    have hK1 : 0 < K1 := by
      refine Nat.mul_pos (Nat.mul_pos (by omega) ?_) hypos
      exact Finset.prod_pos fun s hs => Nat.pow_pos (hz_I s hs).1.pos
    have hmul : K1 * 3 ^ js s₀' ≤
        K1 * ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M) := by
      have hzj' : 2 ^ m + j ≤ z ^ j :=
        le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hzj_dom
      calc K1 * 3 ^ js s₀'
          ≤ 2 ^ σ * z ^ j * (∏ s ∈ I, zfn s ^ js s) * y * 3 ^ js s₀' := by
            simp only [K1]
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (le_trans hzj'
                (Nat.le_mul_of_pos_left _ (by positivity)))))
        _ = U * (2 ^ m + j) * (3 ^ js s₀' * ∏ s ∈ I, (2 ^ m + js s)) * tau (M * y) := by
            rw [hpar]; ring
        _ ≤ (2 * e + Smax + 1) * (2 ^ m + j) *
            (2 ^ (R₀ * m) * ∏ s ∈ I, zfn s ^ js s) * (tau M * y) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hU_le) hI_dom')
              (le_trans (htau_le_mul M y hMpos hypos)
                (Nat.mul_le_mul_left _ (tau_le_self hypos)))
        _ = K1 * ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M) := by simp only [K1]; ring
    exact Nat.le_of_mul_le_mul_left hmul hK1
  -- Consequently, for any prime q ≥ Z: q ^ k ∣ LHS of hpar → q ^ k ∣ U!
  have h2m_lt_Z : ∀ k < Z / 2, 2 ^ m + k < Z := fun k hk => by
    have : 2 * 2 ^ m < Z := by
      calc 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
        _ < 2 ^ (2 * m + 4) := Nat.pow_lt_pow_right (by omega) (by omega)
        _ ≤ Z := hZ_pow
    omega
  have hdvd_U_of_pow : ∀ q k : ℕ, q.Prime → Z ≤ q →
      q ^ k ∣ 2 ^ σ * z ^ j * (∏ s ∈ I, zfn s ^ js s) * y → q ^ k ∣ U := by
    intro q k hqp hqZ hqd
    rw [hpar] at hqd
    have hcop_rest : q.Coprime ((2 ^ m + j) * (∏ s ∈ I, (2 ^ m + js s)) * tau (M * y)) := by
      refine (Nat.Coprime.mul_right ?_ ?_).mul_right ?_
      · exact (hqp.coprime_iff_not_dvd).mpr fun hd =>
          absurd (Nat.le_of_dvd (by omega) hd) (not_le.mpr
            (lt_of_lt_of_le (h2m_lt_Z j hj_lt) hqZ))
      · refine Nat.coprime_prod_right_iff.mpr fun s hs =>
          (hqp.coprime_iff_not_dvd).mpr fun hd =>
            absurd (Nat.le_of_dvd (by omega) hd) (not_le.mpr
              (lt_of_lt_of_le (h2m_lt_Z (js s) (hjs_lt s hs)) hqZ))
      · exact (hqp.coprime_iff_not_dvd).mpr (hno_z_tau y q hy_odd hqp hqZ hy_bound)
    have hrearr : U * (2 ^ m + j) * (∏ s ∈ I, (2 ^ m + js s)) * tau (M * y) =
        ((2 ^ m + j) * (∏ s ∈ I, (2 ^ m + js s)) * tau (M * y)) * U := by ring
    rw [hrearr] at hqd
    exact (hcop_rest.pow_left k).dvd_of_dvd_mul_left hqd
  -- Step 3: j = 1, σ = ν * m + s₀, and js s = 0 for every s ∈ I!
  have hj_eq1 : j = 1 := by
    by_contra hne1
    have hj2 : 2 ≤ j := by omega
    have hsq : z ^ 2 ∣ U := hdvd_U_of_pow z 2 hzp hzZ
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.pow_dvd_pow z hj2) _) _) _)
    exact hNoSq U hU_mem z hzp hzZ hsq
  have hz_U : z ∣ U := by
    simpa using hdvd_U_of_pow z 1 hzp hzZ
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (hj_eq1 ▸ dvd_rfl) _) _) _)
  have hσ_val : σ = ν * m + s₀ := by
    have hνR : ν * m ≤ R₀ * m := Nat.mul_le_mul_right m hcard_R
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (e + s₀ + 1) - U = ν * m + s₀ - σ := by simp only [U]; omega
      have hd : z ∣ ν * m + s₀ - σ := hdiff ▸ Nat.dvd_sub hzd₀ hz_U
      have := Nat.le_of_dvd (by omega) hd; omega
    · have hdiff : U - (e + s₀ + 1) = σ - (ν * m + s₀) := by simp only [U]; omega
      have hd : z ∣ σ - (ν * m + s₀) := hdiff ▸ Nat.dvd_sub hz_U hzd₀
      have := Nat.le_of_dvd (by omega) hd; omega
  have hjs_zero : ∀ s ∈ I, js s = 0 := by
    intro s hs
    by_contra hne0
    have ⟨hsp, hsZ, hsd⟩ := hz_I s hs
    have hs_le : s ≤ Smax := hz_I_le s hs
    have hs_U : zfn s ∣ U := by
      simpa using hdvd_U_of_pow (zfn s) 1 hsp hsZ
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans
          (by simpa using Nat.pow_dvd_pow (zfn s) (show 1 ≤ js s by omega))
          (Finset.dvd_prod_of_mem (fun r => zfn r ^ js r) hs)) _) _)
    have hσ_s : σ = ν * m + s := by
      have hνR : ν * m ≤ R₀ * m := Nat.mul_le_mul_right m hcard_R
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd : zfn s ∣ ν * m + s - σ :=
          (show (e + s + 1) - U = ν * m + s - σ by simp only [U]; omega) ▸
            Nat.dvd_sub hsd hs_U
        have := Nat.le_of_dvd (by omega) hd; omega
      · have hd : zfn s ∣ σ - (ν * m + s) :=
          (show U - (e + s + 1) = σ - (ν * m + s) by simp only [U]; omega) ▸
            Nat.dvd_sub hs_U hsd
        have := Nat.le_of_dvd (by omega) hd; omega
    have : s = s₀ := by omega
    exact hs₀ (this ▸ hs)
  -- Step 4: Reduced j = 1 identity contradicts two_pow_lt_squarefulPart_pow_four!
  have hU_eq : U = e + s₀ + 1 := by simp only [U, hσ_val]; omega
  have hprod_js1 : ∏ s ∈ I, zfn s ^ js s = 1 :=
    Finset.prod_eq_one (fun s hs => by simp [hjs_zero s hs])
  have hprod_js2 : ∏ s ∈ I, (2 ^ m + js s) = 2 ^ (I.card * m) := by
    rw [Finset.prod_congr rfl (fun s hs => show 2 ^ m + js s = 2 ^ m by
      simp [hjs_zero s hs]),
      Finset.prod_const, ← pow_mul, mul_comm m]
  rw [hj_eq1, pow_one, hprod_js1, mul_one, hprod_js2, hU_eq, hσ_val] at hpar
  have hred : 2 ^ (m + s₀) * z * y = (e + s₀ + 1) * (2 ^ m + 1) * tau (M * y) := by
    have hsplit_pow : 2 ^ (ν * m + s₀) = 2 ^ (I.card * m) * 2 ^ (m + s₀) := by
      rw [← pow_add]; congr 1; rw [hν_eq]; ring
    rw [hsplit_pow] at hpar
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (I.card * m))
      (by linarith)
  obtain ⟨y₀, hy₀_odd, hy₀_eq⟩ := hz_wit₀
  have hzy₀ : z ∣ y₀ := by
    have hd : z ∣ 2 ^ s₀ * y₀ := by rw [hy₀_eq]; exact dvd_mul_of_dvd_left hzd₀ _
    exact (hzp.dvd_mul.mp hd).resolve_left fun h2 =>
      hz_ne2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp (hzp.dvd_of_dvd_pow h2))
  have hnz2_y₀ : ¬ z ^ 2 ∣ y₀ := by
    intro hsq
    have hd : z ^ 2 ∣ (e + s₀ + 1) * tau (M * y₀) := by
      rw [← hy₀_eq]; exact dvd_mul_of_dvd_right hsq _
    have hy₀_b : y₀ ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y₀) := by
      calc y₀ ≤ 2 ^ s₀ * y₀ := Nat.le_mul_of_pos_left y₀ (by positivity)
        _ = (e + s₀ + 1) * tau (M * y₀) := hy₀_eq
        _ ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y₀) :=
            Nat.mul_le_mul_right _ (le_trans (by omega)
              (Nat.le_mul_of_pos_right _ (by positivity)))
    have hcop_t : (z ^ 2).Coprime (tau (M * y₀)) :=
      ((hzp.coprime_iff_not_dvd).mpr
        (hno_z_tau y₀ z hy₀_odd hzp hzZ hy₀_b)).pow_left 2
    exact hNoSq (e + s₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) z hzp hzZ
      (hcop_t.dvd_of_dvd_mul_right hd)
  set ybar := y₀ / z
  have hy₀_fac : y₀ = z * ybar := (Nat.mul_div_cancel' hzy₀).symm
  have hz_cyb : z.Coprime ybar := (hzp.coprime_iff_not_dvd).mpr fun hd =>
    hnz2_y₀ (by rw [hy₀_fac, sq]; exact Nat.mul_dvd_mul_left z hd)
  have hyb_odd : Odd ybar := hy₀_odd.of_dvd_nat ⟨z, by rw [hy₀_fac, mul_comm]⟩
  have htau_y₀ : tau (M * y₀) = 2 * tau (M * ybar) := by
    have h1 : M * y₀ = z * (M * ybar) := by rw [hy₀_fac]; ring
    rw [h1, tau_mul (hz_cM.mul_right hz_cyb),
      show tau z = 2 by simpa using tau_prime_pow (k := 1) hzp]
  have hsqful_eq : squarefulPart (M * ybar) = squarefulPart (M * y₀) := by
    have h1 : M * y₀ = z * (M * ybar) := by rw [hy₀_fac]; ring
    rw [h1, squarefulPart_mul (hz_cM.mul_right hz_cyb),
      squarefulPart_eq_one_of_squarefree hzp.squarefree, one_mul]
  have hobs_eq : 2 ^ (m + 1) * (M * y) * tau (M * ybar) =
      (2 ^ m + 1) * (M * ybar) * tau (M * y) := by
    have hcommon : 0 < 2 ^ s₀ * z * (e + s₀ + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) hzp.pos) (Nat.succ_pos _)
    have hmul : (2 ^ s₀ * z * (e + s₀ + 1)) *
        (2 ^ (m + 1) * (M * y) * tau (M * ybar)) =
        (2 ^ s₀ * z * (e + s₀ + 1)) *
        ((2 ^ m + 1) * (M * ybar) * tau (M * y)) := by
      calc (2 ^ s₀ * z * (e + s₀ + 1)) * (2 ^ (m + 1) * (M * y) * tau (M * ybar))
          = (2 ^ (m + s₀) * z * y) * ((e + s₀ + 1) * (2 * tau (M * ybar))) * M := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = ((e + s₀ + 1) * (2 ^ m + 1) * tau (M * y)) *
            (2 ^ s₀ * (z * ybar)) * M := by
            rw [hred, ← htau_y₀, ← hy₀_eq, hy₀_fac]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left hcommon hmul
  have hlt := two_pow_lt_squarefulPart_pow_four m (M * ybar) (M * y) hm
    (hM.mul hyb_odd) (hM.mul hy_odd) hobs_eq
  rw [hsqful_eq] at hlt
  have hle := hSqful s₀ y₀ hy₀_odd hy₀_eq
  omega

private lemma exists_pruned_solutions_ncard {M e m Z R₀ Smax k : ℕ}
    (hM : Odd M) (hm : 1 ≤ m)
    (hcard_le : (solutions (2 ^ e * M)).ncard ≤ R₀)
    (hem : R₀ * m + 1 ≤ e)
    (hSmax_bound : 2 * ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M) < 2 ^ Smax)
    (hZ_pow : 2 ^ (2 * m + 4) ≤ Z)
    (hZ_M : 2 * (M + 1) < Z)
    (hZ_shift : R₀ * m + Smax + 2 < Z)
    (hZ_exp : (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M * Z < 3 ^ (Z / 2))
    (hSqful : ∀ s y : ℕ, Odd y → 2 ^ s * y = (e + s + 1) * tau (M * y) →
      squarefulPart (M * y) ^ 4 ≤ 2 ^ m)
    (hLargePrime : ∀ s y : ℕ, Odd y → 2 ^ s * y = (e + s + 1) * tau (M * y) →
      ∃ z : ℕ, z.Prime ∧ Z ≤ z ∧ z ∣ e + s + 1)
    (hNoSq : ∀ u ∈ Finset.Icc (e - R₀ * m) (e + Smax + 1),
      ∀ z : ℕ, z.Prime → Z ≤ z → ¬ z ^ 2 ∣ u)
    (hSingles : k ≤ ({s ∈ Finset.range (Smax + 1) |
      (shiftCluster e M s).ncard = 1}).card) :
    ∃ c : ℕ, 2 ^ (e - R₀ * m) ≤ c ∧ (solutions c).ncard = k := by
  classical
  have hMpos : 0 < M := hM.pos
  have hfin_sol : (solutions (2 ^ e * M)).Finite :=
    finite_solutions _ (Nat.mul_pos (Nat.pow_pos (by omega)) hM.pos)
  set Sol : Finset ℕ := hfin_sol.toFinset
  set Sigma : Finset ℕ := Sol.image (fun n => n.factorization 2 - e)
  have hSig_card : Sigma.card ≤ R₀ := by
    calc Sigma.card ≤ Sol.card := Finset.card_image_le
      _ = (solutions (2 ^ e * M)).ncard := (Set.ncard_eq_toFinset_card _ hfin_sol).symm
      _ ≤ R₀ := hcard_le
  -- Exponential shift cap: any σ with 2 ^ σ ≤ (e + σ + 1) * 2 ^ (R₀ * m) * tau M has σ ≤ Smax
  set Bmul : ℕ := 2 ^ (R₀ * m) * tau M
  have hBmul_pos : 0 < Bmul := Nat.mul_pos (by positivity) (tau_pos hMpos)
  have hshift_cap : ∀ σ : ℕ, 2 ^ σ ≤ (e + σ + 1) * Bmul → σ ≤ Smax := by
    intro σ hσ
    by_contra hgt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Smax + 1 ≤ σ by omega)
    have hind : ∀ j : ℕ, (2 * e + Smax + 1 + (j + 1)) * Bmul < 2 ^ (Smax + 1 + j) := by
      intro j
      induction j with
      | zero =>
        rw [show Smax + 1 + 0 = Smax + 1 by omega, pow_succ]
        have h1 : (2 * e + Smax + 1 + 1) * Bmul ≤ 2 * ((2 * e + Smax + 1) * Bmul) := by
          calc (2 * e + Smax + 1 + 1) * Bmul ≤ (2 * (2 * e + Smax + 1)) * Bmul :=
                Nat.mul_le_mul_right Bmul (by omega)
            _ = 2 * ((2 * e + Smax + 1) * Bmul) := by ring
        have h2 : 2 * ((2 * e + Smax + 1) * Bmul) < 2 ^ Smax := by
          simpa only [Bmul, mul_assoc] using hSmax_bound
        calc (2 * e + (Smax + 1) + 1) * Bmul = (2 * e + Smax + 1 + 1) * Bmul := by ring
          _ < 2 ^ Smax := lt_of_le_of_lt h1 h2
          _ ≤ 2 ^ Smax * 2 := by omega
      | succ j ih =>
        rw [show Smax + 1 + (j + 1) = (Smax + 1 + j) + 1 by omega, pow_succ]
        have : 2 * e + Smax + 1 + (j + 1 + 1) ≤ 2 * (2 * e + Smax + 1 + (j + 1)) := by omega
        nlinarith
    have := hind d
    have : e + (Smax + 1 + d) + 1 ≤ 2 * e + Smax + 1 + (d + 1) := by omega
    nlinarith
  have hSig_le : ∀ s ∈ Sigma, s ≤ Smax := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
    have hns : n ∈ solutions (2 ^ e * M) := hfin_sol.mem_toFinset.mp hn
    obtain ⟨s', y, hy, rfl, hsy⟩ := (mem_solutions_two_pow_mul_iff hM).mp hns
    rw [mul_assoc, factorization_two_of_odd_mul (e + s') (hM.mul hy),
      Nat.add_sub_cancel_left]
    refine hshift_cap s' ?_
    have h1 : 2 ^ s' * y ≤ (e + s' + 1) * (tau M * y) := by
      rw [hsy]
      refine Nat.mul_le_mul_left _ ?_
      -- tau (M * y) ≤ tau M * tau y ≤ tau M * y
      have htau_sub : tau (M * y) ≤ tau M * tau y := by
        have hmap : (M * y).divisors ⊆
            (M.divisors ×ˢ y.divisors).image (fun p => p.1 * p.2) := by
          intro d hd
          have hdvd := Nat.dvd_of_mem_divisors hd
          set d₁ := Nat.gcd d M
          have hd₁_d : d₁ ∣ d := Nat.gcd_dvd_left d M
          have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d hMpos
          set d₂ := d / d₁
          have hdd : d = d₁ * d₂ := (Nat.mul_div_cancel' hd₁_d).symm
          have hd₂_y : d₂ ∣ y := by
            have hc : d₂.Coprime (M / d₁) := by
              have hg := Nat.gcd_div (Nat.gcd_dvd_left d M) (Nat.gcd_dvd_right d M)
              rw [Nat.div_self hd₁_pos] at hg
              exact hg
            have hmul_dvd : d₁ * d₂ ∣ d₁ * ((M / d₁) * y) := by
              rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d M), ← hdd]
              exact hdvd
            exact hc.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hd₁_pos).mp hmul_dvd)
          exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M, hMpos.ne'⟩,
              Nat.mem_divisors.mpr ⟨hd₂_y, hy.pos.ne'⟩⟩, hdd.symm⟩
        calc tau (M * y) ≤ ((M.divisors ×ˢ y.divisors).image _).card :=
              Finset.card_le_card hmap
          _ ≤ (M.divisors ×ˢ y.divisors).card := Finset.card_image_le
          _ = tau M * tau y := Finset.card_product _ _
      exact le_trans htau_sub (Nat.mul_le_mul_left _ (tau_le_self hy.pos))
    have h2 : 2 ^ s' ≤ (e + s' + 1) * tau M :=
      Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) hy.pos
    calc 2 ^ s' ≤ (e + s' + 1) * tau M := h2
      _ ≤ (e + s' + 1) * (2 ^ (R₀ * m) * tau M) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  -- Reusable submultiplicativity tau (a * b) ≤ tau a * tau b
  have htau_le_mul : ∀ a b : ℕ, 0 < a → 0 < b → tau (a * b) ≤ tau a * tau b := by
    intro a b ha hb
    have hmap : (a * b).divisors ⊆
        (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      set d₁ := Nat.gcd d a
      have hd₁p : 0 < d₁ := Nat.gcd_pos_of_pos_right d ha
      set d₂ := d / d₁
      have hdd : d = d₁ * d₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
      have hc : d₂.Coprime (a / d₁) := by
        have hg := Nat.gcd_div (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_right d a)
        rwa [Nat.div_self hd₁p] at hg
      have hmd : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
        rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d a), ← hdd]
        exact Nat.dvd_of_mem_divisors hd
      exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
          Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left
            ((Nat.mul_dvd_mul_iff_left hd₁p).mp hmd), hb.ne'⟩⟩, hdd.symm⟩
    exact le_trans (Finset.card_le_card hmap)
      (le_trans Finset.card_image_le (by simp [tau]))
  -- No prime z ≥ Z can divide tau (M * y) whenever y ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau(M*y)
  have hno_z_tau : ∀ y z : ℕ, Odd y → z.Prime → Z ≤ z →
      y ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y) → ¬ z ∣ tau (M * y) := by
    intro y z hy hzp hzZ hyle hzd
    rw [tau_eq_prod (Nat.mul_pos hMpos hy.pos).ne', Prime.dvd_finsetProd_iff hzp.prime] at hzd
    rcases hzd with ⟨p, hp, hzp_d⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hv_ge : Z ≤ (M * y).factorization p + 1 :=
      le_trans hzZ (Nat.le_of_dvd (by omega) hzp_d)
    rw [Nat.factorization_mul hMpos.ne' hy.pos.ne', Finsupp.add_apply] at hv_ge
    have hvM : M.factorization p ≤ M :=
      le_trans Nat.lt_two_pow_self.le
        (le_trans (Nat.pow_le_pow_left hpp.two_le _) (Nat.le_of_dvd hMpos (Nat.ordProj_dvd M p)))
    have hvy : Z / 2 ≤ y.factorization p := by omega
    have h1 : 3 ^ (Z / 2) * tau y ≤ Z * y :=
      le_trans (odd_div_tau_lower_of_prime_pow hy hpp hvy) (Nat.mul_le_mul_right y (by omega))
    have h2 : Z * y ≤ ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M * Z) * tau y := by
      calc Z * y ≤ Z * ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y)) :=
            Nat.mul_le_mul_left Z hyle
        _ ≤ Z * ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * (tau M * tau y)) :=
            Nat.mul_le_mul_left Z (Nat.mul_le_mul_left _ (htau_le_mul M y hMpos hy.pos))
        _ = ((2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau M * Z) * tau y := by ring
    have h3 := Nat.le_of_mul_le_mul_right (le_trans h1 h2) (tau_pos hy.pos)
    omega
  -- Choose private prime zfn s ≥ Z for every s ∈ Sigma
  have hz_exists : ∀ s : ℕ, s ∈ Sigma →
      ∃ z : ℕ, z.Prime ∧ Z ≤ z ∧ z ∣ e + s + 1 ∧
        (∃ y₀ : ℕ, Odd y₀ ∧ 2 ^ s * y₀ = (e + s + 1) * tau (M * y₀)) := by
    intro s hs
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨s', y, hy, rfl, hsy⟩ :=
      (mem_solutions_two_pow_mul_iff hM).mp (hfin_sol.mem_toFinset.mp hn)
    rw [mul_assoc, factorization_two_of_odd_mul (e + s') (hM.mul hy), Nat.add_sub_cancel_left]
    obtain ⟨z, hzp, hzZ, hzd⟩ := hLargePrime s' y hy hsy
    exact ⟨z, hzp, hzZ, hzd, y, hy, hsy⟩
  set zfn : ℕ → ℕ := fun s => if hs : s ∈ Sigma then (hz_exists s hs).choose else 0
  have hz_spec : ∀ s ∈ Sigma, (zfn s).Prime ∧ Z ≤ zfn s ∧ zfn s ∣ e + s + 1 := by
    intro s hs
    simp only [zfn, dif_pos hs]
    have h := (hz_exists s hs).choose_spec
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hz_wit : ∀ s ∈ Sigma, ∃ y₀ : ℕ, Odd y₀ ∧ 2 ^ s * y₀ = (e + s + 1) * tau (M * y₀) := by
    intro s hs
    exact (hz_exists s hs).choose_spec.2.2.2
  -- zfn s divides n iff n ∈ shiftCluster e M s (for n ∈ solutions (2 ^ e * M))
  have hz_cluster : ∀ s ∈ Sigma, ∀ n ∈ solutions (2 ^ e * M),
      zfn s ∣ n ↔ n ∈ shiftCluster e M s := by
    intro s hs n hn
    have ⟨hzp, hzZ, hzd⟩ := hz_spec s hs
    have hs_le : s ≤ Smax := hSig_le s hs
    have hz_odd : zfn s ≠ 2 := by intro he; omega
    obtain ⟨s', y, hy, rfl, hsy⟩ := (mem_solutions_two_pow_mul_iff hM).mp hn
    have hs'_mem : s' ∈ Sigma := by
      refine Finset.mem_image.mpr ⟨2 ^ (e + s') * M * y, hfin_sol.mem_toFinset.mpr hn, ?_⟩
      rw [mul_assoc, factorization_two_of_odd_mul (e + s') (hM.mul hy), Nat.add_sub_cancel_left]
    have hs'_le : s' ≤ Smax := hSig_le s' hs'_mem
    have hmem_iff : 2 ^ (e + s') * M * y ∈ shiftCluster e M s ↔ s' = s := by
      simp only [shiftCluster, Set.mem_sep_iff, hn, true_and]
      rw [mul_assoc, factorization_two_of_odd_mul (e + s') (hM.mul hy)]
      omega
    rw [hmem_iff]
    constructor
    · intro hzn
      have hzy : zfn s ∣ y := by
        rcases hzp.dvd_mul.mp hzn with h1 | h2
        · rcases hzp.dvd_mul.mp h1 with h2p | hMd
          · exact absurd (hzp.dvd_of_dvd_pow h2p) (by
              rw [Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two]; exact hz_odd)
          · have := Nat.le_of_dvd hMpos hMd; omega
        · exact h2
      have hzd_rhs : zfn s ∣ (e + s' + 1) * tau (M * y) := by
        rw [← hsy]; exact dvd_mul_of_dvd_right hzy _
      have hyle : y ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y) := by
        calc y ≤ 2 ^ s' * y := Nat.le_mul_of_pos_left y (by positivity)
          _ = (e + s' + 1) * tau (M * y) := hsy
          _ ≤ (2 * e + Smax + 1) * 2 ^ (R₀ * m) * tau (M * y) :=
              Nat.mul_le_mul_right _ (le_trans (show e + s' + 1 ≤ 2 * e + Smax + 1 by omega)
                (Nat.le_mul_of_pos_right _ (by positivity)))
      have hzd_es' : zfn s ∣ e + s' + 1 :=
        (hzp.dvd_mul.mp hzd_rhs).resolve_right (hno_z_tau y (zfn s) hy hzp hzZ hyle)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : zfn s ∣ (e + s + 1) - (e + s' + 1) := Nat.dvd_sub hzd hzd_es'
        have hle := Nat.le_of_dvd (by omega) hsub; omega
      · have hsub : zfn s ∣ (e + s' + 1) - (e + s + 1) := Nat.dvd_sub hzd_es' hzd
        have hle := Nat.le_of_dvd (by omega) hsub; omega
    · intro hss'
      have hzd_lhs : zfn s ∣ 2 ^ s' * y := by
        rw [hsy, hss']; exact dvd_mul_of_dvd_left hzd _
      have hzy : zfn s ∣ y := (hzp.dvd_mul.mp hzd_lhs).resolve_left (fun h2p =>
        hz_odd ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp (hzp.dvd_of_dvd_pow h2p)))
      exact dvd_mul_of_dvd_right hzy _
  have hz_inj : Set.InjOn zfn ↑Sigma := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe] at hs₁ hs₂
    have ⟨hzp, hzZ, hd₁⟩ := hz_spec s₁ hs₁
    have hd₂ : zfn s₁ ∣ e + s₂ + 1 := heq ▸ (hz_spec s₂ hs₂).2.2
    have h1 := hSig_le s₁ hs₁
    have h2 := hSig_le s₂ hs₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd₂ hd₁); omega
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd₁ hd₂); omega
  -- Inductive cluster deletion over any subset I ⊆ Sigma!
  have hprune : ∀ I : Finset ℕ, I ⊆ Sigma →
      solutions (2 ^ (e - I.card * m) * M * ∏ s ∈ I, zfn s ^ (2 ^ m - 1)) =
      (fun n => (∏ s ∈ I, zfn s ^ (2 ^ m - 1)) * n) ''
        {n ∈ solutions (2 ^ e * M) | n.factorization 2 - e ∉ I} := by
    intro I hI
    induction I using Finset.induction_on with
    | empty => simp
    | insert s₀ I hs₀ ih =>
      have hs₀_Sig : s₀ ∈ Sigma := hI (Finset.mem_insert_self s₀ I)
      have hI_Sig : I ⊆ Sigma := fun s hs => hI (Finset.mem_insert_of_mem hs)
      specialize ih hI_Sig
      set z := zfn s₀
      have ⟨hzp, hzZ, hzd₀⟩ := hz_spec s₀ hs₀_Sig
      have hs₀_le : s₀ ≤ Smax := hSig_le s₀ hs₀_Sig
      have hz_ne2 : z ≠ 2 := by intro he; omega
      have hz_cM : z.Coprime M := (hzp.coprime_iff_not_dvd).mpr
        (fun hd => by have := Nat.le_of_dvd hMpos hd; omega)
      have hz_neI : ∀ s ∈ I, z ≠ zfn s := fun s hs he =>
        hs₀ (hz_inj hs₀_Sig (hI_Sig hs) he ▸ hs)
      set P_I : ℕ := ∏ s ∈ I, zfn s ^ (2 ^ m - 1)
      have hPI_pos : 0 < P_I := Finset.prod_pos fun s hs =>
        Nat.pow_pos (hz_spec s (hI_Sig hs)).1.pos
      have hz_cPI : z.Coprime P_I := Nat.coprime_prod_right_iff.mpr fun s hs =>
        ((Nat.coprime_primes hzp (hz_spec s (hI_Sig hs)).1).mpr (hz_neI s hs)).pow_right _
      have hcard_ins : (insert s₀ I).card = I.card + 1 := Finset.card_insert_of_notMem hs₀
      have hcard_R : I.card + 1 ≤ R₀ := le_trans (hcard_ins ▸ Finset.card_le_card hI) hSig_card
      set ν := I.card + 1
      have hνm_lt : ν * m < e := by
        have : ν * m ≤ R₀ * m := Nat.mul_le_mul_right m hcard_R; omega
      set c_prev := 2 ^ (e - I.card * m) * M * P_I
      set c_new := 2 ^ (e - ν * m) * M * (z ^ (2 ^ m - 1) * P_I)
      have hc_eq : 2 ^ (e - (insert s₀ I).card * m) * M *
          ∏ s ∈ insert s₀ I, zfn s ^ (2 ^ m - 1) = c_new := by
        rw [hcard_ins, Finset.prod_insert hs₀]
      rw [hc_eq, Finset.prod_insert hs₀]
      have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      ext N
      constructor
      · -- Forward: N ∈ solutions c_new → j = 0 (since j ≥ 1 is empty!)
        rintro ⟨hNpos, hNeq⟩
        have hz_dvd_N : z ^ (2 ^ m - 1) ∣ N := by
          rw [hNeq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
        have hvN : 2 ^ m - 1 ≤ N.factorization z :=
          (Nat.Prime.pow_dvd_iff_le_factorization hzp hNpos.ne').mp hz_dvd_N
        obtain ⟨j, hj_eq⟩ := Nat.exists_eq_add_of_le hvN
        set W := extractFactor N z
        have hWpos : 0 < W := extractFactor_pos hNpos
        have hz_cW : z.Coprime W := coprime_extractFactor hzp hNpos.ne'
        have hNW : N = z ^ (2 ^ m - 1 + j) * W := by
          rw [← hj_eq]; exact eq_pow_mul_extractFactor hNpos.ne'
        have htN : tau N = (2 ^ m + j) * tau W := by
          rw [hNW, tau_mul (hz_cW.pow_left _), tau_prime_pow hzp]
          congr 1; omega
        have hW_rel : 2 ^ m * z ^ j * W = (2 ^ m + j) * c_prev * tau W := by
          have h1 : z ^ (2 ^ m - 1) * (2 ^ m * z ^ j * W) =
              z ^ (2 ^ m - 1) * ((2 ^ m + j) * c_prev * tau W) := by
            have hexp : e - ν * m + m = e - I.card * m := by
              have : ν * m = I.card * m + m := by simp [ν, add_mul]
              omega
            calc z ^ (2 ^ m - 1) * (2 ^ m * z ^ j * W)
                = 2 ^ m * (z ^ (2 ^ m - 1 + j) * W) := by rw [pow_add]; ring
              _ = 2 ^ m * N := by rw [← hNW]
              _ = 2 ^ m * (c_new * ((2 ^ m + j) * tau W)) := by
                  rw [hNeq]; change 2 ^ m * (c_new * tau N) = _; rw [htN]
              _ = z ^ (2 ^ m - 1) * ((2 ^ m + j) *
                  (2 ^ (e - ν * m) * 2 ^ m * M * P_I) * tau W) := by simp only [c_new]; ring
              _ = z ^ (2 ^ m - 1) * ((2 ^ m + j) * c_prev * tau W) := by
                  rw [← pow_add, hexp]
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hzp.pos) h1
        rcases eq_or_ne j 0 with rfl | hj_ne
        · -- Subcase j = 0: exact bijection with {W ∈ solutions c_prev | ¬ z ∣ W}!
          simp only [pow_zero, mul_one, add_zero] at hW_rel hNW
          have hW_sol : W ∈ solutions c_prev := ⟨hWpos,
            Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ m)
              (by calc 2 ^ m * W = 2 ^ m * (c_prev * tau W) := by linarith)⟩
          rw [ih] at hW_sol
          rcases hW_sol with ⟨n, ⟨hnsol, hnI⟩, hWn⟩
          dsimp only at hWn; rw [← hWn] at hNW hz_cW
          have hz_nn : ¬ z ∣ n := fun hd =>
            ((hzp.coprime_iff_not_dvd).mp hz_cW) (dvd_mul_of_dvd_right hd P_I)
          have hns₀ : n.factorization 2 - e ≠ s₀ := by
            intro heq
            have hcl : n ∈ shiftCluster e M s₀ := by
              refine ⟨hnsol, ?_⟩
              obtain ⟨s', y', hy', rfl, _⟩ := (mem_solutions_two_pow_mul_iff hM).mp hnsol
              rw [mul_assoc, factorization_two_of_odd_mul (e + s') (hM.mul hy')] at heq ⊢
              omega
            exact hz_nn ((hz_cluster s₀ hs₀_Sig n hnsol).mpr hcl)
          refine ⟨n, ⟨hnsol, fun hmem => ?_⟩, by dsimp only; rw [hNW]; ring⟩
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact hns₀ h1
          · exact hnI h2
        · -- Subcase j ≥ 1: zero parasitic solutions by no_parasitic_solution_step
          exact False.elim (no_parasitic_solution_step hM hMpos hm h2m_pos (by omega) hcard_R rfl
            hνm_lt hZ_pow hZ_M hZ_shift hZ_exp hs₀ hSqful hNoSq hshift_cap htau_le_mul hno_z_tau
            (fun s hs => hz_spec s (hI_Sig hs)) (fun s hs => hSig_le s (hI_Sig hs))
            (fun s₁ h₁ s₂ h₂ he => hz_inj (hI_Sig h₁) (hI_Sig h₂) he)
            hzp hzZ hzd₀ hs₀_le (hz_wit s₀ hs₀_Sig) hz_ne2 hz_cM hz_neI
            (by omega) hWpos hz_cW hNW hNeq hW_rel)
      · -- Reverse: every z ^ (2^m - 1) * P_I * n with n.factorization 2 - e ∉ insert s₀ I is a sol
        rintro ⟨n, ⟨hnsol, hnins⟩, rfl⟩
        have hns₀ : n.factorization 2 - e ≠ s₀ :=
          fun h => hnins (h ▸ Finset.mem_insert_self s₀ I)
        have hnI : n.factorization 2 - e ∉ I := fun h => hnins (Finset.mem_insert_of_mem h)
        have hW_sol : P_I * n ∈ solutions c_prev := by
          rw [ih]; exact ⟨n, ⟨hnsol, hnI⟩, rfl⟩
        have hz_nn : ¬ z ∣ n := by
          intro hzn
          have hcl := (hz_cluster s₀ hs₀_Sig n hnsol).mp hzn
          exact hns₀ (by rw [hcl.2, Nat.add_sub_cancel_left])
        have hz_cW : z.Coprime (P_I * n) :=
          hz_cPI.mul_right ((hzp.coprime_iff_not_dvd).mpr hz_nn)
        rcases hW_sol with ⟨hWpos, hWeq⟩
        dsimp only
        have hzp_pow : 0 < z ^ (2 ^ m - 1) := Nat.pow_pos hzp.pos
        refine ⟨Nat.mul_pos (Nat.mul_pos hzp_pow hPI_pos) (Nat.pos_of_mul_pos_left hWpos), ?_⟩
        change z ^ (2 ^ m - 1) * P_I * n = c_new * tau (z ^ (2 ^ m - 1) * P_I * n)
        rw [mul_assoc (z ^ (2 ^ m - 1)), tau_mul (hz_cW.pow_left _), tau_prime_pow hzp,
          show 2 ^ m - 1 + 1 = 2 ^ m by omega]
        have hexp : e - ν * m + m = e - I.card * m := by
          have hnm : ν * m = I.card * m + m := by simp [ν, add_mul]
          omega
        calc z ^ (2 ^ m - 1) * (P_I * n)
            = z ^ (2 ^ m - 1) * (c_prev * tau (P_I * n)) := congrArg _ hWeq
          _ = z ^ (2 ^ m - 1) * (2 ^ (e - ν * m) * 2 ^ m * M * P_I * tau (P_I * n)) := by
              simp only [c_prev]; rw [← pow_add, hexp]
          _ = c_new * (2 ^ m * tau (P_I * n)) := by simp only [c_new]; ring
  -- Select k singleton clusters K ⊆ Sigma and delete I = Sigma \ K!
  set Singles := {s ∈ Finset.range (Smax + 1) | (shiftCluster e M s).ncard = 1}
  have hSingles_sub : Singles ⊆ Sigma := by
    intro s hs
    have h1 : (shiftCluster e M s).ncard = 1 := (Finset.mem_filter.mp hs).2
    obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero (show (shiftCluster e M s).ncard ≠ 0 by omega)
    refine Finset.mem_image.mpr ⟨n, hfin_sol.mem_toFinset.mpr hn.1, ?_⟩
    rw [hn.2, Nat.add_sub_cancel_left]
  obtain ⟨K, hKS, hKcard⟩ := Finset.exists_subset_card_eq hSingles
  have hK_Sig : K ⊆ Sigma := Finset.Subset.trans hKS hSingles_sub
  set I := Sigma \ K
  have hI_Sig : I ⊆ Sigma := Finset.sdiff_subset
  set P := ∏ s ∈ I, zfn s ^ (2 ^ m - 1)
  have hP_pos : 0 < P := Finset.prod_pos fun s hs =>
    Nat.pow_pos (hz_spec s (hI_Sig hs)).1.pos
  set c := 2 ^ (e - I.card * m) * M * P
  refine ⟨c, ?_, ?_⟩
  · have hIR : I.card * m ≤ R₀ * m :=
      Nat.mul_le_mul_right m (le_trans (Finset.card_le_card hI_Sig) hSig_card)
    calc 2 ^ (e - R₀ * m) ≤ 2 ^ (e - I.card * m) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 ^ (e - I.card * m) * (M * P) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hMpos hP_pos)
      _ = c := by ring
  · rw [hprune I hI_Sig,
      Set.ncard_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hP_pos h)]
    have hrem : {n ∈ solutions (2 ^ e * M) | n.factorization 2 - e ∉ I} =
        ⋃ s ∈ (↑K : Set ℕ), shiftCluster e M s := by
      ext n
      simp only [Set.mem_sep_iff, Set.mem_iUnion, Finset.mem_coe, I, Finset.mem_sdiff]
      constructor
      · rintro ⟨hn, hnI⟩
        have hsSig : n.factorization 2 - e ∈ Sigma :=
          Finset.mem_image.mpr ⟨n, hfin_sol.mem_toFinset.mpr hn, rfl⟩
        have hsK : n.factorization 2 - e ∈ K := by
          by_contra hnk; exact hnI ⟨hsSig, hnk⟩
        obtain ⟨s', y', hy', rfl, _⟩ := (mem_solutions_two_pow_mul_iff hM).mp hn
        have hveq : (2 ^ (e + s') * M * y').factorization 2 = e + s' := by
          rw [mul_assoc, factorization_two_of_odd_mul (e + s') (hM.mul hy')]
        rw [hveq, Nat.add_sub_cancel_left] at hsK
        exact ⟨s', hsK, hn, hveq⟩
      · rintro ⟨s, hsK, hn, hveq⟩
        refine ⟨hn, fun ⟨_, hnk⟩ => hnk ?_⟩
        rwa [hveq, Nat.add_sub_cancel_left]
    rw [hrem]
    -- Sum of ncard over pairwise disjoint finite singleton sets over K equals K.card = k
    have hind : ∀ r : Finset ℕ, r ⊆ K →
        (⋃ s ∈ (↑r : Set ℕ), shiftCluster e M s).ncard = r.card := by
      intro r hr
      induction r using Finset.induction_on with
      | empty => simp
      | insert s r hsr ihr =>
        have hsK : s ∈ K := hr (Finset.mem_insert_self s r)
        have hrK : r ⊆ K := fun u hu => hr (Finset.mem_insert_of_mem hu)
        have hu_eq : (⋃ u ∈ (↑(insert s r) : Set ℕ), shiftCluster e M u) =
            shiftCluster e M s ∪ (⋃ u ∈ (↑r : Set ℕ), shiftCluster e M u) := by
          ext n; simp
        have hdisj : Disjoint (shiftCluster e M s)
            (⋃ u ∈ (↑r : Set ℕ), shiftCluster e M u) := by
          refine Set.disjoint_left.mpr fun n hn1 hn2 => ?_
          simp only [Set.mem_iUnion, Finset.mem_coe] at hn2
          rcases hn2 with ⟨u, hur, hnu⟩
          have : s = u := by have := hn1.2; have := hnu.2; omega
          exact hsr (this ▸ hur)
        have hf1 : (shiftCluster e M s).Finite := hfin_sol.subset (fun _ h => h.1)
        have hf2 : (⋃ u ∈ (↑r : Set ℕ), shiftCluster e M u).Finite :=
          hfin_sol.subset (fun _ h => by
            simp only [Set.mem_iUnion, Finset.mem_coe] at h
            rcases h with ⟨_, _, hu⟩; exact hu.1)
        have h1 : (shiftCluster e M s).ncard = 1 := (Finset.mem_filter.mp (hKS hsK)).2
        rw [hu_eq, Set.ncard_union_eq hdisj hf1 hf2, h1, ihr hrK,
          Finset.card_insert_of_notMem hsr, add_comm]
    rw [hind K Finset.Subset.rfl, hKcard]

/-! ### Section 6: First/second moment counting and Markov tail bounds at scale `X = 2 ^ (2 ^ N)` -/

/-- Squarefree density lower bound coprime to `P = forbProd G`: for every `X` large enough (relative
to `G`) and shift offset `S ≤ X / 100`, at least `X / 4` integers `u ∈ Ioc (X + S) (2 * X)` are
squarefree and coprime to `P`. -/
private lemma card_squarefree_coprime_forbProd_ge {t : ℕ} (ht : 1 ≤ t) (G : GoodPrimeTuple t) :
    ∃ X₀ : ℕ, ∀ X S : ℕ, X₀ ≤ X → 100 * S ≤ X →
      (X : ℝ) / 5 ≤
        ((({u ∈ Finset.Ioc (X + S) (2 * X) |
          Squarefree u ∧ u.Coprime (forbProd G)}).card : ℕ) : ℝ) := by
  classical
  set P := forbProd G
  have hPpos : 0 < P := by
    refine Nat.mul_pos (Nat.mul_pos (by omega)
      (Finset.prod_pos fun i _ => (G.q_prime i).pos))
      (Finset.prod_pos fun i _ => (G.U_odd i).pos)
  -- Lower bound φ(P) / P ≥ 31 / 100
  have hphi_ratio : (31 : ℝ) / 100 ≤ ((P.totient : ℕ) : ℝ) / (P : ℝ) := by
    have hq_inj : Function.Injective G.q := G.q_strictMono.injective
    have hc6q : (6 : ℕ).Coprime (∏ i : Fin t, G.q i) := Nat.coprime_prod_right_iff.mpr fun i _ => by
      have hqi := G.q_prime i
      have hgt := G.q_gt i
      have hc2 : (2 : ℕ).Coprime (G.q i) := (Nat.coprime_primes Nat.prime_two hqi).mpr (by omega)
      have hc3 : (3 : ℕ).Coprime (G.q i) := (Nat.coprime_primes Nat.prime_three hqi).mpr (by omega)
      simpa using hc2.mul_left hc3
    have hc6U : (6 : ℕ).Coprime (∏ i : Fin t, G.U i) := Nat.coprime_prod_right_iff.mpr fun i _ => by
      have hc2 : (2 : ℕ).Coprime (G.U i) := Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hd => (Nat.not_even_iff_odd.mpr (G.U_odd i)) (even_iff_two_dvd.mpr hd))
      have hc3 : (3 : ℕ).Coprime (G.U i) := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => by
        have := G.U_prime_gt i 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd,
          (G.U_odd i).pos.ne'⟩)
        omega
      simpa using hc2.mul_left hc3
    have hcqU : (∏ i : Fin t, G.q i).Coprime (∏ i : Fin t, G.U i) :=
      Nat.coprime_prod_left_iff.mpr fun i _ =>
        Nat.coprime_prod_right_iff.mpr fun j _ => (G.U_coprime_q j i).symm
    have htot_P : ((P.totient : ℕ) : ℝ) / (P : ℝ) =
        ((1 : ℝ) / 3) *
        (∏ i : Fin t, (((G.q i - 1 : ℕ) : ℝ) / (G.q i : ℝ))) *
        (∏ i : Fin t, (((G.U i).totient : ℕ) : ℝ) / (G.U i : ℝ)) := by
      simp only [P, forbProd]
      rw [Nat.totient_mul (hc6U.mul_left hcqU), Nat.totient_mul hc6q]
      have ht6 : Nat.totient 6 = 2 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num,
          Nat.totient_mul (by norm_num), Nat.totient_prime Nat.prime_two,
          Nat.totient_prime Nat.prime_three]
      have htq : (∏ i : Fin t, G.q i).totient = ∏ i : Fin t, (G.q i - 1) := by
        have hind : ∀ s : Finset (Fin t),
            (∏ i ∈ s, G.q i).totient = ∏ i ∈ s, (G.q i - 1) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s his ih =>
            rw [Finset.prod_insert his, Finset.prod_insert his,
              Nat.totient_mul (Nat.coprime_prod_right_iff.mpr fun j hj =>
                (Nat.coprime_primes (G.q_prime i) (G.q_prime j)).mpr
                  (fun he => his (hq_inj he ▸ hj))),
              Nat.totient_prime (G.q_prime i), ih]
        exact hind Finset.univ
      have htU : (∏ i : Fin t, G.U i).totient = ∏ i : Fin t, (G.U i).totient := by
        have hind : ∀ s : Finset (Fin t),
            (∏ i ∈ s, G.U i).totient = ∏ i ∈ s, (G.U i).totient := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s his ih =>
            rw [Finset.prod_insert his, Finset.prod_insert his,
              Nat.totient_mul (Nat.coprime_prod_right_iff.mpr fun j hj =>
                G.U_pairwise_coprime i j (fun he => his (he ▸ hj))), ih]
        exact hind Finset.univ
      rw [ht6, htq, htU, Finset.prod_div_distrib, Finset.prod_div_distrib]
      push_cast; ring
    -- Weierstrass inequality: ∏_{x ∈ s} (1 - f x) ≥ 1 - ∑_{x ∈ s} f x when 0 ≤ f x ≤ 1
    have hweier : ∀ {α : Type} (s : Finset α) (f : α → ℝ),
        (∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) → 1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
      intro α s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.prod_insert has]
        have ⟨ha0, ha1⟩ := hf a (Finset.mem_insert_self a s)
        have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        have hsnn : 0 ≤ ∑ x ∈ s, f x :=
          Finset.sum_nonneg (fun x hx => (hf x (Finset.mem_insert_of_mem hx)).1)
        calc 1 - (f a + ∑ x ∈ s, f x)
            ≤ (1 - f a) * (1 - ∑ x ∈ s, f x) := by nlinarith
          _ ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) := mul_le_mul_of_nonneg_left hih (by linarith)
    have hq_prod : (99 : ℝ) / 100 ≤ ∏ i : Fin t, (((G.q i - 1 : ℕ) : ℝ) / (G.q i : ℝ)) := by
      have heq : ∀ i : Fin t, ((G.q i - 1 : ℕ) : ℝ) / (G.q i : ℝ) =
          1 - (1 : ℝ) / (G.q i : ℝ) := fun i => by
        have hqpos : (0 : ℝ) < G.q i := by exact_mod_cast (G.q_prime i).pos
        rw [Nat.cast_sub (G.q_prime i).one_lt.le, Nat.cast_one]; field_simp
      rw [Finset.prod_congr rfl (fun i _ => heq i)]
      refine le_trans ?_ (hweier Finset.univ (fun i => (1 : ℝ) / (G.q i : ℝ)) fun i _ =>
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (G.q_prime i).one_lt.le)
          (by positivity)⟩)
      have hsum : ∑ i : Fin t, (1 : ℝ) / (G.q i : ℝ) ≤ (1 : ℝ) / 100 := by
        calc ∑ i : Fin t, (1 : ℝ) / (G.q i : ℝ)
            ≤ ∑ _i : Fin t, (1 : ℝ) / ((20000 * t : ℕ) : ℝ) :=
              Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left zero_le_one
                (by positivity) (by exact_mod_cast (G.q_gt i).le)
          _ = (t : ℝ) / (20000 * (t : ℝ)) := by simp; ring
          _ ≤ (1 : ℝ) / 100 := by
              have htr : (0 : ℝ) < t := by exact_mod_cast ht
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hU_prod : (99 : ℝ) / 100 ≤
        ∏ i : Fin t, (((G.U i).totient : ℕ) : ℝ) / (G.U i : ℝ) := by
      have hper : ∀ i : Fin t,
          1 - (1 : ℝ) / ((100 * t : ℕ) : ℝ) ≤ (((G.U i).totient : ℕ) : ℝ) / (G.U i : ℝ) := by
        intro i
        have hsf := G.U_sqfree i
        have hratio : (((G.U i).totient : ℕ) : ℝ) / (G.U i : ℝ) =
            ∏ p ∈ (G.U i).primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
          have hind : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
              (((∏ p ∈ s, p).totient : ℕ) : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) =
              ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ)) := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert p s hps ih =>
              have hpp := hs p (Finset.mem_insert_self p s)
              have hc : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
                (Nat.coprime_primes hpp (hs r (Finset.mem_insert_of_mem hr))).mpr
                  (fun he => hps (he ▸ hr))
              rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hc,
                Nat.totient_prime hpp, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
                ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))]
              congr 1
              have hpr : (0 : ℝ) < p := by exact_mod_cast hpp.pos
              rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]; field_simp
          have := hind (G.U i).primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
          rwa [Nat.prod_primeFactors_of_squarefree hsf] at this
        rw [hratio]
        have hw1 := hweier (G.U i).primeFactors (fun p => (1 : ℝ) / (p : ℝ)) fun p hp =>
          ⟨by positivity, div_le_one_of_le₀
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) (by positivity)⟩
        linarith [G.U_inv_sum i]
      calc (99 : ℝ) / 100 = 1 - ∑ _i : Fin t, (1 : ℝ) / ((100 * t : ℕ) : ℝ) := by
            have htr : (0 : ℝ) < t := by exact_mod_cast ht
            simp; field_simp; ring
        _ ≤ ∏ _i : Fin t, (1 - (1 : ℝ) / ((100 * t : ℕ) : ℝ)) :=
            hweier Finset.univ (fun _ : Fin t => (1 : ℝ) / ((100 * t : ℕ) : ℝ))
              fun _ _ => ⟨by positivity,
              div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ 100 * t by omega)) (by positivity)⟩
        _ ≤ ∏ i : Fin t, (((G.U i).totient : ℕ) : ℝ) / (G.U i : ℝ) :=
            prod_le_prod_of_nonneg (fun _ _ => by
              have : (1 : ℝ) / ((100 * t : ℕ) : ℝ) ≤ 1 :=
                div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ 100 * t by omega)) (by positivity)
              linarith) (fun i _ => hper i)
    rw [htot_P]
    calc (31 : ℝ) / 100 ≤ ((1 : ℝ) / 3) * ((99 : ℝ) / 100) * ((99 : ℝ) / 100) := by norm_num
      _ ≤ ((1 : ℝ) / 3) * (∏ i : Fin t, (((G.q i - 1 : ℕ) : ℝ) / (G.q i : ℝ))) *
            (∏ i : Fin t, (((G.U i).totient : ℕ) : ℝ) / (G.U i : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_prod (by norm_num)) hU_prod
            (by norm_num) (by linarith)
  -- Direct subtraction over primes p ≥ 5: p ≤ 100 exact mod p^2 * P, p > 100 trivial mod p^2
  refine ⟨10000 * (P + 100) ^ 2, fun X S hX hS => ?_⟩
  set N₁ := X + S
  set N₂ := 2 * X
  set L := N₂ - N₁
  have hN₁₂ : N₁ ≤ N₂ := by omega
  have hL_ge : (99 : ℝ) / 100 * (X : ℝ) ≤ (L : ℝ) := by
    have : 99 * X ≤ 100 * L := by omega
    have hr : (99 : ℝ) * (X : ℝ) ≤ 100 * (L : ℝ) := by exact_mod_cast this
    linarith
  have hL_le : (L : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show L ≤ X by omega)
  set Cop := {u ∈ Finset.Ioc N₁ N₂ | u.Coprime P}
  -- Count Cop ≥ φ(P) * (L / P)
  have hCop_ge : ((P.totient : ℕ) : ℝ) / (P : ℝ) * (L : ℝ) - (P : ℝ) ≤ ((Cop.card : ℕ) : ℝ) := by
    have hpart : Cop.card = ∑ r ∈ Finset.range P with r.Coprime P,
        ({u ∈ Finset.Ioc N₁ N₂ | u ≡ r [MOD P]}).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u
        simp only [Cop, Finset.mem_biUnion]
        constructor
        · intro hu
          have ⟨huI, hc⟩ := Finset.mem_filter.mp hu
          refine ⟨u % P, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hPpos), ?_⟩,
            Finset.mem_filter.mpr ⟨huI, (Nat.mod_eq_of_lt (Nat.mod_lt u hPpos)).symm⟩⟩
          rw [← Nat.mod_add_div u P, mul_comm P] at hc
          exact (Nat.coprime_add_mul_right_left (u % P) P (u / P)).mp hc
        · rintro ⟨r, hr, hu⟩
          have ⟨hrP, hc⟩ := Finset.mem_filter.mp hr
          have ⟨huI, hmod⟩ := Finset.mem_filter.mp hu
          change u % P = r % P at hmod
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hrP)] at hmod
          refine Finset.mem_filter.mpr ⟨huI, ?_⟩
          have h1 := (Nat.coprime_add_mul_right_left (u % P) P (u / P)).mpr (hmod.symm ▸ hc)
          rwa [mul_comm (u / P), Nat.mod_add_div] at h1
      · intro r₁ hr₁ r₂ hr₂ hne
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => hne ?_
        have h1 : u % P = r₁ % P := (Finset.mem_filter.mp hu₁).2
        have h2 : u % P = r₂ % P := (Finset.mem_filter.mp hu₂).2
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)] at h1
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)] at h2
        omega
    have hge_nat : P.totient * (L / P) ≤ Cop.card := by
      rw [hpart, Nat.totient_eq_card_coprime]
      have : ∀ r ∈ ({r ∈ Finset.range P | r.Coprime P}),
          L / P ≤ ({u ∈ Finset.Ioc N₁ N₂ | u ≡ r [MOD P]}).card := fun r _ =>
        card_modEq_Ioc_ge hPpos hN₁₂
      simpa [Nat.coprime_comm] using Finset.card_nsmul_le_sum _ _ _ this
    have hdiv : (L : ℝ) / (P : ℝ) - 1 ≤ ((L / P : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hPpos)]
      have h1 := Nat.div_add_mod L P; have h2 := Nat.mod_lt L hPpos
      have : L ≤ (L / P + 1) * P := by
        calc L = P * (L / P) + L % P := (Nat.div_add_mod L P).symm
          _ ≤ P * (L / P) + P := Nat.add_le_add_left h2.le _
          _ = (L / P + 1) * P := by ring
      exact_mod_cast this
    have hpt_le : ((P.totient : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.totient_le P
    have h1 : ((P.totient : ℕ) : ℝ) * ((L : ℝ) / (P : ℝ) - 1) ≤ ((Cop.card : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by exact_mod_cast hge_nat)
    linarith [show ((P.totient : ℕ) : ℝ) * ((L : ℝ) / (P : ℝ) - 1) =
      ((P.totient : ℕ) : ℝ) / (P : ℝ) * (L : ℝ) - ((P.totient : ℕ) : ℝ) by ring]
  -- Upper bound non-squarefree elements of Cop: every such u has p ^ 2 ∣ u for a prime 5 ≤ p ≤
  -- √(2X)
  set NonSf := {u ∈ Cop | ¬ Squarefree u}
  have hNonSf_le : ((NonSf.card : ℕ) : ℝ) ≤
      ((1 : ℝ) / 25 + (1 : ℝ) / 49 + (1 : ℝ) / 10) *
        (((P.totient : ℕ) : ℝ) / (P : ℝ) * (L : ℝ)) +
      (100 : ℝ) * (P : ℝ) + ((L : ℝ) / 100 + ((Nat.sqrt N₂ : ℕ) : ℝ)) := by
    set Psmall := {p ∈ Finset.Icc 5 100 | p.Prime ∧ ¬ p ∣ P}
    set Plarge := Finset.Ioc 100 (Nat.sqrt N₂)
    have hsub : NonSf ⊆
        (Psmall.biUnion (fun p => {u ∈ Cop | p ^ 2 ∣ u})) ∪
        (Plarge.biUnion (fun p => {u ∈ Finset.Ioc N₁ N₂ | u ≡ 0 [MOD p ^ 2]})) := by
      intro u hu
      simp only [NonSf, Cop, Finset.mem_filter, Finset.mem_Ioc] at hu
      rw [Nat.squarefree_iff_prime_squarefree] at hu
      have ⟨p, hpp, hpsq⟩ : ∃ p, p.Prime ∧ p * p ∣ u := by
        by_contra hall
        exact hu.2 fun p hpp hpd =>
          absurd ⟨p, hpp, hpd⟩ hall
      have hpP : ¬ p ∣ P := fun hd =>
        hpp.not_dvd_one (hu.1.2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans (dvd_mul_left p p) hpsq) hd)
      have hp5 : 5 ≤ p := by
        have h2 : p ≠ 2 := fun he => hpP (he ▸ by
          unfold P forbProd; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _)
        have h3 : p ≠ 3 := fun he => hpP (he ▸ by
          unfold P forbProd; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _)
        have h4 : p ≠ 4 := fun he => not_prime_four (he ▸ hpp)
        have := hpp.two_le; omega
      have hpsqrt : p ≤ Nat.sqrt N₂ := Nat.le_sqrt.mpr
        (le_trans (Nat.le_of_dvd (by omega) hpsq) hu.1.1.2)
      by_cases hp100 : p ≤ 100
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hp100⟩, hpp, hpP⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hu.1.1, hu.1.2⟩,
              by rwa [sq]⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_Ioc.mpr ⟨by omega, hpsqrt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hu.1.1,
              Nat.modEq_zero_iff_dvd.mpr (by rwa [sq])⟩⟩)
    have hsm_per : ∀ p ∈ Psmall, ((({u ∈ Cop | p ^ 2 ∣ u}).card : ℕ) : ℝ) ≤
        (((P.totient : ℕ) : ℝ) / (P : ℝ) * (L : ℝ)) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + (P : ℝ) := by
      intro p hp
      have ⟨_, hpp, hpP⟩ := Finset.mem_filter.mp hp
      have hcop_p : P.Coprime (p ^ 2) := ((hpp.coprime_iff_not_dvd).mpr hpP).symm.pow_right 2
      have hsub_r : {u ∈ Cop | p ^ 2 ∣ u} ⊆
          ({r ∈ Finset.range P | r.Coprime P}).biUnion
            (fun r => {u ∈ Finset.Ioc N₁ N₂ | u ≡ r [MOD P] ∧ p ^ 2 ∣ u}) := by
        intro u hu
        have ⟨huC, hup⟩ := Finset.mem_filter.mp hu
        have ⟨huI, hc⟩ := Finset.mem_filter.mp huC
        refine Finset.mem_biUnion.mpr ⟨u % P,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hPpos), ?_⟩,
          Finset.mem_filter.mpr ⟨huI,
            (Nat.mod_eq_of_lt (Nat.mod_lt u hPpos)).symm, hup⟩⟩
        rw [← Nat.mod_add_div u P, mul_comm P] at hc
        exact (Nat.coprime_add_mul_right_left (u % P) P (u / P)).mp hc
      have hper_r : ∀ r ∈ ({r ∈ Finset.range P | r.Coprime P}),
          ((({u ∈ Finset.Ioc N₁ N₂ | u ≡ r [MOD P] ∧ p ^ 2 ∣ u}).card : ℕ) : ℝ) ≤
          (L : ℝ) / ((P * p ^ 2 : ℕ) : ℝ) + 1 := fun r _ => by
        have ha := abs_card_modEq_dvd_Ioc_sub (r := r) hPpos (Nat.pow_pos hpp.pos) hcop_p hN₁₂
        linarith [(abs_le.mp ha).2]
      have hpt_eq : ({r ∈ Finset.range P | r.Coprime P}).card = P.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext r; simp [Nat.coprime_comm]
      have hpt_le : ((P.totient : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.totient_le P
      calc ((({u ∈ Cop | p ^ 2 ∣ u}).card : ℕ) : ℝ)
          ≤ ∑ r ∈ Finset.range P with r.Coprime P,
              ((({u ∈ Finset.Ioc N₁ N₂ | u ≡ r [MOD P] ∧ p ^ 2 ∣ u}).card : ℕ) : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hsub_r) Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ Finset.range P with _r.Coprime P,
              ((L : ℝ) / ((P * p ^ 2 : ℕ) : ℝ) + 1) := Finset.sum_le_sum hper_r
        _ = ((P.totient : ℕ) : ℝ) * ((L : ℝ) / ((P * p ^ 2 : ℕ) : ℝ) + 1) := by
            rw [Finset.sum_const, hpt_eq, nsmul_eq_mul]
        _ ≤ _ := by push_cast; rw [mul_add, mul_one]; linarith [show
            ((P.totient : ℕ) : ℝ) * ((L : ℝ) / ((P : ℝ) * (p : ℝ) ^ 2)) =
            (((P.totient : ℕ) : ℝ) / (P : ℝ) * (L : ℝ)) * ((1 : ℝ) / ((p : ℝ) ^ 2)) by ring]
    have hsm_inv : ∑ p ∈ Psmall, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        (1 : ℝ) / 25 + (1 : ℝ) / 49 + (1 : ℝ) / 10 := by
      have hsp := (Finset.sum_filter_add_sum_filter_not Psmall (fun p => p ≤ 10)
        (fun p => (1 : ℝ) / ((p : ℝ) ^ 2))).symm
      rw [hsp]
      have h1 : ∑ p ∈ Psmall with p ≤ 10, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
          (1 : ℝ) / 25 + (1 : ℝ) / 49 := by
        have hsub57 : {p ∈ Psmall | p ≤ 10} ⊆ ({5, 7} : Finset ℕ) := by
          intro p hp
          simp only [Psmall, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton] at hp ⊢
          have ⟨⟨⟨hp5, _⟩, hpp, _⟩, hp10⟩ := hp
          have hne : ∀ k : ℕ, 2 ≤ k → ¬ Nat.Prime (2 * k) := fun k hk h =>
            absurd (h.eq_one_or_self_of_dvd 2 ⟨k, rfl⟩) (by omega)
          have hn9 : ¬ Nat.Prime 9 := fun h =>
            absurd (h.eq_one_or_self_of_dvd 3 ⟨3, rfl⟩) (by omega)
          interval_cases p
          · left; rfl
          · exact absurd hpp (hne 3 (by omega))
          · right; rfl
          · exact absurd hpp (hne 4 (by omega))
          · exact absurd hpp hn9
          · exact absurd hpp (hne 5 (by omega))
        calc _ ≤ ∑ p ∈ ({5, 7} : Finset ℕ), (1 : ℝ) / ((p : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub57 (fun _ _ _ => by positivity)
          _ = (1 : ℝ) / 25 + (1 : ℝ) / 49 := by norm_num
      have h2 : ∑ p ∈ Psmall with ¬ p ≤ 10, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / 10 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (s := {p ∈ Psmall | ¬ p ≤ 10})
          (t := Finset.Ioc 10 100) (fun p hp => by
            simp only [Psmall, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
            omega) (fun _ _ _ => by positivity))
          (by simpa using sum_inv_sq_gt (L := 10) (B := 100) (by omega))
      linarith
    have hsm_card : ((Psmall.card : ℕ) : ℝ) ≤ 100 := by
      have : Psmall.card ≤ (Finset.Icc 5 100).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast (show Psmall.card ≤ 100 by simp at this; omega)
    have hlg : ∑ p ∈ Plarge,
        ((({u ∈ Finset.Ioc N₁ N₂ | u ≡ 0 [MOD p ^ 2]}).card : ℕ) : ℝ) ≤
        (L : ℝ) / 100 + ((Nat.sqrt N₂ : ℕ) : ℝ) := by
      calc _ ≤ ∑ p ∈ Plarge, ((L : ℝ) / ((p : ℝ) ^ 2) + 1) := Finset.sum_le_sum fun p hp => by
            have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
            have hc := card_modEq_Ioc_le (r := 0) (Nat.pow_pos hp_pos : 0 < p ^ 2) hN₁₂
            have hq : ((L / p ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) / ((p : ℝ) ^ 2) := by
              rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self L (p ^ 2)
            have hcr : ((({u ∈ Finset.Ioc N₁ N₂ | u ≡ 0 [MOD p ^ 2]}).card : ℕ) : ℝ) ≤
                ((L / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
            linarith
        _ = (L : ℝ) * (∑ p ∈ Plarge, (1 : ℝ) / ((p : ℝ) ^ 2)) + ((Plarge.card : ℕ) : ℝ) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
        _ ≤ (L : ℝ) * ((1 : ℝ) / 100) + ((Nat.sqrt N₂ : ℕ) : ℝ) := by
            refine add_le_add (mul_le_mul_of_nonneg_left
              (by simpa using sum_inv_sq_gt (L := 100) (B := Nat.sqrt N₂) (by omega))
              (by positivity)) ?_
            exact_mod_cast (show Plarge.card ≤ Nat.sqrt N₂ by
              calc Plarge.card = (Finset.Ioc 100 (Nat.sqrt N₂)).card := rfl
                _ ≤ Nat.sqrt N₂ := by simp)
        _ = _ := by ring
    calc ((NonSf.card : ℕ) : ℝ)
        ≤ (∑ p ∈ Psmall, ((({u ∈ Cop | p ^ 2 ∣ u}).card : ℕ) : ℝ)) +
          (∑ p ∈ Plarge, ((({u ∈ Finset.Ioc N₁ N₂ | u ≡ 0 [MOD p ^ 2]}).card : ℕ) : ℝ)) := by
          have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have h2 := add_le_add (Finset.card_biUnion_le (s := Psmall)
            (t := fun p => {u ∈ Cop | p ^ 2 ∣ u}))
            (Finset.card_biUnion_le (s := Plarge)
              (t := fun p => {u ∈ Finset.Ioc N₁ N₂ | u ≡ 0 [MOD p ^ 2]}))
          exact_mod_cast le_trans h1 h2
      _ ≤ (∑ p ∈ Psmall, ((((P.totient : ℕ) : ℝ) / (P : ℝ) * (L : ℝ)) *
              ((1 : ℝ) / ((p : ℝ) ^ 2)) + (P : ℝ))) +
          ((L : ℝ) / 100 + ((Nat.sqrt N₂ : ℕ) : ℝ)) :=
          add_le_add (Finset.sum_le_sum hsm_per) hlg
      _ ≤ _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          have h1 := mul_le_mul_of_nonneg_left hsm_inv
            (show (0 : ℝ) ≤ ((P.totient : ℕ) : ℝ) / (P : ℝ) * (L : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right hsm_card (show (0 : ℝ) ≤ P by positivity)
          linarith
  -- Subtract: Good.card = Cop.card - NonSf.card ≥ 0.31 * (1 - 0.1605) * 0.99 * X - 0.01 * X - err
  -- > X/4!
  set Good := {u ∈ Finset.Ioc N₁ N₂ | Squarefree u ∧ u.Coprime P}
  have hsplit_c : ((Good.card : ℕ) : ℝ) + ((NonSf.card : ℕ) : ℝ) = ((Cop.card : ℕ) : ℝ) := by
    have hg : Good = {u ∈ Cop | Squarefree u} := by
      ext u; simp [Good, Cop, Finset.mem_filter, and_comm, and_left_comm]
    rw [hg]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Cop) Squarefree
  have hmain_coeff : ((1 - ((1 : ℝ) / 25 + (1 : ℝ) / 49 + (1 : ℝ) / 10)) *
      (((P.totient : ℕ) : ℝ) / (P : ℝ))) * (L : ℝ) ≥
      ((257 : ℝ) / 1000) * (X : ℝ) := by
    have hc : (1 - ((1 : ℝ) / 25 + (1 : ℝ) / 49 + (1 : ℝ) / 10)) * ((31 : ℝ) / 100) *
        ((99 : ℝ) / 100) ≥ (257 : ℝ) / 1000 := by norm_num
    have hLnn : (0 : ℝ) ≤ L := by positivity
    nlinarith
  have herr_small : (101 : ℝ) * (P : ℝ) + ((Nat.sqrt N₂ : ℕ) : ℝ) ≤
      ((3 : ℝ) / 100) * (X : ℝ) := by
    have hP_le : (101 : ℝ) * (P : ℝ) ≤ ((2 : ℝ) / 100) * (X : ℝ) := by
      have : 101 * 100 * P ≤ 2 * X := by nlinarith
      have hr : (101 : ℝ) * 100 * (P : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast this
      linarith
    have hsq_le : ((Nat.sqrt N₂ : ℕ) : ℝ) ≤ ((1 : ℝ) / 100) * (X : ℝ) := by
      have h1 : (100 * Nat.sqrt N₂) ^ 2 ≤ X ^ 2 := by
        calc (100 * Nat.sqrt N₂) ^ 2 = 10000 * (Nat.sqrt N₂ * Nat.sqrt N₂) := by ring
          _ ≤ 10000 * N₂ := Nat.mul_le_mul_left _ (Nat.sqrt_le N₂)
          _ = 20000 * X := by simp [N₂]; ring
          _ ≤ X ^ 2 := by
              have : 20000 ≤ X := le_trans (by norm_num : 20000 ≤ 10000 * 100 ^ 2)
                (le_trans (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left (by omega) 2)) hX)
              rw [sq, mul_comm 20000]; exact Nat.mul_le_mul_left X this
      have h2 : 100 * Nat.sqrt N₂ ≤ X := by nlinarith
      have hr : (100 : ℝ) * ((Nat.sqrt N₂ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
      linarith
    linarith
  linarith

/-- Elementary Mertens-type upper bound on `∑_{u = 1}^{2 * X} ω(u)` at `X = 2 ^ (2 ^ N)` (`N ≥ 4`),
derived directly from `selberg_sieve_dyadic` on dyadic blocks `(2 ^ j, 2 * 2 ^ j]`. -/
private lemma sum_omega_le_at_scale {N : ℕ} (hN : 4 ≤ N) :
    ((∑ u ∈ Finset.Icc 1 (2 * 2 ^ (2 ^ N)), u.primeFactors.card : ℕ) : ℝ) ≤
      (40 : ℝ) * (N : ℝ) * ((2 ^ (2 ^ N) : ℕ) : ℝ) := by
  classical
  set K := 2 ^ N
  set X := 2 ^ K
  have hK16 : 16 ≤ K := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hN)
  -- Swap sum: ∑_{u = 1}^{2X} ω(u) ≤ 2X * ∑_{p ≤ 2X, p.Prime} p⁻¹
  have hswap : ((∑ u ∈ Finset.Icc 1 (2 * X), u.primeFactors.card : ℕ) : ℝ) ≤
      ((2 * X : ℕ) : ℝ) * ∑ p ∈ Finset.Icc 1 (2 * X) with p.Prime, (p : ℝ)⁻¹ := by
    have hnat : ∑ u ∈ Finset.Icc 1 (2 * X), u.primeFactors.card =
        ∑ p ∈ Finset.Icc 1 (2 * X) with p.Prime, (2 * X) / p := by
      have h1 : ∀ u ∈ Finset.Icc 1 (2 * X), u.primeFactors.card =
          ∑ p ∈ Finset.Icc 1 (2 * X) with p.Prime, if p ∣ u then 1 else 0 := by
        intro u hu
        have ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
        exact ⟨fun ⟨hpp, hpd, _⟩ => ⟨⟨⟨hpp.pos, le_trans (Nat.le_of_dvd hu1 hpd) hu2⟩, hpp⟩, hpd⟩,
          fun ⟨⟨_, hpp⟩, hpd⟩ => ⟨hpp, hpd, by omega⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (Finset.mem_filter.mp hp).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_bij (fun u _ => u / p)
        (fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hu
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu.1.1 hu.2) hpp.pos,
            Nat.div_le_div_right hu.1.2⟩)
        (fun u₁ hu₁ u₂ hu₂ heq => by
          simp only [Finset.mem_filter] at hu₁ hu₂
          rw [← Nat.mul_div_cancel' hu₁.2, heq, Nat.mul_div_cancel' hu₂.2])
        (fun q hq => by
          rw [Finset.mem_Icc] at hq
          exact ⟨q * p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq.1 hpp.pos,
            le_trans (Nat.mul_le_mul_right p hq.2) (Nat.div_mul_le_self (2 * X) p)⟩,
            dvd_mul_left p q⟩, Nat.mul_div_cancel q hpp.pos⟩)).trans (by simp)
    rw [hnat, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hpp.pos)]
    exact_mod_cast Nat.div_mul_le_self (2 * X) p
  -- Bound ∑_{p ≤ 2X, p.Prime} p⁻¹ ≤ 10 + 10 * log K ≤ 20 * N using Selberg sieve on (2^j, 2*2^j]
  have hdyad_p : ∀ j : ℕ, 4 ≤ j →
      ∑ p ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j) with p.Prime, (p : ℝ)⁻¹ ≤
        (9 : ℝ) / (j : ℝ) + ((2 : ℝ) ^ (j / 3))⁻¹ := by
    intro j hj
    set Y := 2 ^ j
    set z := 2 ^ (j / 3)
    have hs := selberg_sieve_dyadic (M := 1) (r := 0) (Y := Y) (z := z) (by omega)
      Nat.one_le_two_pow (Nat.pow_le_pow_right (by omega) (Nat.div_le_self j 3))
    have htriv : {p ∈ Finset.Ioc Y (2 * Y) | p.Prime ∧ p ≡ 0 [MOD 1]} =
        {p ∈ Finset.Ioc Y (2 * Y) | p.Prime} := by
      ext p; simp [Nat.ModEq, Nat.mod_one]
    rw [htriv, Nat.cast_one, one_mul] at hs
    have hG := selberg_G_lower_bound_base (D := 1) (z := z) (by omega) Nat.one_le_two_pow
    simp only [Nat.totient_one, Nat.cast_one, div_one, Nat.div_one] at hG
    have hlogz : (j : ℝ) / 9 ≤ Real.log ((z : ℝ) + 1) := by
      have h1 : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [show Real.log (z : ℝ) = ((j / 3 : ℕ) : ℝ) * Real.log 2 by
        simp [z, Nat.cast_pow, Real.log_pow]] at h1
      have hl2 : (2 : ℝ) / 3 ≤ Real.log 2 := two_div_three_le_log_two
      have hjd : (j : ℝ) ≤ (6 : ℝ) * ((j / 3 : ℕ) : ℝ) := by
        exact_mod_cast (show j ≤ 6 * (j / 3) by omega)
      nlinarith
    have hG' : (j : ℝ) / 9 ≤
        ∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime 1, ((d.totient : ℕ) : ℝ)⁻¹ :=
      le_trans hlogz (by simpa using hG)
    have hcard : ((({p ∈ Finset.Ioc Y (2 * Y) | p.Prime}).card : ℕ) : ℝ) ≤
        (9 : ℝ) * (Y : ℝ) / (j : ℝ) + (z : ℝ) ^ 2 := by
      have h1 : (Y : ℝ) / (∑ d ∈ Finset.Icc 1 z with Squarefree d ∧ d.Coprime 1,
          ((d.totient : ℕ) : ℝ)⁻¹) ≤ (Y : ℝ) / ((j : ℝ) / 9) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hG'
      linarith [show (Y : ℝ) / ((j : ℝ) / 9) = (9 : ℝ) * (Y : ℝ) / (j : ℝ) by ring]
    have hz2Y : (z : ℝ) ^ 2 / (Y : ℝ) ≤ ((2 : ℝ) ^ (j / 3))⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      rw [show ((2 : ℝ) ^ (j / 3))⁻¹ * (Y : ℝ) = (Y : ℝ) / (z : ℝ) by
        simp [z, div_eq_mul_inv, mul_comm]]
      rw [le_div_iff₀ (by positivity)]
      have : z ^ 3 ≤ Y := by
        simp only [z, Y, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hr : (z : ℝ) ^ 3 ≤ (Y : ℝ) := by exact_mod_cast this
      linarith [show (z : ℝ) ^ 2 * (z : ℝ) = (z : ℝ) ^ 3 by ring]
    calc ∑ p ∈ Finset.Ioc Y (2 * Y) with p.Prime, (p : ℝ)⁻¹
        ≤ ∑ _p ∈ Finset.Ioc Y (2 * Y) with _p.Prime, (Y : ℝ)⁻¹ :=
          Finset.sum_le_sum fun p hp => inv_anti₀ (by positivity)
            (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
      _ = ((({p ∈ Finset.Ioc Y (2 * Y) | p.Prime}).card : ℕ) : ℝ) / (Y : ℝ) := by
          simp [div_eq_mul_inv]
      _ ≤ ((9 : ℝ) * (Y : ℝ) / (j : ℝ) + (z : ℝ) ^ 2) / (Y : ℝ) :=
          div_le_div_of_nonneg_right hcard (by positivity)
      _ = (9 : ℝ) / (j : ℝ) + (z : ℝ) ^ 2 / (Y : ℝ) := by
          have hYr : (0 : ℝ) < Y := by positivity
          rw [add_div]; congr 1; field_simp
      _ ≤ _ := by linarith
  have hmert : ∑ p ∈ Finset.Icc 1 (2 * X) with p.Prime, (p : ℝ)⁻¹ ≤ (20 : ℝ) * (N : ℝ) := by
    have hcov : {p ∈ Finset.Icc 1 (2 * X) | p.Prime} ⊆
        Finset.Icc (1 : ℕ) 16 ∪ (Finset.Icc 4 K).biUnion
          (fun j => {p ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j) | p.Prime}) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_Ioc] at hp ⊢
      by_cases hp16 : p ≤ 16
      · exact Or.inl ⟨hp.1.1, hp16⟩
      · right
        set j := Nat.log 2 (p - 1)
        have hlo : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
        have hhi : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) (p - 1)
        have hj4 : 4 ≤ j := by
          by_contra hlt
          have : 2 ^ (j + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hjK : j ≤ K := by
          by_contra hgt
          have : 2 * X ≤ 2 ^ j := by
            calc 2 * 2 ^ K = 2 ^ (K + 1) := by rw [pow_succ, mul_comm]
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        exact ⟨j, ⟨hj4, hjK⟩, ⟨by omega, by omega⟩, hp.2⟩
    have hinit : ∑ p ∈ Finset.Icc (1 : ℕ) 16, (p : ℝ)⁻¹ ≤ 16 := by
      calc ∑ p ∈ Finset.Icc (1 : ℕ) 16, (p : ℝ)⁻¹ ≤ ∑ _p ∈ Finset.Icc (1 : ℕ) 16, (1 : ℝ) :=
            Finset.sum_le_sum fun p hp => inv_le_one_of_one_le₀
              (by exact_mod_cast (Finset.mem_Icc.mp hp).1)
        _ = 16 := by simp
    have hharm_K : ∑ j ∈ Finset.Icc 4 K, (9 : ℝ) / (j : ℝ) ≤ (9 : ℝ) * (N : ℝ) := by
      have h1 : ∑ j ∈ Finset.Icc 2 K, (1 : ℝ) / (j : ℝ) ≤ Real.log (K : ℝ) := by
        have hind : ∀ m : ℕ, 1 ≤ m →
            ∑ j ∈ Finset.Icc 2 m, (1 : ℝ) / (j : ℝ) ≤ Real.log (m : ℝ) := by
          intro m hm
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          clear hm
          induction d with
          | zero => simp
          | succ d ih =>
            have hI : Finset.Icc 2 (1 + (d + 1)) = insert (1 + d + 1) (Finset.Icc 2 (1 + d)) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp)]
            have ha : (0 : ℝ) < ((1 + d : ℕ) : ℝ) := by positivity
            have hb : (0 : ℝ) < ((1 + (d + 1) : ℕ) : ℝ) := by positivity
            have hlg := Real.log_le_sub_one_of_pos (div_pos ha hb)
            rw [Real.log_div ha.ne' hb.ne'] at hlg
            have hstep : (1 : ℝ) / ((1 + d + 1 : ℕ) : ℝ) ≤
                Real.log ((1 + (d + 1) : ℕ) : ℝ) - Real.log ((1 + d : ℕ) : ℝ) := by
              have hd1 : 1 + (d + 1) = 1 + d + 1 := by omega
              have hsub : 1 - ((1 + d : ℕ) : ℝ) / ((1 + (d + 1) : ℕ) : ℝ) =
                  (1 : ℝ) / ((1 + d + 1 : ℕ) : ℝ) := by rw [hd1]; push_cast; field_simp; ring
              linarith
            linarith
        exact hind K (by omega)
      have h2 : ∑ j ∈ Finset.Icc 4 K, (1 : ℝ) / (j : ℝ) ≤ (N : ℝ) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            (Finset.mem_Icc.mp hj).2⟩) (fun _ _ _ => by positivity)) (le_trans h1 ?_)
        simp only [K, Nat.cast_pow, Real.log_pow]
        have hl2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc (N : ℝ) * Real.log 2 ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg N)
          _ = (N : ℝ) := mul_one _
      calc ∑ j ∈ Finset.Icc 4 K, (9 : ℝ) / (j : ℝ)
          = (9 : ℝ) * ∑ j ∈ Finset.Icc 4 K, (1 : ℝ) / (j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (9 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have htail_K : ∑ j ∈ Finset.Icc 4 K, ((2 : ℝ) ^ (j / 3))⁻¹ ≤ 6 := by
      -- Group by m = j / 3 (3 values of j per m): ≤ 3 * ∑_{m = 0}^K (1/2)^m ≤ 6
      have hgs : Summable fun m : ℕ => ((2 : ℝ)⁻¹) ^ m :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hfib : ∑ j ∈ Finset.Icc 4 K, ((2 : ℝ) ^ (j / 3))⁻¹ ≤
          (3 : ℝ) * ∑ m ∈ Finset.range (K + 1), ((2 : ℝ)⁻¹) ^ m := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (K + 1)) (g := fun j => j / 3)
          (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        have hsub : {j ∈ Finset.Icc 4 K | j / 3 = m} ⊆ {3 * m, 3 * m + 1, 3 * m + 2} := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
          omega
        have hc : ((({j ∈ Finset.Icc 4 K | j / 3 = m}).card : ℕ) : ℝ) ≤ 3 := by
          have h1 := Finset.card_le_card hsub
          have h2 : ({3 * m, 3 * m + 1, 3 * m + 2} : Finset ℕ).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          exact_mod_cast le_trans h1 h2
        calc ∑ j ∈ Finset.Icc 4 K with j / 3 = m, ((2 : ℝ) ^ (j / 3))⁻¹
            = ∑ _j ∈ Finset.Icc 4 K with _j / 3 = m, ((2 : ℝ)⁻¹) ^ m :=
              Finset.sum_congr rfl (fun j hj => by
                rw [(Finset.mem_filter.mp hj).2, inv_pow])
          _ = ((({j ∈ Finset.Icc 4 K | j / 3 = m}).card : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ m := by simp
          _ ≤ (3 : ℝ) * ((2 : ℝ)⁻¹) ^ m := mul_le_mul_of_nonneg_right hc (by positivity)
      have hts : ∑ m ∈ Finset.range (K + 1), ((2 : ℝ)⁻¹) ^ m ≤ 2 :=
        le_trans (hgs.sum_le_tsum _ (fun _ _ => by positivity))
          (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
      linarith
    have hdisj : (↑(Finset.Icc 4 K) : Set ℕ).PairwiseDisjoint
        (fun j => {p ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j) | p.Prime}) := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
          calc 2 * 2 ^ j₁ = 2 ^ (j₁ + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by omega) hlt
        omega
      · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
          calc 2 * 2 ^ j₂ = 2 ^ (j₂ + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by omega) hgt
        omega
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc ∑ p ∈ Finset.Icc 1 (2 * X) with p.Prime, (p : ℝ)⁻¹
        ≤ ∑ p ∈ Finset.Icc (1 : ℕ) 16 ∪ (Finset.Icc 4 K).biUnion
            (fun j => {p ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j) | p.Prime}), (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ Finset.Icc (1 : ℕ) 16, (p : ℝ)⁻¹) +
          ∑ j ∈ Finset.Icc 4 K, ∑ p ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j) with p.Prime,
            (p : ℝ)⁻¹ := by
          set U := (Finset.Icc 4 K).biUnion
            (fun j => {p ∈ Finset.Ioc (2 ^ j : ℕ) (2 * 2 ^ j) | p.Prime})
          have hsu : ∑ p ∈ Finset.Icc (1 : ℕ) 16 ∪ U, (p : ℝ)⁻¹ ≤
              (∑ p ∈ Finset.Icc (1 : ℕ) 16, (p : ℝ)⁻¹) + ∑ p ∈ U, (p : ℝ)⁻¹ := by
            have hsubU : (Finset.Icc (1 : ℕ) 16 ∪ U) \ Finset.Icc (1 : ℕ) 16 ⊆ U :=
              fun p hp => (Finset.mem_union.mp (Finset.mem_sdiff.mp hp).1).resolve_left
                (Finset.mem_sdiff.mp hp).2
            have hleU : ∑ p ∈ (Finset.Icc (1 : ℕ) 16 ∪ U) \ Finset.Icc (1 : ℕ) 16, (p : ℝ)⁻¹ ≤
                ∑ p ∈ U, (p : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubU (fun _ _ _ => by positivity)
            rw [← Finset.sum_sdiff (Finset.subset_union_left (s₁ := Finset.Icc (1 : ℕ) 16))]
            linarith
          rwa [Finset.sum_biUnion hdisj] at hsu
      _ ≤ 16 + ∑ j ∈ Finset.Icc 4 K, ((9 : ℝ) / (j : ℝ) + ((2 : ℝ) ^ (j / 3))⁻¹) :=
          add_le_add hinit (Finset.sum_le_sum (fun j hj => hdyad_p j (Finset.mem_Icc.mp hj).1))
      _ ≤ 16 + ((9 : ℝ) * (N : ℝ) + 6) := by
          rw [Finset.sum_add_distrib]; linarith
      _ ≤ (20 : ℝ) * (N : ℝ) := by linarith
  calc ((∑ u ∈ Finset.Icc 1 (2 * X), u.primeFactors.card : ℕ) : ℝ)
      ≤ ((2 * X : ℕ) : ℝ) * ((20 : ℝ) * (N : ℝ)) :=
        le_trans hswap (mul_le_mul_of_nonneg_left hmert (by positivity))
    _ = (40 : ℝ) * (N : ℝ) * (X : ℝ) := by push_cast; ring

open scoped Classical in
/-- Uniform convergence of `∑_{w squareful, w ≤ W} τ(w) / w ^ (3 / 4)` over odd squareful `w`. -/
private lemma sum_odd_squareful_tau_div_rpow_le :
    ∃ Csf : ℝ, 1 ≤ Csf ∧ ∀ W : ℕ,
      (∑ w ∈ Finset.Icc 1 W with Odd w ∧ isSquareful w,
        ((tau w : ℕ) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 4)) ≤ Csf := by
  classical
  have hzeta : Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr
      (fun n => (Real.rpow_neg (Nat.cast_nonneg n) _).symm)
  set Csf : ℝ := max 1 (Real.exp ((8 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))))
  refine ⟨Csf, le_max_left _ _, fun W => ?_⟩
  rcases eq_or_ne W 0 with rfl | hW0
  · have hem : {w ∈ Finset.Icc 1 0 | Odd w ∧ isSquareful w} = ∅ := by simp
    rw [hem, Finset.sum_empty]; exact le_trans zero_le_one (le_max_left _ _)
  set P := {p ∈ Finset.Icc 3 W | p.Prime}
  -- Expand Euler product over p ∈ P up to exponent W
  have heuler : (∑ w ∈ Finset.Icc 1 W with Odd w ∧ isSquareful w,
      ((tau w : ℕ) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 4)) ≤
      ∏ p ∈ P, ((1 : ℝ) + ∑ k ∈ Finset.range W,
        ((k + 3 : ℕ) : ℝ) * (((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ (k + 2))) := by
    have hrew : ∀ p ∈ P, ((1 : ℝ) + ∑ k ∈ Finset.range W,
        ((k + 3 : ℕ) : ℝ) * (((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ (k + 2))) =
        ∑ j ∈ Finset.range (W + 1),
          if j = 0 then (1 : ℝ) else
            ((j + 2 : ℕ) : ℝ) * (((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j + 1)) := by
      intro p _
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.succ_ne_zero, add_comm (1 : ℝ)]
    rw [Finset.prod_congr rfl hrew, Finset.prod_sum]
    set Sw := {w ∈ Finset.Icc 1 W | Odd w ∧ isSquareful w}
    set idx : ℕ → (∀ p ∈ P, ℕ) := fun w p _ =>
      if w.factorization p = 0 then 0 else w.factorization p - 1
    have hmaps : ∀ w ∈ Sw, idx w ∈ P.pi (fun _ => Finset.range (W + 1)) := by
      intro w hw; refine Finset.mem_pi.mpr fun p _ => ?_
      simp only [Sw, Finset.mem_filter, Finset.mem_Icc, idx] at hw ⊢
      split_ifs with h0
      · exact Finset.mem_range.mpr (by omega)
      · have hle : w.factorization p ≤ W := le_trans Nat.lt_two_pow_self.le
          (le_trans (Nat.pow_le_pow_left
            (Nat.prime_of_mem_primeFactors (by
              have := Finsupp.mem_support_iff.mpr h0
              rwa [Nat.support_factorization] at this)).two_le _)
            (le_trans (Nat.le_of_dvd hw.1.1 (Nat.ordProj_dvd w p)) hw.1.2))
        exact Finset.mem_range.mpr (by omega)
    have hsub_P : ∀ w ∈ Sw, w.primeFactors ⊆ P := fun w hw p hp => by
      simp only [Sw, P, Finset.mem_filter, Finset.mem_Icc] at hw ⊢
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hw.2.1)
        (even_iff_two_dvd.mpr (he ▸ Nat.dvd_of_mem_primeFactors hp))
      exact ⟨⟨by have := hpp.two_le; omega,
        le_trans (Nat.le_of_dvd hw.1.1 (Nat.dvd_of_mem_primeFactors hp)) hw.1.2⟩, hpp⟩
    have hexp_recover : ∀ w ∈ Sw, ∀ p (hp : p ∈ P),
        (if idx w p hp = 0 then 0 else idx w p hp + 1) =
        w.factorization p := by
      intro w hw p _
      simp only [idx]
      by_cases h0 : w.factorization p = 0
      · simp [h0]
      · have hpf : p ∈ w.primeFactors := by
          have := Finsupp.mem_support_iff.mpr h0; rwa [Nat.support_factorization] at this
        have h2 : 2 ≤ w.factorization p := (Finset.mem_filter.mp hw).2.2.2 p hpf
        simp [h0, show w.factorization p - 1 ≠ 0 by omega]; omega
    have hval : ∀ w ∈ Sw, ((tau w : ℕ) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 4) =
        ∏ p ∈ P.attach, (if idx w p.1 p.2 = 0 then (1 : ℝ) else
          ((idx w p.1 p.2 + 2 : ℕ) : ℝ) * (((p.1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (idx w p.1 p.2 + 1))) :=
            by
      intro w hw
      have hwpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
      have ⟨hwp, hwt⟩ := prod_factorization_superset (by omega : w ≠ 0) (hsub_P w hw)
      have hterm : ∀ p ∈ P.attach,
          (if idx w p.1 p.2 = 0 then (1 : ℝ) else
            ((idx w p.1 p.2 + 2 : ℕ) : ℝ) *
              (((p.1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (idx w p.1 p.2 + 1))) =
          ((w.factorization p.1 + 1 : ℕ) : ℝ) /
            (((p.1 ^ w.factorization p.1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
        intro ⟨p, hp⟩ _
        have hrec := hexp_recover w hw p hp
        split_ifs at hrec ⊢ with hi
        · simp [← hrec]
        · rw [← hrec]
          have hpr : (0 : ℝ) ≤ p := Nat.cast_nonneg p
          have hpr : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          have hpow1 : (((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ (idx w p hp + 1)) =
              (p : ℝ) ^ (-(3 / 4 : ℝ) * ((idx w p hp + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpr]
          have hpow2 : (((p ^ (idx w p hp + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ =
              (p : ℝ) ^ (-(3 / 4 : ℝ) * ((idx w p hp + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_neg (by positivity), Nat.cast_pow,
              ← Real.rpow_natCast, ← Real.rpow_mul hpr]
            congr 1; ring
          rw [div_eq_mul_inv]
          refine congrArg₂ (· * ·) ?_ (hpow1.trans hpow2.symm)
          exact_mod_cast (show idx w p hp + 2 = idx w p hp + 1 + 1 by omega)
      rw [Finset.prod_congr rfl hterm, Finset.prod_attach P
        (fun p => ((w.factorization p + 1 : ℕ) : ℝ) /
          (((p ^ w.factorization p : ℕ) : ℝ) ^ ((3 : ℝ) / 4))),
        Finset.prod_div_distrib]
      congr 1
      · rw [← hwt]; push_cast; rfl
      · have hrpow_prod : ∀ s : Finset ℕ,
            ∏ p ∈ s, (((p ^ w.factorization p : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) =
            ((∏ p ∈ s, p ^ w.factorization p : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert p s hps ih =>
            rw [Finset.prod_insert hps, Finset.prod_insert hps, ih, Nat.cast_mul,
              Real.mul_rpow (by positivity) (by positivity)]
        rw [hrpow_prod P, hwp]
    have hinj : Set.InjOn idx ↑Sw := by
      intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe] at hw₁ hw₂
      have hp1 := (prod_factorization_superset
        (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₁).1).1) (hsub_P w₁
          hw₁)).1
      have hp2 := (prod_factorization_superset
        (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₂).1).1) (hsub_P w₂
          hw₂)).1
      rw [← hp1, ← hp2]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hf : idx w₁ p hp = idx w₂ p hp := congrFun (congrFun heq p) hp
      rw [← hexp_recover w₁ hw₁ p hp, ← hexp_recover w₂ hw₂ p hp, hf]
    calc ∑ w ∈ Sw, ((tau w : ℕ) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 4)
        = ∑ w ∈ Sw, ∏ p ∈ P.attach, _ := Finset.sum_congr rfl hval
      _ = ∑ f ∈ Sw.image idx, ∏ p ∈ P.attach,
            (if f p.1 p.2 = 0 then (1 : ℝ) else
              ((f p.1 p.2 + 2 : ℕ) : ℝ) * (((p.1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (f p.1 p.2 + 1))) :=
          (Finset.sum_image (f := fun f : ∀ a ∈ P, ℕ => ∏ p ∈ P.attach,
            (if f p.1 p.2 = 0 then (1 : ℝ) else
              ((f p.1 p.2 + 2 : ℕ) : ℝ) *
                (((p.1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (f p.1 p.2 + 1)))) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by split_ifs <;> positivity))
  -- Bound each Euler factor by 1 + 8 * p ^ (-3/2) ≤ exp(8 * p ^ (-3/2))
  have hgeom_half : ∀ W : ℕ,
      ∑ k ∈ Finset.range W, ((k + 3 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k) ≤ 8 := by
    intro M
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((k + 3 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k) =
        8 - ((2 * m + 8 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
    rw [htel M]
    have : (0 : ℝ) ≤ ((2 * M + 8 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ M) := by positivity
    linarith
  have hfac : ∀ p ∈ P,
      (1 : ℝ) + ∑ k ∈ Finset.range W,
        ((k + 3 : ℕ) : ℝ) * (((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ (k + 2)) ≤
      Real.exp ((8 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    set r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
    have hr_nn : 0 ≤ r := by positivity
    have hr_half : r ≤ 1 / 2 := by
      -- r ^ 4 = p ^ (-3) ≤ 3 ^ (-3) = 1/27 ≤ 1/16 = (1/2) ^ 4
      have h4 : r ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast r 4, ← Real.rpow_mul (by linarith)]
        have he : -(3 / 4 : ℝ) * (4 : ℕ) = -3 := by norm_num
        rw [he, Real.rpow_neg (by linarith), show (p : ℝ) ^ (3 : ℝ) = (p : ℝ) ^ 3 by norm_cast]
        have hp33 : (27 : ℝ) ≤ (p : ℝ) ^ 3 := by
          calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
            _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp3 3
        have : ((p : ℝ) ^ 3)⁻¹ ≤ (27 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp33
        linarith
      by_contra hgt
      have : (1 / 2 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
      linarith
    have hr2 : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (by linarith)]
      congr 1; norm_num
    have hsum_le : ∑ k ∈ Finset.range W, ((k + 3 : ℕ) : ℝ) * (r ^ (k + 2)) ≤
        (8 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc ∑ k ∈ Finset.range W, ((k + 3 : ℕ) : ℝ) * (r ^ (k + 2))
          = r ^ 2 * ∑ k ∈ Finset.range W, ((k + 3 : ℕ) : ℝ) * (r ^ k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ r ^ 2 * ∑ k ∈ Finset.range W, ((k + 3 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_half k) (by positivity))
              (by positivity)
        _ ≤ r ^ 2 * 8 := mul_le_mul_of_nonneg_left (hgeom_half W) (by positivity)
        _ = (8 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hr2]; ring
    linarith [Real.add_one_le_exp ((8 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)))]
  calc (∑ w ∈ Finset.Icc 1 W with Odd w ∧ isSquareful w,
        ((tau w : ℕ) : ℝ) / (w : ℝ) ^ ((3 : ℝ) / 4))
      ≤ ∏ p ∈ P, Real.exp ((8 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
        le_trans heuler (prod_le_prod_of_nonneg (fun _ _ => by positivity) hfac)
    _ = Real.exp ((8 : ℝ) * ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp ((8 : ℝ) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hzeta.sum_le_tsum P (fun n _ => by positivity)) (by norm_num))
    _ ≤ Csf := le_max_right _ _

open scoped Classical in
/-- **Master first-moment and tail upper bound for `solutions (2 ^ e * baseOdd G)`** across
`e ∈ [X, 2 * X]`: there exists a constant `C_M ≥ 1` (depending only on `G`) such that for all
`X ≥ 4` and all thresholds `B₀, H₀, D₀ ≥ 1`:
1. `∑_{e ∈ Icc X (2 * X)} (solutions (2 ^ e * M)).ncard ≤ C_M * X`;
2. the number of pairs `(e, n)` with `squarefulPart w > H₀`, or `∃ i, b_i > B₀`, or `d > D₀` is
   at most `C_M * X * (H₀ ^ (-1/4) + 2 ^ (-B₀) + 2 ^ (-D₀))`. -/
private lemma q_geom_series_and_tail {t : ℕ} (G : GoodPrimeTuple t) :
    (∀ i : Fin t, ∀ B : ℕ,
      ∑ b ∈ Finset.range (B + 1), ((G.q i - 1 + b : ℕ) : ℝ) / ((G.q i : ℝ) ^ b) ≤
        (2 : ℝ) * (G.q i : ℝ)) ∧
    (∀ i : Fin t, ∀ B₀ B : ℕ,
      ∑ b ∈ Finset.Ioc B₀ B, ((G.q i - 1 + b : ℕ) : ℝ) / ((G.q i : ℝ) ^ b) ≤
        (2 : ℝ) * (G.q i : ℝ) * ((2 : ℝ) ^ B₀)⁻¹) := by
  have hq_series : ∀ i : Fin t, ∀ B : ℕ,
      ∑ b ∈ Finset.range (B + 1), ((G.q i - 1 + b : ℕ) : ℝ) / ((G.q i : ℝ) ^ b) ≤
        (2 : ℝ) * (G.q i : ℝ) := by
    intro i B
    have hq5 : (5 : ℝ) ≤ G.q i := by exact_mod_cast (show 5 ≤ G.q i by have := q_ge_five G i; omega)
    calc ∑ b ∈ Finset.range (B + 1), ((G.q i - 1 + b : ℕ) : ℝ) / ((G.q i : ℝ) ^ b)
        ≤ ∑ b ∈ Finset.range (B + 1), (G.q i : ℝ) * ((1 / 2 : ℝ) ^ b) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [div_le_iff₀ (by positivity)]
          have hind : ∀ k : ℕ, ((G.q i - 1 + k : ℕ) : ℝ) ≤
              (G.q i : ℝ) * ((1 / 2 : ℝ) ^ k) * ((G.q i : ℝ) ^ k) := by
            intro k
            induction k with
            | zero =>
              simp only [pow_zero, mul_one]; exact_mod_cast Nat.sub_le (G.q i) 1
            | succ k ih =>
              have hstep : (5 : ℝ) / 2 ≤ (1 / 2 : ℝ) * (G.q i : ℝ) := by linarith
              have hlhs : ((G.q i - 1 + (k + 1) : ℕ) : ℝ) ≤
                  ((5 : ℝ) / 2) * ((G.q i - 1 + k : ℕ) : ℝ) := by
                have hq1 : (4 : ℝ) ≤ ((G.q i - 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show 4 ≤ G.q i - 1 by have := q_ge_five G i; omega)
                have hcast : ((G.q i - 1 + (k + 1) : ℕ) : ℝ) =
                    ((G.q i - 1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
                have hge4 : (4 : ℝ) ≤ ((G.q i - 1 + k : ℕ) : ℝ) := by
                  push_cast at hq1 ⊢; linarith
                linarith
              calc ((G.q i - 1 + (k + 1) : ℕ) : ℝ)
                  ≤ ((5 : ℝ) / 2) * ((G.q i * (1 / 2 : ℝ) ^ k) * (G.q i : ℝ) ^ k) :=
                    le_trans hlhs (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
                _ ≤ ((1 / 2 : ℝ) * (G.q i : ℝ)) *
                    ((G.q i : ℝ) * (1 / 2 : ℝ) ^ k * (G.q i : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_right hstep (by positivity)
                _ = (G.q i : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * (G.q i : ℝ) ^ (k + 1) := by ring
          exact hind b
      _ = (G.q i : ℝ) * ∑ b ∈ Finset.range (B + 1), ((1 / 2 : ℝ) ^ b) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (G.q i : ℝ) * 2 := mul_le_mul_of_nonneg_left
          (le_trans ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
            (fun _ _ => by positivity))
            (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num))
          (by positivity)
      _ = (2 : ℝ) * (G.q i : ℝ) := mul_comm _ _
  have hq_tail : ∀ i : Fin t, ∀ B₀ B : ℕ,
      ∑ b ∈ Finset.Ioc B₀ B, ((G.q i - 1 + b : ℕ) : ℝ) / ((G.q i : ℝ) ^ b) ≤
        (2 : ℝ) * (G.q i : ℝ) * ((2 : ℝ) ^ B₀)⁻¹ := by
    intro i B₀ B
    have hq5 : (5 : ℝ) ≤ G.q i := by exact_mod_cast (show 5 ≤ G.q i by have := q_ge_five G i; omega)
    have hper : ∀ b : ℕ, ((G.q i - 1 + b : ℕ) : ℝ) / ((G.q i : ℝ) ^ b) ≤
        (G.q i : ℝ) * ((1 / 2 : ℝ) ^ b) := by
      intro b
      rw [div_le_iff₀ (by positivity)]
      induction b with
      | zero => simp only [pow_zero, mul_one]; exact_mod_cast Nat.sub_le (G.q i) 1
      | succ k ih =>
        have hge4 : (4 : ℝ) ≤ ((G.q i - 1 + k : ℕ) : ℝ) := by
          exact_mod_cast (show 4 ≤ G.q i - 1 + k by have := q_ge_five G i; omega)
        have hc : ((G.q i - 1 + (k + 1) : ℕ) : ℝ) = ((G.q i - 1 + k : ℕ) : ℝ) + 1 := by
          push_cast; ring
        have hstep : (5 : ℝ) / 2 ≤ (1 / 2 : ℝ) * (G.q i : ℝ) := by linarith
        calc ((G.q i - 1 + (k + 1) : ℕ) : ℝ) ≤ ((5 : ℝ) / 2) * ((G.q i - 1 + k : ℕ) : ℝ) := by
              linarith
          _ ≤ ((1 / 2 : ℝ) * (G.q i : ℝ)) *
              ((G.q i : ℝ) * (1 / 2 : ℝ) ^ k * (G.q i : ℝ) ^ k) :=
              le_trans (mul_le_mul_of_nonneg_left ih (by norm_num))
                (mul_le_mul_of_nonneg_right hstep (by positivity))
          _ = (G.q i : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * (G.q i : ℝ) ^ (k + 1) := by ring
    rcases le_or_gt B B₀ with hle | hgt
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
    calc ∑ b ∈ Finset.Ioc B₀ (B₀ + m), ((G.q i - 1 + b : ℕ) : ℝ) / ((G.q i : ℝ) ^ b)
        ≤ ∑ b ∈ Finset.Ioc B₀ (B₀ + m), (G.q i : ℝ) * ((1 / 2 : ℝ) ^ b) :=
          Finset.sum_le_sum (fun b _ => hper b)
      _ = (G.q i : ℝ) * ((1 / 2 : ℝ) ^ B₀) * ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ (k + 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun b _ => b - B₀ - 1) ?_ ?_ ?_ ?_
          · intro b hb; rw [Finset.mem_Ioc] at hb; exact Finset.mem_range.mpr (by omega)
          · intro b₁ hb₁ b₂ hb₂ h; rw [Finset.mem_Ioc] at hb₁ hb₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨B₀ + k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro b hb; rw [Finset.mem_Ioc] at hb
            rw [mul_assoc, ← pow_add (1 / 2 : ℝ) B₀, show B₀ + (b - B₀ - 1 + 1) = b by omega]
      _ ≤ (G.q i : ℝ) * ((1 / 2 : ℝ) ^ B₀) * 2 := mul_le_mul_of_nonneg_left
          (le_trans (Finset.sum_le_sum fun k _ =>
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
            (le_trans ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
              (fun _ _ => by positivity))
              (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)))
          (by positivity)
      _ = (2 : ℝ) * (G.q i : ℝ) * ((2 : ℝ) ^ B₀)⁻¹ := by rw [one_div, inv_pow]; ring
  -- Weighted sum over any predicate P(d, b, w₂) of total parameter tuples!
  exact ⟨hq_series, hq_tail⟩

private lemma q_sub_one_add_le_mul_pow {q b : ℕ} (hq : 5 ≤ q) :
    q - 1 + b ≤ (q - 1) * q ^ b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hpow : b + 1 ≤ q ^ b :=
      le_trans (succ_le_three_pow b) (Nat.pow_le_pow_left (by omega) b)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q ^ b by omega)
    have hmul : 2 * r ≤ (q - 1) * r := Nat.mul_le_mul_right r (by omega)
    have hcalc : (q - 1) * q ^ b = 2 * (q - 1) + (q - 1) * r := by rw [hr]; ring
    omega

private lemma prod_q_sub_one_add_le_tau_mul {t : ℕ} (G : GoodPrimeTuple t) (b : Fin t → ℕ)
    {w : ℕ} (hwpos : 0 < w) :
    (∏ k : Fin t, (G.q k - 1 + b k)) * tau w ≤
      tau (baseOdd G) * ((∏ k : Fin t, G.q k ^ b k) * w) := by
  have hpt : ∏ k : Fin t, (G.q k - 1 + b k) ≤
      (∏ k : Fin t, (G.q k - 1)) * (∏ k : Fin t, G.q k ^ b k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun k _ => q_sub_one_add_le_mul_pow (q_ge_five G k)
  have htM_eq : ∏ k : Fin t, (G.q k - 1) ≤ tau (baseOdd G) := by
    rcases factor_out_primes G (y := 1) (by omega) with ⟨b0, w0, hw0p, _, h1eq, hteq⟩
    have hb0 : ∀ k, b0 k = 0 := fun k => by
      by_contra hne
      have hd : G.q k ∣ 1 := by
        rw [h1eq]
        exact dvd_mul_of_dvd_left (dvd_trans
          (by simpa using Nat.pow_dvd_pow (G.q k) (show 1 ≤ b0 k by omega))
          (Finset.dvd_prod_of_mem (fun j => G.q j ^ b0 j) (Finset.mem_univ k))) _
      exact (G.q_prime k).not_dvd_one hd
    simp only [mul_one, hb0, add_zero] at hteq
    rw [hteq]; exact Nat.le_mul_of_pos_right _ (tau_pos hw0p)
  calc (∏ k : Fin t, (G.q k - 1 + b k)) * tau w
      ≤ (tau (baseOdd G) * ∏ k : Fin t, G.q k ^ b k) * w :=
        Nat.mul_le_mul (le_trans hpt (Nat.mul_le_mul_right _ htM_eq)) (tau_le_self hwpos)
    _ = tau (baseOdd G) * ((∏ k : Fin t, G.q k ^ b k) * w) := by ring

private lemma prod_q_sub_one_add_le_baseOdd_mul {t : ℕ} (G : GoodPrimeTuple t) (b : Fin t → ℕ) :
    ∏ k : Fin t, (G.q k - 1 + b k) ≤ baseOdd G * ∏ k : Fin t, G.q k ^ b k := by
  have hM_ge : ∏ k : Fin t, (G.q k - 1) ≤ baseOdd G := Finset.prod_le_prod' fun k _ => by
    have hq5 := q_ge_five G k
    calc G.q k - 1 ≤ G.q k ^ 1 := by rw [pow_one]; omega
      _ ≤ G.q k ^ (G.q k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc ∏ k : Fin t, (G.q k - 1 + b k)
      ≤ ∏ k : Fin t, ((G.q k - 1) * G.q k ^ b k) :=
        Finset.prod_le_prod' fun k _ => q_sub_one_add_le_mul_pow (q_ge_five G k)
    _ = (∏ k : Fin t, (G.q k - 1)) * ∏ k : Fin t, G.q k ^ b k := Finset.prod_mul_distrib
    _ ≤ baseOdd G * ∏ k : Fin t, G.q k ^ b k := Nat.mul_le_mul_right _ hM_ge

private lemma shift_le_six_mul {M X e s y : ℕ} (hM : Odd M) (hX : 4 ≤ X)
    (he : e ≤ 2 * X) (hy : Odd y) (hsy : 2 ^ s * y = (e + s + 1) * tau (M * y)) :
    e + s + 1 ≤ 6 * (M + 1) * X := by
  have h : ∀ e s y : ℕ, e ≤ 2 * X → Odd y →
      2 ^ s * y = (e + s + 1) * tau (M * y) → e + s + 1 ≤ 6 * (M + 1) * X := by
    intro e s y he hy hsy
    by_cases hs : s ≤ 2 * X
    · have : 1 ≤ M + 1 := by omega
      nlinarith
    · have h2s : 2 ^ s ≤ (e + s + 1) * tau M := by
        have h1 : 2 ^ s * y ≤ (e + s + 1) * tau M * y := by
          rw [hsy, mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          have hsub : (M * y).divisors ⊆ (M.divisors ×ˢ y.divisors).image (fun p => p.1 * p.2) := by
            intro d hd
            set d₁ := Nat.gcd d M
            have hd₁p : 0 < d₁ := Nat.gcd_pos_of_pos_right d hM.pos
            have hc : (d / d₁).Coprime (M / d₁) := by
              have hg := Nat.gcd_div (Nat.gcd_dvd_left d M) (Nat.gcd_dvd_right d M)
              rwa [Nat.div_self hd₁p] at hg
            have hmd : d₁ * (d / d₁) ∣ d₁ * ((M / d₁) * y) := by
              rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d M),
                Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)]
              exact Nat.dvd_of_mem_divisors hd
            exact Finset.mem_image.mpr ⟨(d₁, d / d₁), Finset.mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M, hM.pos.ne'⟩,
                Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left
                  ((Nat.mul_dvd_mul_iff_left hd₁p).mp hmd), hy.pos.ne'⟩⟩,
              Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)⟩
          exact le_trans (le_trans (Finset.card_le_card hsub)
            (le_trans Finset.card_image_le (by simp [tau])))
            (Nat.mul_le_mul_left _ (tau_le_self hy.pos))
        exact Nat.le_of_mul_le_mul_right h1 hy.pos
      have htM : tau M ≤ M := tau_le_self hM.pos
      have hlin : e + s + 1 ≤ 2 * s := by omega
      have h2s' : 2 ^ s ≤ 2 * s * M := le_trans h2s (le_trans (Nat.mul_le_mul_right _ hlin)
        (Nat.mul_le_mul_left _ htM))
      -- For all s ≥ 1, s ^ 2 ≤ 4 * 2 ^ s, so s ≤ 8 * M!
      have hs2 : s ^ 2 ≤ 4 * 2 ^ s := by
        have hs2_all : ∀ r : ℕ, r ^ 2 ≤ 4 * 2 ^ r := fun r => by
          induction r with
          | zero => simp
          | succ k ih =>
            rcases le_or_gt k 3 with hk3 | hk3
            · interval_cases k <;> norm_num
            · calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
                _ ≤ 2 * (4 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
                _ = 4 * 2 ^ (k + 1) := by ring
        exact hs2_all s
      have hs_le : s ≤ 8 * M := by nlinarith
      nlinarith
  exact h e s y he hy hsy

private lemma q_exp_le_etop {t Etop : ℕ} (G : GoodPrimeTuple t) (b : Fin t → ℕ)
    {w y' : ℕ} (hy' : Odd y') (hwcop : ∀ k : Fin t, w.Coprime (G.q k))
    (hyw : y' = (∏ k : Fin t, G.q k ^ b k) * w)
    (htau_bw : tau (baseOdd G * y') = (∏ k : Fin t, (G.q k - 1 + b k)) * tau w)
    (h1 : y' ≤ Etop * tau (baseOdd G * y')) (hEM : 4 * baseOdd G + 2 ≤ Etop) (i : Fin t) :
    b i ≤ Etop := by
  set M := baseOdd G
  have hM : Odd M := baseOdd_odd G
  have htau_y : tau y' = (∏ k : Fin t, (b k + 1)) * tau w := by
    have hind : ∀ r : Finset (Fin t),
        tau (∏ k ∈ r, G.q k ^ b k) = ∏ k ∈ r, (b k + 1) := fun r => by
      induction r using Finset.induction_on with
      | empty => simp [tau]
      | insert k r hkr ihr =>
        have hcop : (G.q k ^ b k).Coprime (∏ l ∈ r, G.q l ^ b l) :=
          Nat.coprime_prod_right_iff.mpr fun l hl =>
            ((Nat.coprime_primes (G.q_prime k) (G.q_prime l)).mpr
              (fun he => hkr (G.q_strictMono.injective he ▸ hl))).pow _ _
        rw [Finset.prod_insert hkr, Finset.prod_insert hkr, tau_mul hcop,
          tau_prime_pow (G.q_prime k), ihr]
    have hcop_pw : (∏ k : Fin t, G.q k ^ b k).Coprime w :=
      Nat.coprime_prod_left_iff.mpr fun k _ => (hwcop k).symm.pow_left (b k)
    rw [hyw, tau_mul hcop_pw, hind Finset.univ]
  have htau_My : tau (M * y') ≤ M * tau y' := by
    rw [htau_bw, htau_y, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    have hM_ge : ∏ k : Fin t, (G.q k - 1) ≤ M := Finset.prod_le_prod' fun k _ => by
      have := q_ge_five G k
      calc G.q k - 1 ≤ G.q k ^ 1 := by rw [pow_one]; omega
        _ ≤ G.q k ^ (G.q k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc ∏ k : Fin t, (G.q k - 1 + b k)
        ≤ ∏ k : Fin t, ((G.q k - 1) * (b k + 1)) := Finset.prod_le_prod' fun k _ => by
          have := q_ge_five G k
          have : 1 * b k ≤ (G.q k - 1) * b k := Nat.mul_le_mul_right _ (by omega)
          rw [mul_add, mul_one]; omega
      _ = (∏ k : Fin t, (G.q k - 1)) * ∏ k : Fin t, (b k + 1) := Finset.prod_mul_distrib
      _ ≤ M * ∏ k : Fin t, (b k + 1) := Nat.mul_le_mul_right _ hM_ge
  have hbi_eq : b i ≤ y'.factorization (G.q i) :=
    ((G.q_prime i).pow_dvd_iff_le_factorization hy'.pos.ne').mp
      (hyw ▸ dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem (fun k => G.q k ^ b k) (Finset.mem_univ i)) w)
  have hqbi : 3 ^ b i * tau y' ≤ (b i + 1) * y' :=
    odd_div_tau_lower_of_prime_pow hy' (G.q_prime i) hbi_eq
  have hty_pos : 0 < tau y' := tau_pos hy'.pos
  have hchain : 3 ^ b i * tau y' ≤ ((b i + 1) * Etop * M) * tau y' :=
    calc 3 ^ b i * tau y' ≤ (b i + 1) * y' := hqbi
      _ ≤ (b i + 1) * (Etop * (M * tau y')) :=
          Nat.mul_le_mul_left _ (le_trans h1 (Nat.mul_le_mul_left Etop htau_My))
      _ = ((b i + 1) * Etop * M) * tau y' := by ring
  have h3b : 3 ^ b i ≤ (b i + 1) * Etop * M := Nat.le_of_mul_le_mul_right hchain hty_pos
  by_contra hgt
  have hMp : 1 ≤ M := hM.pos
  have hbi6 : 6 ≤ b i := by omega
  have h3_ge : (b i + 1) ^ 3 ≤ 3 ^ b i := by
    have hall : ∀ n : ℕ, 6 ≤ n → (n + 1) ^ 3 ≤ 3 ^ n := fun n hn => by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      clear hn
      induction r with
      | zero => norm_num
      | succ r ihr =>
        have hst : (6 + (r + 1) + 1) ^ 3 ≤ 3 * (6 + r + 1) ^ 3 := by
          set a := 6 + r + 1
          have ha : 7 ≤ a := by omega
          calc (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
            _ ≤ a ^ 3 + a ^ 3 + a ^ 3 := by nlinarith
            _ = 3 * a ^ 3 := by ring
        calc (6 + (r + 1) + 1) ^ 3 ≤ 3 * (6 + r + 1) ^ 3 := hst
          _ ≤ 3 * 3 ^ (6 + r) := Nat.mul_le_mul_left 3 ihr
          _ = 3 ^ (6 + (r + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]
    exact hall (b i) hbi6
  have hlt : (b i + 1) * Etop * M < (b i + 1) ^ 3 :=
    calc (b i + 1) * Etop * M < (b i + 1) * (b i + 1) * (b i + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by omega)
      _ = (b i + 1) ^ 3 := by ring
  omega

private lemma w2_le_etop_pow_four {w₂ Etop M : ℕ} (hw₂ : 0 < w₂) (h2M : 2 * M ≤ Etop)
    (h : w₂ ≤ 2 * Etop * M * Nat.sqrt w₂) : w₂ ≤ Etop ^ 4 := by
  have h1 : w₂ ≤ Etop ^ 2 * Nat.sqrt w₂ :=
    calc w₂ ≤ Etop * (2 * M) * Nat.sqrt w₂ := by
          simpa only [show Etop * (2 * M) = 2 * Etop * M by ring] using h
      _ ≤ Etop * Etop * Nat.sqrt w₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Etop h2M)
      _ = Etop ^ 2 * Nat.sqrt w₂ := by ring
  have hsq : w₂ * w₂ ≤ Etop ^ 4 * w₂ :=
    calc w₂ * w₂ ≤ (Etop ^ 2 * Nat.sqrt w₂) * (Etop ^ 2 * Nat.sqrt w₂) := Nat.mul_le_mul h1 h1
      _ = Etop ^ 4 * (Nat.sqrt w₂ * Nat.sqrt w₂) := by ring
      _ ≤ Etop ^ 4 * w₂ := Nat.mul_le_mul_left _ (Nat.sqrt_le w₂)
  exact Nat.le_of_mul_le_mul_right hsq hw₂

open scoped Classical in
private lemma card_solutions_pred_le {t X : ℕ} (G : GoodPrimeTuple t) (hX : 4 ≤ X)
    (pred : ℕ → (Fin t → ℕ) → ℕ → Prop) :
    let M := baseOdd G
    let Etop := 6 * (M + 1) * X
    let Pairs := (Finset.Icc X (2 * X)).sigma (fun e =>
      (finite_solutions (2 ^ e * M)
        (Nat.mul_pos (Nat.pow_pos (by omega)) (baseOdd_odd G).pos)).toFinset)
    ((({en ∈ Pairs |
        ∃ s y : ℕ, Odd y ∧ en.2 = 2 ^ (en.1 + s) * M * y ∧
          2 ^ s * y = (en.1 + s + 1) * tau (M * y) ∧
          pred (s - (tau (M * y)).factorization 2)
            (fun i => y.factorization (G.q i))
            (squarefulPart
              (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)))}).card : ℕ) : ℝ) ≤
    (Etop : ℝ) * ∑ d ∈ Finset.range (Etop + 1),
      ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
        ∑ w₂ ∈ Finset.Icc 1 (Etop ^ 4) with Odd w₂ ∧ isSquareful w₂,
          if pred d (fun i => b i (Finset.mem_univ i)) w₂ then
            ((2 : ℝ) ^ d)⁻¹ *
            (∏ i : Fin t,
              ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
                ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) *
            (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ))
          else 0 := by
  classical
  intro M Etop Pairs
  have hM : Odd M := baseOdd_odd G
  have hes_le : ∀ e s y : ℕ, e ≤ 2 * X → Odd y →
      2 ^ s * y = (e + s + 1) * tau (M * y) → e + s + 1 ≤ Etop :=
    fun e s y he hy hsy => shift_le_six_mul hM hX he hy hsy
  set Sub := {en ∈ Pairs |
    ∃ s y : ℕ, Odd y ∧ en.2 = 2 ^ (en.1 + s) * M * y ∧
      2 ^ s * y = (en.1 + s + 1) * tau (M * y) ∧
      pred (s - (tau (M * y)).factorization 2)
        (fun i => y.factorization (G.q i))
        (squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)))}
  -- Parameterize each en ∈ Sub by (d, b_pi, w₂) and w₁ ≥ 1!
  set Dom := (Finset.range (Etop + 1)) ×ˢ
    (((Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1))) ×ˢ
      ({w₂ ∈ Finset.Icc 1 (Etop ^ 4) | Odd w₂ ∧ isSquareful w₂}))
  set param : (Σ _ : ℕ, ℕ) → ℕ × (∀ i ∈ (Finset.univ : Finset (Fin t)), ℕ) × ℕ :=
    fun en =>
      let s := en.2.factorization 2 - en.1
      let y := en.2 / (2 ^ (en.1 + s) * M)
      let d := s - (tau (M * y)).factorization 2
      let b : ∀ i ∈ (Finset.univ : Finset (Fin t)), ℕ := fun i _ => y.factorization (G.q i)
      let w := y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)
      (d, b, squarefulPart w)
  set w1fn : (Σ _ : ℕ, ℕ) → ℕ := fun en =>
    let s := en.2.factorization 2 - en.1
    let y := en.2 / (2 ^ (en.1 + s) * M)
    let w := y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)
    squarefreePart w
  have hunpack : ∀ en ∈ Sub,
      let s := en.2.factorization 2 - en.1
      let y := en.2 / (2 ^ (en.1 + s) * M)
      let d := s - (tau (M * y)).factorization 2
      let w := y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)
      Odd y ∧ en.2 = 2 ^ (en.1 + s) * M * y ∧
      2 ^ s * y = (en.1 + s + 1) * tau (M * y) ∧
      en.1 + s + 1 ≤ Etop ∧
      (tau (M * y)).factorization 2 ≤ s ∧
      param en ∈ Dom ∧
      pred d (fun i => y.factorization (G.q i)) (squarefulPart w) ∧
      1 ≤ w1fn en ∧
      2 ^ d * (∏ i : Fin t, G.q i ^ y.factorization (G.q i)) * squarefulPart w * w1fn en =
        (en.1 + s + 1) * extractFactor (tau (M * y)) 2 ∧
      extractFactor (tau (M * y)) 2 ≤
        (∏ i : Fin t, (G.q i - 1 + y.factorization (G.q i))) * tau (squarefulPart w) ∧
      s = d + ((∏ i : Fin t, (G.q i - 1 + y.factorization (G.q i))) *
          tau (squarefulPart w)).factorization 2 + (w1fn en).primeFactors.card := by
    intro en hen
    have ⟨henP, s', y', hy', hn_eq, hsy', hpred⟩ := Finset.mem_filter.mp hen
    have he_le : en.1 ≤ 2 * X := (Finset.mem_Icc.mp (Finset.mem_sigma.mp henP).1).2
    have hs_eq : en.2.factorization 2 - en.1 = s' := by
      rw [hn_eq, mul_assoc, factorization_two_of_odd_mul (en.1 + s') (hM.mul hy'),
        Nat.add_sub_cancel_left]
    have hy_eq' : en.2 / (2 ^ (en.1 + s') * M) = y' := by
      rw [hn_eq, Nat.mul_div_cancel_left y' (Nat.mul_pos (Nat.pow_pos (by omega)) hM.pos)]
    dsimp only
    simp only [hs_eq, hy_eq']
    have hesE : en.1 + s' + 1 ≤ Etop := hes_le en.1 s' y' he_le hy' hsy'
    have htpos : 0 < tau (M * y') := tau_pos (Nat.mul_pos hM.pos hy'.pos)
    set v := (tau (M * y')).factorization 2
    set Ω := extractFactor (tau (M * y')) 2
    have ht_fac : tau (M * y') = 2 ^ v * Ω := eq_pow_mul_extractFactor htpos.ne'
    have hvs : v ≤ s' := by
      have h1 := congrArg (fun x => x.factorization 2) hsy'
      have hΩ_ne : Ω ≠ 0 := fun h0 => htpos.ne' (by rw [ht_fac, h0, mul_zero])
      rw [factorization_two_of_odd_mul s' hy', ht_fac, ← mul_assoc,
        mul_comm (en.1 + s' + 1), mul_assoc,
        Nat.factorization_mul (Nat.pow_pos (by omega)).ne' (Nat.mul_pos (by omega)
          (Nat.pos_of_ne_zero hΩ_ne)).ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
        smul_eq_mul, mul_one] at h1
      omega
    set d := s' - v
    set b : Fin t → ℕ := fun i => y'.factorization (G.q i)
    obtain ⟨b', w, hwpos, hwcop, hyw, htau_bw⟩ := factor_out_primes G hy'.pos
    -- Note b' = b and w = y' / ∏ q_i ^ b_i by construction of factor_out_primes
    have hb'_eq : b' = b := by
      funext i
      have h1 : y'.factorization (G.q i) = b' i := by
        rw [hyw, Nat.factorization_mul
          (Finset.prod_pos (fun j _ => Nat.pow_pos (G.q_prime j).pos)).ne' hwpos.ne',
          Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd
            (((G.q_prime i).coprime_iff_not_dvd).mp (hwcop i).symm), add_zero]
        have hind : ∀ r : Finset (Fin t),
            (∏ j ∈ r, G.q j ^ b' j).factorization (G.q i) = if i ∈ r then b' i else 0 := by
          intro r
          induction r using Finset.induction_on with
          | empty => simp
          | insert j r hjr ihr =>
            rw [Finset.prod_insert hjr, Nat.factorization_mul (Nat.pow_pos (G.q_prime j).pos).ne'
              (Finset.prod_pos (fun k _ => Nat.pow_pos (G.q_prime k).pos)).ne',
              Finsupp.add_apply, ihr, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            by_cases hij : i = j
            · subst hij
              simp [hjr, Nat.Prime.factorization_self (G.q_prime i)]
            · have hne : G.q i ≠ G.q j := fun he => hij (G.q_strictMono.injective he.symm).symm
              have h0 : (G.q j).factorization (G.q i) = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hd =>
                  hne ((Nat.prime_dvd_prime_iff_eq (G.q_prime i) (G.q_prime j)).mp hd)
              simp [hij, h0]
        simpa using hind Finset.univ
      exact h1.symm
    subst hb'_eq
    have hw_eq : y' / ∏ i : Fin t, G.q i ^ b i = w := by
      rw [hyw, Nat.mul_div_cancel_left w
        (Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos))]
    set w₂ := squarefulPart w
    set w₁ := squarefreePart w
    have hww : w = w₂ * w₁ := eq_squarefulPart_mul_squarefreePart hwpos.ne'
    have hcw : w₂.Coprime w₁ := coprime_squarefulPart_squarefreePart w
    have hw_odd : Odd w := hy'.of_dvd_nat ⟨_, by rw [hyw, mul_comm]⟩
    have hw₂_odd : Odd w₂ := hw_odd.of_dvd_nat ⟨w₁, hww⟩
    have htw : tau w = tau w₂ * 2 ^ w₁.primeFactors.card := by
      rw [hww, tau_mul hcw, tau_squarefree (squarefree_squarefreePart w)]
    have hv_eq : v = ((∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂).factorization 2 +
        w₁.primeFactors.card := by
      have hpos_p : 0 < (∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂ :=
        Nat.mul_pos (Finset.prod_pos fun i _ => by have := (G.q_prime i).two_le; omega)
          (tau_pos (squarefulPart_pos w))
      calc v = (tau (M * y')).factorization 2 := rfl
        _ = (((∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂) *
            2 ^ w₁.primeFactors.card).factorization 2 := by rw [htau_bw, htw, mul_assoc]
        _ = _ := by
            rw [mul_comm, Nat.factorization_mul (by positivity) hpos_p.ne', Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.smul_apply,
              Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one, add_comm]
    have hΩ_eq : Ω = extractFactor ((∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂) 2 := by
      have h1 : 2 ^ v * Ω = 2 ^ v *
          extractFactor ((∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂) 2 := by
        have hp0 : 0 < (∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂ :=
          Nat.mul_pos (Finset.prod_pos fun i _ => by have := (G.q_prime i).two_le; omega)
            (tau_pos (squarefulPart_pos w))
        calc 2 ^ v * Ω = tau (M * y') := ht_fac.symm
          _ = ((∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂) * 2 ^ w₁.primeFactors.card := by
              rw [htau_bw, htw, mul_assoc]
          _ = _ := by
              conv_lhs => arg 1; rw [eq_pow_mul_extractFactor (p := 2) hp0.ne']
              rw [hv_eq, pow_add]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
    have hΩ_le : Ω ≤ (∏ i : Fin t, (G.q i - 1 + b i)) * tau w₂ := by
      rw [hΩ_eq]; exact Nat.div_le_self _ _
    have hmain_d : 2 ^ d * (∏ i : Fin t, G.q i ^ b i) * w₂ * w₁ = (en.1 + s' + 1) * Ω := by
      have hmul : 2 ^ v * (2 ^ d * (∏ i : Fin t, G.q i ^ b i) * w₂ * w₁) =
          2 ^ v * ((en.1 + s' + 1) * Ω) := by
        calc 2 ^ v * (2 ^ d * (∏ i : Fin t, G.q i ^ b i) * w₂ * w₁)
            = 2 ^ (v + d) * ((∏ i : Fin t, G.q i ^ b i) * (w₂ * w₁)) := by rw [pow_add]; ring
          _ = 2 ^ s' * y' := by rw [show v + d = s' by omega, ← hww, ← hyw]
          _ = (en.1 + s' + 1) * (2 ^ v * Ω) := by rw [hsy', ht_fac]
          _ = 2 ^ v * ((en.1 + s' + 1) * Ω) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    -- Bound d ≤ Etop, b i ≤ Etop, and w₂ ≤ Etop ^ 4!
    have hd_le : d ≤ Etop := by omega
    have hbi_le : ∀ i : Fin t, b i ≤ Etop := fun i =>
      q_exp_le_etop G b hy' hwcop hyw htau_bw
        (calc y' ≤ 2 ^ d * y' := Nat.le_mul_of_pos_left y' Nat.one_le_two_pow
          _ = (en.1 + s' + 1) * Ω := by
              have : 2 ^ d * (∏ k : Fin t, G.q k ^ b k) * w₂ * w₁ = 2 ^ d * y' := by
                rw [hyw, hww]; ring
              rw [← this, hmain_d]
          _ ≤ Etop * tau (M * y') := Nat.mul_le_mul hesE (Nat.div_le_self _ _))
        (by simp only [Etop]; nlinarith [hM.pos]) i
    have hw₂_le : w₂ ≤ Etop ^ 4 := by
      -- From hmain_d: w₂ ≤ Etop * (∏ (q_i - 1)) * tau w₂ ≤ Etop * M * (2 * sqrt w₂) → w₂ ≤ 4 *
      -- (Etop * M)^2
      -- Wait: make upper limit (2 * Etop * M) ^ 2? Here note 2 * M ≤ Etop is NOT enough for Etop
      -- * M ≤ Etop!
      -- Simple: from w₂ ≤ (Etop * M) * (2 * sqrt w₂), since 2 * M ≤ Etop (2*M ≤ 6*(M+1)*4!),
      -- wait: (2 * Etop * M)^2 ≤ Etop^4!
      -- Let's check: we have w₂ ≤ 2 * (Etop * M) * sqrt w₂, so w₂ ≤ 4 * Etop^2 * M^2 ≤ Etop^4!
      -- Use Etop ^ 4:
      have h1 : (∏ k : Fin t, G.q k ^ b k) * w₂ ≤
          Etop * ((∏ k : Fin t, (G.q k - 1 + b k)) * tau w₂) := by
        have : (∏ k : Fin t, G.q k ^ b k) * w₂ ≤
            2 ^ d * (∏ k : Fin t, G.q k ^ b k) * w₂ * w₁ := by
          have hd1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have hw1 : 1 ≤ w₁ := squarefreePart_pos w
          calc (∏ k : Fin t, G.q k ^ b k) * w₂
              ≤ 2 ^ d * ((∏ k : Fin t, G.q k ^ b k) * w₂) := Nat.le_mul_of_pos_left _ hd1
            _ ≤ 2 ^ d * ((∏ k : Fin t, G.q k ^ b k) * w₂) * w₁ := Nat.le_mul_of_pos_right _ hw1
            _ = _ := by ring
        exact le_trans this (hmain_d ▸ Nat.mul_le_mul hesE hΩ_le)
      have hq_dom : ∏ k : Fin t, (G.q k - 1 + b k) ≤ M * ∏ k : Fin t, G.q k ^ b k :=
        prod_q_sub_one_add_le_baseOdd_mul G b
      have hw₂_t : w₂ ≤ Etop * M * tau w₂ := by
        set Pq := ∏ k : Fin t, G.q k ^ b k
        have hPqp : 0 < Pq := Finset.prod_pos (fun k _ => Nat.pow_pos (G.q_prime k).pos)
        have : Pq * w₂ ≤ Pq * (Etop * M * tau w₂) := by
          calc Pq * w₂ ≤ Etop * ((M * Pq) * tau w₂) :=
                le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_dom))
            _ = Pq * (Etop * M * tau w₂) := by ring
        exact Nat.le_of_mul_le_mul_left this hPqp
      have hw₂_sq : w₂ ≤ 2 * Etop * M * Nat.sqrt w₂ := by
        calc w₂ ≤ Etop * M * (2 * Nat.sqrt w₂) :=
              le_trans hw₂_t (Nat.mul_le_mul_left _ (tau_le_two_mul_sqrt w₂))
          _ = 2 * Etop * M * Nat.sqrt w₂ := by ring
      exact w2_le_etop_pow_four (squarefulPart_pos w)
        (calc 2 * M ≤ 6 * (M + 1) * 1 := by omega
          _ ≤ 6 * (M + 1) * X := Nat.mul_le_mul_left _ (by omega)) hw₂_sq
    dsimp only [b] at hw_eq hbi_le hmain_d hΩ_le hv_eq
    refine ⟨hy', hn_eq, hsy', hesE, hvs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [param, hs_eq, hy_eq', hw_eq, Dom, Finset.mem_product, Finset.mem_range,
        Finset.mem_pi, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by omega, fun i _ => Nat.lt_succ_of_le (hbi_le i),
        ⟨Nat.succ_le_of_lt (squarefulPart_pos w), hw₂_le⟩, hw₂_odd, isSquareful_squarefulPart w⟩
    · simpa only [hw_eq] using hpred
    · simp only [w1fn, hs_eq, hy_eq', hw_eq]; exact Nat.succ_le_of_lt (squarefreePart_pos w)
    · simpa only [w1fn, hs_eq, hy_eq', hw_eq] using hmain_d
    · simpa only [hw_eq] using hΩ_le
    · simp only [w1fn, hs_eq, hy_eq', hw_eq]
      dsimp only [d, w₂, w₁] at hv_eq ⊢; omega
  -- Group Sub by param ∈ Dom: each fiber maps injectively via w1fn into Icc 1 ⌊W(d, b, w₂)⌋!
  rw [show ((Sub.card : ℕ) : ℝ) = ∑ _en ∈ Sub, (1 : ℝ) by simp,
    ← Finset.sum_fiberwise_of_maps_to (t := Dom) (g := param)
      (fun en hen => (hunpack en hen).2.2.2.2.2.1),
    Finset.mul_sum]
  simp only [Dom, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun w₂ hw₂ => ?_
  set Fib := {en ∈ Sub | param en = (d, b, w₂)}
  rcases Finset.eq_empty_or_nonempty Fib with he0 | ⟨en₀, hen₀⟩
  · simp only [he0, Finset.sum_empty]
    split_ifs <;> positivity
  have hpred₀ : pred d (fun i => b i (Finset.mem_univ i)) w₂ := by
    have hp := (hunpack en₀ (Finset.mem_filter.mp hen₀).1).2.2.2.2.2.2.1
    have heq := (Finset.mem_filter.mp hen₀).2
    have hd_eq : (param en₀).1 = d := congrArg Prod.fst heq
    have hb_eq : (param en₀).2.1 = b := congrArg (Prod.fst ∘ Prod.snd) heq
    have hw_eq : (param en₀).2.2 = w₂ := congrArg (Prod.snd ∘ Prod.snd) heq
    rw [← hd_eq, ← hw_eq]
    convert hp using 1
    funext i; exact (congrFun (congrFun hb_eq i) (Finset.mem_univ i)).symm
  simp only [hpred₀, ↓reduceIte]
  set Wcap : ℝ := (Etop : ℝ) * (((2 : ℝ) ^ d)⁻¹ *
    (∏ i : Fin t,
      ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
        ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) *
    (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ)))
  have hWcap_nn : 0 ≤ Wcap := by positivity
  have hw1_bound : ∀ en ∈ Fib, w1fn en ∈ Finset.Icc 1 (Nat.floor Wcap) := by
    intro en hen
    have ⟨henS, hpeq⟩ := Finset.mem_filter.mp hen
    have hu := hunpack en henS
    have hd_eq : (param en).1 = d := congrArg Prod.fst hpeq
    have hb_eq : ∀ i : Fin t,
        (en.2 / (2 ^ (en.1 + (en.2.factorization 2 - en.1)) * M)).factorization (G.q i) =
        b i (Finset.mem_univ i) := fun i =>
      congrFun (congrFun (congrArg (Prod.fst ∘ Prod.snd) hpeq) i) (Finset.mem_univ i)
    have hw_eq : (param en).2.2 = w₂ := congrArg (Prod.snd ∘ Prod.snd) hpeq
    refine Finset.mem_Icc.mpr ⟨hu.2.2.2.2.2.2.2.1, Nat.le_floor ?_⟩
    have hmul_nat : 2 ^ d * (∏ i : Fin t, G.q i ^ b i (Finset.mem_univ i)) * w₂ * w1fn en ≤
        Etop * ((∏ i : Fin t, (G.q i - 1 + b i (Finset.mem_univ i))) * tau w₂) := by
      have hm := hu.2.2.2.2.2.2.2.2.1
      have h1 := hu.2.2.2.1
      have h2 := hu.2.2.2.2.2.2.2.2.2.1
      have hle := hm.trans_le (Nat.mul_le_mul h1 h2)
      simp only [← hd_eq, ← hw_eq, param]
      simpa only [hb_eq] using hle
    have hw₂_pos : (0 : ℝ) < w₂ := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₂).1).1
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ d) *
        (∏ i : Fin t, (G.q i : ℝ) ^ b i (Finset.mem_univ i)) * (w₂ : ℝ) := by
      refine mul_pos (mul_pos (by positivity) ?_) hw₂_pos
      exact Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast (G.q_prime i).pos) _)
    have hmul_r : ((2 : ℝ) ^ d) *
        (∏ i : Fin t, (G.q i : ℝ) ^ b i (Finset.mem_univ i)) * (w₂ : ℝ) * ((w1fn en : ℕ) : ℝ) ≤
        (Etop : ℝ) * ((∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ)) *
          ((tau w₂ : ℕ) : ℝ)) := by exact_mod_cast hmul_nat
    have hW_eq : Wcap = ((Etop : ℝ) *
        ((∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ)) *
          ((tau w₂ : ℕ) : ℝ))) /
        (((2 : ℝ) ^ d) * (∏ i : Fin t, (G.q i : ℝ) ^ b i (Finset.mem_univ i)) * (w₂ : ℝ)) := by
      dsimp only [Wcap]; rw [Finset.prod_div_distrib]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hW_eq, le_div_iff₀ hden_pos, mul_comm]
    exact hmul_r
  have hw1_inj : Set.InjOn w1fn ↑Fib := by
    intro en₁ h1 en₂ h2 hw1_eq
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    have hu₁ := hunpack en₁ h1.1
    have hu₂ := hunpack en₂ h2.1
    have hb₁ : ∀ i : Fin t,
        (en₁.2 / (2 ^ (en₁.1 + (en₁.2.factorization 2 - en₁.1)) * M)).factorization (G.q i) =
        b i (Finset.mem_univ i) := fun i =>
      congrFun (congrFun (congrArg (Prod.fst ∘ Prod.snd) h1.2) i) (Finset.mem_univ i)
    have hb₂ : ∀ i : Fin t,
        (en₂.2 / (2 ^ (en₂.1 + (en₂.2.factorization 2 - en₂.1)) * M)).factorization (G.q i) =
        b i (Finset.mem_univ i) := fun i =>
      congrFun (congrFun (congrArg (Prod.fst ∘ Prod.snd) h2.2) i) (Finset.mem_univ i)
    have hd₁ : (param en₁).1 = d := congrArg Prod.fst h1.2
    have hd₂ : (param en₂).1 = d := congrArg Prod.fst h2.2
    have hw₂₁ : (param en₁).2.2 = w₂ := congrArg (Prod.snd ∘ Prod.snd) h1.2
    have hw₂₂ : (param en₂).2.2 = w₂ := congrArg (Prod.snd ∘ Prod.snd) h2.2
    -- y₁ = y₂ (both equal (∏ q_i ^ b_i) * (w₂ * w₁)), s₁ = s₂, e₁ = e₂, n₁ = n₂!
    set y₁ := en₁.2 / (2 ^ (en₁.1 + (en₁.2.factorization 2 - en₁.1)) * M)
    set y₂ := en₂.2 / (2 ^ (en₂.1 + (en₂.2.factorization 2 - en₂.1)) * M)
    have hy_same : y₁ = y₂ := by
      obtain ⟨b₁', w_a, hwap, hwac, hy1w0, _⟩ := factor_out_primes G hu₁.1.pos
      obtain ⟨b₂', w_b, hwbp, hwbc, hy2w0, _⟩ := factor_out_primes G hu₂.1.pos
      have hy1w : y₁ = (∏ i : Fin t, G.q i ^ b₁' i) * w_a := hy1w0
      have hy2w : y₂ = (∏ i : Fin t, G.q i ^ b₂' i) * w_b := hy2w0
      have hb1' : ∀ i, b₁' i = b i (Finset.mem_univ i) := fun i => by
        have hbi1 : y₁.factorization (G.q i) = b i (Finset.mem_univ i) := hb₁ i
        rw [← hbi1, hy1w, Nat.factorization_mul
          (Finset.prod_pos (fun j _ => Nat.pow_pos (G.q_prime j).pos)).ne' hwap.ne',
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
            (((G.q_prime i).coprime_iff_not_dvd).mp (hwac i).symm), add_zero]
        have : ∀ r : Finset (Fin t), (∏ j ∈ r, G.q j ^ b₁' j).factorization (G.q i) =
            if i ∈ r then b₁' i else 0 := fun r => by
          induction r using Finset.induction_on with
          | empty => simp
          | insert j r hjr ihr =>
            rw [Finset.prod_insert hjr, Nat.factorization_mul (Nat.pow_pos (G.q_prime j).pos).ne'
              (Finset.prod_pos (fun k _ => Nat.pow_pos (G.q_prime k).pos)).ne',
              Finsupp.add_apply, ihr, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            by_cases hij : i = j
            · subst hij; simp [hjr, Nat.Prime.factorization_self (G.q_prime i)]
            · simp [hij, Nat.factorization_eq_zero_of_not_dvd fun hd => hij
                (G.q_strictMono.injective ((Nat.prime_dvd_prime_iff_eq (G.q_prime i)
                  (G.q_prime j)).mp hd))]
        have hu := this Finset.univ; simp only [Finset.mem_univ, ↓reduceIte] at hu; exact hu.symm
      have hb2' : ∀ i, b₂' i = b i (Finset.mem_univ i) := fun i => by
        have hbi2 : y₂.factorization (G.q i) = b i (Finset.mem_univ i) := hb₂ i
        rw [← hbi2, hy2w, Nat.factorization_mul
          (Finset.prod_pos (fun j _ => Nat.pow_pos (G.q_prime j).pos)).ne' hwbp.ne',
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
            (((G.q_prime i).coprime_iff_not_dvd).mp (hwbc i).symm), add_zero]
        have : ∀ r : Finset (Fin t), (∏ j ∈ r, G.q j ^ b₂' j).factorization (G.q i) =
            if i ∈ r then b₂' i else 0 := fun r => by
          induction r using Finset.induction_on with
          | empty => simp
          | insert j r hjr ihr =>
            rw [Finset.prod_insert hjr, Nat.factorization_mul (Nat.pow_pos (G.q_prime j).pos).ne'
              (Finset.prod_pos (fun k _ => Nat.pow_pos (G.q_prime k).pos)).ne',
              Finsupp.add_apply, ihr, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            by_cases hij : i = j
            · subst hij; simp [hjr, Nat.Prime.factorization_self (G.q_prime i)]
            · simp [hij, Nat.factorization_eq_zero_of_not_dvd fun hd => hij
                (G.q_strictMono.injective ((Nat.prime_dvd_prime_iff_eq (G.q_prime i)
                  (G.q_prime j)).mp hd))]
        have hu := this Finset.univ; simp only [Finset.mem_univ, ↓reduceIte] at hu; exact hu.symm
      have hwa_eq : y₁ / ∏ i : Fin t, G.q i ^ y₁.factorization (G.q i) = w_a := by
        have hp_eq : ∏ i : Fin t, G.q i ^ y₁.factorization (G.q i) =
            ∏ i : Fin t, G.q i ^ b₁' i :=
          Finset.prod_congr rfl (fun i _ => congrArg (G.q i ^ ·) ((hb₁ i).trans (hb1' i).symm))
        rw [hp_eq, hy1w, Nat.mul_div_cancel_left _
          (Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos))]
      have hwb_eq : y₂ / ∏ i : Fin t, G.q i ^ y₂.factorization (G.q i) = w_b := by
        have hp_eq : ∏ i : Fin t, G.q i ^ y₂.factorization (G.q i) =
            ∏ i : Fin t, G.q i ^ b₂' i :=
          Finset.prod_congr rfl (fun i _ => congrArg (G.q i ^ ·) ((hb₂ i).trans (hb2' i).symm))
        rw [hp_eq, hy2w, Nat.mul_div_cancel_left _
          (Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos))]
      have hw_same : w_a = w_b := by
        rw [eq_squarefulPart_mul_squarefreePart hwap.ne',
          eq_squarefulPart_mul_squarefreePart hwbp.ne']
        have hs1 : squarefulPart w_a = w₂ := (congrArg squarefulPart hwa_eq.symm).trans hw₂₁
        have hs2 : squarefulPart w_b = w₂ := (congrArg squarefulPart hwb_eq.symm).trans hw₂₂
        have hf : squarefreePart w_a = squarefreePart w_b :=
          (congrArg squarefreePart hwa_eq.symm).trans
            (hw1_eq.trans (congrArg squarefreePart hwb_eq))
        rw [hs1, hs2, hf]
      rw [hy1w, hy2w, hw_same]
      congr 1; exact Finset.prod_congr rfl (fun i _ => by rw [hb1' i, hb2' i])
    have hs_same : en₁.2.factorization 2 - en₁.1 = en₂.2.factorization 2 - en₂.1 := by
      have hs1 := hu₁.2.2.2.2.2.2.2.2.2.2
      have hs2 := hu₂.2.2.2.2.2.2.2.2.2.2
      have hpeq : ∏ i : Fin t, (G.q i - 1 + y₁.factorization (G.q i)) =
          ∏ i : Fin t, (G.q i - 1 + y₂.factorization (G.q i)) := by rw [hy_same]
      have hweq : squarefulPart (y₁ / ∏ i : Fin t, G.q i ^ y₁.factorization (G.q i)) =
          squarefulPart (y₂ / ∏ i : Fin t, G.q i ^ y₂.factorization (G.q i)) := by rw [hy_same]
      have hd12 : en₁.2.factorization 2 - en₁.1 - (tau (M * y₁)).factorization 2 =
          en₂.2.factorization 2 - en₂.1 - (tau (M * y₂)).factorization 2 := hd₁.trans hd₂.symm
      change en₁.2.factorization 2 - en₁.1 =
        (en₁.2.factorization 2 - en₁.1 - (tau (M * y₁)).factorization 2) +
          ((∏ i : Fin t, (G.q i - 1 + y₁.factorization (G.q i))) *
            tau (squarefulPart (y₁ / ∏ i : Fin t, G.q i ^ y₁.factorization (G.q i)))).factorization
              2 + (w1fn en₁).primeFactors.card at hs1
      rw [hd12, hpeq, hweq, hw1_eq] at hs1
      exact hs1.trans hs2.symm
    have he_same : en₁.1 = en₂.1 := by
      have heq1 := hu₁.2.2.1
      have heq2 := hu₂.2.2.1
      change 2 ^ _ * y₁ = _ * tau (M * y₁) at heq1
      change 2 ^ _ * y₂ = _ * tau (M * y₂) at heq2
      rw [hy_same, hs_same] at heq1
      have hmul := Nat.eq_of_mul_eq_mul_right (tau_pos (Nat.mul_pos hM.pos hu₂.1.pos))
        (heq1.symm.trans heq2)
      omega
    have hn_same : en₁.2 = en₂.2 := by
      have hn1 := hu₁.2.1; have hn2 := hu₂.2.1
      change en₁.2 = _ * y₁ at hn1; change en₂.2 = _ * y₂ at hn2
      rw [hn1, hn2, hy_same, hs_same, he_same]
    cases en₁; cases en₂; simp only at he_same hn_same; subst he_same hn_same; rfl
  have hcard_le : Fib.card ≤ Nat.floor Wcap := by
    simpa using Finset.card_le_card_of_injOn w1fn hw1_bound hw1_inj
  calc ∑ _en ∈ Fib, (1 : ℝ) = ((Fib.card : ℕ) : ℝ) := by simp
    _ ≤ ((Nat.floor Wcap : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ Wcap := Nat.floor_le hWcap_nn

open scoped Classical in
private lemma solutions_first_moment_and_tails {t : ℕ} (G : GoodPrimeTuple t) :
    ∃ C_M : ℝ, 1 ≤ C_M ∧ ∀ X B₀ H₀ D₀ : ℕ, 4 ≤ X → 1 ≤ H₀ →
      ((∑ e ∈ Finset.Icc X (2 * X), (solutions (2 ^ e * baseOdd G)).ncard : ℕ) : ℝ) ≤
        C_M * (X : ℝ) ∧
      ((({e ∈ Finset.Icc X (2 * X) |
          ∃ s y : ℕ, Odd y ∧ 2 ^ s * y = (e + s + 1) * tau (baseOdd G * y) ∧
            (H₀ < squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ∨
              (∃ i : Fin t, B₀ < y.factorization (G.q i)) ∨
              D₀ < s - (tau (baseOdd G * y)).factorization 2)}).card : ℕ) : ℝ) ≤
        C_M * (X : ℝ) * (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹) := by
  classical
  set M := baseOdd G
  have hM : Odd M := baseOdd_odd G
  obtain ⟨Csf, hCsf1, hCsf⟩ := sum_odd_squareful_tau_div_rpow_le
  -- Factor product constant Cq := ∏_{i : Fin t} (2 * q_i)
  set Cq : ℝ := ∏ i : Fin t, ((2 : ℝ) * (G.q i : ℝ))
  have hCq_ge1 : 1 ≤ Cq := by
    simpa using prod_le_prod_of_nonneg (s := (Finset.univ : Finset (Fin t)))
      (f := fun _ => (1 : ℝ)) (g := fun i => (2 : ℝ) * (G.q i : ℝ))
      (fun _ _ => zero_le_one) fun i _ => by
        have hr : (2 : ℝ) ≤ (G.q i : ℝ) := by exact_mod_cast (G.q_prime i).two_le
        linarith
  have ⟨hq_series, hq_tail⟩ := q_geom_series_and_tail G
  set C_M : ℝ := (24 : ℝ) * ((t + 2 : ℕ) : ℝ) * ((M : ℝ) + 1) * Cq * Csf
  have hCM1 : 1 ≤ C_M := by
    have h1 : (1 : ℝ) ≤ (24 : ℝ) * ((t + 2 : ℕ) : ℝ) * ((M : ℝ) + 1) := by
      have : (1 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t + 2 by omega)
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    calc (1 : ℝ) ≤ (24 : ℝ) * ((t + 2 : ℕ) : ℝ) * ((M : ℝ) + 1) := h1
      _ ≤ (24 : ℝ) * ((t + 2 : ℕ) : ℝ) * ((M : ℝ) + 1) * (Cq * Csf) :=
          le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hCq_ge1 hCsf1)
      _ = C_M := by simp only [C_M]; ring
  refine ⟨C_M, hCM1, fun X B₀ H₀ D₀ hX hH₀ => ?_⟩
  -- Common injection (e, n) ↦ (d, b, w₂, w₁) with e + s + 1 ≤ 4 * X * tau M (in fact ≤ 4 * X for s
  -- ≤ 2X!)
  -- Check s ≤ 2 * X: 2 ^ s ≤ (e + s + 1) * tau M; for universal X ≥ 4, handle X < 4 * tau M
  -- trivially via C_M? No:
  -- e + s + 1 = 2^d * (∏ q_i^(b_i)) * w₂ * w₁ / oddPart(τ) ALWAYS satisfies:
  -- since s ≤ 2 ^ s: if s ≤ 2 * X then e + s + 1 ≤ 4 * X + 1 ≤ 5 * X; if s > 2 * X then 2 ^ s ≤
  -- (2X + s + 1) * tau M ≤ 2 * s * tau M → s ≤ 4 * tau M ≤ 4 * M * X → e + s + 1 ≤ 6 * M * X!!
  set Etop := 6 * (M + 1) * X
  -- Master counting helper over any predicate pred (d, b, w₂)
  set Pairs := (Finset.Icc X (2 * X)).sigma
    (fun e => (finite_solutions (2 ^ e * M) (Nat.mul_pos (Nat.pow_pos (by omega)) hM.pos)).toFinset)
  have hcount_pred : ∀ pred : ℕ → (Fin t → ℕ) → ℕ → Prop,
      ((({en ∈ Pairs |
          ∃ s y : ℕ, Odd y ∧ en.2 = 2 ^ (en.1 + s) * M * y ∧
            2 ^ s * y = (en.1 + s + 1) * tau (M * y) ∧
            pred (s - (tau (M * y)).factorization 2)
              (fun i => y.factorization (G.q i))
              (squarefulPart
                (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)))}).card : ℕ) : ℝ) ≤
      (Etop : ℝ) * ∑ d ∈ Finset.range (Etop + 1),
        ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
          ∑ w₂ ∈ Finset.Icc 1 (Etop ^ 4) with Odd w₂ ∧ isSquareful w₂,
            if pred d (fun i => b i (Finset.mem_univ i)) w₂ then
              ((2 : ℝ) ^ d)⁻¹ *
              (∏ i : Fin t,
                ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
                  ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) *
              (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ))
            else 0 :=
    fun pred => card_solutions_pred_le G hX pred
  -- Evaluate Part 1 (pred = True) and Part 2 (pred = tail disjunction)!
  have hd_all : ∑ d ∈ Finset.range (Etop + 1), ((2 : ℝ) ^ d)⁻¹ ≤ 2 := by
    have hs : ∑ d ∈ Finset.range (Etop + 1), ((2 : ℝ)⁻¹) ^ d ≤ ∑' d : ℕ, ((2 : ℝ)⁻¹) ^ d :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
        (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs
    simpa only [inv_pow] using le_trans hs (by norm_num)
  have hd_tail : ∑ d ∈ Finset.range (Etop + 1) with D₀ < d, ((2 : ℝ) ^ d)⁻¹ ≤
      (2 : ℝ) * ((2 : ℝ) ^ D₀)⁻¹ := by
    rcases le_or_gt Etop D₀ with hle | hgt
    · have : {d ∈ Finset.range (Etop + 1) | D₀ < d} = ∅ := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false]; omega
      rw [this, Finset.sum_empty]; positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hgt.le
    calc ∑ d ∈ Finset.range (Etop + 1) with D₀ < d, ((2 : ℝ) ^ d)⁻¹
        = ((2 : ℝ) ^ D₀)⁻¹ * ∑ k ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ (k + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun d _ => d - D₀ - 1) ?_ ?_ ?_ ?_
          · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd
            exact Finset.mem_range.mpr (by omega)
          · intro d₁ h1 d₂ h2 h; simp only [Finset.mem_filter] at h1 h2; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨D₀ + k + 1, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro d hd; have := (Finset.mem_filter.mp hd).2
            rw [← inv_pow (2 : ℝ) D₀, ← pow_add, show D₀ + (d - D₀ - 1 + 1) = d by omega, inv_pow]
      _ ≤ ((2 : ℝ) ^ D₀)⁻¹ * 2 := mul_le_mul_of_nonneg_left
          (le_trans (Finset.sum_le_sum fun k _ =>
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
            (le_trans ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
              (fun _ _ => by positivity))
              (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)))
          (by positivity)
      _ = _ := mul_comm _ _
  have hb_all : ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
      (∏ i : Fin t,
        ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
          ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) ≤ Cq := by
    have heq : (∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
        ∏ i ∈ (Finset.univ : Finset (Fin t)).attach,
          ((G.q i.1 - 1 + b i.1 i.2 : ℕ) : ℝ) / ((G.q i.1 : ℝ) ^ b i.1 i.2)) =
        ∏ i : Fin t, ∑ k ∈ Finset.range (Etop + 1),
          ((G.q i - 1 + k : ℕ) : ℝ) / ((G.q i : ℝ) ^ k) := by rw [Finset.prod_sum]
    have hattach : ∀ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
        (∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
          ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) =
        ∏ i ∈ (Finset.univ : Finset (Fin t)).attach,
          ((G.q i.1 - 1 + b i.1 i.2 : ℕ) : ℝ) / ((G.q i.1 : ℝ) ^ b i.1 i.2) :=
      fun _ _ => (Finset.prod_attach _ _).symm
    rw [Finset.sum_congr rfl hattach, heq]
    exact prod_le_prod_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
      (fun i _ => hq_series i Etop)
  have hb_tail_i : ∀ i₀ : Fin t,
      ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)) with
        B₀ < b i₀ (Finset.mem_univ i₀),
        (∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
          ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) ≤ Cq * ((2 : ℝ) ^ B₀)⁻¹ := by
    intro i₀
    set S_i : Fin t → Finset ℕ := fun i =>
      if i = i₀ then Finset.Ioc B₀ Etop else Finset.range (Etop + 1)
    have hsub : {b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)) |
        B₀ < b i₀ (Finset.mem_univ i₀)} ⊆ (Finset.univ : Finset (Fin t)).pi S_i := by
      intro b hb; refine Finset.mem_pi.mpr fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range, S_i] at hb ⊢
      split_ifs with he
      · subst he; exact Finset.mem_Ioc.mpr ⟨hb.2, by have := hb.1 i hi; omega⟩
      · exact Finset.mem_range.mpr (hb.1 i hi)
    calc _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin t)).pi S_i,
            ∏ i ∈ (Finset.univ : Finset (Fin t)).attach,
              ((G.q i.1 - 1 + b i.1 i.2 : ℕ) : ℝ) / ((G.q i.1 : ℝ) ^ b i.1 i.2) := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))) ?_
          exact le_of_eq (Finset.sum_congr rfl fun _ _ => (Finset.prod_attach _ _).symm)
      _ = ∏ i : Fin t, ∑ k ∈ S_i i, ((G.q i - 1 + k : ℕ) : ℝ) / ((G.q i : ℝ) ^ k) :=
          by rw [Finset.prod_sum]
      _ ≤ ∏ i : Fin t, ((2 : ℝ) * (G.q i : ℝ) * if i = i₀ then ((2 : ℝ) ^ B₀)⁻¹ else 1) := by
          refine prod_le_prod_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
            fun i _ => ?_
          simp only [S_i]; split_ifs with he
          · exact hq_tail i B₀ Etop
          · simpa using hq_series i Etop
      _ = Cq * ((2 : ℝ) ^ B₀)⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i₀]
          simp [Cq]
  have hw_all : ∀ W : ℕ, ∑ w₂ ∈ Finset.Icc 1 W with Odd w₂ ∧ isSquareful w₂,
      ((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ) ≤ Csf := fun W =>
    le_trans (Finset.sum_le_sum fun w₂ hw₂ => by
      have hw1 : (1 : ℝ) ≤ w₂ :=
        by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₂).1).1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_trans (Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num : (3 : ℝ) / 4 ≤ 1))
          (Real.rpow_one _).le)) (hCsf W)
  have hw_tail : ∀ W : ℕ, ∑ w₂ ∈ Finset.Icc 1 W with (Odd w₂ ∧ isSquareful w₂) ∧ H₀ < w₂,
      ((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ) ≤ Csf * ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := fun W => by
    calc _ ≤ ∑ w₂ ∈ Finset.Icc 1 W with Odd w₂ ∧ isSquareful w₂,
            (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ) ^ ((3 : ℝ) / 4)) * ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
          rw [← Finset.filter_filter]
          refine le_trans (Finset.sum_le_sum fun w₂ hw₂ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity))
          have hgt : (H₀ : ℝ) ≤ w₂ := by exact_mod_cast (Finset.mem_filter.mp hw₂).2.le
          have hw_pos : (0 : ℝ) < w₂ := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
              hw₂).1).1).1
          have hsplit : (w₂ : ℝ) = (w₂ : ℝ) ^ ((3 : ℝ) / 4) * (w₂ : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hw_pos]; norm_num
          have h14 : (H₀ : ℝ) ^ ((1 : ℝ) / 4) ≤ (w₂ : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hgt (by norm_num)
          conv_lhs => rw [hsplit, div_mul_eq_div_div, div_eq_mul_inv]
          have hw2_nn : (0 : ℝ) ≤ ((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ) ^ ((3 : ℝ) / 4) :=
            div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have hH14 : (0 : ℝ) < (H₀ : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < H₀ by omega)) _
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hH14 h14) hw2_nn
      _ = (∑ w₂ ∈ Finset.Icc 1 W with Odd w₂ ∧ isSquareful w₂,
            ((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ) ^ ((3 : ℝ) / 4)) * ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Csf * ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ :=
          mul_le_mul_of_nonneg_right (hCsf W) (by positivity)
  have hEtop_r : (Etop : ℝ) = (6 : ℝ) * ((M : ℝ) + 1) * (X : ℝ) := by
    simp only [Etop]; push_cast; ring
  constructor
  · -- Part 1: Total first moment ≤ C_M * X
    have hcard_P : Pairs.card =
        ∑ e ∈ Finset.Icc X (2 * X), (solutions (2 ^ e * M)).ncard := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun e _ =>
        (Set.ncard_eq_toFinset_card _ (finite_solutions _ (Nat.mul_pos (Nat.pow_pos (by omega))
          hM.pos))).symm
    have hall_eq : {en ∈ Pairs |
        ∃ s y : ℕ, Odd y ∧ en.2 = 2 ^ (en.1 + s) * M * y ∧
          2 ^ s * y = (en.1 + s + 1) * tau (M * y) ∧ True} = Pairs := by
      ext en; simp only [Finset.mem_filter, and_true, and_iff_left_iff_imp]
      intro hen
      have hsol := (finite_solutions (2 ^ en.1 * M) (Nat.mul_pos (Nat.pow_pos (by omega))
        hM.pos)).mem_toFinset.mp
        (Finset.mem_sigma.mp hen).2
      exact (mem_solutions_two_pow_mul_iff hM).mp hsol
    have hc := hcount_pred (fun _ _ _ => True)
    rw [hall_eq, hcard_P] at hc
    simp only [↓reduceIte] at hc
    have hfac3 : (∑ d ∈ Finset.range (Etop + 1),
        ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
          ∑ w₂ ∈ Finset.Icc 1 (Etop ^ 4) with Odd w₂ ∧ isSquareful w₂,
            ((2 : ℝ) ^ d)⁻¹ *
            (∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
              ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) *
            (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ))) ≤ (2 : ℝ) * Cq * Csf := by
      have hfact : (∑ d ∈ Finset.range (Etop + 1),
          ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
            ∑ w₂ ∈ Finset.Icc 1 (Etop ^ 4) with Odd w₂ ∧ isSquareful w₂,
              ((2 : ℝ) ^ d)⁻¹ *
              (∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
                ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) *
              (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ))) =
          (∑ d ∈ Finset.range (Etop + 1), ((2 : ℝ) ^ d)⁻¹) *
          (∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
            ∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
              ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) *
          (∑ w₂ ∈ Finset.Icc 1 (Etop ^ 4) with Odd w₂ ∧ isSquareful w₂,
            ((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ)) := by
        symm
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
      rw [hfact]
      have h12 : (∑ d ∈ Finset.range (Etop + 1), ((2 : ℝ) ^ d)⁻¹) *
          (∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
            ∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
              ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) ≤ (2 : ℝ) * Cq :=
        le_trans (mul_le_mul_of_nonneg_right hd_all
          (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))))
          (mul_le_mul_of_nonneg_left hb_all (by norm_num))
      exact le_trans (mul_le_mul_of_nonneg_right h12
        (Finset.sum_nonneg (fun _ _ => by positivity)))
        (mul_le_mul_of_nonneg_left (hw_all (Etop ^ 4)) (by positivity))
    calc _ ≤ (Etop : ℝ) * ((2 : ℝ) * Cq * Csf) :=
          le_trans hc (mul_le_mul_of_nonneg_left hfac3 (by positivity))
      _ ≤ C_M * (X : ℝ) := by
          rw [hEtop_r]; simp only [C_M]
          have h1 : (1 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t + 2 by omega)
          have h2 : (0 : ℝ) < ((M : ℝ) + 1) * Cq * Csf * (X : ℝ) := by positivity
          nlinarith
  · -- Part 2: Tail count ≤ C_M * X * (H₀^(-1/4) + 2^(-B₀) + 2^(-D₀))
    -- Note: if H₀ < squarefulPart y and ∀ i, y.factorization (q_i) ≤ B₀... wait: squarefulPart y =
    -- (∏_{b_i ≥ 2} q_i^(b_i)) * squarefulPart w,
    -- here we pass pred (d, b, w₂) := H₀ < w₂ ∨ (∃ i, B₀ < b i) ∨ D₀ < d (for squarefulPart w, not
    -- squarefulPart y; adjust caller!).
    set tailPred : ℕ → (Fin t → ℕ) → ℕ → Prop := fun d b w₂ =>
      H₀ < w₂ ∨ (∃ i : Fin t, B₀ < b i) ∨ D₀ < d
    set BadE := {e ∈ Finset.Icc X (2 * X) |
      ∃ s y : ℕ, Odd y ∧ 2 ^ s * y = (e + s + 1) * tau (M * y) ∧
        (H₀ < squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ∨
          (∃ i : Fin t, B₀ < y.factorization (G.q i)) ∨
          D₀ < s - (tau (M * y)).factorization 2)}
    have hBadE_le : BadE.card ≤ ({en ∈ Pairs |
        ∃ s y : ℕ, Odd y ∧ en.2 = 2 ^ (en.1 + s) * M * y ∧
          2 ^ s * y = (en.1 + s + 1) * tau (M * y) ∧
          tailPred (s - (tau (M * y)).factorization 2)
            (fun i => y.factorization (G.q i))
            (squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)))}).card := by
      have hchoose : ∀ e ∈ BadE, ∃ n, (⟨e, n⟩ : Σ _ : ℕ, ℕ) ∈ ({en ∈ Pairs |
          ∃ s y : ℕ, Odd y ∧ en.2 = 2 ^ (en.1 + s) * M * y ∧
            2 ^ s * y = (en.1 + s + 1) * tau (M * y) ∧
            tailPred (s - (tau (M * y)).factorization 2)
              (fun i => y.factorization (G.q i))
              (squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)))}) := by
        intro e he
        obtain ⟨heI, s, y, hy, hsy, ht⟩ := Finset.mem_filter.mp he
        set n := 2 ^ (e + s) * M * y
        have hnsol : n ∈ solutions (2 ^ e * M) :=
          (mem_solutions_two_pow_mul_iff hM).mpr ⟨s, y, hy, rfl, hsy⟩
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨heI,
          (finite_solutions _ (Nat.mul_pos (Nat.pow_pos (by omega)) hM.pos)).mem_toFinset.mpr
            hnsol⟩,
          s, y, hy, rfl, hsy, ht⟩⟩
      set fn : ℕ → Σ _ : ℕ, ℕ := fun e =>
        if he : e ∈ BadE then ⟨e, (hchoose e he).choose⟩ else ⟨0, 0⟩
      refine Finset.card_le_card_of_injOn fn (fun e he => by
        have he' : e ∈ BadE := Finset.mem_coe.mp he
        exact Finset.mem_coe.mpr
          (by simpa only [fn, dif_pos he'] using (hchoose e he').choose_spec))
        fun e₁ h1 e₂ h2 heq => by
        rw [Finset.mem_coe] at h1 h2
        simpa only [fn, dif_pos h1, dif_pos h2] using congrArg Sigma.fst heq
    have hc := le_trans (Nat.cast_le.mpr hBadE_le) (hcount_pred tailPred)
    -- Pointwise split if tailPred ≤ (if H₀ < w₂) + ∑_i (if B₀ < b i) + (if D₀ < d)
    have hsum_split : (∑ d ∈ Finset.range (Etop + 1),
        ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
          ∑ w₂ ∈ Finset.Icc 1 (Etop ^ 4) with Odd w₂ ∧ isSquareful w₂,
            if tailPred d (fun i => b i (Finset.mem_univ i)) w₂ then
              ((2 : ℝ) ^ d)⁻¹ *
              (∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
                ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) *
              (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ))
            else 0) ≤
        ((2 : ℝ) * Cq * Csf) * (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ +
          (t : ℝ) * ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹) := by
      set Sd := Finset.range (Etop + 1)
      set Sb := (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1))
      set Sw := {w₂ ∈ Finset.Icc 1 (Etop ^ 4) | Odd w₂ ∧ isSquareful w₂}
      set fd : ℕ → ℝ := fun d => ((2 : ℝ) ^ d)⁻¹
      set fb : (∀ i ∈ (Finset.univ : Finset (Fin t)), ℕ) → ℝ := fun b =>
        ∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
          ((G.q i : ℝ) ^ b i (Finset.mem_univ i))
      set fw : ℕ → ℝ := fun w₂ => ((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ)
      have hpw : ∀ d ∈ Sd, ∀ b ∈ Sb, ∀ w₂ ∈ Sw,
          (if tailPred d (fun i => b i (Finset.mem_univ i)) w₂ then fd d * fb b * fw w₂ else 0) ≤
          (if H₀ < w₂ then fd d * fb b * fw w₂ else 0) +
          (∑ i : Fin t, if B₀ < b i (Finset.mem_univ i) then fd d * fb b * fw w₂ else 0) +
          (if D₀ < d then fd d * fb b * fw w₂ else 0) := by
        intro d _ b _ w₂ _
        have hnn : 0 ≤ fd d * fb b * fw w₂ :=
          mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => by positivity)))
            (by positivity)
        have h1 : 0 ≤ (if H₀ < w₂ then fd d * fb b * fw w₂ else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ ∑ i : Fin t,
            if B₀ < b i (Finset.mem_univ i) then fd d * fb b * fw w₂ else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> linarith)
        have h3 : 0 ≤ (if D₀ < d then fd d * fb b * fw w₂ else 0) := by split_ifs <;> linarith
        by_cases ht : tailPred d (fun i => b i (Finset.mem_univ i)) w₂
        · rw [if_pos ht]
          rcases ht with hH | ⟨i₀, hi₀⟩ | hD
          · rw [if_pos hH]; linarith
          · have hsi : fd d * fb b * fw w₂ ≤ ∑ i : Fin t,
                if B₀ < b i (Finset.mem_univ i) then fd d * fb b * fw w₂ else 0 := by
              have := Finset.single_le_sum (f := fun i : Fin t =>
                if B₀ < b i (Finset.mem_univ i) then fd d * fb b * fw w₂ else 0)
                (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ i₀)
              simpa [hi₀] using this
            linarith
          · rw [if_pos hD]; linarith
        · rw [if_neg ht]; linarith
      have ht1 : (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw,
          if H₀ < w₂ then fd d * fb b * fw w₂ else 0) ≤
          (2 : ℝ) * Cq * (Csf * ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹) := by
        have heq : (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw,
            if H₀ < w₂ then fd d * fb b * fw w₂ else 0) =
            (∑ d ∈ Sd, fd d) * (∑ b ∈ Sb, fb b) * (∑ w₂ ∈ Sw with H₀ < w₂, fw w₂) := by
          symm
          rw [mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        rw [heq]
        have h12 : (∑ d ∈ Sd, fd d) * (∑ b ∈ Sb, fb b) ≤ (2 : ℝ) * Cq :=
          le_trans (mul_le_mul_of_nonneg_right hd_all
            (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))))
            (mul_le_mul_of_nonneg_left hb_all (by norm_num))
        have h3 : ∑ w₂ ∈ Sw with H₀ < w₂, fw w₂ ≤ Csf * ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
          rw [Finset.filter_filter]; exact hw_tail (Etop ^ 4)
        exact le_trans (mul_le_mul_of_nonneg_right h12
          (Finset.sum_nonneg (fun _ _ => by positivity)))
          (mul_le_mul_of_nonneg_left h3 (by positivity))
      have ht2 : (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw,
          ∑ i : Fin t, if B₀ < b i (Finset.mem_univ i) then fd d * fb b * fw w₂ else 0) ≤
          (t : ℝ) * ((2 : ℝ) * (Cq * ((2 : ℝ) ^ B₀)⁻¹) * Csf) := by
        have heq : (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw,
            ∑ i : Fin t, if B₀ < b i (Finset.mem_univ i) then fd d * fb b * fw w₂ else 0) =
            ∑ i : Fin t, (∑ d ∈ Sd, fd d) *
              (∑ b ∈ Sb with B₀ < b i (Finset.mem_univ i), fb b) *
              (∑ w₂ ∈ Sw, fw w₂) := by
          conv_lhs => arg 2; ext d; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          symm
          rw [mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : B₀ < b i (Finset.mem_univ i)
          · rw [if_pos hb, ← mul_assoc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w₂ _ => (if_pos hb).symm
          · rw [if_neg hb]
            exact (Finset.sum_eq_zero fun w₂ _ => if_neg hb).symm
        rw [heq]
        have hper : ∀ i : Fin t, (∑ d ∈ Sd, fd d) *
            (∑ b ∈ Sb with B₀ < b i (Finset.mem_univ i), fb b) * (∑ w₂ ∈ Sw, fw w₂) ≤
            (2 : ℝ) * (Cq * ((2 : ℝ) ^ B₀)⁻¹) * Csf := fun i => by
          have h12 := le_trans (mul_le_mul_of_nonneg_right hd_all
            (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))))
            (mul_le_mul_of_nonneg_left (hb_tail_i i) (by norm_num))
          exact le_trans (mul_le_mul_of_nonneg_right h12
            (Finset.sum_nonneg (fun _ _ => by positivity)))
            (mul_le_mul_of_nonneg_left (hw_all (Etop ^ 4)) (by positivity))
        simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hper i)
      have ht3 : (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw,
          if D₀ < d then fd d * fb b * fw w₂ else 0) ≤
          ((2 : ℝ) * ((2 : ℝ) ^ D₀)⁻¹) * Cq * Csf := by
        have heq : (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw,
            if D₀ < d then fd d * fb b * fw w₂ else 0) =
            (∑ d ∈ Sd with D₀ < d, fd d) * (∑ b ∈ Sb, fb b) * (∑ w₂ ∈ Sw, fw w₂) := by
          symm
          rw [mul_assoc, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : D₀ < d
          · rw [if_pos hd, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w₂ _ => (if_pos hd).symm
          · rw [if_neg hd]
            exact (Finset.sum_eq_zero fun b _ =>
              Finset.sum_eq_zero fun w₂ _ => if_neg hd).symm
        rw [heq]
        have h12 := le_trans (mul_le_mul_of_nonneg_right hd_tail
          (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))))
          (mul_le_mul_of_nonneg_left hb_all (by positivity))
        exact le_trans (mul_le_mul_of_nonneg_right h12
          (Finset.sum_nonneg (fun _ _ => by positivity)))
          (mul_le_mul_of_nonneg_left (hw_all (Etop ^ 4)) (by positivity))
      calc _ ≤ (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw, if H₀ < w₂ then fd d * fb b * fw w₂ else 0) +
              (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw, ∑ i : Fin t,
                if B₀ < b i (Finset.mem_univ i) then fd d * fb b * fw w₂ else 0) +
              (∑ d ∈ Sd, ∑ b ∈ Sb, ∑ w₂ ∈ Sw, if D₀ < d then fd d * fb b * fw w₂ else 0) := by
            simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun d hd =>
              Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun w₂ hw₂ => hpw d hd b hb w₂ hw₂
        _ ≤ _ := by linarith
    have hsum_split' : (∑ d ∈ Finset.range (Etop + 1),
        ∑ b ∈ (Finset.univ : Finset (Fin t)).pi (fun _ => Finset.range (Etop + 1)),
        ∑ w₂ ∈ Finset.Icc 1 (Etop ^ 4) with Odd w₂ ∧ isSquareful w₂,
        @ite ℝ (tailPred d (fun i => b i (Finset.mem_univ i)) w₂)
          (Classical.propDecidable _)
          ((((2 : ℝ) ^ d)⁻¹ * ∏ i : Fin t, ((G.q i - 1 + b i (Finset.mem_univ i) : ℕ) : ℝ) /
            ((G.q i : ℝ) ^ b i (Finset.mem_univ i))) * (((tau w₂ : ℕ) : ℝ) / (w₂ : ℝ))) 0) ≤
        ((2 : ℝ) * Cq * Csf) * (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ +
          (t : ℝ) * ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹) :=
      le_trans (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun w₂ _ => by
          by_cases h : tailPred d (fun i => b i (Finset.mem_univ i)) w₂
          · simp only [if_pos h, le_rfl]
          · simp only [if_neg h, le_rfl]) hsum_split
    have hsub : ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + (t : ℝ) * ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹ ≤
        ((t + 2 : ℕ) : ℝ) *
          (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹) := by
      have hh : (0 : ℝ) ≤ ((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by positivity
      have hb0 : (0 : ℝ) ≤ ((2 : ℝ) ^ B₀)⁻¹ := by positivity
      have hd0 : (0 : ℝ) ≤ ((2 : ℝ) ^ D₀)⁻¹ := by positivity
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      push_cast; nlinarith
    have hfac : (Etop : ℝ) * ((2 : ℝ) * Cq * Csf * ((t + 2 : ℕ) : ℝ)) ≤ C_M * (X : ℝ) := by
      have hpos : (0 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) * ((M : ℝ) + 1) * Cq * Csf * (X : ℝ) := by positivity
      calc (Etop : ℝ) * ((2 : ℝ) * Cq * Csf * ((t + 2 : ℕ) : ℝ))
          = (12 : ℝ) * (((t + 2 : ℕ) : ℝ) * ((M : ℝ) + 1) * Cq * Csf * (X : ℝ)) := by
            rw [hEtop_r]; ring
        _ ≤ (24 : ℝ) * (((t + 2 : ℕ) : ℝ) * ((M : ℝ) + 1) * Cq * Csf * (X : ℝ)) := by linarith
        _ = C_M * (X : ℝ) := by dsimp only [C_M]; ring
    calc ((BadE.card : ℕ) : ℝ)
        ≤ (Etop : ℝ) * (((2 : ℝ) * Cq * Csf) * (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ +
            (t : ℝ) * ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹)) :=
          le_trans hc (mul_le_mul_of_nonneg_left hsum_split' (by positivity))
      _ ≤ (Etop : ℝ) * (((2 : ℝ) * Cq * Csf) * (((t + 2 : ℕ) : ℝ) *
            (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)
      _ = ((Etop : ℝ) * ((2 : ℝ) * Cq * Csf * ((t + 2 : ℕ) : ℝ))) *
            (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹) := by ring
      _ ≤ C_M * (X : ℝ) *
            (((H₀ : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + ((2 : ℝ) ^ B₀)⁻¹ + ((2 : ℝ) ^ D₀)⁻¹) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)

/-- Elementary Dirichlet divisor first moment: `∑_{n = 1}^W τ(n) ≤ W * (1 + log W)` for `W ≥ 1`. -/
private lemma sum_tau_Icc_le {W : ℕ} (hW : 1 ≤ W) :
    ((∑ n ∈ Finset.Icc 1 W, tau n : ℕ) : ℝ) ≤ (W : ℝ) * ((1 : ℝ) + Real.log (W : ℝ)) := by
  have hswap : ∑ n ∈ Finset.Icc 1 W, tau n = ∑ d ∈ Finset.Icc 1 W, W / d := by
    have h1 : ∀ n ∈ Finset.Icc 1 W,
        tau n = ∑ d ∈ Finset.Icc 1 W, if d ∣ n then 1 else 0 := fun n hn => by
      have ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      change n.divisors.card = _
      congr 1; ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hd, _⟩ =>
        ⟨⟨Nat.pos_of_dvd_of_pos hd hn1, le_trans (Nat.le_of_dvd hn1 hd) hn2⟩, hd⟩,
        fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    refine (Finset.card_bij (fun n _ => n / d)
      (fun n hn => Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          (Finset.mem_filter.mp hn).2) hd1,
          Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩)
      (fun n₁ h1 n₂ h2 heq => by
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, heq,
          Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2])
      (fun q hq => ⟨q * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos (Finset.mem_Icc.mp hq).1 hd1,
          le_trans (Nat.mul_le_mul_right d (Finset.mem_Icc.mp hq).2) (Nat.div_mul_le_self W d)⟩,
        dvd_mul_left d q⟩, Nat.mul_div_cancel q hd1⟩)).trans (by simp)
  have hharm : ∑ d ∈ Finset.Icc 1 W, (d : ℝ)⁻¹ ≤ (1 : ℝ) + Real.log (W : ℝ) := by
    obtain ⟨k, hWk⟩ := Nat.exists_eq_add_of_le hW; rw [hWk]; clear hW hWk hswap
    induction k with
    | zero => simp
    | succ k ih =>
      have hI : Finset.Icc 1 (1 + (k + 1)) = insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      have ha : (0 : ℝ) < ((1 + k : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((1 + (k + 1) : ℕ) : ℝ) := by positivity
      have hlg := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at hlg
      have hstep : (((1 + k + 1 : ℕ) : ℝ))⁻¹ ≤
          Real.log ((1 + (k + 1) : ℕ) : ℝ) - Real.log ((1 + k : ℕ) : ℝ) := by
        have hsub : 1 - ((1 + k : ℕ) : ℝ) / ((1 + (k + 1) : ℕ) : ℝ) =
            (((1 + k + 1 : ℕ) : ℝ))⁻¹ := by
          rw [show 1 + (k + 1) = 1 + k + 1 by omega]; push_cast; field_simp; ring
        linarith
      linarith
  rw [hswap, Nat.cast_sum]
  calc ∑ d ∈ Finset.Icc 1 W, ((W / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 W, (W : ℝ) * (d : ℝ)⁻¹ := Finset.sum_le_sum fun d hd => by
        rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast (Finset.mem_Icc.mp hd).1)]
        exact_mod_cast Nat.div_mul_le_self W d
    _ = (W : ℝ) * ∑ d ∈ Finset.Icc 1 W, (d : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (W : ℝ) * ((1 : ℝ) + Real.log (W : ℝ)) := mul_le_mul_of_nonneg_left hharm (by positivity)

/-! ### Section 7: Main theorems (infinite fibers of OEIS A051521 and MathOverflow 467751) -/

private lemma high_tau_shift_card_lt {N m Smax : ℕ} (hN4 : 160 ≤ N)
    (hSmax_le : Smax ≤ 2 ^ N * (3 * m + 25)) (hm_lt_2N2 : 4 * m + 20 < 2 ^ (N / 2))
    (Bad4 : Finset ℕ)
    (hBad4_sub : Bad4 ⊆ ({u ∈ Finset.Icc 1 (3 * 2 ^ (2 ^ N)) |
      2 ^ (2 ^ (N / 4)) ≤ tau u}).biUnion (fun u => Finset.Icc (u - Smax - 1) u)) :
    ((Bad4.card : ℕ) : ℝ) < ((2 ^ (2 ^ N) : ℕ) : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
  classical
  set K : ℕ := 2 ^ N
  set X : ℕ := 2 ^ K
  have hX4 : 4 ≤ X := le_trans (show 4 ≤ 2 ^ 4 by norm_num)
    (Nat.pow_le_pow_right (by omega)
      (le_trans (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))))
  set R := 2 ^ (N / 4)
  set HighTau := {u ∈ Finset.Icc 1 (3 * X) | 2 ^ R ≤ tau u}
  have hHT : ((HighTau.card : ℕ) : ℝ) * ((2 ^ R : ℕ) : ℝ) ≤ (6 : ℝ) * (K : ℝ) * (X : ℝ) := by
    have h1 : HighTau.card * 2 ^ R ≤ ∑ u ∈ Finset.Icc 1 (3 * X), tau u :=
      le_trans (Finset.card_nsmul_le_sum HighTau tau (2 ^ R)
        (fun u hu => (Finset.mem_filter.mp hu).2))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _))
    have h2 := sum_tau_Icc_le (W := 3 * X) (by omega)
    have hlog3X : (1 : ℝ) + Real.log ((3 * X : ℕ) : ℝ) ≤ (2 : ℝ) * (K : ℝ) := by
      have h3X : ((3 * X : ℕ) : ℝ) ≤ ((2 ^ (K + 2) : ℕ) : ℝ) := by
        exact_mod_cast (show 3 * X ≤ 2 ^ (K + 2) by simp only [X, pow_add]; omega)
      have hl : Real.log ((3 * X : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log ((3 * X : ℕ) : ℝ) ≤ Real.log ((2 ^ (K + 2) : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) h3X
          _ = _ := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      have hl2 : Real.log 2 ≤ 1 := le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
      have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast (le_trans (show 4 ≤ 2 ^ 2 by norm_num)
        (Nat.pow_le_pow_right (by omega) (show 2 ≤ N by omega)))
      push_cast at hl ⊢
      have hmul : ((K : ℝ) + 2) * Real.log 2 ≤ (K : ℝ) + 2 :=
        mul_le_of_le_one_right (by linarith) hl2
      linarith
    calc ((HighTau.card : ℕ) : ℝ) * ((2 ^ R : ℕ) : ℝ)
        ≤ ((3 * X : ℕ) : ℝ) * ((1 : ℝ) + Real.log ((3 * X : ℕ) : ℝ)) :=
          le_trans (by exact_mod_cast h1) h2
      _ ≤ ((3 * X : ℕ) : ℝ) * ((2 : ℝ) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog3X (by positivity)
      _ = (6 : ℝ) * (K : ℝ) * (X : ℝ) := by push_cast; ring
  have hBad4_HT : Bad4.card ≤ HighTau.card * (Smax + 2) := by
    calc Bad4.card ≤ ∑ u ∈ HighTau, (Finset.Icc (u - Smax - 1) u).card :=
          le_trans (Finset.card_le_card hBad4_sub) Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ HighTau, (Smax + 2) := Finset.sum_le_sum fun u _ => by simp; omega
      _ = HighTau.card * (Smax + 2) := by simp
  -- 6 * K * (Smax + 2) * 500000 * N ≤ 2 ^ (4 * N) < 2 ^ (2 ^ (N/4)) = 2 ^ R!
  have hR_dom : 3000000 * K * (Smax + 2) * N < 2 ^ R := by
    have h1 : 3000000 * K * (Smax + 2) * N < 2 ^ (4 * N) := by
      have hsm : Smax + 2 < 2 ^ (2 * N) := by
        have hmK : 4 * m + 30 ≤ K := by
          have : 2 * 2 ^ (N / 2) ≤ K := by
            calc 2 * 2 ^ (N / 2) = 2 ^ (N / 2 + 1) := by rw [pow_succ, mul_comm]
              _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        calc Smax + 2 < K * (4 * m + 30) := by
              have : 1 ≤ K := Nat.one_le_pow N 2 (by omega); nlinarith
          _ ≤ K * K := Nat.mul_le_mul_left K hmK
          _ = 2 ^ (2 * N) := by simp only [K, ← pow_add, two_mul]
      have h3m : 3000000 * N < K := by
        have h1' : 3000000 < 2 ^ (N / 2) :=
          lt_of_lt_of_le (by norm_num : 3000000 < 2 ^ 22)
            (Nat.pow_le_pow_right (by omega) (by omega))
        have h2' : N < 2 ^ (N - N / 2) := by
          have hsub : ∀ r : ℕ, 8 ≤ r → 2 * r + 1 < 2 ^ r := fun r hr => by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
            clear hr
            induction d with
            | zero => norm_num
            | succ d ih =>
              calc 2 * (8 + (d + 1)) + 1 ≤ 2 * (2 * (8 + d) + 1) := by omega
                _ < 2 * 2 ^ (8 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
                _ = 2 ^ (8 + (d + 1)) := by ring
          exact lt_of_le_of_lt (show N ≤ 2 * (N / 2) + 1 by omega)
            (lt_of_lt_of_le (hsub (N / 2) (by omega)) (Nat.pow_le_pow_right (by omega) (by
              omega)))
        calc 3000000 * N < 2 ^ (N / 2) * 2 ^ (N - N / 2) :=
              Nat.mul_lt_mul_of_lt_of_lt h1' h2'
          _ = K := by simp only [K, ← pow_add]; congr 1; omega
      calc 3000000 * K * (Smax + 2) * N = (3000000 * N) * K * (Smax + 2) := by ring
        _ < K * K * 2 ^ (2 * N) :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_right h3m (Nat.pow_pos (by omega))) hsm
        _ = 2 ^ (4 * N) := by simp only [K, ← pow_add]; congr 1; omega
    have h2 : 4 * N < R := by
      have hsub : ∀ r : ℕ, 8 ≤ r → 20 * r < 2 ^ r := fun r hr => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
        clear hr
        induction d with
        | zero => norm_num
        | succ d ih =>
          calc 20 * (8 + (d + 1)) ≤ 2 * (20 * (8 + d)) := by omega
            _ < 2 * 2 ^ (8 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
            _ = 2 ^ (8 + (d + 1)) := by ring
      exact lt_of_le_of_lt (show 4 * N ≤ 20 * (N / 4) by omega) (hsub (N / 4) (by omega))
    exact lt_trans h1 (Nat.pow_lt_pow_right (by omega) h2)
  rw [lt_div_iff₀ (by positivity)]
  have hmul : ((Bad4.card : ℕ) : ℝ) * ((500000 : ℝ) * (N : ℝ)) * ((2 ^ R : ℕ) : ℝ) <
      (X : ℝ) * ((2 ^ R : ℕ) : ℝ) := by
    have hb : ((Bad4.card : ℕ) : ℝ) ≤ ((HighTau.card : ℕ) : ℝ) * ((Smax + 2 : ℕ) : ℝ) := by
      exact_mod_cast hBad4_HT
    have hr : (3000000 : ℝ) * (K : ℝ) * ((Smax + 2 : ℕ) : ℝ) * (N : ℝ) < ((2 ^ R : ℕ) : ℝ) := by
      exact_mod_cast hR_dom
    calc ((Bad4.card : ℕ) : ℝ) * ((500000 : ℝ) * (N : ℝ)) * ((2 ^ R : ℕ) : ℝ)
        ≤ (((HighTau.card : ℕ) : ℝ) * ((2 ^ R : ℕ) : ℝ)) *
          ((500000 : ℝ) * ((Smax + 2 : ℕ) : ℝ) * (N : ℝ)) := by
            have hm1 := mul_le_mul_of_nonneg_right hb
              (show (0 : ℝ) ≤ ((500000 : ℝ) * (N : ℝ)) * ((2 ^ R : ℕ) : ℝ) by positivity)
            linarith
      _ ≤ ((6 : ℝ) * (K : ℝ) * (X : ℝ)) *
          ((500000 : ℝ) * ((Smax + 2 : ℕ) : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hHT (by positivity)
      _ = (X : ℝ) * ((3000000 : ℝ) * (K : ℝ) * ((Smax + 2 : ℕ) : ℝ) * (N : ℝ)) := by ring
      _ < (X : ℝ) * ((2 ^ R : ℕ) : ℝ) := mul_lt_mul_of_pos_left hr
          (Nat.cast_pos.mpr (Nat.pow_pos (by omega)))
  exact lt_of_mul_lt_mul_right hmul (by positivity)

private lemma smooth_shift_two_pow_le_tau {t N s y u : ℕ} (G : GoodPrimeTuple t)
    (hN4 : 160 ≤ N) (hK_ge_N : ((∑ i : Fin t, (G.q i + 1)) + 20) * N < 2 ^ (N / 2))
    (hy : Odd y) (hu_ge : 2 ^ (2 ^ N) ≤ u)
    (hsy : 2 ^ s * y = u * tau (baseOdd G * y))
    (hnoz : ∀ z : ℕ, z.Prime → 2 ^ (2 ^ (N / 2)) ≤ z → ¬ z ∣ u)
    (hw₂_le : squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ≤ 2 ^ (4 * N))
    (hbi_le : ∀ i : Fin t, y.factorization (G.q i) ≤ N)
    (hd_le : s - (tau (baseOdd G * y)).factorization 2 ≤ N) :
    2 ^ (2 ^ (N / 4)) ≤ tau u := by
  have hMpos : 0 < baseOdd G := (baseOdd_odd G).pos
  have hupos : 0 < u := lt_of_lt_of_le (Nat.pow_pos (by omega)) hu_ge
  set Qsum := ∑ i : Fin t, (G.q i + 1)
  set Pq := ∏ i : Fin t, G.q i ^ y.factorization (G.q i)
  have hPq_pos : 0 < Pq := Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos)
  obtain ⟨b', w, hwpos, hwc, hyw', htbw⟩ := factor_out_primes G hy.pos
  have hb' : ∀ i : Fin t, y.factorization (G.q i) = b' i := fun i => by
    rw [hyw', Nat.factorization_mul
      (Finset.prod_pos (fun j _ => Nat.pow_pos (G.q_prime j).pos)).ne' hwpos.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
        (((G.q_prime i).coprime_iff_not_dvd).mp (hwc i).symm), add_zero]
    have hind : ∀ r : Finset (Fin t), (∏ j ∈ r, G.q j ^ b' j).factorization (G.q i) =
        if i ∈ r then b' i else 0 := fun r => by
      induction r using Finset.induction_on with
      | empty => simp
      | insert j r hjr ihr =>
        rw [Finset.prod_insert hjr, Nat.factorization_mul (Nat.pow_pos (G.q_prime j).pos).ne'
          (Finset.prod_pos (fun k _ => Nat.pow_pos (G.q_prime k).pos)).ne',
          Finsupp.add_apply, ihr, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp [hjr, Nat.Prime.factorization_self (G.q_prime i)]
        · simp [hij, Nat.factorization_eq_zero_of_not_dvd fun hd => hij
            (G.q_strictMono.injective ((Nat.prime_dvd_prime_iff_eq (G.q_prime i)
              (G.q_prime j)).mp hd))]
    simpa using hind Finset.univ
  have hPq_eq : Pq = ∏ i : Fin t, G.q i ^ b' i :=
    Finset.prod_congr rfl (fun i _ => by rw [hb' i])
  have hyw : y = Pq * w := hPq_eq ▸ hyw'
  have hw_div : y / Pq = w := by rw [hyw, Nat.mul_div_cancel_left w hPq_pos]
  rw [hw_div] at hw₂_le
  set w₂ := squarefulPart w
  set w₁ := squarefreePart w
  have hww : w = w₂ * w₁ := eq_squarefulPart_mul_squarefreePart hwpos.ne'
  have hw₁_sf : Squarefree w₁ := squarefree_squarefreePart w
  have hsmall_fac : 2 ^ (s - (tau (baseOdd G * y)).factorization 2) * Pq * w₂ ≤
      2 ^ (2 ^ (N / 2)) := by
    have hPq_le : Pq ≤ 2 ^ (Qsum * N) := by
      calc Pq ≤ ∏ i : Fin t, (2 ^ G.q i) ^ N := prod_le_prod_of_nonneg
            (fun _ _ => Nat.zero_le _) fun i _ => le_trans
              (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
              (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (hbi_le i))
        _ = 2 ^ ((∑ i : Fin t, G.q i) * N) := by
            simp only [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
        _ ≤ 2 ^ (Qsum * N) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right N
            (Finset.sum_le_sum fun i _ => Nat.le_succ _))
    calc 2 ^ (s - (tau (baseOdd G * y)).factorization 2) * Pq * w₂
        ≤ 2 ^ N * 2 ^ (Qsum * N) * 2 ^ (4 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd_le) hPq_le) hw₂_le
      _ = 2 ^ ((Qsum + 5) * N) := by simp only [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (2 ^ (N / 2)) := Nat.pow_le_pow_right (by omega)
          (le_trans (Nat.mul_le_mul_right N (by omega)) hK_ge_N.le)
  have hw₁_ge : 2 ^ (2 ^ N - 2 ^ (N / 2)) ≤ w₁ := by
    set v := (tau (baseOdd G * y)).factorization 2
    have hvs : v ≤ s := by
      have h1 := congrArg (fun x => x.factorization 2) hsy
      rw [factorization_two_of_odd_mul s hy,
        Nat.factorization_mul hupos.ne' (tau_pos (Nat.mul_pos hMpos hy.pos)).ne',
        Finsupp.add_apply] at h1
      omega
    have h1 : u ≤ 2 ^ (s - v) * Pq * w₂ * w₁ := by
      have hmul : 2 ^ v * u ≤ 2 ^ v * (2 ^ (s - v) * Pq * w₂ * w₁) := by
        calc 2 ^ v * u ≤ tau (baseOdd G * y) * u :=
              Nat.mul_le_mul_right u (Nat.le_of_dvd (tau_pos (Nat.mul_pos hMpos hy.pos))
                (Nat.ordProj_dvd _ 2))
          _ = 2 ^ s * y := by rw [mul_comm, hsy]
          _ = 2 ^ v * (2 ^ (s - v) * Pq * w₂ * w₁) := by
              have hpow_sv : 2 ^ v * 2 ^ (s - v) = 2 ^ s := by
                rw [← pow_add, show v + (s - v) = s by omega]
              rw [hyw, hww, ← hpow_sv]; ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
    have h2 : 2 ^ (2 ^ (N / 2)) * 2 ^ (2 ^ N - 2 ^ (N / 2)) = 2 ^ (2 ^ N) := by
      rw [← pow_add]
      congr 1
      have : 2 ^ (N / 2) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h3 : 2 ^ (2 ^ (N / 2)) * 2 ^ (2 ^ N - 2 ^ (N / 2)) ≤ 2 ^ (2 ^ (N / 2)) * w₁ :=
      le_trans (h2.trans_le hu_ge) (le_trans h1 (Nat.mul_le_mul_right w₁ hsmall_fac))
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega))
  have hw₁_prod : w₁ = (∏ p ∈ w₁.primeFactors with p ∣ u, p) *
      (∏ p ∈ w₁.primeFactors with ¬ p ∣ u, p) := by
    rw [Finset.prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hw₁_sf]
  have hprod_primes_dvd : ∀ (r : Finset ℕ) (m : ℕ), (∀ p ∈ r, p.Prime ∧ p ∣ m) →
      (∏ p ∈ r, p) ∣ m := fun r m hr => by
    induction r using Finset.induction_on with
    | empty => simp
    | insert p r hpr ihr =>
      rw [Finset.prod_insert hpr]
      have ⟨hpp, hpd⟩ := hr p (Finset.mem_insert_self p r)
      exact (Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hpp (hr q (Finset.mem_insert_of_mem hq)).1).mpr
          (fun he => hpr (he ▸ hq))).mul_dvd_of_dvd_of_dvd hpd
        (ihr (fun q hq => hr q (Finset.mem_insert_of_mem hq)))
  have hSt_le : ∏ p ∈ w₁.primeFactors with ¬ p ∣ u, p ≤ 2 ^ (2 ^ (N / 2)) := by
    set T0 := (∏ i : Fin t, (G.q i - 1 + b' i)) * tau w₂
    have hdvd_T0 : (∏ p ∈ w₁.primeFactors with ¬ p ∣ u, p) ∣ T0 := by
      refine hprod_primes_dvd _ T0 fun p hp => ?_
      have ⟨hpf, hnpu⟩ := Finset.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      refine ⟨hpp, ?_⟩
      have hpy : p ∣ y := dvd_trans (Nat.dvd_of_mem_primeFactors hpf)
        ⟨Pq * w₂, by rw [hyw, hww]; ring⟩
      have hp_ne2 : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hy)
        (even_iff_two_dvd.mpr (he ▸ hpy))
      have hptau : p ∣ tau (baseOdd G * y) :=
        (hpp.dvd_mul.mp (hsy ▸ dvd_mul_of_dvd_right hpy _)).resolve_left hnpu
      rw [htbw, hww, tau_mul (coprime_squarefulPart_squarefreePart w),
        tau_squarefree hw₁_sf, ← mul_assoc] at hptau
      exact (hpp.dvd_mul.mp hptau).resolve_right fun h2 =>
        hp_ne2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h2))
    have hT0_le : T0 ≤ 2 ^ (2 ^ (N / 2)) := by
      have hp_le : ∏ i : Fin t, (G.q i - 1 + b' i) ≤ 2 ^ (Qsum * N) := by
        calc ∏ i : Fin t, (G.q i - 1 + b' i)
            ≤ ∏ i : Fin t, 2 ^ ((G.q i + 1) * N) := prod_le_prod_of_nonneg
              (fun _ _ => Nat.zero_le _) fun i _ => le_trans
                (show G.q i - 1 + b' i ≤ (G.q i + 1) * N by
                  have hbi : b' i ≤ N := hb' i ▸ hbi_le i
                  calc G.q i - 1 + b' i ≤ G.q i * 1 + 1 * N := by omega
                    _ ≤ G.q i * N + 1 * N :=
                        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
                    _ = (G.q i + 1) * N := by ring)
                Nat.lt_two_pow_self.le
          _ = 2 ^ (Qsum * N) := by rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
      calc T0 ≤ 2 ^ (Qsum * N) * 2 ^ (4 * N) :=
            Nat.mul_le_mul hp_le (le_trans (tau_le_self (squarefulPart_pos w)) hw₂_le)
        _ = 2 ^ ((Qsum + 4) * N) := by simp only [← pow_add]; congr 1; ring
        _ ≤ 2 ^ (2 ^ (N / 2)) := Nat.pow_le_pow_right (by omega)
            (le_trans (Nat.mul_le_mul_right N (by omega)) hK_ge_N.le)
    have hT0_pos : 0 < T0 := Nat.mul_pos
      (Finset.prod_pos fun i _ => by have := (G.q_prime i).two_le; omega)
      (tau_pos (squarefulPart_pos w))
    exact le_trans (Nat.le_of_dvd hT0_pos hdvd_T0) hT0_le
  set Su := {p ∈ w₁.primeFactors | p ∣ u}
  have hSu_card : 2 ^ (N / 4) ≤ Su.card := by
    have h2N2_le : 2 * 2 ^ (N / 2) ≤ 2 ^ N := by
      calc 2 * 2 ^ (N / 2) = 2 ^ (N / 2 + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    have hprod_ge : 2 ^ (2 ^ N - 2 * 2 ^ (N / 2)) ≤ 2 ^ (2 ^ (N / 2) * Su.card) := by
      have h1 : 2 ^ (2 ^ N - 2 * 2 ^ (N / 2)) * 2 ^ (2 ^ (N / 2)) ≤
          2 ^ (2 ^ N - 2 ^ (N / 2)) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : ∏ p ∈ Su, p ≤ (2 ^ (2 ^ (N / 2))) ^ Su.card := by
        calc ∏ p ∈ Su, p ≤ ∏ _p ∈ Su, 2 ^ (2 ^ (N / 2)) := Finset.prod_le_prod' fun p hp => by
              have ⟨hpf, hpu⟩ := Finset.mem_filter.mp hp
              by_contra hgt
              exact hnoz p (Nat.prime_of_mem_primeFactors hpf) (by omega) hpu
          _ = (2 ^ (2 ^ (N / 2))) ^ Su.card := Finset.prod_const _
      have h4 : 2 ^ (2 ^ N - 2 * 2 ^ (N / 2)) * 2 ^ (2 ^ (N / 2)) ≤
          (2 ^ (2 ^ (N / 2))) ^ Su.card * 2 ^ (2 ^ (N / 2)) :=
        le_trans (le_trans h1 (le_trans hw₁_ge (hw₁_prod ▸ Nat.mul_le_mul_left _ hSt_le)))
          (Nat.mul_le_mul_right _ h2)
      rw [← pow_mul] at h4
      exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by omega))
    have hexp : 2 ^ N - 2 * 2 ^ (N / 2) ≤ 2 ^ (N / 2) * Su.card := by
      by_contra hgt
      exact absurd (Nat.pow_lt_pow_right (by omega) (by omega)) (not_lt.mpr hprod_ge)
    have hR_mul : 2 ^ (N / 2) * 2 ^ (N / 4) ≤ 2 ^ N - 2 * 2 ^ (N / 2) := by
      have h2_le : 2 ≤ 2 ^ (N / 4) := le_trans (by norm_num : 2 ≤ 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have h1 : 2 ^ (N / 2) * 2 ^ (N / 4) + 2 * 2 ^ (N / 2) ≤ 2 ^ N := by
        calc 2 ^ (N / 2) * 2 ^ (N / 4) + 2 * 2 ^ (N / 2)
            = 2 ^ (N / 2) * (2 ^ (N / 4) + 2) := by ring
          _ ≤ 2 ^ (N / 2) * 2 ^ (N / 4 + 1) :=
              Nat.mul_le_mul_left _ (by rw [pow_succ]; omega)
          _ = 2 ^ (N / 2 + (N / 4 + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_sub_of_add_le h1
    exact Nat.le_of_mul_le_mul_left (le_trans hR_mul hexp) (Nat.pow_pos (by omega))
  have hdvd_u : (∏ p ∈ Su, p) ∣ u := hprod_primes_dvd Su u fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hsf_Su : Squarefree (∏ p ∈ Su, p) :=
    hw₁_sf.squarefree_of_dvd (hw₁_prod ▸ dvd_mul_right _ _)
  have hpf_Su : (∏ p ∈ Su, p).primeFactors = Su :=
    Nat.primeFactors_prod (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  calc 2 ^ (2 ^ (N / 4)) ≤ 2 ^ Su.card := Nat.pow_le_pow_right (by omega) hSu_card
    _ = tau (∏ p ∈ Su, p) := by rw [tau_squarefree hsf_Su, hpf_Su]
    _ ≤ tau u := Finset.card_le_card (Nat.divisors_subset_of_dvd hupos.ne' hdvd_u)

open scoped Classical in
private lemma smooth_shift_bad_card_lt {t N : ℕ} (G : GoodPrimeTuple t) (hN4 : 160 ≤ N)
    (hMN : baseOdd G ≤ N)
    (h2N2_large : ((∑ i : Fin t, (G.q i + 1)) + 20) * N * 2 ^ (N / 4) < 2 ^ (N / 2))
    (hZ_gt_shift : 2 ^ N * (4 * (baseOdd G + (∑ i : Fin t, (G.q i + 1)) * N + 4 * N + 2)) +
      (2 ^ N * (4 * (baseOdd G + (∑ i : Fin t, (G.q i + 1)) * N + 4 * N + 2)) +
        2 * 2 ^ N + baseOdd G + 20) + 10 * 2 ^ N < 2 ^ (2 ^ (N / 2))) :
    let M := baseOdd G
    let K := 2 ^ N
    let X := 2 ^ K
    let Z := 2 ^ (2 ^ (N / 2))
    let Iex := Finset.Icc X (2 * X)
    let Bad2 := {e ∈ Iex | ∃ s y : ℕ, Odd y ∧ 2 ^ s * y = (e + s + 1) * tau (M * y) ∧
      (2 ^ (4 * N) < squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ∨
        (∃ i : Fin t, N < y.factorization (G.q i)) ∨
        N < s - (tau (M * y)).factorization 2)}
    let Bad4 := {e ∈ Iex \ Bad2 | ∃ s y : ℕ, Odd y ∧
      2 ^ s * y = (e + s + 1) * tau (M * y) ∧
      ∀ z : ℕ, z.Prime → Z ≤ z → ¬ z ∣ e + s + 1}
    ((Bad4.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
  classical
  intro M K X Z Iex Bad2 Bad4
  set Qsum := ∑ i : Fin t, (G.q i + 1)
  set m := 4 * (M + Qsum * N + 4 * N + 2)
  set Smax := K * m + 2 * K + M + 20
  have hMpos : 0 < M := (baseOdd_odd G).pos
  have hK_ge_N : (Qsum + 20) * N < 2 ^ (N / 2) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) h2N2_large
  have hm_lt_2N2 : 4 * m + 20 < 2 ^ (N / 2) := by
    have hm_le : 4 * m + 20 ≤ 20 * ((Qsum + 20) * N) := by dsimp only [m]; nlinarith
    have h20 : 20 ≤ 2 ^ (N / 4) := le_trans (by norm_num : 20 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt_of_le_of_lt hm_le (lt_of_le_of_lt
      (by rw [mul_comm 20]; exact Nat.mul_le_mul_left _ h20) h2N2_large)
  have hSmax_X : Smax + 2 < X := by
    have h1 : Smax + 2 < Z := by
      have : 1 ≤ K := Nat.one_le_pow N 2 (by omega)
      change K * m + Smax + 10 * K < Z at hZ_gt_shift; omega
    exact lt_trans h1 (Nat.pow_lt_pow_right (by omega)
      (Nat.pow_lt_pow_right (by omega) (show N / 2 < N by omega)))
  have hBad4_sub : Bad4 ⊆ ({u ∈ Finset.Icc 1 (3 * X) | 2 ^ (2 ^ (N / 4)) ≤ tau u}).biUnion
      (fun u => Finset.Icc (u - Smax - 1) u) := by
    intro e he
    simp only [Bad4, Bad2, Iex, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at he
    rw [Finset.mem_biUnion]
    rcases he with ⟨⟨⟨he1, he2⟩, hnb2⟩, s, y, hy, hsy, hnoz⟩
    have hnb : ¬ (2 ^ (4 * N) < squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ∨
        (∃ i : Fin t, N < y.factorization (G.q i)) ∨
        N < s - (tau (M * y)).factorization 2) := fun h =>
      hnb2 ⟨⟨he1, he2⟩, s, y, hy, hsy, h⟩
    have hw₂_le : squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ≤
        2 ^ (4 * N) := by by_contra h; exact hnb (Or.inl (by omega))
    have hbi_le : ∀ i : Fin t, y.factorization (G.q i) ≤ N := fun i => by
      by_contra h; exact hnb (Or.inr (Or.inl ⟨i, by omega⟩))
    have hd_le : s - (tau (M * y)).factorization 2 ≤ N := by
      by_contra h; exact hnb (Or.inr (Or.inr (by omega)))
    have hs_le : s ≤ Smax := by
      by_contra hgt
      have h2s : 2 ^ s ≤ (e + s + 1) * M := by
        have h1 : 2 ^ s * y ≤ (e + s + 1) * (M * y) :=
          hsy ▸ Nat.mul_le_mul_left _ (tau_le_self (Nat.mul_pos hMpos hy.pos))
        exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) hy.pos
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le (show Smax + 1 ≤ s by omega)
      have hbase : (2 * X + Smax + 2) * M < 2 ^ (Smax + 1) := by
        have h1 : 2 * X + Smax + 2 ≤ 2 ^ (K + 3) := by
          have : 2 ^ (K + 3) = 8 * X := by dsimp only [X]; rw [pow_add]; ring
          omega
        calc (2 * X + Smax + 2) * M < 2 ^ (K + 3) * 2 ^ M :=
              Nat.mul_lt_mul_of_le_of_lt h1 Nat.lt_two_pow_self (Nat.pow_pos (by omega))
          _ = 2 ^ (K + 3 + M) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (Smax + 1) := Nat.pow_le_pow_right (by omega) (by dsimp only [Smax]; omega)
      have hind : ∀ r : ℕ, (2 * X + Smax + 2 + r) * M < 2 ^ (Smax + 1 + r) := fun r => by
        induction r with
        | zero => simpa using hbase
        | succ r ihr =>
          rw [show Smax + 1 + (r + 1) = (Smax + 1 + r) + 1 by omega, pow_succ]
          have : 2 * X + Smax + 2 + (r + 1) ≤ 2 * (2 * X + Smax + 2 + r) := by omega
          nlinarith
      have h1 := hind δ
      have h2 : (e + (Smax + 1 + δ) + 1) * M ≤ (2 * X + Smax + 2 + δ) * M :=
        Nat.mul_le_mul_right M (by omega)
      omega
    have htau_u : 2 ^ (2 ^ (N / 4)) ≤ tau (e + s + 1) :=
      smooth_shift_two_pow_le_tau G hN4 hK_ge_N hy (le_trans he1 (Nat.le_add_right e (s + 1)))
        hsy hnoz hw₂_le hbi_le hd_le
    exact ⟨e + s + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htau_u⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine high_tau_shift_card_lt hN4 ?_ hm_lt_2N2 Bad4 hBad4_sub
  have hK1 : 1 ≤ K := Nat.one_le_pow N 2 (by omega)
  have hMm : M + 20 ≤ K * (2 * m + 23) :=
    le_trans (show M + 20 ≤ 1 * (2 * m + 23) by dsimp only [m]; omega)
      (Nat.mul_le_mul_right _ hK1)
  calc Smax = K * (m + 2) + (M + 20) := by dsimp only [Smax]; ring
    _ ≤ K * (m + 2) + K * (2 * m + 23) := Nat.add_le_add_left hMm _
    _ = K * (3 * m + 25) := by ring

private lemma singleton_second_moment_le {t N : ℕ} (hN4 : 4 ≤ N)
    (G : GoodPrimeTuple t) (Usf : Finset ℕ)
    (hUsf_sub : ∀ u ∈ Usf, 2 ^ (2 ^ N) + ((∑ i : Fin t,
      (G.a i + (G.U i).primeFactors.card)) + 1 + 2 ^ N + 5) < u ∧ u ≤ 2 * 2 ^ (2 ^ N))
    (hu_omega_le : ∀ u ∈ Usf, u.primeFactors.card ≤ 2 ^ N + 1) :
    let X := 2 ^ (2 ^ N)
    let sfn : Fin t → ℕ → ℕ := fun j u =>
      G.a j + (G.U j).primeFactors.card + u.primeFactors.card
    let efn : Fin t → ℕ → ℕ := fun j u => u - sfn j u - 1
    let gfn : ℕ → ℕ := fun e =>
      ((Finset.univ ×ˢ Usf).filter (fun ju : Fin t × ℕ => efn ju.1 ju.2 = e)).card
    ((∑ e ∈ Finset.Icc X (2 * X), gfn e ^ 2 : ℕ) : ℝ) ≤
      (82 : ℝ) * (t : ℝ) ^ 2 * (N : ℝ) * (X : ℝ) := by
  classical
  intro X sfn efn gfn
  set K : ℕ := 2 ^ N
  set Amax : ℕ := (∑ i : Fin t, (G.a i + (G.U i).primeFactors.card)) + 1
  set Soff : ℕ := Amax + K + 5
  have hXpos : 0 < X := Nat.pow_pos (by omega)
  have hefn_mem : ∀ j : Fin t, ∀ u ∈ Usf, efn j u ∈ Finset.Icc X (2 * X) := fun j u hu => by
    have ⟨hu1, hu2⟩ := hUsf_sub u hu
    have hom := hu_omega_le u hu
    have haj : G.a j + (G.U j).primeFactors.card < Amax :=
      Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin t =>
        G.a i + (G.U i).primeFactors.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    simp only [efn, sfn, Soff, X, K] at hu1 hu2 hom ⊢
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  set cfn : Fin t → ℕ → ℕ := fun j e => ({u ∈ Usf | efn j u = e}).card
  have hg_eq : ∀ e : ℕ, gfn e = ∑ j : Fin t, cfn j e := fun e => by
    simp only [gfn, cfn]
    have h1 : ((Finset.univ ×ˢ Usf).filter (fun ju : Fin t × ℕ => efn ju.1 ju.2 = e)).card =
        ∑ j : Fin t, ({u ∈ Usf | efn j u = e}).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun ju _ => ⟨ju.1, ju.2⟩)
        (fun ju hju => by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hju ⊢
          exact ⟨hju.1.1, hju.1.2, hju.2⟩)
        (fun a _ b _ h => by
          cases a; cases b; cases h; rfl)
        (fun ju hju => ⟨(ju.1, ju.2), by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hju ⊢
          exact ⟨⟨hju.1, hju.2.1⟩, hju.2.2⟩, rfl⟩)
    exact h1
  have hcs_j : ∀ e : ℕ, ((gfn e : ℕ) : ℝ) ^ 2 ≤
      (t : ℝ) * ∑ j : Fin t, ((cfn j e : ℕ) : ℝ) ^ 2 := fun e => by
    rw [hg_eq e, Nat.cast_sum]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t))
      (fun _ => (1 : ℝ)) (fun j => ((cfn j e : ℕ) : ℝ))
  have hcj_sq : ∀ j : Fin t,
      ∑ e ∈ Finset.Icc X (2 * X), cfn j e ^ 2 ≤
        ∑ u ∈ Finset.Icc 1 (2 * X), (1 + 2 * u.primeFactors.card) := fun j => by
    have hpair : ∑ e ∈ Finset.Icc X (2 * X), cfn j e ^ 2 =
        ({uv ∈ Usf ×ˢ Usf | efn j uv.1 = efn j uv.2}).card := by
      have h1 : ∀ e, cfn j e ^ 2 =
          ({uv ∈ Usf ×ˢ Usf | efn j uv.1 = e ∧ efn j uv.2 = e}).card := fun e => by
        have : {uv ∈ Usf ×ˢ Usf | efn j uv.1 = e ∧ efn j uv.2 = e} =
            ({u ∈ Usf | efn j u = e}) ×ˢ ({u ∈ Usf | efn j u = e}) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩,
            fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
        rw [this, Finset.card_product, sq]
      simp_rw [h1]
      rw [← Finset.card_biUnion (fun e₁ _ e₂ _ hne => Finset.disjoint_left.mpr fun uv h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨e, _, huv, h1, h2⟩ => ⟨huv, h1.trans h2.symm⟩,
        fun ⟨huv, heq⟩ => ⟨efn j u, hefn_mem j u huv.1, huv, rfl, heq.symm⟩⟩
    rw [hpair]
    set P := {uv ∈ Usf ×ˢ Usf | efn j uv.1 = efn j uv.2}
    have hfib : P.card = ∑ w ∈ Usf, ({uv ∈ P | max uv.1 uv.2 = w}).card := by
      rw [← Finset.card_biUnion (fun w₁ _ w₂ _ hne => Finset.disjoint_left.mpr fun uv h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; refine Finset.ext fun uv => ?_
      rw [Finset.mem_biUnion]
      refine ⟨fun hp => ⟨max uv.1 uv.2, ?_, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩, fun h => ?_⟩
      · have huv := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        rcases max_choice uv.1 uv.2 with h | h <;> [exact h.symm ▸ huv.1; exact h.symm ▸ huv.2]
      · rcases h with ⟨_, _, hw⟩; exact (Finset.mem_filter.mp hw).1
    have hper : ∀ w ∈ Usf, ({uv ∈ P | max uv.1 uv.2 = w}).card ≤
        1 + 2 * w.primeFactors.card := fun w hw => by
      set om := w.primeFactors.card
      set Slt := {u ∈ Usf | u < w ∧ efn j u = efn j w}
      have hSlt' : Slt.card ≤ om := by
        have hmap : ∀ u ∈ Slt, w - u ∈ Finset.Icc 1 om := fun u hu => by
          simp only [Slt, Finset.mem_filter] at hu
          have huI := (hUsf_sub u hu.1).1
          have hwI := (hUsf_sub w hw).1
          have homu := hu_omega_le u hu.1; have homw := hu_omega_le w hw
          have haj : G.a j + (G.U j).primeFactors.card < Amax :=
            Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin t =>
              G.a i + (G.U i).primeFactors.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          have heq := hu.2.2
          have hlt_uw : u < w := hu.2.1
          have hsu : sfn j u + 1 < u := by dsimp only [sfn, Soff, K] at huI homu ⊢; omega
          have hsw : sfn j w + 1 < w := by dsimp only [sfn, Soff, K] at hwI homw ⊢; omega
          have hu_add : u = efn j u + sfn j u + 1 := by dsimp only [efn]; omega
          have hw_add : w = efn j w + sfn j w + 1 := by dsimp only [efn]; omega
          have hdiff : w + u.primeFactors.card = u + om := by
            rw [heq] at hu_add; dsimp only [sfn, om] at hu_add hw_add ⊢; omega
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simpa using Finset.card_le_card_of_injOn (fun u => w - u) hmap
          (fun u₁ h1 u₂ h2 heq => by
            simp only [Slt, Finset.mem_coe, Finset.mem_filter] at h1 h2; dsimp only at heq; omega)
      have hcov : {uv ∈ P | max uv.1 uv.2 = w} ⊆
          {(w, w)} ∪ Slt.image (fun u => (u, w)) ∪ Slt.image (fun u => (w, u)) := by
        intro ⟨u, v⟩ huv
        simp only [P, Slt, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq] at huv ⊢
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · have hvw : v = w := by omega
          subst hvw; exact Or.inl (Or.inr ⟨u, ⟨huv.1.1.1, hlt, huv.1.2⟩, rfl, rfl⟩)
        · have huw : u = w := by simpa using huv.2
          subst huw; exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · have huw : u = w := by omega
          subst huw; exact Or.inr ⟨v, ⟨huv.1.1.2, hgt, huv.1.2.symm⟩, rfl, rfl⟩
      calc ({uv ∈ P | max uv.1 uv.2 = w}).card
          ≤ ({(w, w)} ∪ Slt.image (fun u => (u, w)) ∪ Slt.image (fun u => (w, u))).card :=
            Finset.card_le_card hcov
        _ ≤ 1 + Slt.card + Slt.card := by
            have h1 := Finset.card_union_le ({(w, w)} ∪ Slt.image (fun u => (u, w)))
              (Slt.image (fun u => (w, u)))
            have h2 := Finset.card_union_le ({(w, w)} : Finset (ℕ × ℕ))
              (Slt.image (fun u => (u, w)))
            have h3 := Finset.card_image_le (s := Slt) (f := fun u => (u, w))
            have h4 := Finset.card_image_le (s := Slt) (f := fun u => (w, u))
            simp only [Finset.card_singleton] at h2; omega
        _ ≤ 1 + 2 * om := by omega
    have hUsf_sub : Usf ⊆ Finset.Icc 1 (2 * X) := fun u hu => by
      have hI := hUsf_sub u hu
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hI.1), hI.2⟩
    rw [hfib]
    exact le_trans (Finset.sum_le_sum hper)
      (Finset.sum_le_sum_of_subset_of_nonneg hUsf_sub (fun _ _ _ => Nat.zero_le _))
  have hom_bound := sum_omega_le_at_scale hN4
  have hper_j : ∀ j : Fin t, ((∑ e ∈ Finset.Icc X (2 * X), cfn j e ^ 2 : ℕ) : ℝ) ≤
      (82 : ℝ) * (N : ℝ) * (X : ℝ) := fun j => by
    have h1 : ((∑ e ∈ Finset.Icc X (2 * X), cfn j e ^ 2 : ℕ) : ℝ) ≤
        ((2 * X : ℕ) : ℝ) + (2 : ℝ) * ((∑ u ∈ Finset.Icc 1 (2 * X),
          u.primeFactors.card : ℕ) : ℝ) := by
      have := hcj_sq j
      simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show 2 * X + 1 - 1 = 2 * X by omega, smul_eq_mul, mul_one, ← Finset.mul_sum] at this
      exact_mod_cast this
    have hNX : (X : ℝ) ≤ (N : ℝ) * (X : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg X) (by exact_mod_cast (show 1 ≤ N by omega))
    have hom' : ((∑ u ∈ Finset.Icc 1 (2 * X), u.primeFactors.card : ℕ) : ℝ) ≤
        (40 : ℝ) * (N : ℝ) * (X : ℝ) := hom_bound
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith
  calc ((∑ e ∈ Finset.Icc X (2 * X), gfn e ^ 2 : ℕ) : ℝ)
      ≤ ∑ e ∈ Finset.Icc X (2 * X), (t : ℝ) * ∑ j : Fin t, ((cfn j e : ℕ) : ℝ) ^ 2 := by
        push_cast; exact Finset.sum_le_sum (fun e _ => hcs_j e)
    _ = (t : ℝ) * ∑ j : Fin t, ((∑ e ∈ Finset.Icc X (2 * X), cfn j e ^ 2 : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; push_cast; rfl
    _ ≤ (t : ℝ) * ((t : ℝ) * ((82 : ℝ) * (N : ℝ) * (X : ℝ))) :=
        mul_le_mul_of_nonneg_left (by
          simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hper_j j))
          (by positivity)
    _ = _ := by ring

open scoped Classical in
private lemma squareful_shift_bad_card_lt {N m Smax : ℕ} (hN4 : 4 ≤ N)
    (hSmax_le : Smax ≤ 2 ^ N * (3 * m + 25)) (hm_lt_2N2 : 4 * m + 20 < 2 ^ (N / 2))
    (h4N : 4 * N ≤ 2 ^ (N / 2)) (h4M : 4000000 * N + 1 < 2 ^ N)
    (hZ_gt_shift : 2 ^ N * m + Smax + 10 * 2 ^ N < 2 ^ (2 ^ (N / 2))) :
    ((({e ∈ Finset.Icc (2 ^ (2 ^ N)) (2 * 2 ^ (2 ^ N)) |
      ∃ u ∈ Finset.Icc (e - 2 ^ N * m) (e + Smax + 1),
        ∃ z : ℕ, z.Prime ∧ 2 ^ (2 ^ (N / 2)) ≤ z ∧ z ^ 2 ∣ u}).card : ℕ) : ℝ) <
      ((2 ^ (2 ^ N) : ℕ) : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
  classical
  set K : ℕ := 2 ^ N
  set X : ℕ := 2 ^ K
  set R₀ : ℕ := K
  set Z : ℕ := 2 ^ (2 ^ (N / 2))
  set Iex := Finset.Icc X (2 * X)
  set Bad3 := {e ∈ Iex | ∃ u ∈ Finset.Icc (e - R₀ * m) (e + Smax + 1),
    ∃ z : ℕ, z.Prime ∧ Z ≤ z ∧ z ^ 2 ∣ u}
  have hKpos : 0 < K := Nat.pow_pos (by omega)
  have hRm_lt_X : R₀ * m < X := lt_trans (by omega : R₀ * m < Z)
    (Nat.pow_lt_pow_right (by omega)
      (Nat.pow_lt_pow_right (by omega) (show N / 2 < N by omega)))
  have hSmax_lt_X : Smax + 1 < X := lt_trans (by omega : Smax + 1 < Z)
    (Nat.pow_lt_pow_right (by omega)
      (Nat.pow_lt_pow_right (by omega) (show N / 2 < N by omega)))
  set Uall := {u ∈ Finset.Ioc (X - R₀ * m - 1) (2 * X + Smax + 1) |
    ∃ z : ℕ, z.Prime ∧ Z ≤ z ∧ z ^ 2 ∣ u}
  have hUall_card : ((Uall.card : ℕ) : ℝ) ≤
      (4 : ℝ) * (X : ℝ) / ((Z - 1 : ℕ) : ℝ) + ((Nat.sqrt (3 * X) : ℕ) : ℝ) := by
    have hsub : Uall ⊆ (Finset.Ioc (Z - 1) (Nat.sqrt (3 * X))).biUnion
        (fun z => {u ∈ Finset.Ioc (X - R₀ * m - 1) (2 * X + Smax + 1) | u ≡ 0 [MOD z ^ 2]}) := by
      intro u hu
      simp only [Uall, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion] at hu ⊢
      rcases hu with ⟨⟨hu1, hu2⟩, z, hzp, hzZ, hzsq⟩
      have hz_sq : z ≤ Nat.sqrt (3 * X) := Nat.le_sqrt.mpr
        (by rw [← sq]; exact le_trans (Nat.le_of_dvd (by omega) hzsq) (by omega))
      exact ⟨z, ⟨by omega, hz_sq⟩, ⟨hu1, hu2⟩, Nat.modEq_zero_iff_dvd.mpr hzsq⟩
    have hlen : (2 * X + Smax + 1) - (X - R₀ * m - 1) ≤ 4 * X := by omega
    have hper : ∀ z ∈ Finset.Ioc (Z - 1) (Nat.sqrt (3 * X)),
        ((({u ∈ Finset.Ioc (X - R₀ * m - 1) (2 * X + Smax + 1) |
          u ≡ 0 [MOD z ^ 2]}).card : ℕ) : ℝ) ≤ (4 : ℝ) * (X : ℝ) / ((z : ℝ) ^ 2) + 1 := by
      intro z hz
      have hzp : 0 < z := by have := (Finset.mem_Ioc.mp hz).1; omega
      have hc := card_modEq_Ioc_le (r := 0) (Nat.pow_pos hzp : 0 < z ^ 2)
        (show X - R₀ * m - 1 ≤ 2 * X + Smax + 1 by omega)
      have h1 : (((((2 * X + Smax + 1) - (X - R₀ * m - 1)) / z ^ 2 : ℕ) : ℝ)) ≤
          (4 : ℝ) * (X : ℝ) / ((z : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast le_trans (Nat.div_mul_le_self _ (z ^ 2)) hlen
      have hcr : ((({u ∈ Finset.Ioc (X - R₀ * m - 1) (2 * X + Smax + 1) |
          u ≡ 0 [MOD z ^ 2]}).card : ℕ) : ℝ) ≤
          ((((2 * X + Smax + 1) - (X - R₀ * m - 1)) / z ^ 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hc
      linarith
    have hZ2 : 2 ≤ Z := lt_of_lt_of_le (by omega) hZ_gt_shift.le
    calc ((Uall.card : ℕ) : ℝ)
        ≤ ∑ z ∈ Finset.Ioc (Z - 1) (Nat.sqrt (3 * X)),
            ((4 : ℝ) * (X : ℝ) / ((z : ℝ) ^ 2) + 1) := le_trans
          (by exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le)
          (Finset.sum_le_sum hper)
      _ = (4 : ℝ) * (X : ℝ) *
            (∑ z ∈ Finset.Ioc (Z - 1) (Nat.sqrt (3 * X)), (1 : ℝ) / ((z : ℝ) ^ 2)) +
          (((Finset.Ioc (Z - 1) (Nat.sqrt (3 * X))).card : ℕ) : ℝ) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
      _ ≤ (4 : ℝ) * (X : ℝ) * ((1 : ℝ) / ((Z - 1 : ℕ) : ℝ)) + ((Nat.sqrt (3 * X) : ℕ) : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (sum_inv_sq_gt (by omega : 1 ≤ Z - 1)) (by positivity))
            (by exact_mod_cast (show (Finset.Ioc (Z - 1) (Nat.sqrt (3 * X))).card ≤
              Nat.sqrt (3 * X) by simp))
      _ = _ := by ring
  -- Each u ∈ Uall covers at most R₀ * m + Smax + 2 values of e ∈ Bad3
  have hBad3_U : Bad3.card ≤ Uall.card * (R₀ * m + Smax + 2) := by
    have hsub : Bad3 ⊆ Uall.biUnion
        (fun u => Finset.Icc (u - Smax - 1) (u + R₀ * m)) := by
      intro e he
      simp only [Bad3, Iex, Uall, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion,
        Finset.mem_Ioc] at he ⊢
      rcases he with ⟨⟨he1, he2⟩, u, ⟨hu1, hu2⟩, hz⟩
      exact ⟨u, ⟨⟨by omega, by omega⟩, hz⟩, by omega, by omega⟩
    calc Bad3.card ≤ ∑ u ∈ Uall, (Finset.Icc (u - Smax - 1) (u + R₀ * m)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Uall, (R₀ * m + Smax + 2) :=
          Finset.sum_le_sum fun u _ => by simp; omega
      _ = Uall.card * (R₀ * m + Smax + 2) := by simp
  set Wlen : ℕ := R₀ * m + Smax + 2
  have hZ_dom : 4000000 * N * Wlen < Z - 1 := by
    -- Wlen ≤ 2 ^ (2 * N) and 4000000 * N ≤ 2 ^ (2 * N), so LHS ≤ 2 ^ (4 * N) < 2 ^ (2 ^ (N/2)) -
    -- 1!
    have h1 : 4000000 * N * Wlen + 1 < 2 ^ (4 * N) := by
      have hw : Wlen < 2 ^ (2 * N) := by
        have hmK : 4 * m + 30 ≤ K := by
          have : 2 ^ (N / 2) * 2 ≤ K := by
            calc 2 ^ (N / 2) * 2 = 2 ^ (N / 2 + 1) := by rw [pow_succ]
              _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        calc Wlen < K * (4 * m + 30) := by simp only [Wlen, R₀]; nlinarith
          _ ≤ K * K := Nat.mul_le_mul_left K hmK
          _ = 2 ^ (2 * N) := by simp only [K, ← pow_add, two_mul]
      have hn : 4000000 * N + 1 < 2 ^ (2 * N) := by
        have : 4000000 * N + 1 < K := h4M
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      calc 4000000 * N * Wlen + 1 < (4000000 * N + 1) * 2 ^ (2 * N) := by nlinarith
        _ < 2 ^ (2 * N) * 2 ^ (2 * N) := Nat.mul_lt_mul_of_pos_right hn (by positivity)
        _ = 2 ^ (4 * N) := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (4 * N) ≤ Z := Nat.pow_le_pow_right (by omega) h4N
    omega
  have ht1 : (4 : ℝ) * (X : ℝ) / ((Z - 1 : ℕ) : ℝ) * (Wlen : ℝ) <
      (X : ℝ) / ((1000000 : ℝ) * (N : ℝ)) := by
    have hZ1 : (0 : ℝ) < ((Z - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Z - 1 by omega)
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hZ1 (by positivity)]
    have hr : (4000000 : ℝ) * (N : ℝ) * (Wlen : ℝ) < ((Z - 1 : ℕ) : ℝ) := by
      exact_mod_cast hZ_dom
    have hXr : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
    have hmulX := mul_lt_mul_of_pos_left hr hXr
    linarith
  have ht2 : ((Nat.sqrt (3 * X) : ℕ) : ℝ) * (Wlen : ℝ) <
      (X : ℝ) / ((1000000 : ℝ) * (N : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hKeven0 : 2 * (K / 2) = K :=
      Nat.mul_div_cancel' (dvd_pow_self 2 (show N ≠ 0 by omega))
    have hsq : Nat.sqrt (3 * X) ≤ 2 * 2 ^ (K / 2) := by
      have h1 : 3 * X < (2 * 2 ^ (K / 2)) ^ 2 := by
        have h4 : (2 * 2 ^ (K / 2)) ^ 2 = 4 * X := by
          rw [mul_pow, ← pow_mul, mul_comm (K / 2) 2, hKeven0]; ring
        have hXp : 0 < X := Nat.pow_pos (by omega)
        omega
      exact (Nat.sqrt_lt'.mpr h1).le
    have hsmall : 2 * Wlen * 1000000 * N < 2 ^ (K / 2) := by
      have h1 : 2 * Wlen * 1000000 * N < Z := by
        have hle : 2 * Wlen * 1000000 * N ≤ 4000000 * N * Wlen := by
          have : 2 * Wlen * 1000000 * N = 2000000 * (N * Wlen) := by ring
          have : 4000000 * N * Wlen = 4000000 * (N * Wlen) := by ring
          omega
        omega
      have h2 : 2 ^ (N / 2) < K / 2 := by
        have : 2 * 2 ^ (N / 2) < K := by
          calc 2 * 2 ^ (N / 2) = 2 ^ (N / 2 + 1) := by rw [pow_succ, mul_comm]
            _ < 2 ^ N := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      exact lt_trans h1 (Nat.pow_lt_pow_right (by omega) h2)
    have hprod : Nat.sqrt (3 * X) * Wlen * (1000000 * N) < X := by
      have hKeven : K / 2 + K / 2 = K := by
        have h2d : 2 ∣ K := dvd_pow_self 2 (show N ≠ 0 by omega)
        have h2k : 2 * (K / 2) = K := Nat.mul_div_cancel' h2d
        omega
      calc Nat.sqrt (3 * X) * Wlen * (1000000 * N)
          ≤ (2 * 2 ^ (K / 2)) * Wlen * (1000000 * N) := by gcongr
        _ = 2 ^ (K / 2) * (2 * Wlen * 1000000 * N) := by ring
        _ < 2 ^ (K / 2) * 2 ^ (K / 2) := Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
        _ = X := by simp only [X, ← pow_add, hKeven]
    have hr : ((Nat.sqrt (3 * X) * Wlen * (1000000 * N) : ℕ) : ℝ) < (X : ℝ) := by
      exact_mod_cast hprod
    push_cast at hr; linarith
  have hmul := le_trans (by exact_mod_cast hBad3_U : ((Bad3.card : ℕ) : ℝ) ≤ _)
    (mul_le_mul_of_nonneg_right hUall_card (by positivity : (0 : ℝ) ≤ Wlen))
  rw [add_mul] at hmul
  have hhalf : (X : ℝ) / ((1000000 : ℝ) * (N : ℝ)) + (X : ℝ) / ((1000000 : ℝ) * (N : ℝ)) =
      (X : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
    have : (0 : ℝ) < N := by positivity
    field_simp; ring
  linarith

private lemma paley_zygmund_good_card {k X N : ℕ} (hk : 1 ≤ k) (hN4 : 4 ≤ N) (hX4 : 4 ≤ X)
    (gfn : ℕ → ℕ)
    (hg_sum1 : (4 : ℝ) * (k : ℝ) * (X : ℝ) ≤ ((∑ e ∈ Finset.Icc X (2 * X), gfn e : ℕ) : ℝ))
    (hg_sum2 : ((∑ e ∈ Finset.Icc X (2 * X), gfn e ^ 2 : ℕ) : ℝ) ≤
      (82 : ℝ) * ((20 * k : ℕ) : ℝ) ^ 2 * (N : ℝ) * (X : ℝ)) :
    (X : ℝ) / ((100000 : ℝ) * (N : ℝ)) ≤
      ((({e ∈ Finset.Icc X (2 * X) | k ≤ gfn e}).card : ℕ) : ℝ) := by
  set t : ℕ := 20 * k
  set GoodG := {e ∈ Finset.Icc X (2 * X) | k ≤ gfn e}
  have hlow : (2 : ℝ) * (k : ℝ) * (X : ℝ) ≤ ((∑ e ∈ GoodG, gfn e : ℕ) : ℝ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc X (2 * X))
      (fun e => k ≤ gfn e) gfn).symm
    have hsmall : ∑ e ∈ Finset.Icc X (2 * X) with ¬ k ≤ gfn e, gfn e ≤ k * (X + 1) := by
      calc _ ≤ ∑ _e ∈ Finset.Icc X (2 * X), k := le_trans
            (Finset.sum_le_sum fun e he => by have := (Finset.mem_filter.mp he).2; omega)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.zero_le _))
        _ = (X + 1) * k := by simp [show 2 * X + 1 - X = X + 1 by omega]
        _ = k * (X + 1) := mul_comm _ _
    have hsr : ((∑ e ∈ Finset.Icc X (2 * X) with ¬ k ≤ gfn e, gfn e : ℕ) : ℝ) ≤
        (2 : ℝ) * (k : ℝ) * (X : ℝ) := by
      have h1 : ((k * (X + 1) : ℕ) : ℝ) ≤ (2 : ℝ) * (k : ℝ) * (X : ℝ) := by
        have hXr : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
        have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast; nlinarith
      exact le_trans (by exact_mod_cast hsmall) h1
    have hsp_r : ((∑ e ∈ Finset.Icc X (2 * X), gfn e : ℕ) : ℝ) =
        ((∑ e ∈ GoodG, gfn e : ℕ) : ℝ) +
        ((∑ e ∈ Finset.Icc X (2 * X) with ¬ k ≤ gfn e, gfn e : ℕ) : ℝ) := by
      exact_mod_cast hsp
    linarith
  have hcs : ((∑ e ∈ GoodG, gfn e : ℕ) : ℝ) ^ 2 ≤
      ((GoodG.card : ℕ) : ℝ) * ((82 : ℝ) * (t : ℝ) ^ 2 * (N : ℝ) * (X : ℝ)) := by
    have h1 : ((∑ e ∈ GoodG, gfn e : ℕ) : ℝ) ^ 2 ≤
        ((GoodG.card : ℕ) : ℝ) * ∑ e ∈ GoodG, ((gfn e : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_sum]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq GoodG (fun _ => (1 : ℝ))
        (fun e => ((gfn e : ℕ) : ℝ))
    have h2 : ∑ e ∈ GoodG, ((gfn e : ℕ) : ℝ) ^ 2 ≤
        ((∑ e ∈ Finset.Icc X (2 * X), gfn e ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hg_sum2) (by positivity))
  have hsq : ((2 : ℝ) * (k : ℝ) * (X : ℝ)) ^ 2 ≤
      ((GoodG.card : ℕ) : ℝ) * ((32800 : ℝ) * (k : ℝ) ^ 2 * (N : ℝ) * (X : ℝ)) := by
    have hteq : (82 : ℝ) * (t : ℝ) ^ 2 = (32800 : ℝ) * (k : ℝ) ^ 2 := by
      simp only [t]; push_cast; ring
    rw [hteq] at hcs
    exact le_trans (pow_le_pow_left₀ (by positivity) hlow 2) hcs
  rw [div_le_iff₀ (by positivity)]
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 * (X : ℝ) := by positivity
  nlinarith

private lemma squarefulPart_goodM_mul_pow_four_le {t N y : ℕ} (G : GoodPrimeTuple t)
    (hy : Odd y)
    (hw₂_le : squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ≤ 2 ^ (4 * N))
    (hbi_le : ∀ i : Fin t, y.factorization (G.q i) ≤ N) :
    let M : ℕ := ∏ i : Fin t, G.q i ^ (G.q i - 2)
    let Qsum : ℕ := 1 + ∑ i : Fin t, (G.q i + 1)
    squarefulPart (M * y) ^ 4 ≤ 2 ^ (4 * (M + Qsum * N + 4 * N + 2)) := by
  intro M Qsum
  set H₀ : ℕ := 2 ^ (4 * N)
  set m : ℕ := 4 * (M + Qsum * N + 4 * N + 2)
  have hMpos : 0 < M := Finset.prod_pos fun i _ => Nat.pow_pos (G.q_prime i).pos
  obtain ⟨b', w', hw'p, hw'c, hyw', _⟩ := factor_out_primes G hy.pos
  have hb' : ∀ i, b' i = y.factorization (G.q i) := fun i => by
    rw [hyw', Nat.factorization_mul
      (Finset.prod_pos (fun j _ => Nat.pow_pos (G.q_prime j).pos)).ne' hw'p.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
        (((G.q_prime i).coprime_iff_not_dvd).mp (hw'c i).symm), add_zero]
    have : ∀ r : Finset (Fin t), (∏ j ∈ r, G.q j ^ b' j).factorization (G.q i) =
        if i ∈ r then b' i else 0 := fun r => by
      induction r using Finset.induction_on with
      | empty => simp
      | insert j r hjr ihr =>
        rw [Finset.prod_insert hjr, Nat.factorization_mul (Nat.pow_pos (G.q_prime j).pos).ne'
          (Finset.prod_pos (fun k _ => Nat.pow_pos (G.q_prime k).pos)).ne',
          Finsupp.add_apply, ihr, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp [hjr, Nat.Prime.factorization_self (G.q_prime i)]
        · simp [hij, Nat.factorization_eq_zero_of_not_dvd fun hd => hij
            (G.q_strictMono.injective ((Nat.prime_dvd_prime_iff_eq (G.q_prime i)
              (G.q_prime j)).mp hd))]
    have hu := this Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte] at hu
    exact hu.symm
  have hw'_eq : w' = y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i) := by
    have hp_eq : ∏ i : Fin t, G.q i ^ y.factorization (G.q i) = ∏ i : Fin t, G.q i ^ b' i :=
      Finset.prod_congr rfl (fun i _ => by rw [hb' i])
    rw [hp_eq, hyw', Nat.mul_div_cancel_left _
      (Finset.prod_pos (fun i _ => Nat.pow_pos (G.q_prime i).pos))]
  have hMy_eq : M * y = (M * ∏ i : Fin t, G.q i ^ b' i) * w' := by rw [hyw', mul_assoc]
  have hcop_Mw : (M * ∏ i : Fin t, G.q i ^ b' i).Coprime w' :=
    Nat.Coprime.mul_left
      (Nat.coprime_prod_left_iff.mpr fun i _ => (hw'c i).symm.pow_left _)
      (Nat.coprime_prod_left_iff.mpr fun i _ => (hw'c i).symm.pow_left _)
  have hsf_le : squarefulPart (M * y) ≤ 2 ^ (M + Qsum * N + 4 * N + 2) := by
    rw [hMy_eq, squarefulPart_mul hcop_Mw, hw'_eq]
    have h1 : squarefulPart (M * ∏ i : Fin t, G.q i ^ b' i) ≤ 2 ^ M * 2 ^ (Qsum * N) := by
      refine le_trans (squarefulPart_le_self (Nat.mul_pos hMpos
          (Finset.prod_pos fun i _ => Nat.pow_pos (G.q_prime i).pos)))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le ?_)
      calc ∏ i : Fin t, G.q i ^ b' i
          ≤ ∏ i : Fin t, (2 ^ G.q i) ^ N := Finset.prod_le_prod'
            fun i _ => le_trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
              (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (hb' i ▸ hbi_le i))
        _ = 2 ^ ((∑ i : Fin t, G.q i) * N) := by
          simp only [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
        _ ≤ 2 ^ (Qsum * N) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right N
            (by
              dsimp only [Qsum]
              have hs : ∑ i : Fin t, G.q i ≤ ∑ i : Fin t, (G.q i + 1) :=
                Finset.sum_le_sum fun i _ => Nat.le_succ (G.q i)
              omega))
    calc _ ≤ (2 ^ M * 2 ^ (Qsum * N)) * H₀ := Nat.mul_le_mul h1 hw₂_le
      _ = 2 ^ (M + Qsum * N + 4 * N) := by simp only [H₀, ← pow_add]
      _ ≤ 2 ^ (M + Qsum * N + 4 * N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc squarefulPart (M * y) ^ 4 ≤ (2 ^ (M + Qsum * N + 4 * N + 2)) ^ 4 :=
        Nat.pow_le_pow_left hsf_le 4
    _ = 2 ^ m := by simp only [m, ← pow_mul, mul_comm 4]

private lemma exists_large_scale_N (Cbig Qsum : ℕ) (hQ_le : Qsum + 20 ≤ Cbig) :
    ∃ N : ℕ, 16 * (Cbig + 10) ≤ N ∧ 4 ≤ N ∧
      200000 * (Cbig + 1) * N < 2 ^ N ∧
      (Qsum + 20) * N * 2 ^ (N / 4) < 2 ^ (N / 2) := by
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 16 * (Cbig + 10) := ⟨_, rfl⟩
  have hN4 : 4 ≤ N := by omega
  have h2N_large : 200000 * (Cbig + 1) * N < 2 ^ N := by
    -- N ≥ 160160: 2 ^ (N / 2) > 200000 * (Cbig + 1) and 2 ^ (N / 2) > N!
    have h1 : 200000 * (Cbig + 1) < 2 ^ (N / 2) := by
      have hk : 20 + (Cbig + 1) ≤ N / 2 := by omega
      calc 200000 * (Cbig + 1) < 2 ^ 20 * 2 ^ (Cbig + 1) :=
            Nat.mul_lt_mul_of_le_of_lt (by norm_num) Nat.lt_two_pow_self (by positivity)
        _ = 2 ^ (20 + (Cbig + 1)) := (pow_add 2 20 (Cbig + 1)).symm
        _ ≤ 2 ^ (N / 2) := Nat.pow_le_pow_right (by omega) hk
    have h2 : N < 2 ^ (N - N / 2) := by
      -- For N ≥ 16: N < 2 ^ (N / 2) ≤ 2 ^ (N - N / 2)
      have hn16 : 16 ≤ N := by omega
      have hsub : ∀ r : ℕ, 8 ≤ r → 2 * r + 1 < 2 ^ r := fun r hr => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
        clear hr
        induction d with
        | zero => norm_num
        | succ d ih =>
          calc 2 * (8 + (d + 1)) + 1 ≤ 2 * (2 * (8 + d) + 1) := by omega
            _ < 2 * 2 ^ (8 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
            _ = 2 ^ (8 + (d + 1)) := by ring
      exact lt_of_le_of_lt (show N ≤ 2 * (N / 2) + 1 by omega)
        (lt_of_lt_of_le (hsub (N / 2) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
    calc 200000 * (Cbig + 1) * N < 2 ^ (N / 2) * 2 ^ (N - N / 2) :=
          Nat.mul_lt_mul_of_le_of_lt h1.le h2 (by positivity)
      _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
  have h2N2_large : (Qsum + 20) * N * 2 ^ (N / 4) < 2 ^ (N / 2) := by
    have hk : N / 2 - N / 4 ≥ N / 4 := by omega
    have h1 : (Qsum + 20) * N < 2 ^ (N / 4) := by
      have hsub : ∀ r : ℕ, 16 ≤ r → r ^ 2 < 2 ^ r := fun r hr => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
        clear hr
        induction d with
        | zero => norm_num
        | succ d ih =>
          calc (16 + (d + 1)) ^ 2 ≤ 2 * (16 + d) ^ 2 := by ring_nf; omega
            _ < 2 * 2 ^ (16 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
            _ = 2 ^ (16 + (d + 1)) := by ring
      have hq : (Qsum + 20) * N ≤ (N / 4) ^ 2 := by
        have h1' : 4 * (Qsum + 20) ≤ N / 4 := by omega
        have h2' : N ≤ 4 * (N / 4) + 3 := by omega
        have h3' : 4 * (Qsum + 20) + 4 ≤ N / 4 := by omega
        rw [sq]; nlinarith
      exact lt_of_le_of_lt hq (hsub (N / 4) (by omega))
    calc (Qsum + 20) * N * 2 ^ (N / 4) < 2 ^ (N / 4) * 2 ^ (N / 4) :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (N / 4 + N / 4) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (N / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨N, by omega, hN4, h2N_large, h2N2_large⟩

private lemma scale_inv_lt {Cbig N : ℕ} (hN4 : 4 ≤ N) (hN_eq : 16 * (Cbig + 10) ≤ N) :
    (3 : ℝ) * (Cbig : ℝ) / ((2 ^ N : ℕ) : ℝ) < (1 : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
  set K : ℕ := 2 ^ N
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  -- Need 1500000 * Cbig * N < K = 2 ^ N; check: h2N_large gives 200000*(Cbig+1)*N < 2^N,
  -- strengthen:
  have h8 : 2000000 * (Cbig + 1) * N < K := by
    have h1 : 2000000 * (Cbig + 1) < 2 ^ (N / 2) := by
      have hk : 22 + (Cbig + 1) ≤ N / 2 := by omega
      calc 2000000 * (Cbig + 1) < 2 ^ 22 * 2 ^ (Cbig + 1) :=
            Nat.mul_lt_mul_of_le_of_lt (by norm_num) Nat.lt_two_pow_self (by positivity)
        _ = 2 ^ (22 + (Cbig + 1)) := (pow_add 2 22 (Cbig + 1)).symm
        _ ≤ 2 ^ (N / 2) := Nat.pow_le_pow_right (by omega) hk
    have h2 : N < 2 ^ (N - N / 2) := by
      have hsub : ∀ r : ℕ, 8 ≤ r → 2 * r + 1 < 2 ^ r := fun r hr => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
        clear hr
        induction d with
        | zero => norm_num
        | succ d ih =>
          calc 2 * (8 + (d + 1)) + 1 ≤ 2 * (2 * (8 + d) + 1) := by omega
            _ < 2 * 2 ^ (8 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
            _ = 2 ^ (8 + (d + 1)) := by ring
      exact lt_of_le_of_lt (show N ≤ 2 * (N / 2) + 1 by omega)
        (lt_of_lt_of_le (hsub (N / 2) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
    calc 2000000 * (Cbig + 1) * N < 2 ^ (N / 2) * 2 ^ (N - N / 2) :=
          Nat.mul_lt_mul_of_le_of_lt h1.le h2 (by positivity)
      _ = K := by simp only [K, ← pow_add]; congr 1; omega
  have hr : (2000000 : ℝ) * ((Cbig : ℝ) + 1) * (N : ℝ) < (K : ℝ) := by exact_mod_cast h8
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  nlinarith

private lemma pruning_three_pow_gt {N M m e : ℕ} (hMpos : 0 < M) (hN : 160 ≤ N)
    (hM_le : M ≤ m) (hm_lt_2N2 : 4 * m + 20 < 2 ^ (N / 2)) (h4N : 2 * N + 3 ≤ 2 ^ (N / 2))
    (he2X : e ≤ 2 * 2 ^ (2 ^ N))
    (hSmax_lt : 2 ^ N * m + 2 * 2 ^ N + M + 20 + 1 < 2 ^ (2 ^ N)) :
    let K : ℕ := 2 ^ N
    let Smax : ℕ := K * m + 2 * K + M + 20
    let Z : ℕ := 2 ^ (2 ^ (N / 2))
    (2 * e + Smax + 1) * 2 ^ (K * m) * tau M * Z < 3 ^ (Z / 2) := by
  intro K Smax Z
  set X : ℕ := 2 ^ K
  have _ := hM_le
  have h1 : (2 * e + Smax + 1) * 2 ^ (K * m) * tau M < 2 ^ Smax := by
    have ha : 2 * e + Smax + 1 < 2 ^ (K + 4) := by
      have hSX : Smax + 1 < X := hSmax_lt
      have heX' : e ≤ 2 * X := he2X
      calc 2 * e + Smax + 1 < 16 * X := by omega
        _ = 2 ^ (K + 4) := by simp only [X, pow_add]; ring
    calc (2 * e + Smax + 1) * 2 ^ (K * m) * tau M
        < 2 ^ (K + 4) * 2 ^ (K * m) * 2 ^ M :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by omega)))
            (lt_of_le_of_lt (tau_le_self hMpos) Nat.lt_two_pow_self)
      _ = 2 ^ (K + 4 + K * m + M) := by simp only [← pow_add, add_assoc]
      _ ≤ 2 ^ Smax := Nat.pow_le_pow_right (by omega) (by simp only [Smax]; omega)
  have h2 : Smax + 2 ^ (N / 2) < Z / 2 := by
    have h2p : 2 ^ (N / 2) < 2 ^ (2 ^ (N / 2) - 2) :=
      Nat.pow_lt_pow_right (by omega) (by
        have hsub : ∀ r : ℕ, 8 ≤ r → r + 2 < 2 ^ r := fun r hr => by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
          clear hr
          induction d with
          | zero => norm_num
          | succ d ih =>
            calc 8 + (d + 1) + 2 ≤ 2 * (8 + d + 2) := by omega
              _ < 2 * 2 ^ (8 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
              _ = 2 ^ (8 + (d + 1)) := by ring
        have := hsub (N / 2) (by omega); omega)
    have h4 : 4 * 2 ^ (2 ^ (N / 2) - 2) = Z := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    have hsm_lt : Smax < 2 ^ (2 ^ (N / 2) - 2) := by
      have hsm : Smax < 2 ^ (2 * N) := by
        have hmK : 4 * m + 30 ≤ K := by
          have : 2 * 2 ^ (N / 2) ≤ K := by
            calc 2 * 2 ^ (N / 2) = 2 ^ (N / 2 + 1) := by rw [pow_succ, mul_comm]
              _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hK1 : 1 ≤ K := Nat.one_le_pow N 2 (by omega)
        calc Smax < K * (4 * m + 30) := by simp only [Smax]; nlinarith
          _ ≤ K * K := Nat.mul_le_mul_left K hmK
          _ = 2 ^ (2 * N) := by simp only [K, ← pow_add, two_mul]
      exact lt_trans hsm (Nat.pow_lt_pow_right (by omega) (by omega))
    omega
  calc (2 * e + Smax + 1) * 2 ^ (K * m) * tau M * Z
      < 2 ^ Smax * Z := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
    _ = 2 ^ (Smax + 2 ^ (N / 2)) := by simp only [Z, ← pow_add]
    _ < 2 ^ (Z / 2) := Nat.pow_lt_pow_right (by omega) h2
    _ ≤ 3 ^ (Z / 2) := Nat.pow_le_pow_left (by omega) _

private lemma exists_good_singleton_exponents {k N X₀ Smax : ℕ} (hk : 1 ≤ k) (hN4 : 4 ≤ N)
    (G : GoodPrimeTuple (20 * k))
    (hAmax_le : (∑ i : Fin (20 * k), (G.a i + (G.U i).primeFactors.card)) + 1 + 6 ≤ 2 ^ N)
    (hAmax_S : (∑ i : Fin (20 * k), (G.a i + (G.U i).primeFactors.card)) + 1 + 2 ^ N + 2 <
      Smax + 1)
    (hX_ge_X₀ : X₀ ≤ 2 ^ (2 ^ N))
    (hX₀ : ∀ X S : ℕ, X₀ ≤ X → 100 * S ≤ X →
      (X : ℝ) / 5 ≤
        ((({u ∈ Finset.Ioc (X + S) (2 * X) |
          Squarefree u ∧ u.Coprime (forbProd G)}).card : ℕ) : ℝ)) :
    let X : ℕ := 2 ^ (2 ^ N)
    let M : ℕ := baseOdd G
    ∃ GoodG : Finset ℕ, GoodG ⊆ Finset.Icc X (2 * X) ∧
      (X : ℝ) / ((100000 : ℝ) * (N : ℝ)) ≤ ((GoodG.card : ℕ) : ℝ) ∧
      ∀ e ∈ GoodG, k ≤ ((Finset.range (Smax + 1)).filter (fun s =>
        (shiftCluster e M s).ncard = 1)).card := by
  classical
  intro X M
  have ht : 1 ≤ 20 * k := by omega
  set K : ℕ := 2 ^ N
  set Pforb : ℕ := forbProd G
  set Amax : ℕ := (∑ i : Fin (20 * k), (G.a i + (G.U i).primeFactors.card)) + 1
  have hX4 : 4 ≤ X := le_trans (show 4 ≤ 2 ^ 4 by norm_num)
    (Nat.pow_le_pow_right (by omega)
      (le_trans (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))))
  -- Step 1: Paley-Zygmund lower bound on Gset := {e ∈ Icc X (2*X) | k ≤ Singles(e).card}
  set Soff : ℕ := Amax + K + 5
  have hSoff_small : 100 * Soff ≤ X := by
    have h1 : 100 * Soff ≤ 200 * K := by simp only [Soff]; omega
    have h2 : 200 * K < 2 ^ K := by
      have hsub : ∀ r : ℕ, 16 ≤ r → 200 * r < 2 ^ r := fun r hr => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
        clear hr
        induction d with
        | zero => norm_num
        | succ d ih =>
          calc 200 * (16 + (d + 1)) ≤ 2 * (200 * (16 + d)) := by omega
            _ < 2 * 2 ^ (16 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
            _ = 2 ^ (16 + (d + 1)) := by ring
      have hK16 : 16 ≤ K := le_trans (by norm_num : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact hsub K hK16
    change 200 * K < X at h2; omega
  set Usf := {u ∈ Finset.Ioc (X + Soff) (2 * X) | Squarefree u ∧ u.Coprime Pforb}
  have hUsf_card : (X : ℝ) / 5 ≤ ((Usf.card : ℕ) : ℝ) := hX₀ X Soff hX_ge_X₀ hSoff_small
  set sfn : Fin (20 * k) → ℕ → ℕ := fun j u => G.a j + (G.U j).primeFactors.card +
    u.primeFactors.card
  set efn : Fin (20 * k) → ℕ → ℕ := fun j u => u - sfn j u - 1
  have hu_omega_le : ∀ u ∈ Usf, u.primeFactors.card ≤ K + 1 := fun u hu => by
    have ⟨huI, husf, _⟩ := Finset.mem_filter.mp hu
    have hu2X : u ≤ 2 * X := (Finset.mem_Ioc.mp huI).2
    have h2om : 2 ^ u.primeFactors.card ≤ 2 ^ (K + 1) := by
      rw [← tau_squarefree husf, pow_succ, mul_comm]
      exact le_trans (tau_le_self (by have := (Finset.mem_Ioc.mp huI).1; omega)) hu2X
    by_contra hgt
    have hlt2 : 2 ^ (K + 1) < 2 ^ u.primeFactors.card :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    exact absurd (by rwa [pow_succ, mul_comm] at hlt2 : 2 * X < 2 ^ u.primeFactors.card)
      (by omega)
  have hefn_mem : ∀ j : Fin (20 * k), ∀ u ∈ Usf, efn j u ∈ Finset.Icc X (2 * X) := fun j u hu => by
    have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
    have hom := hu_omega_le u hu
    have haj : G.a j + (G.U j).primeFactors.card < Amax := by
      simp only [Amax]
      exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin (20 * k) =>
        G.a i + (G.U i).primeFactors.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    simp only [efn, sfn, Soff] at huI ⊢
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsfn_lt : ∀ j : Fin (20 * k), ∀ u ∈ Usf, sfn j u < Smax + 1 := fun j u hu => by
    have hom := hu_omega_le u hu
    have haj : G.a j + (G.U j).primeFactors.card < Amax :=
      Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin (20 * k) =>
        G.a i + (G.U i).primeFactors.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    simp only [sfn]; omega
  set gfn : ℕ → ℕ := fun e =>
    ((Finset.univ ×ˢ Usf).filter (fun ju : Fin (20 * k) × ℕ => efn ju.1 ju.2 = e)).card
  have hgfn_le_singles : ∀ e ∈ Finset.Icc X (2 * X),
      gfn e ≤ ({s ∈ Finset.range (Smax + 1) | (shiftCluster e M s).ncard = 1}).card := by
    intro e _
    refine Finset.card_le_card_of_injOn (fun ju : Fin (20 * k) × ℕ => sfn ju.1 ju.2) ?_ ?_
    · intro ju hju
      rw [Finset.mem_coe] at hju
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hju
      have ⟨hu, heeq⟩ := hju
      have ⟨huI, husf, hucop⟩ := Finset.mem_filter.mp hu
      have hom := hu_omega_le ju.2 hu
      have haj : G.a ju.1 + (G.U ju.1).primeFactors.card < Amax :=
        Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin (20 * k) =>
        G.a i + (G.U i).primeFactors.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ju.1))
      have hueq : ju.2 = e + sfn ju.1 ju.2 + 1 := by
        have := (Finset.mem_Ioc.mp huI).1
        simp only [efn, sfn, Soff] at heeq this ⊢; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hsfn_lt ju.1 ju.2 hu),
        designed_shiftCluster_ncard_eq_one ht G e ju.1 husf hucop hueq⟩
    · intro ju₁ h1 ju₂ h2 hseq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at h1 h2
      have h1I := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1.1).1).1
      have h2I := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2.1).1).1
      have hom1 := hu_omega_le ju₁.2 h1.1; have hom2 := hu_omega_le ju₂.2 h2.1
      have ha1 : G.a ju₁.1 + (G.U ju₁.1).primeFactors.card < Amax :=
        Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin (20 * k) =>
        G.a i + (G.U i).primeFactors.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ju₁.1))
      have ha2 : G.a ju₂.1 + (G.U ju₂.1).primeFactors.card < Amax :=
        Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i : Fin (20 * k) =>
        G.a i + (G.U i).primeFactors.card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ju₂.1))
      have hu_eq : ju₁.2 = ju₂.2 := by
        have : ju₁.2 = e + sfn ju₁.1 ju₁.2 + 1 := by
          have := h1.2; simp only [efn, sfn, Soff] at this h1I ⊢; omega
        have : ju₂.2 = e + sfn ju₂.1 ju₂.2 + 1 := by
          have := h2.2; simp only [efn, sfn, Soff] at this h2I ⊢; omega
        dsimp only at hseq; omega
      have hw_eq : G.a ju₁.1 + (G.U ju₁.1).primeFactors.card =
          G.a ju₂.1 + (G.U ju₂.1).primeFactors.card := by
        simp only [sfn, hu_eq] at hseq; omega
      have hj_eq : ju₁.1 = ju₂.1 := by
        have hsm : StrictMono (fun i : Fin (20 * k) => G.a i + (G.U i).primeFactors.card) :=
          fun i₁ i₂ hlt =>
          lt_of_le_of_lt (Finset.single_le_sum
            (f := fun j : Fin (20 * k) => G.a j + (G.U j).primeFactors.card) (fun _ _ =>
              Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hlt⟩))
            (lt_of_lt_of_le (G.a_super i₂) (Nat.le_add_right _ _))
        exact hsm.injective hw_eq
      exact Prod.ext hj_eq hu_eq
  -- First moment: ∑_{e ∈ Icc X (2X)} gfn e = (20 * k) * Usf.card ≥ 4 * k * X
  have hg_sum1 : (4 : ℝ) * (k : ℝ) * (X : ℝ) ≤
      ((∑ e ∈ Finset.Icc X (2 * X), gfn e : ℕ) : ℝ) := by
    have heq : ∑ e ∈ Finset.Icc X (2 * X), gfn e = (20 * k) * Usf.card := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ ×ˢ Usf)
        (t := Finset.Icc X (2 * X)) (g := fun ju : Fin (20 * k) × ℕ => efn ju.1 ju.2)
        (fun ju hju => hefn_mem ju.1 ju.2 (Finset.mem_product.mp hju).2) (fun _ => (1 : ℕ))
      simpa [gfn] using this
    rw [heq, Nat.cast_mul]
    calc (4 : ℝ) * (k : ℝ) * (X : ℝ) = ((20 * k : ℕ) : ℝ) * ((X : ℝ) / 5) := by
          push_cast; ring
      _ ≤ ((20 * k : ℕ) : ℝ) * ((Usf.card : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hUsf_card (by
        positivity)
  -- Second moment: ∑_{e ∈ Icc X (2X)} (gfn e) ^ 2 ≤ 82 * t ^ 2 * N * X
  have hg_sum2 : ((∑ e ∈ Finset.Icc X (2 * X), gfn e ^ 2 : ℕ) : ℝ) ≤
      (82 : ℝ) * ((20 * k : ℕ) : ℝ) ^ 2 * (N : ℝ) * (X : ℝ) :=
    singleton_second_moment_le hN4 G Usf
      (fun u hu => Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1) hu_omega_le
  -- Paley-Zygmund consequence: |{e ∈ Icc X (2X) | k ≤ gfn e}| ≥ X / (100000 * N)
  set GoodG := {e ∈ Finset.Icc X (2 * X) | k ≤ gfn e}
  have hGoodG_card : (X : ℝ) / ((100000 : ℝ) * (N : ℝ)) ≤ ((GoodG.card : ℕ) : ℝ) :=
    paley_zygmund_good_card hk hN4 hX4 gfn hg_sum1 hg_sum2
  refine ⟨GoodG, Finset.filter_subset _ _, hGoodG_card, fun e he => ?_⟩
  have ⟨heI, heg⟩ := Finset.mem_filter.mp he
  exact le_trans heg (hgfn_le_singles e heI)

private lemma nonempty_sdiff_of_four_bad {GoodG Bad1 Bad2 Bad3 Bad4 : Finset ℕ} {X N : ℕ}
    (hX : 0 < X) (hN : 0 < N)
    (hG : (X : ℝ) / ((100000 : ℝ) * (N : ℝ)) ≤ ((GoodG.card : ℕ) : ℝ))
    (h1 : ((Bad1.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)))
    (h2 : ((Bad2.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)))
    (h3 : ((Bad3.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)))
    (h4 : ((Bad4.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ))) :
    (GoodG \ (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4)).Nonempty := by
  classical
  refine Finset.nonempty_iff_ne_empty.mpr fun hempty => ?_
  have hsub := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
  have hu1 := Finset.card_union_le (Bad1 ∪ Bad2 ∪ Bad3) Bad4
  have hu2 := Finset.card_union_le (Bad1 ∪ Bad2) Bad3
  have hu3 := Finset.card_union_le Bad1 Bad2
  have hcard : ((GoodG.card : ℕ) : ℝ) ≤
      ((Bad1.card : ℕ) : ℝ) + ((Bad2.card : ℕ) : ℝ) +
      ((Bad3.card : ℕ) : ℝ) + ((Bad4.card : ℕ) : ℝ) := by
    exact_mod_cast (show GoodG.card ≤ Bad1.card + Bad2.card + Bad3.card + Bad4.card by omega)
  have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (4 : ℝ) * ((X : ℝ) / ((500000 : ℝ) * (N : ℝ))) <
      (X : ℝ) / ((100000 : ℝ) * (N : ℝ)) := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hXr hNr]
  linarith

private lemma markov_bad1_card_lt {N Cbig : ℕ} {C_M : ℝ} (_hN4 : 4 ≤ N) (hCM_le : C_M ≤ (Cbig : ℝ))
    (hK_inv : (3 : ℝ) * (Cbig : ℝ) / ((2 ^ N : ℕ) : ℝ) < (1 : ℝ) / ((500000 : ℝ) * (N : ℝ)))
    (f : ℕ → ℕ)
    (hmom1 : ((∑ e ∈ Finset.Icc (2 ^ (2 ^ N)) (2 * 2 ^ (2 ^ N)), f e : ℕ) : ℝ) ≤
      C_M * ((2 ^ (2 ^ N) : ℕ) : ℝ)) :
    ((({e ∈ Finset.Icc (2 ^ (2 ^ N)) (2 * 2 ^ (2 ^ N)) | 2 ^ N < f e}).card : ℕ) : ℝ) <
      ((2 ^ (2 ^ N) : ℕ) : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
  set K : ℕ := 2 ^ N
  set X : ℕ := 2 ^ K
  set Bad1 := {e ∈ Finset.Icc X (2 * X) | K < f e}
  have hXr_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have h1 : ((Bad1.card : ℕ) : ℝ) * (K : ℝ) ≤ C_M * (X : ℝ) := by
    have hnat : Bad1.card * K ≤ ∑ e ∈ Finset.Icc X (2 * X), f e :=
      le_trans (by
        have hc := Finset.card_nsmul_le_sum Bad1 f K (fun e he => (Finset.mem_filter.mp he).2.le)
        simpa only [smul_eq_mul] using hc)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _))
    exact le_trans (by exact_mod_cast hnat) hmom1
  have h2 : ((Bad1.card : ℕ) : ℝ) ≤ (3 : ℝ) * (Cbig : ℝ) / (K : ℝ) * (X : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hKr_pos]
    have hC3 : C_M ≤ (3 : ℝ) * (Cbig : ℝ) := by
      have : (0 : ℝ) ≤ (Cbig : ℝ) := Nat.cast_nonneg Cbig; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hC3 hXr_pos.le)
  have h3 := mul_lt_mul_of_pos_right hK_inv hXr_pos
  rw [one_div_mul_eq_div] at h3
  exact lt_of_le_of_lt h2 h3

private lemma tail_bad2_card_lt {N Cbig c2 : ℕ} {C_M : ℝ} (_hN4 : 4 ≤ N) (hCM_le : C_M ≤ (Cbig : ℝ))
    (hK_inv : (3 : ℝ) * (Cbig : ℝ) / ((2 ^ N : ℕ) : ℝ) < (1 : ℝ) / ((500000 : ℝ) * (N : ℝ)))
    (htails : (c2 : ℝ) ≤ C_M * ((2 ^ (2 ^ N) : ℕ) : ℝ) *
      ((((2 ^ (4 * N) : ℕ) : ℝ) ^ ((1 : ℝ) / 4))⁻¹ + ((2 : ℝ) ^ N)⁻¹ + ((2 : ℝ) ^ N)⁻¹)) :
    (c2 : ℝ) < ((2 ^ (2 ^ N) : ℕ) : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
  set K : ℕ := 2 ^ N
  set X : ℕ := 2 ^ K
  have hXr_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hH14 : (((2 ^ (4 * N) : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) = (K : ℝ) := by
    have hc : ((2 ^ (4 * N) : ℕ) : ℝ) = (2 : ℝ) ^ (((4 * N : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]; simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hc, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((4 * N : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((N : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    simp only [K, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_inv : ((((2 ^ (4 * N) : ℕ) : ℝ) ^ ((1 : ℝ) / 4)))⁻¹ +
      ((2 : ℝ) ^ N)⁻¹ + ((2 : ℝ) ^ N)⁻¹ = (3 : ℝ) / (K : ℝ) := by
    rw [hH14]; simp only [K, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [hsum_inv] at htails
  have h2 : (c2 : ℝ) ≤ (3 : ℝ) * (Cbig : ℝ) / (K : ℝ) * (X : ℝ) :=
    le_trans htails (by
      calc C_M * (X : ℝ) * ((3 : ℝ) / (K : ℝ))
          = C_M * ((3 : ℝ) * (X : ℝ) / (K : ℝ)) := by ring
        _ ≤ (Cbig : ℝ) * ((3 : ℝ) * (X : ℝ) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hCM_le (by positivity)
        _ = (3 : ℝ) * (Cbig : ℝ) / (K : ℝ) * (X : ℝ) := by ring)
  have h3 := mul_lt_mul_of_pos_right hK_inv hXr_pos
  rw [one_div_mul_eq_div] at h3
  exact lt_of_le_of_lt h2 h3

/-- **Strengthened affirmative answer to MathOverflow 467751.** For every nonnegative integer `k`,
there exist infinitely many positive integers `c` such that `n = c * (Nat.divisors n).card` has
exact solution count `k` (so every nonnegative integer occurs infinitely often in OEIS A051521,
and OEIS A051522 is total on `ℕ`). -/
theorem infinite_solutions_ncard_eq (k : ℕ) :
    {c : ℕ | 0 < c ∧ (solutions c).ncard = k}.Infinite := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · exact infinite_solutions_ncard_zero
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set t : ℕ := 20 * k
  have ht : 1 ≤ t := by omega
  obtain ⟨G⟩ := exists_goodPrimeTuple t ht
  set M : ℕ := baseOdd G
  have hM : Odd M := baseOdd_odd G
  have hMpos : 0 < M := hM.pos
  set Pforb : ℕ := forbProd G
  set Amax : ℕ := (∑ i : Fin t, (G.a i + (G.U i).primeFactors.card)) + 1
  set Qsum : ℕ := 1 + ∑ i : Fin t, (G.q i + 1)
  obtain ⟨X₀, hX₀⟩ := card_squarefree_coprime_forbProd_ge ht G
  obtain ⟨C_M, hCM1, hCM⟩ := solutions_first_moment_and_tails G
  refine Set.infinite_iff_exists_gt.mpr fun Ctop => ?_
  -- Choose doubly exponential scale parameter N large enough that all asymptotic inequalities hold!
  obtain ⟨Cbig, hCbig⟩ : ∃ Cbig : ℕ,
      Cbig = Nat.ceil C_M + X₀ + Ctop + M + Amax + Qsum + t + 10000 := ⟨_, rfl⟩
  obtain ⟨N, hN_eq, hN4, h2N_large, h2N2_large⟩ :=
    exists_large_scale_N Cbig Qsum (by omega)
  set K : ℕ := 2 ^ N
  set X : ℕ := 2 ^ K
  set H₀ : ℕ := 2 ^ (4 * N)
  set m : ℕ := 4 * (M + Qsum * N + 4 * N + 2)
  set Smax : ℕ := K * m + 2 * K + M + 20
  set Z : ℕ := 2 ^ (2 ^ (N / 2))
  have hm1 : 1 ≤ m := by omega
  have hX_ge_X₀ : X₀ ≤ X :=
    le_trans (show X₀ ≤ K from le_trans (by omega : X₀ ≤
    N) Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
  have hX4 : 4 ≤ X := le_trans (show 4 ≤ K from le_trans (by norm_num : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by omega) (by omega))) Nat.lt_two_pow_self.le
  have hK_ge_N : (Qsum + 20) * N < 2 ^ (N / 2) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) h2N2_large
  have hm_lt_2N2 : 4 * m + 20 < 2 ^ (N / 2) := by
    have hm_le : 4 * m + 20 ≤ 20 * ((Qsum + 20) * N) := by
      have hMN : M ≤ N := by omega
      have hN1 : 1 ≤ N := by omega
      dsimp only [m]; nlinarith
    have h20 : 20 ≤ 2 ^ (N / 4) := le_trans (by norm_num : 20 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt_of_le_of_lt hm_le (lt_of_le_of_lt
      (by rw [mul_comm 20]; exact Nat.mul_le_mul_left _ h20) h2N2_large)
  have hZ_gt_shift : K * m + Smax + 10 * K < Z := by
    -- K * m + Smax + 10 * K ≤ 2 ^ (2 * N) < 2 ^ (2 ^ (N / 2)) = Z (since 2 * N < 2 ^ (N / 2))!
    have h1 : K * m + Smax + 10 * K ≤ 2 ^ (2 * N) := by
      have hmK : 4 * m + 30 ≤ K := le_trans (by omega : 4 * m + 30 ≤ 2 ^ (N / 2) + 10)
        (by
          have : 2 ^ (N / 2) * 2 ≤ 2 ^ N := by
            calc 2 ^ (N / 2) * 2 = 2 ^ (N / 2 + 1) := by rw [pow_succ]
              _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
          have : 10 < 2 ^ (N / 2) := by omega
          omega)
      calc K * m + Smax + 10 * K ≤ K * (4 * m + 30) := by simp only [Smax]; nlinarith
        _ ≤ K * K := Nat.mul_le_mul_left K hmK
        _ = 2 ^ (2 * N) := by simp only [K, ← pow_add, two_mul]
    have h2 : 2 * N < 2 ^ (N / 2) := by nlinarith
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) h2)
  -- Step 1: Paley-Zygmund lower bound on exponents e ∈ Icc X (2 * X) with ≥ k singletons
  obtain ⟨GoodG, hGoodG_sub, hGoodG_card, hGoodG_singles⟩ :=
    exists_good_singleton_exponents (Smax := Smax) hk hN4 G
      (show Amax + 6 ≤ K from le_trans (by omega : Amax + 6 ≤ N) Nat.lt_two_pow_self.le)
      (show Amax + K + 2 < Smax + 1 by
        have hAK : Amax + 2 < K := lt_of_le_of_lt (by omega : Amax + 2 ≤ N) Nat.lt_two_pow_self
        have hS1 : K + K ≤ Smax := by simp only [Smax]; omega
        omega)
      hX_ge_X₀ hX₀
  -- Step 2: Bound the four bad sets Bad1, Bad2, Bad3, Bad4, each strictly < X / (500000 * N)!
  set Iex := Finset.Icc X (2 * X)
  have ⟨hmom1, htails⟩ := hCM X N H₀ N hX4 (Nat.pow_pos (by omega))
  set Bad1 := {e ∈ Iex | K < (solutions (2 ^ e * M)).ncard}
  set Bad2 := {e ∈ Iex |
    ∃ s y : ℕ, Odd y ∧ 2 ^ s * y = (e + s + 1) * tau (M * y) ∧
      (H₀ < squarefulPart (y / ∏ i : Fin t, G.q i ^ y.factorization (G.q i)) ∨
        (∃ i : Fin t, N < y.factorization (G.q i)) ∨
        N < s - (tau (M * y)).factorization 2)}
  set Bad3 := {e ∈ Iex |
    ∃ u ∈ Finset.Icc (e - K * m) (e + Smax + 1),
      ∃ z : ℕ, z.Prime ∧ Z ≤ z ∧ z ^ 2 ∣ u}
  set Bad4 := {e ∈ Iex \ Bad2 |
    ∃ s y : ℕ, Odd y ∧ 2 ^ s * y = (e + s + 1) * tau (M * y) ∧
      ∀ z : ℕ, z.Prime → Z ≤ z → ¬ z ∣ e + s + 1}
  have hCM_le : C_M ≤ (Cbig : ℝ) := le_trans (Nat.le_ceil C_M)
    (by exact_mod_cast (show Nat.ceil C_M ≤ Cbig by omega))
  have hK_inv : (3 : ℝ) * (Cbig : ℝ) / (K : ℝ) < (1 : ℝ) / ((500000 : ℝ) * (N : ℝ)) :=
    scale_inv_lt hN4 hN_eq
  have hBad1 : ((Bad1.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)) :=
    markov_bad1_card_lt hN4 hCM_le hK_inv (fun e => (solutions (2 ^ e * M)).ncard) hmom1
  have hBad2 : ((Bad2.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)) :=
    tail_bad2_card_lt hN4 hCM_le hK_inv htails
  have h4M_lt_K : 4000000 * N + 1 < 2 ^ N := by
    have h1 : 4000000 * N + 1 ≤ 200000 * (Cbig + 1) * N := by
      calc 4000000 * N + 1 ≤ 4200000 * N := by omega
        _ = 200000 * 21 * N := by ring
        _ ≤ 200000 * (Cbig + 1) * N :=
          Nat.mul_le_mul_right N (Nat.mul_le_mul_left 200000 (by omega))
    exact lt_of_le_of_lt h1 h2N_large
  have hSmax_3m : Smax ≤ 2 ^ N * (3 * m + 25) := by
    have hK1 : 1 ≤ K := Nat.one_le_pow N 2 (by omega)
    have hMm : M + 20 ≤ K * (2 * m + 23) :=
      le_trans (show M + 20 ≤ 1 * (2 * m + 23) by omega) (Nat.mul_le_mul_right _ hK1)
    calc Smax = K * (m + 2) + (M + 20) := by simp only [Smax]; ring
      _ ≤ K * (m + 2) + K * (2 * m + 23) := Nat.add_le_add_left hMm _
      _ = K * (3 * m + 25) := by ring
  have hBad3 : ((Bad3.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)) :=
    squareful_shift_bad_card_lt hN4 hSmax_3m hm_lt_2N2 (by omega) h4M_lt_K hZ_gt_shift
  have h2N2_raw : ((∑ i : Fin t, (G.q i + 1)) + 20) * N * 2 ^ (N / 4) < 2 ^ (N / 2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N
      (by simp only [Qsum]; omega))) h2N2_large
  have hBad4 : ((Bad4.card : ℕ) : ℝ) < (X : ℝ) / ((500000 : ℝ) * (N : ℝ)) := by
    refine smooth_shift_bad_card_lt G (by omega) (by omega) h2N2_raw (lt_of_le_of_lt ?_ hZ_gt_shift)
    have hq_le : (∑ i : Fin t, (G.q i + 1)) * N ≤ Qsum * N :=
      Nat.mul_le_mul_right N (by simp only [Qsum]; omega)
    have hm0_le : 4 * (M + (∑ i : Fin t, (G.q i + 1)) * N + 4 * N + 2) ≤ m := by
      simp only [m]; omega
    set m0 := 4 * (M + (∑ i : Fin t, (G.q i + 1)) * N + 4 * N + 2)
    have hkm0 : K * m0 ≤ K * m := Nat.mul_le_mul_left K hm0_le
    have hS : K * m0 + 2 * K + M + 20 ≤ Smax := by simp only [Smax]; omega
    change K * m0 + (K * m0 + 2 * K + M + 20) + 10 * K ≤ K * m + Smax + 10 * K; omega
  -- Step 3: Pick e ∈ GoodG \ (Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4) and apply exists_pruned_solutions_ncard!
  set AllBad := Bad1 ∪ Bad2 ∪ Bad3 ∪ Bad4
  have hGood_nonempty : (GoodG \ AllBad).Nonempty :=
    nonempty_sdiff_of_four_bad (Nat.pow_pos (by omega)) (by omega)
      hGoodG_card hBad1 hBad2 hBad3 hBad4
  obtain ⟨e, he_mem⟩ := hGood_nonempty
  have ⟨heG, heNB⟩ := Finset.mem_sdiff.mp he_mem
  have heI : e ∈ Iex := hGoodG_sub heG
  have ⟨heX, he2X⟩ := Finset.mem_Icc.mp heI
  have hnb1 : e ∉ Bad1 := fun h => heNB (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h)))
  have hnb2 : e ∉ Bad2 := fun h => heNB (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ h)))
  have hnb3 : e ∉ Bad3 := fun h => heNB (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnb4 : e ∉ Bad4 := fun h => heNB (Finset.mem_union_right _ h)
  have hZ_lt_X : Z < X := Nat.pow_lt_pow_right (by omega)
    (Nat.pow_lt_pow_right (by omega) (show N / 2 < N by omega))
  -- Verify all hypotheses of exists_pruned_solutions_ncard!
  obtain ⟨c, hc_ge, hc_ncard⟩ := exists_pruned_solutions_ncard
    (M := M) (e := e) (m := m) (Z := Z) (R₀ := K) (Smax := Smax) (k := k)
    hM hm1
    (by by_contra h; exact hnb1 (Finset.mem_filter.mpr ⟨heI, by omega⟩))
    (by omega)
    (by
      -- 2 * ((2 * e + Smax + 1) * 2 ^ (K * m) * tau M) < 2 ^ Smax
      have h1 : 2 * e + Smax + 1 < 2 ^ (K + 4) := by
        calc 2 * e + Smax + 1 < 16 * X := by omega
          _ = 2 ^ (K + 4) := by simp only [X, pow_add]; ring
      have h2 : tau M < 2 ^ M := lt_of_le_of_lt (tau_le_self hMpos) Nat.lt_two_pow_self
      calc 2 * ((2 * e + Smax + 1) * 2 ^ (K * m) * tau M)
          < 2 ^ 1 * (2 ^ (K + 4) * 2 ^ (K * m) * 2 ^ M) := by
            rw [pow_one]
            exact Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right h1
                (Nat.pow_pos (by omega))) h2) (by omega)
        _ = 2 ^ (1 + (K + 4) + K * m + M) := by simp only [← pow_add, add_assoc]
        _ ≤ 2 ^ Smax := Nat.pow_le_pow_right (by omega) (by simp only [Smax]; omega))
    (Nat.pow_le_pow_right (by omega) (by omega))
    (by
      have : 2 * (M + 1) < 10 * K := by have : N < K := Nat.lt_two_pow_self; omega
      omega)
    (by omega)
    (pruning_three_pow_gt hMpos (by omega) (by omega) hm_lt_2N2 (by omega) he2X
      (lt_trans (show Smax + 1 < Z by omega) hZ_lt_X))
    (fun s y hy hsy => squarefulPart_goodM_mul_pow_four_le G hy
      (by by_contra h; exact hnb2 (Finset.mem_filter.mpr ⟨heI, s, y, hy, hsy, Or.inl (by omega)⟩))
      (fun i => by by_contra h; exact hnb2 (Finset.mem_filter.mpr ⟨heI, s, y, hy, hsy,
        Or.inr (Or.inl ⟨i, by omega⟩)⟩)))
    (fun s y hy hsy => by
      by_contra hno
      exact hnb4 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heI, hnb2⟩,
        s, y, hy, hsy, fun z hzp hzZ hzd => hno ⟨z, hzp, hzZ, hzd⟩⟩))
    (fun u hu z hzp hzZ hsq => hnb3 (Finset.mem_filter.mpr ⟨heI, u, hu, z, hzp, hzZ, hsq⟩))
    (hGoodG_singles e heG)
  have hc_gt : Ctop < c := by
    have : Ctop < e - K * m := by
      have : K * m < Z := by omega
      have : Ctop + Z < X := by
        have : Ctop < K := lt_of_le_of_lt (by omega : Ctop ≤ N) Nat.lt_two_pow_self
        have h2 : 2 * Z ≤ X := by
          calc 2 * 2 ^ (2 ^ (N / 2)) = 2 ^ (2 ^ (N / 2) + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by
                have : 2 ^ (N / 2) + 1 ≤ 2 * 2 ^ (N / 2) := by
                  have : 1 ≤ 2 ^ (N / 2) := Nat.one_le_two_pow; omega
                have : 2 * 2 ^ (N / 2) ≤ K := by
                  calc 2 * 2 ^ (N / 2) = 2 ^ (N / 2 + 1) := by rw [pow_succ, mul_comm]
                    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
                omega)
        omega
      omega
    exact lt_of_lt_of_le (lt_trans this Nat.lt_two_pow_self) hc_ge
  exact ⟨c, ⟨by omega, hc_ncard⟩, hc_gt⟩

/-- **Affirmative resolution of MathOverflow 467751 (Lingling Tong, 2024).** Every nonnegative
integer `k` appears in OEIS A051521: there exists a positive integer `c` such that the equation
`n = c * (Nat.divisors n).card` has exact positive-integer solution count `k`. -/
theorem mathoverflow_467751 : ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ (solutions c).ncard = k := fun k =>
  let ⟨c, hc⟩ := (infinite_solutions_ncard_eq k).nonempty
  ⟨c, hc⟩

set_option linter.hashCommand false in
/--
info: 'Mathoverflow467751.finite_solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finite_solutions

set_option linter.hashCommand false in
/--
info: 'Mathoverflow467751.two_pow_lt_squarefulPart_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_pow_lt_squarefulPart_pow_four

set_option linter.hashCommand false in
/--
info: 'Mathoverflow467751.infinite_solutions_ncard_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms infinite_solutions_ncard_eq

set_option linter.hashCommand false in
/--
info: 'Mathoverflow467751.mathoverflow_467751' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mathoverflow_467751

end Mathoverflow467751

end
