import TmFixed
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_fixed_k_count (k B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, n=3^k*M → ¬3 ∣ M → M.divisors.card≤B → a n≠1 := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp (fixed_exponent_bounded_divisors k B)
  filter_upwards [eventually_ge_atTop (3^k*C)] with n hn M he h3 hm
  rw [he] at hn ⊢
  exact hC _ ((Nat.mul_le_mul_left_iff (by positivity : 0<3^k)).mp hn) h3 hm

theorem bounded_divisors (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.divisors.card≤B → a n≠1 := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ k∈Finset.range B, ∀ M : ℕ, n=3^k*M → ¬3 ∣ M →
      M.divisors.card≤B → a n≠1 := (eventually_all_finset _).mpr fun k _ => tm_fixed_k_count k B
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with n hn hn0 hd
  obtain ⟨k,M,h3,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' 3 (by decide)
  have h1 := (Finset.card_le_card (Nat.divisors_subset_of_dvd hn0.ne'
    (show 3^k ∣ n by rw [he];exact dvd_mul_right _ _))).trans hd
  rw [Nat.divisors_prime_pow Nat.prime_three,card_map,card_range] at h1
  have h2 := (Finset.card_le_card (Nat.divisors_subset_of_dvd hn0.ne'
    (show M ∣ n by rw [he];exact dvd_mul_left _ _))).trans hd
  exact hn k (mem_range.mpr h1) M he h3 h2

lemma tm_factors_card {n : ℕ} (hn : 0<n) : n.divisors.card≤2^n.primeFactorsList.length := by
  rw [Nat.card_divisors hn.ne',← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
    ←Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod' fun i _ => Nat.lt_two_pow_self

theorem bounded_prime_factors (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.primeFactorsList.length≤B → a n≠1 := by
  filter_upwards [bounded_divisors (2^B),eventually_gt_atTop (0:ℕ)] with n hn h0 h
  exact hn ((tm_factors_card h0).trans (Nat.pow_le_pow_right (by decide) h))
