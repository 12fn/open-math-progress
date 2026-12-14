import Edges2
namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge
open Real (log)

def discriminant (t : ℕ) := 2*t*(2*t-1)*(2*t-2)

theorem discr_pos {t : ℕ} (ht : 2 ≤ t) : 0 < discriminant t := by
  unfold discriminant
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem twice_root {p : ℕ} (hp : p.Prime) (hl : 2 < p) (b : Bool) :
    2 * rootAt p b ≡ (if b then 1 else 0) [MOD p] := by
  cases b
  · exact Nat.ModEq.refl 0
  · have := hp.eq_two_or_odd
    change 2*((p+1)/2) % p = 1 % p
    rw [show 2*((p+1)/2) = 1+p by omega,Nat.add_mod_right]

theorem omitted_subset {K Y t : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t) :
    primes K Y \ pairPrimes K Y t ⊆ (discriminant t).primeFactors := by
  intro p h
  obtain ⟨hp,he⟩ := mem_sdiff.mp h
  obtain ⟨hp',hl,_⟩ := prime_info.mp hp
  refine mem_primeFactors.mpr ⟨hp',?_,(discr_pos ht).ne'⟩
  simp only [pairPrimes,mem_filter,hp,true_and] at he
  push Not at he
  obtain ⟨b,c,he⟩ := he
  have he' : t ≡ rootAt p b + rootAt p c [MOD p] := he
  have hh := he'.mul_left 2
  rw [mul_add] at hh
  have hh' := hh.trans ((twice_root hp' (by omega) b).add (twice_root hp' (by omega) c))
  have hd := (Nat.modEq_iff_dvd' (by split_ifs <;> omega :
    (if b then 1 else 0)+(if c then 1 else 0) ≤ 2*t)).mp hh'.symm
  unfold discriminant
  cases b <;> cases c <;> norm_num at hd
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_right hd _

theorem primes_card_log {u : ℕ} (hu : 0 < u) : u.primeFactors.card ≤ Nat.log 2 u := by
  apply Nat.le_log_of_pow_le (by decide)
  have hh : (∏ _ ∈ u.primeFactors, 2) ≤ ∏ p ∈ u.primeFactors, p :=
    prod_le_prod' fun p h => (mem_primeFactors.mp h).1.two_le
  rw [prod_const] at hh
  exact hh.trans (Nat.le_of_dvd hu (prod_primeFactors_dvd _))

theorem drop_half {K Y t : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t)
    (hl : 8 * Nat.log 2 (discriminant t) ≤ K) :
    1/2 ≤ dropFactor K Y (pairPrimes K Y t) := by
  let D := primes K Y \ pairPrimes K Y t
  have hc : D.card ≤ Nat.log 2 (discriminant t) :=
    (card_le_card (omitted_subset hk ht)).trans (primes_card_log (discr_pos ht))
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast (show 8 * D.card ≤ K by omega)
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
    calc
      _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_left (by norm_num) hK
          (by exact_mod_cast (prime_info.mp (mem_sdiff.mp hp).1).2.1.le)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
        linarith
  have hp : ∀ p ∈ D, p.Prime := fun _ h => (prime_info.mp (mem_sdiff.mp h).1).1
  have he := euler_drop hp
  rw [prod_pow] at he
  have hf : 0 < ∏ p ∈ D, euler p := prod_pos fun p h => euler_pos (hp p h)
  change 1/2 ≤ ∏ p ∈ D, euler p
  nlinarith

theorem uniform_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3)
    (hl : 8 * Nat.log 2 (discriminant (n+2)) ≤ K) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (factor K * log Y ^ 2) ≤ 32*(n+3) := by
  have hu := pointwise_edges hk hy ht
  have hd := drop_half (Y := Y) hk (by omega : 2 ≤ n+2) hl
  have hf := factor_pos K
  by_cases h : 0 ≤ (like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)
  · linarith only [hu,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd
      (show 0 ≤ factor K * log Y ^ 2 by positivity)) h]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by positivity)
end A239428.Sift
