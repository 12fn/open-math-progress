import D29
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

structure Block (A : Finset ℕ) (N K L Y k q : ℕ) (c : ℝ) (R : ℕ → Finset ℕ)
    : Prop extends Setup A N K Y where
  hl : K ≤ L
  hly : L ≤ Y
  hq : 0 < q
  he : tax q ≤ 1/8
  hv : q ≤ Y
  hr : ∀ p ∈ primes K Y, Avoid A R p
  hc : c*N ≤ A.card*log Y^2
  hL : 8192*(k:ℝ) ≤ L*(c*factor K)
  hk' : 0 < k

theorem average (s : Block A N K L Y k q c R) (a x : ℕ) :
    (∑ y ∈ bucket A q a, cost R q L Y (x+y)) * (q*(factor K*log Y^2)) ≤ 512*(N:ℝ)/L := by
  unfold cost
  rw [sum_comm,sum_mul]
  have hL := s.hk.trans s.hl
  calc
    _ ≤ ∑ p ∈ primes L Y \ q.primeFactors, 512*(N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hd⟩ := mem_sdiff.mp hp
      obtain ⟨hp',hl,hy⟩ := prime_info.mp hp
      have ht : p ∈ primes K Y := prime_info.mpr ⟨hp',s.hl.trans_lt hl,hy⟩
      have hu : ¬ p ∣ q := fun h => hd (Nat.mem_primeFactors.mpr ⟨hp',h,s.hq.ne'⟩)
      have h := class_collisions s.toSetup s.hq s.he s.hv ht hu (s.hr p ht) a x
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine le_trans (b := (128*(N:ℝ)/p)*(4/(p:ℝ))) ?_ ?_
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      · exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div (512*(N:ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)).trans
        (inverse_square (by omega) s.hly)

theorem few_excess (s : Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ fat A k q) (x : ℕ) :
    ∑ y ∈ bucket A q a, cost R q L Y (x+y) ≤ ((bucket A q a).card:ℝ)/8 := by
  have hf := factor_pos K
  have hq := s.hq
  have hl := s.hk.trans s.hl
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₁ : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by have := s.hly;omega))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < q*(factor K*log Y^2) by positivity)
  apply (average s a x).trans
  rw [div_le_iff₀ h₀]
  have he : (A.card:ℝ) ≤ 2*k*q*(bucket A q a).card := by
    exact_mod_cast (mem_filter.mp ha).2
  have h := s.hc.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hk := s.hk'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
  linarith only [mul_le_mul_of_nonneg_right s.hL (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right h (mul_nonneg h₀.le hf.le)]

end A239428.Classes
