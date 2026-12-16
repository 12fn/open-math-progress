import Sample
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid
def mark (n H i : ℕ) :=
  ∑ p ∈ mid H, if (p:ℤ) ∣ shift n (i+1) then price (L H) p else 0

lemma mark_pos (n H i : ℕ) : 0 ≤ mark n H i := by
  exact sum_nonneg fun p hp => ite_nonneg (mid_pos hp) le_rfl

lemma mark_total {H : ℕ} (ht : 100000 ≤ H) (n a : ℕ) :
    (∑ i ∈ track n H (bound H) a, mark n H i) ≤
      (239/20)*(track n H (bound H) a).card := by
  let M := Grid.measure n H (bound H)
  let A := (1+allowance H)*M*4
  have hm : 0 < M := measure_pos ht n _
  have ha : 0 < A := by have := allowance_pos H; unfold A; positivity
  unfold mark
  rw [sum_comm]
  apply le_trans (b := A * ∑ p ∈ mid H, price (L H) p / p)
  · rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (incidence ht hp n a) (mid_pos hp)).trans
    exact le_of_eq (by unfold A M;ring)
  have hB := mul_le_mul_of_nonneg_left (mid_bound ht) ha.le
  have hs : 599/600 * M ≤ (track n H (bound H) a).card := (sample ht n a).2
  unfold A at *
  unfold allowance at *
  split_ifs at * <;> linarith

lemma many {H : ℕ} (ht : 100000 ≤ H) (n a : ℕ) :
    2 ≤ ((track n H (bound H) a).filter fun i => mark n H i < 12).card := by
  let s := track n H (bound H) a
  let f := fun i => mark n H i < 12
  let bad := s.filter fun i => ¬f i
  have hi : 12*(bad.card:ℝ) ≤ (239/20)*s.card := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    apply le_trans _ (mark_total ht n a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬f i) s)
      (fun _ _ _ => mark_pos ..))
    exact sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  have h1 : (512:ℝ) ≤ s.card := by exact_mod_cast (sample ht n a).1
  have h2 : ((s.filter f).card:ℝ) + bad.card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not f
  have h3 : (2:ℝ) ≤ (s.filter f).card := by linarith
  exact_mod_cast h3

end
end A270706.Interval
