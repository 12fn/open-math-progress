import D115
namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

theorem density_small (hn : 53 ≤ n) (hu : n < 2^25) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  let T := Icc (max 53 (n/4+1)) (min n 8389969)
  have ht : n ≤ 40800*(order n+2)^4 := by
    rcases lt_or_ge n 40800 with h|h
    · exact h.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    · have hh : 8 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
      exact le_trans (by omega : n ≤ 40800*10^4)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hs : T ⊆ high n := by
    intro t h
    have he := mem_Icc.mp h
    have ha := through_pow23 (by omega : 53 ≤ t) (by omega)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ha,
      ht.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card hs))
  rw [show T.card = min n 8389969+1-max 53 (n/4+1) from Nat.card_Icc ..]
  rcases le_or_gt n 8389969 with h|h
  · apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
    omega
  · have hh : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : 25 ≤ order n+2) 2)))
    omega

theorem global_density (hn : 53 ≤ n) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  rcases lt_or_ge n (2^25) with h|h
  · exact density_small hn h
  · exact density_large h

theorem in_quarter (hn : 53 ≤ n) :
    ∃ t, n/4 < t ∧ t ≤ n ∧ 1 < a t ∧ n ≤ 40800*(order n+2)^4*a t := by
  have h : 0 < (high n).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) (global_density hn))
  obtain ⟨t,ht⟩ := card_pos.mp h
  exact ⟨t,(mem_Ioc.mp (mem_filter.mp ht).1).1,(mem_Ioc.mp (mem_filter.mp ht).1).2,
    (mem_filter.mp ht).2⟩

end A239428.Frequent
