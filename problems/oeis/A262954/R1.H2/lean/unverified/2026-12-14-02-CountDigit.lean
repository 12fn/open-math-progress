import Slices
namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem bin_total (Y Z H : ℕ) : binary Y Z H = total 7 1 Y Z H := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [total,series_eq hx]
  simp [binary,fourth]

theorem bin_bound (Y Z H K : ℕ) :
    (∑ i ∈ range K, (hits 1 Y Z H i).card) ≤ Y*(Z+H) := by
  unfold hits
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq (by simp [Box,Choice])

theorem bin_correct (he : checksum K (binary Y Z H) = Y*(Z+H)) (n : ℕ) :
    coeff (binary Y Z H) n = (hits 1 Y Z H n).card := by
  obtain ⟨R,hR,hA⟩ := encoded 7 (4*K+n+1) 1 Y Z H
  rw [← bin_total] at hA
  apply total_digits hA _ n (by omega)
  have ht := (bin_bound Y Z H R).trans (he.ge.trans (checksum_bound K (binary Y Z H)))
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _))

theorem join6_low (h : coeff A n < 2) : (join6 A).testBit (7*n) = false := by
  have hz (j : ℕ) (hj : 0<j) (hh : j<7) : A.testBit (j+7*n) = false := by
    rw [← coeff_bit hh]
    exact Nat.testBit_eq_false_of_lt (h.trans_le (by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj))
  simp only [join6,Nat.testBit_or,Nat.testBit_shiftRight,← add_assoc]
  norm_num [hz]

theorem empty_low (h : coeff A n = 0) :
    (A ||| join6 A).testBit (7*n) = false := by
  have hh := coeff_bit (by decide : 0<7) A n
  rw [zero_add,h] at hh
  rw [Nat.testBit_or,join6_low (by omega),← hh];simp

def flag (A i : ℕ) := if (A ||| join6 A).testBit (7*i) then 1 else (0:ℕ)

theorem flag_le (A i : ℕ) : flag A i ≤ 1 := by unfold flag;split <;> omega

theorem flag_hit (he : checksum K (binary Y Z H) = Y*(Z+H))
    (hf : flag (binary Y Z H) i = 1) : 0<(hits 1 Y Z H i).card := by
  by_contra! hl
  have hh := bin_correct he i
  simp [flag,empty_low (show coeff (binary Y Z H) i=0 by omega)] at hf

theorem single_bit (j i U : ℕ) (hj : j<7) :
    (unitSum 7 U).testBit (j+7*i) = (decide (i<U) && decide (j<1)) := by
  simpa only [pow_one,show 2-1=1 by rfl,one_mul] using
    region (by decide : 0<7) hj (by decide : 1≤7) U i

theorem pres_eq (U A : ℕ) : present U A = encode 7 U (flag A) := by
  have hf (i) : flag A i<2^7 := (flag_le A i).trans_lt (by decide)
  apply Nat.eq_of_testBit_eq
  intro n
  let j := n%7
  let i := n/7
  have hj : j<7 := Nat.mod_lt _ (by decide)
  rw [show n=j+7*i from (Nat.mod_add_div n 7).symm,present,Nat.testBit_and,single_bit _ _ _ hj,
    extract hj hf]
  by_cases hi : i<U
  · rw [if_pos hi,decide_eq_true hi,Bool.true_and]
    by_cases h : j=0
    · simp only [h,flag,zero_add];split <;> simp_all
    rw [decide_eq_false (by omega : ¬j<1),Bool.and_false]
    exact (Nat.testBit_eq_false_of_lt
      ((flag_le A i).trans_lt (Nat.one_lt_two_pow (by omega : j≠0)))).symm
  simp [hi]

end
end A262954.Pack
