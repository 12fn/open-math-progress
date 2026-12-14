import DiscCS4
namespace FourSquareRefinement.Disc
open Finset
variable {M L R i j : ℕ}

def blocks (M : ℕ) : Finset (ℕ × ℕ) :=
  (range (M.sqrt+1)).biUnion fun i => {i} ×ˢ range (row M i+1)

lemma block_mem (h : i^2+j^2≤M) : (i,j) ∈ blocks M := by
  have hi := Nat.le_sqrt'.mpr (show i^2≤M by omega)
  have hj := Nat.le_sqrt'.mpr (show j^2≤M-i^2 by omega)
  simp [blocks,row,hi,hj]

lemma blocks_size (M : ℕ) :
    1000* #(blocks M) ≤ 817*M+1000*(2*M.sqrt+1) := by
  have h : #(blocks M) ≤ ∑ i ∈ range (M.sqrt+1), #( ( {i} : Finset ℕ) ×ˢ range (row M i+1)) :=
    card_biUnion_le
  simp only [card_product,card_singleton,card_range,one_mul,sum_add_distrib,sum_const,
    smul_eq_mul,mul_one] at h
  rw [sum_range_succ' (row M) M.sqrt] at h
  have hz : row M 0=M.sqrt := by simp [row]
  have hh := rows_sum M
  omega

def mask : Finset (ℕ × ℕ) :=
  (range 30 ×ˢ range 30).filter fun z =>
    ¬(2 ∣ z.1+1 ∧ 2 ∣ z.2+1) ∧ ¬(3 ∣ z.1+1 ∧ 3 ∣ z.2+1) ∧ ¬(5 ∣ z.1+1 ∧ 5 ∣ z.2+1)

set_option maxHeartbeats 1500000 in
lemma mask_size : #mask=576 := by decide +kernel

lemma mask_enter (h2 : ¬(2 ∣ i+1 ∧ 2 ∣ j+1)) (h3 : ¬(3 ∣ i+1 ∧ 3 ∣ j+1))
    (h5 : ¬(5 ∣ i+1 ∧ 5 ∣ j+1)) : (i%30,j%30) ∈ mask := by
  simp only [mask,mem_filter,mem_product,mem_range]
  omega


end FourSquareRefinement.Disc
