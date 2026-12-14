import CircFinal4
namespace FourSquareRefinement.Disc
open Finset
variable {M L R i j : ℕ}

def row (M i : ℕ) := Nat.sqrt (M-i^2)

lemma index_squares (L : ℕ) :
    6*(∑ i ∈ range L, (i+1)^2)=L*(L+1)*(2*L+1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

lemma row_limit (h : i≤M.sqrt) : row M i ^ 2+i^2 ≤ M := by
  have hh := Nat.le_sqrt'.mp h
  have hu := Nat.sqrt_le (M-i^2)
  unfold row; rw [sq]; omega

lemma rows_weight (M : ℕ) :
    3*(∑ i ∈ range M.sqrt, row M (i+1)^2)+M.sqrt^3≤3*M.sqrt*M := by
  have hh : ∑ i ∈ range M.sqrt, (row M (i+1)^2+(i+1)^2) ≤
      ∑ _i ∈ range M.sqrt, M := by
    apply sum_le_sum
    intro i hi
    exact row_limit (mem_range.mp hi)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hh
  nlinarith [index_squares M.sqrt]

lemma rows_sum (M : ℕ) :
    1000*(∑ i ∈ range M.sqrt, row M (i+1)) ≤ 817*M := by
  have hc := sum_mul_sq_le_sq_mul_sq (range M.sqrt) (fun _ => (1:ℕ)) (fun i => row M (i+1))
  simp only [one_mul,one_pow,sum_const,card_range,smul_eq_mul,mul_one] at hc
  have hl : M.sqrt^2 ≤ M := Nat.le_sqrt'.mp le_rfl
  have h : 3*(∑ i ∈ range M.sqrt, row M (i+1))^2 ≤ 2*M^2 := by
    nlinarith only [hc,Nat.mul_le_mul_left M.sqrt (rows_weight M),
      Nat.mul_le_mul_left M hl,Nat.mul_le_mul_left (M.sqrt^2) hl]
  nlinarith


end FourSquareRefinement.Disc
