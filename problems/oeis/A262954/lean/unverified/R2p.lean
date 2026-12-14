import R2o
open OMA.S_oeis_a262954
namespace A262954

namespace Mesh
open Finset Wave Local Smooth Arc
open scoped ComplexConjugate
noncomputable section

def har (d : ℕ) := ∑ k ∈ range d, 1/((k:ℝ)+1)

theorem har_mono : Monotone har := by
  apply monotone_nat_of_le_succ
  intro d
  rw [har,har,sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem har_pow (b : ℕ) : har (2^b) ≤ (b:ℝ)+1 := by
  induction b with
  | zero => simp [har]
  | succ b ih =>
    rw [har,pow_succ,mul_two,sum_range_add]
    unfold har at ih
    have h : (∑ i ∈ range (2^b), 1/((↑(2^b+i:ℕ):ℝ)+1)) ≤ 1 := by
      apply le_trans (b := ∑ _i ∈ range (2^b:ℕ), 1/(↑(2^b:ℕ):ℝ))
      · apply sum_le_sum
        intro i _
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      · rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self (by positivity)]
    push_cast at *
    linarith

theorem kernel_abs {q : ℕ} (hq : 0 < q) : |kernelL q| ≤ 1/(q:ℝ) := by
  rw [kernelL,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (char_abs _) (by positivity)

theorem series_var {u v : ℕ} (h : u ≤ v) :
    |series v-series u| ≤ har v - har u := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    have hh : |series (v+1)-series v| ≤ 1/((v:ℝ)+1) := by
      rw [series,series,sum_Icc_succ_top (by omega),add_sub_cancel_left]
      simpa using kernel_abs (Nat.succ_pos v)
    have he : har (v+1) = har v + 1/((v:ℝ)+1) := sum_range_succ _ _
    rw [abs_le] at hh ih ⊢
    constructor <;> linarith

def cap (q x n : ℕ) := cut n x/q
def jump (q i j x : ℕ) := series (cap q x ((2*j+1)*2^i)) - series (cap q x (2*j*2^i))

theorem cap_mono (q x : ℕ) : Monotone (cap q x) := by
  intro m n h
  exact Nat.div_le_div_right (Nat.sqrt_le_sqrt (by omega : 8*(m-x^4) ≤ 8*(n-x^4)))

theorem jump_abs (q i j x : ℕ) : |jump q i j x| ≤ 4 := by
  unfold jump
  exact (abs_sub ..).trans ((add_le_add (series_abs _) (series_abs _)).trans (by norm_num))


theorem jump_var {N i b : ℕ} (hn : N ≤ 2^b) (hi : i < b) (q x : ℕ) :
    ∑ j ∈ range N, |jump q i j x| ≤ (b:ℝ)+3 := by
  let g (j : ℕ) := har (cap q x (2*j*2^i))
  have he (j : ℕ) : |jump q i j x| ≤ g (j+1)-g j := by
    apply (series_var (cap_mono q x (Nat.mul_le_mul_right (2^i) (Nat.le_succ (2*j))))).trans
    exact sub_le_sub (har_mono (cap_mono q x (Nat.mul_le_mul_right (2^i)
      (show 2*j+1 ≤ 2*(j+1) by omega)))) le_rfl
  apply (sum_le_sum (s:=range N) (fun j _ => he j)).trans
  rw [sum_range_sub,show g 0=0 by simp [g,cap,cut,har],sub_zero]
  have h₁ : 2*N*2^i ≤ 2^b*2^b := by
    rw [mul_comm 2 N,mul_assoc,← pow_succ']
    exact Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide) hi)
  have h₂ : cap q x (2*N*2^i) ≤ 2^(b+2) := by
    apply (Nat.div_le_self ..).trans
    apply Nat.le_of_lt
    rw [cut,Nat.sqrt_lt',pow_add,mul_pow]
    have h₃ : 0 < (2:ℕ)^b := by positivity
    nlinarith [Nat.sub_le (2*N*2^i) (x^4)]
  apply (har_mono h₂).trans
  apply (har_pow _).trans
  push_cast
  linarith

theorem jump_product {N i b : ℕ} (hn : N ≤ 2^b) (hi : i < b) (q x y : ℕ) :
    ∑ j ∈ range N, jump q i j x * jump q i j y ≤ 4*((b:ℝ)+3) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (jump_var hn hi q y) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (jump_abs ..) (abs_nonneg _)

end
end Mesh
end A262954
