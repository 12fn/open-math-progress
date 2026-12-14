import R6p
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}


open OMA.S_oeis_a262954 (a)
def smallCount (n : ℕ) := ((Nat.log 2 n+1)^120*a n)^4 ≤ n
def exceptions (X : ℕ) := {n ∈ range X | smallCount (n+1)}

theorem threshold {j n : ℕ} (hl : 2^j ≤ w) (hb : 2000000*w ≤ b)
    (hn : 2^b ≤ 2*n) (hn' : n < 2^b) (hu : 2^b ≤ 32*H^4)
    (hf : smallCount n) : 40*2^(120*(j+12)+1)*a n ≤ H := by
  have h₁ : b ≤ Nat.log 2 n + 1 := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hs : 2^b < 2^(Nat.log 2 n+1+1) := by
      rw [pow_succ']
      exact hn.trans_lt (Nat.mul_lt_mul_of_pos_left hh (by decide))
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs)
  have h₂ : 4*(40*2^(120*(j+12)+1)) ≤ (Nat.log 2 n+1)^120 := by
    rw [pow_succ',mul_comm 120, pow_mul,← mul_assoc 40,← mul_assoc]
    apply (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 120 ≠ 0) (4*(40*2)))).trans
    rw [← mul_pow,pow_add]
    exact Nat.pow_le_pow_left (by omega) _
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ h₂).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [mul_pow 4]
  exact (le_trans hf hn'.le).trans (hu.trans (Nat.mul_le_mul_right _ (by decide)))

theorem starter (hj' : 1000000000 ≤ J) (hb : 2000000*w ≤ b) (hu' : 2^b ≤ 32*H^4) (hw : 4096 ≤ w) (hK : K=2^w) (hk : 400000001 ≤ K)
    (hh : K^(J+18) ≤ H) :
    ∃ T : Finset ℕ, ∃ E ≤ K, Icc 1 (K^2048) ⊆ T ∧
      ∀ n D : ℕ, H^4 ≤ n → (8*n).sqrt ≤ D → 2^b ≤ 2*n → n < 2^b → smallCount n →
        8*(E:ℝ)*Arc.part H n (Icc 1 D \ T) ≤ -(H:ℝ) := by
  let j := Nat.log 2 w
  have hj : 12 ≤ j := Nat.le_log_of_pow_le (by decide) hw
  have hp : 0 < K := by omega
  have hl : 2^j ≤ w := Nat.pow_log_le_self _ (by omega)
  have hu : w < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he : 2^(120*(j+12)+1) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by decide) ((Moment.size_j hj).trans hl)
  have hc : K^2048 ≤ cutoff (j+12) := by
    rw [hK,← pow_mul,cutoff,pow_add]
    rw [pow_succ] at hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc' : cutoff (j+12) ≤ K^4096 := by
    rw [hK,← pow_mul,cutoff,pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hl)
  obtain ⟨T,ht,_,ht'⟩ := Plenty.thin_tail (j+12)
  refine ⟨T,_,he,(Icc_subset_Icc_right hc).trans ht,?_⟩
  have hsize : 32*2^(120*(j+12)+1)*((cutoff (j+12))^65260)^2 ≤ H := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 32 ≤ K) he)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc' 65260) 2)).trans
    rw [← pow_mul,← pow_mul,← sq K,← pow_add]
    exact (Nat.pow_le_pow_right hp (show 2+4096*65260*2 ≤ J+18 by omega)).trans hh
  intro n D hn hd hl' hn' hf
  push_cast
  exact ht' n H D hn hsize hd (threshold hl hb hl' hn' hu' hf)

end
end Loss


end A262954
