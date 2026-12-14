import R6s
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

theorem shell_small {T w B b : ℕ} {F : Finset ℕ}
    (hj : 1000000000 ≤ J) (hT : Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ T) (ht : (4*J+73) ≤ T)
    (hw : 2*T ≤ w) (hB : (4*J+73)*w ≤ B) (hb : b ≤ B)
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ smallCount n) :
    F.card ≤ 2^(B-(J-1)*w) := by
  let u := b/(4*J+73)
  have h₁ : (4*J+73)*u ≤ b := Nat.mul_div_le b _
  have h₂ : b < (4*J+73)*(u+1) := Nat.lt_mul_div_succ _ (by omega)
  by_cases h : u < T
  · have he : F ⊆ range (2^b) := fun n hn => mem_range.mpr (hf n hn).1
    exact ((card_le_card he).trans_eq (card_range _)).trans (Nat.pow_le_pow_right (by decide)
      (by
        have h₃ := (Nat.mul_le_mul_left (4*J+73) (show u+1 ≤ T by omega))
        have h₄ := Nat.mul_le_mul_left (4*J+73) hw
        apply Nat.le_sub_of_add_le
        rw [Nat.sub_mul,one_mul]
        have : w ≤ J*w := by simpa using Nat.mul_le_mul_right w (show 1 ≤ J by omega)
        exact (Nat.add_le_add_left (Nat.sub_le _ _) _).trans (show b+J*w ≤ B by
          nlinarith only [h₂,h₃,h₄,hB])))
  have hu := le_of_not_gt h
  have hh := dyadic hj hT (ht.trans hu) hu h₁ h₂ hl hf
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^u)^J)
  apply hh.trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.sub_mul,one_mul]
  have hp : w ≤ J*w := by simpa using Nat.mul_le_mul_right w (show 1 ≤ J by omega)
  have hp' : J*w ≤ B := by nlinarith
  by_cases ht' : w ≤ u
  · have := Nat.mul_le_mul_right J ht'
    rw [mul_comm u, mul_comm w] at this
    rw [mul_comm u]
    omega
  have h₃ := Nat.mul_le_mul_left (3*J+73) (show u ≤ w by omega)
  have h₄ : b + J*w ≤ u*J + B + w := by nlinarith
  omega

theorem all_shells {T w B X : ℕ}
    (hj : 1000000000 ≤ J) (hT : Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ T) (ht : (4*J+73) ≤ T)
    (hw : 2*T ≤ w) (hB : (4*J+73)*w ≤ B) (hB' : B < (4*J+73)*(w+1))
    (hx : X < 2^B) :
    (exceptions X).card ≤ 2^(B-(J-2)*w) := by
  classical
  let F := (exceptions X).image Nat.succ
  have h₀ (n) (hn : n ∈ F) : 0 < n ∧ n < 2^B ∧ smallCount n := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hf⟩ := mem_filter.mp hm
    exact ⟨Nat.succ_pos _,lt_of_le_of_lt (mem_range.mp hm) hx,hf⟩
  have he (i) (hi : i ∈ range B) :
      #{n ∈ F | Nat.log 2 n = i} ≤ 2^(B-(J-1)*w) := by
    apply shell_small hj hT ht hw hB (show i+1 ≤ B from mem_range.mp hi)
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (h₀ n hn).1.ne')
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.lt_pow_succ_log_self (by decide) _,(h₀ n hn).2.2⟩
  have hs := sum_le_sum he
  rw [sum_card_fiberwise_eq_card_filter _ _ (Nat.log 2),filter_true_of_mem
    (fun n hn => mem_range.mpr (Nat.log_lt_of_lt_pow (h₀ n hn).1.ne' (h₀ n hn).2.1)),
    sum_const,card_range,smul_eq_mul] at hs
  have hh : B ≤ 2^w := by
    have := (shell_size (show 4*J+73 ≤ w by omega) hB').2
    omega
  have hh' := hs.trans (Nat.mul_le_mul_right _ hh)
  have h₁ : 2*w ≤ J*w := Nat.mul_le_mul_right w (by omega)
  have h₂ : J*w ≤ B := by nlinarith
  rw [← pow_add,show w+(B-(J-1)*w) = B-(J-2)*w by rw [Nat.sub_mul,Nat.sub_mul,one_mul]; omega] at hh'
  unfold F at hh'
  rwa [card_image_of_injective _ Nat.succ_injective] at hh'



end
end Loss


end A262954
