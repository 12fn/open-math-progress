import Dy
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

variable {X U B A : ℕ}

theorem uniform_shell {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ smallCount n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hU : ∀ n ≥ U, ¬smallCount n → GoalAt n) (hX : (2^(A+U+2))^4 ≤ X)
    (hB : 2^B ≤ 2*X) (hb : b ≤ B)
    (hl : ∀ n ∈ F, 2^b ≤ 2*n) (hf : ∀ n ∈ F, n < 2^b ∧ (smallCount n ∨ ¬GoalAt n)) :
    F.card^4 ≤ 256*X^3*((B+3)^423)^4 := by
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  by_cases hh : A+U+2 ≤ b
  · have hv (n) (hn : n ∈ F) : n < 2^b ∧ smallCount n := by
      refine ⟨(hf n hn).1,?_⟩
      rcases (hf n hn).2 with h|h
      · exact h
      have hu : 2*U ≤ 2^b := by
        apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=U)).le).trans
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Classical.byContradiction fun he => h (hU n (by have := hl n hn;omega) he)
    apply (hsm b (by omega) F hl hv).trans
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.add_le_add_right hb _) _) _)
    have hx := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans hB
    apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hx 3)).trans
    rw [mul_pow,← mul_assoc]; exact le_rfl
  have he : F ⊆ range (2^b) := fun n hn => mem_range.mpr (hf n hn).1
  have hs : F.card ≤ 2^(A+U+2) := ((card_le_card he).trans_eq (card_range _)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply ((Nat.pow_le_pow_left hs 4).trans hX).trans
  exact ((Nat.le_self_pow (by decide : 3≠0) X).trans (Nat.le_mul_of_pos_left _ (by decide))).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem all {F : Finset ℕ}
    (hsm : ∀ b ≥ A, ∀ S : Finset ℕ, (∀ n ∈ S, 2^b ≤ 2*n) →
      (∀ n ∈ S, n < 2^b ∧ smallCount n) → S.card^4 ≤ 32*(2^b)^3*((b+3)^423)^4)
    (hU : ∀ n ≥ U, ¬smallCount n → GoalAt n) (hX : (2^(A+U+2))^4 ≤ X)
    (hF : ∀ n ∈ F, 0<n ∧ n ≤ X ∧ (smallCount n ∨ ¬GoalAt n)) :
    F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  let B := Nat.log 2 X+1
  have hp : 0<X := (pow_pos (pow_pos (by decide : 0<2) _) _).trans_le hX
  have hB : 2^B ≤ 2*X := by
    unfold B;rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.ne')
  let P := fun i => {n ∈ F | Nat.log 2 n=i}
  obtain ⟨i,hi,hh⟩ := exists_max_image (range B) (fun i => (P i).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hs := sum_le_sum hh
  unfold P at hs
  rw [sum_card_fiberwise_eq_card_filter _ _ (Nat.log 2),filter_true_of_mem
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hF n hn).2.1))),
    sum_const,card_range,smul_eq_mul] at hs
  have he : (P i).card^4 ≤ 256*X^3*((B+3)^423)^4 := by
    apply uniform_shell hsm hU hX hB (show i+1 ≤ B from mem_range.mp hi)
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (hF n hn).1.ne')
    · intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      rw [← he]
      exact ⟨Nat.lt_pow_succ_log_self (by decide) _,(hF n hn).2.2⟩
  apply (Nat.pow_le_pow_left hs 4).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right B 3) 4) he).trans
  rw [mul_left_comm,← mul_pow,← pow_succ']
  
theorem bound :
    ∃ N, ∀ X ≥ N, ∀ F : Finset ℕ, (∀ n ∈ F, 0<n ∧ n ≤ X ∧ (smallCount n ∨ ¬GoalAt n)) →
      F.card^4 ≤ 256*X^3*((Nat.log 2 X+4)^424)^4 := by
  obtain ⟨U,hU⟩ := Spectrum.eventual
  obtain ⟨A,hA⟩ := for_shells 1000000000 (by decide)
  refine ⟨(2^(A+U+2))^4,fun X hX F hF => all hA ?_ hX hF⟩
  intro n hn
  obtain ⟨hb,hl⟩ := hU n hn
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · exact fun _ => ⟨fun h => False.elim (by omega),fun h => by
      exfalso
      have := Twist.atX_sum 0
      simp [Twist.indices] at this
      omega⟩
  exact Remaining.of_many hn' hb hl

end
end A262954.LogBound
