import V16
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
variable {A K R : ℕ} {v w u z : ℝ}
open RootMoment (Grid drift bias coef coef_pos variance entry major var_nn)

def scarce (A X : ℕ) := (range (X+1)).filter fun n => ∃ r, first n r ∧ ¬plentiful A n r

theorem thin (h : Scale A A) (hx : A^48 ≤ X) :
    ((scarce A X).card:ℝ)^2 ≤ (fullCost A)^2 * (2:ℝ)^48 * X * Real.log X^16 := by
  obtain ⟨j,_,hl,hu⟩ := greedy_step (fun j => (2^j*A)^48)
    (fun j => Nat.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_right _ h.pos).trans
      (Nat.le_self_pow (by decide) _))) (show (2^0*A)^48 ≤ X by simpa using hx)
  let t := 2^j*A
  change t^48 ≤ X at hl
  change X < (2^(j+1)*A)^48 at hu
  have hi (n : ℕ) (hn : n ∈ scarce A X) : initial A (2^(j+1)*A) n := by
    obtain ⟨hn,r,hr,hf⟩ := mem_filter.mp hn
    have ha : r^48 ≤ X := (show r^48 ≤ 16*r^48 by omega).trans (hr.1.trans (Nat.le_of_lt_succ
      (mem_range.mp hn)))
    have hb : r < 2^(j+1)*A := lt_of_not_ge fun hh =>
      (ha.trans_lt hu).not_ge (Nat.pow_le_pow_left hh 48)
    exact ⟨r,hb.trans_le (Nat.le_mul_of_pos_left _ h.pos),hr,hf⟩
  have hb := doubled h (j+1) _ hi
  rw [show 2^(j+1)*A=2*t by unfold t; rw [pow_succ',mul_assoc]] at hb
  have ht : A ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
  have ht' : 2 ≤ t := by have := h.big;omega
  have htx : 2*t ≤ X := by
    apply le_trans _ hl
    rw [pow_succ t 47]
    exact Nat.mul_le_mul_right _ (ht'.trans (Nat.le_self_pow (by decide) _))
  have hh := Real.log_le_log (by positivity : (0:ℝ)<↑(2*t:ℕ)) (by exact_mod_cast htx : _ ≤ (X:ℝ))
  have hn := Real.log_nonneg (show (1:ℝ)≤↑(2*t:ℕ) by exact_mod_cast (show 1 ≤ 2*t by omega))
  apply (pow_le_pow_left₀ (by positivity) hb 2).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  apply mul_le_mul _ (pow_le_pow_left₀ hn hh 16) (by positivity) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)

theorem enough : ∃ A, Scale A A := by
  obtain ⟨A,hA⟩ := exists_nat_gt (Real.exp (C+20))
  have h : (0:ℝ) < A := (Real.exp_pos _).trans hA
  have ht := Real.log_le_log (Real.exp_pos _) hA.le
  rw [Real.log_exp] at ht
  refine ⟨A+100,?_,?_,?_⟩
  · omega
  · exact ht.trans (Real.log_le_log h (by push_cast;linarith))
  · exact le_rfl

#print axioms thin

end
end A262954.Shorten
