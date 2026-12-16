import JointMean
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def baseTerm (m j : ℕ) (u : ℝ) :=
  u^j*(1-u)^(2*m-j)*(((2*m).choose j:ℝ)*(N m:ℝ))

theorem derivTerm (u : ℝ) (hj : j≤2*m) :
    HasDerivAt (Majority.term m (j+1)) (baseTerm m j u - baseTerm m (j+1) u) u := by
  have ht := ((((hasDerivAt_id' u).pow (j+1)).fun_mul
    (((hasDerivAt_id' u).const_sub 1).pow (N m-(j+1)))).mul_const
    (((N m).choose (j+1)):ℝ))
  have h₁ : ((2*m).choose j:ℝ)*(N m:ℝ) = (((N m).choose (j+1)):ℝ)*(↑(j+1:ℕ):ℝ) := by
    rw [mul_comm];exact_mod_cast Nat.add_one_mul_choose_eq (2*m) j
  have h₂ : ((2*m).choose (j+1):ℝ)*(N m:ℝ) =
      (((N m).choose (j+1)):ℝ)*(↑(N m-(j+1):ℕ):ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq (2*m) (j+1)
  rw [baseTerm,baseTerm,h₁,h₂,show 2*m-j=N m-(j+1) by unfold N;omega,
      show 2*m-(j+1)=N m-(j+1)-1 by unfold N;omega]
  convert ht using 1
  all_goals try rfl
  all_goals simp only [Pi.pow_apply,Nat.add_sub_cancel] <;> ring

theorem vote_tail (m : ℕ) (u : ℝ) :
    vote m u = 2*∑ i ∈ range (m+1), Majority.term m (m+i+1) u := by
  rw [vote,show N m+1=m+1+(m+1) by unfold N;omega,sum_range_add]
  rw [sum_eq_zero (s:=range (m+1)) (fun i hi => if_neg
    (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))),zero_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [if_pos (by omega),show m+1+i=m+i+1 by omega]

def steep (m : ℕ) (u : ℝ) :=
  2*((u*(1-u))^m*((2*m).choose m*(N m:ℝ)))

theorem derivVote (m : ℕ) (u : ℝ) : HasDerivAt (vote m) (steep m u) u := by
  have hh := HasDerivAt.fun_sum (u:=range (m+1)) (A:=fun i => Majority.term m (m+i+1))
    (A':=fun i => baseTerm m (m+i) u - baseTerm m (m+i+1) u)
    (fun i hi => derivTerm u (by have := mem_range.mp hi;omega))
  have he := sum_range_sub' (fun i => baseTerm m (m+i) u) (m+1)
  simp only [← Nat.add_assoc,add_zero] at he
  rw [he,show baseTerm m (m+m+1) u = 0 by
    rw [baseTerm,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,mul_zero],sub_zero] at hh
  rw [show vote m = fun u => 2*∑ i ∈ range (m+1), Majority.term m (m+i+1) u from
      funext (vote_tail m)]
  have h : steep m u = 2*baseTerm m m u := by
    rw [steep,baseTerm,show 2*m-m=m by omega,mul_pow]
  rw [h]
  exact hh.const_mul 2

end
end A262954.Wide
