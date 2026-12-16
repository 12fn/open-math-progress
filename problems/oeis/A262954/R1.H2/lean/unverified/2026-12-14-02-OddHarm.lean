import BaseAvg

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open A262954.Uniform (harm)
theorem avg_odd_harm (n : ℕ) :
    avg oddId n = harm n - harm (n/2)/2 := by
  have he (k : ℕ) : harm (k+1) = harm k + 1/↑(k+1:ℕ) := by
    rw [Uniform.harm_eq,Uniform.harm_eq,sum_Icc_succ_top (by omega)]
  induction n with
  | zero => simp [avg,harm]
  | succ n ih =>
    rw [avg_next,ih,he,odd_apply]
    split
    next h =>
      rw [show (n+1)/2=n/2 by omega];ring
    next h =>
      rw [show (n+1)/2=n/2+1 by omega,he]
      have h₁ : (↑(n+1:ℕ):ℝ)=2*↑(n/2+1:ℕ) := by exact_mod_cast (show n+1=2*(n/2+1) by omega)
      rw [h₁];ring

def cOdd := (eulerMascheroniConstant + log 2)/2

theorem odd_c_bounds : 0 ≤ cOdd ∧ cOdd ≤ 1 := by
  unfold cOdd
  constructor <;> linarith [Uniform.gamma_range.1,Uniform.gamma_range.2,
    log_two_lt_d9,log_two_gt_d9]

def cover (n : ℕ) (t : ℝ) := (n:ℝ)≤t ∧ t≤(n:ℝ)+1

theorem harm_near (hu : 0<u) (hh : cover n u) :
    |harm n - log u - eulerMascheroniConstant| ≤ 1/u := by
  refine abs_le.mpr ⟨?_, Uniform.harm_up hu hh.1⟩
  have he := (eulerMascheroniConstant_lt_eulerMascheroniSeq' (n+1)).le
  rw [eulerMascheroniSeq',if_neg (Nat.succ_ne_zero _),harmonic_succ] at he
  push_cast at he
  have ht := log_le_log hu hh.2
  have hv := one_div_le_one_div_of_le hu hh.2
  rw [one_div] at hv
  unfold harm
  linarith only [he,ht,hv]

theorem avg_odd_near (hu : 0<u) (hh : cover n u) :
    |avg oddId n - log u/2 - cOdd| ≤ 2/u := by
  have ha : cover (n/2) (u/2) := by
    have h₁ : 2*(↑(n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2)≤n by omega)
    have h₂ : (n:ℝ)+1 ≤ 2*(↑(n/2:ℕ)+1:ℝ) := by exact_mod_cast (show n+1≤2*(n/2+1) by omega)
    constructor <;> linarith [hh.1,hh.2]
  have h := abs_le.mp (harm_near (by positivity) ha)
  rw [log_div hu.ne' (by norm_num),show 1/(u/2)=2/u by ring] at h
  have h' := abs_le.mp (harm_near hu hh)
  rw [avg_odd_harm,cOdd,abs_le]
  rw [show 2/u=2*(1/u) by ring] at h ⊢
  constructor <;> linarith

end
end A262954.LogMean

