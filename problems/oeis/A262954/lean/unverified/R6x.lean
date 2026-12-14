import R6w
open OMA.S_oeis_a262954
namespace A262954
namespace Eight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable (c : Bool)

def symb (d : ℕ) : ℝ := if d%8 = 1 ∨ d%8=(if c then 3 else 7) then 1 else
  if d%8=5 ∨ d%8=(if c then 7 else 3) then -1 else 0
def walk (d : ℕ) : ℝ := if c then
  (if d%8=1 ∨ d%8=2 ∨ d%8=5 ∨ d%8=6 then 1 else if d%8=3 ∨ d%8=4 then 2 else 0)
  else if d%8=1 ∨ d%8=2 then 2 else if d%8=5 ∨ d%8=6 then 0 else 1

theorem step (d : ℕ) : walk c (d+1) = walk c d + symb c (d+1) := by
  unfold walk symb
  rw [Nat.add_mod]
  have h := Nat.mod_lt d (by decide : 0 < 8)
  interval_cases (d%8) <;> cases c <;> norm_num

theorem bound (d : ℕ) : 0 ≤ walk c d ∧ walk c d ≤ 2 := by
  unfold walk; split_ifs <;> norm_num

theorem symb_abs (d : ℕ) : |symb c d| ≤ 1 := by
  unfold symb; split_ifs <;> norm_num

set_option maxHeartbeats 1200000 in
theorem symb_mul (d e : ℕ) : symb c (d*e) = symb c d * symb c e := by
  unfold symb
  rw [Nat.mul_mod]
  have h := Nat.mod_lt d (by decide : 0 < 8)
  have h' := Nat.mod_lt e (by decide : 0 < 8)
  interval_cases (d%8) <;> interval_cases (e%8) <;> cases c <;> norm_num
def series (f : ℕ → ℝ) (N : ℕ) := ∑ j ∈ Icc 1 N, symb c j * f j

theorem variation {f : ℕ → ℝ} {N M : ℕ} (h : N ≤ M)
    (hf : ∀ j ≥ N, f (j+2) ≤ f (j+1)) (hp : 0 ≤ f (M+1)) :
    series c f N - walk c N*f (N+1) ≤ series c f M ∧
    series c f M ≤ series c f N + (2-walk c N)*f (N+1) := by
  have hi : series c f N - walk c N*f (N+1) ≤ series c f M - walk c M*f (M+1) ∧
      series c f M + (2-walk c M)*f (M+1) ≤ series c f N + (2-walk c N)*f (N+1) := by
    induction M, h using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      have hs : series c f (j+1) = series c f j + symb c (j+1)*f (j+1) := sum_Icc_succ_top (by omega) _
      have ht := ih (hp.trans (hf j hj))
      have ha := mul_le_mul_of_nonneg_left (hf j hj) (bound c (j+1)).1
      have hb := mul_le_mul_of_nonneg_left (hf j hj) (sub_nonneg.mpr (bound c (j+1)).2)
      rw [step c] at ha hb
      rw [hs,step c]
      constructor <;> linarith only [ht.1,ht.2,ha,hb]
  exact ⟨hi.1.trans (sub_le_self _ (mul_nonneg (bound c _).1 hp)),
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bound c _).2) hp)).trans hi.2⟩



end
end Eight

end A262954
