import salvage
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem slope (hx : 25 ≤ x) (hx' : x ≤ 74.75) :
    profile true x ≤ 3.69 - x/25 := by
  have h := profile_step (h:=true) (x:=25) (v:=x) (u:=49.75)
    (by norm_num [start]) hx (by linarith)
  have hh := profile_nat true (by decide : 25 ≤ 200)
  rw [Nat.cast_ofNat] at hh
  rw [hh,show charge true 49.75 = 1/25 by norm_num [charge]] at h
  linarith [first_node]

theorem node_low : profile false 99 ≤ 0.14 := by
  have ht : val false 99 ≤ 14000000 := by decide +kernel
  have hu := profile_nat false (by decide : 99 ≤ 200)
  rw [Nat.cast_ofNat] at hu
  rw [hu,node,div_le_iff₀ (by norm_num)]
  exact_mod_cast (show (val false 99 : ℝ) ≤ 0.14*100000000 by
    norm_num; exact_mod_cast ht)

theorem lower (g₀ : Ready Y N) (hw : (2*N^4)^4 ≤ n) :
    0.95 * (↑(N^4:ℕ):ℝ) * volume n N ≤ (clean n N (N^4)).card := by
  have hz : 0 < Real.log N := by linarith [log_huge g₀.log]
  have ht : Real.exp (3.98*Real.log N+0.006*Real.log N) ≤ (↑(N^4:ℕ):ℝ) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by have := g₀.pos; positivity),
      Real.log_exp,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith
  rw [← clean_count hw]
  have h₁ := control_tally (roots n) g₀ (h:=false) (x:=99) (W:=3.98*Real.log N)
    (by norm_num [start]) (by linarith) ht (k:=2) (fun _ => prime_odd)
    (H:=N^4) (by simp) (phase n)
  rw [dir,if_neg (by decide : ¬false = true)] at h₁
  have hh := mul_pos ((Real.exp_pos _).trans_le ht) (density_pos (roots n) N)
  unfold volume
  linarith only [h₁, mul_le_mul_of_nonneg_right node_low hh.le,hh]

end
end A262954.Weights
