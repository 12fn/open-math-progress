import W8
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem height18 (hp : 0 < N) (hhz : 100000*D ≤ Real.log N) (h₀ : n < 2^23*N^18) :
    Real.log (8*(n:ℝ)+1) ≤ 18.1*Real.log N := by
    have hh : 8*(n:ℝ)+1 ≤ 2^26 * (N:ℝ)^18 := by
      exact_mod_cast (show 8*n+1 ≤ 2^26*N^18 by norm_num at h₀ ⊢;omega)
    apply (Real.log_le_log (by positivity : (0:ℝ) < 8*(n:ℝ)+1) hh).trans
    rw [Real.log_mul (pow_ne_zero 26 (by norm_num : (2:ℝ) ≠ 0)) (pow_ne_zero 18 (Nat.cast_ne_zero.mpr hp.ne')),Real.log_pow,Real.log_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9,log_huge hhz]


theorem locate_short :
    ∃ Y Z J, ∀ n ≥ J, ∃ N, Setup Y Z N ∧ (2*N^4)^4 ≤ n ∧
      (2*N^4)^9 ≤ n^2 ∧ 32*N^18 ≤ n ∧ n < 2^23*N^18 ∧
      Real.log (8*(n:ℝ)+1) ≤ 18.1*Real.log N := by
  obtain ⟨Y,A,ha⟩ := Linear.eventual
  let Z := A+1
  refine ⟨Y,Z,32 * (Z^100)^18,?_⟩
  intro n hn
  obtain ⟨N,hN,hl,hu⟩ := greedy_step (fun i => 32*i^18)
    (fun i => (Nat.le_self_pow (by decide : 18 ≠ 0) i).trans (by omega)) hn
  change 32*N^18 ≤ n at hl
  change n < 32*(N+1)^18 at hu
  have g : Setup Y Z N := ⟨Nat.succ_pos _,hN,fun m hm => ha m (by unfold Z at hm; omega)⟩
  clear hn ha hN
  have hp := g.large.pos
  have h₀ : n < 2^23 * N^18 := by
    apply hu.trans_le
    apply le_trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (show N+1≤2*N by omega) 18))
    rw [mul_pow,← mul_assoc]
    norm_num
  refine ⟨N,g,?_,?_,hl,h₀,?_⟩
  · rw [mul_pow,← pow_mul]
    exact le_trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hp (by decide))) hl
  · apply le_trans _ (Nat.pow_le_pow_left hl 2)
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show 4*9=36 by decide]
    exact Nat.mul_le_mul_right (N^36) (by decide)
  · exact height18 hp g.large.log h₀

theorem large_set (g : Setup Y Z N) (hw : (2*N^4)^4 ≤ n) :
    0.03*(N:ℝ)^4 ≤ (selected n N).card*B N := by
  have he := mul_le_mul_of_nonneg_right (many g hw) (B_pos N).le
  rw [Nat.cast_pow,mul_assoc _ (volume n N)] at he
  exact (le_mul_of_one_le_right (by positivity) (volume_lower n N)).trans he

theorem selected_many (g : Setup Y Z N) (hw : (2*N^4)^4 ≤ n) :
    300000*N^3 ≤ (selected n N).card := by
  have he := large_set g hw
  have hs := mul_le_mul_of_nonneg_right g.large.sparse (pow_nonneg (Nat.cast_nonneg (α:=ℝ) N) 3)
  have hh : 300000*(N:ℝ)^3 ≤ (selected n N).card :=
    le_of_mul_le_mul_right (by linarith only [he,hs]) (B_pos N)
  exact_mod_cast hh

end
end A262954.Weights
