import R6o
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

theorem outer_calc {K H N b z : ℝ} (hk : 8192 ≤ K) (hh : K^(J+13) ≤ H)
    (hb : b+3 ≤ K) (hb' : 0 ≤ b) (hn : 0 ≤ N) (hz : 0 ≤ z)
    (he : z ≤ H*K + H^2*(K/K^(J+13))) :
    K^(J+2) * (b^2*(64*(16*N)*(4*(b+3)*z))) ≤ N*(H/K^3)^2 := by
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hp : 0 ≤ H := (by positivity : 0 ≤ K^(J+13)).trans hh
  have ht : H*K ≤ H^2*(K/K^(J+13)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*K)]
  have ht' : z ≤ 2*H^2*(K/K^(J+13)) := by linarith
  have hb'' : b ≤ K := by linarith
  calc
    _ ≤ K^(J+2) * (K^2*(64*(16*N)*(4*K*(2*H^2*(K/K^(J+13))))) ) := by gcongr
    _ = (K^(J+2)*K^10*8192/K^(J+13))*(N*(H/K^3)^2) := by
      field_simp
      ring
    _ ≤ 1*(N*(H/K^3)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity),one_mul]
      apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^(J+2)*K^10)).trans
      rw [← pow_add,← pow_succ]
    _ = _ := one_mul _

theorem outer_big {K H N D b : ℕ} {S W : Finset ℕ} (hk : 8192 ≤ K) (hx : ample J K)
    (hh : K^(J+18) ≤ H) (hh' : H ≤ K^(J+19)) (hn : 0 < N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, K^(J+13) ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^3 ≤ |Arc.part H n S|) :
    K^(J+2)*W.card ≤ N := by
  have kp : 0 < K := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have he : (W.card:ℝ)*((H:ℝ)/K^3)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have he' := mul_le_mul_of_nonneg_left (he.trans hd₁) (by positivity : 0 ≤ (K:ℝ)^(J+2))
  rw [← mul_assoc] at he'
  have hv (r) (hr : r ≤ 8*H^4) : (Nat.divisors r).card ≤ K := by
    apply hx
    apply hr.trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh' 4)).trans
    rw [← pow_mul]
    apply (Nat.mul_le_mul_right _ (by omega : 8 ≤ K)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right kp (by nlinarith)
  have ha := Mesh.meet_sum hs (by positivity) hs' hv
  have hc : Mesh.har D ≤ (K:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ K by omega)))
  have hr : K^(J+13) ≤ H := (Nat.pow_le_pow_right kp (by omega : J+13 ≤ J+18)).trans hh
  have ha' := ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (H:ℝ))) _)
  push_cast at ha' he'
  have hl := outer_calc (by exact_mod_cast hk : (8192:ℝ) ≤ K) (by exact_mod_cast hr)
    (by exact_mod_cast hb : (b:ℝ)+3 ≤ K) (by positivity) (by positivity : 0 ≤ (N:ℝ))
    (sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos H q) (by positivity)) ha'
  have h := le_of_mul_le_mul_right (he'.trans hl) (by positivity : 0 < ((H:ℝ)/K^3)^2)
  exact_mod_cast h



end
end Loss


end A262954
