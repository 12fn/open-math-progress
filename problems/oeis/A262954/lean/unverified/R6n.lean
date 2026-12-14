import R6m
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

def picks (J i : ℕ) := (J+12)/(i-299)+1

theorem picks_bound {i : ℕ} (hi : 2048 ≤ i) (hi' : i ≤ (J+13)) :
    (J+13) + 300*picks J i ≤ (i+1)*picks J i ∧ (i+1)*picks J i ≤ (2*(J+18)) := by
  have h : 1749 ≤ i-299 := by omega
  have hp : 0 < i-299 := by omega
  have hr := Nat.lt_mul_div_succ (J+12) hp
  have hs := Nat.mul_div_le (J+12) (i-299)
  have hv := Nat.mul_le_mul_right ((J+12)/(i-299)) h
  have hu : (i-299)*picks J i ≤ (J+12)+(i-299) := by
    unfold picks
    rw [Nat.mul_succ]
    omega
  change (J+12) < (i-299)*picks J i at hr
  have ht : 1749*picks J i ≤ J+12+1749 := by unfold picks;omega
  have hh : (i+1)*picks J i=(i-299)*picks J i + 300*picks J i := by
    rw [show i+1=i-299+300 by omega,add_mul]
  by_cases h₁ : picks J i ≤ 2
  · have := Nat.mul_le_mul_left (i+1) h₁
    omega
  · have := Nat.mul_le_mul_left (i-299) (show 3 ≤ picks J i by omega)
    omega

theorem scale_alg {K H N : ℝ} {i r : ℕ} (hk : 64 ≤ K) (hn : 0 ≤ N)
    (hh : 0 < H) (hl : (J+13)+300*r ≤ (i+1)*r) :
    K^(J+2) * (64*N*((K^(i+1))^r*K^(2*r))) *
      (H*K^132/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have ha : (J+3)+(i+1)*r+2*r+137*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have h₁ : K^(J+3)*(K^(i+1))^r*K^(2*r)*(K^137)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have hc : K^(J+2) * (64*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    have ht := mul_le_mul_of_nonneg_left h₁ hn
    rw [show K^(J+3)=K*K^(J+2) from pow_succ' K _] at ht
    apply le_trans _ ht
    rw [show N * (K * K^(J+2) * (K^(i+1))^r * K^(2*r) * (K^137)^(2*r)) =
      K^(J+2) * (K*N*((K^(i+1))^r*K^(2*r))) * (K^137)^(2*r) by ring]
    gcongr
  rw [show H*K^132/K^i=K^137/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


theorem sharp_rare {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 64 ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N)
    (hh : 0 < H) (hi : 2048 ≤ i) (hi' : i ≤ (J+13))
    (hs : S ⊆ Icc 1 (K^(i+1))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ K^128*height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^(J+2)*W.card ≤ N := by
  let r := picks J i
  have hk' : 0 < K := by omega
  obtain ⟨hl,hu⟩ := picks_bound hi hi'
  have hv' : ∀ d ≤ ((K^(i+1))^r)^12, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul,← pow_mul] at hd
    unfold r at hd
    rw [← mul_assoc] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by nlinarith [Nat.mul_le_mul_right 12 hu])))
  have hm (d : ℕ) (hd : d ∈ S) (n : ℕ) :
      |mass H d n| ≤ (H:ℝ)*K^132/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (by nlinarith)))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ K^128*(height d:ℝ) by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mass_bound hd₀ (hs' _ hd) n) (by positivity : 0 ≤ (K:ℝ)^128)).trans
    rw [show (H:ℝ)*K^132=K^128*(K*H*(K:ℝ)^3) by ring]
    gcongr; exact_mod_cast (by omega : 2 ≤ K)
  have hQ : (K^(i+1))^(2*r) ≤ N := by
    rw [← pow_mul,mul_left_comm (i+1) 2 r]
    unfold r
    exact (Nat.pow_le_pow_right hk' (by omega : 2*((i+1)*picks J i) ≤ (4*J+73))).trans hn
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hu' := completed hn' hQ (by positivity) hm hs (fun d h => (hb d h).2) hv'
  have hr' := scale_alg (by exact_mod_cast hk : (64:ℝ) ≤ K)
    (by positivity : (0:ℝ) ≤ N) (by positivity : (0:ℝ) < H) hl
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^(J+2)))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc


end
end Loss


end A262954
