import R2ab
open OMA.S_oeis_a262954
namespace A262954

namespace Repeat
open Finset Moment
noncomputable section
open scoped Classical

def repsNeeded (i : ℕ) := 849999999/(i-299)+1

theorem order6 {i : ℕ} (hi : 2048 ≤ i) (hi' : i ≤ 850000000) :
    1 ≤ repsNeeded i ∧ repsNeeded i ≤ 500000 ∧
    850000000 + 300*repsNeeded i ≤ (i+1)*repsNeeded i ∧
    (i+1)*repsNeeded i ≤ 1850000000 := by
  have h : 1749 ≤ i-299 := by omega
  have hp : 0 < i-299 := by omega
  have hr := Nat.lt_mul_div_succ 849999999 hp
  have hs := Nat.mul_div_le 849999999 (i-299)
  have hv := Nat.mul_le_mul_right (849999999/(i-299)) h
  have hu : (i-299)*repsNeeded i ≤ 849999999+(i-299) := by
    unfold repsNeeded
    rw [Nat.mul_succ]
    omega
  change 849999999 < (i-299)*repsNeeded i at hr
  have ht : repsNeeded i ≤ 500000 := by unfold repsNeeded; omega
  refine ⟨Nat.succ_pos _,ht,?_⟩
  rw [show i+1=i-299+300 by omega,add_mul]
  omega


theorem band6_alg {K H N : ℝ} {i r : ℕ} (hk : 2 ≤ K) (hn : K^4850000000 ≤ N)
    (hh : 0 < H) (hr : r ≤ 500000) (hl : 850000000+300*r ≤ (i+1)*r)
    (hm : (i+1)*r ≤ 1850000000) :
    K^830000000 * ((K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^(i+1))^(2*r)) *
      (H*K^132/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have ha : 830000001+(i+1)*r+2*r+137*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have hb : 830000001+(i+2)*(2*r)+(i+1)*(2*r)+137*(2*r) ≤ 4850000000 + i*(2*r) := by
    rw [add_mul i 2,add_mul i 1,one_mul,mul_left_comm i 2 r]
    rw [add_mul,one_mul] at hm
    omega
  have h₁ : K^830000001*(K^(i+1))^r*K^(2*r)*(K^137)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have h₂ : K^830000001*(K^(i+1)*K)^(2*r)*(K^(i+1))^(2*r)*(K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (K^i)^(2*r)))
    rw [← pow_succ]
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' hb
  have hn' : 0 ≤ N := (by positivity : 0 ≤ K^4850000000).trans hn
  let A := (K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^(i+1))^(2*r)
  have hc : K^830000000 * A * (K^137)^(2*r) ≤ N*(K^i)^(2*r) := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ hn'
    have h₄ := mul_le_mul_of_nonneg_right hk
      (by unfold A; positivity : 0 ≤ K^830000000*A*(K^137)^(2*r))
    rw [show K^830000001=K*K^830000000 from pow_succ' K _] at h₂ h₃
    unfold A at *
    linarith only [h₂,h₃,h₄]
  change K^830000000*A*_ ≤ _
  rw [show H*K^132/K^i=K^137/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


theorem ample_late {K : ℕ} (h : Mesh.tax 10000000000000000001 ≤ K) : ample K := by
  intro r hr
  have hh := (Mesh.tau_bound (by decide : 0 < 10000000000000000001) r).trans (Nat.mul_le_mul h hr)
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun hn => (Nat.pow_lt_pow_left hn (by decide : 10000000000000000001 ≠ 0)).not_ge hh

theorem rare6 {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 2 ≤ K) (hx : ample K) (hn : K^4850000000 ≤ N)
    (hh : 0 < H) (hi : 2048 ≤ i) (hi' : i ≤ 850000000)
    (hs : S ⊆ Icc 1 (K^(i+1))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ K^128*height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^830000000*W.card ≤ N := by
  let r := repsNeeded i
  have hk' : 0 < K := by omega
  obtain ⟨_,hr,hl,hu⟩ := order6 hi hi'
  have hv : ∀ d ≤ (K^(i+1))^4, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by omega)))
  have hv' : ∀ d ≤ ((K^(i+1))^r)^12, (Nat.divisors d).card ≤ K := by
    intro d hd
    rw [← pow_mul,← pow_mul] at hd
    unfold r at hd
    rw [← mul_assoc] at hd
    exact hx _ (hd.trans (Nat.pow_le_pow_right hk' (by omega)))
  have hm (d : ℕ) (hd : d ∈ S) (n : ℕ) :
      |mass H d n| ≤ (H:ℝ)*K^132/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (by omega)))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ K^128*(height d:ℝ) by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mass_bound hd₀ (hs' _ hd) n) (by positivity : 0 ≤ (K:ℝ)^128)).trans
    rw [show (H:ℝ)*K^132=K^128*(K*H*(K:ℝ)^3) by ring]
    gcongr; exact_mod_cast hk
  have hu' := band_moment (N:=N) (by positivity) hm hs (fun d h => (hb d h).2) hv hv'
  have hr' := band6_alg (by exact_mod_cast hk : (2:ℝ) ≤ K)
    (by exact_mod_cast hn : (K:ℝ)^4850000000 ≤ N) (by positivity : (0:ℝ) < H) hr hl hu
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^830000000))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc

end
end Repeat
end A262954
