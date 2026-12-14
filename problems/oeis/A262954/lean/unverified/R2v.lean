import R2u
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset
noncomputable section

def order (i : ℕ) := 399999999/(i+1)+1
def tier (i : ℕ) := min (4*(i+1)) 400000000

theorem order_bounds {i : ℕ} (hi : 512 ≤ i) (hi' : i ≤ 400000000) :
    1 ≤ order i ∧ order i ≤ 800000 ∧
    400000000 ≤ (i+1)*order i ∧ (i+1)*order i ≤ 800000000 ∧
    tier i*(2*order i) ≤ 4000000000 := by
  have hr := Nat.lt_mul_div_succ 399999999 (Nat.succ_pos i)
  have hs := Nat.mul_div_le 399999999 (i+1)
  have hu : (i+1)*order i ≤ 399999999+(i+1) := by
    unfold order
    rw [Nat.mul_succ]
    omega
  change 399999999 < (i+1)*order i at hr
  refine ⟨Nat.succ_pos _,?_,hr,by omega,?_⟩
  · have hh := Nat.mul_le_mul_right (399999999/(i+1)) (show 513 ≤ i+1 by omega)
    unfold order
    omega
  · by_cases h : order i ≤ 5
    · apply le_trans (Nat.mul_le_mul (min_le_right ..) (Nat.mul_le_mul_left 2 h))
      decide
    · have hh := Nat.mul_le_mul_left (i+1) (show 6 ≤ order i by omega)
      have hl : i+1 ≤ 100000000 := by omega
      apply le_trans (Nat.mul_le_mul_right _ (min_le_left ..))
      rw [show 4*(i+1)*(2*order i) = 8*((i+1)*order i) by ring]
      omega

theorem band_alg {K H N : ℝ} {i r m : ℕ} (hk : 2 ≤ K) (hn : K^4400000000 ≤ N)
    (hh : 0 < H) (hr : r ≤ 800000) (hl : 400000000 ≤ (i+1)*r)
    (hm : m*(2*r) ≤ 4000000000) :
    K^380000000 * ((K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^m)^(2*r)) *
      (H*K^4/K^i)^(2*r) ≤ N * (H/K^5)^(2*r) := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have ha : 380000001+(i+1)*r+2*r+9*(2*r) ≤ i*(2*r) := by
    rw [add_mul,one_mul] at hl ⊢
    rw [mul_left_comm i 2 r]
    omega
  have hb : 380000001+(i+2)*(2*r)+m*(2*r)+9*(2*r) ≤ 4400000000 + i*(2*r) := by
    rw [add_mul i 2]
    omega
  have h₁ : K^380000001*(K^(i+1))^r*K^(2*r)*(K^9)^(2*r) ≤ (K^i)^(2*r) := by
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' ha
  have h₂ : K^380000001*(K^(i+1)*K)^(2*r)*(K^m)^(2*r)*(K^9)^(2*r) ≤ N*(K^i)^(2*r) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (K^i)^(2*r)))
    rw [← pow_succ]
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hp' hb
  have hn' : 0 ≤ N := (by positivity : 0 ≤ K^4400000000).trans hn
  let A := (K^(i+1))^r*K^(2*r)*N + (K^(i+1)*K)^(2*r)*(K^m)^(2*r)
  have hc : K^380000000 * A * (K^9)^(2*r) ≤ N*(K^i)^(2*r) := by
    have h₃ := mul_le_mul_of_nonneg_right h₁ hn'
    have h₄ := mul_le_mul_of_nonneg_right hk
      (by unfold A; positivity : 0 ≤ K^380000000*A*(K^9)^(2*r))
    rw [show K^380000001=K*K^380000000 from pow_succ' K _] at h₂ h₃
    unfold A at *
    linarith only [h₂,h₃,h₄]
  change K^380000000*A*_ ≤ _
  rw [show H*K^4/K^i=K^9/K^i*(H/K^5) by field_simp,mul_pow,← mul_assoc,div_pow,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hc) (by positivity)


def taxOK (K : ℕ) := ∀ d ≤ K^20000000000, (Nat.divisors d).card ≤ K

theorem tax_late {K : ℕ} (h : Mesh.tax 20000000001 ≤ K) : taxOK K := by
  intro r hr
  have hh := (Mesh.tau_bound (by decide : 0 < 20000000001) r).trans (Nat.mul_le_mul h hr)
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun hn => (Nat.pow_lt_pow_left hn (by decide : 20000000001 ≠ 0)).not_ge hh

theorem band_rare {K H N i : ℕ} {S W : Finset ℕ}
    (hk : 2 ≤ K) (hx : taxOK K) (hn : K^4400000000 ≤ N)
    (hh : 0 < H) (hi : 512 ≤ i) (hi' : i ≤ 400000000)
    (hs : S ⊆ Icc 1 (K^(tier i))) (hs' : ∀ d ∈ S, d ≤ H)
    (hb : ∀ d ∈ S, K^i ≤ height d ∧ height d ≤ K^(i+1))
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^5 ≤ |band H S n|) :
    K^380000000*W.card ≤ N := by
  let r := order i
  have hk' : 0 < K := by omega
  obtain ⟨_,hr,hl,hu,ht⟩ := order_bounds hi hi'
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
      |mass H d n| ≤ (H:ℝ)*K^4/K^i := by
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp (hs hd)
    have hd₂ := hx d (hd₁.trans (Nat.pow_le_pow_right hk' (le_trans (min_le_right ..) (by decide))))
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (K:ℝ)^i ≤ height d by exact_mod_cast (hb _ hd).1) (abs_nonneg _))
    apply (mass_bound hd₀ (hs' _ hd) _).trans
    rw [show (H:ℝ)*K^4=K*H*(K:ℝ)^3 by ring]
    gcongr; exact_mod_cast hk
  have hu' := band_moment (N:=N) (by positivity) hm hs (fun d h => (hb d h).2) hv hv'
  have hr' := band_alg (by exact_mod_cast hk : (2:ℝ) ≤ K)
    (by exact_mod_cast hn : (K:ℝ)^4400000000 ≤ N) (by positivity : (0:ℝ) < H) hr hl ht
  have he : (W.card:ℝ)*((H:ℝ)/K^5)^(2*r) ≤ ∑ n ∈ range N, band H S n ^ (2*r) := by
    have hg (n) (h : n ∈ W) := pow_le_pow_left₀ (by positivity) (hf n h) (2*r)
    have hl' := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,Even.pow_abs (even_two_mul r)] at hl'
    exact hl'.trans (sum_le_sum_of_subset_of_nonneg hw
      (fun _ _ _ => (even_two_mul r).pow_nonneg _))
  have hh' := (mul_le_mul_of_nonneg_left (he.trans hu') (by positivity :
    (0:ℝ) ≤ (K:ℝ)^380000000))
  rw [← mul_assoc,← mul_assoc] at hh'
  push_cast at hh'
  have hc := le_of_mul_le_mul_right (hh'.trans hr')
    (by positivity : 0 < ((H:ℝ)/K^5)^(2*r))
  exact_mod_cast hc

end
end Moment
end A262954
