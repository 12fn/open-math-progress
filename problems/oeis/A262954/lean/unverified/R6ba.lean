import R6az
open OMA.S_oeis_a262954
namespace A262954
namespace Central
open Finset Sift SplitSieve Bilinear Straight Joint
open RootMoment (drift bias)
open MainWeight (root Fine)
open Bands (span' threshold)
open scoped Classical
noncomputable section
variable {P S B T : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A b c l N U J : ℕ}
variable {u v t h δ : ℝ}

def fullBand (K b : ℕ) :=
  8*K ≤ b ∧ 2*(49+2*surplus) ≤ ((depth K b:ℝ)-1)*Real.log 2

theorem full_late (hk : 0 < K) :
    ∃ J, ∀ b ≥ J, fullBand K b := by
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(49+2*surplus)/Real.log 2 + 1)
  refine ⟨8*K+N*(2*K),fun b hb => ⟨by omega,?_⟩⟩
  have hh : N ≤ depth K b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  rw [← div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),le_sub_iff_add_le]
  exact hN.trans (by exact_mod_cast hh)

theorem depth_spec (hk : 0 < K) (h : fullBand K b) :
    depth K b ≤ b ∧ b ≤ 4*K*(depth K b-1) := by
  have h₁ := h.1
  have h₂ : b < 2*K*(depth K b+1) := Nat.lt_mul_div_succ _ (by positivity)
  have h₃ : 1 ≤ depth K b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  refine ⟨Nat.div_le_self ..,?_⟩
  rw [Nat.mul_sub,mul_one]
  have h₄ : b+4*K ≤ 4*K*depth K b := by nlinarith only [h₁,h₂]
  omega

theorem recip_log (hk : 0 < K) (h : fullBand K b) :
    ((depth K b:ℝ)-1)*Real.log 2/2 ≤ ∑ p ∈ primesIn K b, g p*Real.log p := by
  have hp : 0 < lower K b := by unfold lower;positivity
  have hq : 0 < upper b := by unfold upper;positivity
  have hb := h.1
  have hd := (depth_spec hk h).1
  have hd' : 1 ≤ depth K b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hh : lower K b ≤ upper b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hd' _)
  rw [primesIn,Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono hh)]
  have h₁ := g_lower hq
  have h₂ := g_sum hp
  rw [upper,Nat.cast_pow,Real.log_pow,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_ofNat] at h₁
  rw [lower,Nat.cast_pow,Real.log_pow,Nat.cast_sub hd,Nat.cast_ofNat] at h₂
  unfold lower upper at *
  linarith only [h₁,h₂,h.2]

theorem recip_lower (hk : 0 < K) (h : fullBand K b) :
    4*cash K ≤ ∑ p ∈ primesIn K b, 1/(p:ℝ) := by
  have hh := (depth_spec hk h).2
  have hd : 1 ≤ depth K b := (Nat.le_div_iff_mul_le (by positivity)).mpr (by have := h.1;omega)
  have h₁ : (b:ℝ) ≤ 4*K*((depth K b:ℝ)-1) := by
    have he : (b:ℝ) ≤ ↑(4*K*(depth K b-1):ℕ) := by exact_mod_cast hh
    simpa [Nat.cast_sub hd] using he 
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by have := h.1;omega)
  have h₂ : ∑ p ∈ primesIn K b, g p*Real.log p ≤
      (∑ p ∈ primesIn K b, 1/(p:ℝ)) * (2*b*Real.log 2) := by
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,_,hu,_⟩ := RedLog.mem_pool.mp hp
    have hq := hu.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le b 1))
    have ht := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p)
      (by exact_mod_cast hq : (p:ℝ) ≤ 2^b)
    rw [Real.log_pow] at ht
    unfold g
    exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2/p)).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2*b*Real.log 2)
  apply le_trans _ ((recip_log hk h).trans h₂)
  unfold cash
  field_simp
  <;> nlinarith

end
end Central
namespace Central
open Finset Sift SplitSieve Bilinear Straight Joint
open RootMoment (drift bias)
open MainWeight (root Fine)
open Bands (span' threshold)
open scoped Classical
noncomputable section
variable {P S B T : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A b c l N U J : ℕ}
variable {u v t h δ : ℝ}

theorem prime_cash (hk : 0 < K) (h : fullBand K b) (he : ¬ dry n K b) :
    3*cash K ≤ ∑ p ∈ primesIn K b, Joint.excess (gauss n) p := by
  have hh : ∑ p ∈ primesIn K b, Joint.excess (gauss n) p =
      (∑ p ∈ primesIn K b, 1/(p:ℝ)) - drift (primesIn K b) n := by
    rw [drift,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hr := (RedLog.mem_pool.mp hp).2.1
    have hv : ¬ DivSum.valid 1 p := by simp [DivSum.valid];omega
    rw [Joint.excess,gauss_eq n (by omega : p%2=1),DivSum.chi,if_neg hv,
      floorAt,if_pos hr,g,RootMoment.bias_eq,RedLog.rate]
    push_cast;ring
  rw [hh]
  unfold dry at he
  linarith only [he,recip_lower hk h]

theorem base_terms (hz : 1 < Z) (hs : S ⊆ ps Z X) (hc : ∀ p ∈ S, X ≤ p*Z) (n : ℕ) :
    (∑ p ∈ S, Joint.excess (gauss n) p)/2 ≤
    part (ps Z X) (gauss n) (Real.log X) - part (ps Z X) (trim (gauss n) S) (Real.log X) := by
  rw [← mul_one ((∑ p ∈ S, Joint.excess (gauss n) p)/2)]
  apply restore (gauss_valid hz X n) hs
  intro p hp T
  have h₁ := ps_pos _ (hs hp)
  have h₂ := (mem_ps.mp (hs hp)).2.1
  have h₃ := Real.log_le_log (by exact_mod_cast h₁ : (0:ℝ)<p) (by exact_mod_cast h₂ : (p:ℝ)≤X)
  have h₄ := Real.log_le_log (by exact_mod_cast h₁.trans_le h₂ : (0:ℝ)<X)
    (by exact_mod_cast hc p hp : (X:ℝ) ≤ p*Z)
  rw [Real.log_mul (by positivity) (by positivity)] at h₄
  rw [erase_part (hs hp),part_start (by omega) _ (sub_nonneg.mpr h₃) (by linarith)]

theorem central_estimate (hk : 0 < K) (hf : Fine K Z) (hn : 8*n+1 ≤ Z^K)
    (hx : 0 < X) (hx' : X ≤ Z^K) (h : fullBand K b) (he : ¬dry n K b)
    (hr : ∀ p ∈ primesIn K b, p ∈ ps Z X ∧ X ≤ p*Z)
    (hc : Joint.cost Z K ≤ cash K/2) : cash K ≤ pred 1 n Z X := by
  have hs : primesIn K b ⊆ ps Z X := fun p hp => (hr p hp).1
  have h₁ := base_terms hf.1 hs (fun p hp => (hr p hp).2) n
  have h₂ := partial_nn hk hf hx hx' (trim_valid (gauss_valid hf.1 X n) (primesIn K b))
    (Real.log_nonneg (by exact_mod_cast hx)) le_rfl
  have h₃ : -Joint.cost Z K ≤ pred 1 n Z X - part (ps Z X) (gauss n) (Real.log X) :=
    (abs_le.mp (pred_error hf hx' hx hn 1)).1
  linarith only [prime_cash hk h he,h₁,h₂,h₃,hc]

end
end Central

end A262954
