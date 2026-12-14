import R6ba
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
open RootMoment (Grid coef coef_pos major var_nn var_max)
variable {P₀ Q : ℕ}
def costK (K k : ℕ) := 64*coef k*(100*(K:ℝ))^(2*k)

theorem rare (hk : 0 < K) (hg : Grid Q U (2*k)) (hp : 0 < P₀) (hs : S ⊆ RedLog.pool P₀ Q)
    (ht : T ⊆ range U) (he : ∀ n ∈ T, cash K ≤ drift S n) :
    T.card * (P₀:ℝ)^k ≤ costK K k * U := by
  have h₁ : S ⊆ primes Q := by
    rw [Uniform.pool_sdiff] at hs; exact hs.trans sdiff_subset
  have h₂ : S ⊆ Ioc P₀ Q := by
    intro p h
    obtain ⟨_,_,ha,hb⟩ := RedLog.mem_pool.mp (hs h)
    exact mem_Ioc.mpr ⟨hb,ha⟩
  have hl : ∑ _n ∈ T, cash K^(2*k) ≤ ∑ n ∈ range U, drift S n^(2*k) := by
    apply (sum_le_sum fun n hn => pow_le_pow_left₀ (by unfold cash; positivity) (he n hn) (2*k)).trans
    exact sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => (even_two_mul k).pow_nonneg _
  have ha := (hl.trans (major hg h₁)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (var_nn _) (var_max hp h₂) k)
    (mul_nonneg (by positivity) (coef_pos _).le))
  rw [sum_const,nsmul_eq_mul,div_pow,one_pow,← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity)] at ha
  rw [cash,div_pow,one_pow,
    ← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ha
  exact ha.trans_eq (by unfold costK; ring)


def price (K : ℕ) := ⌈costK K 1⌉₊
def bad (K X : ℕ) := (range (X+1)).filter fun n => dry n K (index n)

theorem price_le (hk : 0 < K) {T : Finset ℕ} (ht : ∀ n ∈ T, index n=b ∧ dry n K b) :
    T.card ≤ price K * 2^(b+depth K b+2) := by
  have h₁ : Grid (upper b) (2^(2*b+2)) (2*1) := by
    refine ⟨by positivity,?_⟩
    rw [upper,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : T ⊆ range (2^(2*b+2)) := by
    intro n hn
    rw [mem_range,← (ht n hn).1]; exact nupper _
  have hv := rare hk h₁ (by unfold lower;positivity : 0 < lower K b) (Subset.refl _)
    h₂ (fun n hn => (ht n hn).2)
  rw [pow_one] at hv
  have hh := hv.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (costK K 1)) (by positivity))
  have hc : T.card * lower K b ≤ price K * 2^(2*b+2) := by unfold price;exact_mod_cast hh
  apply Nat.le_of_mul_le_mul_right _ (by unfold lower; positivity : 0 < lower K b)
  apply hc.trans
  rw [lower,mul_assoc,← pow_add,show b+depth K b+2+(b-depth K b)=2*b+2 by
    have : depth K b ≤ b := Nat.div_le_self ..;omega]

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

theorem index_mono : Monotone index := by
  intro a b h
  exact Nat.log_mono_right (Nat.sqrt_le_sqrt (by omega : 8*a+1 ≤ 8*b+1))

theorem geometric (b : ℕ) : ∑ j ∈ range b, (2:ℕ)^j ≤ 2^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ,pow_succ];omega

theorem sum_price (hk : 0 < K) (X : ℕ) :
    (bad K X).card ≤ price K * 2^(index X+depth K (index X)+3) := by
  let b := index X
  have h₁ (n) (hn : n ∈ bad K X) : index n ∈ range (b+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (index_mono (Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp hn).1))))
  have h₂ (i) (hi : i ∈ range (b+1)) :
      #{n ∈ bad K X | index n=i} ≤ price K * (2^(depth K b+2)*2^i) := by
    apply (price_le hk (b:=i) (fun n hn => by
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      exact ⟨he,he ▸ (mem_filter.mp hn).2⟩)).trans
    have hd : depth K i ≤ depth K b := Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hh := sum_le_sum h₂
  rw [sum_card_fiberwise_eq_card_filter _ _ index,filter_true_of_mem h₁,← mul_sum,← mul_sum] at hh
  apply hh.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (geometric (b+1)))).trans
  rw [← pow_add,show depth K b+2+(b+1)=index X+depth K (index X)+3 by unfold b;omega]

theorem converse (hx : 0 < X) :
    2^(2*index X-4) ≤ X := by
  by_cases h : 2*index X ≤ 4
  · rw [Nat.sub_eq_zero_of_le h,pow_zero];exact hx
  have hh := (Nat.pow_le_pow_left (bspec X).1 2).trans
    (show root X^2 ≤ 8*X+1 by rw [sq];exact Nat.sqrt_le _)
  rw [← pow_mul,mul_comm] at hh
  apply Nat.le_of_mul_le_mul_left _ (by decide : (0:ℕ) < 2^4)
  rw [← pow_add,Nat.add_sub_of_le (by omega)]
  omega

theorem exceptional (hl : 0 < l) (hk : l ≤ K) :
    ∃ X₀, ∀ X ≥ X₀, (bad K X).card^(2*l) ≤ X^(l+1) := by
  let a := price K
  let b := 2*l*(a+3)+4*(l+1)
  refine ⟨2^(2*b),?_⟩
  intro X hx
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hb : b ≤ index X := by
    apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_sqrt.mpr
    rw [← sq,← pow_mul,mul_comm b]
    omega
  have hd : 2*l*depth K (index X) ≤ index X :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)).trans (Nat.mul_div_le ..)
  have hh := (sum_price (hl.trans_le hk) X).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=a)).le)
  rw [← pow_add] at hh
  apply (Nat.pow_le_pow_left hh (2*l)).trans
  apply le_trans _ (Nat.pow_le_pow_left (converse hp) (l+1))
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h₀ : 4 ≤ 2*index X := by unfold b at hb; nlinarith
  have he := congrArg (· * (l+1)) (Nat.sub_add_cancel h₀)
  unfold b at hb
  linarith only [hb,he,hd]

end
end Central

end A262954
