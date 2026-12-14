import Acoupon
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def palette (n : ℕ) := range (2^n)
def cutoff (n : ℕ) := n * 2^n
noncomputable def reward (n : ℕ) := (n:ℝ)*Real.log 2 - Real.log (64*n)
def SmallClasses (n : ℕ) (F : ℕ → Finset ℕ) :=
  Sep (palette n) F ∧ ∀ i ∈ palette n, mass (F i) ≤ reward n

lemma palette_card (n : ℕ) : (palette n).card = 2^n := card_range _

lemma cutoff_bar (n : ℕ) : cutoff n ≤ 2^(2*n) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

lemma cutoff_mono : Monotone cutoff := by
  intro n m h
  unfold cutoff
  gcongr
  norm_num

lemma reward_exp {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-reward n) = 64*n / (2:ℝ)^n := by
  unfold reward
  rw [neg_sub,Real.exp_sub,Real.exp_log (by positivity),Real.exp_nat_mul,Real.exp_log (by norm_num)]

lemma coupon_decay {n R : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ R) (hR : R ≤ cutoff n) :
    (2:ℝ)^n * Real.exp (-Real.exp (-reward n))^(2^n-1:ℕ) ≤ 1 / (R:ℝ)^10 := by
  have hl : Real.log R ≤ (2:ℝ)*n := by
    have hh := Real.log_le_log (by positivity : 0 < (R:ℝ))
      (by exact_mod_cast hR.trans (cutoff_bar n) : (R:ℝ) ≤ (2:ℝ)^(2*n))
    rw [Real.log_pow] at hh
    push_cast at hh
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  have hp : (2:ℝ) ≤ 2^n := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hu : 32*(n:ℝ) ≤ ((2^n-1:ℕ):ℝ)*Real.exp (-reward n) := by
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      reward_exp hn,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,
    Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hu,hl,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]

lemma mass_union_le (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  have he : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := sum_union_inter
  linarith [mass_nonneg (S ∩ T)]

lemma mass_biUnion_le (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    mass (S.biUnion F) ≤ ∑ i ∈ S, mass (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (mass_union_le ..).trans (add_le_add_right ih _)

open scoped Classical in
noncomputable def allBut (n R Y : ℕ) (F : ℕ → Finset ℕ) (i : ℕ) :=
  (Icc 3 (Y / levelR R ^ 1000)).filter fun m =>
    Squarefree m ∧ Hits ((palette n).erase i) F m.primeFactors

noncomputable def saturated (n R Y : ℕ) (F : ℕ → Finset ℕ) :=
  (palette n).biUnion (allBut n R Y F)

lemma saturated_sub (n R Y : ℕ) (F : ℕ → Finset ℕ) :
    saturated n R Y F ⊆ Icc 3 (Y / levelR R ^ 1000) := by
  classical
  intro m hm
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hm
  exact (mem_filter.mp h).1

lemma saturated_mass {n R Y : ℕ} {F : ℕ → Finset ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ R) (hR : R ≤ cutoff n) (hy : Y ≤ sizeR R)
    (hX : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R)) (hf : SmallClasses n F) :
    (∑ m ∈ saturated n R Y F, (m:ℝ)⁻¹) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  classical
  let X := sizeR R
  have h (i : ℕ) (hi : i ∈ palette n) : mass (allBut n R Y F i) ≤
      Real.exp (-Real.exp (-reward n))^(2^n-1:ℕ) * subsetSum (Nat.primesLE X) := by
    have hc : ((palette n).erase i).card = 2^n-1 := by rw [card_erase_of_mem hi,palette_card]
    rw [← hc,mass]
    simp only [one_div]
    apply coupon_numbers (F := F)
    · intro j hj k hk
      exact hf.1 j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    · exact fun j hj => hf.2 j (mem_of_mem_erase hj)
    · intro m hm
      obtain ⟨hmem,hs,hh⟩ := mem_filter.mp hm
      exact ⟨hs,((mem_Icc.mp hmem).2.trans (Nat.div_le_self ..)).trans hy,hh⟩
  have hu := (mass_biUnion_le (palette n) (allBut n R Y F)).trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,palette_card,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc] at hu
  have hu' := hu.trans (mul_le_mul (coupon_decay hn hr hR) (subsetSum_size hX hl)
    (subsetSum_nonneg _) (by positivity))
  unfold mass at hu'
  simp only [one_div] at hu'
  exact hu'.trans (le_of_eq (by ring))

#print axioms saturated_mass
