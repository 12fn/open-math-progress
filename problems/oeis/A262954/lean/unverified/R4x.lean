import R4w
open OMA.S_oeis_a262954
namespace A262954
namespace RedCut
open RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

def floorWeight (K : ℕ) := (1/(4*(K:ℝ)))^(2*K)

theorem floor_pos (hk : 0 < K) : 0 < floorWeight K := by unfold floorWeight; positivity

theorem part_floor (hk : 0 < K) (hf : MainWeight.Fine K Z) (hm : 0 < M)
    (hy : M ≤ Z^K) (hs : S ⊆ pool Z M) (h : 0 ≤ t) (ht : t ≤ Real.log M) (n : ℕ) :
    floorWeight K ≤ part S (negRate n) t := by
  obtain ⟨hz,hl,hb,_⟩ := hf
  have hu : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hv := hs.trans (pool_sub ..)
  have ht' := log_bound hm hy
  have he := red_valid hs n
  have hp : 0 < Real.log Z := by linarith
  have hx := loss_le (by omega : 0 < Z) hl hm hu he ht'
  have h₁ : Straight.budget K ≤ Real.log Z*(1/(4*(K:ℝ)))^(2*K)/4 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ) < 4),
      le_div_iff₀ (by positivity)]
    linarith only [hb]
  have hw := part_steps (by omega : 0 < Z) hp hm hu he (2*K) (hx.trans h₁) h ht
    (ht.trans ht') (by push_cast; linarith)
  rw [part,restrict_sum hv] at hw
  exact hw

theorem part_insert (hp : p ∉ S) (a : ℕ → ℝ) (t : ℝ) :
    part (insert p S) a t = part S a t + a p * part S a (t-Real.log p) := by
  rw [part,remove (mem_insert_self p S),erase_insert hp,part,part,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have he : p ∉ d := fun h => hp (mem_powerset.mp hd h)
  simp only [cut,height,sum_insert he,le_sub_iff_add_le']
  ring

theorem part_upper (hk : 0 < K) (hf : MainWeight.Fine K Z) (hm : 0 < M)
    (hy : M ≤ Z^K) (hs : S ⊆ pool Z M) (ht : t ≤ Real.log M) (n : ℕ) :
    part S (negRate n) t ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => by_cases h : 0 ≤ t <;> simp [part,w,height,cut,h]
  | @insert p S hp ih =>
    have hv := (insert_subset_iff.mp hs).2
    have hl := Real.log_nonneg (by exact_mod_cast (mem_pool.mp (hs (mem_insert_self p S))).1.pos :
      (1:ℝ) ≤ p)
    rw [part_insert hp]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (show negRate n p ≤ 0 by unfold negRate rate; exact neg_nonpos.mpr (by positivity))
      (prefix_lower hk hf hm hy hv ((sub_le_self t hl).trans ht) n))).trans (ih hv)

theorem part_expand (S : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ) :
    part S (a+c) t = ∑ d ∈ S.powerset, w c d * part (S \ d) a (t-height d) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp [part,w,height]
  | @insert p S hp ih =>
    rw [part_insert hp,Pi.add_apply,ih,ih,add_mul,mul_sum,mul_sum,
      sum_powerset_insert hp,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have he : p ∉ d := fun h => hp (mem_powerset.mp hd h)
    have he' : p ∉ S \ d := fun h => hp (mem_sdiff.mp h).1
    have h₁ : insert p S \ d = insert p (S \ d) := by
      ext x
      by_cases h : x = p <;> simp [h,he]
    have h₂ : insert p S \ insert p d = S \ d := by
      ext x
      by_cases h : x = p <;> simp [h,hp]
    rw [h₁,h₂,part_insert he',height,height,sum_insert he,w,w,prod_insert he,
      sub_add_eq_sub_sub,sub_right_comm t (Real.log p)]
    ring


def smallPool (n Z : ℕ) := (RedLog.pool Z (8*n+1)).filter fun p => p ≤ Nat.sqrt (8*n+1)
def Covers (n Z : ℕ) (S : Finset ℕ) := smallPool n Z ⊆ S ∧ S ⊆ pool Z (8*n+1)
def hits (n i : ℕ) (S : Finset ℕ) := S.filter fun p => p ∣ Sift.residual n i

theorem covers_small (n Z : ℕ) : Covers n Z (smallPool n Z) := ⟨Subset.refl _,filter_subset ..⟩

theorem pair_le (hp : p ∈ factors n Z i) (hq : q ∈ factors n Z i) (he : p ≠ q) :
    p*q ≤ 8*n+1 := by
  obtain ⟨hp,h₁⟩ := mem_filter.mp hp
  obtain ⟨hq,h₂⟩ := mem_filter.mp hq
  have hc := (Nat.coprime_primes (mem_pool.mp hp).1 (mem_pool.mp hq).1).mpr he
  exact (Nat.le_of_dvd (res_pos n i) (hc.mul_dvd_of_dvd_of_dvd h₁ h₂)).trans (residual_le ..)

theorem miss_hit (hs : Covers n Z S) (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hf : ¬∃ y, P n (point n i) y) : (hits n i S).Nonempty := by
  obtain ⟨p,hp,q,hq,h⟩ := one_lt_card.mp (factors_many hn hi hf)
  have he := pair_le hp hq h
  rcases le_total p q with hh|hh
  · obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    exact ⟨p,mem_filter.mpr ⟨hs.1 (mem_filter.mpr ⟨hp,
      Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ hh).trans he)⟩),h₁⟩⟩
  obtain ⟨hq,h₁⟩ := mem_filter.mp hq
  exact ⟨q,mem_filter.mpr ⟨hs.1 (mem_filter.mpr ⟨hq,
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_right _ hh).trans he)⟩),h₁⟩⟩

end
end RedCut


end A262954
