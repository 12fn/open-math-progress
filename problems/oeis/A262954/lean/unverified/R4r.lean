import R4q
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d e : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}

theorem area_insert (hp : p ∉ S) (a : ℕ → ℝ) (t : ℝ) :
    area (insert p S) a t = area S a t + a p * area S a (t-Real.log p) := by
  rw [area,remove (mem_insert_self p S),erase_insert hp,area,area,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have he : p ∉ d := fun h => hp (mem_powerset.mp hd h)
  simp only [ramp,height,sum_insert he,sub_add_eq_sub_sub]
  ring

theorem area_expand (S : Finset ℕ) (a c : ℕ → ℝ) (t : ℝ) :
    area S (a+c) t = ∑ d ∈ S.powerset, w c d * area (S \ d) a (t-height d) := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp [area,w,height]
  | @insert p S hp ih =>
    rw [area_insert hp,Pi.add_apply,ih,ih,add_mul,mul_sum,mul_sum,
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
    rw [h₁,h₂,area_insert he',height,height,sum_insert he,w,w,prod_insert he,
      sub_add_eq_sub_sub,sub_right_comm t (Real.log p)]
    ring


def localDiff (n i p : ℕ) : ℝ := rate n p - if p ∣ Sift.residual n i then 1 else 0
def amp (n Z : ℕ) (d : Finset ℕ) :=
  area (pool Z (8*n+1) \ d) (negRate n) (scale n-height d)
def support (n Z : ℕ) :=
  ((pool Z (8*n+1)).powerset.erase ∅).filter fun d => height d ≤ scale n

theorem score_eq (n Z i : ℕ) :
    score n Z i = area (pool Z (8*n+1)) (negRate n+localDiff n i) (scale n) := by
  have hs : factors n Z i ⊆ pool Z (8*n+1) := filter_subset ..
  unfold score test area
  rw [← restrict_sum hs]
  refine sum_congr rfl fun d hd => congrArg (· * ramp (scale n) d) ?_
  refine prod_congr rfl fun p hp => ?_
  have hu := mem_powerset.mp hd hp
  simp only [restrict,factors,mem_filter,hu,true_and,mu,Pi.add_apply,negRate,localDiff]
  split <;> ring

theorem amp_zero (hn : scale n ≤ height d) (Z : ℕ) : amp n Z d = 0 := by
  refine sum_eq_zero fun e he => ?_
  have hs : e ⊆ ps Z (8*n+1) :=
    (mem_powerset.mp he).trans (sdiff_subset.trans (pool_sub ..))
  have hu := height_nn ps_pos (mem_powerset.mpr hs)
  rw [ramp,max_eq_right (by linarith),mul_zero]

theorem center_eq (n Z i : ℕ) :
    centered n Z i = ∑ d ∈ support n Z, w (localDiff n i) d * amp n Z d := by
  rw [centered,score_eq,area_expand,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _))]
  simp only [w,prod_empty,one_mul,sdiff_empty,height,sum_empty,sub_zero,model,add_sub_cancel_left]
  symm
  apply sum_subset (filter_subset ..)
  intro d hd he
  have h : scale n < height d := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hd,h⟩)
  rw [amp_zero h.le,mul_zero]


theorem support_mem : d ∈ support n Z ↔
    d ≠ ∅ ∧ d ⊆ pool Z (8*n+1) ∧ height d ≤ scale n := by
  simp only [support,mem_filter,mem_erase,mem_powerset,and_assoc]

theorem support_ps (hd : d ∈ support n Z) : d ⊆ ps Z (8*n+1) :=
  (support_mem.mp hd).2.1.trans (pool_sub ..)

theorem support_lt (hd : d ∈ support n Z) : Z < modulus d := by
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr (support_mem.mp hd).1
  exact (mem_ps.mp (support_ps hd hp)).1.trans_le
    (Nat.le_of_dvd (mod_val (support_ps hd)) (dvd_prod_of_mem (fun x => x) hp))

theorem support_le (hd : d ∈ support n Z) : modulus d ≤ 8*n+1 := by
  have hs := support_ps hd
  have ht := (support_mem.mp hd).2.2
  rw [mod_height hs,scale,Real.log_le_log_iff (by exact_mod_cast mod_val hs)
    (by positivity)] at ht
  exact_mod_cast ht

theorem amp_bounds (g : Range n Z H K) (hd : d ∈ support n Z) :
    min (Real.log Z) (scale n-height d) ≤ amp n Z d ∧ amp n Z d ≤ scale n-height d := by
  have ht := sub_nonneg.mpr (support_mem.mp hd).2.2
  have hu := sub_le_self (scale n) (height_nn ps_pos (mem_powerset.mpr (support_ps hd)))
  exact ⟨area_floor g.pos g.fine (by omega) g.upper sdiff_subset ht hu n,
    area_ceiling g.pos g.fine (by omega) g.upper sdiff_subset ht hu n⟩

theorem amp_abs (g : Range n Z H K) (hd : d ∈ support n Z) :
    |amp n Z d| ≤ scale n := by
  obtain ⟨hl,hu⟩ := amp_bounds g hd
  have hh := le_min ((by norm_num : (0:ℝ) ≤ 1).trans g.fine.2.1)
    (sub_nonneg.mpr (support_mem.mp hd).2.2)
  rw [abs_of_nonneg (hh.trans hl)]
  exact hu.trans (sub_le_self _ (height_nn ps_pos (mem_powerset.mpr (support_ps hd))))

end
end RedLog


end A262954
