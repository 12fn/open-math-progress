import R6z
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}

def mark (p : ℕ) (t : ℝ) (d : Finset ℕ) :=
  if p ∈ d then cut t (height d)/(d.card:ℝ) else 0

theorem marked (ht : 0 ≤ t) (P : Finset ℕ) (a : ℕ → ℝ) :
    part P a t - 1 = ∑ d ∈ P.powerset, w a d/(d.card+1:ℝ) *
      ∑ p ∈ P \ d with Real.log (p:ℕ) ≤ t-height d, a p := by
  have he (d : Finset ℕ) (hd : d ∈ P.powerset) :
      w a d * cut t (height d) - (if d=∅ then 1 else 0) = ∑ p ∈ P, w a d * mark p t d := by
    unfold mark
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powerset.mp hd),sum_const,nsmul_eq_mul]
    by_cases h : d=∅
    · simp [h,w,cut,height,ht]
    have hh : (d.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    rw [if_neg h]
    field_simp
    ring
  have hh : (1:ℝ) = ∑ d ∈ P.powerset, if d=∅ then 1 else 0 := by simp
  conv_lhs => rw [part,hh,← sum_sub_distrib,sum_congr rfl he,sum_comm]
  have hl (d : Finset ℕ) : ∑ p ∈ P \ d with Real.log (p:ℕ) ≤ t-height d, a p =
      ∑ p ∈ P, if p ∈ d then 0 else a p * cut (t-height d) (Real.log p) := by
    rw [show P \ d = P.filter (· ∉ d) by ext; simp,filter_filter,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ d <;> simp [hp,cut]
  simp_rw [hl,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hs : (P.erase p).powerset ⊆ P.powerset := powerset_mono.mpr (erase_subset ..)
  rw [remove hp a (mark p t),← sum_subset hs]
  · refine sum_congr rfl fun d hd => ?_
    have h : p ∉ d := fun h => notMem_erase p _ (mem_powerset.mp hd h)
    simp only [mark,h,if_false,mem_insert_self,if_true,height,sum_insert h,cut,le_sub_iff_add_le,
      card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    ring
  intro d hd hx
  have h : p ∈ d := by
    by_contra he
    exact hx (mem_powerset.mpr (subset_erase.mpr ⟨mem_powerset.mp hd,he⟩))
  simp [h]

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}

theorem remove_some (ha : ∀ p ∈ P, |a p| ≤ δ) (he : 0 ≤ δ)
    (hb : ∀ t : ℝ, |∑ p ∈ P with Real.log (p:ℕ) ≤ t, a p| ≤ δ)
    (hs : S ⊆ P) (t : ℝ) :
    |∑ p ∈ P \ S with Real.log (p:ℕ) ≤ t, a p| ≤ (S.card+1:ℝ)*δ := by
  rw [sum_filter,sum_sdiff_eq_sub hs,add_mul,one_mul,add_comm]
  apply (abs_sub ..).trans
  refine add_le_add (by rw [← sum_filter]; exact hb _) ?_
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b := ∑ _p ∈ S, δ)
  · exact sum_le_sum fun p hp => by split; exact ha p (hs hp); simpa
  simp

theorem marked_le (ha : ∀ p ∈ P, |a p| ≤ δ) (he : 0 ≤ δ)
    (hb : ∀ t : ℝ, |∑ p ∈ P with Real.log (p:ℕ) ≤ t, a p| ≤ δ)
    (ht : 0 ≤ t) : |part P a t - 1| ≤ V P a * δ := by
  rw [marked ht,V,sum_mul]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < (d.card+1:ℝ))]
  apply (mul_le_mul_of_nonneg_left (remove_some ha he hb (mem_powerset.mp hd) _)
    (by positivity : 0 ≤ |w a d|/(d.card+1:ℝ))).trans
  field_simp
  exact le_rfl

theorem ps_log (Z X : ℕ) (v : ℝ) :
    {p ∈ ps Z X | Real.log (p:ℕ) ≤ v} = ps Z (min X ⌊Real.exp v⌋₊) := by
  ext p
  by_cases hp : 0 < p
  · simp only [mem_filter,mem_ps,Real.log_le_iff_le_exp (by exact_mod_cast hp : (0:ℝ) < p),
      Nat.le_floor_iff (Real.exp_pos v).le,le_min_iff]
    tauto
  simp only [mem_filter,mem_ps]
  omega

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}

def cf (c n d : ℕ) : ℝ := Short.single c n d

theorem cf_eq (c n : ℕ) (ho : p%2=1) :
    cf c n p = (chi c p:ℝ)*(blocked n p).card/p := by
  simp [cf,Short.single,ho]

theorem abs_cf (c n : ℕ) (ho : p%2=1) :
    |cf c n p| = |gauss n p| := by
  rw [cf_eq _ _ ho,abs_gauss n ho,abs_div,abs_mul,show |(chi c p:ℝ)| = 1 by
    unfold chi; split <;> norm_num,one_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]

theorem cf_model (hz : 1 < Z) (hp : p ∈ ps Z X) (n : ℕ) :
    |cf 2 n p - Eight.model p| = excess (gauss n) p := by
  have hm := (mem_ps.mp hp).1
  have ho := (mem_ps.mp hp).2.2.eq_two_or_odd.resolve_left (by omega)
  have hn := e_nn (gauss_valid hz X n) hp
  rw [cf_eq _ _ ho,excess,gauss_eq n ho,Eight.model]
  rw [excess,gauss_eq n ho] at hn
  unfold floorAt g chi DivSum.valid Eight.symb at *
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h
  · norm_num [h,show p%4=1 by omega] at hn ⊢
    exact hn
  · norm_num [h,show p%4=3 by omega] at hn ⊢
    simp only [div_eq_mul_inv] at hn ⊢
    rw [abs_of_nonpos (by linarith)]; ring
  · norm_num [h,show p%4=1 by omega] at hn ⊢
    simp only [div_eq_mul_inv] at hn ⊢
    rw [abs_of_nonpos (by linarith)]; ring
  · norm_num [h,show p%4=3 by omega] at hn ⊢
    simp only [div_eq_mul_inv] at hn ⊢
    rw [abs_of_nonneg (by linarith)]; ring

end
end Joint

end A262954
