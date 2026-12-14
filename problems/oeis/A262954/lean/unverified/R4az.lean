import R4ay
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}
open RedLog (pool mem_pool pool_sub)
open Straight (ps w)
open ArithmeticFunction

open Straight (area area_step inside mod_height mod_val)
open RedLog (negRate)

theorem cutoff_inter (hs : S ⊆ pool 3 M) (hx : 0 < X) (a : ℕ → ℝ) :
    area S a (Real.log X) = area (S ∩ pool 3 X) a (Real.log X) := by
  symm
  apply sum_subset (powerset_mono.mpr inter_subset_left)
  intro d hd h
  have he := mem_powerset.mp hd
  have hu := (he.trans hs).trans (pool_sub ..)
  have hv := mod_val hu
  have ht : X < modulus d := by
    by_contra! hl
    apply h
    refine mem_powerset.mpr (subset_inter he fun p hp => ?_)
    obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp (hs (he hp))
    exact mem_pool.mpr ⟨ha,hb,(Nat.le_of_dvd hv
      (dvd_prod_of_mem (fun x => x) hp)).trans hl,hc⟩
  rw [ramp,mod_height hu,max_eq_right (sub_nonpos.mpr
    (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast ht.le))),mul_zero]

theorem suitable_restrict (h : Suitable 3 X r) (S : Finset ℕ) :
    Suitable 3 X (RedLog.restrict S r) := by
  intro p hp
  rw [RedLog.restrict]
  split
  · exact h p hp
  exact .inl rfl

theorem restrict_area (n X : ℕ) (S : Finset ℕ) (t : ℝ) :
    area (pool 3 X) (factor (RedLog.restrict S (roots n 3))) t =
      area (S ∩ pool 3 X) (negRate n) t := by
  unfold area
  rw [← RedLog.restrict_sum (inter_subset_right : S ∩ pool 3 X ⊆ pool 3 X)]
  refine sum_congr rfl fun d hd => congrArg (· * ramp t d) ?_
  refine prod_congr rfl fun p hp => ?_
  have hu := mem_powerset.mp hd hp
  by_cases he : p ∈ S
  · simpa only [RedLog.restrict,if_pos he,if_pos (mem_inter.mpr ⟨he,hu⟩),factor] using
      roots_factor n hu
  simp [RedLog.restrict,he,factor]

theorem int_lower (hs : S ⊆ pool 3 M) (hx : 8 ≤ X) (n : ℕ) :
    5/24 ≤ area S (negRate n) (Real.log X) := by
  rw [cutoff_inter hs (by omega : 0 < X),← restrict_area]
  exact area_three hx (suitable_restrict (roots_ok n 3 X) _)


theorem pool_six (hs : S ⊆ pool 3 M) : S ⊆ pool 6 M := by
  intro p hp
  obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp (hs hp)
  exact mem_pool.mpr ⟨ha,hb,hc,by omega⟩

theorem low_exact (hs : S ⊆ pool 3 M) (ht : 0 ≤ t) (hu : t ≤ Real.log 7) (a : ℕ → ℝ) :
    area S a t = t := by
  have he : ∅ ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  rw [area,sum_eq_single_of_mem ∅ he]
  · simp [w,ramp,height,ht]
  intro d hd hd'
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hd'
  have h₁ := (mem_powerset.mp hd).trans (pool_six hs)
  have h₂ := h₁.trans (pool_sub ..)
  have hh : 7 ≤ modulus d := le_trans (show 7 ≤ p from (mem_pool.mp (h₁ hp)).2.2.2)
    (Nat.le_of_dvd (mod_val h₂) (dvd_prod_of_mem (fun x => x) hp))
  rw [ramp,mod_height h₂,max_eq_right (sub_nonpos.mpr
    (hu.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hh)))),mul_zero]


theorem lower_from_two (hs : S ⊆ pool 3 M) (hx : 2 ≤ X) (n : ℕ) :
    5/24 ≤ area S (negRate n) (Real.log X) := by
  have he := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hx : (2:ℝ) ≤ X)
  rcases lt_or_ge X 8 with hl|hl
  · rw [low_exact hs (by linarith [Real.log_two_gt_d9])
      (Real.log_le_log (by positivity) (by exact_mod_cast (show X ≤ 7 by omega)))]
    linarith [Real.log_two_gt_d9]
  exact int_lower hs hl n

theorem between_empty (hs : S ⊆ pool 3 M) (hx : 0 < X)
    (hu : u ≤ Real.log (X+1:ℕ)) : inside S (Real.log X) u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hd
  have he := ((mem_powerset.mp hd).trans hs).trans (pool_sub ..)
  have hv : (0:ℝ) < modulus d := by exact_mod_cast mod_val he
  rw [mod_height he,Real.log_lt_log_iff (by positivity) hv] at h₁
  rw [mod_height he] at h₂
  have hu' := (Real.log_lt_log_iff hv (by positivity)).mp (h₂.trans_le hu)
  have h : X < modulus d := by exact_mod_cast h₁
  have h' : modulus d < X+1 := by exact_mod_cast hu'
  omega

theorem interpolate (hs : S ⊆ pool 3 M) (hx : 2 ≤ X)
    (hl : Real.log X ≤ t) (hu : t ≤ Real.log (X+1:ℕ)) (n : ℕ) :
    5/24 ≤ area S (negRate n) t := by
  have hx' : 0 < X := by omega
  have ha := area_step _ (negRate n) hl (between_empty hs hx' hu)
  rcases le_total 0 (Straight.part S (negRate n) (Real.log X)) with h|h
  · linarith only [ha,mul_nonneg (sub_nonneg.mpr hl) h,lower_from_two hs hx n]
  have hb := area_step _ (negRate n) (hl.trans hu) (between_empty hs hx' le_rfl)
  linarith only [ha,hb,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h,
    lower_from_two hs (show 2 ≤ X+1 by omega) n]


theorem all_lower (hs : S ⊆ pool 3 M) (ht : 0 ≤ t) (n : ℕ) :
    min t (5/24) ≤ area S (negRate n) t := by
  rcases le_total t (Real.log 2) with h|h
  · rw [low_exact hs ht (h.trans (Real.log_le_log (by norm_num) (by norm_num)))]
    exact min_le_left .. 
  have h₂ : (2:ℝ) ≤ Real.exp t := (Real.log_le_iff_le_exp (by norm_num)).mp h
  have hx : 2 ≤ ⌊Real.exp t⌋₊ := Nat.le_floor (by simpa using h₂)
  apply le_trans (min_le_right _ _) (interpolate hs hx ?_ ?_ n)
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (Real.exp_pos _).le)
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (by
    push_cast
    exact (Nat.lt_floor_add_one _).le)

theorem all_nn (hs : S ⊆ pool 3 M) (t : ℝ) (n : ℕ) : 0 ≤ area S (negRate n) t := by
  rcases le_total 0 t with h|h
  · exact (le_min h (by norm_num)).trans (all_lower hs h n)
  apply le_of_eq
  symm
  apply sum_eq_zero
  intro d hd
  have hu := Straight.height_nn Straight.ps_pos (mem_powerset.mpr
    (((mem_powerset.mp hd).trans hs).trans (pool_sub ..)))
  rw [ramp,max_eq_right (sub_nonpos.mpr (h.trans hu)),mul_zero]

theorem all_upper (hs : S ⊆ pool 3 M) (ht : 0 ≤ t) (n : ℕ) :
    area S (negRate n) t ≤ t := by
  induction S using Finset.induction_on with
  | empty => simp [area,w,ramp,height,ht]
  | @insert p S hp ih =>
    have hv := (insert_subset_iff.mp hs).2
    rw [RedLog.area_delete (mem_insert_self p S),erase_insert hp]
    exact (sub_le_self _ (mul_nonneg (by unfold RedLog.rate; positivity)
      (all_nn hv _ n))).trans (ih hv)

end
end Uniform


end A262954
