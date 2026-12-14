import R4o
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d e : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}

def rate (n p : ℕ) : ℝ := (blocked n p).card / (p:ℝ)
def negRate (n p : ℕ) : ℝ := -rate n p
def restrict (S : Finset ℕ) (a : ℕ → ℝ) (p : ℕ) := if p ∈ S then a p else 0
def model (n Z : ℕ) := area (pool Z (8*n+1)) (negRate n) (scale n)
def centered (n Z i : ℕ) := score n Z i - model n Z

theorem pool_sub (Z M : ℕ) : pool Z M ⊆ ps Z M := by
  intro p hp
  obtain ⟨ht,_,hl,hz⟩ := mem_pool.mp hp
  exact mem_ps.mpr ⟨hz,hl,ht⟩

theorem red_valid (hs : S ⊆ pool Z M) (n : ℕ) :
    Straight.Valid Z M (restrict S (negRate n)) := by
  intro p _
  rw [restrict]
  split
  next hp =>
    obtain ⟨ht,hr,_⟩ := mem_pool.mp (hs hp)
    have he := bad_roots ht hr n
    rw [negRate,rate,abs_neg,abs_of_nonneg (by positivity),if_pos hr,g]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show (blocked n p).card ≤ 4 by omega))
      (by positivity),neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity))⟩
  rw [abs_zero]
  refine ⟨by positivity,neg_nonpos.mpr ?_⟩
  unfold g
  split <;> positivity

theorem restrict_sum (hs : S ⊆ T) (a : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    (∑ d ∈ T.powerset, w (restrict S a) d * f d) =
      ∑ d ∈ S.powerset, w a d * f d := by
  rw [← sum_subset (powerset_mono.mpr hs)]
  · refine sum_congr rfl fun d hd => congrArg (·*f d) ?_
    exact prod_congr rfl fun p hp => if_pos (mem_powerset.mp hd hp)
  intro d _ hd
  obtain ⟨p,hp,he⟩ := not_subset.mp (mt mem_powerset.mpr hd)
  rw [w,prod_eq_zero hp (if_neg he),zero_mul]

theorem log_bound (hx : 0 < X) (hy : X ≤ Z^K) : Real.log X ≤ (K:ℝ)*Real.log Z := by
  have hh := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < X)
    (by exact_mod_cast hy : (X:ℝ) ≤ ↑(Z^K))
  rwa [Nat.cast_pow,Real.log_pow] at hh


theorem prefix_lower (hk : 0 < K) (hf : MainWeight.Fine K Z) (hm : 0 < M)
    (hy : M ≤ Z^K) (hs : S ⊆ pool Z M) (ht : t ≤ Real.log M) (n : ℕ) :
    0 ≤ part S (negRate n) t := by
  obtain ⟨hz,hl,hb,_⟩ := hf
  have hu : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hv := hs.trans (pool_sub ..)
  rcases lt_or_ge t 0 with h|h
  · rw [part_neg (fun p hp => ps_pos p (hv hp)) _ h]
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
  exact le_trans (by positivity) hw

theorem area_start (hz : 0 < Z) (hs : S ⊆ pool Z M)
    (ht : 0 ≤ t) (hu : t ≤ Real.log Z) (a : ℕ → ℝ) : area S a t = t := by
  have hv := hs.trans (pool_sub ..)
  have he : area (ps Z M) (restrict S a) 0 = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rw [ramp,max_eq_right (by have := height_nn ps_pos hd; linarith),mul_zero]
  have hq : inside (ps Z M) 0 t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hd
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr (show d ≠ ∅ by
      intro h; simp [h,height] at h₁)
    have ha : Real.log Z < Real.log p := Real.log_lt_log
      (by exact_mod_cast hz) (by exact_mod_cast (mem_ps.mp (mem_powerset.mp hd hp)).1)
    have hc : Real.log p ≤ height d := single_le_sum
      (fun q hq => Real.log_nonneg (by exact_mod_cast ps_pos q (mem_powerset.mp hd hq))) hp
    linarith
  have h := area_step (ps Z M) (restrict S a) ht hq
  rw [he,part_start hz _ le_rfl (ht.trans hu),sub_zero,sub_zero,mul_one,area,restrict_sum hv] at h
  exact h


theorem area_floor (hk : 0 < K) (hf : MainWeight.Fine K Z) (hm : 0 < M)
    (hy : M ≤ Z^K) (hs : S ⊆ pool Z M) (ht : 0 ≤ t) (hu : t ≤ Real.log M) (n : ℕ) :
    min (Real.log Z) t ≤ area S (negRate n) t := by
  have hz := hf.1
  have he : 0 ≤ min (Real.log Z) t := le_min ((by norm_num : (0:ℝ) ≤ 1).trans hf.2.1) ht
  have hw := area_lower S (negRate n) (min_le_right (Real.log Z) t) (b:=0)
    fun _ _ hv => prefix_lower hk hf hm hy hs (hv.trans hu) n
  rw [area_start (by omega) hs he (min_le_left ..),mul_zero] at hw
  exact sub_nonneg.mp hw

theorem area_nn (hk : 0 < K) (hf : MainWeight.Fine K Z) (hm : 0 < M)
    (hy : M ≤ Z^K) (hs : S ⊆ pool Z M) (ht : t ≤ Real.log M) (n : ℕ) :
    0 ≤ area S (negRate n) t := by
  rcases le_total 0 t with h|h
  · exact (le_min ((by norm_num : (0:ℝ) ≤ 1).trans hf.2.1) h).trans
      (area_floor hk hf hm hy hs h ht n)
  have hv := hs.trans (pool_sub ..)
  refine sum_nonneg fun d hd => ?_
  have ha := height_nn (fun p hp => ps_pos p (hv hp)) hd
  rw [ramp,max_eq_right (sub_nonpos.mpr (h.trans ha)),mul_zero]

theorem area_delete (hp : p ∈ S) (n : ℕ) (t : ℝ) :
    area S (negRate n) t = area (S.erase p) (negRate n) t -
      rate n p * area (S.erase p) (negRate n) (t-Real.log p) := by
  rw [area,remove hp,area,area,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have he : p ∉ d := fun h => (notMem_erase p S) (mem_powerset.mp hd h)
  simp only [ramp,height,sum_insert he,sub_add_eq_sub_sub,negRate]
  ring

theorem area_ceiling (hk : 0 < K) (hf : MainWeight.Fine K Z) (hm : 0 < M)
    (hy : M ≤ Z^K) (hs : S ⊆ pool Z M) (ht : 0 ≤ t) (hu : t ≤ Real.log M) (n : ℕ) :
    area S (negRate n) t ≤ t := by
  induction S using Finset.induction_on with
  | empty => simp [area,w,ramp,height,ht]
  | @insert p S hp ih =>
    have hv := (insert_subset_iff.mp hs).2
    have hl := Real.log_nonneg (by exact_mod_cast (mem_pool.mp (hs (mem_insert_self p S))).1.pos :
      (1:ℝ) ≤ p)
    rw [area_delete (mem_insert_self p S),erase_insert hp]
    exact (sub_le_self _ (mul_nonneg (by unfold rate; positivity)
      (area_nn hk hf hm hy hv ((sub_le_self t hl).trans hu) n))).trans (ih hv)


theorem scale_nn (n : ℕ) : 0 ≤ scale n :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8*n+1 by omega))

theorem model_bounds (hk : 0 < K) (hg : MainWeight.Fine K Z) (hz : Z ≤ 8*n+1)
    (hy : 8*n+1 ≤ Z^K) : Real.log Z ≤ model n Z ∧ model n Z ≤ scale n := by
  have he := area_floor hk hg (by omega) hy (Subset.refl _) (scale_nn n) le_rfl n
  have hl : Real.log Z ≤ scale n := Real.log_le_log
    (by exact_mod_cast (show 0 < Z from lt_trans Nat.zero_lt_one hg.1)) (by exact_mod_cast hz)
  rw [min_eq_left hl] at he
  exact ⟨he,area_ceiling hk hg (by omega) hy (Subset.refl _) (scale_nn n) le_rfl n⟩

theorem abs_centered (hk : 0 < K) (hg : MainWeight.Fine K Z) (hz : Z ≤ 8*n+1)
    (hy : 8*n+1 ≤ Z^K) (i : ℕ) : |centered n Z i| ≤ scale n := by
  obtain ⟨ha,hb⟩ := model_bounds hk hg hz hy
  obtain ⟨hc,hd⟩ := score_bounds n Z i
  rw [centered,abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,hg.2.1]

end
end RedLog


end A262954
