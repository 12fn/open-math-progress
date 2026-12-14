import R4ab
open OMA.S_oeis_a262954
namespace A262954
namespace PairCut
open RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d b' : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

def marked (S : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ d ∈ S.powerset, (1-(d.card:ℝ))*w a d*cut t (height d)

theorem mark_one (hp : p ∈ S) (a : ℕ → ℝ) (t : ℝ) :
    ∑ d ∈ S.powerset, (if p ∈ d then w a d * cut t (height d) else 0) =
      a p * part (S.erase p) a (t-Real.log p) := by
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p S),← sum_add_distrib]
  rw [part,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have he : p ∉ d := fun h => (notMem_erase p S) (mem_powerset.mp hd h)
  simp only [he,if_false,mem_insert_self,if_true,w,prod_insert he,height,sum_insert he,cut,
    le_sub_iff_add_le']
  ring

theorem marked_eq (S : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    marked S a t = part S a t - ∑ p ∈ S, a p * part (S.erase p) a (t-Real.log p) := by
  have he : ∑ p ∈ S, a p * part (S.erase p) a (t-Real.log p) =
      ∑ p ∈ S, ∑ d ∈ S.powerset, if p ∈ d then w a d * cut t (height d) else 0 :=
    sum_congr rfl fun _ hp => (mark_one hp a t).symm
  rw [marked,part,he,sum_comm (s:=S),← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hd),
    sum_const,nsmul_eq_mul]
  ring

def predicted (n Z : ℕ) := marked (pool Z (8*n+1)) (negRate n) (scale n)

theorem predicted_lower (g : RedLog.Range n Z H K) : floorWeight K ≤ predicted n Z := by
  have he := part_floor g.pos g.fine (by omega) g.upper (Subset.refl _) (scale_nn n) le_rfl n
  rw [predicted,marked_eq]
  apply he.trans
  rw [le_sub_iff_add_le]
  apply add_le_of_nonpos_right
  refine sum_nonpos fun p hp => ?_
  have ht := Real.log_nonneg (by exact_mod_cast (mem_pool.mp hp).1.pos : (1:ℝ) ≤ p)
  exact mul_nonpos_of_nonpos_of_nonneg (by unfold negRate rate; exact neg_nonpos.mpr (by positivity))
    (prefix_lower g.pos g.fine (by omega) g.upper (erase_subset ..) (sub_le_self _ ht) n)


theorem marked_delete (hu : height S ≤ t) (hs : ∀ p ∈ S, 0 < p) :
    part S RedLog.mu t = if S.Nonempty then 0 else 1 := by
  have h : part S RedLog.mu t = ∑ d ∈ S.powerset, w RedLog.mu d := by
    refine sum_congr rfl fun d hd => ?_
    rw [cut,if_pos ((height_le hs (mem_powerset.mp hd)).trans hu),mul_one]
  rw [h]
  split
  next hh => exact sign_zero hh
  next hh => simp [not_nonempty_iff_eq_empty.mp hh,w]

theorem marked_value (hu : height S ≤ t) (hs : ∀ p ∈ S, 0 < p) :
    marked S RedLog.mu t = if S.card ≤ 1 then 1 else 0 := by
  rw [marked_eq,marked_delete hu hs]
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he]
  rw [if_pos he]
  have hv (p : ℕ) (hp : p ∈ S) : part (S.erase p) RedLog.mu (t-Real.log p) =
      if 1 < S.card then 0 else 1 := by
    have hb : height (S.erase p) ≤ t-Real.log p := by
      rw [le_sub_iff_add_le',height,add_sum_erase _ (fun q : ℕ => Real.log q) hp]
      exact hu
    rw [marked_delete hb (fun q hq => hs q (mem_erase.mp hq).2)]
    simp only [← card_pos,card_erase_of_mem hp, show 0 < S.card-1 ↔ 1 < S.card by omega]
  rw [sum_congr rfl (show ∀ p ∈ S, RedLog.mu p * part (S.erase p) RedLog.mu (t-Real.log p) =
    (-1:ℝ) * (if 1 < S.card then 0 else 1) from fun p hp => by rw [hv p hp]; rfl),
    sum_const,nsmul_eq_mul]
  by_cases h : 1 < S.card
  · simp [h,not_le.mpr h]
  have hl := card_pos.mpr he
  simp [show S.card=1 by omega]


def checkCount (n Z i : ℕ) : ℝ := if (factors n Z i).card ≤ 1 then 1 else 0
def delta (n Z i : ℕ) := checkCount n Z i - predicted n Z

theorem count_eq (n Z i : ℕ) : checkCount n Z i = marked (factors n Z i) RedLog.mu (scale n) :=
  (marked_value (factors_le n Z i) (factors_pos n Z i)).symm

theorem count_miss (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hf : ¬∃ y, P n (point n i) y) : checkCount n Z i = 0 :=
  if_neg (not_le.mpr (factors_many hn hi hf))

theorem pair_row (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17) (hf : ¬GoalAt n) :
    ∃ s ⊆ primes (size j), modulus s ≤ size j^3 ∧ ∃ r < modulus s,
      10*price j (modulus s) < |row (span j) (modulus s) r (delta n (size j))| := by
  have hu := (floor_pos g.pos).trans_le (predicted_lower g)
  have ht : 1 ≤ 3*(size j:ℝ)*predicted n (size j) := by
    apply hj.low.trans
    apply mul_le_mul _ (predicted_lower g) (floor_pos g.pos).le (by positivity)
    exact_mod_cast (by have := size_ge j; omega : j ≤ 3*size j)
  have hb (i : ℕ) (_ : i < span j) : 0 ≤ checkCount n (size j) i ∧
      checkCount n (size j) i ≤ 3*(size j:ℝ)*predicted n (size j) := by
    unfold checkCount
    split <;> constructor <;> linarith
  obtain ⟨s,hs,hm,r,hr,he⟩ := any_row g hf hu hb (fun _ hi => count_miss g.fits hi)
  refine ⟨s,hs,hm,r,hr,lt_of_le_of_lt ?_ he⟩
  have hS : Covers n (size j) (pool (size j) (8*n+1)) := ⟨filter_subset ..,Subset.refl _⟩
  apply (price_le hj g hS _).trans
  have hl : 0 < Real.log (size j) := lt_of_lt_of_le (by norm_num) g.fine.2.1
  have hB := B_pos (size j)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [predicted,marked_eq,meanValue,le_sub_iff_add_le]
  apply add_le_of_nonpos_right
  refine sum_nonpos fun p hp => ?_
  have hp' := Real.log_nonneg (by exact_mod_cast (mem_pool.mp hp).1.pos : (1:ℝ) ≤ p)
  exact mul_nonpos_of_nonpos_of_nonneg (by unfold negRate rate; exact neg_nonpos.mpr (by positivity))
    (prefix_lower g.pos g.fine (by omega) g.upper (erase_subset ..) (sub_le_self _ hp') n)

end
end PairCut


end A262954
