import R5a
open OMA.S_oeis_a262954
namespace A262954
namespace LiveSum
open Finset Sift SplitSieve
open Straight hiding pool scale
open RedLog (mu pool mem_pool pool_sub factors negRate rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M D : ℕ} {A B S T d e : Finset ℕ}

def deficit (n : ℕ) (T : Finset ℕ) (d : Finset ℕ) :=
  (T.card:ℝ) * w (rate n) d - ∑ i ∈ T, w (Moments.seen n i) d

theorem negative_prod (n : ℕ) (d : Finset ℕ) :
    w (negRate n) d = (-1:ℝ)^d.card * w (rate n) d := by
  simp [w,negRate,prod_neg]

theorem seen_hit (hd : d ⊆ S) (n i : ℕ) :
    w (Moments.seen n i) d = if d ⊆ RedCut.hits n i S then 1 else 0 := by
  split
  next h => exact prod_eq_one fun p hp => if_pos (mem_filter.mp (h hp)).2
  next h =>
    obtain ⟨p,hp,he⟩ := not_subset.mp h
    exact prod_eq_zero hp (if_neg fun h => he (mem_filter.mpr ⟨hd hp,h⟩))

theorem actual_eq (n X i : ℕ) (S : Finset ℕ) :
    actual n X i S =
      ∑ d ∈ sectionAt S X, (-1:ℝ)^d.card * w (Moments.seen n i) d := by
  have he : sectionAt (RedCut.hits n i S) X ⊆ sectionAt S X := by
    intro d hd
    obtain ⟨hs,hx⟩ := sec_mem.mp hd
    exact sec_mem.mpr ⟨hs.trans (filter_subset ..),hx⟩
  rw [actual,← sum_subset he]
  · refine sum_congr rfl fun d hd => ?_
    rw [seen_hit (sec_mem.mp (he hd)).1,if_pos (sec_mem.mp hd).1]
    simp [w,mu]
  intro d hd hu
  obtain ⟨hs,hx⟩ := sec_mem.mp hd
  rw [seen_hit hs,if_neg (fun h => hu (sec_mem.mpr ⟨h,hx⟩)),mul_zero]

theorem total_eq (n X : ℕ) (S T : Finset ℕ) :
    ∑ d ∈ sectionAt S X, (-1:ℝ)^d.card * deficit n T d =
      T.card * model n X S - ∑ i ∈ T, actual n X i S := by
  simp only [deficit,model,actual_eq,negative_prod,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=T)]
  congr 1
  exact sum_congr rfl fun d _ => mul_left_comm ..


theorem deficit_empty (n : ℕ) (T : Finset ℕ) : deficit n T ∅ = 0 :=
  by simp [deficit,w]

structure Setup (n H Z K : ℕ) : Prop where
  fits : (2*H)^4 ≤ n
  pos : 0 < K
  fine : MainWeight.Fine K Z
  upper : 8*n+1 ≤ Z^K
  large : 2 ≤ (live n Z H).card * RedCut.floorWeight K

theorem total_low (g : Setup n H Z K) (hs : RedCut.Covers n Z S)
    (hx : 0 < X) (hu : X ≤ 8*n+1) (he : (8*n+1)/(Z+1) ≤ X) (hf : ¬GoalAt n) :
    (live n Z H).card * RedCut.floorWeight K / 2 ≤
      ∑ d ∈ sectionAt S X, (-1:ℝ)^d.card * deficit n (live n Z H) d := by
  rw [total_eq]
  have h₁ := mul_le_mul_of_nonneg_left (model_floor g.pos g.fine g.upper hs.2 hx hu n)
    (Nat.cast_nonneg (α:=ℝ) (live n Z H).card)
  linarith only [h₁,g.large,actual_total g.fits g.fine.1 hs he hf]

theorem card_bound (hz : 1 < Z) (hu : X ≤ Z^K)
    (hs : S ⊆ pool Z M) (hd : d ∈ sectionAt S X) : d.card ≤ K := by
  obtain ⟨hd,hl⟩ := sec_mem.mp hd
  have he : (∏ _p ∈ d, Z) ≤ modulus d :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (mem_pool.mp (hs (hd hp))).2.2.2.le)
  rw [prod_const] at he
  exact (Nat.pow_le_pow_iff_right hz).mp (he.trans (hl.trans hu))

def row (S : Finset ℕ) (X k : ℕ) :=
  (sectionAt S X).filter fun d => d.card = k

theorem row_mem : d ∈ row S X k ↔ d ⊆ S ∧ modulus d ≤ X ∧ d.card = k := by
  simp only [row,mem_filter,sec_mem,and_assoc]

def discrepancy (n X k : ℕ) (S T : Finset ℕ) :=
  (-1:ℝ)^k * ∑ d ∈ row S X k, deficit n T d

theorem disperse (hz : 1 < Z) (hu : X ≤ Z^K)
    (hs : S ⊆ pool Z M) (n : ℕ) (T : Finset ℕ) :
    ∑ d ∈ sectionAt S X, (-1:ℝ)^d.card * deficit n T d =
      ∑ k ∈ range (K+1), discrepancy n X k S T := by
  rw [← sum_fiberwise_of_maps_to (show ∀ d ∈ sectionAt S X, d.card ∈ range (K+1) from
    fun d hd => mem_range.mpr (Nat.lt_succ_of_le (card_bound hz hu hs hd)))]
  refine sum_congr rfl fun k _ => ?_
  rw [discrepancy,row,mul_sum]
  exact sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]


theorem zero_degree (n X : ℕ) (S T : Finset ℕ) :
    discrepancy n X 0 S T = 0 := by
  have he (d : Finset ℕ) (hd : d ∈ row S X 0) : deficit n T d = 0 := by
    rw [card_eq_zero.mp (row_mem.mp hd).2.2,deficit_empty]
  rw [discrepancy,sum_eq_zero he,mul_zero]

theorem degree_gap (g : Setup n H Z K) (hs : RedCut.Covers n Z S)
    (hx : 0 < X) (hu : X ≤ 8*n+1) (he : (8*n+1)/(Z+1) ≤ X) (hf : ¬GoalAt n) :
    ∃ k ∈ Icc 1 K, (live n Z H).card * RedCut.floorWeight K / 2 ≤
      K * discrepancy n X k S (live n Z H) := by
  have ht := total_low g hs hx hu he hf
  rw [disperse g.fine.1 (hu.trans g.upper) hs.2,← add_sum_erase _ _ (mem_range.mpr
    (Nat.succ_pos K)),zero_degree,zero_add] at ht
  have ha : ((range (K+1)).erase 0).card ≤ K := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos K)),card_range]; omega
  obtain ⟨k,hk,_,hu⟩ := Moments.largest (by linarith only [g.large]) ha ht
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
  rw [mem_range] at h₂
  exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,hu⟩

end
end LiveSum


end A262954
