import R4br
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}
variable {A B : Finset ℕ}
variable {l v : ℕ}

def stop (n : ℕ) (B : Finset ℕ) :=
  if h : B.Nonempty then B.min' h - 1 else 8*n+1

theorem stop_le (hb : B ⊆ ground n) : stop n B ≤ 8*n+1 := by
  rw [stop]
  split
  next h => exact (Nat.sub_le _ _).trans (mem_pool.mp (hb (min'_mem _ h))).2.2.1
  exact le_rfl

theorem ordered_stop (hb : B ⊆ ground n) :
    A ⊆ ground n ∧ ordered A B ↔ A ⊆ pool 3 (stop n B) := by
  constructor
  · rintro ⟨ha,ho⟩ p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp (ha hp)
    refine mem_pool.mpr ⟨h₁,h₂,?_,h₄⟩
    rw [stop]
    split
    next h => have := ho p hp _ (min'_mem _ h); omega
    exact h₃
  intro h
  constructor
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp (h hp)
    exact mem_pool.mpr ⟨h₁,h₂,h₃.trans (stop_le hb),h₄⟩
  intro p hp q hq
  have he : B.Nonempty := ⟨q,hq⟩
  have hu := (mem_pool.mp (h hp)).2.2.1
  rw [stop,dif_pos he] at hu
  have hl := (mem_pool.mp (h hp)).2.2.2
  have := min'_le B q hq
  omega

theorem ordered_disjoint (ho : ordered A B) : Disjoint A B :=
  disjoint_left.mpr (fun p hp hq => (ho p hp p hq).false)

def free (n J k K b Y : ℕ) :=
  (pool 3 Y).powerset.filter (fun d => d.card = K ∧ bin n J k d = b)

theorem free_mem : A ∈ free n J k K b Y ↔
    A ⊆ pool 3 Y ∧ A.card = K ∧ bin n J k A = b := by simp [free]

theorem starts_desc (hb : B ⊆ ground n) :
    A ∈ starts n J c B ↔ A ⊆ pool 3 (stop n B) ∧ A.Nonempty ∧
      A.card + B.card = c.1 ∧ bin n J c.1 A + bin n J c.1 B = c.2 := by
  rw [starts_mem,← ordered_stop hb]
  have he (ha : A ⊆ ground n) (ho : ordered A B) :
      A ∪ B ∈ cell n J c.1 c.2 ↔
        A.card + B.card = c.1 ∧ bin n J c.1 A + bin n J c.1 B = c.2 := by
    have hd := ordered_disjoint ho
    rw [cell,mem_filter,mem_filter,mem_powerset,and_iff_right (union_subset ha hb),
      card_union_of_disjoint hd,bin,sum_union hd]
    rfl
  exact ⟨fun h => ⟨⟨h.1,h.2.2.1⟩,h.2.1,(he h.1 h.2.2.1).mp h.2.2.2⟩,
    fun h => ⟨h.1.1,h.2.1,h.1.2,(he h.1.1 h.1.2).mpr h.2.2⟩⟩


theorem starts_free (hb : B ⊆ ground n) (ha : A ∈ starts n J c B) :
    starts n J c B = free n J c.1 A.card (bin n J c.1 A) (stop n B) := by
  obtain ⟨_,hn,hc,he⟩ := (starts_desc hb).mp ha
  ext d
  rw [starts_desc hb,free_mem,← card_pos]
  have := card_pos.mpr hn
  constructor
  · rintro ⟨hd,h,h₁,h₂⟩
    exact ⟨hd,by omega,by omega⟩
  rintro ⟨hd,h₁,h₂⟩
  exact ⟨hd,by omega,by omega,by omega⟩

theorem free_first (hy : Y ≤ 8*n+1) (hk : K ≤ J) (hd : d ∈ free n J k K b Y) :
    d ∈ first (ground n) J := by
  obtain ⟨hs,hc,_⟩ := free_mem.mp hd
  refine first_mem.mpr ⟨fun p hp => ?_,hc.le.trans hk⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pool.mp (hs hp)
  exact mem_pool.mpr ⟨h₁,h₂,h₃.trans hy,h₄⟩

theorem comparable (hy : Y ≤ 8*n+1) (hk : K ≤ J) (hd : d ∈ free n J k K b Y)
    (he : e ∈ free n J k K b Y) : modulus d < 2*modulus e := by
  have h₁ := free_first hy hk hd
  have h₂ := free_first hy hk he
  have heq : approx n J k d = approx n J k e := by
    rw [approx,approx,(free_mem.mp hd).2.2,(free_mem.mp he).2.2]
  have hv : height d < Real.log 2 + height e := by
    linarith only [heq,(approx_bounds h₁ k).2,(approx_bounds h₂ k).1,Real.log_two_gt_d9]
  have hd' := mod_val (ground_ps (first_mem.mp h₁).1)
  have he' := mod_val (ground_ps (first_mem.mp h₂).1)
  rw [height_gap h₁,height_gap h₂,← Real.log_mul (by norm_num) (by positivity),
    Real.log_lt_log_iff (by positivity) (by positivity)] at hv
  exact_mod_cast hv


theorem rate_pos (n p : ℕ) : 0 ≤ rate n p := by unfold rate; positivity

theorem pivot_bound (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hd : d ⊆ ground n) :
    |pivot n H r d| ≤ 2*w (roots n 3) d := by
  induction d using Finset.induction_on_max with
  | empty => simp [pivot,w]
  | insert p d hp =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hd
    have he := err_insert hp n H r
    rw [show pivot n H r (insert p d) = err n H r (insert p d) -
      rate n p * err n H r d by rw [he,add_sub_cancel_right],two_mul]
    apply le_trans (abs_sub ..)
    apply add_le_add (err_bound hn hr hd)
    rw [abs_mul,abs_of_nonneg (rate_pos ..)]
    apply le_trans (mul_le_mul_of_nonneg_left (err_bound hn hr h₂) (rate_pos ..))
    rw [w,w,prod_insert (show p ∉ d from fun h => (hp p h).false)]
    apply mul_le_mul_of_nonneg_right _ (Uniform.num_nn (roots_ok n 3 _) h₂)
    obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp h₁
    rw [roots,if_pos ⟨hc,hb⟩,rate]
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast ha.pos)

theorem pivot_size (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H)
    (hy : Y ≤ 8*n+1) (hk : K ≤ J) (hd : d ∈ free n J k K b Y) :
    |∑ e ∈ free n J k K b Y, pivot n H r e| ≤ 4*(modulus d:ℝ) := by
  have hs : free n J k K b Y ⊆ level n (2*modulus d) := fun e he =>
    level_mem.mpr ⟨(first_mem.mp (free_first hy hk he)).1,(comparable hy hk he hd).le⟩
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun e he => pivot_bound hn hr (level_mem.mp (hs he)).1)
  rw [← mul_sum]
  apply le_trans _ (show (2:ℝ)*↑(2*modulus d:ℕ) ≤ 4*(modulus d:ℝ) by push_cast; linarith)
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs (fun e he _ =>
    Uniform.num_nn (roots_ok n 3 _) (level_mem.mp he).1)).trans (level_num ..)) (by norm_num)

end
end Moments


end A262954
