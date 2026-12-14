import R5ai
open OMA.S_oeis_a262954
namespace A262954
namespace Progressions
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}

def load (n N V X i : ℕ) :=
  (uses n i (pool N V) + uses n i (pool N X))/2

def prediction (n N V X : ℕ) :=
  ((∑ p ∈ pool N V, rate n p) + ∑ p ∈ pool N X, rate n p)/2

theorem load_nn (n N V X i : ℕ) : 0 ≤ load n N V X i :=
  div_nonneg (add_nonneg (uses_nn ..) (uses_nn ..)) (by norm_num)

theorem prediction_nn (n N V X : ℕ) : 0 ≤ prediction n N V X :=
  div_nonneg (add_nonneg (sum_nonneg fun _ _ => Moments.rate_pos ..)
    (sum_nonneg fun _ _ => Moments.rate_pos ..)) (by norm_num)

theorem in_pool (hp : p ∈ factors n N i) (hx : p ≤ X) : 1 ≤ uses n i (pool N X) := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp hp
  exact (show 1 = Moments.seen n i p from (if_pos he).symm).trans_le
    (single_le_sum (fun q _ => seen_nn n i q) (mem_pool.mpr ⟨ha,hb,hx,hc⟩))

theorem load_miss (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hf : ¬∃ y, P n (point n i) y) (hv : V ≤ X) (hm : 8*n+1 ≤ V*X) :
    1 ≤ load n N V X i := by
  rw [load]
  by_cases ht : ∃ p ∈ factors n N i, p ≤ V
  · obtain ⟨p,hp,hb⟩ := ht
    linarith only [in_pool hp hb,in_pool hp (hb.trans hv)]
  push Not at ht
  have he := clean_many hw hi hf
  have hh : factors n N i ⊆ pool N X := by
    intro p hp
    obtain ⟨q,hq,hne⟩ := exists_mem_ne he p
    have hl : p ≤ X := by
      by_contra! hu
      exact (hm.trans_lt (Nat.mul_lt_mul_of_lt_of_lt (ht q hq) hu)).not_ge
        (RedCut.pair_le hq hp hne)
    obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp (mem_filter.mp hp).1
    exact mem_pool.mpr ⟨ha,hb,hl,hc⟩
  have hl : 2 ≤ uses n i (pool N X) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (fun p _ _ => seen_nn n i p))
    rw [sum_congr rfl (show ∀ p ∈ factors n N i, Moments.seen n i p = 1 from
      fun p hp => if_pos (mem_filter.mp hp).2),sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast he
  linarith only [hl,uses_nn n i (pool N V)]

theorem load_min (hw : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (hv : V ≤ X)
    (hm : 8*n+1 ≤ V*X) (N : ℕ) :
    ((clean n N H).card:ℝ) - 1 ≤ ∑ i ∈ clean n N H, load n N V X i := by
  obtain ⟨T,ht,hl,hf⟩ := misses_subset (clean n N H) hf
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => load_nn ..))
  apply le_trans _ (sum_le_sum (fun i hi => load_miss hw (ht hi) (hf i hi) hv hm))
  rw [sum_const,nsmul_eq_mul,mul_one,sub_le_iff_le_add]
  exact_mod_cast hl


theorem row_as_sum (hr : r < m) (H : ℕ) (f : ℕ → ℝ) :
    row H m r f = ∑ j ∈ range (len m H r), f (r+m*j) := by
  simpa only [row,one_mul,zero_add] using sum_class f 0 1 H hr

theorem unit_fair (H N : ℕ) (ha : 0 ≤ A) :
    Fair H N (fun _ => 1) H A A := by
  refine ⟨fun _ => zero_le_one,Nat.cast_nonneg _,ha,?_⟩
  intro d hd hu r hr
  rw [row_as_sum hr,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact (len_real (mod_pos hd)).trans ((one_le_div (by exact_mod_cast mod_pos hd :
    (0:ℝ)< modulus d)).mpr hu)

theorem unit_lower (h : Plan false Y J N W) (hw : (2*H)^4 ≤ n) :
    ((H:ℝ) * (1-factor false Y J N W n) - reach Y W*B N^2)*volume n N ≤
      (clean n N H).card := by
  have ha : 0 ≤ reach Y W := (mul_pos (initial_pos Y) (Real.exp_pos W)).le
  have he := h.estimate (unit_fair H N ha) hw
  rw [dir,if_neg (by decide : ¬false = true),sum_const,nsmul_eq_mul,mul_one] at he
  linarith only [he]

theorem load_upper (h : Plan true Y J N W) (hw : (2*H)^4 ≤ n)
    (hf : Fair H N (load n N V X) ((H:ℝ)*prediction n N V X) η (reach Y W)) :
    ∑ i ∈ clean n N H, load n N V X i ≤ ((H:ℝ) *
      prediction n N V X * (1+factor true Y J N W n) + η*B N^2)*volume n N := by
  have he := h.estimate hf hw
  rw [dir,if_pos rfl] at he
  linarith only [he]

end
end Progressions



end A262954
