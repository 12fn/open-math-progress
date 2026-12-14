import R4bc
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

theorem downward (hd : d ∈ level n X) (he : e ⊆ d) : e ∈ level n X := by
  obtain ⟨hs,hl⟩ := level_mem.mp hd
  exact level_mem.mpr ⟨he.trans hs,(mod_mono (hs.trans (filter_subset ..)) he).trans hl⟩

abbrev Entry := (Σ _ : Finset ℕ, Finset ℕ)
def splitSet (x : Entry) := (x.1 \ x.2,x.2)
def pairs (n X : ℕ) := (level n X).sigma fun d => d.powerset

theorem split_mem {x : Entry} (hx : x ∈ pairs n X) :
    splitSet x ∈ level n X ×ˢ level n X := by
  obtain ⟨hd,he⟩ := mem_sigma.mp hx
  exact mem_product.mpr ⟨downward hd sdiff_subset,downward hd (mem_powerset.mp he)⟩

theorem split_inv {x : Entry} (hx : x ∈ pairs n X) :
    (⟨(splitSet x).1 ∪ (splitSet x).2,(splitSet x).2⟩ : Entry) = x := by
  simp only [splitSet,sdiff_union_of_subset (mem_powerset.mp (mem_sigma.mp hx).2)]

theorem split_inj (n X : ℕ) : Set.InjOn splitSet ↑(pairs n X) := by
  intro x hx y hy h
  exact (split_inv hx).symm.trans ((congrArg (fun a : Finset ℕ × Finset ℕ =>
    (⟨a.1 ∪ a.2,a.2⟩ : Entry)) h).trans (split_inv hy))

theorem doubled (n X : ℕ) :
    ∑ d ∈ level n X, (2:ℝ)^d.card * w (rate n) d ≤ volume n X ^ 2 := by
  let f := fun a : Finset ℕ × Finset ℕ => w (rate n) a.1 * w (rate n) a.2
  have he : volume n X ^ 2 = ∑ a ∈ level n X ×ˢ level n X, f a := by
    simp only [volume,sq,sum_product,f,sum_mul,mul_sum]
    rw [sum_comm]
  rw [he]
  have hs : (pairs n X).image splitSet ⊆ level n X ×ˢ level n X :=
    image_subset_iff.mpr fun _ h => split_mem h
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=f) hs
    (fun _ _ _ => mul_nonneg (rate_nn ..) (rate_nn ..)))
  rw [sum_image (split_inj n X),pairs,sum_sigma]
  refine le_of_eq (sum_congr rfl fun d hd => ?_)
  have h (e : Finset ℕ) (he : e ∈ d.powerset) :
      f (splitSet ⟨d,e⟩) = w (rate n) d := prod_sdiff (mem_powerset.mp he)
  rw [sum_congr rfl h,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]


def tail (n J : ℕ) := level n (8*n+1) \ first (ground n) J

theorem tail_info (hd : d ∈ tail n J) : d ∈ level n (8*n+1) ∧ J < d.card := by
  obtain ⟨he,h⟩ := mem_sdiff.mp hd
  exact ⟨he,lt_of_not_ge (fun hl => h (first_mem.mpr ⟨(level_mem.mp he).1,hl⟩))⟩

theorem abs_signed (n : ℕ) (d : Finset ℕ) : |signed (rate n) d| = w (rate n) d := by
  rw [signed,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (rate_nn ..)]

theorem tail_eq (n J : ℕ) :
    RedLog.model n 3 - test n J (rate n) =
      ∑ d ∈ tail n J, signed (rate n) d * ramp (scale n) d := by
  have he : RedLog.model n 3 =
      ∑ d ∈ (ground n).powerset, signed (rate n) d * ramp (scale n) d := by
    simp only [RedLog.model,area,ground,signed_neg]
    rfl
  rw [he,test,← sum_sdiff_eq_sub (show first (ground n) J ⊆ (ground n).powerset
    from filter_subset ..)]
  symm
  apply sum_subset (sdiff_subset_sdiff_left _ (filter_subset ..))
  intro d hd hu
  obtain ⟨hh,hf⟩ := mem_sdiff.mp hd
  have ht : 8*n+1 < modulus d := lt_of_not_ge fun hl =>
    hu (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hh,hl⟩,hf⟩)
  change _ * Explicit.heightGap n d = 0
  rw [Explicit.vanish_gap (mem_powerset.mp hh) ht,mul_zero]


theorem tail_local (hd : d ∈ tail n J) :
    (2:ℝ)^J * |signed (rate n) d * ramp (scale n) d| ≤
      (2:ℝ)^d.card * w (rate n) d * scale n := by
  obtain ⟨he,hj⟩ := tail_info hd
  have hl : d ∈ Explicit.indices n := he
  have ht := Explicit.gap_bound hl
  rw [abs_mul,abs_signed,abs_of_nonneg (show 0 ≤ ramp (scale n) d from ht.1),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj.le)
    (rate_nn ..)) ht.2 ht.1 (mul_nonneg (by positivity) (rate_nn ..))

theorem tail_bound (n J : ℕ) :
    (2:ℝ)^J * |RedLog.model n 3 - test n J (rate n)| ≤ 9*(bits n:ℝ)^3 := by
  have hl := RedLog.scale_nn n
  rw [tail_eq]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity))
  rw [mul_sum]
  apply le_trans (sum_le_sum fun d hd => tail_local hd)
  rw [← sum_mul]
  have he : ∑ d ∈ tail n J, (2:ℝ)^d.card * w (rate n) d ≤ (3*(bits n:ℝ))^2 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (show tail n J ⊆ level n (8*n+1)
      from sdiff_subset) (fun d _ _ => mul_nonneg (by positivity) (rate_nn ..)))
    exact (doubled ..).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => rate_nn ..) (vol_small n) _)
  exact (mul_le_mul he (scale_bits n) hl (by positivity)).trans_eq (by ring)

def order (n : ℕ) := 2*(Nat.log 2 (216*bits n^3)/2+1)+1

theorem order_odd (n : ℕ) : Odd (order n) := ⟨_,rfl⟩

theorem order_size (n : ℕ) : 216*bits n^3 ≤ 2^order n := by
  apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  exact Nat.pow_le_pow_right (by decide) (by unfold order; omega)

theorem test_floor (hn : 0 < n) (hj : 216*bits n^3 ≤ 2^J) : 1/6 ≤ test n J (rate n) := by
  have he : 216*(bits n:ℝ)^3 ≤ 2^J := by exact_mod_cast hj
  have hl : |RedLog.model n 3 - test n J (rate n)| ≤ 1/24 :=
    le_of_mul_le_mul_left ((tail_bound n J).trans (by linarith only [he]))
      (by positivity : 0 < (2:ℝ)^J)
  linarith only [Uniform.prediction_three hn,(abs_le.mp hl).2]

end
end Moments


end A262954
