import R3as
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

def sqPrimes (Z X : ℕ) := {p ∈ ps Z X | p^2 ≤ X}
def rootRatio (n m : ℕ) : ℝ := (blocked n m).card/(m:ℝ)
def sqHits (n H Z p : ℕ) := {i ∈ pool n H Z | p^2 ∣ Sift.residual n i}
def sqBad (n H Z X : ℕ) := (sqPrimes Z X).biUnion (sqHits n H Z)

theorem hit_le (hn : (2*H)^4 ≤ n) (hm : Rough (cutoff j) m) (hp : 0 < m)
    (hh : m*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    (#{i ∈ pool n H (cutoff j) | m ∣ Sift.residual n i}:ℝ) ≤
      2 * scale n H (cutoff j) * rootRatio n m := by
  have he : {i ∈ pool n H (cutoff j) | m ∣ Sift.residual n i} =
      {i ∈ candidates n H (primesTo (cutoff j)) | point n i%m ∈ blocked n m} :=
    filter_congr fun i hi => (block_iff hp (phase_spec hn (pool_lt hi)).1).symm
  rw [he]
  have hh' := (abs_le.mp (survive_block n hm hh)).2
  have ht : (2:ℝ)^243/2^s ≤ 1 := div_le_one_of_le₀
    (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ H/(m:ℝ)))
    (delta_pos n (cutoff j)).le) (Nat.cast_nonneg (blocked n m).card)
  unfold scale rootRatio
  exact (sub_le_iff_le_add.mp (hh'.trans hu)).trans_eq (by ring)

theorem sq_hits_le (hn : (2*H)^4 ≤ n) (hp : p ∈ sqPrimes (cutoff j) X)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    ((sqHits n H (cutoff j) p).card:ℝ) ≤
      2 * scale n H (cutoff j) * rootRatio n (p^2) := by
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  obtain ⟨ht,_,hp⟩ := mem_ps.mp hp
  exact hit_le hn ((rough_pow (k:=1) hp).mpr ht) (pow_pos hp.pos _)
    ((Nat.mul_le_mul_right _ hx).trans hh) hs


theorem root_square (hz : 1 < Z) (hp : p ∈ ps Z X) (n : ℕ) :
    rootRatio n (p^2) ≤ 4 * (1/(p:ℝ)^2 +
      if p ∣ 8*n+1 then 1/(Z:ℝ) else 0) := by
  obtain ⟨hl,_,hp⟩ := mem_ps.mp hp
  have ht : p ≠ 2 := by omega
  have he : ((blocked n p).card:ℝ) ≤ 4 := by exact_mod_cast (block_valid hp ht).2.1
  unfold rootRatio
  rw [Nat.cast_pow]
  split
  next hd =>
    have hi := Local.ratio_anti hp n 1
    norm_num [Local.ratio] at hi
    have hu : ((blocked n (p^2)).card:ℝ)/(p:ℝ)^2 ≤ (blocked n p).card/(p:ℝ) := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr hi
    have hv := (div_le_div_of_nonneg_right he (Nat.cast_nonneg p)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < Z by omega))
        (by exact_mod_cast hl.le : (Z:ℝ) ≤ p))
    exact hu.trans (hv.trans (by simp only [mul_add,mul_one_div]; exact le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 4/(p:ℝ)^2)))
  next hd =>
    rw [sq p,Local.unique_lift hp ht hd (dvd_refl _) hp.pos,add_zero,mul_one_div]
    exact div_le_div_of_nonneg_right he (by positivity)

theorem series_le (hz : 0 < Z) (X : ℕ) :
    ∑ p ∈ Ioc Z X, 1/(p:ℝ)^2 ≤ 1/(Z:ℝ) := by
  let f (i : ℕ) := 1/((Z+i:ℕ):ℝ)
  rw [show Ioc Z X = Ico (Z+1) (X+1) by ext; simp,sum_Ico_eq_sum_range]
  apply le_trans (b:=∑ i ∈ range (X+1-(Z+1)), (f i-f (i+1)))
  · refine sum_le_sum fun i _ => ?_
    unfold f
    rw [show Z+1+i = Z+i+1 by omega,← add_assoc Z i 1,Nat.cast_add (Z+i),Nat.cast_one]
    have hi : (0:ℝ) < ↑(Z+i) := by positivity
    field_simp
    linarith
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity)).trans_eq (by simp [f])


theorem square_sum (hz : 1 < Z) (hn : 8*n+1 ≤ Z^k) (X : ℕ) :
    ∑ p ∈ sqPrimes Z X, rootRatio n (p^2) ≤ 4 * ((k:ℝ)+1)/Z := by
  have hs : sqPrimes Z X ⊆ Ioc Z X :=
    (filter_subset ..).trans (filter_subset ..)
  have hd : {p ∈ sqPrimes Z X | p ∣ 8*n+1} ⊆ Shift.largeFactors (8*n+1) Z := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hl,_,hpr⟩ := mem_ps.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩,hl⟩
  have hh := (card_le_card hd).trans ((Shift.factors_le (by omega) hz).trans
    ((Nat.log_monotone hn).trans_eq (Nat.log_pow hz k)))
  have he := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)^2)
    hs (fun _ _ _ => by positivity)).trans (series_le (by omega) X)
  apply le_trans (sum_le_sum (fun p (hp : p ∈ sqPrimes Z X) =>
    root_square hz (mem_filter.mp hp).1 n))
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have hc := mul_le_mul_of_nonneg_right
    (show (#{p ∈ sqPrimes Z X | p ∣ 8*n+1}:ℝ) ≤ k by exact_mod_cast hh)
    (by positivity : (0:ℝ) ≤ 1/Z)
  exact (mul_le_mul_of_nonneg_left (add_le_add he hc) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem bad_card (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^k)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    ((sqBad n H (cutoff j) X).card:ℝ) ≤ scale n H (cutoff j) * (8 * ((k:ℝ)+1)/cutoff j) := by
  have hc : ((sqBad n H (cutoff j) X).card:ℝ) ≤
      ∑ p ∈ sqPrimes (cutoff j) X, ((sqHits n H (cutoff j) p).card:ℝ) := by
    unfold sqBad
    exact_mod_cast card_biUnion_le
  apply le_trans (hc.trans (sum_le_sum (fun p hp => sq_hits_le hn hp hh hs)))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (square_sum (cutoff_le j) hk X)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (scale_nn ..))).trans_eq (by ring)

end
end Straight

end A262954
