import R3at
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

open Sift DivSum Bilinear
variable {H j m r k : ℕ}
variable {s i : ℕ}

open scoped Classical
def near (X b : ℕ) : ℝ := ∑ m ∈ b.divisors with m ≤ X, (chi 1 m:ℝ)
def missing (X b : ℕ) := {m ∈ b.divisors | m ≤ X ∧ ¬Squarefree m}

theorem short_split (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z) (X : ℕ) :
    near X (Sift.residual n i) = partialDiv Z X n i +
      ∑ m ∈ missing X (Sift.residual n i), (chi 1 m:ℝ) := by
  let b := Sift.residual n i
  have hh : {m ∈ b.divisors | m ≤ X ∧ Squarefree m} =
      {m ∈ shortSet Z X | m ∣ b} := by
    ext m
    simp only [mem_filter,mem_short,Nat.mem_divisors]
    have hb : 0 < b := res_pos n i
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hb,h.2.1,
      rough_of_dvd (pool_rough hn hi) h.1.1,h.2.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hb.ne'⟩,h.1.2.1,h.1.2.2.2⟩⟩
  have he := sum_filter_add_sum_filter_not (b.divisors.filter (· ≤ X))
    Squarefree (fun m => (chi 1 m:ℝ))
  rw [filter_filter,filter_filter,hh] at he
  unfold partialDiv atDiv
  rw [← sum_filter]
  exact he.symm

theorem miss_bad (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z)
    (hm : m ∈ missing X (Sift.residual n i)) : i ∈ sqBad n H Z X := by
  obtain ⟨hd,hl,hs⟩ := mem_filter.mp hm
  have h₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (res_pos n i)
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hv⟩ := hs
  have hh := hv.trans (Nat.mem_divisors.mp hd).1
  have hu := pool_rough hn hi p hp (dvd_trans (dvd_mul_right ..) hh)
  have ha := (Nat.le_of_dvd h₀ hv).trans hl
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_ps.mpr ⟨hu,
    (Nat.le_mul_of_pos_right _ hp.pos).trans ha,hp⟩,by rwa [sq]⟩,
    mem_filter.mpr ⟨hi,by rwa [sq]⟩⟩


theorem miss_card (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z)
    (hz : 1 < Z) (hk : 8*n+1 ≤ Z^k) (X : ℕ) :
    (missing X (Sift.residual n i)).card ≤ 2^k := by
  apply le_trans _ (rdiv_card hz (res_pos n i) (show Sift.residual n i ≤ Z^k by
    unfold Sift.residual; omega))
  exact card_le_card fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1,
    rough_of_dvd (pool_rough hn hi) (Nat.mem_divisors.mp (mem_filter.mp hm).1).1⟩

theorem near_diff (hn : (2*H)^4 ≤ n) (hi : i ∈ pool n H Z)
    (hz : 1 < Z) (hk : 8*n+1 ≤ Z^k) (X : ℕ) :
    |near X (Sift.residual n i) - partialDiv Z X n i| ≤
      if i ∈ sqBad n H Z X then (2:ℝ)^k else 0 := by
  rw [short_split hn hi,add_sub_cancel_left]
  split
  next =>
    have he (m : ℕ) : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
    apply le_trans (abs_sum_le_sum_abs ..)
    simp only [he,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast miss_card hn hi hz hk X
  next h =>
    have he : missing X (Sift.residual n i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hm => h (miss_bad hn hi hm)
    simp [he]

theorem near_error (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^k)
    (hh : X*(cutoff j)^(256+s) ≤ H) (hs : 243 ≤ s) :
    |(∑ i ∈ pool n H (cutoff j), near X (Sift.residual n i)) -
      ∑ i ∈ pool n H (cutoff j), partialDiv (cutoff j) X n i| ≤
      scale n H (cutoff j) * (8 * ((k:ℝ)+1) * 2^k / cutoff j) := by
  have hu : sqBad n H (cutoff j) X ⊆ pool n H (cutoff j) := by
    intro i hi
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hp).1
  rw [← sum_sub_distrib]
  apply le_trans ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun _ hi => near_diff hn hi (cutoff_le j) hk X)))
  rw [← sum_filter,show {i ∈ pool n H (cutoff j) | i ∈ sqBad n H (cutoff j) X} =
    sqBad n H (cutoff j) X by ext; simp; exact fun h => hu h,
    sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (bad_card hn hk hh hs) (by positivity)).trans_eq (by ring)

end
end Straight

end A262954
