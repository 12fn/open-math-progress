import R4e
open OMA.S_oeis_a262954
namespace A262954

namespace MainWeight
open Finset Sift Bilinear Straight
open scoped Classical
noncomputable section
variable {p n a d k K j i H Z X Y m b L R : ℕ}

open SplitSieve (point res_pos)
open Bands (leftEnd rightEnd)
open DivSum (chi sigma)

open Bands (window predict signed small modSet)
variable {s r : ℕ}

def diff (n H m r Z X Y : ℕ) : ℚ :=
  signed n H Z X Y m r - (H/(m:ℚ))*predict n Z X Y

def term (n H m r a : ℕ) : ℚ :=
  (DivSum.chi 1 a:ℚ) * (Bands.freq n H m r a -
    H/(m:ℚ)*((blocked n a).card/(a:ℚ)))

theorem diff_eq (hz : 1 < Z) (n H m r X Y : ℕ) :
    diff n H m r Z X Y = ∑ a ∈ modSet Z X Y, term n H m r a := by
  rw [diff,signed,predict,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [Short.single,if_pos (rough_odd hz (mem_filter.mp ha).2),term]
  ring

theorem diff_split (hz : 1 < Z) (n H m r : ℕ) (h : X ≤ Y) :
    diff n H m r Z 0 Y = diff n H m r Z 0 X + diff n H m r Z X Y := by
  simp only [diff_eq hz]
  have he : modSet Z 0 Y = modSet Z 0 X ∪ modSet Z X Y := by
    ext a
    simp only [modSet,mem_union,mem_filter,mem_Ioc]
    grind
  rw [he,sum_union]
  rw [disjoint_left]
  intro a ha hb
  exact (mem_Ioc.mp (mem_filter.mp hb).1).1.not_ge (mem_Ioc.mp (mem_filter.mp ha).1).2

theorem diff_large (hn : (2*H)^4 ≤ n) (hr : r < m)
    (hp : 0 ≤ predict n Z 0 Y) (hv : 1 ≤ H/(m:ℚ)*Bands.small j)
    (hh : H/(m:ℚ)*Bands.small j < |∑ i ∈ line H m r, normalized n Z Y i|) :
    H/(m:ℚ)*Bands.small j < |diff n H m r Z 0 Y| := by
  unfold normalized at hh
  rw [← sum_div,abs_div,abs_of_pos (by positivity : (0:ℚ) < 1 + predict n Z 0 Y),
    lt_div_iff₀ (by positivity),sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← Bands.signed_eq hn] at hh
  have he := line_error H hr
  have ht : |(H/(m:ℚ)-(line H m r).card)*predict n Z 0 Y| ≤
      H/(m:ℚ)*Bands.small j * predict n Z 0 Y := by
    rw [abs_mul,abs_of_nonneg hp,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (he.trans hv) hp
  have hu := abs_add_le (diff n H m r Z 0 Y) ((H/(m:ℚ)-(line H m r).card)*predict n Z 0 Y)
  rw [show diff n H m r Z 0 Y + (H/(m:ℚ)-(line H m r).card)*predict n Z 0 Y =
    signed n H Z 0 Y m r - (line H m r).card * predict n Z 0 Y by unfold diff; ring] at hu
  linarith only [hh,ht,hu]


def cap (K : ℕ) := 2^(8*(K+7)+1)

theorem exp_le_cap (K : ℕ) : 2*Real.exp (4*((K:ℝ)+7)) ≤ cap K := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le
    (Real.exp_one_lt_three.le.trans (by norm_num : (3:ℝ) ≤ 2^2)) (4*(K+7))
  rw [← Real.exp_nat_mul,← pow_mul,mul_one,show 2*(4*(K+7))=8*(K+7) by omega] at h
  push_cast at h
  unfold cap
  push_cast
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem absolute_cap (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K) :
    absolute n Z X ≤ cap K := by
  by_cases he : X=0
  · have hs : roughSet Z X = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ha => by
      obtain ⟨ha,hx,_⟩ := mem_rough.mp ha
      omega
    rw [absolute,hs,sum_empty]
    exact Nat.cast_nonneg _
  exact (absolute_le hg.1 hg.2.1 hx (by omega) hk hg.2.2.2.1).trans (exp_le_cap K)

theorem count_roots (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K) :
    ∑ a ∈ modSet Z 0 X, (blocked n a).card ≤ X*cap K := by
  have he : modSet Z 0 X = roughSet Z X := by
    ext a
    simp only [Bands.modSet,mem_rough,mem_filter,mem_Ioc,and_assoc]
  rw [he]
  suffices h : ∑ a ∈ roughSet Z X, ((blocked n a).card:ℝ) ≤ X*(cap K:ℝ) by exact_mod_cast h
  apply le_trans _ (mul_le_mul_of_nonneg_left (absolute_cap hg hk hx) (Nat.cast_nonneg _))
  rw [absolute,mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ha,hx,hr⟩ := mem_rough.mp ha
  rw [abs_gauss n (rough_odd hg.1 hr),← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by positivity)

theorem diff_small (hg : Fine K Z) (hk : 8*n+1 ≤ Z^K) (hx : X ≤ Z^K)
    (hm : smooth Z m) (hr : r < m) (H : ℕ) :
    |diff n H m r Z 0 X| ≤ X*(cap K:ℚ) := by
  apply le_trans (Bands.signed_error hg.1 hm hr n H 0 X)
  exact_mod_cast count_roots hg hk hx

end
end MainWeight


end A262954
