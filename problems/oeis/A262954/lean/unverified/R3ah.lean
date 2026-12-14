import R3ag
open OMA.S_oeis_a262954
namespace A262954

namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

theorem line_error (H : ℕ) (hr : r < m) :
    |((line H m r).card:ℚ) - H/(m:ℚ)| ≤ 1 := by
  have h := filter_class (f:=blocked 0) (S:=∅) (a:=0) (m:=2) (H:=H) hr
  simp [survivors] at h
  rw [show (line H m r).card = len m H r from h]
  exact len_error (by omega)

theorem line_joint (H n : ℕ) (hd : d%2=1) (hm : d.Coprime m)
    (hr : r < m) (ha : a < d) :
    |(#{i ∈ line H m r | point n i%d=a}:ℚ) - H/↑(d*m:ℕ)| ≤ 1 := by
  obtain ⟨t,ht,he⟩ := index_residue (a:=phase n)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)) ha
  let k := Nat.chineseRemainder hm t r
  have hk : k.val < d*m := Nat.chineseRemainder_lt_mul hm t r (by omega) (by omega)
  have hw : (line H m r).filter (fun i => point n i%d=a) = line H (d*m) k := by
    ext i
    have hv : i%(d*m) = k.val ↔ i ≡ k.val [MOD d*m] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt hk]
    have hg : k.val%d = t := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt ht] using k.property.1
    have hh : k.val%m = r := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr] using k.property.2
    unfold line
    rw [mem_filter,mem_filter,mem_filter,show point n i%d=a ↔ i%d=t from he i,
      hv,← Nat.modEq_and_modEq_iff_modEq_mul hm]
    simp only [Nat.ModEq,hg,hh]
    tauto
  rw [hw]
  exact line_error H hk

theorem line_block (H n : ℕ) (hd : d%2=1) (hm : d.Coprime m) (hr : r < m) :
    |(#{i ∈ line H m r | point n i%d ∈ blocked n d}:ℚ) -
      (blocked n d).card * ((H:ℚ)/↑(d*m:ℕ))| ≤ (blocked n d).card := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  let C (a : ℕ) : ℚ := #{i ∈ line H m r | point n i%d=a}
  have he : |∑ a ∈ blocked n d, (C a - H/↑(d*m:ℕ))| ≤ ∑ _a ∈ blocked n d, (1:ℚ) :=
    le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun _ ha =>
      line_joint H n hd hm hr (mem_range.mp (mem_filter.mp ha).1))
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
  exact he


def localScore (n i d : ℕ) := if d ∣ Sift.residual n i then valAt (Sift.residual n i) d else 0

theorem split_whole (Z n i : ℕ) (T : Finset ℕ) :
    whole Z (Sift.residual n i) = high Z T (Sift.residual n i) +
      ∑ d ∈ T with Rough Z d, localScore n i d := by
  let b := Sift.residual n i
  have hs : ((T.filter (Rough Z)).filter (· ∣ b)) ⊆ rdiv Z b := by
    intro d hd
    obtain ⟨ht,hb⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hb,(SplitSieve.res_pos ..).ne'⟩,(mem_filter.mp ht).2⟩
  have he : rdiv Z b \ (T.filter (Rough Z)).filter (· ∣ b) = rdiv Z b \ T := by
    ext d
    simp only [rdiv,mem_sdiff,mem_filter,Nat.mem_divisors]
    tauto
  have hu := sum_sdiff hs (f:=valAt b)
  rw [he] at hu
  unfold localScore
  rw [← sum_filter]
  exact hu.symm

theorem score_eq (hd : 0 < d) (hl : 8*(point n i)^4+d^2 ≤ 8*n) :
    localScore n i d = if point n i%d ∈ blocked n d then (bias d:ℚ) else 0 := by
  have h : d^2 < Sift.residual n i := by unfold Sift.residual; unfold point at hl; omega
  have he : d ∣ Sift.residual n i ↔ point n i%d ∈ blocked n d := by
    have hm : point n i%d ≡ point n i [MOD d] := Nat.mod_mod ..
    have ht : point n i%d ∈ blocked n d ↔ 8*(point n i)^4 ≡ 8*n+1 [MOD d] :=
      ⟨fun h => ((hm.pow 4).mul_left 8).symm.trans (mem_filter.mp h).2,blocked_of_mod hd⟩
    rw [ht,Nat.modEq_iff_dvd' (by omega)]
    unfold Sift.residual
    unfold point at *
    rw [show 8*n+1-8*(phase n+2*i)^4=8*(n-(phase n+2*i)^4)+1 by omega]
  simp only [localScore,valAt,if_pos h,he]

theorem line_value (hd : 0 < d) (hm : d.Coprime m) (hr : r < m)
    (hl : ∀ i < H, 8*(point n i)^4+d^2 ≤ 8*n) :
    |(∑ i ∈ line H m r, localScore n i d) - H/(m:ℚ)*center n d| ≤
      ((if d%2=1 then (blocked n d).card else 0 : ℕ):ℚ) := by
  rw [sum_congr rfl (fun i (hi : i ∈ line H m r) => score_eq hd (hl i (mem_range.mp (mem_filter.mp hi).1))),
      ← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (bias d:ℚ)]
  unfold center
  by_cases ho : d%2=1
  · rw [if_pos ho,show (H:ℚ)/m*((bias d:ℚ)*(blocked n d).card/d) =
        (bias d:ℚ) * ((blocked n d).card * ((H:ℚ)/↑(d*m:ℕ))) by rw [Nat.cast_mul]; ring,
      ← mul_sub,abs_mul]
    have hb : |(bias d:ℚ)| ≤ 1 := by unfold bias; split_ifs <;> norm_num
    exact (mul_le_mul hb (line_block H n ho hm hr) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · have he : bias d = 0 := by unfold bias; split_ifs <;> omega
    simp [he,ho]


def mainTerm (Z n : ℕ) (T : Finset ℕ) := ∑ d ∈ T with Rough Z d, center n d

theorem line_main {T : Finset ℕ} {R : ℕ} (hm : smooth Z m) (hr : r < m)
    (ht : T ⊆ Icc 1 R) (hj : R ≤ cutoff j)
    (hl : ∀ i < H, 8*(point n i)^4+R^2 ≤ 8*n) :
    |(∑ i ∈ line H m r, (whole Z (Sift.residual n i) - high Z T (Sift.residual n i))) -
      H/(m:ℚ)*mainTerm Z n T| ≤ R * 2^(240*j) := by
  simp_rw [split_whole Z n _ T,add_sub_cancel_left]
  rw [sum_comm,mainTerm,mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (roots_uniform (n:=n) ((filter_subset (Rough Z) T).trans ht) hj)
  refine sum_le_sum fun d hd => ?_
  obtain ⟨ha,hb⟩ := mem_filter.mp hd
  obtain ⟨hp,hq⟩ := mem_Icc.mp (ht ha)
  exact line_value hp (rough_coprime hb hm) hr fun i hi =>
    le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left hq 2) _) (hl i hi)

end
end Bilinear

end A262954
