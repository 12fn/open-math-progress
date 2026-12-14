import R4i
open OMA.S_oeis_a262954
namespace A262954

namespace LowFreq
open Finset Sift Bilinear MainWeight Wave
open Bands (window predict signed modSet)
open scoped Classical ComplexConjugate
noncomputable section
variable {n i j k d a h m r b p s K L A W H Z X Y q : ℕ}
variable {f g : ℕ → ℂ} {B : ℝ}

open SplitSieve (point)
def offset (n m r d a : ℕ) :=
  if hu : d.Coprime (2*m) ∧ a < d then
    Classical.choose (index_residue (a:=phase n+2*r) hu.1 hu.2)
  else 0

theorem offset_spec (hz : 1 < Z) (hm : smooth Z m) (hd : Rough Z d)
    (ha : a < d) (n r : ℕ) :
    offset n m r d a < d ∧ ∀ i : ℕ,
      point n (r+m*i)%d = a ↔ i ≡ offset n m r d a [MOD d] := by
  have hc : d.Coprime (2*m) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (Straight.rough_odd hz hd))).mul_right
      (rough_coprime hd hm)
  rw [offset,dif_pos ⟨hc,ha⟩]
  obtain ⟨hl,he⟩ := Classical.choose_spec (index_residue (a:=phase n+2*r) hc ha)
  refine ⟨hl,fun i => ?_⟩
  rw [Nat.ModEq,Nat.mod_eq_of_lt hl,point,show phase n + 2*(r+m*i) =
    phase n+2*r+2*m*i by ring,he]

def nonzero (d : ℕ) := (range d).erase 0

theorem indicator (hd : 0 < d) (i a : ℕ) :
    (if i ≡ a [MOD d] then (1:ℂ) else 0) - 1/(d:ℂ) =
      (1/(d:ℂ)) * ∑ h ∈ nonzero d, e (((i:ℝ)-a)*(h/(d:ℝ))) := by
  have he := ortho hd i a
  have hh (h : ℕ) : (h:ℝ)*(((i:ℝ)-a)/d) = ((i:ℝ)-a)*(h/(d:ℝ)) := by ring
  simp_rw [hh] at he
  rw [← add_sum_erase _ _ (mem_range.mpr hd),Nat.cast_zero,zero_div,mul_zero,e_zero,
    add_comm,← eq_sub_iff_add_eq] at he
  rw [nonzero,he]
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  split <;> field_simp <;> ring

def packet (n m r d i : ℕ) :=
  ((DivSum.chi 1 d:ℂ)/d) * ∑ a ∈ blocked n d,
    ∑ h ∈ nonzero d, e (((i:ℝ)-offset n m r d a)*(h/(d:ℝ)))


theorem packet_eq (hz : 1 < Z) (hm : smooth Z m) (hd : Rough Z d) (hp : 0 < d)
    (n r i : ℕ) : packet n m r d i =
      (if point n (r+m*i)%d ∈ blocked n d then (DivSum.chi 1 d:ℂ) else 0) -
        (Short.single 1 n d:ℂ) := by
  let u := point n (r+m*i)%d
  have hv (a : ℕ) (ha : a ∈ blocked n d) :
      (1/(d:ℂ)) * ∑ h ∈ nonzero d, e (((i:ℝ)-offset n m r d a)*(h/(d:ℝ))) =
        (if u=a then (1:ℂ) else 0) - 1/(d:ℂ) := by
    rw [← indicator hp]
    simp only [u,(offset_spec hz hm hd (mem_range.mp (mem_filter.mp ha).1) n r).2 i]
  have hl : (∑ a ∈ blocked n d, if u=a then (1:ℂ) else 0) =
      if u ∈ blocked n d then 1 else 0 := by simp
  rw [packet,show (DivSum.chi 1 d:ℂ)/d = (DivSum.chi 1 d:ℂ)*(1/d) by ring,
    mul_assoc,mul_sum (blocked n d) _ (1/(d:ℂ)),sum_congr rfl hv,sum_sub_distrib,
    hl,sum_const,nsmul_eq_mul,Short.single,if_pos (Straight.rough_odd hz hd)]
  push_cast
  unfold u
  split <;> ring

def signal (n m r Z X Y i : ℕ) : ℂ := ∑ d ∈ modSet Z X Y, packet n m r d i

theorem signal_eq (hz : 1 < Z) (hm : smooth Z m)
    (hn : (2*H)^4 ≤ n) (hi : r+m*i < H) (X Y : ℕ) :
    signal n m r Z X Y i =
      ((window n Z X Y (r+m*i) - predict n Z X Y:ℚ):ℂ) := by
  rw [signal,Bands.window_eq hn hi,predict,← sum_sub_distrib,Rat.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  have ht := (mem_Ioc.mp (mem_filter.mp hd).1).1
  rw [packet_eq hz hm (mem_filter.mp hd).2 (by omega)]
  split <;> simp_all only [ite_true,ite_false,Rat.cast_sub,Rat.cast_intCast,Rat.cast_zero]

end
end LowFreq


end A262954
