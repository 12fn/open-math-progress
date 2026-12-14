import R3bg
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

def modSet (Z X Y : ℕ) := {d ∈ Ioc X Y | Rough Z d}

def freq (n H m r a : ℕ) :=
  #{i ∈ line H m r | point n i%a ∈ blocked n a}

def signed (n H Z X Y m r : ℕ) :=
  ∑ a ∈ modSet Z X Y, (chi 1 a:ℚ)*freq n H m r a

def predict (n Z X Y : ℕ) :=
  ∑ a ∈ modSet Z X Y, Short.single 1 n a

theorem window_eq (hn : (2*H)^4 ≤ n) (hi : i < H) (X Y Z : ℕ) :
    window n Z X Y i =
      ∑ a ∈ modSet Z X Y, if point n i%a ∈ blocked n a then (chi 1 a:ℚ) else 0 := by
  rw [window,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [modSet,rdiv,mem_filter,mem_Ioc,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨hd,hb⟩,hr⟩,hl,hu⟩
    exact ⟨⟨⟨hl,hu⟩,hr⟩,(Straight.block_iff (by omega) (phase_spec hn hi).1).mpr hd⟩
  · rintro ⟨⟨⟨hl,hu⟩,hr⟩,hd⟩
    exact ⟨⟨⟨(Straight.block_iff (by omega) (phase_spec hn hi).1).mp hd,
      (SplitSieve.res_pos n i).ne'⟩,hr⟩,hl,hu⟩

theorem signed_eq (hn : (2*H)^4 ≤ n) (X Y Z m r : ℕ) :
    signed n H Z X Y m r = ∑ i ∈ line H m r, window n Z X Y i := by
  rw [sum_congr rfl (fun i (hi : i ∈ line H m r) => window_eq hn
    (mem_range.mp (mem_filter.mp hi).1) X Y Z),sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,freq]


theorem signed_error (hz : 1 < Z) (hm : smooth Z m) (hr : r < m) (n H X Y : ℕ) :
    |signed n H Z X Y m r - (H/(m:ℚ))*predict n Z X Y| ≤
      ∑ a ∈ modSet Z X Y, ((blocked n a).card:ℚ) := by
  unfold signed predict
  rw [mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun a ha => ?_
  have he := (mem_filter.mp ha).2
  have ho := Straight.rough_odd hz he
  have hi : |(chi 1 a:ℚ)| = 1 := by unfold chi; split <;> norm_num
  rw [Short.single,if_pos ho,
    show (H/(m:ℚ))*((chi 1 a:ℚ)*(blocked n a).card/a) =
      (chi 1 a:ℚ)*((blocked n a).card*(H/↑(a*m:ℕ))) by push_cast; ring,
    ← mul_sub,abs_mul,hi,one_mul]
  exact line_block H n ho (rough_coprime he hm) hr

theorem large_signed (hs : 120*2^257+124 ≤ s) :
    ∃ J, ∀ n ≥ threshold s J, ¬GoalAt n →
      ∃ j ≥ J, threshold s j ≤ n ∧ n < threshold s (j+1) ∧
        ∀ X, 0 < X → X ≤ (cutoff j)^10 →
        ∃ Y, X ≤ Y ∧ Y ≤ 4*(8*n+1).sqrt ∧ ∃ m ≤ (cutoff j)^(4*s),
          smooth (cutoff j) m ∧ (∀ a ∈ modSet (cutoff j) X Y, a.Coprime m) ∧ ∃ r < m,
          (span' s j:ℚ)/(m:ℚ) * small j < |signed n (span' s j) (cutoff j) X Y m r| := by
  obtain ⟨J,hJ⟩ := large_fixed hs
  refine ⟨J,?_⟩
  intro n hn hf
  obtain ⟨j,hj,hl,hu,h⟩ := hJ n hn hf
  refine ⟨j,hj,hl,hu,?_⟩
  intro X hx hx'
  obtain ⟨Y,hy,hy',m,hm,ht,r,hr,he⟩ := h X hx hx'
  refine ⟨Y,hy,hy',m,hm,ht,fun _ ha => rough_coprime (mem_filter.mp ha).2 ht,r,hr,?_⟩
  have hb : span' s j ≤ span s j := by
    rw [expand_span (by omega)]
    exact Nat.le_mul_of_pos_left _ (lt_trans Nat.zero_lt_one (cutoff_le j))
  rw [signed_eq ((Nat.pow_le_pow_left (by omega : 2*span' s j ≤ 4*span s j) 4).trans hl)]
  exact he

end
end Bands

end A262954
