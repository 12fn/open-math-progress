import CutCover
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {M m k : ℕ}

theorem kept_split (b n s : ℕ) (E : Finset ℕ) :
    kept (fast b n s) b n ≤ E.card*(2^s*(B b+1))+kept E b n := by
  let F := events b n \ fast b n s
  rw [kept_complement,kept_complement,←sum_inter_add_sum_sdiff F E g]
  apply Nat.add_le_add
  · apply le_trans (b:=∑ _i ∈ F ∩ E, 2^s*(B b+1))
    · apply sum_le_sum
      intro i hi
      obtain ⟨he,hn⟩ := mem_sdiff.mp (mem_inter.mp hi).1
      exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨he,h⟩)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hn⟩

def panel (b s : ℕ) := 2^(s-12)*(B b+1)

theorem panel_fits (b s : ℕ) (hs : 12 ≤ s) :
    B b < panel b s ∧ 4096*panel b s = 2^s*(B b+1) := by
  unfold panel
  constructor
  · exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [←mul_assoc,show 4096 = (2:ℕ)^12 by decide,←pow_add,Nat.add_sub_of_le hs]

namespace Cycle
variable (h : Cycle b n)
include h

theorem cut_expense (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s))
    (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s) :
    64*expense (fast b n s) b n ≤ 65*2^(k+s)*(B b+1) := by
  obtain ⟨h1,h2⟩ := panel_fits b s hs
  have ht := h.drop_time hc E
  have hh := h.covered_kept he
  have hv := kept_split b n s E
  have hu := Nat.mul_le_mul_right (2^s*(B b+1)) hk
  have hb := Nat.mul_le_mul_left (E.card+1) h1.le
  rw [pow_add]
  unfold T at ht
  unfold expense
  linarith only [ht,hh,hv,hu,hb,h1,h2,Nat.mul_le_mul_left (E.card+1) h2.le,
    Nat.zero_le (E.card * panel b s),Nat.zero_le (B b)]

end Cycle
end ZeroSpacing

