import StockSpan
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def sizeCeiling (s : ℕ) := 1728*4^s*(Word.spanLimit (2*s^2) (s-5))^2
namespace Cycle
variable (h : Cycle b n)
include h

theorem square_clock (hc : ¬(X n).Prime) :
    X b ≤ 1728*4^(sizes b n).card*(K b n+1)^2 := by
  have hb : B b*B b ≤ 12*X b := by
    have hv : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  have hh := Nat.mul_le_mul (h.size_bound hc) (h.size_bound hc)
  rw [mul_mul_mul_comm _ (B b)] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0<X b by unfold X;omega)
  apply (hh.trans (Nat.mul_le_mul_left _ hb)).trans
  rw [show 4=2^2 by decide,pow_right_comm]
  exact le_of_eq (by ring)

theorem size_ceiling (hc : ¬(X n).Prime) : X b ≤ sizeCeiling (sizes b n).card := by
  obtain ⟨l,hw,hl,hd,he⟩ := h.word_total h.lt le_rfl
  have h7 := h.seven_sizes hc
  have hv : ∀ x ∈ l, x ∈ sizes b n := by
    intro x hx
    obtain ⟨i,hi,hj,hg,rfl⟩ := he x hx
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,hj⟩,hg⟩)
  have hf : ∀ x ∈ sizes b n, 1<x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_events.mp hi).2
  have ht := hw.span_dichotomy (n:=(sizes b n).card-5) hv (by omega) hf (by omega) rfl
  unfold sizeCeiling
  rcases ht with ht|ht
  · rw [hl] at ht
    exact (h.square_clock hc).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
  have hh := h.time501 hc
  rw [h.stop] at hd
  unfold T at hh
  exact le_trans (by omega : X b ≤ 3*(Word.spanLimit (2*(sizes b n).card^2)
    ((sizes b n).card-5))^2) (Nat.mul_le_mul_right _
      ((by decide : 3 ≤ 1728).trans (Nat.le_mul_of_pos_right _ (by positivity))))

end Cycle
end ZeroSpacing

