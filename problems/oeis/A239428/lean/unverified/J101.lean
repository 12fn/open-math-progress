import J100
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def colors (k : ℕ) := Icc 1 (k^3) ×ˢ (univ : Finset Bool)

def layer (N : ℕ) (i : ℕ × Bool) := (enters N).filter (gateAt i.1 i.2)

def waste (N H Y k : ℕ) :=
  (colors k).biUnion fun i => losers (layer N i) (blocked Y) (allowance H k)

theorem colors_card (k : ℕ) : (colors k).card = 2*k^3 := by
  simp [colors,Nat.card_Icc,mul_comm]

theorem Setup.layer_gate (h : Setup N H Y k Z) {i : ℕ × Bool} (hi : i ∈ colors k) :
    Moment.Gate (layer N i) N Z (Moment.offset i.1 i.2) ∧
      Moment.offset i.1 i.2 ≤ 3*k^3 := by
  have hz := h.basic
  have hp : 1 ≤ N := by have := h.hi;omega
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp (mem_product.mp hi).1
  have he : 0 < Moment.offset i.1 i.2 ∧ Moment.offset i.1 i.2 ≤ 3*k^3 := by
    unfold Moment.offset;split <;> omega
  refine ⟨⟨fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1,hz.2.2.2.2,he.1,?_⟩,he.2⟩
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  obtain ⟨ha,_,_,hb⟩ := enter_info hp hx
  exact ⟨hb,Moment.affine (by omega) hg⟩

theorem Setup.waste_cost (h : Setup N H Y k Z) :
    2^130*(waste N H Y k).card*H ≤ N := by
  have ht (i) (hi : i ∈ colors k) :
      (losers (layer N i) (blocked Y) (allowance H k)).card*H*k^5 ≤ 2^100*N :=
    h.dropped (h.layer_gate hi).1 (h.layer_gate hi).2
  have he := sum_le_sum ht
  rw [← sum_mul,← sum_mul,sum_const,smul_eq_mul,colors_card] at he
  have ha : (waste N H Y k).card*H*k^5 ≤ 2*k^3*(2^100*N) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)).trans he
  have hb : 2^231 ≤ k^2 := (show 2^231 ≤ (2^220)^2 by decide).trans (Nat.pow_le_pow_left h.big _)
  apply le_of_mul_le_mul_right _ (show 0 < k^5 by have := h.big;positivity)
  linarith only [ha,Nat.mul_le_mul_right (N*k^3) hb]

end
end A239428.Thin
