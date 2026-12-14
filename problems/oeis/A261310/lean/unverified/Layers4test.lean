import Giant4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def fastTotal (b n s h : ℕ) := ∑ i ∈ range h, 2*(fast b n (s+i)).card
def exponentSum (b n s h : ℕ) := 2*(s-1)*(fast b n s).card + fastTotal b n s h

theorem fast_decr (b n s : ℕ) : fast b n (s+1) ⊆ fast b n s := by
  intro i hi
  obtain ⟨hv,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hv,lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))) hg⟩

theorem fastTotal_step (b n s t : ℕ) :
    fastTotal b n s (t+1) = 2*(fast b n s).card + fastTotal b n (s+1) t := by
  rw [fastTotal,fastTotal,sum_range_succ',Nat.add_zero,add_comm]
  simp only [Nat.add_right_comm s _ 1,←Nat.add_assoc]

theorem exponent_one {s : ℕ} (hs : 1 ≤ s) (b n : ℕ) :
    exponentSum b n s 1 = 2*s*(fast b n s).card := by
  rw [exponentSum,fastTotal_step,fastTotal,range_zero,sum_empty,add_zero,
    ← add_mul,show 2*(s-1)+2=2*s by omega]

theorem exponent_step {s : ℕ} (hs : 1 ≤ s) (b n t : ℕ) :
    exponentSum b n s (t+1) =
      2*s*(fast b n s \ fast b n (s+1)).card + exponentSum b n (s+1) t := by
  rw [exponentSum,exponentSum,fastTotal_step,Nat.add_sub_cancel,←add_assoc,←add_mul,
    show 2*(s-1)+2=2*s by omega,←add_assoc,←mul_add,card_sdiff_add_card_eq_card (fast_decr _ _ _)]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fast_subprod {s : ℕ} {S : Finset ℕ} (hs : S ⊆ fast b n s) :
    2^(2*s*S.card) * (∏ i ∈ S, gapTime b n i) ≤ ∏ i ∈ S, g i := by
  have hu := prod_le_prod' (s:=S) (fun i hi => (h.fast_jump (hs hi)).le)
  rw [prod_mul_distrib,prod_const,←pow_mul] at hu
  exact hu

theorem fast_total_prod {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    2^exponentSum b n s t * (∏ i ∈ fast b n s, gapTime b n i) ≤ ∏ i ∈ fast b n s, g i := by
  induction t,ht using Nat.le_induction generalizing s with
  | base =>
    rw [exponent_one hs]
    exact h.fast_subprod (Subset.refl _)
  | succ t ht ih =>
    have hh := h.fast_subprod (sdiff_subset (s₁ := fast b n s) (s₂ := fast b n (s+1)))
    have hu := Nat.mul_le_mul hh (ih (Nat.le_succ _ |>.trans' hs))
    rw [mul_mul_mul_comm,←pow_add,prod_sdiff (fast_decr b n s),prod_sdiff (fast_decr b n s),
      ←exponent_step hs] at hu
    exact hu

end Cycle
end ZeroSpacing

