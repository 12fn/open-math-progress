import BoxCost4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
lemma cost_point {A : ℝ} (hA : 0<A) (hq : q ∈ eligible p K) (h : A≤log q) :
    A* #(captures q K) ≤ A*(K:ℝ)^2*(2/q)+8*K*cost q+72*log q := by
  have he := (eligible_spec.mp hq).1
  have hp := he.1.pos
  have hu : (q:ℝ)* #(captures q K) ≤ 2*((K:ℝ)+2*fringe q)^2 := by
    exact_mod_cast captures_card he.1 he.2.1 K
  have ht : (fringe q:ℝ)^2≤9*q := by exact_mod_cast fringe_lim he.1
  apply le_of_mul_le_mul_left _ (show 0<(q:ℝ) by positivity)
  have hv := mul_le_mul_of_nonneg_left h (show 0≤(K:ℝ)*fringe q by positivity)
  have hw := mul_le_mul_of_nonneg_left h (show 0≤(q:ℝ) by positivity)
  rw [cost]
  have hr : (q:ℝ)*(A*(K:ℝ)^2*(2/q)+8*K*((fringe q:ℝ)*log q/q)+72*log q)=
      2*A*K^2+8*(K:ℝ)*fringe q*log q+72*(q:ℝ)*log q := by field_simp
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left hu hA.le,hv,hw,mul_le_mul_of_nonneg_left ht hA.le]

lemma cost_total [Fact p.Prime] {A : ℝ} (hA : 0<A) (hK : K<p)
    (h : ∀ q ∈ eligible p K, A≤log q) :
    A* #(targets p K) ≤ A*(K:ℝ)^2*(∑ q ∈ eligible p K, 2/(q:ℝ))+648*K^2 := by
  have hh : #(targets p K) ≤ ∑ q ∈ eligible p K, #(captures q K) :=
    (card_le_card (cover hK)).trans card_biUnion_le
  have hu : (#(targets p K):ℝ) ≤ ∑ q ∈ eligible p K, (#(captures q K):ℝ) := by exact_mod_cast hh
  have hv := mul_le_mul_of_nonneg_left hu hA.le
  rw [mul_sum] at hv
  have ht := hv.trans (sum_le_sum (fun q hq => cost_point hA hq (h q hq)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ht
  have h₁ := theta (N:=2*K^2) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,(eligible_spec.mp hq).2⟩)
  have h₂ := cost_sum (N:=2*K) (s:=eligible p K)
    (fun q hq => ⟨(eligible_spec.mp hq).1.1,by nlinarith [(eligible_spec.mp hq).2]⟩)
  push_cast at h₁ h₂
  linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) K)]


end FourSquareRefinement.Boxes
