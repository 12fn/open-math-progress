import Paid
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

variable {f : ℕ → ℝ}

def bundle (P W a A q k b h : ℕ) (f : ℕ → ℝ) :=
    box P W h^k * e (((b:ℝ)-a)*(h/(P:ℝ))) * smear W A q (Majority.wave f (h/(P:ℝ))) 0

def weave (P W a A q k b : ℕ) (f : ℕ → ℝ) :=
    ∑ h ∈ highBand W P, bundle P W a A q k b h f

theorem weave_zero (P W a A k b : ℕ) (f : ℕ → ℝ) :
    weave P W a A 0 k b f = ∑ i ∈ range A, (f i:ℂ)*trail P W k (b+i) a := by
  simp only [weave,bundle,smear,zero_add,Majority.wave,trail,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => ?_
  rw [Nat.cast_add,show ((b:ℝ)+i-a)*(h/(P:ℝ))=((b:ℝ)-a)*(h/(P:ℝ))+(i:ℝ)*(h/(P:ℝ)) by ring,
    e_add];ring

theorem sm_step (W A q : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    smear W A (q+1) (Majority.wave f t) 0 =
        G W t / W * smear W A q (Majority.wave f t) 0 +
        (∑ s ∈ range W, e (s*t)*smear W A q (Majority.wave (fun i => f (s+i)-f i) t) 0)/W := by
  rw [smear]
  simp only [zero_add]
  rw [sum_congr rfl (fun s _ => Majority.split_shift W A q s f t),sum_add_distrib,← sum_mul,add_div]
  unfold G
  ring

theorem bundle_step (P W a A q k b h : ℕ) (f : ℕ → ℝ) :
    bundle P W a A (q+1) k b h f = bundle P W a A q (k+1) b h f +
     (∑ s ∈ range W, bundle P W a A q k (b+s) h (fun i => f (s+i)-f i))/W := by
  unfold bundle
  rw [sm_step,mul_add,← mul_div_assoc _ _ (W:ℂ),mul_sum]
  congr 1
  · rw [pow_succ,box];ring
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [Nat.cast_add,show ((b:ℝ)+s-a)*(h/(P:ℝ))=((b:ℝ)-a)*(h/(P:ℝ))+(s:ℝ)*(h/(P:ℝ)) by ring,
    e_add];ring

theorem weave_succ (P W a A q k b : ℕ) (f : ℕ → ℝ) :
    weave P W a A (q+1) k b f = weave P W a A q (k+1) b f +
     (∑ s ∈ range W, weave P W a A q k (b+s) (fun i => f (s+i)-f i))/W := by
  simp only [weave,bundle_step,sum_add_distrib,← sum_div]
  rw [sum_comm (s:=range W)]

end
end A262954.Window
