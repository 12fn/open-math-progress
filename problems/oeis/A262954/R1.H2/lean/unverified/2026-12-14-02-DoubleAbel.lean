import DropFront
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
variable {f g : ℕ → ℝ}

theorem segments.res_weight (hf : segments f H ε) (ht : 8*n+1 ≤ T^2)
    (h : ∀ {U R}, U≤R → R≤T^2 → 0≤g U ∧ g U ≤ g R) :
    segments (fun i => g (res n i)*f i) H (g (8*n+1)*ε) := by
  have h₀ (i) : res n i ≤ 8*n+1 := by unfold res;omega
  intro a b ha hb
  apply dec_sum hf ha hb (h le_rfl ht).1 (fun i _ _ => h (h₀ i) ht)
  intro i j _ hi _
  have hh : res n j ≤ res n i := by unfold res;have := Nat.pow_le_pow_left hi 4;omega
  exact (h hh ((h₀ i).trans ht)).2

def expense (n d : ℕ) := plusDrop (spanT n) (12*bits n) d (8*n+1) +
  minusDrop (spanT n) (12*bits n) d (8*n+1)

theorem segments.at_drop (hn : 40000000<n) (hf : segments f (height n) ε)
    (hd : d ∈ transition (spanT n)) :
    segments (fun i => drops n d i*f i) (height n) (expense n d*ε) := by
  have hh := (mem_Icc.mp hd).1
  have h₁ := hf.res_weight (setup hn).upper
    (g:=plusDrop (spanT n) (12*bits n) d) (fun hu hr => plus_mono (span_big hn) hh hu hr _)
  have h₂ := hf.res_weight (setup hn).upper
    (g:=minusDrop (spanT n) (12*bits n) d) (fun hu hr => minus_mono (span_big hn) hh hu hr _)
  intro a b ha hb
  simp only [drops,sub_mul,sum_sub_distrib,expense,add_mul]
  exact (abs_sub ..).trans (add_le_add (h₁ a b ha hb) (h₂ a b ha hb))

def rectangles (n : ℕ) (ε : ℝ) := ∀ d ∈ transition (spanT n),
  segments (fun i => front n i d) (height n) ε

def cost (n : ℕ) := 2+2*peak (12*bits n)

theorem rect_bound (hn : 40000000<n) (hr : r<height n) (he : 0≤ε) (hf : rectangles n ε) :
    segments (fun i => (mask (square n r) (oscillatory n) i).re) (height n) (cost n*ε) := by
  intro a b ha hb
  have heq (i) (hi : i ∈ Ico a b) : (mask (square n r) (oscillatory n) i).re =
      ∑ d ∈ transition (spanT n), drops n d i * (square n r i * front n i d) := by
    rw [mask,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      osc_front hn ((mem_Ico.mp hi).2.trans_le hb),mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [sum_congr rfl heq,sum_comm]
  apply (abs_sum_le_sum_abs ..).trans
  have h : ∑ d ∈ transition (spanT n), expense n d ≤ cost n :=
    mass_both (span_big hn) (setup hn).upper _
  apply le_trans _ (mul_le_mul_of_nonneg_right h he)
  rw [sum_mul]
  exact sum_le_sum fun d hd => ((hf d hd).masked hr).at_drop hn hd a b ha hb

end
end A262954.Wide
