import Spread
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def model (n i : ℕ) :=
  avg 1 n (height n) (spanT n) (12*bits n) i +
  avg 2 n (height n) (spanT n) (12*bits n) i

def oscillatory (n i : ℕ) :=
  layer (fun d => band d (grid n)) 1 n (height n) (spanT n) (12*bits n) i +
  layer (fun d => band d (grid n)) 2 n (height n) (spanT n) (12*bits n) i

def measure (n r : ℕ) (f : ℕ → ℂ) :=
  (smear (grid n) (length n) (order n) (mask (square n r) f) 0).re

theorem smear_lower {F : ℕ → ℂ} (hw : 0<W) (hh : b+A+q*W ≤ H)
    (hf : ∀ j, j+A ≤ H → u ≤ ∑ i ∈ range A, (F (j+i)).re) :
    u ≤ (smear W A q F b).re := by
  induction q generalizing b with
  | zero =>
    rw [smear,Complex.re_sum]
    exact hf b (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at hh
    have hh' : W*u ≤ (∑ i ∈ range W, (smear W A q F (b+i)).re) := by
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s:=range W) (fun i hi => ih (b:=b+i) (by have := mem_range.mp hi;omega)))
    rw [smear,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,
      le_div_iff₀ (by positivity),mul_comm]
    exact hh'

theorem lower (hn : 40000000<n) (hu : 0≤u)
    (hm : ∀ i<height n, u ≤ (model n i).re) (r : ℕ) :
    length n*u/216 ≤ measure n r (model n) := by
  unfold measure
  apply smear_lower (grid_pos n) (by rw [zero_add,total])
  intro b hb
  rw [mul_comm, mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (spread hn b r) hu).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mask,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_left (hm _ (by have := mem_range.mp hi;omega)) (square_nn ..)

theorem separate (n r : ℕ) :
    measure n r (oscillatory n) + measure n r (model n) =
      (sample n 1 (square n r)).re + (sample n 2 (square n r)).re := by
  unfold measure sample
  rw [← Complex.add_re,← Complex.add_re,← Spectrum.smear_add,← Spectrum.smear_add]
  congr 2
  funext i
  simp only [oscillatory,model,mask,kept,mul_add]
  ring

theorem bias (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n) :
    measure n r (oscillatory n) + measure n r (model n) ≤ 8/(↑(8*n+1:ℕ):ℝ) := by
  rw [separate]
  have hh (c) (hc : c=1 ∨ c=2) := (le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans (small_square hn hr ht hc))
  exact (add_le_add (hh 1 (.inl rfl)) (hh 2 (.inr rfl))).trans_eq (by ring)

theorem defeat (hn : 40000000<n) (hf : ¬GoalAt n) (hu : 0≤u)
    (hm : ∀ i<height n, u ≤ (model n i).re) :
    ∃ r<height n, locked n r ∧
      measure n r (oscillatory n) ≤ 8/(↑(8*n+1:ℕ):ℝ)-length n*u/216 := by
  obtain ⟨r,hr,h⟩ := one hf (setup hn) (by have := height_pos hn;omega)
  exact ⟨r,hr,recurrence hn h hr,by linarith only [bias hn h hr,lower hn hu hm r]⟩

end
end A262954.Wide
