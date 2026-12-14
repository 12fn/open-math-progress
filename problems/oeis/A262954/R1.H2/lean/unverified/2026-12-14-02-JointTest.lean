import Prefix
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem basic (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n)
    (hu : 0≤u) (hm : ∀ i<height n, u ≤ (model n i).re)
    (hb : ∀ i<height n, ∀ X, 1≤X → X≤2*spanT n → -u/4 ≤ front n i X) :
    (↑(8*n+1:ℕ):ℝ)*length n*u ≤ 3456 := by
  have he : length n*(u/2)/216 ≤ measure n r (oscillatory n)+measure n r (model n) := by
    unfold measure
    rw [← Complex.add_re,← Spectrum.smear_add]
    apply smear_lower (grid_pos n) (by rw [zero_add,total])
    intro b hh
    rw [mul_comm, mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (spread hn b r) (show 0≤u/2 by positivity)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have ho : b+i<height n := by have := mem_range.mp hi;omega
    rw [mask,mask,← mul_add,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (square_nn ..)
    linarith only [hm _ ho,osc_lower hn ho hu (hb _ ho)]
  have h := he.trans (bias hn hr ht)
  rw [le_div_iff₀ (by positivity)] at h
  linarith only [h]

def negativeSum (n : ℕ) (u : ℝ) := ∃ i<height n, ∃ X, grid n < 112*X ∧ X ≤ 2*spanT n ∧
  front n i X < -u/4

theorem alternative (hn : 40000000<n) (hf : ¬GoalAt n) (hu : 0≤u)
    (h : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u) :
    (∃ i<height n, (model n i).re < u) ∨ negativeSum n u := by
  obtain ⟨r,hr,hh⟩ := one hf (setup hn) (by have := height_pos hn;omega)
  by_cases hm : ∃ i<height n, (model n i).re < u
  · exact .inl hm
  push Not at hm
  have hb := mt (basic hn hh hr hu hm) h.not_ge
  push Not at hb
  obtain ⟨i,hi,X,hx,ht,he⟩ := hb
  refine Or.inr ⟨i,hi,X,?_,ht,he⟩
  by_contra! hd
  rw [front_eq,Ioc_eq_empty_of_le (by omega : X≤grid n/112),sum_empty] at he
  linarith

def critical (n : ℕ) :=
  Majority.suspect n ∧ singular n ∧ (∃ r<height n, locked n r) ∧
  ((∃ i<height n, (model n i).re < 1/(height n:ℝ)) ∨ negativeSum n (1/(height n:ℝ)))

theorem critical_of (hn : 40000000<n) (hf : ¬GoalAt n) : critical n := by
  have hh := height_pos hn
  have hp : (0:ℝ)<height n := by exact_mod_cast (show 0<height n by omega)
  refine ⟨Majority.forced hn hf,rank hn hf,aligned hn hf,alternative hn hf (by positivity) ?_⟩
  have h : (height n:ℝ) ≤ 2*length n := by exact_mod_cast length_large n
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ hp]
  have hl : 6912 < (↑(8*n+1:ℕ):ℝ) := by exact_mod_cast (show 6912<8*n+1 by omega)
  nlinarith only [h,mul_lt_mul_of_pos_right hl (show (0:ℝ)<length n by linarith)]

theorem reduced :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 40000000<n → Remaining.admissible n →
      critical n → ¬(Twist.emptyCase n ∨ Twist.loneCase n) := by
  rw [Twist.equivalent]
  refine ⟨fun h n hn ha _ => h n hn ha,fun h n hn ha hf => ?_⟩
  exact h n hn ha (critical_of hn ((Twist.failure_iff (by omega)).mpr hf)) hf

end
end A262954.Wide
