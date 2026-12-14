import LiftVote
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

open Wave
variable {f : ℕ → ℝ}

def wave (f : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℂ := f i * e (i*t)

theorem translate (W A q b s : ℕ) (g : ℕ → ℂ) :
    smear W A q g (s+b) = smear W A q (fun i => g (s+i)) b := by
  induction q generalizing b with
  | zero => simp only [smear,add_assoc]
  | succ q ih => simp only [smear,add_assoc,ih]

theorem split_shift (W A q s : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    smear W A q (wave f t) s = e (s*t)*smear W A q (wave f t) 0 +
      e (s*t)*smear W A q (wave (fun i => f (s+i)-f i) t) 0 := by
  have he : (fun i => wave f t (s+i)) = fun i => e (s*t)*
      (wave f t i + wave (fun i => f (s+i)-f i) t i) := by
    funext i
    simp only [wave,Nat.cast_add,add_mul,e_add,Complex.ofReal_sub]
    ring
  have ht := translate W A q 0 s (wave f t)
  rw [add_zero,he,smear_mul,Spectrum.smear_add,mul_add] at ht
  exact ht

theorem shrink (hw : 0<W) (ht : ‖G W t / W‖ ≤ 1/2)
    (hj : 8*j*W ≤ H) (ha : A+q*W≤H) (hf : Poly n H j u f) :
    ‖smear W A q (wave f t) 0‖ ≤ A*u*(3/4:ℝ)^q := by
  have hp : 0≤u := hf.nn
  induction q generalizing f u with
  | zero =>
    rw [smear,pow_zero,mul_one]
    apply LowFreq.range_norm
    intro i hi
    simp only [wave,zero_add,_root_.norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hf.le (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    have hH : 0<H := by omega
    have ha' : A+q*W≤H := by omega
    let R := fun (s : ℕ) => e (s*t)*smear W A q (wave (fun i => f (s+i)-f i) t) 0
    have hv : ‖∑ s ∈ range W,R s‖ ≤ W*(A*(u/4)*(3/4:ℝ)^q) := by
      apply LowFreq.range_norm
      intro s hs
      unfold R
      rw [_root_.norm_mul,e_norm,one_mul]
      exact ih ha' (hf.jump hH hs.le hj) (by positivity)
    have he : smear W A (q+1) (wave f t) 0 =
        G W t / W * smear W A q (wave f t) 0 + (∑ s ∈ range W,R s)/W := by
      rw [smear]
      simp only [zero_add]
      rw [sum_congr rfl (fun s _ => split_shift W A q s f t),sum_add_distrib,← sum_mul,add_div]
      unfold G R
      ring
    rw [he]
    apply (norm_add_le ..).trans
    rw [_root_.norm_mul,norm_div (∑ s ∈ range W,R s),Complex.norm_natCast]
    apply (add_le_add (mul_le_mul ht (ih ha' hf hp) (norm_nonneg _) (by norm_num))
      (div_le_div_of_nonneg_right hv (Nat.cast_nonneg _))).trans
    rw [mul_div_cancel_left₀ _ (by positivity),pow_succ]
    exact le_of_eq (by ring)

end
end A262954.Majority
