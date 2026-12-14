import WideG
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def square (n r i : ℕ) :=
  (coord 1 (height n) i - coord 1 (height n) r)^2

theorem square_poly (hr : r < height n) : Poly 1 (height n) 2 4 (square n r) := by
  have h₁ : |-coord 1 (height n) r| ≤ 1 := by rw [abs_neg];exact coord_le hr
  have h₂ := ((single_coord 1 (height n)).add (Majority.Poly.const h₁)).pow 2
  unfold square
  simpa only [sub_eq_add_neg,one_mul,show ((1:ℝ)+1)^2=4 by norm_num] using h₂

theorem small_square (hn : 40000000<n) (hr : uniqueAt n (height n) r) (ht : r<height n)
    (hc : c=1 ∨ c=2) :
    ‖sample n c (square n r)‖ ≤ 4/(↑(8*n+1:ℕ):ℝ) := by
  exact tiny hn hr hc (square_poly ht) (Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ 8*n+1))) (by simp [square])

theorem square_nn (n r i : ℕ) : 0 ≤ square n r i := sq_nonneg _

theorem pair_lower (h : 0<H) (ha : H ≤ 2*A) (hb : 3≤A) (i r : ℕ) :
    (1:ℝ)/72 ≤ ((i:ℝ)/H-r/(H:ℝ))^2+((↑(i+A/2:ℕ):ℝ)/H-r/(H:ℝ))^2 := by
  let x := (i:ℝ)/H-r/(H:ℝ)
  let y := (↑(i+A/2:ℕ):ℝ)/H-r/(H:ℝ)
  have hv : 1/6 ≤ y-x := by
    unfold x y
    rw [sub_sub_sub_cancel_right,← sub_div,Nat.cast_add,add_sub_cancel_left,
      div_le_div_iff₀ (by norm_num) (by positivity),one_mul]
    exact_mod_cast (show H ≤ A/2*6 by omega)
  change 1/72 ≤ x^2+y^2
  nlinarith only [sq_nonneg (x+y),sq_nonneg (y-x-1/6),hv]

theorem spread (hn : 40000000<n) (b r : ℕ) :
    (length n:ℝ)/216 ≤ ∑ i ∈ range (length n),square n r (b+i) := by
  let A := length n
  have ha := length_large n
  have hp := height_pos hn
  have hb : 3≤A := by unfold A;omega
  have he (i) (_ : i ∈ range (A/2)) :
      (1:ℝ)/72 ≤ square n r (b+i)+square n r (b+(A/2+i)) := by
    simp only [square,location,show b+(A/2+i) = b+i+length n/2 by unfold A;omega]
    exact pair_lower (by omega) ha hb _ _
  have hh := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at hh
  have hu := sum_range_add (fun i => square n r (b+i)) (A/2) (A/2)
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun i => square n r (b+i))
    (range_mono (by omega : A/2+A/2≤A)) (fun i _ _ => square_nn ..)
  rw [hu] at hl
  apply le_trans _ (hh.trans hl)
  have hv : (length n:ℝ) ≤ 3*↑(A/2:ℕ) := by
    exact_mod_cast (show A ≤ 3*(A/2) by omega)
  linarith

end
end A262954.Wide
