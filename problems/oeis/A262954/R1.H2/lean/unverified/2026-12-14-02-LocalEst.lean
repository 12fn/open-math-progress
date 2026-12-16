import LocalTri
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem local_est (a : ℕ) (z : ℝ) (ht : 0≤t) :
    (a+1:ℝ)*bell (z-61/250*a*t) ≤
      ∑ j ∈ range (a+1), (j+1:ℝ)*bell (z-j*t) := by
  obtain ⟨f,g,hp,hf,hg,hx,he⟩ := cert_real a
  let v := max 0 (z-61/250*a*t)
  let u := fun j : ℕ => max 0 (z-j*t)
  have hm : v ≤ ∑ j ∈ range (a+1), f j*u j := by
    refine max_le (sum_nonneg fun j _ => mul_nonneg (hp j).1 (le_max_left ..)) ?_
    calc
      _ ≤ (∑ j ∈ range (a+1), f j)*z - (∑ j ∈ range (a+1), (j:ℝ)*f j)*t := by
        rw [hf,one_mul]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right hx ht) _
      _ = ∑ j ∈ range (a+1), f j*(z-j*t) := by
        rw [sum_mul,sum_mul,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_right ..) (hp j).1
  have hv : 0≤v := le_max_left ..
  apply le_trans _ (sum_le_sum (s:=range (a+1)) fun j hj =>
    compare11 (u:=u j) (le_max_left ..) hv (hp j).1 (hp j).2 (by positivity) (by positivity) (he j hj))
  rw [← mul_sum,sum_sub_distrib,← sum_mul,← sum_mul]
  simp only [mul_assoc (11:ℝ),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change v^11 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg hv 10),
    mul_le_mul_of_nonneg_right hg (pow_nonneg hv 11)]

end
end A262954.Window
