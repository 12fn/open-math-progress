import D1
namespace A239428.Triangle
open Finset Lag Edge Scale

theorem U_mono (h : ℕ) {m n : ℕ} (hm : m ≤ n) : U h m ≤ U h n :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)

theorem upper (h n : ℕ) : T h n ≤ U h n := by
  have hr : (∑ j ∈ range (n+1), (moving h (n-j))^2) = U h n := by
    simpa [U] using sum_range_reflect (fun j => (moving h j)^2) (n+1)
  have hs : ∀ j ∈ range (n+1), 2*(moving h j*moving h (n-j)) ≤
      (moving h j)^2+(moving h (n-j))^2 := by
    intro j hj
    linarith only [sq_nonneg (moving h j-moving h (n-j))]
  have ht := sum_le_sum hs
  rw [← mul_sum,sum_add_distrib,hr] at ht
  change 2*T h n ≤ U h n + U h n at ht
  omega

theorem bound (h n : ℕ) : T (2*h) n ≤ T h n + 3*U h n := by
  rw [double]
  have hh := (upper h (n-h)).trans (U_mono h (Nat.sub_le ..))
  have hh' := (upper h (n-2*h)).trans (U_mono h (Nat.sub_le ..))
  omega

theorem lower (h n : ℕ) : 2*(S h n)^2 ≤ ((n:ℤ)+1)*(U h n+T h n) :=
  reflection_bound _ _

theorem variance {a b : ℤ} (hb : 0 < b) (ha : b ≤ a)
    {h n : ℕ} (hj : a*T h n < b*T (2*h) n) :
    2*(a-b)*(S h n)^2 < (a+2*b)*((n:ℤ)+1)*U h n := by
  have hs : (a-b)*T h n < 3*b*U h n := by
    linarith only [hj,mul_le_mul_of_nonneg_left (bound h n) hb.le]
  linarith only [mul_le_mul_of_nonneg_left (lower h n) (sub_nonneg.mpr ha),
    mul_lt_mul_of_pos_left hs (by positivity : 0 < (n:ℤ)+1)]

theorem tame {h n : ℕ} (hv : 10*((n:ℤ)+1)*U h n ≤ 11*(S h n)^2) :
    3*T (2*h) n ≤ 14*T h n := by
  by_contra! hf
  linarith only [hv,variance (by decide : (0:ℤ)<3) (by decide : (3:ℤ)≤14) hf]

end A239428.Triangle
