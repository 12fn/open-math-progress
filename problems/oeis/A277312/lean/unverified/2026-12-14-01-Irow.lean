import Hprofile
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

def shiftSift (Y V d : ℕ) :=
  ((range (Y/d+1)).filter fun n =>
    (modulus (2*d) V).Coprime (linearPair 1 d 1 (d+1) n)).image (fun n => d*(n+1)+1)

lemma shift_bound {Y V d : ℕ} (hY : 2 ≤ Y) (hV : 2 ≤ V) (hd : 0 < d) (hdy : d ≤ Y) :
    ((shiftSift Y V d).card : ℝ) ≤
      (4 * Y * W Y ^ 3 / (Real.log V)^2) * (d:ℝ)⁻¹ + (V:ℝ)^990 := by
  have he : 2*d ≤ Y^5 :=
    (Nat.mul_le_mul hY hdy).trans ((sq Y).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have hr := ratio_bound (by omega : 1 ≤ Y) (by positivity : 0 < 2*d) he
  have hu : 1 ≤ W Y := by
    have h0 := Real.log_nonneg (show 1 ≤ 1 + Real.log Y by linarith [log_nat_nonneg Y])
    linarith [W_large (show 1 ≤ Y by omega)]
  have hN : ((Y/d+1:ℕ):ℝ) * (d:ℝ) ≤ 2 * Y := by
    have ht : (Y/d+1)*d ≤ 2*Y := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self Y d
      omega
    exact_mod_cast ht
  have h0 := ratio_pos (2*d)
  have hv : (1:ℝ) < V := by exact_mod_cast hV
  have hv0 := Real.log_pos hv
  have hh := sieve_bound (N:=Y/d+1) (g:=1) (b:=d) (m:=d+1) (L:=1)
    hV (by decide) hd (by decide) (by omega)
  rw [mul_one,mul_one] at hh
  refine le_trans (Nat.cast_le.mpr card_image_le) (hh.trans (add_le_add ?_
    (pow_le_pow_right₀ hv.le (by decide))))
  calc
    _ ≤ 2 * ((Y/d+1:ℕ):ℝ) * W Y ^ 3 / (Real.log V)^2 := by
      have h1 := (pow_le_pow_left₀ h0.le hr 2).trans (pow_le_pow_right₀ hu (by decide : 2 ≤ 3))
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [hN]
#print axioms shift_bound

end OMA.A277312
