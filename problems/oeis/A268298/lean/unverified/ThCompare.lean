import TmFactors
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_top {x y Y : ℕ} (hx : 1000≤x) (hy : 100*y≤401*x) (hY : x≤Y) (hle : Y≤y) :
    (133/100:ℝ)^(y-Y)*(Y.choose (x-1):ℝ) ≤ (y.choose (x-1):ℝ) := by
  have h := binom_iter_lo (n:=Y) (k:=x-1) (x:=133) (y:=100) (by omega) (y-Y)
    (by intro i hi;omega)
  rw [Nat.add_sub_of_le hle] at h
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((100:ℝ)^(y-Y))]
  exact_mod_cast h

lemma th_bot {x Y : ℕ} (hx : 1000≤x) (hy : 100*Y≤401*x) (d : ℕ) :
    (Y.choose (x+d-1):ℝ) ≤ (302/100:ℝ)^d*(Y.choose (x-1):ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := Nat.choose_succ_right_eq Y (x+d-1)
    have h1 : Y.choose (x+d-1+1)*100 ≤ 302*Y.choose (x+d-1) := by
      apply (Nat.mul_le_mul_right_iff (by omega : 0<x+d-1+1)).mp
      calc
        _ = Y.choose (x+d-1)*(Y-(x+d-1))*100 := by rw [mul_right_comm,he]
        _ ≤ Y.choose (x+d-1)*(302*(x+d-1+1)) := by rw [mul_assoc];apply Nat.mul_le_mul_left;omega
        _ = _ := by ring
    rw [show x+d.succ-1=x+d-1+1 by omega,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ)≤302/100))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast h1

lemma th_rate {d h : ℕ} (hh : 79*d≤20*h) :
    (101/100:ℝ)^d*(302/100:ℝ)^d ≤ (133/100:ℝ)^h := by
  have h1 : ((101/100:ℝ)*(302/100))^20 ≤ (133/100:ℝ)^79 := by norm_num
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ)≠0) (by positivity)
  rw [←mul_pow,←pow_mul,←pow_mul,mul_comm d, mul_comm h,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h1 d).trans (by
    rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) hh)

lemma th_compare {x y X Y : ℕ} (hx : 1000≤x) (hX : x<X) (hy : 100*y≤401*x)
    (hY : 79*x≤20*Y) (h : x*y=X*Y) :
    (1+(↑(X-x):ℝ)*(1/100))*(Y.choose (X-1):ℝ) ≤ (y.choose (x-1):ℝ) := by
  have hle : Y≤y := by nlinarith
  have hh : 79*(X-x) ≤ 20*(y-Y) := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0<x)).mp
    nlinarith [Nat.mul_le_mul_right (X-x) hY,show (X-x)*Y=x*(y-Y) by
      rw [Nat.sub_mul,Nat.mul_sub,h,mul_comm x Y]]
  have h1 := th_top hx hy (by omega : x≤Y) hle
  have h2 := th_bot hx (by omega : 100*Y≤401*x) (X-x)
  rw [Nat.add_sub_of_le hX.le] at h2
  have h3 := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤1/100) (X-x)
  rw [show (1:ℝ)+1/100=101/100 by norm_num] at h3
  exact (mul_le_mul h3 h2 (by positivity) (by positivity)).trans
    ((mul_assoc _ _ _).symm.le.trans
      ((mul_le_mul_of_nonneg_right (th_rate hh) (by positivity)).trans h1))

lemma th_short {x y X Y D : ℕ} (hx : 0<x) (he : x*y=X*Y) (hX : x<X) (hd : X-x<D)
    (hl : 4*D*x<D*Y+x) (hu : D*Y<4*D*x+x) : y=4*X := by
  let d := X-x
  have h1 : X=x+d := (Nat.add_sub_of_le hX.le).symm
  have h2 : Y≤y := by nlinarith
  have h3 : x*(y-Y)=d*Y := by rw [Nat.mul_sub,he,h1,add_mul,Nat.add_sub_cancel_left]
  have h4 : 4*d*x<d*Y+x := by
    by_cases hh : 4*x≤Y
    · nlinarith [Nat.mul_le_mul_left d hh]
    nlinarith [Nat.mul_le_mul_left (D-d) (by omega : Y≤4*x),show d≤D by exact hd.le,
      show (D-d)*Y=D*Y-d*Y by rw [Nat.sub_mul],Nat.mul_le_mul_right Y (show d≤D from hd.le)]
  have h5 : d*Y<4*d*x+x := by
    by_cases hh : Y≤4*x
    · nlinarith [Nat.mul_le_mul_left d hh]
    nlinarith [Nat.mul_le_mul_left (D-d) (by omega : 4*x≤Y),show d≤D by exact hd.le,
      show (D-d)*Y=D*Y-d*Y by rw [Nat.sub_mul],Nat.mul_le_mul_right Y (show d≤D from hd.le)]
  have h6 : y-Y=4*d := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with h|h <;> nlinarith [Nat.mul_le_mul_left x h]
  rw [h6] at h3
  have h7 : Y=4*x := (Nat.mul_left_cancel (show 0<d by omega) (by nlinarith : d*Y=d*(4*x)))
  omega
