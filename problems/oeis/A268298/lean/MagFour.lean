import EDeep
open Finset OMA.S_oeis_a268298
namespace A268298

lemma mag_four {P j : ℕ} (hj : 0 < j) (h : 18*(j+1)^2 ≤ P) :
    4*mag P j ≤ mag P (j+1) := by
  let n := P/(j+1)
  let m := P/j
  have hn : 18*(j+1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr (by nlinarith)
  have hm : n ≤ m := Nat.div_le_div_left (by omega) hj
  have ha : j*m ≤ P := Nat.mul_div_le _ _
  have hb : P < (j+1)*(n+1) := Nat.lt_mul_div_succ P (by omega)
  have hd : j*(m-n) ≤ n+j := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith
  have hx := binom_compare (m := m) (n := n) (k := j-1) (by omega) hm (by
    rw [mul_assoc]
    have hh := Nat.mul_le_mul_right (m-n) (show j-1 ≤ j by omega)
    omega)
  have he : n.choose j * j = n.choose (j-1)*(n-(j-1)) := by
    simpa only [Nat.sub_add_cancel hj] using Nat.choose_succ_right_eq n (j-1)
  rw [mag,mag,Nat.add_sub_cancel]
  change 4*m.choose (j-1) ≤ n.choose j
  apply (Nat.mul_le_mul_right_iff hj).mp
  rw [he]
  nlinarith [Nat.mul_le_mul_right j hx,
    Nat.mul_le_mul_left (n.choose (j-1)) (by omega : 17*j ≤ n-(j-1))]

lemma mag_total_four {P d : ℕ} (hd : 0 < d) (h : 18*d^2 ≤ P) :
    2*(∑ i ∈ Ico 1 d, mag P i) < mag P d := by
  induction d, hd using Nat.le_induction with
  | base => simp [mag]
  | succ d hd ih =>
    have hh := ih (by nlinarith)
    have h' := mag_four hd h
    rw [sum_Ico_succ_top (show 1 ≤ d from hd)]
    omega

