import FiveSize
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_lower {x y d a b L : ℕ} (hx : 2000 ≤ x) (hd : 0<d) (ha : 0<a) (hb : 0<b)
    (hab : a+b=5*d) (hl : a*x<y*d) (hu : 5*y ≤ 12*x)
    (hw : L^d*(a^a*b^b)^2 ≤ ((a+b)^(a+b))^2) :
    L^x ≤ ((a+b)*(5*x)*fiveA y x)^2 := by
  let k := a*x/d
  have hk := Nat.div_mul_le_self (a*x) d
  change k*d ≤ a*x at hk
  have hk' : a*x<(k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  have hky : k<y := (Nat.div_lt_iff_lt_mul hd).mpr hl
  have hkn : k≤5*x-1 := by omega
  have hlo : k*b ≤ (5*x-1-k+1)*a := by
    have hh := congrArg (k*·) hab
    rw [show 5*x-1-k+1=5*x-k by omega,Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    nlinarith
  have hup : (5*x-1-k)*a ≤ (k+1)*b := by
    have hh := congrArg ((k+1)*·) hab
    rw [show 5*x-1-k=5*x-(k+1) by omega,Nat.sub_mul]
    rw [Nat.sub_le_iff_le_add]
    nlinarith
  have hw' := wt_lower ha hb hkn hlo hup
  have hlt : (5*x-1).choose k ≤ fiveA y x := by
    apply (Nat.choose_le_choose k (by omega : 5*x-1≤5*x)).trans
    have hinc (i : ℕ) (hi : k≤ i) (hi' : i≤y-1) : (5*x).choose k ≤ (5*x).choose i := by
      induction i,hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact hinc _ (by omega) le_rfl
  have h1 : (a+b)^(5*x) ≤ (a+b)*(5*x)*fiveA y x*(a^k*b^(5*x-1-k)) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 5*x)] at hw'
    rw [show 5*x=5*x-1+1 by omega,pow_succ']
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 5*x)]
    apply (Nat.mul_le_mul_left _ hw').trans
    convert! Nat.mul_le_mul_left ((a+b)*(5*x)*a^k*b^(5*x-1-k)) hlt using 1 <;> ring
  have ht : (5*x-1-k)*d ≤ b*x := by
    rw [show 5*x-1-k=5*x-(k+1) by omega,Nat.sub_mul]
    rw [Nat.sub_le_iff_le_add]
    nlinarith [congrArg (· * x) hab]
  have h2 := Nat.pow_le_pow_left h1 d
  rw [mul_pow,mul_pow (a^k),← pow_mul,← pow_mul,← pow_mul,show 5*x*d=(a+b)*x by rw [hab];ring,
    pow_mul (a+b)] at h2
  have h3 : ((a+b)^(a+b))^x ≤ ((a+b)*(5*x)*fiveA y x)^d*(a^a*b^b)^x := by
    refine h2.trans ?_
    rw [mul_pow (a^a),← pow_mul a a x,← pow_mul b b x]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right ha hk) (Nat.pow_le_pow_right hb ht))
  let s := (a+b)*(5*x)*fiveA y x
  let z := a^a*b^b
  have h4 : (L^x)^d*(z^x)^2 ≤ (s^2)^d*(z^x)^2 := calc
    _ = (L^d*z^2)^x := by rw [mul_pow (L^d),← pow_mul L x d,← pow_mul z x 2,← pow_mul L d x,← pow_mul z 2 x,mul_comm d x,mul_comm 2 x]
    _ ≤ (((a+b)^(a+b))^2)^x := Nat.pow_le_pow_left hw _
    _ = (((a+b)^(a+b))^x)^2 := by rw [← pow_mul _ 2 x,mul_comm 2 x,pow_mul _ x 2]
    _ ≤ (s^d*z^x)^2 := Nat.pow_le_pow_left h3 2
    _ = _ := by rw [mul_pow,← pow_mul _ d 2,mul_comm d 2,pow_mul _ 2 d]
  exact (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.mul_le_mul_right_iff (by dsimp [z];positivity : 0<(z^x)^2)).mp h4)
