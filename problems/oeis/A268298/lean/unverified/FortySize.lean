import PairFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma forty_growth {p : ℕ} (hp : 41 ≤ p) : (3*p^2)^3 < 2^p := by
  induction p,hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 p]
    have h : (10*(p+1))^6 ≤ (11*p)^6 := Nat.pow_le_pow_left (by omega) _
    nlinarith only [h,ih,show 0 ≤ p^6 by positivity]

lemma forty_upper {p Q t : ℕ} (hp : 41 ≤ p) (hQ : 0 < Q) (ht : t < Q*p) :
    ((t*p).choose Q)^3 < 2^(Q*p) := by
  have h := bin_upper_nat (n:=t*p) (a:=3*p^2) (b:=1) hQ (by
    nlinarith only [Nat.mul_le_mul_right p ht.le,show 0 ≤ Q*p^2 by positivity])
  rw [one_pow,one_mul] at h
  apply (Nat.pow_le_pow_left h 3).trans_lt
  rw [← pow_mul,mul_comm Q 3,pow_mul, mul_comm Q p,pow_mul]
  exact Nat.pow_lt_pow_left (forty_growth hp) hQ.ne'

lemma forty_lower {M e : ℕ} (hM : 2900 ≤ M) (hl : 2*M ≤ 29*e) (hu : 2*e ≤ M) :
    2^M < (M.choose e)^3 := by
  let x := M/29
  have hx : 100 ≤ x := by unfold x;omega
  have hh := weight_lower (n:=29*x) (k:=2*x) (a:=2) (b:=27) (c:=1400) (p:=x) (d:=1)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by decide)
  have h := exp_poly (k:=29) (c:=27) (a:=1024) (b:=1400) (by decide : 0 < 100)
    (by decide) hx (by decide) (by decide)
  have h1 : 1024^x < (29*x).choose (2*x) := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < 27*(29*x+1))).mp
    exact (h.trans_le hh).trans_eq (by ring)
  have h2 : (29*x).choose (2*x) ≤ M.choose e :=
    (Nat.choose_le_choose (2*x) (by unfold x;omega : 29*x ≤ M)).trans
      (bin_monotone_half (by unfold x;omega) hu)
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left (h1.trans_le h2) (by decide : 3 ≠ 0))
  rw [show (1024:ℕ)=2^10 by decide,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold x;omega)
#print axioms forty_lower
