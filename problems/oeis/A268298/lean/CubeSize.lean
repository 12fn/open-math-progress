import FactorEst
open Finset OMA.S_oeis_a268298
namespace A268298

lemma bin_monotone_half {n a b : ℕ} (ha : a ≤ b) (hb : 2*b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma bin_size_lower {p t h x : ℕ} (hx : p^2 ≤ x) (hp : 256 ≤ p) (ht : t < (x*p))
    (hh : h+t=(x*p)+1) (he : (t*p).choose (x-1) ≤ 2*(x*p).choose h) :
    2*x < h := by
  by_contra! hn
  have hp2 : 256 ≤ x := by nlinarith
  have hp3 : 256*x ≤ (x*p) := by nlinarith [Nat.mul_le_mul_right x hp]
  have hp4 : 256*(x*p) ≤ (x*p^2) := by nlinarith [Nat.mul_le_mul_right ((x*p)) hp]
  have hu := bin_upper_nat (n:=(x*p)) (a:=136*p) (b:=100) (by omega : 0 < 2*x)
    (by exact le_of_eq (by ring))
  have hl := bin_lower_nat (a:=195*p^2) (b:=100) (k:=x) (n:=t*p) (by
    have ht' : (x*p^2) ≤ t*p+2*(x*p) := by nlinarith [Nat.mul_le_mul_right p (show (x*p) ≤ t+2*x by omega)]
    nlinarith [Nat.sub_add_cancel (show x ≤ t*p+1 by omega)])
  have hs := choose_prev_lower (n:=t*p) (c:=p^2) (by omega : 0 < x) (by
    nlinarith [Nat.mul_le_mul_right p (show (x*p) ≤ t+2*x by omega)]) (by
      have h4 : t*p ≤ (x*p^2) := by nlinarith [Nat.mul_le_mul_right p ht.le]
      rw [show p^2*x=(x*p^2) by ring]
      omega)
  have hm := he.trans (Nat.mul_le_mul_left 2 (bin_monotone_half hn (by omega)))
  have hu' := Nat.mul_le_mul_left (100^(2*x)) hm
  rw [mul_left_comm] at hu'
  replace hu' := hu'.trans (Nat.mul_le_mul_left _ hu)
  have hv := exp_poly (a:=18496) (b:=19500) (c:=2) (k:=1) (by decide : 0 < 256)
    (by decide) hp2 (by decide +kernel) (by decide)
  simp only [one_mul] at hv
  have hx := Nat.mul_lt_mul_of_pos_right hv (by positivity : 0 < (p^2)^x)
  rw [mul_assoc,← mul_pow,← mul_pow,show 18496*p^2=(136*p)^2 by ring,
    ← pow_mul,show 19500*p^2=100*(195*p^2) by ring,mul_pow 100] at hx
  apply hx.not_ge
  apply (Nat.mul_le_mul_left _ hl).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)).trans
  rw [show ∀ (a b c : ℕ),a*(a*(b*c))=b*(a^2*c) by intros;ring]
  rw [← pow_mul,mul_comm x 2]
  apply (Nat.mul_le_mul_left _ hu').trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma bin_size_upper {p t h x : ℕ} (hx : p^2 ≤ x) (hp : 256 ≤ p) (ho : Odd x) (ht : t < (x*p))
    (ht' : 2*(x*p) < 3*t) (hh : h+t=(x*p)+1)
    (he : ((x*p)).choose h ≤ 2*(t*p).choose (x-1)) :
    2*h < 5*x := by
  by_contra! hn
  obtain ⟨m,hm⟩ := ho
  have hp2 : 256 ≤ x := by nlinarith
  have hp3 : 256*x ≤ (x*p) := by nlinarith [Nat.mul_le_mul_right x hp]
  have hp4 : 256*(x*p) ≤ x*p^2 := by nlinarith [Nat.mul_le_mul_right ((x*p)) hp]
  have hm0 : 0 < m := by omega
  have h5 : 5*m ≤ h := by omega
  have hu := bin_upper_nat (n:=t*p) (a:=4*p^2) (b:=1) (by omega : 0 < 2*m)
    (by nlinarith [Nat.mul_le_mul_right p ht.le,Nat.mul_le_mul_right (p^2) (show x ≤ 2*m+1 by omega)])
  rw [one_pow,one_mul] at hu
  have hl := bin_lower_nat (n:=(x*p)) (a:=3*p) (b:=4) (k:=5*m) (by
    have hv : 2*m*p+p=(x*p) := by nlinarith
    nlinarith [Nat.sub_add_cancel (show 5*m ≤ (x*p)+1 by omega)])
  rw [show x-1=2*m by omega] at he
  have hc := ((bin_monotone_half h5 (by omega : 2*h ≤ (x*p))).trans he).trans
    (Nat.mul_le_mul_left 2 hu)
  have hh' := hl.trans (Nat.mul_le_mul_left _ hc)
  have hv : 4^5*(2*(4*p^2)^2) < (3*p)^5 := by
    nlinarith [Nat.mul_le_mul_right (p^4) hp,show 0 < p^4 by positivity]
  have hw := (Nat.pow_lt_pow_iff_left hm0.ne').mpr hv
  rw [mul_pow,mul_pow 2,← pow_mul,← pow_mul,← pow_mul] at hw
  exact hw.not_ge (hh'.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm0.ne')))))
lemma cube_size_lower {p t h : ℕ} (hp : 256 ≤ p) (ht : t < p^3)
    (hh : h+t=p^3+1) (he : (t*p).choose (p^2-1) ≤ (p^3).choose h) :
    2*p^2 < h := by
  apply bin_size_lower (x:=p^2) le_rfl hp ht hh
  exact he.trans (Nat.le_mul_of_pos_left _ (by decide))

lemma cube_size_upper {p t h : ℕ} (hp : 256 ≤ p) (ho : Odd p) (ht : t < p^3)
    (ht' : 2*p^3 < 3*t) (hh : h+t=p^3+1)
    (he : (p^3).choose h ≤ 2*(t*p).choose (p^2-1)) :
    2*h < 5*p^2 := by
  exact bin_size_upper (x:=p^2) le_rfl hp ho.pow ht ht' hh he
#print axioms cube_size_lower
#print axioms cube_size_upper
