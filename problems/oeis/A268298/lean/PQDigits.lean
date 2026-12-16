import PQBase
open Finset OMA.S_oeis_a268298
namespace A268298

def pqPolynomial (q U V I J : ℕ) : ℤ :=
  let A := (q:ℤ)-1
  let B := 3*(q:ℤ)-1
  ((q:ℤ)^2*A*B-6*q*B+2*q*A)*U*V-6*I*A*B*V+2*J*A*B*U

def pqHigh (q : ℕ) : ℤ := pqPolynomial q (q^2-1) (3*q^2-1) 1 1
def pqLow (p q : ℕ) : ℤ := pqPolynomial q (q^2+1) (3*q^2+1)
  (fastC ((q^2+1)/p) 3) ((3*q^2+1)/p)

lemma pq_polynomial {p q U V I J : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1)
    (hI : G (3*p) (q^2)*U ≡ -3*(p:ℤ)*I [ZMOD (p:ℤ)^2])
    (hJ : G (3*q^2) p*V ≡ (p:ℤ)*J [ZMOD (p:ℤ)^2]) :
    (p:ℤ) ∣ pqPolynomial q U V I J := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have heq := pq_equation hp hq hq5 (by omega) he
  rw [G_F hq.one_lt (by nlinarith),G_swap (3*q),G_F (by omega : 1<3*q) (by nlinarith),
    G_swap 3,G_F (by decide : 1<3) (by nlinarith [show 25 ≤ q^2 by nlinarith])] at heq
  have ha := F_residue (e:=q) hp (dvd_mul_of_dvd_right (dvd_mul_right p q) 3)
    (by positivity) hq.one_lt (by omega)
  have hb := F_residue (e:=3*q) hp (dvd_mul_right p q) (by positivity) (by omega) (by omega)
  have hc := F_residue (e:=3) hp (dvd_mul_right p (q^2)) (by positivity) (by omega) (by omega)
  push_cast at ha hb hc
  let A := (q:ℤ)-1
  let B := 3*(q:ℤ)-1
  have hd := ((((ha.mul_right (2*B*U*V)).add (hI.mul_right (2*A*B*V))).add
    (hJ.mul_right (2*A*B*U))).sub (hb.mul_right (2*A*U*V))).sub (hc.mul_right (A*B*U*V))
  apply (mul_dvd_mul_iff_left (by positivity : (p:ℤ) ≠ 0)).mp
  rw [← sq]
  convert! hd.dvd using 1
  unfold pqPolynomial A B
  dsimp only
  linear_combination 2*((q:ℤ)-1)*(3*q-1)*U*V*heq

lemma pq_high_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 3*q^2<p) : (p:ℤ) ∣ pqHigh q := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  have h3 := (by decide : Odd 3).mul (hq'.pow (n:=2))
  have h1 : 1 < q^2 := by nlinarith
  apply pq_polynomial hp hq hq5 hqp he
  · have hd := F_residue (e:=q^2) hp (dvd_mul_left p 3) (by positivity) h1 (by omega)
    rw [G_F h1 (by omega),Nat.cast_sub h1.le,Nat.cast_one,mul_one]
    rw [Nat.cast_mul,Nat.cast_ofNat,← neg_mul] at hd
    exact hd
  have hd := F_residue (e:=3*q^2) hp (dvd_refl _) hp0 (by omega) h.le
  rw [G_swap,G_F (by omega) (odd_step h3 hp' h),Nat.cast_sub (by omega : 1 ≤ 3*q^2),
    Nat.cast_one,neg_mul,mul_one]
  simpa only [neg_neg] using hd.neg

lemma pq_low_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 3*p<q^2) : (p:ℤ) ∣ pqLow p q := by
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  have h3 := (by decide : Odd 3).mul hp'
  apply pq_polynomial hp hq hq5 hqp he
  · have hd := semi_digit hp hp' (by decide : Odd 3) (q^2)
    rw [G_swap,G_F (by omega) (odd_step h3 hq'.pow h),Nat.cast_add,Nat.cast_one,neg_mul,
      fastC,← Nat.choose_eq_descFactorial_div_factorial]
    rw [Nat.cast_ofNat] at hd
    convert! hd.neg using 1
    ring
  have hd := semi_digit hp hp' (by decide : Odd 1) (3*q^2)
  rw [G_F hp.one_lt (by omega),Nat.cast_add,Nat.cast_one]
  simpa only [one_mul,Nat.choose_one_right,Nat.cast_one] using hd
