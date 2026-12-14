import PQSeed
open Finset OMA.S_oeis_a268298
namespace A268298

def pqMod (p q r l : ℕ) : ℤ :=
  (∑ i ∈ range (r+1), lucasG l (3*(p*q^(r-i))) (1*q^i)) +
  (∑ i ∈ range (r+1), lucasG l (3*(1*q^(r-i))) (p*q^i))

lemma pq_mod {p q r l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^r)=1) (hl : l.Prime) : pqMod p q r l % (l:ℤ)=0 := by
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have h := residual (k:=0) (Nat.mul_pos hp.pos (pow_pos hq.pos r)) (pq_free hp hq hq5 hqp r)
  rw [pow_zero,one_mul,he,sub_self,pow_one,
    sum_prime_factor hq hc r (fun x y => G (3*y) x),
    prime_anti hp (fun f g => ∑ j ∈ range (r+1), G (3*(g*q^(r-j))) (f*q^j))] at h
  suffices 0 ≡ pqMod p q r l [ZMOD (l:ℤ)] by simpa only [Int.ModEq,Int.zero_emod] using this.symm
  rw [h,pqMod]
  exact (Int.ModEq.sum (fun _ _ => lucasG_mod hl _ _)).add (Int.ModEq.sum (fun _ _ => lucasG_mod hl _ _))

def pqTry (p q r j l : ℕ) : Bool := pqMod p q r j % (j:ℤ) != 0 || pqMod p q r l % (l:ℤ) != 0

lemma pq_fail {p q r j l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^r)=1) (hj : j.Prime) (hl : l.Prime) : pqTry p q r j l ≠ true := by
  rw [pqTry,pq_mod hp hq hq5 hqp he hj,pq_mod hp hq hq5 hqp he hl]
  simp
