import FiveSize
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_upper {n p k d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (he : k*d = a*p) (hk : k ≤ n) (hn : n*d ≤ (a+b)*p)
    (hh : ((a+b)^(a+b))^2 ≤ c^d * (a^a*b^b)^2) : (n.choose k)^2 ≤ c^p := by
  have ht := Nat.pow_le_pow_left (wt_upper a b hk) d
  rw [mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul (a+b), he] at ht
  let r := (a+b)*p - n*d
  have hr : n*d+r = (a+b)*p := by unfold r; omega
  have hr' : (n-k)*d+r=b*p := by rw [Nat.sub_mul, he]; rw [add_mul] at hr; have := Nat.mul_le_mul_right d hk; omega
  have hi := Nat.mul_le_mul ht (Nat.pow_le_pow_left (show b ≤ a+b by omega) r)
  rw [mul_assoc (_ * _) (b^_), ← pow_add, hr', ← pow_add, hr] at hi
  have hu := Nat.pow_le_pow_left hh p
  rw [mul_pow,← pow_mul _ d p,mul_comm d p,pow_mul c] at hu
  rw [← pow_mul _ 2 p,← pow_mul _ 2 p,mul_comm 2 p,pow_mul _ p 2,pow_mul _ p 2,
    mul_pow _ _ p,← pow_mul _ (a+b) p,← pow_mul _ a p,← pow_mul _ b p] at hu
  have hf := (Nat.pow_le_pow_left hi 2).trans hu
  rw [mul_assoc,mul_pow,← pow_mul _ d 2,mul_comm d 2,pow_mul _ 2] at hf
  exact (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.mul_le_mul_right_iff (by positivity : 0 < (a^(a*p)*b^(b*p))^2)).mp hf)
