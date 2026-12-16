import PrimeScale
open Finset OMA.S_oeis_a268298
namespace A268298

def scaleExp (p t L h c : ℕ) :=
  Nat.log p (rateLimit (t*(L*p^(2*h+c))) (L*p^(2*h+c))) + 1

def exponentLimit (p t L : ℕ) : ℕ :=
  let h := Nat.log p (t*L) + 1
  2*h+4+2*max 2 (max (scaleExp p t L h 4) (scaleExp p t L h 5))

lemma scale_exp_suffices {p t L h c s : ℕ} (hp : p.Prime) (hs : scaleExp p t L h c ≤ s) :
    rateLimit (t*(L*p^(2*h+c))) (L*p^(2*h+c)) < p^s :=
  (Nat.lt_pow_succ_log_self hp.one_lt _).trans_le (Nat.pow_le_pow_right hp.pos hs)

theorem exponent_large {p k L r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hr : exponentLimit p (3^(k+1)) L ≤ r) : a (3^k*(L*p^r)) ≠ 1 := by
  let t := 3^(k+1)
  let h := Nat.log p (t*L)+1
  let s := (r-(2*h+4))/2
  change 2*h+4+2*max 2 (max (scaleExp p t L h 4) (scaleExp p t L h 5)) ≤ r at hr
  have hh : t*L < p^h := Nat.lt_pow_succ_log_self hp.one_lt _
  have hs : 2 ≤ s := by unfold s;omega
  have hs' : 3 ≤ p^s := by
    have h1 := (Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos hs)
    omega
  have he : r=2*h+4+2*s ∨ r=2*h+5+2*s := by unfold s;omega
  rcases he with h1|h1 <;> rw [h1]
  · exact prime_scale hp hp3 h3 hh (by decide) hs'
      (scale_exp_suffices hp (by unfold s;change scaleExp p t L h 4 ≤ _;omega))
  exact prime_scale hp hp3 h3 hh (by decide) hs'
    (scale_exp_suffices hp (by unfold s;change scaleExp p t L h 5 ≤ _;omega))
#print axioms exponent_large
