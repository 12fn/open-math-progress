import OMAStatements.S_oeis_a234429

open OMA.S_oeis_a234429

namespace A234429

def iterSquare (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x%m
  | e+1, x => iterSquare m e ((x*x)%m)

lemma iterSquare_eq (m e x : ℕ) : iterSquare m e x = x^(2^e)%m := by
  induction e generalizing x with
  | zero => simp [iterSquare]
  | succ e ih =>
    rw [iterSquare, ih, ← Nat.pow_mod, pow_succ', pow_mul, sq]

lemma proth_prime (k e a : ℕ) (hk : 0<k) (hb : k<2^(e+1))
    (h : iterSquare (k*2^(e+1)+1) e (a^k) = k*2^(e+1)) :
    (k*2^(e+1)+1).Prime := by
  let n := k*2^(e+1)+1
  have hp : 0 < k*2^(e+1) := by positivity
  have hn : 1<n := by dsimp [n]; omega
  have hodd : n%2=1 := by simp [n, pow_succ, ← Nat.mul_assoc]
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hr2 : r ≠ 2 := by
    intro he
    rw [he] at hrn
    omega
  have hd : n ∣ (a^k)^(2^e)+1 := by
    rw [iterSquare_eq] at h
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, show (a^k)^(2^e)%n = k*2^(e+1) from h, Nat.mod_eq_of_lt hn]
    exact Nat.mod_self n
  obtain ⟨t,ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 (hrn.trans hd)
  have hpos : 0<t := by
    have := hr.two_le
    by_contra h0
    have : t=0 := by omega
    simp [this] at ht
    omega
  have hbig : 2^(e+1) < r := by
    have := Nat.le_mul_of_pos_left (2^(e+1)) hpos
    omega
  by_contra hnot
  have hs : r^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  dsimp [n] at hs
  nlinarith [Nat.mul_le_mul_right (2^(e+1)) hb.le, Nat.mul_self_le_mul_self hbig]

end A234429
set_option maxRecDepth 5000 in
example : IsTerm 1600 := by
  refine ⟨_, A234429.proth_prime 337 569 3 (by decide) (by decide) (by decide +kernel), ?_⟩
  decide +kernel
