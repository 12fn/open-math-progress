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

abbrev Certificate := ℕ × ℕ × ℕ

def certificateRoot (c : Certificate) : ℕ :=
  if c.2.2=0 then c.1 else c.1*2^(c.2.1+1)+1

def validCertificate (s : ℕ) (c : Certificate) : Bool :=
  let k := c.1
  let e := c.2.1
  let a := c.2.2
  (if a=0 then decide k.Prime else
    (0<k && k<2^(e+1) && iterSquare (certificateRoot c) e (a^k) == k*2^(e+1))) &&
    digitSum ((certificateRoot c)^2) == s

lemma validCertificate_sound (s : ℕ) (c : Certificate) (h : validCertificate s c) :
    IsTerm s := by
  rcases c with ⟨k,e,a⟩
  by_cases ha : a=0
  · simp [validCertificate, certificateRoot, ha] at h
    exact ⟨k,h.1,h.2⟩
  · simp [validCertificate, certificateRoot, ha] at h
    exact ⟨_,proth_prime k e a h.1.1.1 h.1.1.2 h.1.2,h.2⟩

def checkBatch (s : ℕ) : List Certificate → Bool
  | [] => true
  | c::cs => validCertificate s c && checkBatch (s+3) cs

lemma checkBatch_sound (s : ℕ) (cs : List Certificate) (h : checkBatch s cs)
    (i : ℕ) (hi : i<cs.length) : IsTerm (s+3*i) := by
  induction cs generalizing s i with
  | nil => simp at hi
  | cons c cs ih =>
    simp only [checkBatch, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using validCertificate_sound s c h.1
    | succ i =>
      have ht := ih (s+3) h.2 i (by simpa using hi)
      convert ht using 1
      omega

end A234429
