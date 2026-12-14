namespace Verify

def mp (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | k+1, e => if e = 0 then 1 % p else
    ((mp p a k (e/2))^2 * a^(e%2)) % p

theorem mp_eq (p a k e : ℕ) : mp p a k e = a^e % p := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [mp]
    split
    · subst e; simp
    · rw [ih, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
        ← pow_mul, ← pow_add, Nat.div_add_mod' e 2]

def primeList : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ primeList qs

theorem listed {qs : List ℕ} (hp : primeList qs) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ qs.prod) : q ∈ qs := by
  induction qs with
  | nil => simp at hd; exact (hq.ne_one hd).elim
  | cons a as ih =>
    rw [primeList] at hp
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp.1).mp h))
    · exact List.mem_cons.mpr (.inr (ih hp.2 h))

theorem luc (p a : ℕ) (qs : List ℕ) (hp : primeList qs)
    (h : qs.prod = p-1 ∧ mp p a 128 (p-1) = 1%p ∧
      (qs.all fun q => mp p a 128 ((p-1)/q) != 1%p) = true) : p.Prime := by
  apply lucas_primality p a
  · have he := h.2.1
    rw [mp_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one] at he
    exact he
  · intro q hq hd
    rw [← h.1] at hd
    have he := List.all_eq_true.mp h.2.2 q (listed hp hq hd)
    simp only [bne_iff_ne, mp_eq, Ne, ← ZMod.natCast_eq_natCast_iff',
      Nat.cast_pow, Nat.cast_one] at he
    exact he
