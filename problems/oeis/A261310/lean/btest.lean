import Mathlib
namespace OMA.S_oeis_a261310

/-- The sequence A261310: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (10 * n + 9)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (10 * n + 9) : ℤ))
end OMA.S_oeis_a261310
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

open OMA.S_oeis_a261310

structure Prefix (t v : ℕ) : Prop where
  pos : 1 ≤ t
  val : a t = v
  ok : ∀ i, 1 ≤ i → i < t → a i = 0 → (10*i+9).Prime

def Clear (t v d : ℕ) : Prop :=
  ∀ j, j < d → (v-j).gcd (10*(t+j)+9) = 1

theorem direct (t v d : ℕ)
    (h : ((List.range d).all fun j => (v-j).gcd (10*(t+j)+9) == 1) = true) :
    Clear t v d := fun j hj => eq_of_beq (List.all_eq_true.mp h j (List.mem_range.mpr hj))

theorem factored (t v d : ℕ) (qs : List ℕ) (hp : primeList qs)
    (h : qs.prod = 10*(t+v)+9 ∧ d ≤ v ∧ (qs.all fun q => decide (d ≤ v % q)) = true) :
    Clear t v d := by
  intro j hj
  by_contra hne
  obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd hne
  have hv := hd.trans (Nat.gcd_dvd_left _ _)
  have hx := hd.trans (Nat.gcd_dvd_right _ _)
  have hd' : p ∣ qs.prod := by
    rw [h.1, show 10*(t+v)+9 = 10*(t+j)+9 + 10*(v-j) by have := h.2.1; omega]
    exact dvd_add hx (dvd_mul_of_dvd_right hv _)
  have hmod := of_decide_eq_true (List.all_eq_true.mp h.2.2 p (listed hp hprime hd'))
  have hjp : j < p := hj.trans_le hmod |>.trans (Nat.mod_lt v hprime.pos)
  have he : v % p = j := by
    have hvj : v-j+j = v := by have := h.2.1; omega
    calc
      v % p = (v-j+j) % p := by rw [hvj]
      _ = j := by rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hv, zero_add, Nat.mod_eq_of_lt hjp]
  omega

theorem skip {t v d : ℕ} (h : Prefix t v) (hc : Clear t v d) (hd : d ≤ v) :
    Prefix (t+d) (v-d) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    specialize ih (fun j hj => hc j (by omega)) (by omega)
    have hpos := ih.pos
    refine ⟨by omega, ?_, ?_⟩
    · rw [← Nat.add_assoc, a.eq_2, if_neg (by omega), ih.val, hc d (by omega),
        ← Int.natCast_sub (show 1 ≤ v-d by omega), Int.natAbs_natCast]
      omega
    · intro i hi hit hz
      have hne : i ≠ t+d := by intro he; rw [he, ih.val] at hz; omega
      exact ih.ok i hi (by omega) hz

theorem jump {t v d : ℕ} (h : Prefix t v) (hc : Clear t v d) (hd : d < v) :
    Prefix (t+d+1) (v-d-(v-d).gcd (10*(t+d)+9)) := by
  have hs := skip h hc hd.le
  have ht := hs.pos
  refine ⟨by omega, ?_, ?_⟩
  · rw [a.eq_2, if_neg (by omega), hs.val,
        ← Int.natCast_sub (Nat.gcd_le_left _ (show 0 < v-d by omega)), Int.natAbs_natCast]
  · intro i hi hit hz
    have hne : i ≠ t+d := by intro he; rw [he, hs.val] at hz; omega
    exact hs.ok i hi (by omega) hz

theorem restart {t v : ℕ} (h : Prefix t v) (hp : (10*(t+v)+9).Prime) :
    Prefix (t+v+1) (10*(t+v)+9) := by
  have hc : Clear t v v := by
    apply factored t v v [10*(t+v)+9] ⟨hp, trivial⟩
    simp [Nat.mod_eq_of_lt (show v < 10*(t+v)+9 by omega)]
  have hs := skip h hc le_rfl
  have ht := hs.pos
  have hz : a (t+v) = 0 := by rw [hs.val, Nat.sub_self]
  refine ⟨by omega, ?_, ?_⟩
  · rw [a.eq_2, if_neg (by omega), hz]
    simp only [Nat.gcd_zero_left, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  · intro i hi hit hi0
    by_cases he : i = t+v
    · exact he.symm ▸ hp
    · exact hs.ok i hi (by omega) hi0

theorem first : Prefix 3 29 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi hit hz
  interval_cases i
  · exact absurd hz (by decide)
  · decide
theorem sample : Prefix 5 21 := jump first (direct 3 29 1 (by decide +kernel)) (by decide)
theorem sample2 : Prefix 27 269 := restart sample (by decide +kernel)
#print axioms Verify.sample2
