import Mathlib

namespace RieselBatch
open Polynomial

section Chebyshev
variable {F : Type} [Field F]

noncomputable def v (i : ℤ) (x : F) := (Chebyshev.C F i).eval x

theorem v_mul (a b : ℤ) (x : F) : v (a*b) x = v a (v b x) := by
  unfold v
  rw [Chebyshev.C_mul, eval_comp]

theorem v_prod (a b : ℤ) (x : F) :
    v a x * v b x = v (a+b) x + v (a-b) x := by
  unfold v
  rw [← eval_mul, Chebyshev.C_mul_C, eval_add]

@[simp] theorem v_zero (x : F) : v 0 x = 2 := by simp [v]
@[simp] theorem v_two (x : F) : v 2 x = x^2-2 := by simp [v, Chebyshev.C_two]

theorem v_odd (a : ℕ) : v (2 * (a : ℤ) + 1) (0 : F) = 0 := by
  induction a with
  | zero => simp [v]
  | succ a ih =>
    rw [show 2 * ((a+1 : ℕ) : ℤ) + 1 = 2 * (a : ℤ) + 1 + 2 by omega]
    unfold v at *
    rw [Chebyshev.C_add_two, eval_sub, eval_mul, eval_X, zero_mul, ih, sub_zero]

theorem v_separate (a b : ℤ) (x : F) :
    (v (a+b) x - 2) * (v (a-b) x - 2) = (v a x - v b x)^2 := by
  have h := v_prod (a+b) (a-b) x
  rw [show a+b+(a-b) = a+a by ring, show a+b-(a-b) = b+b by ring] at h
  have ha := v_prod a a x
  have hb := v_prod b b x
  rw [sub_self, v_zero] at ha hb
  linear_combination h - ha - hb + 2 * v_prod a b x

theorem v_bound (h2 : (2 : F) ≠ 0) (j t : ℕ) (x : F)
    (hx : v (2^j) x = 0) (ht : 0 < t) (he : v t x = 2) : 2^(j+2) ≤ t := by
  induction j using Nat.strong_induction_on generalizing t x with
  | h j ih =>
  
  have hz : v t (0 : F) = 2 := by
    rw [← hx, ← v_mul, mul_comm, v_mul, he]
    simp [v, Chebyshev.C_eval_two]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, t = a * 2 := by
    by_cases hp : t % 2 = 0
    · exact ⟨t/2, by omega⟩
    · rw [show (t : ℤ) = 2 * (↑(t/2) : ℤ) + 1 by omega, v_odd] at hz
      exact (h2 hz.symm).elim
  subst t
  cases j with
  | zero =>
    by_contra h
    have : a = 1 := by norm_num at h; omega
    subst a
    norm_num [v_two] at hz
    exact (mul_ne_zero h2 h2) (by linear_combination -hz)
  | succ j =>
    rw [pow_succ, v_mul] at hx
    rw [Nat.cast_mul, Nat.cast_ofNat, v_mul] at he
    have hh := ih j (by omega) a (v 2 x) hx (by omega) he
    rw [pow_succ]
    omega

theorem v_card [Fintype F] (h2 : (2 : F) ≠ 0) (j : ℕ) (x : F)
    (hx : v (2^j) x = 0) : 2^(j+1)+1 ≤ Fintype.card F := by
  let D := Fin (2^(j+1)+1)
  let g : D → F := fun i => v i.val x
  have sep (a b : D) (hab : b < a) : g a ≠ g b := by
    intro eq
    have h := v_separate a.val b.val x
    change v a.val x = v b.val x at eq
    rw [eq, sub_self, zero_pow (by decide : 2 ≠ 0)] at h
    have hb : b.val < a.val := hab
    have ha := a.isLt
    rcases mul_eq_zero.mp h with h | h
    · have hh := v_bound h2 j (a.val + b.val) x hx (by omega)
        (by rw [Nat.cast_add]; exact sub_eq_zero.mp h)
      rw [pow_succ] at hh
      omega
    · have hh := v_bound h2 j (a.val - b.val) x hx (by omega)
        (by rw [Nat.cast_sub hb.le]; exact sub_eq_zero.mp h)
      rw [pow_succ] at hh
      omega
  have inj : Function.Injective g := by
    intro a b e
    rcases lt_trichotomy a b with h|h|h
    · exact (sep b a h e.symm).elim
    · exact h
    · exact (sep a b h e).elim
  simpa [D] using Fintype.card_le_of_injective g inj

end Chebyshev

/-- Iterated squaring with subtraction in the natural numbers. -/
def loop (m s : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 => let y := loop m s j; (y*y + m - 2) % m

theorem loop_mod (m s j p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (hd : p ∣ m) :
    (loop m s j : ZMod p) = v (2^j) (s : ZMod p) := by
  induction j with
  | zero => simp [loop, v]
  | succ j ih =>
    have cast (a : ℕ) : ((a % m : ℕ) : ZMod p) = a := by
      rw [← ZMod.natCast_mod (a % m), Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]
    rw [loop, cast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ih,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, pow_succ', v_mul, v_two, add_zero,
      Nat.cast_ofNat, sq]

theorem loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hb : m < (2^(j+1)+1)^2) (ht : loop m s j = 0) : m.Prime := by
  by_contra hn
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd : p ∣ m := Nat.minFac_dvd _
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have pe := le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le
    rw [pe] at hd
    omega
  have hx := (loop_mod m s j p hm hd).symm
  rw [ht, Nat.cast_zero] at hx
  have hc := v_card h2 j _ hx
  rw [ZMod.card] at hc
  exact (Nat.not_le.mpr hb) ((Nat.pow_le_pow_left hc 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

/-- Each leaf contains the two possible prime residues modulo six. -/
def wheel : ℕ → ℕ → ℕ
  | 0, a => (6*a+1) * (6*a+5)
  | d+1, a => wheel d a * wheel d (a+2^d)

theorem wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a+2^d) :
    (6*i+1) * (6*i+5) ∣ wheel d a := by
  induction d generalizing a with
  | zero =>
    have : a = i := by simp at hi; omega
    simp [wheel, this]
  | succ d ih =>
    rw [wheel]
    rw [pow_succ] at hi
    by_cases hl : i < a+2^d
    · exact dvd_mul_of_dvd_left (ih a ha hl) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

def trial (d : ℕ) := 6 * wheel d 0

theorem trial_dvd (p d : ℕ) (hp : p.Prime) (hb : p < 6*2^d) : p ∣ trial d := by
  unfold trial
  by_cases h : p ∣ 6
  · exact dvd_mul_of_dvd_left h _
  have hor : p = 6*(p/6)+1 ∨ p = 6*(p/6)+5 := by
    have h2 : ¬2 ∣ p := fun hd => h (by rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd |>.symm]; decide)
    have h3 : ¬3 ∣ p := fun hd => h (by rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd |>.symm]; decide)
    omega
  have hw := wheel_dvd d 0 (p/6) (Nat.zero_le _) (by omega)
  apply dvd_mul_of_dvd_right _ _
  apply dvd_trans _ hw
  rcases hor with e|e
  · exact dvd_mul_of_dvd_left (dvd_of_eq e) _
  · exact dvd_mul_of_dvd_right (dvd_of_eq e) _

theorem trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6*2^d)^2)
    (ht : Nat.gcd m (trial d) = 1) : m.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hlt : m.minFac < 6*2^d := by
    by_contra! h
    exact (Nat.not_le.mpr hb) ((Nat.pow_le_pow_left h 2).trans hs)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (trial_dvd _ _ hp hlt)
  rw [ht] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
set_option maxHeartbeats 0
example : Nat.gcd 1000000007 (trial 17) = 1 := by decide +kernel
