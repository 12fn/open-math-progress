import Mathlib

/-!
# A261306: a(n+1) = abs((n) - gcd(a(n), 6*n+5)), a(1) = 1.

Source: https://oeis.org/A261306
Credit: @jarrettbranch

A261306 is defined by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 6n+5)|`. The entry records:
*It is conjectured that for all n, a(n) = 0 implies that a(n+1) = 6n+5 is prime, cf. A186258.*

Conventions:
* `a 0` is not part of the sequence (offset 1) and is set to `1` only to make the definition total.
  `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the absolute value of the integer
  `a n - gcd (a n) (6 * n + 5)`.
* When `a(n) = 0`, `gcd(0, 6n+5) = 6n+5`, so `a(n+1) = 6n+5`. The conjecture therefore says
  that `6n+5` is prime whenever `a(n) = 0`, for n ≥ 1, which is what `main` states.
* The name of the entry prints `abs((n) - gcd(a(n), 6*n+5))`. The data (`1, 0, 17, 16, 15, 10, ...`) follow `a(n+1) = abs(a(n) - gcd(a(n), 6n+5))`, the rule of the whole family A261301-A261310 (e.g. `a(4) = 17 - gcd(17, 23) = 16`), and that is the rule used here.
-/

namespace OMA.S_oeis_a261306

/-- The sequence A261306: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (6 * n + 5)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (6 * n + 5) : ℤ))

end OMA.S_oeis_a261306
open OMA.S_oeis_a261306
namespace A261306
def step (x y : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (x.gcd y : ℤ))

theorem step_add_gcd {x y : ℕ} (hx : 0 < x) :
    step x y + x.gcd y = x := by
  have h := Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)
  unfold step
  omega

theorem step_lt {x y : ℕ} (hx : 0 < x) : step x y < x := by
  have h := step_add_gcd (y := y) hx
  have hg := Nat.gcd_pos_of_pos_left y hx
  omega

theorem a_next {n : ℕ} (hn : 1 ≤ n) :
    a (n+1) = step (a n) (6*n+5) := by
  rw [a, if_neg (by omega : n ≠ 0)]
  rfl

theorem zero_in_interval {f : ℕ → ℕ}
    (hf : ∀ n, 1 ≤ n → 0 < f n → f (n+1) < f n) {b : ℕ} (hb : 1 ≤ b) :
    ∃ z, b ≤ z ∧ z ≤ b + f b ∧ f z = 0 := by
  suffices ∀ k n, 1 ≤ n → f n ≤ k → ∃ z, n ≤ z ∧ z ≤ n + k ∧ f z = 0 from
    this (f b) b hb le_rfl
  intro k
  induction k with
  | zero =>
    intro n hn h
    exact ⟨n, le_rfl, le_rfl, by omega⟩
  | succ k ih =>
    intro n hn h
    by_cases h0 : f n = 0
    · exact ⟨n, le_rfl, by omega, h0⟩
    have hd := hf n hn (by omega)
    obtain ⟨z, hz, hz', h0'⟩ := ih (n+1) (by omega) (by omega)
    exact ⟨z, by omega, by omega, h0'⟩

theorem zeros_infinite {f : ℕ → ℕ}
    (hf : ∀ n, 1 ≤ n → 0 < f n → f (n+1) < f n) :
    Set.Infinite {n | 1 ≤ n ∧ f n = 0} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨z, hz, _, h0⟩ := zero_in_interval hf (b := b+1) (by omega)
  exact ⟨z, ⟨by omega, h0⟩, hz⟩

theorem a_zeros : Set.Infinite {n | 1 ≤ n ∧ a n = 0} := by
  apply zeros_infinite
  intro n hn hx
  rw [a_next hn]
  exact step_lt hx

def orbit (t N : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => if n = 0 then N else step (orbit t N n) (6*(n+t)+5)

theorem orbit_next (t N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    orbit t N (n+1) = step (orbit t N n) (6*(n+t)+5) := by
  rw [orbit, if_neg (by omega : n ≠ 0)]

theorem orbit_zeros (t N : ℕ) : Set.Infinite {n | 1 ≤ n ∧ orbit t N n = 0} := by
  apply zeros_infinite
  intro n hn hx
  rw [orbit_next t N hn]
  exact step_lt hx

theorem step_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : (y + 6*x).Prime) : step x y + 1 = x := by
  have hg : x.gcd y ∣ y + 6*x :=
    dvd_add (Nat.gcd_dvd_right x y) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) _)
  have hle := Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)
  have he := step_add_gcd (y := y) hx
  rcases (Nat.dvd_prime hp).mp hg with h | h <;> omega

theorem countdown (t w : ℕ) (hp : (6*(w+t)+5).Prime) :
    ∀ n, 1 ≤ n → n ≤ w → orbit t (w-1) n = w-n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; rfl
  | succ n hn ih =>
    intro hw
    rw [orbit_next _ _ hn, ih (by omega)]
    have hp' : (6*(n+t)+5 + 6*(w-n)).Prime := by
      rwa [show 6*(n+t)+5 + 6*(w-n) = 6*(w+t)+5 by omega]
    have he := step_prime (by omega) (by omega) hp'
    omega

theorem agree_after {w t N : ℕ} (hw : 1 ≤ w) (he : orbit t N w = a (w+t)) :
    ∀ n, w ≤ n → orbit t N n = a (n+t) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact he
  | succ n hn ih =>
    rw [orbit_next _ _ (by omega), ih, show n + 1 + t = n + t + 1 by omega,
      a_next (by omega)]

def Good (t N : ℕ) : Prop :=
  Set.Infinite {n | 1 ≤ n ∧ orbit t N n = 0} ∧
    ∀ n, 1 ≤ n → orbit t N n = 0 → (6*(n+t)+5).Prime

theorem good_of_zero {t w : ℕ} (hw : 1 ≤ w) (hz : a (w+t) = 0)
    (h : ∀ n, w+t ≤ n → a n = 0 → (6*n+5).Prime) : Good t (w-1) := by
  have hc := countdown t w (h _ le_rfl hz)
  have he : orbit t (w-1) w = a (w+t) := by rw [hc w hw le_rfl, hz, Nat.sub_self]
  refine ⟨orbit_zeros _ _, ?_⟩
  intro n hn hn0
  by_cases hle : w ≤ n
  · rw [agree_after hw he n hle] at hn0
    exact h _ (by omega) hn0
  · rw [hc n hn (by omega)] at hn0
    omega

/-- Cloître, Conjecture 6 for the single linear factor 6(X+t)-1. -/
theorem cloitre_six_of_tail {b : ℕ}
    (h : ∀ n, b ≤ n → a n = 0 → (6*n+5).Prime) (t : ℕ) :
    Set.Infinite {N | 0 < N ∧ Good t N} := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨z, ⟨_, hz⟩, hgt⟩ := Set.infinite_iff_exists_gt.mp a_zeros (m+t+b+1)
  have he : a (z-t+t) = 0 := by rwa [Nat.sub_add_cancel (by omega : t ≤ z)]
  refine ⟨z-t-1, ⟨by omega, good_of_zero (by omega) he ?_⟩, by omega⟩
  intro n hn
  exact h n (by omega)

theorem cloitre_six_of_target
    (h : ∀ n : ℕ, 1 ≤ n → a n = 0 → (6*n+5).Prime) (t : ℕ) :
    Set.Infinite {N | 0 < N ∧ Good t N} :=
  cloitre_six_of_tail h t

theorem prime_of_countdown {t w : ℕ} (hsq : 6*(w+t)+5 < w^2)
    (hc : ∀ n, 1 ≤ n → n ≤ w → orbit t (w-1) n = w-n) :
    (6*(w+t)+5).Prime := by
  by_contra he
  let p := (6*(w+t)+5).minFac
  have hp2 : 2 ≤ p := (Nat.minFac_prime (by omega : 6*(w+t)+5 ≠ 1)).two_le
  have hp : p < w := by
    have hsq' : p^2 < w^2 := lt_of_le_of_lt (Nat.minFac_sq_le_self (by omega) he) hsq
    nlinarith
  let n := w - p
  have hn : 1 ≤ n := by omega
  have hdiv : p ∣ 6*(n+t)+5 := by
    have h : p ∣ 6*(n+t)+5 + 6*p := by
      rw [show 6*(n+t)+5 + 6*p = 6*(w+t)+5 by omega]
      exact Nat.minFac_dvd _
    exact (Nat.dvd_add_iff_left (dvd_mul_left p 6)).mpr h
  have hx := hc (n+1) (by omega) (by omega)
  rw [orbit_next _ _ hn, hc n hn (by omega), show w-n = p by omega, step,
    Nat.gcd_eq_left hdiv, sub_self, Int.natAbs_zero] at hx
  omega

theorem countdown_iff_prime {t w : ℕ} (hsq : 6*(w+t)+5 < w^2) :
    (∀ n, 1 ≤ n → n ≤ w → orbit t (w-1) n = w-n) ↔ (6*(w+t)+5).Prime :=
  ⟨prime_of_countdown hsq, countdown t w⟩

def Y (n : ℕ) := 6*n+5
def M (n : ℕ) := Y n + 6*a n
def G (n : ℕ) := (a n).gcd (Y n)
def R (n : ℕ) := a n % (M n).minFac
def V (B n : ℕ) := Y n - a n + 7*R n + 7*B

def jumps : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, k+1 => if G s = 1 then jumps (s+1) k else jumps (s+1) k + 1

theorem motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) :
    a (n+1) + G n = a n ∧ 1 ≤ G n ∧ Y (n+1) = Y n + 6 := by
  rw [a_next hn]
  exact ⟨step_add_gcd hx, Nat.gcd_pos_of_pos_left _ hx, by unfold Y; omega⟩

theorem factor_bound {n T : ℕ} (h : ¬(M n).Prime) (ht : M n ≤ T) :
    (M n).minFac ≤ T.sqrt := by
  have hp : 0 < M n := by unfold M Y; omega
  apply Nat.le_sqrt.mpr
  simpa [sq] using (Nat.minFac_sq_le_self hp h).trans ht

theorem rem_bound {n T : ℕ} (h : ¬(M n).Prime) (ht : M n ≤ T) :
    R n < T.sqrt := by
  have hp := Nat.minFac_prime (by unfold M Y; omega : M n ≠ 1)
  exact lt_of_lt_of_le (Nat.mod_lt _ hp.pos) (factor_bound h ht)

theorem unit_rem {n : ℕ} (hg : G n = 1) : 1 ≤ R n := by
  by_contra! h
  have hz : R n = 0 := by omega
  have hd : (M n).minFac ∣ a n := Nat.dvd_of_mod_eq_zero hz
  have hy : (M n).minFac ∣ Y n :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd 6)).mpr (Nat.minFac_dvd (M n))
  have hd' : (M n).minFac ∣ G n := Nat.dvd_gcd hd hy
  rw [hg] at hd'
  have hp := Nat.minFac_prime (by unfold M Y; omega : M n ≠ 1)
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd')

theorem unit_motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < Y n)
    (hg : G n = 1) (B : ℕ) : M (n+1) = M n ∧ V B (n+1) = V B n := by
  obtain ⟨ha, _, hb⟩ := motion hn hx
  have hm : M (n+1) = M n := by unfold M; omega
  have hr := unit_rem hg
  have hr' : R (n+1) = R n - 1 := by
    unfold R
    rw [hm, show a (n+1) = a n - 1 by omega, ← Nat.mod_sub_of_le hr]
  exact ⟨hm, by unfold V; omega⟩

theorem jump_motion {n T : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < Y n)
    (ht : M (n+1) ≤ T) (hc : ¬(M (n+1)).Prime) :
    V T.sqrt (n+1) < 2 * V T.sqrt n := by
  obtain ⟨ha, _, hb⟩ := motion hn hx
  have hgd : G n ∣ Y n - a n := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hle := Nat.le_of_dvd (by omega : 0 < Y n - a n) hgd
  have hr := rem_bound hc ht
  unfold V
  omega

theorem composite_cost {k s T : ℕ} (hs : 1 ≤ s) (hy : a s < Y s) (ht : M s ≤ T)
    (hx : ∀ i, s ≤ i → i < s+k → 0 < a i) (hc : ¬(M (s+k)).Prime) :
    ¬(M s).Prime ∧ V T.sqrt (s+k) ≤ 2^(jumps s k) * V T.sqrt s := by
  induction k generalizing s with
  | zero => exact ⟨hc, by simp [jumps]⟩
  | succ k ih =>
    have ha := hx s le_rfl (by omega)
    obtain ⟨he, hg, hb⟩ := motion hs ha
    have hm : M (s+1) ≤ T := by unfold M at ht ⊢; omega
    rw [show s + (k+1) = s+1+k by omega] at hc ⊢
    obtain ⟨hc', hle⟩ := ih (s := s+1) (by omega) (by omega) hm
      (fun i hi hi' => hx i (by omega) (by omega)) hc
    have hcomp : ¬(M s).Prime := by
      intro hp
      have hu := step_prime ha (by unfold Y; omega : 0 < Y s) hp
      have ha' : a (s+1) = step (a s) (Y s) := a_next hs
      exact hc' ((unit_motion hs ha hy (by omega) T.sqrt).1.symm ▸ hp)
    refine ⟨hcomp, ?_⟩
    rw [jumps]
    split
    · rename_i h
      rwa [← (unit_motion hs ha hy h T.sqrt).2]
    · rw [pow_succ, mul_assoc]
      exact hle.trans (Nat.mul_le_mul_left _ (jump_motion hs ha hy hm hc').le)

theorem reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0) :
    a (z+1) = Y z ∧ M (z+1) = 7*Y z+6 := by
  have he : a (z+1) = Y z := by
    rw [a_next hz, ha]
    simp [step, Y]
    omega
  exact ⟨he, by unfold M; rw [he]; unfold Y; omega⟩

theorem initial_residue {q p : ℕ} (hp : 0 < p) (hd : p ∣ 7*q+6) :
    7*(q%p)+6 ≤ 6*p := by
  have he : 7*q+6 = 7*(q%p)+6 + p*(7*(q/p)) := by
    calc
      7*q+6 = 7*(q%p + p*(q/p))+6 := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he] at hd
  obtain ⟨j,hj⟩ := (Nat.dvd_add_iff_left (dvd_mul_right p (7*(q/p)))).mpr hd
  have hlt := Nat.mod_lt q hp
  have hj' : j < 7 := Nat.lt_of_mul_lt_mul_left (by omega : p*j < p*7)
  rw [hj, mul_comm 6 p]
  exact Nat.mul_le_mul_left _ (by omega)

theorem bound_at_reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0)
    (hc : ¬(M (z+1)).Prime) :
    V (7*Y z+6).sqrt (z+1) ≤ 13*(7*Y z+6).sqrt := by
  obtain ⟨he, hm⟩ := reset hz ha
  have hp := Nat.minFac_prime (by unfold M Y; omega : M (z+1) ≠ 1)
  have hd : (M (z+1)).minFac ∣ 7*Y z+6 := hm ▸ Nat.minFac_dvd (M (z+1))
  have hr := initial_residue hp.pos hd
  have hle := factor_bound hc hm.le
  have hy : Y (z+1) = Y z+6 := by unfold Y; omega
  unfold V R
  rw [he]
  omega

theorem composite_bound {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
    (hx : ∀ i, z < i → i < e → 0 < a i) (h0 : a e = 0) (hc : ¬(Y e).Prime) :
    Y e + 7*(7*Y z+6).sqrt ≤ 2^(jumps (z+1) (e-(z+1))) * (13*(7*Y z+6).sqrt) := by
  obtain ⟨hr, hm⟩ := reset hz ha
  have hlt : a (z+1) < Y (z+1) := by rw [hr]; unfold Y; omega
  have hi : z+1+(e-(z+1)) = e := by omega
  have hc' : ¬(M (z+1+(e-(z+1)))).Prime := by simpa [hi, M, h0] using hc
  obtain ⟨hd, hv⟩ := composite_cost (s := z+1) (by omega) hlt hm.le
    (fun i h h' => hx i h (by omega)) hc'
  rw [hi] at hv
  have hve : ∀ B, V B e = Y e + 7*B := by
    intro B
    simp [V, R, h0]
  rw [hve] at hv
  exact hv.trans (Nat.mul_le_mul_left _ (bound_at_reset hz ha hd))

theorem prime_of_few_jumps {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
    (hx : ∀ i, z < i → i < e → 0 < a i) (h0 : a e = 0)
    (h : 2^(jumps (z+1) (e-(z+1))) * (13*(7*Y z+6).sqrt) < Y e + 7*(7*Y z+6).sqrt) :
    (6*e+5).Prime := by
  by_contra hc
  exact h.not_ge (composite_bound hz ha he hx h0 hc)

theorem prime_of_large_reset {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
    (hx : ∀ i, z < i → i < e → 0 < a i) (h0 : a e = 0)
    (h : 1352 * 4^(jumps (z+1) (e-(z+1))) ≤ Y z) : (6*e+5).Prime := by
  apply prime_of_few_jumps hz ha he hx h0
  let k := jumps (z+1) (e-(z+1))
  let B := (7*Y z+6).sqrt
  have hb : B*B ≤ 8*Y z := by
    apply (Nat.sqrt_le _).trans
    unfold Y
    omega
  have hs : (2^k * (13*B))^2 ≤ (Y z)^2 := by
    calc
      _ = 169 * 4^k * (B*B) := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        ring
      _ ≤ 169 * 4^k * (8*Y z) := Nat.mul_le_mul_left _ hb
      _ = 1352 * 4^k * Y z := by ring
      _ ≤ Y z * Y z := Nat.mul_le_mul_right _ h
      _ = _ := (sq _).symm
  have hle : 2^k * (13*B) ≤ Y z := by nlinarith
  have hlt : Y z < Y e := by unfold Y; omega
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt (Nat.le_add_right _ _))

