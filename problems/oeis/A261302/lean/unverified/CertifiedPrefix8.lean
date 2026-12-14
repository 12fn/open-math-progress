import Mathlib

/-!
# A261302: `a(n+1) = |a(n) - gcd(a(n), 2n+1)|`, `a(1) = 1`

Source: https://oeis.org/A261302
Credit: @Lenqth

A261302 is defined (offset 1) by `a(1) = 1` and `a(n+1) = |a(n) - gcd(a(n), 2n+1)|`. The absolute
value only matters when `a(n) = 0`, in which case `a(n+1) = 2n + 1`. The sequence begins
`1, 0, 5, 4, 3, 2, 1, 0, 17, 16, ...`.

Formalizes the conjecture in the comments of A261302: for all `n`, `a(n) = 0` implies that
`2n + 1 = a(n+1)` is prime (cf. A186254).

The function `a` below is indexed from `1` as in the OEIS entry; the value at index `0` is an
unused placeholder, and the statement only concerns `n ≥ 1`.
-/

namespace OMA.S_oeis_a261302

/-- A261302 with offset 1: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (2n + 1)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.natAbs ((a (n + 1) : ℤ) - (Nat.gcd (a (n + 1)) (2 * (n + 1) + 1) : ℤ))

end OMA.S_oeis_a261302

open OMA.S_oeis_a261302

namespace Investigation
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L19-L24 (via LTS Wiki)
theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (2*n+1) : ℤ)) := by
  cases n with
  | zero => omega
  | succ n => rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L26-L29 (via LTS Wiki)
theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n+1) = a n - Nat.gcd (a n) (2*n+1) := by
  rw [recurrence n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L31-L35 (via LTS Wiki)
theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n+1) = 2*n+1 := by
  rw [recurrence n hn, ha]
  simp only [Nat.cast_zero, Nat.gcd_zero_left, Int.zero_sub, Int.natAbs_neg, Int.natAbs_natCast]

theorem gcd_odd (n : ℕ) : Odd (Nat.gcd (a n) (2*n+1)) :=
  Odd.of_dvd_nat ⟨n, by omega⟩ (Nat.gcd_dvd_right _ _)

theorem parity (n : ℕ) : a n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; rfl
    have hn : 1 ≤ n := by omega
    obtain ⟨k, hk⟩ := gcd_odd n
    by_cases ha : a n = 0
    · rw [restart n hn ha]
      omega
    · rw [step n hn (by omega)]
      have := Nat.gcd_le_left (2*n+1) (by omega : 0 < a n)
      omega

theorem zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0 := by
  have := parity n
  omega

theorem zero_candidate_mod_four (n : ℕ) (hz : a n = 0) :
    (2*n+1) % 4 = 1 := by
  have := zero_even n hz
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a261302.R1.lean#L37-L48 (via LTS Wiki)
theorem block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n + k ∧ a t = 0 := by
  induction k generalizing n with
  | zero => exact ⟨n, by omega, by omega, by omega⟩
  | succ k ih =>
    by_cases hz : a n = 0
    · exact ⟨n, by omega, by omega, hz⟩
    · have hp : 0 < a n := by omega
      have hs := step n hn hp
      have hg := Nat.gcd_pos_of_pos_left (2*n+1) hp
      obtain ⟨t, ht, hbound, hzero⟩ := ih (n+1) (by omega) (by omega)
      exact ⟨t, by omega, by omega, hzero⟩

theorem zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0 := by
  obtain ⟨n, hn, _, hz⟩ := block_terminates (a (N+1)) (N+1) (by omega) le_rfl
  exact ⟨n, by omega, hz⟩

theorem remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2*n-1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; decide
    have hn' : 1 ≤ n := by omega
    by_cases ha : a n = 0
    · rw [restart n hn' ha]; omega
    · rw [step n hn' (by omega)]
      have := ih hn'
      omega

theorem zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n+1) = 0) :
    0 < a n ∧ a n ∣ 2*n+1 := by
  have hp : 0 < a n := by
    by_contra h
    have := restart n hn (by omega)
    omega
  have hle := Nat.gcd_le_left (2*n+1) hp
  have hs := step n hn hp
  have he : a n = Nat.gcd (a n) (2*n+1) := by omega
  exact ⟨hp, he ▸ Nat.gcd_dvd_right (a n) (2*n+1)⟩

theorem local_invariant_counterexample :
    let n := 28
    let x := 6
    let g := Nat.gcd x (2*n+1)
    let y := x-g
    x % 2 = n % 2 ∧ x ≤ 2*n-1 ∧ 1 < g ∧ 0 < y ∧
    (2*x+2*n+1).minFac ≤ x ∧
    ¬ (2*y+2*(n+1)+1).Prime ∧ y < (2*y+2*(n+1)+1).minFac := by
  norm_num [Nat.minFac]

theorem gcd_candidate (x n : ℕ) :
    Nat.gcd x (2*x+2*n+1) = Nat.gcd x (2*n+1) := by
  rw [show 2*x+2*n+1 = (2*n+1)+2*x by omega, Nat.gcd_add_mul_right_right]


theorem prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+1) = a n-1 := by
  have hsmall : a n < 2*a n+2*n+1 := by omega
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hsmall)
  have hg : Nat.gcd (a n) (2*n+1) = 1 := by
    rw [← gcd_candidate]
    exact hcop.symm.gcd_eq_one
  rw [step n hn ha, hg]

theorem prime_stretch (n k : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) (hk : k ≤ a n) :
    a (n+k) = a n-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := ih (by omega)
    have hpos : 0 < a (n+k) := by omega
    have hconst : 2*a (n+k)+2*(n+k)+1 = 2*a n+2*n+1 := by omega
    have hs := prime_unit_step (n+k) (by omega) hpos (hconst.symm ▸ hp)
    rw [show n+(k+1) = (n+k)+1 by omega, hs]
    omega

theorem prime_stretch_zero (n : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+a n) = 0 ∧ (2*(n+a n)+1).Prime := by
  constructor
  · simpa using prime_stretch n (a n) hn hp le_rfl
  · convert hp using 1; congr 1; omega

theorem unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hu : ∀ j < k, Nat.gcd (a n-j) (2*a n+2*n+1) = 1) :
    a (n+k) = a n-k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := ih (by omega) (fun j hj => hu j (by omega))
    have hpos : 0 < a (n+k) := by omega
    have hconst : 2*a (n+k)+2*(n+k)+1 = 2*a n+2*n+1 := by omega
    have hg : Nat.gcd (a (n+k)) (2*(n+k)+1) = 1 := by
      rw [← gcd_candidate, hconst, he]
      exact hu k (by omega)
    rw [show n+(k+1) = (n+k)+1 by omega, step (n+k) (by omega) hpos, hg]
    omega

theorem small_remainder_zero (n : ℕ) (hn : 1 ≤ n)
    (hm : a n < (2*a n+2*n+1).minFac) : a (n+a n) = 0 := by
  have he := unit_stretch n (a n) hn le_rfl (fun j hj =>
    (Nat.coprime_of_lt_minFac (by omega : a n-j ≠ 0) (by omega)).symm.gcd_eq_one)
  simpa using he

theorem main_iff_factor_bound :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ n : ℕ, 1 ≤ n → ¬ (2*a n+2*n+1).Prime →
      (2*a n+2*n+1).minFac ≤ a n) := by
  constructor
  · intro h n hn hc
    by_contra hf
    have hz := small_remainder_zero n hn (by omega)
    have hp := h (n+a n) (by omega) hz
    have he : 2*(n+a n)+1 = 2*a n+2*n+1 := by omega
    exact hc (he ▸ hp)
  · intro h n hn hz
    by_contra hc
    have hd : 2*a n+2*n+1 = 2*n+1 := by omega
    have hf := h n hn (hd.symm ▸ hc)
    have hp := Nat.minFac_pos (2*a n+2*n+1)
    omega

theorem unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*a n+2*n+1 → k ≤ a n % q) :
    ∀ j ≤ k, a (n+j) = a n-j := by
  intro j hj
  apply unit_stretch n j hn (by omega)
  intro i hi
  apply Nat.Coprime.gcd_eq_one
  apply Nat.coprime_of_dvd
  intro q hq hqa hqD
  have hkm := hm q hq hqD
  have hmq := Nat.mod_lt (a n) hq.pos
  have hiq : i < q := by omega
  have he : a n = (a n-i)+i := by omega
  have hr : a n % q = i := by
    conv_lhs => rw [he, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hqa,
      Nat.mod_eq_of_lt hiq, Nat.zero_add, Nat.mod_eq_of_lt hiq]
  omega

def Prefix (N : ℕ) : Prop := ∀ n, 1 ≤ n → n ≤ N → a n = 0 → (2*n+1).Prime

theorem prefix_step (n : ℕ) (h : Prefix n)
    (hs : a (n+1) = 0 → (2*(n+1)+1).Prime) : Prefix (n+1) := by
  intro m hm hmn hz
  by_cases he : m = n+1
  · subst m; exact hs hz
  · exact h m hm (by omega) hz

theorem advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n) (hk : k ≤ x)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*x+2*n+1 → k ≤ x % q)
    (hp : x = k → (2*x+2*n+1).Prime) :
    a (n+k) = x-k ∧ Prefix (n+k) := by
  have hu : ∀ j ≤ k, a (n+j) = x-j := by
    simpa only [ha] using unit_stretch_of_remainders n k hn (by omega) (by simpa only [ha] using hm)
  refine ⟨hu k le_rfl, ?_⟩
  intro m hmpos hmle hz
  by_cases hmn : m ≤ n
  · exact hprefix m hmpos hmn hz
  · have he := hu (m-n) (by omega)
    have hind : n+(m-n) = m := by omega
    rw [hind, hz] at he
    have hxk : x = k := by omega
    have hmk : m = n+k := by omega
    have hpr := hp hxk
    convert hpr using 1; congr 1; omega

theorem advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n)
    (hy : Int.natAbs ((x : ℤ)-(Nat.gcd x (2*n+1) : ℤ)) = y)
    (hp : y = 0 → (2*(n+1)+1).Prime) :
    a (n+1) = y ∧ Prefix (n+1) := by
  have he : a (n+1) = y := by rw [recurrence n hn, ha, hy]
  exact ⟨he, prefix_step n hprefix (fun hz => hp (he.symm.trans hz))⟩

theorem first_jump_prime (p d : ℕ) (hp : Odd p) (hd : d ≤ p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) : (Nat.gcd (p-d) (3*p+2)).Prime := by
  let g := Nat.gcd (p-d) (3*p+2)
  let q := g.minFac
  have hq : q.Prime := Nat.minFac_prime (by dsimp [g]; omega)
  have hqg : q ∣ g := Nat.minFac_dvd g
  have hqx : q ∣ p-d := hqg.trans (Nat.gcd_dvd_left _ _)
  have hqD : q ∣ 3*p+2 := hqg.trans (Nat.gcd_dvd_right _ _)
  have hDodd : Odd (3*p+2) := by
    obtain ⟨k, hk⟩ := hp
    exact ⟨3*k+2, by omega⟩
  have hqodd := Odd.of_dvd_nat hDodd hqD
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨k, hk⟩ := hqodd
    omega
  have hdq : d < q := by
    by_contra h
    have hge : q ≤ d := by omega
    have he : p-(d-q) = (p-d)+q := by omega
    have hdiv : q ∣ Nat.gcd (p-(d-q)) (3*p+2) := by
      apply Nat.dvd_gcd _ hqD
      rw [he]
      exact dvd_add hqx (dvd_refl q)
    rw [hprev (d-q) (by omega)] at hdiv
    have := Nat.dvd_one.mp hdiv
    omega
  have hgdiv : g ∣ 3*d+2 := by
    have hx : g ∣ 3*(p-d) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 3
    have hD : g ∣ 3*p+2 := Nat.gcd_dvd_right _ _
    have he : (3*p+2)-3*(p-d) = 3*d+2 := by omega
    rw [← he]
    exact Nat.dvd_sub hD hx
  have hgle : g ≤ 3*d+2 := Nat.le_of_dvd (by omega) hgdiv
  by_contra hc
  have hs : q^2 ≤ g := Nat.minFac_sq_le_self (by dsimp [g]; omega) hc
  nlinarith

theorem first_jump_before_factor (p d q : ℕ) (hq : q.Prime)
    (hqD : q ∣ 3*p+2) (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1) :
    d ≤ p % q := by
  by_contra h
  have hdiv : q ∣ p-p%q := by
    have he := Nat.mod_add_div p q
    exact ⟨p/q, by omega⟩
  have hg := Nat.dvd_gcd hdiv hqD
  rw [hprev (p%q) (by omega)] at hg
  have he := Nat.dvd_one.mp hg
  have := hq.one_lt
  omega

theorem first_jump_positive (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    0 < p-d-Nat.gcd (p-d) (3*p+2) := by
  let g := Nat.gcd (p-d) (3*p+2)
  have hgp : g.Prime := first_jump_prime p d hp (by omega) hprev hg
  have hgD : g ∣ 3*p+2 := Nat.gcd_dvd_right _ _
  have hsmall := first_jump_before_factor p d g hgp hgD hprev
  have hdg : d < g := lt_of_le_of_lt hsmall (Nat.mod_lt p hgp.pos)
  have hodd : Odd g := by
    apply Odd.of_dvd_nat _ hgD
    obtain ⟨k,hk⟩ := hp
    exact ⟨3*k+2, by omega⟩
  have hgle : g ≤ p-d := Nat.gcd_le_left _ (by omega)
  by_contra h
  have heq : p-d = g := by omega
  have hdiv : g ∣ 3*d+2 := by
    have hx : g ∣ 3*(p-d) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 3
    have he : (3*p+2)-3*(p-d) = 3*d+2 := by omega
    rw [← he]
    exact Nat.dvd_sub hgD hx
  obtain ⟨k,hk⟩ := hdiv
  have hk2 : k ≤ 2 := by nlinarith
  have hde : d % 2 = 0 := by
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hodd
    omega
  have hrel : 3*d+2 = 2*g := by
    interval_cases k
    · omega
    · obtain ⟨s,hs⟩ := hodd
      omega
    · omega
  have hpform : p = 5*(d/2)+1 := by omega
  have hd5 : 5 ∣ 3*p+2 := ⟨3*(d/2)+1, by omega⟩
  have hbefore := first_jump_before_factor p d 5 (by decide) hd5 hprev
  have hmod : p%5 = 1 := by omega
  have hg2 : 1 < g := hg
  omega

theorem first_jump_factor_bound (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    let g := Nat.gcd (p-d) (3*p+2)
    let A := p-d-g
    let D := 3*p+4-2*g
    ¬ D.Prime → D.minFac ≤ A := by
  dsimp only
  let g := Nat.gcd (p-d) (3*p+2)
  let A := p-d-g
  let D := 3*p+4-2*g
  change ¬ D.Prime → D.minFac ≤ A
  have hgp : g.Prime := first_jump_prime p d hp (by omega) hprev hg
  have hgD : g ∣ 3*p+2 := Nat.gcd_dvd_right _ _
  have hsmall := first_jump_before_factor p d g hgp hgD hprev
  have hdg : d < g := lt_of_le_of_lt hsmall (Nat.mod_lt p hgp.pos)
  have hpos : 0 < A := first_jump_positive p d hp hd hprev hg
  have hgle : g ≤ p-d := Nat.gcd_le_left _ (by omega)
  have hdiv : g ∣ 3*d+2 := by
    have hx : g ∣ 3*(p-d) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 3
    have he : (3*p+2)-3*(p-d) = 3*d+2 := by omega
    rw [← he]
    exact Nat.dvd_sub hgD hx
  have hodd : Odd g := by
    apply Odd.of_dvd_nat _ hgD
    obtain ⟨k,hk⟩ := hp
    exact ⟨3*k+2, by omega⟩
  have hg5 : 5 ≤ g := by
    have htwo := hgp.two_le
    have hn3 : g ≠ 3 := by
      intro he
      rw [he] at hdiv
      have := Nat.dvd_iff_mod_eq_zero.mp hdiv
      omega
    obtain ⟨k,hk⟩ := hodd
    omega
  have hgA : g ∣ A := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl g)
  have hgeA : g ≤ A := Nat.le_of_dvd hpos hgA
  have h2 : 3*d+2 ≤ 2*g := by
    obtain ⟨k,hk⟩ := hdiv
    have hk2 : k ≤ 2 := by nlinarith
    nlinarith
  have hDA : D ≤ 6*A+2 := by dsimp [D,A] at *; omega
  have hDpos : 2 ≤ D := by dsimp [D]; omega
  intro hc
  have hs := Nat.minFac_sq_le_self (by omega : 0 < D) hc
  by_contra h
  have hgt : A+1 ≤ D.minFac := by omega
  nlinarith

theorem square_bound_not_inductive :
    let n := 32
    let x := 10
    let g := Nat.gcd x (2*n+1)
    let y := x-g
    x % 2 = n % 2 ∧ x ≤ 2*n-1 ∧ 1 < g ∧ g.Prime ∧ 0 < y ∧
    2*x+2*n+1 ≤ x^2 ∧ ¬ (2*y+2*(n+1)+1).Prime ∧
    y < (2*y+2*(n+1)+1).minFac := by
  norm_num [Nat.minFac]

theorem first_jump_bound_after_zero (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hd : d < 2*s+1)
    (hprev : ∀ j < d, Nat.gcd (2*s+1-j) (3*(2*s+1)+2) = 1)
    (hg : 1 < Nat.gcd (2*s+1-d) (3*(2*s+1)+2)) :
    ¬ (2*a (s+1+d+1)+2*(s+1+d+1)+1).Prime →
    (2*a (s+1+d+1)+2*(s+1+d+1)+1).minFac ≤ a (s+1+d+1) := by
  have hr := restart s hs hz
  have hD : 2*a (s+1)+2*(s+1)+1 = 3*(2*s+1)+2 := by omega
  have hu : a (s+1+d) = 2*s+1-d := by
    have he := unit_stretch (s+1) d (by omega) (by omega) (by
      intro j hj
      rw [hD, hr]
      exact hprev j hj)
    omega
  have hgEq : Nat.gcd (a (s+1+d)) (2*(s+1+d)+1) =
      Nat.gcd (2*s+1-d) (3*(2*s+1)+2) := by
    rw [← gcd_candidate, hu]
    congr 1
    omega
  have hnext := step (s+1+d) (by omega) (by omega)
  rw [hgEq, hu] at hnext
  have hb := first_jump_factor_bound (2*s+1) d ⟨s, by omega⟩ hd hprev hg
  dsimp only at hb
  have hc : 2*a (s+1+d+1)+2*(s+1+d+1)+1 =
      3*(2*s+1)+4-2*Nat.gcd (2*s+1-d) (3*(2*s+1)+2) := by
    have hle := Nat.gcd_le_left (3*(2*s+1)+2) (by omega : 0 < 2*s+1-d)
    omega
  rwa [hc, hnext]

theorem first_hit_before_factor (x D d q : ℕ) (hq : q.Prime)
    (hqD : q ∣ D) (hprev : ∀ j < d, Nat.gcd (x-j) D = 1) :
    d ≤ x % q := by
  by_contra h
  have hdiv : q ∣ x-x%q := by
    have he := Nat.mod_add_div x q
    exact ⟨x/q, by omega⟩
  have hg := Nat.dvd_gcd hdiv hqD
  rw [hprev (x%q) (by omega)] at hg
  have he := Nat.dvd_one.mp hg
  have := hq.one_lt
  omega

theorem first_hit_offset_lt_gcd (x D d : ℕ)
    (hprev : ∀ j < d, Nat.gcd (x-j) D = 1)
    (hg : 1 < Nat.gcd (x-d) D) : d < Nat.gcd (x-d) D := by
  let g := Nat.gcd (x-d) D
  have hq := Nat.minFac_prime (by dsimp [g]; omega : g ≠ 1)
  have hqd := Nat.minFac_dvd g
  have hqD := hqd.trans (Nat.gcd_dvd_right _ _)
  have hm := first_hit_before_factor x D d g.minFac hq hqD hprev
  have hb := Nat.mod_lt x hq.pos
  have hle := Nat.le_of_dvd (by dsimp [g]; omega : 0 < g) hqd
  omega

theorem positive_second_jump_small_if_bad (x C d : ℕ)
    (hC : C ≤ 3*x+2) (hCpos : 0 < C) (hd : d < x)
    (hprev : ∀ j < d, Nat.gcd (x-j) (3*x+C) = 1)
    (hg : 1 < Nat.gcd (x-d) (3*x+C))
    (ha : 0 < x-d-Nat.gcd (x-d) (3*x+C))
    (hc : ¬ (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+
      Nat.gcd (x-d) (3*x+C)+2).Prime)
    (hb : x-d-Nat.gcd (x-d) (3*x+C) <
      (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+
      Nat.gcd (x-d) (3*x+C)+2).minFac) : x < 42 := by
  let g := Nat.gcd (x-d) (3*x+C)
  let A := x-d-g
  let D := 3*A+C+3*d+g+2
  change ¬ D.Prime at hc
  change A < D.minFac at hb
  have hgd : g ∣ A := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl g)
  have hgA : g ≤ A := Nat.le_of_dvd ha hgd
  have hdg : d < g := first_hit_offset_lt_gcd x (3*x+C) d hprev hg
  have hgx : g ≤ x-d := Nat.gcd_le_left _ (by omega)
  have hx : x < 3*A := by dsimp [A]; omega
  have hDA : D < 16*A+4 := by dsimp [D]; omega
  have hDpos : 0 < D := by dsimp [D]; omega
  have hs := Nat.minFac_sq_le_self hDpos hc
  have hA : A ≤ 14 := by nlinarith
  omega

theorem full_second_jump_small (x h t d : ℕ)
    (hh : 0 < h) (hhx : h ∣ x) (ht : t ≤ 3)
    (hd : d < x)
    (hprev : ∀ j < d, Nat.gcd (x-j) (3*x+t*h+2) = 1)
    (hg : 1 < Nat.gcd (x-d) (3*x+t*h+2))
    (hz : x-d = Nat.gcd (x-d) (3*x+t*h+2)) : x ≤ 536 := by
  let g := Nat.gcd (x-d) (3*x+t*h+2)
  have hdg : d < g := first_hit_offset_lt_gcd x (3*x+t*h+2) d hprev hg
  have hgpos : 0 < g := by dsimp [g]; omega
  have hxe : x = g+d := by dsimp [g] at *; omega
  have hh_le : h ≤ x := Nat.le_of_dvd (by omega) hhx
  have hC : t*h+2 ≤ 3*x+2 := by nlinarith
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right (x-d) (3*x+t*h+2)
  change 3*x+t*h+2 = g*k at hk
  have hklo : 4 ≤ k := by nlinarith
  have hkhi : k ≤ 12 := by nlinarith
  have hq := Nat.minFac_prime (by omega : k ≠ 1)
  have hqk := Nat.minFac_dvd k
  have hqD : k.minFac ∣ 3*x+t*h+2 := by
    rw [hk]
    exact dvd_mul_of_dvd_right hqk g
  have hdq := first_hit_before_factor x (3*x+t*h+2) d k.minFac hq hqD hprev
  have hmod := Nat.mod_lt x hq.pos
  have hqle := Nat.le_of_dvd (by omega : 0 < k) hqk
  have hdhi : d ≤ 11 := by omega
  have hkh : h ∣ k*x := dvd_mul_of_dvd_right hhx k
  have hother : h ∣ 3*x+t*h := dvd_add (dvd_mul_of_dvd_right hhx 3)
    (dvd_mul_left h t)
  have hid : k*x = 3*x+t*h+k*d+2 := by nlinarith
  have he : k*x-(3*x+t*h) = k*d+2 := by omega
  have hdiv : h ∣ k*d+2 := by rw [← he]; exact Nat.dvd_sub hkh hother
  have hhbound : h ≤ 134 := by
    have := Nat.le_of_dvd (by omega : 0 < k*d+2) hdiv
    nlinarith
  nlinarith

theorem first_jump_geometry (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    let h := Nat.gcd (p-d) (3*p+2)
    let x := p-d-h
    0 < x ∧ 0 < h ∧ h ∣ x ∧ p < 3*x ∧
      ∃ t : ℕ, t ≤ 3 ∧ 3*d+h+4 = t*h+2 := by
  dsimp only
  let h := Nat.gcd (p-d) (3*p+2)
  let x := p-d-h
  have hx : 0 < x := first_jump_positive p d hp hd hprev hg
  have hh : 0 < h := by dsimp [h]; omega
  have hhx : h ∣ x := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl h)
  have hle : h ≤ x := Nat.le_of_dvd hx hhx
  have hdlt : d < h := first_hit_offset_lt_gcd p (3*p+2) d hprev hg
  have hhp : h ≤ p-d := Nat.gcd_le_left _ (by omega)
  have hpx : p < 3*x := by dsimp [x] at *; omega
  have hdiv : h ∣ 3*d+2 := by
    have hx : h ∣ 3*(p-d) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 3
    have he : (3*p+2)-3*(p-d) = 3*d+2 := by omega
    rw [← he]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) hx
  obtain ⟨k,hk⟩ := hdiv
  have hk2 : k ≤ 2 := by nlinarith
  refine ⟨hx, hh, hhx, hpx, k+1, by omega, ?_⟩
  nlinarith

theorem factor_bound_of_prefix (n N : ℕ) (hn : 1 ≤ n)
    (hN : n+a n ≤ N) (hprefix : Prefix N) :
    ¬ (2*a n+2*n+1).Prime → (2*a n+2*n+1).minFac ≤ a n := by
  intro hc
  by_contra h
  have hz := small_remainder_zero n hn (by omega)
  have hp := hprefix (n+a n) (by omega) hN hz
  have he : 2*(n+a n)+1 = 2*a n+2*n+1 := by omega
  exact hc (he ▸ hp)

theorem safe_jump_from_first_geometry (n h t d : ℕ) (hn : 1 ≤ n)
    (hh : 0 < h) (hhx : h ∣ a n) (ht : t ≤ 3)
    (hC : 2*n+1 = a n+t*h+2) (hsize : n+a n ≤ 6*a n+3)
    (hd : d < a n)
    (hprev : ∀ j < d, Nat.gcd (a n-j) (2*a n+2*n+1) = 1)
    (hg : 1 < Nat.gcd (a n-d) (2*a n+2*n+1))
    (hsmall : Prefix 4000) :
    ¬ (2*a (n+d+1)+2*(n+d+1)+1).Prime →
      (2*a (n+d+1)+2*(n+d+1)+1).minFac ≤ a (n+d+1) := by
  let x := a n
  let g := Nat.gcd (x-d) (3*x+t*h+2)
  let A := x-d-g
  have hD : 2*a n+2*n+1 = 3*x+t*h+2 := by dsimp [x]; omega
  have hprev' : ∀ j < d, Nat.gcd (x-j) (3*x+t*h+2) = 1 := by
    simpa only [← hD] using hprev
  have hg' : 1 < g := by simpa only [g, x, ← hD] using hg
  have hu : a (n+d) = x-d := unit_stretch n d hn (by omega) hprev
  have hgn : Nat.gcd (a (n+d)) (2*(n+d)+1) = g := by
    rw [← gcd_candidate, hu]
    dsimp [g]
    congr 1
    dsimp [x] at *
    omega
  have hs : a (n+d+1) = A := by
    rw [step (n+d) (by omega) (by omega), hgn, hu]
  have hgle : g ≤ x-d := Nat.gcd_le_left _ (by omega)
  have hDA : 2*a (n+d+1)+2*(n+d+1)+1 =
      3*A+(t*h+2)+3*d+g+2 := by
    dsimp [A,x] at *
    omega
  intro hc
  by_contra hb
  have hb' : A < (3*A+(t*h+2)+3*d+g+2).minFac := by
    rw [hDA, hs] at hb
    omega
  have hc' : ¬ (3*A+(t*h+2)+3*d+g+2).Prime := by rwa [hDA] at hc
  have hxbound : x ≤ 536 := by
    by_cases ha : 0 < A
    · have hh_le := Nat.le_of_dvd (by omega : 0 < x) hhx
      have hCb : t*h+2 ≤ 3*x+2 := by nlinarith
      have hxb := positive_second_jump_small_if_bad x (t*h+2) d hCb (by omega)
        hd hprev' hg' ha hc' hb'
      omega
    · have hz : x-d = Nat.gcd (x-d) (3*x+t*h+2) := by
        change ¬ 0 < x-d-g at ha
        omega
      exact full_second_jump_small x h t d hh hhx ht hd hprev' hg' hz
  have hN : n+d+1+a (n+d+1) ≤ 4000 := by
    rw [hs]
    dsimp [A,x] at *
    omega
  have hb0 := factor_bound_of_prefix (n+d+1) 4000 (by omega) hN hsmall hc
  omega

theorem geometry_after_first_jump (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hd : d < 2*s+1)
    (hprev : ∀ j < d, Nat.gcd (2*s+1-j) (3*(2*s+1)+2) = 1)
    (hg : 1 < Nat.gcd (2*s+1-d) (3*(2*s+1)+2)) :
    ∃ h t : ℕ, 0 < h ∧ h ∣ a (s+d+2) ∧ t ≤ 3 ∧
      2*(s+d+2)+1 = a (s+d+2)+t*h+2 ∧
      s+d+2+a (s+d+2) ≤ 6*a (s+d+2)+3 := by
  let p := 2*s+1
  let h := Nat.gcd (p-d) (3*p+2)
  let x := p-d-h
  obtain ⟨hx,hh,hhx,hpx,t,ht,htC⟩ :=
    first_jump_geometry p d ⟨s, rfl⟩ hd hprev hg
  have hr := restart s hs hz
  have hD : 2*a (s+1)+2*(s+1)+1 = 3*p+2 := by dsimp [p]; omega
  have hu : a (s+1+d) = p-d := by
    have he := unit_stretch (s+1) d (by omega) (by dsimp [p] at *; omega) (by
      intro j hj
      rw [hD, hr]
      exact hprev j hj)
    dsimp [p] at *
    omega
  have hgn : Nat.gcd (a (s+1+d)) (2*(s+1+d)+1) = h := by
    rw [← gcd_candidate, hu]
    dsimp [h]
    congr 1
    dsimp [p] at *
    omega
  have hn : a (s+d+2) = x := by
    have he := step (s+1+d) (by omega) (by omega)
    rw [hgn, hu] at he
    simpa only [show s+1+d+1 = s+d+2 by omega] using he
  have hle : h ≤ p-d := Nat.gcd_le_left _ (by dsimp [p]; omega)
  have hpdecomp : p = x+d+h := by dsimp [x]; omega
  change p < 3*x at hpx
  dsimp only [p] at hpdecomp hpx
  refine ⟨h,t,hh,?_,ht,?_,?_⟩
  · rwa [hn]
  · rw [hn]
    change 3*d+h+4 = t*h+2 at htC
    omega
  · rw [hn]
    omega
end Investigation


namespace CertifiedPrefix
open Investigation
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_61 : Nat.Prime 61 := by norm_num

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_73 : Nat.Prime 73 := by norm_num

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_101 : Nat.Prime 101 := by
  apply lucas_primality 101 (2 : ZMod 101)
  · change (2 : ZMod 101)^100 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 101-1 = 2^2 * 5^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 101)^50 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 101)^20 ≠ 1
      reduce_mod_char; decide

theorem prime_149 : Nat.Prime 149 := by
  apply lucas_primality 149 (2 : ZMod 149)
  · change (2 : ZMod 149)^148 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 149-1 = 2^2 * 37^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 149)^74 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 149)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_179 : Nat.Prime 179 := by
  apply lucas_primality 179 (2 : ZMod 179)
  · change (2 : ZMod 179)^178 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 179-1 = 2^1 * 89^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 179)^89 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (2 : ZMod 179)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_251 : Nat.Prime 251 := by
  apply lucas_primality 251 (6 : ZMod 251)
  · change (6 : ZMod 251)^250 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 251-1 = 2^1 * 5^3 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 251)^125 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 251)^50 ≠ 1
      reduce_mod_char; decide

theorem prime_281 : Nat.Prime 281 := by
  apply lucas_primality 281 (3 : ZMod 281)
  · change (3 : ZMod 281)^280 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 281-1 = 2^3 * 5^1 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 281)^140 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 281)^56 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 281)^40 ≠ 1
      reduce_mod_char; decide

theorem prime_449 : Nat.Prime 449 := by
  apply lucas_primality 449 (3 : ZMod 449)
  · change (3 : ZMod 449)^448 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 449-1 = 2^6 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 449)^224 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 449)^64 ≠ 1
      reduce_mod_char; decide

theorem prime_563 : Nat.Prime 563 := by
  apply lucas_primality 563 (2 : ZMod 563)
  · change (2 : ZMod 563)^562 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 563-1 = 2^1 * 281^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 563)^281 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_281 hd
      subst q
      change (2 : ZMod 563)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_1289 : Nat.Prime 1289 := by
  apply lucas_primality 1289 (6 : ZMod 1289)
  · change (6 : ZMod 1289)^1288 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1289-1 = 2^3 * 7^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 1289)^644 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 1289)^184 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (6 : ZMod 1289)^56 ≠ 1
      reduce_mod_char; decide

theorem prime_3761 : Nat.Prime 3761 := by
  apply lucas_primality 3761 (3 : ZMod 3761)
  · change (3 : ZMod 3761)^3760 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3761-1 = 2^4 * 5^1 * 47^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3761)^1880 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 3761)^752 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (3 : ZMod 3761)^80 ≠ 1
      reduce_mod_char; decide

theorem prime_11261 : Nat.Prime 11261 := by
  apply lucas_primality 11261 (2 : ZMod 11261)
  · change (2 : ZMod 11261)^11260 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11261-1 = 2^2 * 5^1 * 563^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 11261)^5630 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 11261)^2252 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_563 hd
      subst q
      change (2 : ZMod 11261)^20 ≠ 1
      reduce_mod_char; decide

theorem state_0 : a 1 = 1 ∧ Prefix 1 := by
  refine ⟨rfl, ?_⟩
  intro n hn hn1 hz
  have he : n = 1 := by omega
  subst n
  norm_num [a] at hz

theorem state_1 : a 2 = 0 ∧ Prefix 2 := by
  apply advance_stretch 1 1 1 (by decide) state_0.1 state_0.2 (by decide)
  · intro q hq hd
    change q ∣ 5 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_5).mp hd
    subst q
    decide
  · intro _
    exact prime_5

theorem state_2 : a 3 = 5 ∧ Prefix 3 := by
  exact advance_once 2 0 5 (by decide) state_1.1 state_1.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_3 : a 8 = 0 ∧ Prefix 8 := by
  apply advance_stretch 3 5 5 (by decide) state_2.1 state_2.2 (by decide)
  · intro q hq hd
    change q ∣ 17 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_17).mp hd
    subst q
    decide
  · intro _
    exact prime_17

theorem state_4 : a 9 = 17 ∧ Prefix 9 := by
  exact advance_once 8 0 17 (by decide) state_3.1 state_3.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_5 : a 26 = 0 ∧ Prefix 26 := by
  apply advance_stretch 9 17 17 (by decide) state_4.1 state_4.2 (by decide)
  · intro q hq hd
    change q ∣ 53 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_53).mp hd
    subst q
    decide
  · intro _
    exact prime_53

theorem state_6 : a 27 = 53 ∧ Prefix 27 := by
  exact advance_once 26 0 53 (by decide) state_5.1 state_5.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_7 : a 31 = 49 ∧ Prefix 31 := by
  apply advance_stretch 27 53 4 (by decide) state_6.1 state_6.2 (by decide)
  · intro q hq hd
    change q ∣ 161 at hd
    have he : 161 = 7^1 * 23^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_8 : a 32 = 42 ∧ Prefix 32 := by
  exact advance_once 31 49 42 (by decide) state_7.1 state_7.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_9 : a 74 = 0 ∧ Prefix 74 := by
  apply advance_stretch 32 42 42 (by decide) state_8.1 state_8.2 (by decide)
  · intro q hq hd
    change q ∣ 149 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_149).mp hd
    subst q
    decide
  · intro _
    exact prime_149

theorem state_10 : a 75 = 149 ∧ Prefix 75 := by
  exact advance_once 74 0 149 (by decide) state_9.1 state_9.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_11 : a 224 = 0 ∧ Prefix 224 := by
  apply advance_stretch 75 149 149 (by decide) state_10.1 state_10.2 (by decide)
  · intro q hq hd
    change q ∣ 449 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_449).mp hd
    subst q
    decide
  · intro _
    exact prime_449

theorem state_12 : a 225 = 449 ∧ Prefix 225 := by
  exact advance_once 224 0 449 (by decide) state_11.1 state_11.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_13 : a 237 = 437 ∧ Prefix 237 := by
  apply advance_stretch 225 449 12 (by decide) state_12.1 state_12.2 (by decide)
  · intro q hq hd
    change q ∣ 1349 at hd
    have he : 1349 = 19^1 * 71^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_14 : a 238 = 418 ∧ Prefix 238 := by
  exact advance_once 237 437 418 (by decide) state_13.1 state_13.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_15 : a 240 = 416 ∧ Prefix 240 := by
  apply advance_stretch 238 418 2 (by decide) state_14.1 state_14.2 (by decide)
  · intro q hq hd
    change q ∣ 1313 at hd
    have he : 1313 = 13^1 * 101^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_16 : a 241 = 403 ∧ Prefix 241 := by
  exact advance_once 240 416 403 (by decide) state_15.1 state_15.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_17 : a 644 = 0 ∧ Prefix 644 := by
  apply advance_stretch 241 403 403 (by decide) state_16.1 state_16.2 (by decide)
  · intro q hq hd
    change q ∣ 1289 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1289).mp hd
    subst q
    decide
  · intro _
    exact prime_1289

theorem state_18 : a 645 = 1289 ∧ Prefix 645 := by
  exact advance_once 644 0 1289 (by decide) state_17.1 state_17.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_19 : a 662 = 1272 ∧ Prefix 662 := by
  apply advance_stretch 645 1289 17 (by decide) state_18.1 state_18.2 (by decide)
  · intro q hq hd
    change q ∣ 3869 at hd
    have he : 3869 = 53^1 * 73^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_20 : a 663 = 1219 ∧ Prefix 663 := by
  exact advance_once 662 1272 1219 (by decide) state_19.1 state_19.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_21 : a 664 = 1218 ∧ Prefix 664 := by
  apply advance_stretch 663 1219 1 (by decide) state_20.1 state_20.2 (by decide)
  · intro q hq hd
    change q ∣ 3765 at hd
    have he : 3765 = 3^1 * 5^1 * 251^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_22 : a 665 = 1215 ∧ Prefix 665 := by
  exact advance_once 664 1218 1215 (by decide) state_21.1 state_21.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_23 : a 1880 = 0 ∧ Prefix 1880 := by
  apply advance_stretch 665 1215 1215 (by decide) state_22.1 state_22.2 (by decide)
  · intro q hq hd
    change q ∣ 3761 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_3761).mp hd
    subst q
    decide
  · intro _
    exact prime_3761

theorem state_24 : a 1881 = 3761 ∧ Prefix 1881 := by
  exact advance_once 1880 0 3761 (by decide) state_23.1 state_23.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_25 : a 1882 = 3760 ∧ Prefix 1882 := by
  apply advance_stretch 1881 3761 1 (by decide) state_24.1 state_24.2 (by decide)
  · intro q hq hd
    change q ∣ 11285 at hd
    have he : 11285 = 5^1 * 37^1 * 61^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_26 : a 1883 = 3755 ∧ Prefix 1883 := by
  exact advance_once 1882 3760 3755 (by decide) state_25.1 state_25.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_27 : a 1885 = 3753 ∧ Prefix 1885 := by
  apply advance_stretch 1883 3755 2 (by decide) state_26.1 state_26.2 (by decide)
  · intro q hq hd
    change q ∣ 11277 at hd
    have he : 11277 = 3^2 * 7^1 * 179^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_28 : a 1886 = 3744 ∧ Prefix 1886 := by
  exact advance_once 1885 3753 3744 (by decide) state_27.1 state_27.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_29 : a 5630 = 0 ∧ Prefix 5630 := by
  apply advance_stretch 1886 3744 3744 (by decide) state_28.1 state_28.2 (by decide)
  · intro q hq hd
    change q ∣ 11261 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_11261).mp hd
    subst q
    decide
  · intro _
    exact prime_11261

theorem verified_prefix : ∀ n : ℕ, 1 ≤ n → n ≤ 5630 → a n = 0 → (2*n+1).Prime := state_29.2

theorem final_zero : a 5630 = 0 := state_29.1
end CertifiedPrefix

#print axioms CertifiedPrefix.verified_prefix
#print axioms CertifiedPrefix.final_zero
