import Mathlib

/-!
# OEIS A274721: least k such that A051903(k^2+1) = n

Source: https://oeis.org/A274721
Credit: Sudharsan Rajendiran

A274721(n) (offset 1) is the least `k` such that the largest exponent of a prime in the
factorization of `k^2 + 1` (A051903) is `n`. The entry conjectures that for each `n > 1`,
`a(n) = A034939(n)` or `a(n) = 5^n - A034939(n)`, where A034939(n) is the smallest number `k` such
that `5^n` divides `k^2 + 1`.

Conventions: the largest prime exponent of `m` is `m.primeFactors.sup m.factorization` (equal to
`0` for `m = 1`, as A051903(1) = 0); `k` ranges over the natural numbers (including `0`). Least
elements are taken with `sInf` (each set is nonempty, e.g. by Hensel lifting of square roots of
`-1` modulo `5^n`). The subtraction `5^n - A034939(n)` is in `ℕ`, where `A034939(n) < 5^n`.
-/

namespace OMA.S_oeis_a274721

/-- A051903(m): the largest exponent in the prime factorization of `m` (`0` for `m = 1`). -/
def maxExp (m : ℕ) : ℕ := m.primeFactors.sup m.factorization

/-- A274721(n): the least `k` such that `maxExp (k^2 + 1) = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | maxExp (k ^ 2 + 1) = n}

/-- A034939(n): the smallest `k` such that `5^n` divides `k^2 + 1`. -/
noncomputable def A034939 (n : ℕ) : ℕ := sInf {k : ℕ | 5 ^ n ∣ k ^ 2 + 1}

end OMA.S_oeis_a274721

-- Problem: A274721: a(n) is the least k such that A051903(k^2+1) = n.
-- Upstream: formal-conjectures statements/oeis-a274721.lean:0 (declaration OMA.S_oeis_a274721.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A274721

/-- The coefficients of (1-t)^(-d-1), extended polynomially to all integers. -/
def f (d : ℕ) (j : ℤ) : GaussianInt := (Ring.multichoose (j+1) d : ℤ)

theorem f_zero (j : ℤ) : f 0 j = 1 := by simp [f]

theorem f_pascal (d : ℕ) (j : ℤ) : f (d+1) j - f (d+1) (j-1) = f d j := by
  simp only [f, sub_add_cancel, Ring.multichoose_succ_succ, Int.cast_add, add_sub_cancel_left]

theorem f_rec (d : ℕ) (j : ℤ) : (j : GaussianInt) * f d j = (j + (d : GaussianInt)) * f d (j-1) := by
  have h : j * Ring.multichoose (j+1) d = (j+d) * Ring.multichoose j d := by
    apply mul_left_cancel₀ (show (d.factorial : ℤ) ≠ 0 by positivity)
    rw [mul_left_comm, mul_left_comm _ (j + _), ← nsmul_eq_mul, ← nsmul_eq_mul,
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
    have E := congrArg (fun p : Polynomial ℕ => p.smeval j)
      ((ascPochhammer_succ_left ℕ d).symm.trans (ascPochhammer_succ_right ℕ d))
    simp only [Polynomial.smeval_mul, Polynomial.smeval_comp, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_one, npow_one, npow_zero,
      ← Polynomial.C_eq_natCast, Polynomial.smeval_C, nsmul_eq_mul, mul_one] at E
    exact E.trans (mul_comm _ _)
  simp only [f, sub_add_cancel]
  exact_mod_cast h

def u (d : ℕ) (j : ℤ) : GaussianInt := if 0 ≤ j then f d j else 0

def tr (X Y : GaussianInt) (g : ℤ → GaussianInt) : ℕ → ℤ → GaussianInt
  | 0, j => g j
  | m+1, j => X * tr X Y g m j - Y * tr X Y g m (j-1)

variable {X Y : GaussianInt} {g : ℤ → GaussianInt}

theorem tr_lin (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (fun i => a * g i + b * h i) m j =
    a * tr X Y g m j + b * tr X Y h m j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp only [tr, ih]; ring

def Rec (d : ℕ) (g : ℤ → GaussianInt) : Prop :=
  ∀ j : ℤ, (j : GaussianInt) * g j = (j + (d : GaussianInt)) * g (j-1)

theorem u_rec (d : ℕ) : Rec d (u d) := by
  intro j
  rcases lt_trichotomy j 0 with neg | rfl | pos
  · simp only [u, if_neg neg.not_ge, if_neg (show ¬0 ≤ j-1 by omega), mul_zero]
  · simp [u]
  · simpa only [u, if_pos pos.le, if_pos (show 0 ≤ j-1 by omega)] using f_rec d j

theorem tr_rec {d : ℕ} (hg : Rec d g) (m : ℕ) (j : ℤ) :
    (j : GaussianInt) * tr X Y g (m+1) j - (j+(d : GaussianInt)) * tr X Y g (m+1) (j-1) =
      -(↑(m+1 : ℕ) : GaussianInt) * Y * (tr X Y g m (j-1) - tr X Y g m (j-1-1)) := by
  induction m generalizing j with
  | zero =>
    have e := hg (j-1)
    push_cast at e
    simp only [tr]
    linear_combination X * hg j - Y * e
  | succ m ih =>
    have a := ih j
    have b := ih (j-1)
    simp only [tr, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_one] at a b ⊢
    linear_combination X * a - Y * b

/-- Adjacent zeros propagate down to the starting coefficient. -/
theorem tr_no_pair {d : ℕ} (hg : Rec d g) (h0 : g 0 ≠ 0)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ)
    (lo : 0 ≤ j) (hi : j ≤ m) (a : tr X Y g m j = 0)
    (b : tr X Y g m (j-1) = 0) : False := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact h0 a
  | succ m ih =>
    have e := tr_rec (X:=X) (Y:=Y) hg m j
    rw [a, b, mul_zero, mul_zero, sub_zero] at e
    have hm : (↑(m+1 : ℕ) : GaussianInt) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have he := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr hm) hy))
    rw [tr, ← he, ← sub_mul] at b
    have hz := (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr hxy)
    by_cases h : j = 0
    · rw [tr, hz, mul_zero, sub_zero] at a
      exact ih _ lo (by omega) ((mul_eq_zero.mp a).resolve_left hx) hz
    · exact ih (j-1) (by omega) (by omega) hz (he.symm.trans hz)


def v (d : ℕ) (j : ℤ) : GaussianInt := f d j - u d j

theorem tr_u_dvd (d m s : ℕ) (j : ℤ) (hj : j+s ≤ m) :
    X^s ∣ tr X Y (u d) m j := by
  induction m generalizing s j with
  | zero =>
    by_cases e : s = 0
    · simp [e]
    · simp [tr, u, show ¬ 0 ≤ j by omega]
  | succ m ih =>
    cases s with
    | zero => simp
    | succ s =>
      rw [tr]
      apply dvd_sub
      · rw [pow_succ']
        exact mul_dvd_mul_left X (ih _ j (by omega))
      · exact dvd_mul_of_dvd_right (ih _ (j-1) (by omega)) Y

theorem tr_v_dvd (d m s : ℕ) (j : ℤ) (hj : s ≤ j+d+1) :
    Y^s ∣ tr X Y (v d) m j := by
  induction m generalizing s j with
  | zero =>
    by_cases e : s = 0
    · simp [e]
    by_cases h : 0 ≤ j
    · simp [tr, v, u, h]
    have h' : j+1 = -↑(-(j+1)).toNat := by omega
    rw [tr, v, u, if_neg h, sub_zero, f, h',
      Ring.multichoose_neg_of_lt (-(j+1)).toNat d (by omega), Int.cast_zero]
    exact dvd_zero _
  | succ m ih =>
    cases s with
    | zero => simp
    | succ s =>
      rw [tr]
      apply dvd_sub
      · exact dvd_mul_of_dvd_right (ih _ j hj) X
      · rw [pow_succ']
        exact mul_dvd_mul_left Y (ih _ (j-1) (by omega))

theorem tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
    tr X Y (f (d+1)) m j - tr X Y (f (d+1)) m (j-1) = tr X Y (f d) m j := by
  induction m generalizing j with
  | zero => exact f_pascal d j
  | succ m ih =>
    simp only [tr]
    rw [← ih j, ← ih (j-1)]
    ring

theorem tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (f 0) m j = (X-Y)^m := by
  induction m generalizing j with
  | zero => simp [tr, f_zero]
  | succ m ih => rw [tr, ih, ih, ← sub_mul, pow_succ']

noncomputable def mag (z : GaussianInt) : ℝ := ‖GaussianInt.toComplex z‖

theorem mag_mul (a b : GaussianInt) : mag (a*b) = mag a * mag b := by
  simp [mag]

theorem mag_sub (a b : GaussianInt) : mag (a-b) ≤ mag a + mag b := by
  unfold mag
  rw [map_sub]
  exact norm_sub_le _ _

theorem mag_sq (a : GaussianInt) : mag a ^ 2 = (a.norm : ℝ) := by
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
  rfl

theorem mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ mag a := by
  have h : 1 ≤ a.norm := GaussianInt.norm_pos.mpr ha
  have e : (1 : ℝ) ≤ mag a ^ 2 := by rw [mag_sq]; exact_mod_cast h
  have hn : 0 ≤ mag a := norm_nonneg _
  nlinarith

theorem f_bound (d j : ℕ) : mag (f d j) ≤ (2:ℝ)^j * 2^d := by
  have h : Ring.multichoose ((j:ℤ)+1) d = ((j+d).choose d : ℤ) := by
    rw [← Nat.cast_succ]
    change ((j+1+d-1).choose d : ℤ) = _
    rw [show j+1+d-1=j+d by omega]
  simp only [mag, f, h, map_natCast, Int.cast_natCast, Complex.norm_natCast, ← pow_add]
  exact_mod_cast Nat.choose_le_two_pow (j+d) d

theorem tr_f_bound {D E L : ℝ}
    (hx : mag (X-Y) ≤ D) (hy : mag Y ≤ E) (he : 2 ≤ L)
    (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D*L + E = L * (D+E/L))
    (m d j : ℕ) : mag (tr X Y (f d) m j) ≤ 2^j * L^d * (D+E/L)^m := by
  have hp : 0 < L := by linarith
  induction m generalizing d with
  | zero =>
    rw [tr, pow_zero, mul_one]
    exact (f_bound d j).trans (by gcongr)
  | succ m ih =>
    cases d with
    | zero =>
      rw [tr_constant, pow_zero, mul_one]
      have hh : mag ((X-Y)^(m+1)) = mag (X-Y)^(m+1) := by simp [mag]
      rw [hh]
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
      exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_add_of_nonneg_right (by positivity))) _
    | succ d =>
      rw [tr, show tr X Y (f (d+1)) m (j-1) =
        tr X Y (f (d+1)) m j - tr X Y (f d) m j from
        (eq_sub_iff_add_eq.mpr (by linear_combination -tr_pascal X Y m d j))]
      rw [show ∀ a b : GaussianInt, X*a-Y*(a-b) = (X-Y)*a-(-Y)*b from by intros; ring]
      refine (mag_sub _ _).trans ?_
      rw [mag_mul, mag_mul, show mag (-Y) = mag Y by simp [mag]]
      refine le_trans (add_le_add (mul_le_mul hx (ih (d+1)) (norm_nonneg _) hd)
        (mul_le_mul hy (ih d) (norm_nonneg _) hl)) ?_
      rw [pow_succ (L:ℝ), pow_succ (D+E/L) m]
      apply le_of_eq
      linear_combination (2:ℝ)^j * L^d * (D+E/L)^m * eq

theorem tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) :
    tr X Y (u d) m j = 0 := by
  induction m generalizing j with
  | zero => simp [tr, u, hj.not_ge]
  | succ m ih => rw [tr, ih _ hj, ih _ (by omega), mul_zero, mul_zero, sub_zero]

theorem tr_u_bound {Q R : ℝ} (hx : mag X ≤ Q) (hy : mag Y ≤ Q)
    (hq : 0 ≤ Q) (hr : 3*Q ≤ 2*R)
    (m d j : ℕ) : mag (tr X Y (u d) m j) ≤ 2^j * 2^d * R^m := by
  have hp : 0 ≤ R := by linarith
  induction m generalizing j with
  | zero => simpa [tr, u] using f_bound d j
  | succ m ih =>
    rw [tr, pow_succ (R:ℝ)]
    refine (mag_sub _ _).trans ?_
    rw [mag_mul, mag_mul]
    have h : mag (tr X Y (u d) m (j-1)) ≤ 2^j * 2^d * R^m / 2 := by
      cases j with
      | zero =>
        rw [tr_u_neg _ _ _ _ _ (by norm_num), show mag 0 = 0 by simp [mag]]
        positivity
      | succ j =>
        rw [Nat.cast_succ, add_sub_cancel_right, pow_succ]
        exact (ih j).trans (le_of_eq (by ring))
    refine le_trans (add_le_add (mul_le_mul hx (ih j) (norm_nonneg _) hq)
      (mul_le_mul hy h (norm_nonneg _) hq)) ?_
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (2:ℝ)^j * 2^d * R^m by positivity)]

def weights (a b : GaussianInt) (d : ℕ) (j : ℤ) := a * f d j + -b * u d j

theorem weights_rec (a b : GaussianInt) (d : ℕ) : Rec d (weights a b d) := by
  intro j
  unfold weights
  linear_combination a * f_rec d j - b * u_rec d j

theorem weights_dvd {a b : GaussianInt} {d m s : ℕ} {j : ℤ}
    (hx : X^s ∣ a) (hy : Y^s ∣ a-b) (h1 : j+s ≤ m) (h2 : s ≤ j+d+1) :
    (X*Y)^s ∣ tr X Y (weights a b d) m j := by
  have e : weights a b d = fun t => (a-b)*u d t + a*v d t := by
    funext t
    unfold weights v
    ring
  rw [e, tr_lin, mul_pow]
  exact dvd_add (by rw [mul_comm (X^s)]; exact mul_dvd_mul hy (tr_u_dvd d m s j h1))
    (mul_dvd_mul hx (tr_v_dvd d m s j h2))

theorem weights_bound {a b : GaussianInt} (hx : mag X ≤ 169) (hy : mag Y ≤ 169)
    (hxy : mag (X-Y) ≤ 3/2) (n : ℕ) (ha : mag a ≤ 5^n) (hb : mag b ≤ 2)
    (k j : ℕ) (hj : j ≤ 2*k) :
    mag (tr X Y (weights a b k) (5*k) j) ≤
    5^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k)) := by
  unfold weights
  rw [tr_lin, neg_mul, ← sub_eq_add_neg]
  refine (mag_sub _ _).trans ?_
  rw [mag_mul, mag_mul]
  refine le_trans (add_le_add
    (mul_le_mul ha (show mag (tr X Y (f k) (5*k) j) ≤ 2^j * 338^k * 2^(5*k) by
      simpa only [show (3:ℝ)/2+169/338 = 2 by norm_num] using
        tr_f_bound hxy hy (by norm_num : (2:ℝ) ≤ 338) (by norm_num) (by norm_num)
          (by norm_num) (5*k) k j) (norm_nonneg _) (by positivity))
    (mul_le_mul hb (tr_u_bound hx hy (by norm_num) (by norm_num : (3:ℝ)*169 ≤ 2*256) _ _ _) (norm_nonneg _) (by norm_num))) ?_
  gcongr <;> norm_num

theorem rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11) :
    (5:ℝ)^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k)) <
      13^(12*k) := by
  refine lt_of_le_of_lt (add_le_add_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 5 by norm_num) hn)
      (by positivity)) _) ?_
  rw [pow_add, pow_mul, pow_mul, pow_mul, pow_mul, pow_mul]
  clear hn
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    simp only [pow_succ _ k]
    nlinarith only [ih, show 0 ≤ ((5:ℝ)^12)^k * ((2^2)^k * 338^k * (2^5)^k) by positivity,
      show 0 ≤ ((2:ℝ)^2)^k * 2^k * (256^5)^k by positivity]

theorem no_small_pair {a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (xsz : mag X ≤ 169) (ysz : mag Y ≤ 169) (dsz : mag (X-Y) ≤ 3/2)
    (prod : mag (X*Y) = 13^4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y)
    (hx : X^(3*k) ∣ a) (hy : Y^(3*k) ∣ a-b)
    (ha : mag a ≤ 5^n) (hb : mag b ≤ 2) (hab : a-b ≠ 0) : False := by
  have zero (j : ℕ) (lo : 2*k ≤ j+1) (hi : j ≤ 2*k) :
      tr X Y (weights a b k) (5*k) j = 0 := by
    have lt := (weights_bound xsz ysz dsz n ha hb k j hi).trans_lt (rates hk hn)
    obtain ⟨q,eq⟩ := weights_dvd (d:=k) (m:=5*k) (j:=j) hx hy (by omega) (by omega)
    rw [eq] at lt ⊢
    have hpow : mag ((X*Y)^(3*k)) = 13^(12*k) := by
      rw [show 12*k = 4*(3*k) by omega, pow_mul (13:ℝ), ← prod]
      simp [mag]
    rw [mag_mul, hpow] at lt
    by_cases h : q = 0
    · rw [h, mul_zero]
    · exact False.elim (lt_irrefl _ (lt_of_le_of_lt
        (le_mul_of_one_le_right (by positivity) (mag_lb h)) lt))
  have start : weights a b k 0 ≠ 0 := by
    simpa [weights, u, f, Ring.multichoose_one, sub_eq_add_neg] using hab
  apply tr_no_pair (weights_rec a b k) start xn yn ne (5*k) (↑(2*k)) (by omega)
    (by omega) (zero (2*k) (by omega) le_rfl)
  rw [show (↑(2*k) : ℤ)-1 = ↑(2*k-1) by omega]
  exact zero _ (by omega) (by omega)

def P : GaussianInt := ⟨3,2⟩
def I : GaussianInt := ⟨0,1⟩
def A : GaussianInt := ⟨-119,120⟩
def B : GaussianInt := ⟨-120,119⟩

theorem div_A {x : ℤ} {k : ℕ} (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : A^(3*k) ∣ (x:GaussianInt)-I := by
  have hc : IsCoprime P (5 + I) := ⟨⟨-5,2⟩, 4, by decide⟩
  obtain ⟨r,hr⟩ := h
  have hr' : (x:GaussianInt) - 5 = 13 * (r:GaussianInt) := by exact_mod_cast hr
  have e : (x:GaussianInt)+I = 5+I+P*(star P * r) := by
    rw [← mul_assoc P, show P*star P = 13 by decide]
    linear_combination hr'
  have hc' : IsCoprime (P^(12*k)) ((x:GaussianInt)+I) := by
    rw [e]
    exact (hc.add_mul_left_right _).pow_left
  rw [show A = P^4 by decide, ← pow_mul, show 4*(3*k)=12*k by omega]
  apply hc'.dvd_of_dvd_mul_left
  rw [show ((x:GaussianInt)+I)*(x-I) = (x:GaussianInt)^2 - I^2 by ring,
    show I^2 = -1 by decide, sub_neg_eq_add]
  have h13 : P ∣ (13:GaussianInt) := ⟨star P, by decide⟩
  exact (pow_dvd_pow_of_dvd h13 _).trans (by exact_mod_cast hd)

theorem div_B {x : ℤ} {k : ℕ} (h : A^(3*k) ∣ (x:GaussianInt)-I) :
    B^(3*k) ∣ (x:GaussianInt)+I := by
  have e := map_dvd (starRingEnd GaussianInt) h
  rw [map_pow, map_sub, map_intCast, starRingEnd_apply, starRingEnd_apply,
      show star I = -I by decide, sub_neg_eq_add] at e
  rw [show B = -I * star A by decide, mul_pow]
  have hu : -I ∣ (1:GaussianInt) := ⟨I, by decide⟩
  simpa using mul_dvd_mul (pow_dvd_pow_of_dvd hu (3*k)) e

theorem mag_A : mag A = 169 := by
  have h := mag_sq A
  rw [show A.norm = 28561 by decide] at h
  norm_num at h
  nlinarith [show 0 ≤ mag A from norm_nonneg _]

theorem mag_B : mag B = 169 := by
  have h := mag_sq B
  rw [show B.norm = 28561 by decide] at h
  norm_num at h
  nlinarith [show 0 ≤ mag B from norm_nonneg _]

theorem exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (hx : x.natAbs < 5^n) (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : False := by
  have hA := div_A h hd
  have hB := div_B hA
  have e : (x:GaussianInt)-I - (-2*I) = (x:GaussianInt)+I := by ring
  have hI : mag I = 1 := by
    have t := mag_sq I
    rw [show I.norm = 1 by decide] at t
    norm_num at t
    exact t.resolve_right (by have hh : 0 ≤ mag I := norm_nonneg _; linarith)
  have hD : mag (A-B) ≤ 3/2 := by
    have t := mag_sq (A-B)
    rw [show (A-B).norm = 2 by decide] at t
    norm_num at t
    nlinarith
  apply no_small_pair (b:=-2*I) hk hn mag_A.le mag_B.le hD
    (by rw [mag_mul, mag_A, mag_B]; norm_num) (by decide) (by decide) (by decide)
    hA (by rw [e]; exact hB)
  · apply (mag_sub _ _).trans
    rw [hI, show mag (x:GaussianInt) = (x.natAbs:ℝ) by simp [mag]]
    exact_mod_cast (show x.natAbs + 1 ≤ 5^n from hx)
  · rw [mag_mul, hI, mul_one]
    rw [show (-2:GaussianInt) = -((2:ℕ):GaussianInt) by norm_num]
    simp only [mag, map_neg, norm_neg, map_natCast, Complex.norm_natCast]
    norm_num
  · rw [e]
    intro he
    have hi := congrArg (fun z : GaussianInt => (GaussianInt.toComplex z).im) he
    simp [I] at hi

/-- A uniform bound for the 13-adic comparison. -/
theorem tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5^n) (hd : 13^n ∣ x^2+1) :
    False := by
  let k := n / 12
  have hk : 24 ≤ k := by unfold k; omega
  have hn' : n ≤ 12*k+11 := by unfold k; omega
  have d : (13:ℤ)^(12*k) ∣ (x:ℤ)^2+1 := by
    exact_mod_cast (pow_dvd_pow 13 (show 12*k ≤ n by unfold k; omega)).trans hd
  have t : (13:ℤ) ∣ (x:ℤ)^2+1 := (dvd_pow_self _ (by omega : 12*k ≠ 0)).trans d
  have t' : (13:ℤ) ∣ ((x:ℤ)-5)*(-(x:ℤ)-5) := by
    rw [show ((x:ℤ)-5)*(-(x:ℤ)-5) = 13*2-((x:ℤ)^2+1) by ring]
    exact dvd_sub (dvd_mul_right _ _) t
  have prime : Prime (13:ℤ) := by norm_num
  rcases prime.dvd_or_dvd t' with h | h
  · exact exclude_signed hk hn' (by simpa using hx) h d
  · exact exclude_signed hk hn' (by simpa using hx) h (by simpa using d)



end OMA.A274721

namespace OMA.A274721
open OMA.S_oeis_a274721

theorem possible_prime {p n x : ℕ} (hp : p.Prime) (hn : 1 < n)
    (hx : x < 5^n) (h : p^n ∣ x^2+1) : p = 5 ∨ p = 13 ∨ p = 17 := by
  have lt : x^2+1 < 25^n := by
    rw [show 25 = 5^2 by rfl, ← pow_mul, mul_comm, pow_mul]
    have : 1 < 5^n := one_lt_pow₀ (by decide) (by omega)
    nlinarith
  have bound : p < 25 := by
    by_contra! hge
    exact lt.not_ge ((Nat.pow_le_pow_left hge n).trans (Nat.le_of_dvd (by positivity) h))
  have dvd : p^2 ∣ x^2+1 := (pow_dvd_pow _ hn).trans h
  by_cases two : p = 2
  · subst p
    have small := (((Nat.mod_modEq x (2^2)).pow 2).add_right 1).dvd_iff (dvd_refl _) |>.mpr dvd
    have e : x % (2^2) < 4 := Nat.mod_lt _ (by decide)
    interval_cases x % (2^2) <;> revert small <;> decide
  have dvd' : p ∣ x^2+1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans dvd
  have small := (((Nat.mod_modEq x p).pow 2).add_right 1).dvd_iff (dvd_refl _) |>.mpr dvd'
  have tab : ∀ q : Fin 25, Nat.Prime q.val → q.val ≠ 2 → ∀ y : Fin q.val, q.val ∣ y.val^2+1 →
      q.val = 5 ∨ q.val = 13 ∨ q.val = 17 := by decide
  exact tab ⟨p,bound⟩ hp two ⟨_,Nat.mod_lt _ hp.pos⟩ small

theorem max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0)
    (h : maxExp m = n) : ∃ p : ℕ, p.Prime ∧ p^n ∣ m ∧ ¬p^(n+1) ∣ m := by
  have ne : m.primeFactors.Nonempty := by
    by_contra he
    rw [maxExp, Finset.not_nonempty_iff_eq_empty.mp he, Finset.sup_empty] at h
    exact hn.ne h
  obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup _ ne m.factorization
  have pr := Nat.prime_of_mem_primeFactors hp
  have eq : m.factorization p = n := e.symm.trans h
  exact ⟨p, pr, (pr.pow_dvd_iff_le_factorization hm).mpr eq.ge, by
    rw [pr.pow_dvd_iff_le_factorization hm, eq]; omega⟩

theorem eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5^n)
    (hd : 5^n ∣ x^2+1) (he : ¬5^(n+1) ∣ x^2+1) : maxExp (x^2+1) = n := by
  have p5 : Nat.Prime 5 := by decide
  have hm : x^2+1 ≠ 0 := by positivity
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    have hd' := (pr.pow_dvd_iff_le_factorization hm).mpr h
    have dn := (pow_dvd_pow _ (Nat.le_succ n)).trans hd'
    have large : 5 < p := by
      rcases possible_prime pr hn hx dn with e | e | e
      · subst p; contradiction
      all_goals omega
    have cop : Nat.Coprime 5 p := (Nat.coprime_primes p5 pr).mpr large.ne
    have hprod := ((cop.pow_left n).pow_right n).mul_dvd_of_dvd_of_dvd hd dn
    have sz := Nat.le_of_dvd (by positivity) hprod
    nlinarith [Nat.pow_lt_pow_left large (by omega : n ≠ 0)]
  · have mem : 5 ∈ (x^2+1).primeFactors := Nat.mem_primeFactors.mpr
      ⟨p5, (dvd_pow_self 5 (by omega : n ≠ 0)).trans hd, hm⟩
    exact ((p5.pow_dvd_iff_le_factorization hm).mp hd).trans (Finset.le_sup (f := Nat.factorization _) mem)

theorem root_sum {p n x y : ℕ} (pr : p.Prime) (odd : 2 < p) (hn : 0 < n)
    (hx : p^n ∣ x^2+1) (hy : p^n ∣ y^2+1) (hne : x ≠ y)
    (lx : x < p^n) (ly : y < p^n) : x+y = p^n := by
  wlog hlt : x < y generalizing x y
  · rw [add_comm]
    exact this hy hx hne.symm ly lx (by omega)
  have div : p^n ∣ (x+y)*(y-x) := by
    rw [show (x+y)*(y-x) = (y^2+1)-(x^2+1) by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [Nat.add_sub_cancel_left]
      symm
      apply Nat.sub_eq_of_eq_add; ring]
    exact Nat.dvd_sub hy hx
  have no : ¬ p ∣ y-x := by
    intro h
    have hs : ¬ p ∣ x+y := by
      intro hs
      have h2x := Nat.dvd_sub hs h
      rw [show x+y-(y-x)=2*x by omega] at h2x
      have hpx := (pr.dvd_mul.mp h2x).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) odd)
      have hh := Nat.dvd_sub ((dvd_pow_self p hn.ne').trans hx)
        (hpx.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
      simp [pr.ne_one] at hh
    have hd := (pr.coprime_pow_of_not_dvd (m:=n) hs).symm.dvd_of_dvd_mul_left div
    exact (not_le_of_gt (by omega : y-x < p^n)) (Nat.le_of_dvd (by omega) hd)
  have hd := (pr.coprime_pow_of_not_dvd (m:=n) no).symm.dvd_of_dvd_mul_right div
  have lt : x+y < 2*p^n := by omega
  obtain ⟨t,ht⟩ := hd
  have : t < 2 := by nlinarith
  interval_cases t <;> simp_all

theorem root_exists (n : ℕ) : ∃ x : ℕ, 5^n ∣ x^2+1 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; exact ⟨2, by decide⟩
    obtain ⟨x,hx⟩ := ih
    have d : 5 ∣ x^2+1 := (dvd_pow_self 5 hz).trans hx
    have h : 5 ∣ 4*x^4 + 1 := by
      have e := dvd_mul_of_dvd_right d (4*(x^2-1))
      have h1 : 1 ≤ x^2 := by
        have := Nat.le_of_dvd (by positivity) d
        omega
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h1
      convert Nat.dvd_add e (dvd_refl 5) using 1
      rw [show x^4=(x^2)^2 by ring, hu, Nat.add_sub_cancel_left]
      ring
    refine ⟨x*(2*x^2+1), ?_⟩
    rw [pow_succ, show (x*(2*x^2+1))^2+1=(x^2+1)*(4*x^4+1) by ring]
    exact Nat.mul_dvd_mul hx h

theorem first_root (n : ℕ) (hn : 0 < n) :
    0 < A034939 n ∧ A034939 n < 5^n ∧ 5^n ∣ (A034939 n)^2+1 := by
  let S := {x : ℕ | 5^n ∣ x^2+1}
  have ne : S.Nonempty := root_exists n
  have h : 5^n ∣ (A034939 n)^2+1 := Nat.sInf_mem ne
  have red : (A034939 n)%5^n ∈ S :=
    ((((Nat.mod_modEq _ _).pow 2).add_right 1).dvd_iff (dvd_refl (5^n))).mpr h
  refine ⟨?_,lt_of_le_of_lt (Nat.sInf_le red) (Nat.mod_lt _ (by positivity)), h⟩
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he] at h
  have := Nat.le_of_dvd (by positivity) h
  have := one_lt_pow₀ (show 1 < (5:ℕ) by decide) hn.ne'
  omega

noncomputable def limit5 (n : ℕ) : ℕ :=
  if 5^(n+1) ∣ (A034939 n)^2+1 then 5^n-A034939 n else A034939 n

theorem mate_five {n : ℕ} (hn : 1 < n) : 5^n ∣ (5^n-A034939 n)^2+1 := by
  obtain ⟨pos,lt,dvd⟩ := first_root n (by omega)
  let r := A034939 n
  let s := 5^n-r
  have sum : r+s = 5^n := Nat.add_sub_of_le lt.le
  have d : 5^n ∣ s^2+1 := by
    have e := Nat.dvd_sub (dvd_add (dvd_mul_left (5^n) s) dvd)
      (dvd_mul_left (5^n) r)
    rw [← sum, show A034939 n = r from rfl, show s*(r+s)+(r^2+1)-r*(r+s)=s^2+1 by
      apply Nat.sub_eq_of_eq_add; ring] at e
    rwa [← sum]
  exact d

theorem limit_spec {n : ℕ} (hn : 1 < n) :
    limit5 n < 5^n ∧ maxExp ((limit5 n)^2+1) = n := by
  unfold limit5
  obtain ⟨pos,lt,dvd⟩ := first_root n (by omega)
  let r := A034939 n
  let s := 5^n-r
  have sum : r+s = 5^n := Nat.add_sub_of_le lt.le
  have lt' : s < 5^n := by change 0 < r at pos; omega
  have d : 5^n ∣ s^2+1 := mate_five hn
  by_cases he : 5^(n+1) ∣ r^2+1
  · rw [if_pos he]
    refine ⟨lt',eligible hn lt' d ?_⟩
    intro he'
    have more : 5^n < 5^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have ne : r ≠ s := by
      intro h
      have odd : Odd (5^n) := Odd.pow (by decide : Odd 5)
      obtain ⟨z,hz⟩ := odd
      omega
    have rr : r < 5^n := lt
    exact more.ne (sum.symm.trans
      (root_sum (by decide) (by decide) (by omega) he he' ne (rr.trans more) (lt'.trans more)))
  · rw [if_neg he]
    exact ⟨lt,eligible hn lt dvd he⟩

theorem exact_five {n : ℕ} (hn : 1 < n) :
    ∃ x : ℕ, x < 5^n ∧ maxExp (x^2+1) = n :=
  ⟨limit5 n,limit_spec hn⟩

theorem least_properties {n : ℕ} (hn : 1 < n) :
    a n < 5^n ∧ maxExp ((a n)^2+1) = n ∧ (n = 4 → a n ≤ 182) := by
  let S := {x : ℕ | maxExp (x^2+1) = n}
  obtain ⟨x,lt,eq⟩ := exact_five hn
  have mem : x ∈ S := eq
  refine ⟨lt_of_le_of_lt (Nat.sInf_le mem) lt, Nat.sInf_mem (Set.nonempty_of_mem mem), ?_⟩
  intro h
  rw [h]
  exact Nat.sInf_le (s:={x : ℕ | maxExp (x^2+1) = 4})
    (show maxExp (182^2+1) = 4 from eligible (by decide) (by decide) (by decide) (by decide))

theorem from_five {n : ℕ} (hn : 1 < n) (hd : 5^n ∣ (a n)^2+1) :
    a n = A034939 n ∨ a n = 5^n - A034939 n := by
  by_cases e : a n = A034939 n
  · exact Or.inl e
  obtain ⟨_,lt,d⟩ := first_root n (by omega)
  have h := root_sum (by decide) (by decide) (by omega) hd d e (least_properties hn).1 lt
  exact Or.inr (by omega)

/-- Each cut point carries a residue which bounds the whole interval to the next cut. -/
def checks (p : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | e::es, s, r =>
    let radius := if s = 4 ∧ e = 4 then 183 else 5^e
    decide (0 < s ∧ s ≤ e ∧ p^s ∣ r^2+1 ∧ radius ≤ r ∧ r+radius ≤ p^s) &&
      checks p es (e+1) ((r^3+3*r)/2 % p^(e+1))

theorem checks_sound {p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    {n : ℕ} (hn : 1 < n) (hd : p^n ∣ (a n)^2+1) (es : List ℕ)
    (s r : ℕ) (start : s ≤ n) (ok : checks p es s r = true) : ∀ e ∈ es, e < n := by
  induction es generalizing s r with
  | nil => simp
  | cons e es ih =>
    rw [checks, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨pos,_,dr,lo,hi⟩,tail⟩ := ok
    have outside : e < n := by
      by_contra! he
      obtain ⟨small,_,four⟩ := least_properties hn
      have lt : a n < (if s = 4 ∧ e = 4 then 183 else 5^e) := by
        split
        · exact Nat.lt_succ_of_le (four (by omega))
        · exact small.trans_le (Nat.pow_le_pow_right (by decide) he)
      have eq := root_sum hp hp' pos ((pow_dvd_pow _ start).trans hd) dr
        (lt.trans_le lo).ne (by omega) (by omega)
      omega
    simpa [outside] using ih (e+1) _ outside tail

theorem exclude13 {n : ℕ} (hn : 1 < n) (hd : 13^n ∣ (a n)^2+1) : False := by
  have h := checks_sound (by decide) (by decide) hn hd
    [2,3,4,7,9,15,23,37,58,93,149,238,379] 2 70 hn (by decide +kernel)
    379 (by simp)
  exact tail13 (by omega) (least_properties hn).1 hd

theorem small17 {n : ℕ} (hn : 1 < n) (hd : 17^n ∣ (a n)^2+1) : 6568 < n := by
  exact checks_sound (by decide) (by decide) hn hd
    [2,4,7,13,23,40,71,125,220,388,684,1204,2119,3731,6568] 2 38 hn (by decide +kernel)
    6568 (by simp)

theorem reduction (h17 : ∀ n x : ℕ, 6568 < n → x < 5^n → 17^n ∣ x^2+1 →
      ¬17^(n+1) ∣ x^2+1 → False) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  obtain ⟨lt,h,_⟩ := least_properties hn
  obtain ⟨p,pr,hd,he⟩ := max_witness (by omega) (by positivity) h
  rcases possible_prime pr hn lt hd with rfl | rfl | rfl
  · exact from_five hn hd
  · exact False.elim (exclude13 hn hd)
  · exact False.elim (h17 n _ (small17 hn hd) lt hd he)

end OMA.A274721


namespace OMA.A274721
open OMA.S_oeis_a274721

theorem margin_nat {a s h : ℕ} (hh : 480*s ≤ h) (ha : 4*a ≤ 7*h) (hs : 0 < s) :
    2^(10*s) * 5^a < 17^h := by
  have h1 : 2^(40*s) * 5^(7*h) < 17^(4*h) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hh
    rw [ht, mul_add 7, mul_add 4, pow_add, pow_add, ← mul_assoc]
    refine Nat.mul_lt_mul_of_lt_of_le ?_ ?_ (by positivity)
    · rw [← mul_assoc 7, ← mul_assoc 4, pow_mul, pow_mul 5, pow_mul 17, ← mul_pow]
      exact Nat.pow_lt_pow_left (by decide +kernel) hs.ne'
    · rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 10*s*4=40*s by omega, mul_comm a,
    mul_comm h]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)) h1

theorem margin {a s h : ℕ} (hh : 480*s ≤ h) (ha : 4*a ≤ 7*h) (hs : 0 < s) :
    (2:ℝ)^(10*s) * 5^a < 17^h := by exact_mod_cast margin_nat hh ha hs

def J : GaussianInt := ⟨4,1⟩

theorem oriented {x : ℕ} {n : ℕ} (hn : 0 < n) (hd : 17^n ∣ x^2+1) :
    ∃ z : ℤ, z.natAbs = x ∧ J^n ∣ (z:GaussianInt)-I ∧ (star J)^n ∣ (z:GaussianInt)+I := by
  have hi : (17:ℤ)^n ∣ (x:ℤ)^2 + 1 := by exact_mod_cast hd
  have d : (17:ℤ) ∣ (x:ℤ)^2+1 := (dvd_pow_self _ hn.ne').trans hi
  have dt : (17:ℤ) ∣ ((x:ℤ)-4)*(-(x:ℤ)-4) := by
    rw [show ((x:ℤ)-4)*(-(x:ℤ)-4) = 17-((x:ℤ)^2+1) by ring]
    exact dvd_sub (dvd_refl _) d
  have pr : Prime (17:ℤ) := by norm_num
  obtain ⟨z,hz,div⟩ : ∃ z : ℤ, z.natAbs = x ∧ (17:ℤ) ∣ z+4 := by
    rcases pr.dvd_or_dvd dt with t | t
    · exact ⟨-x, by simp, by simpa [add_comm, sub_eq_add_neg] using dvd_neg.mpr t⟩
    · exact ⟨x,by simp, by simpa [add_comm, sub_eq_add_neg] using dvd_neg.mpr t⟩
  have e : (17:GaussianInt)^n ∣ (z:GaussianInt)^2+1 := by
    have eq : (z:ℤ)^2=(x:ℤ)^2 := by rw [← hz]; simp
    have h : (17:ℤ)^n ∣ z^2+1 := by rwa [eq]
    exact_mod_cast h
  have cop : IsCoprime J (-4+I) := ⟨⟨2,-1⟩,2, by decide⟩
  obtain ⟨r,hr⟩ := div
  have hr' : (z:GaussianInt) + 4 = 17 * (r:GaussianInt) := by exact_mod_cast hr
  have he : (z:GaussianInt)+I = -4+I + J*(star J * r) := by
    rw [← mul_assoc J, show J * star J = 17 by decide]
    linear_combination hr'
  have hc : IsCoprime (J^n) ((z:GaussianInt)+I) := by
    rw [he]
    exact (cop.add_mul_left_right _).pow_left
  have hj : J^n ∣ (z:GaussianInt)-I := by
    apply hc.dvd_of_dvd_mul_left
    rw [show ((z:GaussianInt)+I)*(z-I) = (z:GaussianInt)^2-I^2 by ring,
      show I^2 = -1 by decide, sub_neg_eq_add]
    exact (pow_dvd_pow_of_dvd (show J ∣ (17:GaussianInt) from ⟨star J, by decide⟩) n).trans e
  refine ⟨z,hz,hj,?_⟩
  have hh := map_dvd (starRingEnd GaussianInt) hj
  rwa [map_pow,map_sub,map_intCast,starRingEnd_apply,starRingEnd_apply,
    show star I = -I by decide,sub_neg_eq_add] at hh

section
variable {X Y a b : GaussianInt}

theorem oriented_dvd {n m M d j s h : ℕ}
    (hx : J^n ∣ X) (hy : (star J)^n ∣ Y)
    (ha : J^m ∣ a) (hb : (star J)^m ∣ a-b)
    (h1 : j+s ≤ M) (h2 : s ≤ j+d+1) (h3 : h ≤ n*s) (h4 : h ≤ m) :
    (17:GaussianInt)^h ∣ tr X Y (weights a b d) M j := by
  have e : weights a b d = fun t => (a-b)*u d t + a*v d t := by
    funext t
    unfold weights v
    ring
  rw [e, tr_lin, show (17:GaussianInt) = J * star J by decide, mul_pow]
  have xu : J^h ∣ tr X Y (u d) M j := by
    apply (pow_dvd_pow J h3).trans
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hx s).trans (tr_u_dvd d M s _ (by omega))
  have yv : (star J)^h ∣ tr X Y (v d) M j := by
    apply (pow_dvd_pow (star J) h3).trans
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hy s).trans (tr_v_dvd d M s _ (by omega))
  rw [mul_comm (a-b)]
  exact dvd_add (mul_dvd_mul xu ((pow_dvd_pow _ h4).trans hb))
    (mul_dvd_mul ((pow_dvd_pow _ h4).trans ha) yv)

theorem oriented_bound {n m M d j : ℕ} (hn : 0 < n)
    (hx : mag X ≤ 5^n) (hy : mag Y ≤ 5^n) (hxy : mag (X-Y) ≤ 2)
    (ha : mag a ≤ 5^m) (hb : mag b ≤ 2) :
    mag (tr X Y (weights a b d) M j) ≤
      2^(j+2*M) * 5^(m+n*d) + 2^(1+j+d+M) * 5^(n*M) := by
  have h : (2:ℝ) ≤ 5^n := by
    exact le_trans (by norm_num : (2:ℝ) ≤ 5^1) (pow_le_pow_right₀ (by norm_num) hn)
  have e : (5:ℝ)^n / 5^n = 1 := div_self (by positivity)
  have hC := tr_f_bound hxy hy h (by norm_num) (by positivity) (by rw [e]; ring) M d j
  rw [e] at hC
  have hU := tr_u_bound hx hy (by positivity)
    (by linarith : (3:ℝ)*5^n ≤ 2*(2*5^n)) M d j
  unfold weights
  rw [tr_lin, neg_mul, ← sub_eq_add_neg]
  refine (mag_sub _ _).trans ?_
  rw [mag_mul, mag_mul]
  refine le_trans (add_le_add (mul_le_mul ha hC (norm_nonneg _) (by positivity))
    (mul_le_mul hb hU (norm_nonneg _) (by norm_num))) ?_
  apply add_le_add
  · rw [pow_add,pow_mul,pow_add,pow_mul]
    refine le_trans (b:=5^m * (2^j * ((5:ℝ)^n)^d * (2^2)^M)) ?_ (by exact le_of_eq (by ring))
    gcongr
    norm_num
  · simp only [pow_add, pow_one, mul_pow, pow_mul]
    exact le_of_eq (by ring)

theorem oriented_zero {n m M d j s h : ℕ} (hn : 0 < n)
    (hx : J^n ∣ X) (hy : (star J)^n ∣ Y)
    (ha : J^m ∣ a) (hb : (star J)^m ∣ a-b)
    (xs : mag X ≤ 5^n) (ys : mag Y ≤ 5^n) (ds : mag (X-Y) ≤ 2)
    (as' : mag a ≤ 5^m) (bs : mag b ≤ 2)
    (hs : 0 < s) (h1 : j+s ≤ M) (h2 : s ≤ j+d+1) (h3 : h ≤ n*s) (h4 : h ≤ m)
    (h5 : 480*s ≤ h) (h6 : 4*(m+n*d) ≤ 7*h) (h7 : 4*(n*M) ≤ 7*h)
    (h8 : M ≤ 2*s) (h9 : j+d ≤ s) :
    tr X Y (weights a b d) M j = 0 := by
  have small : mag (tr X Y (weights a b d) M j) < 17^h := by
    refine lt_of_le_of_lt (oriented_bound hn xs ys ds as' bs) ?_
    have u1 : (2:ℝ)*2^(j+2*M)*5^(m+n*d) < 17^h := by
      rw [← pow_succ']
      exact lt_of_le_of_lt (by gcongr <;> first | omega | norm_num) (margin h5 h6 hs)
    have u2 : (2:ℝ)*2^(1+j+d+M)*5^(n*M) < 17^h := by
      rw [← pow_succ']
      exact lt_of_le_of_lt (by gcongr <;> first | omega | norm_num) (margin h5 h7 hs)
    linarith
  obtain ⟨z,e⟩ := oriented_dvd hx hy ha hb h1 h2 h3 h4
  rw [e] at small ⊢
  have eq : mag ((17:GaussianInt)^h) = 17^h := by
    rw [show (17:GaussianInt) = ↑(17:ℕ) by norm_num]
    simp only [mag, map_pow, map_natCast, norm_pow, Complex.norm_natCast]
    norm_num
  rw [mag_mul, eq] at small
  by_cases hz : z = 0
  · rw [hz, mul_zero]
  · exact False.elim (small.not_ge (le_mul_of_one_le_right (by positivity) (mag_lb hz)))

theorem mag_sub_I (x : ℤ) : mag ((x:GaussianInt)-I) ≤ x.natAbs + 1 := by
  have h : mag I = 1 := by
    have e := mag_sq I
    rw [show I.norm = 1 by decide] at e
    norm_num at e
    exact e.resolve_right (by have : 0 ≤ mag I := norm_nonneg _; linarith)
  exact (mag_sub _ _).trans (by rw [h]; simp [mag])

theorem mag_add_I (x : ℤ) : mag ((x:GaussianInt)+I) ≤ x.natAbs + 1 := by
  have h := mag_sub_I (-x)
  rw [Int.cast_neg, show -(x:GaussianInt)-I = -(x+I) by ring, Int.natAbs_neg] at h
  simpa only [mag, map_neg, norm_neg] using h

theorem nonzero_plus (x : ℤ) : (x:GaussianInt)+I ≠ 0 := by
  intro e
  have hi := congrArg (fun z : GaussianInt => (GaussianInt.toComplex z).im) e
  simp [I] at hi

theorem single_identity (X Y a b : GaussianInt) :
    tr X Y (weights a b 1) 4 1 =
    a*(X-Y)^3*(2*X+2*Y) - b*(2*X^4-4*Y*X^3) := by
  unfold weights
  rw [tr_lin]
  have h1 (j : ℤ) : f 1 j = j + (1:GaussianInt) := by simp [f]
  norm_num [tr, u, h1]
  ring

theorem single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
    tr ((x:GaussianInt)-I) (x+I) (weights (y-I) (-2*I) 1) 4 1 ≠ 0 := by
  rw [single_identity]
  have eq : ∀ t w : GaussianInt,
      (w-I)*(t-I-(t+I))^3*(2*(t-I)+2*(t+I)) -
        (-2*I)*(2*(t-I)^4 - 4*(t+I)*(t-I)^3) =
      4*I*(8*t*w-t^4-6*t^2+3) := by
    intro t w
    have e : I^2 = -1 := by decide
    linear_combination (-32*w*I*t + 24*I*t^2 + 12*I^3 - 12*I) * e
  rw [eq]
  apply mul_ne_zero (by decide)
  intro hz
  have h : 8*x*y-x^4-6*x^2+3 = (0:ℤ) := by exact_mod_cast hz
  have d : x ∣ (3:ℤ) := ⟨x^3+6*x-8*y, by linear_combination h⟩
  exact hx.not_ge (Int.natAbs_le_of_dvd_ne_zero d (by decide))

theorem parameters {n m : ℕ} (hn : 6568 < n) (hm : 7*n < 4*m)
    (out : 2*m < 5*n ∨ 3*n ≤ m) :
    ∃ s d h : ℕ, 0 < s ∧ d < s ∧ h ≤ n*s ∧ h ≤ m ∧ 480*s ≤ h ∧
      4*(m+n*d) ≤ 7*h ∧ 4*(n*(2*s-d)) ≤ 7*h := by
  rcases out with lo | hi
  · exact ⟨2,1,min (n*2) m, by norm_num, by norm_num, by omega, by omega, by omega,
      by omega, by norm_num; omega⟩
  by_cases l : m < 4*n
  · exact ⟨3,1,n*3,by norm_num,by norm_num,le_rfl,by omega,by omega,by omega,by norm_num; omega⟩
  let s := m/n
  have hs : 4 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have le : n*s ≤ m := Nat.mul_div_le _ _
  have lt : m < n*(s+1) := by
    rw [mul_comm]
    by_contra! he
    have bad : s+1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr he
    omega
  have h1 := Nat.mul_le_mul_left n (show 2*(s/2) ≤ s by omega)
  have h2 := Nat.mul_le_mul_left n (show 4*(2*s-s/2) ≤ 7*s by omega)
  have h3 := Nat.mul_le_mul_left n hs
  rw [mul_add, mul_one] at lt
  rw [mul_left_comm] at h1
  rw [mul_left_comm, mul_left_comm n 7] at h2
  exact ⟨s,s/2,n*s,by omega,by omega,le_rfl,le,Nat.mul_le_mul_right _ (by omega),
    by omega, h2⟩

theorem separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m)
    (hx : x < 5^n) (hy : y < 5^m) (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1)
    (ne : x ≠ y) : 7*n < 4*m := by
  by_contra! h
  have e := margin_nat (s:=1) (by omega) h (by decide)
  have z : x < 5^m := hx.trans_le (Nat.pow_le_pow_right (by decide) hl.le)
  norm_num at e
  have hh := root_sum (by decide) (by decide) (by omega) dx
    ((pow_dvd_pow _ hl.le).trans dy) ne (by omega) (by omega)
  omega

theorem unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m)
    (hx : x < 5^n) (hy : y < 5^m) (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1) :
    x = y := by
  by_contra ne
  have hh := separated17 hn hl hx hy dx dy ne
  obtain ⟨z,hz,hX,hY⟩ := oriented (by omega) dx
  obtain ⟨w,hw,hA,hB⟩ := oriented (by omega) dy
  let X : GaussianInt := z-I
  let Y : GaussianInt := z+I
  let a : GaussianInt := w-I
  let b : GaussianInt := -2*I
  have ee : a-b = (w:GaussianInt)+I := by unfold a b; ring
  have hs1 : mag X ≤ 5^n := (mag_sub_I z).trans (by exact_mod_cast (show z.natAbs+1 ≤ 5^n by omega))
  have hs2 : mag Y ≤ 5^n := (mag_add_I z).trans (by exact_mod_cast (show z.natAbs+1 ≤ 5^n by omega))
  have hs3 : mag a ≤ 5^m := (mag_sub_I w).trans (by exact_mod_cast (show w.natAbs+1 ≤ 5^m by omega))
  have hXY : X-Y = b := by unfold X Y b; ring
  have hs4 : mag b ≤ 2 := by
    have e := mag_sq b
    rw [show b.norm = 4 by decide] at e
    norm_num at e
    nlinarith
  have zer := @oriented_zero X Y a b n m
  have ze {M d j s h : ℕ} := zer (M:=M) (d:=d) (j:=j) (s:=s) (h:=h)
    (by omega) hX hY hA (by rw [ee]; exact hB)
    hs1 hs2 (by rw [hXY]; exact hs4) hs3 hs4
  by_cases out : 2*m < 5*n ∨ 3*n ≤ m
  · obtain ⟨s,d,h,hs,hd,h3,h4,h5,h6,h7⟩ := parameters hn hh out
    have start : weights a b d 0 ≠ 0 := by
      have e : a-b ≠ 0 := by rw [ee]; exact nonzero_plus w
      simpa [weights,u,f,Ring.multichoose_one,sub_eq_add_neg] using e
    have x0 : X ≠ 0 := by
      intro e
      have hi := congrArg (fun t : GaussianInt => (GaussianInt.toComplex t).im) e
      simp [X,I] at hi
    have dist : X ≠ Y := sub_ne_zero.mp (hXY ▸ (by decide : b ≠ 0))
    apply tr_no_pair (weights_rec a b d) start x0 (nonzero_plus z) dist
      (2*s-d) (↑(s-d)) (by omega) (by omega)
    · exact ze hs (by omega) (by omega) h3 h4 h5 h6 h7 (by omega) (by omega)
    · rw [show (↑(s-d):ℤ)-1 = ↑(s-d-1) by omega]
      exact ze hs (by omega) (by omega) h3 h4 h5 h6 h7 (by omega) (by omega)
  · have eq := ze (M:=4) (d:=1) (j:=1) (s:=3) (h:=m) (by decide) (by decide)
      (by decide) (by omega) le_rfl (by omega) (by omega) (by omega) (by decide) (by decide)
    have x3 : 3 < z.natAbs := by
      have le : 17 ≤ x^2+1 := Nat.le_of_dvd (by positivity)
        ((dvd_pow_self _ (by omega : n ≠ 0)).trans dx)
      rw [hz]
      nlinarith
    exact single_nonzero z w x3 eq

end

def Exception (n : ℕ) : Prop :=
  1 < n ∧ ¬(a n = A034939 n ∨ a n = 5^n - A034939 n)

theorem exception17 {n : ℕ} (e : Exception n) :
    6568 < n ∧ a n < 5^n ∧ 17^n ∣ (a n)^2+1 ∧ ¬17^(n+1) ∣ (a n)^2+1 := by
  obtain ⟨hn,bad⟩ := e
  obtain ⟨lt,h,_⟩ := least_properties hn
  obtain ⟨p,pr,hd,he⟩ := max_witness (by omega) (by positivity) h
  rcases possible_prime pr hn lt hd with rfl | rfl | rfl
  · exact False.elim (bad (from_five hn hd))
  · exact False.elim (exclude13 hn hd)
  · exact ⟨small17 hn hd,lt,hd,he⟩

theorem at_most_one {n m : ℕ} (en : Exception n) (em : Exception m) : n = m := by
  wlog le : n ≤ m generalizing n m
  · exact (this em en (by omega)).symm
  by_contra ne
  obtain ⟨hn,lx,dx,_⟩ := exception17 en
  obtain ⟨_,ly,dy,_⟩ := exception17 em
  have eq := unique17 hn (lt_of_le_of_ne le ne) lx ly dx dy
  have h := (least_properties en.1).2.1
  rw [eq, (least_properties em.1).2.1] at h
  exact ne h.symm

end OMA.A274721

namespace OMA.A274721
open Finset OMA.S_oeis_a274721

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f i

def column (d : ℕ → ℕ) (i : ℕ) : ℕ := total (fun j => d j * d (i-j)) (i+1)

def carry (B : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (carry B d i + column d i) / B

def balanced (B : ℕ) (d : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => balanced B d i && decide
    (B ∣ carry B d i + column d i ∧ B ≤ 1024*d i ∧ 1024*(d i+1)+B ≤ 1024*B)

def blocks (B r : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([r], (r*r+1)/B)
  | i+1 =>
    let prev := blocks B r i
    let z := prev.2 + column (fun j => prev.1[j]?.getD 0) (i+1)
    let t := (z%B * ((r*((B+1)/2)) % B)) % B
    (prev.1 ++ [t], (z + 2*r*t)/B)

def sample (p : ℕ) : ℕ → ℕ
  | 0 => 4
  | i+1 =>
    let z := sample p i
    ((z^3+3*z)/2) % (17^(min p (2^(i+1))))

def testDigits (i : ℕ) := (blocks (17^6000000) (sample 6000000 23) 9).1[i]?.getD 0

theorem total_eq (f : ℕ → ℕ) (i : ℕ) :
    total f i = ∑ j ∈ range i, f j := by
  induction i with
  | zero => simp [total]
  | succ i ih => rw [total, ih, sum_range_succ]

def value (B : ℕ) (d : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, B^i*d i

theorem square_columns (B : ℕ) (d : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range k, B^i*column d i) ≡ (value B d k)^2 [MOD B^k] := by
  let f (i j : ℕ) := B^i*d i*(B^j*d j)
  have h : ∀ i, B^i * column d i = ∑ j ∈ range (i+1), f j (i-j) := by
    intro i
    unfold column
    rw [total_eq, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp [f]
    rw [show B^i=B^j*B^(i-j) by rw [← pow_add,Nat.add_sub_of_le hj']]
    ring
  simp_rw [h]
  rw [sum_range_diag_flip, value, sq, sum_mul]
  apply Nat.ModEq.sum
  intro i hi
  rw [mul_sum]
  change (∑ j ∈ range (k-i), f i j) ≡ ∑ j ∈ range k, f i j [MOD B^k]
  rw [← sum_range_add_sum_Ico (f i) (Nat.sub_le k i)]
  have e : B^k ∣ ∑ j ∈ Ico (k-i) k, f i j := by
    apply dvd_sum
    intro j hj
    have hj' := mem_Ico.mp hj
    have h' := pow_dvd_pow B (by omega : k ≤ i+j)
    unfold f
    rw [show B^i*d i*(B^j*d j) = B^(i+j)*(d i*d j) by rw [pow_add]; ring]
    exact dvd_mul_of_dvd_left h' _
  simpa using (Nat.modEq_zero_iff_dvd.mpr e).symm.add_left (∑ j ∈ range (k-i), f i j)

theorem block_root {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (ok : balanced B d k = true) :
    B^k ∣ (value B d k)^2+1 := by
  have h : (∑ i ∈ range k, B^i*column d i) + 1 = B^k * carry B d k := by
    induction k with
    | zero => simp [carry]
    | succ k ih =>
      obtain ⟨prev, pass⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨div, _⟩ := of_decide_eq_true pass
      rw [sum_range_succ,add_right_comm,ih prev,← mul_add,pow_succ, mul_assoc,
        carry, Nat.mul_div_cancel' div]
  exact (((square_columns B d k).add_right 1).dvd_iff (dvd_refl _)).mp ⟨_,h⟩

theorem block_size {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (pos : 0 < k)
    (ok : balanced B d k = true) :
    B^k ≤ 1024*value B d k ∧ 1024*value B d k + B^k ≤ 1024*B^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨prev,pass⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,lo,hi⟩ := of_decide_eq_true pass
    have h : value B d k ≤ B^k := by
      by_cases e : k = 0
      · simp [e,value]
      · have := ih (by omega) prev
        omega
    rw [show value B d (k+1) = value B d k + B^k*d k by rw [value, value, sum_range_succ],
      pow_succ]
    constructor
    · nlinarith only [Nat.mul_le_mul_left (B^k) lo, Nat.zero_le (value B d k)]
    · nlinarith only [Nat.mul_le_mul_left (B^k) hi,h]

theorem prefix_ok {B : ℕ} {d : ℕ → ℕ} {k l : ℕ} (hl : k ≤ l)
    (ok : balanced B d l = true) : balanced B d k = true := by
  induction l, hl using Nat.le_induction with
  | base => exact ok
  | succ l _ ih => exact ih (Bool.and_eq_true_iff.mp ok).1

theorem block_range {d : ℕ → ℕ} {n : ℕ}
    (ok : balanced (17^6000000) d 10 = true) (hn : 12000000 < n)
    (hd : 17^n ∣ (a n)^2+1) : 105000000 < n := by
  by_contra! hu
  let k := min 10 (n/6000000)
  have hk : 0 < k := by unfold k; omega
  have h : 6000000*k ≤ n := by unfold k; omega
  have h' : 4*n ≤ 7*(6000000*k) := by unfold k; omega
  have bound := margin_nat (s:=1) (by omega) h' (by decide)
  have test := prefix_ok (show k ≤ 10 by unfold k; omega) ok
  have r := block_root test
  have sz := block_size hk test
  rw [← pow_mul] at r sz
  obtain ⟨lt,_,_⟩ := least_properties (show 1 < n by omega)
  norm_num at bound
  have eq := root_sum (by decide) (by decide) (by omega)
    ((pow_dvd_pow _ h).trans hd) r (by omega) (by omega) (by omega)
  omega


theorem testBalanced : balanced (17^6000000) testDigits 10 = true := by decide +kernel
theorem initial : checks 17 [2,4,7,13,23,40,71,125,220,388,684,1204,2119,3731,6568,
  11167,18985,32276,54870,93280,158577,269582,458291,779096,1324464,2251590,3827704,
  4200000,7000000,12000000] 2 38 = true := by decide +kernel

theorem exception_large {n : ℕ} (e : Exception n) : 105000000 < n := by
  have hd := (exception17 e).2.2.1
  have l := checks_sound (by decide) (by decide) e.1 hd _ 2 38 e.1 initial
    12000000 (by simp)
  exact block_range testBalanced l hd

theorem verified {n : ℕ} (hn : 1 < n) (he : n ≤ 105000000) :
    a n = A034939 n ∨ a n = 5^n - A034939 n := by
  by_contra bad
  exact he.not_gt (exception_large ⟨hn,bad⟩)

end OMA.A274721


namespace OMA.A274721
open OMA.S_oeis_a274721

theorem limit_min {n x : ℕ} (hn : 1 < n) (lt : x < 5^n) (d : 5^n ∣ x^2+1)
    (h : maxExp (x^2+1) = n) : limit5 n ≤ x := by
  unfold limit5
  split
  · rename_i he
    have ne : x ≠ A034939 n := by
      intro eq
      rw [← eq] at he
      have p5 : Nat.Prime 5 := by decide
      have non : x^2+1 ≠ 0 := by positivity
      have mem := Nat.mem_primeFactors.mpr
        ⟨p5,(dvd_pow_self _ (by omega : n ≠ 0)).trans d,non⟩
      have le : n+1 ≤ maxExp (x^2+1) := ((p5.pow_dvd_iff_le_factorization non).mp he).trans
        (Finset.le_sup (f:=Nat.factorization _) mem)
      omega
    obtain ⟨_,small,dv⟩ := first_root n (by omega)
    have := root_sum (by decide) (by decide) (by omega) d dv ne lt small
    omega
  · exact Nat.sInf_le (s:={r : ℕ | 5^n ∣ r^2+1}) d

theorem limit_eq {n : ℕ} (hn : 1 < n) :
    (a n = A034939 n ∨ a n = 5^n - A034939 n) ↔ a n = limit5 n := by
  constructor
  · intro eq
    obtain ⟨lt,h,_⟩ := least_properties hn
    have d : 5^n ∣ (a n)^2+1 := by
      rcases eq with e | e
      · rw [e]
        exact (first_root n (by omega)).2.2
      · rw [e]
        exact mate_five hn
    have l : a n ≤ limit5 n := Nat.sInf_le (s:={x : ℕ | maxExp (x^2+1)=n})
      (limit_spec hn).2
    exact le_antisymm l (limit_min hn lt d h)
  · intro h
    rw [h]
    unfold limit5
    split <;> simp

theorem eligible17 {x n : ℕ} (hn : 1 < n) (hx : x < 5^n)
    (hd : 17^n ∣ x^2+1) (he : ¬17^(n+1) ∣ x^2+1) : maxExp (x^2+1) = n := by
  have p17 : Nat.Prime 17 := by decide
  have hm : x^2+1 ≠ 0 := by positivity
  have mem : 17 ∈ (x^2+1).primeFactors := Nat.mem_primeFactors.mpr
    ⟨p17, (dvd_pow_self _ (by omega : n ≠ 0)).trans hd, hm⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    have d := (pr.pow_dvd_iff_le_factorization hm).mpr h
    have dn := (pow_dvd_pow _ (Nat.le_succ n)).trans d
    obtain ⟨le,ne⟩ : 5 ≤ p ∧ p ≠ 17 := by
      rcases possible_prime pr hn hx dn with e | e | e
      · omega
      · omega
      · subst p; contradiction
    have cop := (Nat.coprime_primes pr p17).mpr ne
    have prod := ((cop.pow_left n).pow_right n).mul_dvd_of_dvd_of_dvd dn hd
    have sz := Nat.le_of_dvd (by positivity) prod
    have ls := Nat.mul_le_mul_right (17^n) (Nat.pow_le_pow_left le n)
    nlinarith [Nat.pow_lt_pow_left (by decide : 5 < 17) (by omega : n ≠ 0)]
  · exact ((p17.pow_dvd_iff_le_factorization hm).mp hd).trans
      (Finset.le_sup (f:=Nat.factorization _) mem)

theorem exception_iff_short {n : ℕ} (hn : 1 < n) :
    Exception n ↔ ∃ x < limit5 n, 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1 := by
  constructor
  · intro e
    have l : a n ≤ limit5 n := Nat.sInf_le (s:={x : ℕ | maxExp (x^2+1)=n})
      (limit_spec hn).2
    exact ⟨_,lt_of_le_of_ne l (fun h => e.2 ((limit_eq hn).mpr h)), (exception17 e).2.2⟩
  · rintro ⟨x,hx,d,h⟩
    have l : a n ≤ x := Nat.sInf_le (s:={u : ℕ | maxExp (u^2+1)=n})
      (eligible17 hn (hx.trans (limit_spec hn).1) d h)
    exact ⟨hn, fun he => (l.trans_lt hx).ne ((limit_eq hn).mp he)⟩

theorem norm_power (n : ℕ) : (J^n).norm = (17:ℤ)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, show J.norm = 17 by decide, pow_succ]

theorem norm_quot {n : ℕ} {x : ℤ} {c : GaussianInt}
    (e : (x:GaussianInt)-I = J^n * c) :
    x.natAbs^2+1 = 17^n * c.norm.natAbs := by
  have h := congrArg Zsqrtd.norm e
  rw [Zsqrtd.norm_mul,norm_power] at h
  have he : ((x:GaussianInt)-I).norm = x^2+1 := by
    simp [Zsqrtd.norm_def,I,sq]
  rw [he] at h
  apply Int.ofNat_injective
  simpa [GaussianInt.abs_natCast_norm,Int.natAbs_sq] using h

def Short (n : ℕ) (c : GaussianInt) : Prop :=
  (J^n*c).im = -1 ∧ ¬17 ∣ c.norm.natAbs ∧ 17^n*c.norm.natAbs ≤ (limit5 n)^2

theorem criterion {n : ℕ} (hn : 1 < n) :
    Exception n ↔ ∃ c : GaussianInt, Short n c := by
  rw [exception_iff_short hn]
  constructor
  · rintro ⟨x,hx,d,h⟩
    obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) d
    have eq := norm_quot e
    rw [hz] at eq
    refine ⟨c,?_,?_,?_⟩
    · rw [← e]; simp [I]
    · intro div
      exact h (by rw [eq,pow_succ]; exact Nat.mul_dvd_mul_left _ div)
    · rw [← eq]
      exact Nat.pow_lt_pow_left hx (by decide)
  · rintro ⟨c,hi,hp,hc⟩
    let x := (J^n*c).re
    have e : (x:GaussianInt)-I = J^n*c := by
      apply Zsqrtd.ext
      · simp [x,I]
      · simp [hi,I]
    have eq := norm_quot e
    rw [← eq] at hc
    refine ⟨x.natAbs,?_,⟨_,eq⟩,?_⟩
    · by_contra! ge
      have := Nat.pow_le_pow_left ge 2
      omega
    · rwa [eq, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]

theorem bezout_criterion {n : ℕ} (hn : 1 < n) :
    Exception n ↔ ∃ u v : ℤ, (J^n).re*v + (J^n).im*u = -1 ∧
      ¬17 ∣ u^2+v^2 ∧ 17^n*(u^2+v^2) ≤ (limit5 n : ℤ)^2 := by
  rw [criterion hn]
  have e (u v : ℤ) : Short n ⟨u,v⟩ ↔
      (J^n).re*v + (J^n).im*u = -1 ∧ ¬17 ∣ u^2+v^2 ∧
      17^n*(u^2+v^2) ≤ (limit5 n : ℤ)^2 := by
    let c : GaussianInt := ⟨u,v⟩
    have eq : (c.norm.natAbs : ℤ) = u^2+v^2 := by
      rw [GaussianInt.abs_natCast_norm]
      simp [c, Zsqrtd.norm_def, sq]
    rw [← eq]
    unfold Short
    rw [Zsqrtd.im_mul]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    exact ⟨u,v,(e u v).mp h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨_,(e u v).mpr h⟩

end OMA.A274721

namespace OMA.A274721.PellAux
open Zsqrtd
variable {d : ℤ} {z : ℤ√d}

theorem norm_sq_pow (h : z.norm = -1) (n : ℕ) : (z^n).norm ^ 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ z, norm_mul, mul_pow, ih, h]; decide

theorem im_dvd (z : ℤ√d) (n : ℕ) : z.im ∣ (z^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

theorem growth (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
    1 ≤ (z^k).re ∧ k * z.im ≤ (z^k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ z.re := hx
    have h2 := mul_nonneg (show (0:ℤ) ≤ k by positivity) hy.le
    rw [pow_succ, re_mul, im_mul, Nat.cast_succ]
    constructor
    · have := mul_le_mul ih.1 h1 (by decide) (by omega)
      nlinarith [mul_nonneg (mul_nonneg hd.le (h2.trans ih.2)) hy.le]
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 hy.le,
        mul_le_mul_of_nonneg_left h1 (h2.trans ih.2),ih.2]

theorem scalar_real (h : z.norm^2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re := by
  intro hx
  have hr : 17 ∣ z.norm := by
    rw [norm_def]; exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
  have hh := hr.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  rw [h] at hh
  exact (by decide : ¬ (17:ℤ) ∣ 1) hh


theorem diff_dvd (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
    (eq : 17 ∣ (z^i).re * (z^j).im - (z^i).im * (z^j).re) :
    17 ∣ (z^(j-i)).im := by
  have hn := norm_sq_pow hz i
  have fact : (z^i).re * (z^j).im - (z^i).im * (z^j).re =
      (z^i).norm * (z^(j-i)).im := by
    have e : z^j = z^i * z^(j-i) := by rw [← pow_add, Nat.add_sub_of_le le]
    conv => lhs; rw [e, im_mul, re_mul]
    rw [norm_def]; ring
  rw [fact] at eq
  have h := dvd_mul_of_dvd_right eq (z^i).norm
  rwa [← mul_assoc, ← sq, hn, one_mul] at h

theorem scalar_index (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z^k).im) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z^t).im := by
  classical
  have ex : ∃ j : ℕ, 0 < j ∧ 17 ∣ (z^j).im := ⟨_,hk,h⟩
  let t := Nat.find ex
  obtain ⟨ht,hi⟩ : 0 < t ∧ 17 ∣ (z^t).im := Nat.find_spec ex
  have small {l : ℕ} (hl : 0 < l) (hl' : l < t) : ¬17 ∣ (z^l).im :=
    fun hd => hl'.not_ge (Nat.find_min' ex ⟨hl,hd⟩)
  refine ⟨t,ht,?_,?_,hi⟩
  · by_contra! big
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let r : ℕ → ZMod 17 := fun j => ((z^j).re : ZMod 17) / ((z^j).im : ZMod 17)
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin 18 => r (i.val+1)) (by simp)
    have aux {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < t) (he : r a = r b) : False := by
      have hn {l : ℕ} (h1 : 0 < l) (h2 : l < t) : ((z^l).im : ZMod 17) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using small h1 h2
      have hq := (div_eq_div_iff (hn (l:=a) ha (by omega)) (hn (l:=b) (by omega) hb)).mp he
      apply small (l:=b-a) (by omega) (by omega)
      apply diff_dvd hz hab.le
      rw [show (17:ℤ) = (↑(17:ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [sub_eq_zero, mul_comm _ ((z^b).re : ZMod 17)]
      exact hq
    rcases lt_or_gt_of_ne ne with h | h
    · exact aux (a:=i.val+1) (b:=j.val+1) (by omega) (by omega) (by omega) eq
    · exact aux (a:=j.val+1) (b:=i.val+1) (by omega) (by omega) (by omega) eq.symm
  · have hl := Nat.mul_div_le k t
    have hi' : 17 ∣ (z^(t*(k/t))).im := by
      rw [pow_mul]; exact hi.trans (im_dvd _ _)
    have h' := diff_dvd hz hl (dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hi' _))
    rw [← Nat.mod_eq_sub_mul_div] at h'
    apply Nat.dvd_of_mod_eq_zero
    by_contra ne
    exact small (by omega) (Nat.mod_lt k ht) h'


theorem first_terms (hy : 17 ∣ z.im) (n : ℕ) :
    289 ∣ (z^(n+1)).re - z.re^(n+1) ∧
    289*z.im ∣ (z^(n+1)).im - ((n:ℤ)+1)*z.re^n*z.im := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    obtain ⟨w,hw⟩ := im_dvd z (n+1)
    obtain ⟨u,hu⟩ := hy
    rw [pow_succ z (n+1), re_mul, im_mul, pow_succ z.re (n+1), Nat.cast_succ]
    constructor
    · refine ⟨a*z.re+d*w*u^2,?_⟩
      rw [hw, hu]
      linear_combination z.re * ha
    · refine ⟨a+b*z.re,?_⟩
      rw [pow_succ z.re n]
      rw [pow_succ z.re n] at ha
      linear_combination z.im * ha + z.re * hb


theorem prime_step (hd : 0 < d) (hz : z.norm^2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
    (div : 17 ∣ z.im) {p s : ℕ} (hp : p.Prime) (eq : (z^p).im = 17^s) : False := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have bound : 1 < z.re := by
    have hl := Int.le_of_dvd hy div
    have hg : 17*17 ≤ d*z.im*z.im := by
      have hm := mul_le_mul_of_nonneg_right (show 1 ≤ d from hd) hy.le
      nlinarith [mul_le_mul_of_nonneg_right hm hy.le]
    rw [norm_def] at hz
    by_contra! h
    have hq : z.re * z.re - d * z.im * z.im ≤ -2 := by nlinarith
    nlinarith only [hz,hq]
  have more : (p:ℤ)*z.im < (z^p).im := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hm' : 0 < m := by have := hp.two_le; omega
    obtain ⟨u,v⟩ := growth hd hx hy m
    rw [hm,pow_succ,im_mul,Nat.cast_succ]
    have hpos : 0 < (m:ℤ)*z.im := by positivity
    nlinarith [mul_le_mul_of_nonneg_right u hy.le,
      mul_lt_mul_of_pos_left bound (hpos.trans_le v)]
  obtain ⟨b,hb⟩ := im_dvd z p
  have hbig : (p:ℤ) < b := by
    rw [hb, mul_comm z.im] at more
    exact lt_of_mul_lt_mul_right more hy.le
  have hbpos : 0 < b := by omega
  obtain ⟨k,hk,ek⟩ := (Nat.dvd_prime_pow (p:=17) (m:=s) (i:=b.toNat) (by decide)).mp (by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hbpos.le]
    push_cast
    exact ⟨z.im, by rw [← eq,hb,mul_comm]⟩)
  have eb : b = 17^k := by
    exact_mod_cast (Int.toNat_of_nonneg hbpos.le).symm.trans (congrArg Nat.cast ek)
  have hkpos : 0 < k := by
    have := hp.two_le
    by_contra! h
    rw [show k = 0 by omega,pow_zero] at eb
    omega
  have dd : 289 ∣ b - (p:ℤ)*z.re^(p-1) := by
    have e := (first_terms div (p-1)).2
    rw [Nat.sub_add_cancel hp.one_le, hb, Nat.cast_sub hp.one_le, Nat.cast_one,
      sub_add_cancel, mul_comm (289:ℤ), mul_comm _ z.im, ← mul_sub] at e
    exact (Int.mul_dvd_mul_iff_left hy.ne').mp e
  have db : 17 ∣ b := eb.symm ▸ dvd_pow_self _ hkpos.ne'
  have pd : 17 ∣ (p:ℤ)*z.re^(p-1) :=
    (dvd_sub_right db).mp ((by decide : (17:ℤ) ∣ 289).trans dd)
  have h17 := (pr.dvd_or_dvd pd).resolve_right
    (fun h => scalar_real hz div (pr.dvd_of_dvd_pow h))
  have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp
    (by exact_mod_cast h17)
  subst p
  have hk2 : 2 ≤ k := by
    by_contra! h
    rw [show k = 1 by omega,pow_one] at eb
    omega
  have db' : 289 ∣ b := by rw [eb]; exact pow_dvd_pow (17:ℤ) hk2
  have df := (dvd_sub_right db').mp dd
  norm_num at df
  exact scalar_real hz div (pr.dvd_of_dvd_pow ((Int.mul_dvd_mul_iff_left
    (by decide : (17:ℤ) ≠ 0)).mp (show 17*17 ∣ 17*z.re^16 from df)))


theorem index_bound (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z^k).im = 17^s) : k ≤ 18 := by
  obtain ⟨t, ht, ht', ⟨m,hm⟩, div⟩ := scalar_index hz hk (by
    rw [eq]; exact dvd_pow_self _ hs.ne')
  by_contra! big
  have hm1 : m ≠ 1 := by rintro rfl; simp at hm; omega
  obtain ⟨p,hp,⟨l,hl⟩⟩ := Nat.exists_prime_and_dvd hm1
  have he : k = t*l*p := by rw [hm,hl]; ring
  have htl : 0 < t*l := Nat.pos_of_mul_pos_right (he ▸ hk)
  obtain ⟨a,b⟩ := growth hd hx hy (t*l)
  apply prime_step hd (norm_sq_pow hz (t*l)) (by omega)
    (lt_of_lt_of_le (by positivity) b) _ hp (s:=s)
  · rwa [← pow_mul, ← he]
  · rw [pow_mul]; exact div.trans (im_dvd _ _)


open Pell

theorem coe_power (g : Solution₁ d) (n : ℕ) :
    ((g^n : Solution₁ d) : ℤ√d) = (g : ℤ√d)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]; rfl

theorem generator (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
    ∃ (g : Solution₁ d) (w : ℤ√d) (k : ℕ), IsFundamental g ∧
      w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w^2 = g ∧ w^k = z := by
  let q : Solution₁ d := ⟨z^2,norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,norm_mul,hz]; decide)⟩
  have hqx : 1 < q.x := by
    change 1 < (z^2).re
    rw [sq,re_mul]
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ z.im from hy) (show 0 ≤ d by omega)
    nlinarith [mul_le_mul_of_nonneg_right hm hy.le]
  have hqy : 0 < q.y := by
    change 0 < (z^2).im
    rw [sq,im_mul]
    positivity
  obtain ⟨g,hg⟩ := IsFundamental.exists_of_not_isSquare (by omega : 0 < d)
    (Solution₁.d_nonsquare_of_one_lt_x hqx)
  obtain ⟨k,he⟩ := hg.eq_pow_of_nonneg (a:=q) (by omega) hqy.le
  let m := k/2
  let v := g^m
  let w := z * (↑(v⁻¹) : ℤ√d)
  have hw : w.norm = -1 := by
    unfold w
    rw [norm_mul,
      norm_eq_one_iff_mem_unitary.mpr (v⁻¹).property, hz, mul_one]
  have hv : w * (v : ℤ√d) = z := by
    unfold w
    rw [mul_assoc, show (↑(v⁻¹) : ℤ√d) * ↑v = 1 from
      congrArg (fun u : Solution₁ d => (u : ℤ√d)) (inv_mul_cancel v), mul_one]
  have hsq : w^2 = ((g^(k%2) : Solution₁ d) : ℤ√d) := by
    change (z * (↑(v⁻¹) : ℤ√d))^2 = _
    rw [mul_pow, show z^2 = (↑(g^k) : ℤ√d) from
      congrArg (fun u : Solution₁ d => (u : ℤ√d)) he, ← coe_power]
    have e : g^k * (v⁻¹)^2 = g^(k%2) := by
      rw [show g^k = g^(k%2) * v^2 by
        unfold v m; rw [← pow_mul, ← pow_add]; congr 1; omega, mul_assoc, ← mul_pow, mul_inv_cancel,
        one_pow, mul_one]
    exact congrArg (fun u : Solution₁ d => (u : ℤ√d)) e
  have odd : k%2 = 1 := by
    by_contra hn
    rw [show k%2 = 0 by omega,pow_zero] at hsq
    have he' : (w^2).re = 1 := by rw [hsq]; rfl
    rw [sq,re_mul] at he'
    rw [norm_def] at hw
    have hwi : d * w.im^2 = 1 := by nlinarith
    have hdiv : d ∣ 1 := ⟨_,hwi.symm⟩
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) hdiv
    omega
  rw [odd,pow_one] at hsq
  have pos : 0 < w.re * w.im := by
    have h : 0 < (w^2).im := hsq.symm ▸ (show 0 < (g:ℤ√d).im from hg.2.1)
    rw [sq,im_mul] at h
    nlinarith
  have hwpos : 0 < w.re ∧ 0 < w.im := by
    rcases mul_pos_iff.mp pos with h | ⟨a,b⟩
    · exact h
    have h : 0 < (w*(v:ℤ√d)).im := by rwa [hv]
    have vx : 0 < (v:ℤ√d).re := Solution₁.x_pow_pos hg.x_pos m
    have vy : 0 ≤ (v:ℤ√d).im := by
      change 0 ≤ ((g^m : Solution₁ d) : ℤ√d).im
      rw [coe_power]
      exact le_trans (by exact mul_nonneg (Int.natCast_nonneg _) hg.2.1.le)
        (growth hg.d_pos (z:=(g:ℤ√d)) hg.x_pos hg.2.1 m).2
    rw [im_mul] at h
    exact False.elim (h.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg a.le vy)
      (mul_nonpos_of_nonpos_of_nonneg b.le vx.le)))
  refine ⟨g,w,k,hg,hw,hwpos.1,hwpos.2,by omega,hsq,?_⟩
  rw [show k = 1 + 2*m by unfold m; omega, pow_add, pow_one, pow_mul, hsq, ← coe_power]
  exact hv


structure Reduced (d a : ℤ) where
  p : ℤ
  q : ℤ
  lo : 0 ≤ p
  hi : p ≤ a
  lower : a-p < q
  upper : q ≤ a+p
  factor : q ∣ d-p^2

namespace Reduced
variable {a : ℤ}

theorem pos (s : Reduced d a) : 0 < s.q := by
  have := s.hi
  have := s.lower
  omega

def start (ha : 0 < a) (d : ℤ) : Reduced d a :=
  ⟨a,1,ha.le,le_rfl,by omega,by omega,one_dvd _⟩

def digit (s : Reduced d a) := (a+s.p)/s.q
def nxt (s : Reduced d a) := a-(a+s.p)%s.q

theorem digit_bounds (s : Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2*a := by
  have h := s.pos
  have u := s.upper
  have v := s.hi
  have l : 1 ≤ s.digit := by
    unfold digit
    exact (Int.le_ediv_iff_mul_le h).mpr (by omega)
  have e := Int.emod_add_mul_ediv (a+s.p) s.q
  change (a+s.p)%s.q + s.q*s.digit = a+s.p at e
  have w := Int.emod_nonneg (a+s.p) h.ne'
  exact ⟨l,by nlinarith⟩

theorem nxt_eq (s : Reduced d a) : s.nxt = s.q*s.digit-s.p := by
  unfold nxt digit
  linarith [Int.emod_add_mul_ediv (a+s.p) s.q]

theorem nxt_bounds (s : Reduced d a) :
    0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a-s.nxt < s.q ∧ s.q ≤ a+s.nxt := by
  have h := s.pos
  have v := s.hi
  have w := Int.emod_nonneg (a+s.p) h.ne'
  have r := Int.emod_lt_of_pos (a+s.p) h
  have g : s.q ≤ s.nxt+s.p := by
    rw [nxt_eq]; nlinarith [s.digit_bounds.1]
  unfold nxt at *
  omega

theorem nxt_dvd (s : Reduced d a) : s.q ∣ d-s.nxt^2 := by
  obtain ⟨x,hx⟩ := s.factor
  refine ⟨x+2*s.digit*s.p-s.q*s.digit^2,?_⟩
  rw [nxt_eq]
  linear_combination hx

def den (s : Reduced d a) := (d-s.nxt^2)/s.q

theorem den_eq (s : Reduced d a) : s.den*s.q = d-s.nxt^2 :=
  Int.ediv_mul_cancel s.nxt_dvd

theorem den_bounds (s : Reduced d a) (hl : a^2 < d) (hu : d < (a+1)^2) :
    a-s.nxt < s.den ∧ s.den ≤ a+s.nxt := by
  obtain ⟨p,h,l,u⟩ := s.nxt_bounds
  have e := s.den_eq
  constructor
  · apply lt_of_mul_lt_mul_right _ s.pos.le
    nlinarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)]
  · suffices s.den < a+s.nxt+1 by omega
    apply lt_of_mul_lt_mul_right _ s.pos.le
    have b : a+1-s.nxt ≤ s.q := by omega
    nlinarith [mul_le_mul_of_nonneg_left b (by omega : 0 ≤ a+s.nxt+1)]

def step (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) : Reduced d a :=
  ⟨s.nxt,s.den,s.nxt_bounds.1,s.nxt_bounds.2.1,(s.den_bounds hl hu).1,
    (s.den_bounds hl hu).2,⟨_,s.den_eq.symm⟩⟩


theorem unique {s t : Reduced d a} (p : s.p = t.p) (q : s.q = t.q) : s=t := by
  cases s; cases t; simp_all

theorem digit_unique {s t : Reduced d a} (e : s.nxt = t.nxt) (f : s.q = t.q) :
    s.digit ≤ t.digit := by
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left (show t.digit+1 ≤ s.digit by omega) s.pos.le
  rw [nxt_eq,nxt_eq,f] at e
  rw [f,mul_add,mul_one] at hm
  have := t.lower
  have := s.hi
  omega

theorem step_inj (hl : a^2 < d) (hu : d < (a+1)^2) :
    Function.Injective (step hl hu) := by
  intro s t e
  have eq : s.nxt = t.nxt := congrArg p e
  have ed : s.den = t.den := congrArg q e
  have eq' : s.q = t.q := by
    have h : 0 < s.den := (step hl hu s).pos
    apply mul_left_cancel₀ h.ne'
    rw [s.den_eq, ed, t.den_eq, eq]
  have dd := le_antisymm (digit_unique eq eq') (digit_unique eq.symm eq'.symm)
  rw [nxt_eq,nxt_eq,eq',dd] at eq
  exact unique (by omega) eq'

def code (s : Reduced d a) : Fin (a.toNat+1) × Fin (2*a.toNat) :=
  (⟨s.p.toNat,by have := s.hi; have := s.lo; omega⟩,
   ⟨(s.q-1).toNat,by have := s.upper; have := s.hi; have := s.pos; omega⟩)

theorem code_inj : Function.Injective (code (d:=d) (a:=a)) := by
  intro s t e
  have e₁ : s.p.toNat = t.p.toNat := congrArg (fun v => v.1.val) e
  have e₂ : (s.q-1).toNat = (t.q-1).toNat := congrArg (fun v => v.2.val) e
  have := s.lo; have := t.lo; have := s.pos; have := t.pos
  exact unique (by omega) (by omega)

theorem returns (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (a.toNat+1)*(2*a.toNat) ∧ (step hl hu)^[n] s = s := by
  let N := (a.toNat+1)*(2*a.toNat)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N+1) => code ((step hl hu)^[i.val] s)) (by simp [N])
  have aux {u v : ℕ} (hlt : u < v) (hle : v ≤ N)
      (he : code ((step hl hu)^[u] s) = code ((step hl hu)^[v] s)) :
      ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (step hl hu)^[n] s = s := by
    refine ⟨v-u,by omega,by omega,?_⟩
    apply (step_inj hl hu).iterate u
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
    exact code_inj he.symm
  rcases lt_or_gt_of_ne ne with h | h
  · exact aux (u:=i.val) (v:=j.val) h (by omega) eq
  · exact aux (u:=j.val) (v:=i.val) h (by omega) eq.symm


def size (a : ℤ) (w : ℤ√d) := w.re + (a+1)*w.im

structure Rep (s : Reduced d a) (w : ℤ√d) : Prop where
  re : 0 < w.re
  im : 0 ≤ w.im
  norm : w.norm^2 = s.q^2
  left : s.q ∣ w.re - s.p*w.im
  right : s.q ∣ d*w.im - s.p*w.re

theorem advance (hl : a^2 < d) (hu : d < (a+1)^2) {s : Reduced d a} {w : ℤ√d}
    (h : Rep s w) :
    ∃ v, Rep (step hl hu s) v ∧ 0 < v.im ∧ s.q * size a v ≤ (2*a+1)*size a w := by
  obtain ⟨x,ex⟩ := h.right
  obtain ⟨y,ey⟩ := h.left
  let v : ℤ√d := ⟨x+s.digit*w.re,y+s.digit*w.im⟩
  have r : s.q*v.re = s.nxt*w.re + d*w.im := by
    change s.q*(x+s.digit*w.re) = _
    rw [nxt_eq]; linear_combination -ex
  have i : s.q*v.im = w.re+s.nxt*w.im := by
    change s.q*(y+s.digit*w.im) = _
    rw [nxt_eq]; linear_combination -ey
  have hd : 0 < d := by nlinarith
  have np : 0 < s.nxt := by obtain ⟨l,u⟩ := s.den_bounds hl hu; omega
  have nr := h.re
  have ni := h.im
  have q := s.pos
  have vr : 0 < v.re := pos_of_mul_pos_right (by rw [r]; positivity : 0 < s.q*v.re) q.le
  have vi : 0 < v.im := pos_of_mul_pos_right (by rw [i]; positivity : 0 < s.q*v.im) q.le
  have vn : v.norm^2 = s.den^2 := by
    have e : s.q^2 * v.norm = (d-s.nxt^2)*(-w.norm) := by
      simp only [norm_def]
      linear_combination (s.q*v.re + s.nxt*w.re + d*w.im) * r
        - d * (s.q*v.im + w.re+s.nxt*w.im) * i
    have b := congrArg (fun t : ℤ => t^2) e
    simp only [mul_pow,neg_sq,h.norm,← s.den_eq] at b
    apply mul_left_cancel₀ (show (s.q^2)^2 ≠ 0 by positivity)
    linear_combination b
  refine ⟨v,⟨vr,vi.le,vn,⟨w.im,?_⟩,⟨w.re,?_⟩⟩,vi,?_⟩
  · change v.re - s.nxt*v.im = s.den*w.im
    apply mul_left_cancel₀ q.ne'
    linear_combination r - s.nxt * i - w.im * s.den_eq
  · change d*v.im - s.nxt*v.re = s.den*w.re
    apply mul_left_cancel₀ q.ne'
    linear_combination d*i - s.nxt*r - w.re*s.den_eq
  · have ha := s.nxt_bounds.2.1
    have ap : 0 < a := by omega
    unfold size
    calc
      _ = (s.nxt+a+1)*w.re + (d+s.nxt*(a+1))*w.im := by
        linear_combination r + (a+1)*i
      _ ≤ _ := by
        rw [mul_add (2*a+1)]
        apply add_le_add (mul_le_mul_of_nonneg_right (by omega) nr.le)
        rw [← mul_assoc (2*a+1)]
        apply mul_le_mul_of_nonneg_right _ ni
        nlinarith [mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a+1)]


theorem orbit (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) (n : ℕ) :
    ∃ w, Rep ((step hl hu)^[n] (start ha d)) w ∧
      (0 < n → 0 < w.im) ∧ size a w ≤ (2*a+1)^n := by
  induction n with
  | zero =>
    refine ⟨1,?_,by simp,by simp [size]⟩
    rw [Function.iterate_zero_apply]
    constructor <;> simp [start]
  | succ n ih =>
    obtain ⟨w,h,_,b⟩ := ih
    obtain ⟨v,hv,pv,sv⟩ := advance hl hu h
    have vl : 0 ≤ size a v := by unfold size; have := hv.re; positivity
    have sv := (le_mul_of_one_le_left vl (show 1 ≤ _ from pos _)).trans sv
    rw [Function.iterate_succ_apply',pow_succ']
    exact ⟨v,hv,fun _ => pv,sv.trans (mul_le_mul_of_nonneg_left b (by omega))⟩

theorem fund_bound (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2)
    {g : Solution₁ d} (hg : IsFundamental g) :
    g.x ≤ ((2*a+1)^((a.toNat+1)*(2*a.toNat)))^2 := by
  obtain ⟨n,pn,sn,e⟩ := returns hl hu (start ha d)
  obtain ⟨w,hw,hi,sz⟩ := orbit ha hl hu n
  rw [e] at hw
  have hx := hw.re
  have hy := hi pn
  have hd := hg.d_pos
  have nw : w.norm^2 = 1 := by simpa [start] using hw.norm
  let u : Solution₁ d := ⟨w^2, norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,norm_mul,← sq,nw])⟩
  have ux : u.x = w.re*w.re + d*w.im*w.im := by
    change (w^2).re = _; rw [sq,re_mul]
  have hux : 1 < u.x := by
    rw [ux]
    have h : 0 < d*w.im*w.im := by positivity
    nlinarith
  apply (hg.x_le_x hux).trans
  calc
    u.x ≤ size a w ^ 2 := by
      rw [ux]; unfold size
      nlinarith [mul_le_mul_of_nonneg_right hu.le (sq_nonneg w.im),
        show 0 < (a+1)*w.re*w.im by positivity]
    _ ≤ _ := pow_le_pow_left₀ (by unfold size; positivity)
      (sz.trans (pow_le_pow_right₀ (by omega) sn)) _

end Reduced


def lucas (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let t := lucas a n; (t.2,(2*a*t.2+t.1)%289)

theorem lucas_eq (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ}
    (ha : z.re ≡ a [ZMOD 289]) (n : ℕ) :
    (z^n).im ≡ (lucas a n).1 [ZMOD 289] ∧
    (z^(n+1)).im ≡ (lucas a n).2 [ZMOD 289] := by
  induction n with
  | zero => simp [hy,lucas]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have recur : (z^(n+1+1)).im = 2*z.re*(z^(n+1)).im + (z^n).im := by
      rw [pow_succ z (n+1),pow_succ z n,im_mul,re_mul,im_mul]
      rw [norm_def] at hz
      linear_combination -(z^n).im * hz
    rw [recur,lucas]
    push_cast
    exact ((((ha.mul_left 2).mul ih.2).add ih.1)).trans (Int.mod_modEq _ _).symm

theorem tiny_rank : ∀ p : Fin 19, p.val.Prime → 2 < p.val → p.val ≠ 3 →
    ∀ a : Fin 289, (lucas a.val p.val).1 ≠ 0 := by decide +kernel

theorem lucas_small (a n : ℕ) : (lucas a n).1 < 289 ∧ (lucas a n).2 < 289 := by
  induction n with
  | zero => simp [lucas]
  | succ n ih => exact ⟨ih.2,Nat.mod_lt _ (by decide)⟩

theorem rank_three_dvd {p s : ℕ} (hp : p.Prime) (le : p ≤ 18)
    (hz : z.norm = -1) (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : (17:ℤ)^s ∣ (z^p).im) : p=3 := by
  let a : Fin 289 := ⟨(z.re%289).toNat,by omega⟩
  have ha : z.re ≡ a.val [ZMOD 289] := by
    change z.re ≡ (↑(z.re%289).toNat:ℤ) [ZMOD 289]
    rw [Int.toNat_of_nonneg (by omega)]
    exact (Int.mod_modEq _ _).symm
  have r := (lucas_eq hz hy ha p).1
  rw [Int.modEq_iff_dvd] at r
  have d1 : 289 ∣ (17:ℤ)^s := pow_dvd_pow (17:ℤ) hs
  have d2 := (dvd_sub_left (d1.trans e)).mp r
  have b := (lucas_small a.val p).1
  by_contra ne
  exact tiny_rank ⟨p,by omega⟩ hp h2 ne a (show (lucas a.val p).1 = 0 by omega)


theorem rank_three {p s : ℕ} (hp : p.Prime) (le : p ≤ 18)
    (hz : z.norm = -1) (hy : z.im = 1) (hs : 2 ≤ s) (e : (z^p).im = 17^s) : p=3 := by
  have h2 : 2 < p := by
    by_contra! h
    rw [show p = 2 by have := hp.two_le; omega,sq,im_mul] at e
    have odd : Odd ((17:ℤ)^s) := (by decide : Odd (17:ℤ)).pow
    obtain ⟨k,hk⟩ := odd
    rw [hy] at e
    omega
  exact rank_three_dvd hp le hz hy hs h2 (dvd_of_eq e.symm)

theorem not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
    ((⟨4,1⟩ : ℤ√17)^k).im ≠ 17^s := by
  have h : ∀ n : Fin 19, 0 < n.val →
      ((⟨4,1⟩ : ℤ√17)^n.val).im ≠ 17 ∧ ¬289 ∣ ((⟨4,1⟩ : ℤ√17)^n.val).im := by
    decide +kernel
  obtain ⟨a,b⟩ := h ⟨k,by omega⟩ hk
  intro he
  rcases eq_or_lt_of_le (show 1 ≤ s from hs) with rfl | h2
  · exact a he
  · exact b (he.symm ▸ (show (289:ℤ) ∣ 17^s from pow_dvd_pow (17:ℤ) h2))

theorem no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re)
    {s : ℕ} (hs : 0 < s) (hi : z.im = 17^s) : False := by
  obtain ⟨g,w,k,hg,hw,u,v,hk,hsq,e⟩ := generator (by decide) hz hx
    (by rw [hi]; positivity)
  subst z
  have le := index_bound (by decide) hw u v hk hs hi
  have b : (w^2).re ≤ 33 := by
    rw [hsq]
    exact hg.x_le_x (a:=Solution₁.mk 33 8 (by decide)) (by decide)
  rw [sq,re_mul] at b
  rw [norm_def] at hw
  have w1 : w.im = 1 := by nlinarith
  have w4 : w.re = 4 := by rw [w1] at hw; nlinarith
  have we : w = ⟨4,1⟩ := Zsqrtd.ext w4 w1
  rw [we] at hi
  exact not17 k hk le s hs hi

theorem not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = 17^s) : False := by
  have odd : s%2 = 1 := by
    by_contra h
    let y := (17:ℤ)^(s/2)
    have hy : 0 < y := by unfold y; positivity
    have e : x^2+1 = y^2 := by
      rw [eq]; unfold y; rw [← pow_mul]; congr 1; omega
    have hlt : x < y := by nlinarith
    nlinarith
  apply no17pell (⟨x,17^(s/2)⟩ : ℤ√17) _ hx (show 0 < s/2 by omega) rfl
  simp only [norm_def, ← sq, mul_assoc, ← pow_mul]
  rw [← pow_succ', show s/2*2+1 = s by omega]
  linarith


theorem exact_index (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z^k).im = 17^s) : k = 1 := by
  by_contra ne
  have bd := index_bound hd hz hx hy hk (by omega) eq
  obtain ⟨p,hp,⟨m,hm⟩⟩ := Nat.exists_prime_and_dvd ne
  have pm : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hk)
  have pl : p ≤ 18 := le_trans (Nat.le_of_dvd hk ⟨m,hm⟩) bd
  let w := z^m
  have hwp : w^p = z^k := by unfold w; rw [← pow_mul, mul_comm, ← hm]
  have ep : (w^p).im = 17^s := by rwa [hwp]
  obtain ⟨r,i⟩ := growth hd hx hy m
  have wx : 0 < w.re := lt_of_lt_of_le (by decide) r
  have wy : 0 < w.im := lt_of_lt_of_le (by positivity) i
  have wn : w.norm^2 = 1 := norm_sq_pow hz m
  have wi : w.im = 1 := by
    have div : w.im.toNat ∣ 17^s := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg wy.le]
      push_cast
      rw [← ep]; exact im_dvd w p
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp div
    cases j with
    | zero => simp at hj; omega
    | succ j =>
      have div' : 17 ∣ w.im := by
        have : 17 ∣ w.im.toNat := hj.symm ▸ dvd_pow_self _ (by omega)
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg wy.le] at this
        exact this
      exact False.elim (prime_step hd wn wx wy div' hp ep)
  have me : m = 1 := by
    change (m:ℤ)*z.im ≤ w.im at i
    nlinarith
  have wh : w.norm = -1 := by simpa [w,me] using hz
  have pe := rank_three hp pl wh wi hs ep
  rw [pe, pow_succ w 2, sq, im_mul, re_mul, im_mul, wi] at ep
  rw [norm_def,wi] at wh
  apply not17power (x:=2*w.re) (by positivity) hs
  linear_combination ep + wh

theorem fundamental (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
    {s : ℕ} (hs : 2 ≤ s) (hy : z.im = 17^s) :
    ∃ g : Solution₁ d, IsFundamental g ∧ (g : ℤ√d) = z^2 := by
  obtain ⟨g,w,k,hg,hw,u,v,hk,hsq,e⟩ := generator hd hz hx
    (by rw [hy]; positivity)
  have ke := exact_index (by omega) hw u v hk hs (by rwa [e])
  rw [ke,pow_one] at e
  exact ⟨g,hg,hsq.symm.trans (congrArg (·^2) e)⟩


theorem pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = D * (17^s)^2) :
    17^s ≤ (2*D.sqrt+1)^((D.sqrt+1)*(2*D.sqrt)) := by
  let z : ℤ√(D:ℤ) := ⟨x,17^s⟩
  have hx' : 0 < z.re := Int.natCast_pos.mpr hx
  have he : (x:ℤ)^2+1 = (D:ℤ)*((17:ℤ)^s)^2 := by exact_mod_cast eq
  have hz : z.norm = -1 := by
    simp only [z,norm_def]; nlinarith
  have hd : 1 < (D:ℤ) := by
    by_contra! h
    have hn : D ≤ 1 := by omega
    interval_cases D
    · simp at eq
    · rw [Nat.cast_one, one_mul, ← pow_mul] at he
      exact not17power (by positivity) (by omega) he
  obtain ⟨g,hg,eg⟩ := fundamental hd hz hx' hs rfl
  let a : ℤ := D.sqrt
  have h₁ : a^2 < (D:ℤ) := by
    have h : a*a ≤ (D:ℤ) := by unfold a; exact_mod_cast Nat.sqrt_le D
    rw [sq]
    exact lt_of_le_of_ne h (fun e => hg.d_nonsquare ⟨a,e.symm⟩)
  have h₂ : (D:ℤ) < (a+1)^2 := by
    unfold a; rw [sq]; exact_mod_cast Nat.lt_succ_sqrt D
  have ha : 0 < a := by
    have an : 0 ≤ a := by unfold a; positivity
    by_contra! h
    rw [show a=0 by omega] at h₂
    norm_num at h₂; omega
  have lo : ((17:ℤ)^s)^2 ≤ g.x := by
    change _ ≤ (g:ℤ√(D:ℤ)).re
    rw [eg,sq z,re_mul]
    simp only [z]
    nlinarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg ((17:ℤ)^s))]
  have b := lo.trans (Reduced.fund_bound ha h₁ h₂ hg)
  have r := le_of_sq_le_sq b (by positivity)
  simp only [a, Int.toNat_natCast] at r
  exact_mod_cast r


theorem cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n)
    (eq : x^2+1 = 17^n * M) :
    let t := (17^(n%2)*M).sqrt
    n/2 < (Nat.log 17 (2*t+1)+1)*((t+1)*(2*t)) := by
  let D := 17^(n%2)*M
  let t := D.sqrt
  let e := (t+1)*(2*t)
  have h : 17^(n/2) ≤ (2*t+1)^e := by
    apply pell_bound hx (by omega)
    rw [eq]; unfold D
    rw [← pow_mul,mul_right_comm,← pow_add,show n%2+n/2*2=n by omega]
  have he : 0 < e := by
    by_contra! hn'
    rw [show e = 0 by omega,pow_zero] at h
    exact h.not_gt (one_lt_pow₀ (by decide) (by omega))
  have b := h.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self
    (by decide : 1 < 17) (2*t+1)) he.ne')
  rw [← pow_mul] at b
  exact lt_of_not_ge (fun hle => b.not_ge (Nat.pow_le_pow_right (by decide) hle))

theorem numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n)
    (eq : x^2+1 = 17^n * M) : 6500000 < 17^(n%2)*M := by
  have h := cofactor_bound hx (by omega) eq
  by_contra! hle
  let t := (17^(n%2)*M).sqrt
  have ht : t ≤ 2549 := (Nat.sqrt_le_sqrt hle).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  have l : Nat.log 17 (2*t+1) ≤ 3 :=
    (Nat.log_mono_right (show 2*t+1 ≤ 5100 by omega)).trans (by decide)
  have k : n/2 < (3+1)*((2549+1)*(2*2549)) :=
    h.trans_le (Nat.mul_le_mul (Nat.add_le_add_right l _)
      (Nat.mul_le_mul (Nat.add_le_add_right ht _) (Nat.mul_le_mul_left _ ht)))
  omega

end OMA.A274721.PellAux


namespace OMA.A274721.Weight
open Classical
open PellAux PellAux.Reduced Finset
variable {d a : ℤ}

noncomputable def base (d q : ℤ) : ℤ :=
  if h : ∃ p : ℤ, q ∣ d-p^2 then h.choose else 0

theorem split_mod (s : Reduced d a) :
    ∃ e f : ℕ, e*f = s.q.toNat ∧ (e:ℤ) ∣ s.p-base d s.q ∧ (f:ℤ) ∣ s.p+base d s.q := by
  have ex : ∃ p : ℤ, s.q ∣ d-p^2 := ⟨s.p,s.factor⟩
  have h : s.q ∣ d-(base d s.q)^2 := by
    rw [base,dif_pos ex]; exact ex.choose_spec
  have m : s.q ∣ (s.p-base d s.q)*(s.p+base d s.q) := by
    rw [show (s.p-base d s.q)*(s.p+base d s.q) = (d-(base d s.q)^2)-(d-s.p^2) by ring]
    exact dvd_sub h s.factor
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,show s.q.natAbs = s.q.toNat by have := s.pos; omega,
    Nat.dvd_mul] at m
  obtain ⟨e,f,x,y,k⟩ := m
  exact ⟨e,f,k,Int.natCast_dvd.mpr x,Int.natCast_dvd.mpr y⟩

abbrev Triple := ℕ × ℕ × ℕ
def mass (c : Triple) : ℕ := c.1 * c.2.1 * c.2.2

structure Encodes (s : Reduced d a) (c : Triple) (f r : ℕ) : Prop where
  gpos : 0 < c.1
  ipos : 0 < c.2.1
  kpos : 0 < c.2.2
  eq : c.1*c.2.1*f = s.q.toNat
  gcd : Nat.gcd (c.1*c.2.1) f = c.1
  left : (↑(c.1*c.2.1) : ℤ) ∣ s.p-base d s.q
  right : (f:ℤ) ∣ s.p+base d s.q
  rem : r = (a-s.p).toNat / Nat.lcm (c.1*c.2.1) f
  low : r < c.1
  last : f = c.2.2+r

theorem enc (s : Reduced d a) : ∃ c : Triple, ∃ f r, Encodes s c f r := by
  obtain ⟨e,f,eq,u,v⟩ := split_mod s
  have hq := s.pos
  have hi := s.hi
  have hl := s.lower
  have hp : 0 < e*f := by omega
  have ep := Nat.pos_of_mul_pos_right hp
  have fp := Nat.pos_of_mul_pos_left hp
  let g := Nat.gcd e f
  have gl : 0 < g := Nat.gcd_pos_of_pos_left f ep
  obtain ⟨i,ei⟩ : g ∣ e := Nat.gcd_dvd_left _ _
  have ip := Nat.pos_of_mul_pos_left (show 0 < g*i by omega)
  let r := (a-s.p).toNat / Nat.lcm e f
  have rl : r < g := by
    apply (Nat.div_lt_iff_lt_mul (Nat.lcm_pos ep fp)).mpr
    unfold g; rw [Nat.gcd_mul_lcm,eq]; omega
  have gf := Nat.le_of_dvd fp (show g ∣ f from Nat.gcd_dvd_right _ _)
  refine ⟨(g,i,f-r),f,r,gl,ip,by dsimp;omega,?_,?_,?_,v,?_,rl,by dsimp;omega⟩
  · simpa only [← ei] using eq
  · dsimp; rw [← ei]
  · simpa only [← ei] using u
  · dsimp; rw [← ei]


theorem same {s t : Reduced d a} {c : Triple} {f u r v : ℕ}
    (h : Encodes s c f r) (j : Encodes t c u v) : s=t := by
  have hf : c.1 ∣ f := h.gcd ▸ Nat.gcd_dvd_right _ _
  have hu : c.1 ∣ u := j.gcd ▸ Nat.gcd_dvd_right _ _
  have er : r = v := by
    have lr := h.low
    have lv := j.low
    apply Nat.ModEq.eq_of_lt_of_lt _ lr lv
    apply Nat.ModEq.add_left_cancel' c.2.2
    rw [← h.last,← j.last]
    exact (Nat.mod_eq_zero_of_dvd hf).trans (Nat.mod_eq_zero_of_dvd hu).symm
  subst v
  have ef : f = u := h.last.trans j.last.symm
  subst u
  have eq : s.q = t.q := by
    have := h.eq.symm.trans j.eq
    have := s.pos
    have := t.pos
    omega
  apply Reduced.unique _ eq
  let e := c.1*c.2.1
  let l := Nat.lcm e f
  have dl : (e:ℤ) ∣ t.p-s.p := by
    have h' := h.left
    rw [eq] at h'
    simpa [e] using dvd_sub j.left h'
  have dr : (f:ℤ) ∣ t.p-s.p := by
    have h' := h.right
    rw [eq] at h'
    simpa using dvd_sub j.right h'
  have dd : (l:ℤ) ∣ t.p-s.p :=
    Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp dl) (Int.natCast_dvd.mp dr))
  have md : (a-s.p).toNat ≡ (a-t.p).toNat [MOD l] := by
    rw [Nat.modEq_iff_dvd]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr s.hi), Int.toNat_of_nonneg (sub_nonneg.mpr t.hi)]
    rw [show a - t.p - (a - s.p) = -(t.p-s.p) by ring]; exact dvd_neg.mpr dd
  have g : (a-s.p).toNat / l = (a-t.p).toNat / l := h.rem.symm.trans j.rem
  have u1 := Nat.div_add_mod (a-s.p).toNat l
  rw [g,show (a-s.p).toNat%l = (a-t.p).toNat%l from md,Nat.div_add_mod] at u1
  have := s.hi; have := t.hi
  omega

noncomputable def triple (s : Reduced d a) := (enc s).choose

theorem triple_inj : Function.Injective (triple (d:=d) (a:=a)) := by
  intro s t eq
  obtain ⟨_,_,h⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
  obtain ⟨_,_,j⟩ : ∃ f r, Encodes t (triple t) f r := (enc t).choose_spec
  rw [eq] at h
  exact same h j


def box (B : ℕ) := Icc 1 B ×ˢ (Icc 1 B ×ˢ Icc 1 B)

theorem in_box (s : Reduced d a) :
    triple s ∈ box (2*a.toNat+1) ∧ mass (triple s) ≤ s.q.toNat := by
  obtain ⟨f,r,h⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
  have bound : mass (triple s) ≤ s.q.toNat := by
    unfold mass
    rw [← h.eq]
    apply Nat.mul_le_mul_left
    exact h.last.symm ▸ Nat.le_add_right _ _
  refine ⟨?_,bound⟩
  have g := h.gpos
  have i := h.ipos
  have k := h.kpos
  have x : 1 ≤ (triple s).1 * (triple s).2.1 := by exact Nat.mul_pos g i
  have y : (triple s).1 * (triple s).2.1 ≤ mass (triple s) := Nat.le_mul_of_pos_right _ k
  have z : (triple s).2.2 ≤ mass (triple s) := Nat.le_mul_of_pos_left _ x
  have := Nat.le_mul_of_pos_left (triple s).2.1 g
  have := Nat.le_mul_of_pos_right (triple s).1 i
  have := s.upper; have := s.hi
  simp only [box,mem_product,mem_Icc]
  omega

open Real

noncomputable def cost (R : ℝ) (k : ℕ) := max 0 (log (R/k))

theorem log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*log (y/x) ≤ y-x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at h

theorem sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
    (∑ i ∈ Icc 1 n, cost R i) ≤ R ∧
    ((n:ℝ) ≤ R → (∑ i ∈ Icc 1 n, cost R i) ≤ n*log (R/n) + n) := by
  induction n with
  | zero => simp [hR.le]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hp : (0:ℝ) < n+1 := by positivity
    have hp' : (0:ℝ) < (↑(n+1:ℕ):ℝ) := by positivity
    rcases le_or_gt (↑(n+1:ℕ):ℝ) R with h | h
    · have he : cost R (n+1) = log (R/(↑(n+1:ℕ):ℝ)) :=
        max_eq_right (log_nonneg ((one_le_div hp').mpr h))
      rw [he]
      push_cast at *
      suffices (∑ i ∈ Icc 1 n, cost R i) + log (R/(n+1)) ≤
          (n+1)*log (R/(n+1)) + (n+1) by
        exact ⟨this.trans (by linarith [log_aux hp hR]),fun _ => this⟩
      by_cases hn : n=0
      · simp [hn]
      have hn' : 0 < (n:ℝ) := by positivity
      have b := ih.2 (by linarith)
      have l := log_aux hn' hp
      rw [log_div hR.ne' hn'.ne'] at b
      rw [log_div hp.ne' hn'.ne'] at l
      rw [log_div hR.ne' hp.ne']
      linarith
    · have he : cost R (n+1) = 0 := max_eq_left
        (log_nonpos (by positivity) ((div_le_one hp').mpr h.le))
      exact ⟨by rw [he,add_zero]; exact ih.1,fun h' => (h.not_ge h').elim⟩


noncomputable def fee (B : ℕ) (c : Triple) := cost B (mass c)

theorem fee_total (B : ℕ) (h : 0 < B) :
    ∑ c ∈ box B, fee B c ≤ B*(1+log B)^2 := by
  have b : 0 < (B:ℝ) := by positivity
  have harm : ∑ i ∈ Icc 1 B, (i:ℝ)⁻¹ ≤ 1+log B := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log B
  unfold box
  simp only [sum_product]
  calc
    _ ≤ ∑ i ∈ Icc 1 B, ∑ j ∈ Icc 1 B, (B:ℝ)*(i:ℝ)⁻¹*(j:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have ip : 0 < i := (mem_Icc.mp hi).1
      have jp : 0 < j := (mem_Icc.mp hj).1
      have ss := (sum_cost_aux (B/(i:ℝ)/j) (by positivity) B).1
      simpa only [fee,cost,mass,Nat.cast_mul,div_eq_mul_inv,
        mul_inv_rev, mul_assoc,mul_comm,mul_left_comm] using ss
    _ = (B:ℝ)*(∑ i ∈ Icc 1 B, (i:ℝ)⁻¹)^2 := by
      simp only [← Finset.mul_sum,← mul_assoc,sq]
      rw [← Finset.sum_mul,← Finset.mul_sum]
    _ ≤ _ := by gcongr

theorem step_cost (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2)
    {s : Reduced d a} {w : ℤ√d} (h : Rep s w) :
    ∃ v, Rep (step hl hu s) v ∧ 0 < v.im ∧
      log (size a v) ≤ log (size a w) + fee (2*a.toNat+1) (triple s) := by
  obtain ⟨v,hv,pv,bv⟩ := advance hl hu h
  refine ⟨v,hv,pv,?_⟩
  let B := 2*a.toNat+1
  let u := mass (triple s)
  have ui : 0 < u := by
    obtain ⟨_,_,e⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
    exact Nat.mul_pos (Nat.mul_pos e.gpos e.ipos) e.kpos
  have le : (u:ℤ) ≤ s.q := by
    have : u ≤ s.q.toNat := (in_box s).2
    have := s.pos; omega
  have pv' : 0 < size a v := by have := hv.re; unfold size; positivity
  have pw' : 0 < size a w := by have := h.re; have := h.im; unfold size; positivity
  have e : (B:ℤ) = 2*a+1 := by unfold B; omega
  have b : (u:ℤ)*size a v ≤ (B:ℤ)*size a w := by
    rw [e]; exact (mul_le_mul_of_nonneg_right le pv'.le).trans bv
  apply le_trans _ (add_le_add_right (le_max_right 0 (log ((B:ℝ)/u))) _)
  have ur : 0 < (u:ℝ) := by positivity
  have vr : 0 < (size a v:ℝ) := by exact_mod_cast pv'
  have wr : 0 < (size a w:ℝ) := by exact_mod_cast pw'
  rw [← log_mul wr.ne' (by unfold B; positivity)]
  apply log_le_log vr
  rw [← mul_div_assoc,le_div_iff₀ ur,mul_comm _ (u:ℝ),mul_comm _ (B:ℝ)]
  exact_mod_cast b


theorem first_period (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) :
    ∃ n : ℕ, 0 < n ∧ (step hl hu)^[n] s = s ∧
      Set.InjOn (fun i => triple ((step hl hu)^[i] s)) (↑(range n)) := by
  obtain ⟨n,pn,_,e⟩ := returns hl hu s
  have ex : ∃ m : ℕ, 0 < m ∧ (step hl hu)^[m] s = s := ⟨n,pn,e⟩
  refine ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,?_⟩
  have aux {i j : ℕ} (lt : i < j) (le : j < Nat.find ex)
      (eq : (step hl hu)^[i] s = (step hl hu)^[j] s) : False := by
    have r : (step hl hu)^[j-i] s = s := by
      apply (step_inj hl hu).iterate i
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le lt.le]
      exact eq.symm
    have := Nat.find_min' ex (m:=j-i) ⟨by omega,r⟩
    omega
  intro i hi j hj eq
  have l := triple_inj eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact aux h (mem_range.mp hj) l
  · exact aux h (mem_range.mp hi) l.symm

theorem orbit_cost (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) (n : ℕ) :
    ∃ w, Rep ((step hl hu)^[n] (start ha d)) w ∧
      (0 < n → 0 < w.im) ∧ log (size a w) ≤
        ∑ i ∈ range n, fee (2*a.toNat+1) (triple ((step hl hu)^[i] (start ha d))) := by
  induction n with
  | zero =>
    refine ⟨1,?_,by simp,by simp [size]⟩
    rw [Function.iterate_zero_apply]
    constructor <;> simp [start]
  | succ n ih =>
    obtain ⟨w,h,_,b⟩ := ih
    obtain ⟨v,hv,pv,sv⟩ := step_cost ha hl hu h
    rw [Function.iterate_succ_apply',sum_range_succ]
    exact ⟨v,hv,fun _ => pv,sv.trans (add_le_add_left b _)⟩

theorem short_unit (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) :
    let B := 2*a.toNat+1
    ∃ w : ℤ√d, 0 < w.re ∧ 0 < w.im ∧ w.norm^2=1 ∧ log (size a w) ≤ B*(1+log B)^2 := by
  let B := 2*a.toNat+1
  obtain ⟨n,pn,e,hi⟩ := first_period hl hu (start ha d)
  obtain ⟨w,hw,hy,l⟩ := orbit_cost ha hl hu n
  rw [e] at hw
  refine ⟨w,hw.re,hy pn,by simpa [start] using hw.norm,l.trans ?_⟩
  let f := fun i => triple ((step hl hu)^[i] (start ha d))
  have sub : (range n).image f ⊆ box B := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (in_box _).1
  apply le_trans _ (fee_total B (by unfold B; omega))
  rw [← sum_image (f:=fee B) (g:=f) hi]
  exact sum_le_sum_of_subset_of_nonneg sub (by intros; exact le_max_left _ _)


open Pell Zsqrtd

theorem height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = D * (17^s)^2) :
    let B := 2*D.sqrt+1
    (s:ℝ)*log 17 ≤ B*(1+log B)^2 := by
  let z : ℤ√(D:ℤ) := ⟨x,17^s⟩
  have hx' : 0 < z.re := Int.natCast_pos.mpr hx
  have he : (x:ℤ)^2+1 = (D:ℤ)*((17:ℤ)^s)^2 := by exact_mod_cast eq
  have hz : z.norm = -1 := by
    simp only [z,norm_def]; nlinarith
  have hd : 1 < (D:ℤ) := by
    by_contra! h
    have hn : D ≤ 1 := by omega
    interval_cases D
    · simp at eq
    · rw [Nat.cast_one,one_mul,← pow_mul] at he
      exact not17power (by positivity) (by omega) he
  obtain ⟨g,hg,eg⟩ := fundamental hd hz hx' hs rfl
  let a : ℤ := D.sqrt
  have h₁ : a^2 < (D:ℤ) := by
    have h : a*a ≤ (D:ℤ) := by unfold a; exact_mod_cast Nat.sqrt_le D
    rw [sq]
    exact lt_of_le_of_ne h (fun e => hg.d_nonsquare ⟨a,e.symm⟩)
  have h₂ : (D:ℤ) < (a+1)^2 := by
    unfold a; rw [sq]; exact_mod_cast Nat.lt_succ_sqrt D
  have ha : 0 < a := by
    have an : 0 ≤ a := by unfold a; positivity
    by_contra! h
    rw [show a=0 by omega] at h₂
    norm_num at h₂; omega
  have lo : ((17:ℤ)^s)^2 ≤ g.x := by
    change _ ≤ (g:ℤ√(D:ℤ)).re
    rw [eg,sq z,re_mul]
    simp only [z]
    nlinarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg ((17:ℤ)^s))]
  obtain ⟨w,wx,wy,wn,l⟩ := short_unit ha h₁ h₂
  let u : Solution₁ (D:ℤ) := ⟨w^2,norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,norm_mul,← sq,wn])⟩
  have ux : u.x = w.re*w.re + (D:ℤ)*w.im*w.im := by
    change (w^2).re = _; rw [sq,re_mul]
  have hux : 1 < u.x := by
    rw [ux]
    have h : 0 < (D:ℤ)*w.im*w.im := by have := hg.d_pos; positivity
    nlinarith
  have hi : u.x ≤ size a w ^ 2 := by
    rw [ux]; unfold size
    nlinarith [mul_le_mul_of_nonneg_right h₂.le (sq_nonneg w.im),
      show 0 < (a+1)*w.re*w.im by positivity]
  have v := le_of_sq_le_sq (lo.trans ((hg.x_le_x hux).trans hi)) (by unfold size; positivity)
  rw [← Real.log_pow]
  simp only [a,Int.toNat_natCast] at l
  exact (log_le_log (by positivity) (by exact_mod_cast v)).trans l

theorem log17 : 8 < 3 * log 17 := by
  have e : exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h : exp 8 < (17:ℝ)^3 := by
    rw [show (8:ℝ) = (↑(8:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ e (exp_pos 1).le (by decide : 8 ≠ 0)) (by norm_num)
  have t := Real.log_lt_log (Real.exp_pos 8) h
  rw [log_exp,log_pow] at t
  norm_num at t
  exact t

theorem logB : log 600001 < 14 := by
  have e : 2.7 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h : 600001 < exp 14 := by
    rw [show (14:ℝ) = (↑(14:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact lt_trans (by norm_num : (600001:ℝ)<2.7^14)
      (pow_lt_pow_left₀ e (by norm_num) (by decide))
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h


theorem cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n)
    (eq : x^2+1 = 17^n*M) : 90000000000 < 17^(n%2)*M := by
  let D := 17^(n%2)*M
  let B := 2*D.sqrt+1
  have he : x^2+1 = D * (17^(n/2))^2 := by
    rw [eq]; unfold D
    rw [← pow_mul,mul_right_comm,← pow_add,show n%2+n/2*2=n by omega]
  have h : ((n/2:ℕ):ℝ)*log 17 ≤ B*(1+log B)^2 := height hx (by omega) he
  by_contra! hle
  have ht : D.sqrt ≤ 300000 :=
    (Nat.sqrt_le_sqrt hle).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  have bl : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by unfold B; omega)
  have bu : (B:ℝ) ≤ 600001 := by exact_mod_cast (show B ≤ 600001 by unfold B; omega)
  have lo := Real.log_nonneg bl
  have hi := (Real.log_le_log (by linarith : (0:ℝ) < B) bu).trans logB.le
  have hu : (B:ℝ)*(1+log B)^2 ≤ 600001*(1+14:ℝ)^2 := by gcongr
  have ns : (52500000:ℝ) ≤ (↑(n/2:ℕ):ℝ) :=
    by exact_mod_cast (show 52500000 ≤ n/2 by omega)
  nlinarith [log17,h.trans hu]

end OMA.A274721.Weight


namespace OMA.A274721
open OMA.S_oeis_a274721

theorem exceptional_cofactor {n : ℕ} (e : Exception n) :
    ∃ M : ℕ, (a n)^2+1 = 17^n*M ∧ ¬17 ∣ M ∧
      90000000000 < 17^(n%2)*M ∧ 17^n*M ≤ limit5 n ^ 2 ∧
      let t := (17^(n%2)*M).sqrt
      n/2 < (Nat.log 17 (2*t+1)+1)*((t+1)*(2*t)) := by
  obtain ⟨_,_,⟨M,eq⟩,exactly⟩ := exception17 e
  have l := exception_large e
  have hx : 0 < a n := by
    by_contra! h
    have h1 := Nat.le_of_dvd (show 0 < (a n)^2+1 by positivity) (show 17^n ∣ _ from ⟨M,eq⟩)
    rw [show a n = 0 by omega] at h1
    have h2 : 1 < (17:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
    norm_num at h1
    omega
  refine ⟨M,eq,?_,Weight.cofactor hx l eq,?_,PellAux.cofactor_bound hx (by omega) eq⟩
  · intro d
    apply exactly
    rw [eq,pow_succ]
    exact Nat.mul_dvd_mul_left _ d
  · have hm : a n ≤ limit5 n :=
      Nat.sInf_le (s:={u : ℕ | maxExp (u^2+1)=n}) (limit_spec e.1).2
    have ht := lt_of_le_of_ne hm (fun h => e.2 ((limit_eq e.1).mpr h))
    rw [← eq]
    exact Nat.pow_lt_pow_left ht (by decide)

end OMA.A274721




namespace OMA.A274721.KernelBound
open PellAux PellAux.Reduced Zsqrtd Pell
variable {d : ℤ} {z : ℤ√d}

def shrink (z : ℤ√d) : ℤ√(d*z.im^2) := ⟨z.re,1⟩

theorem shrink_pow (z : ℤ√d) (n : ℕ) :
    (z^n).re = (shrink z ^ n).re ∧ (z^n).im = z.im*(shrink z ^ n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ z n,pow_succ (shrink z) n,re_mul,re_mul,im_mul,im_mul,ih.1,ih.2]
    simp only [shrink]
    constructor <;> ring

theorem not_double {p : ℕ} (hp : p.Prime) (hz : z.norm = -1) (hy : 0 < z.im)
    (hb : 17 ∣ z.im) : ¬289 ∣ (shrink z ^ p).im := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hn : z.norm^2 = 1 := by rw [hz];decide
  have hnd : ¬17 ∣ z.re^(p-1) := fun h => scalar_real hn hb (pr.dvd_of_dvd_pow h)
  have e := (first_terms hb (p-1)).2
  rw [Nat.sub_add_cancel hp.one_le,(shrink_pow z p).2,Nat.cast_sub hp.one_le,
    Nat.cast_one,sub_add_cancel,mul_comm (289:ℤ),mul_comm _ z.im,← mul_sub,
    Int.mul_dvd_mul_iff_left hy.ne'] at e
  intro dd
  have h := (dvd_sub_right dd).mp e
  have h17 := (pr.dvd_or_dvd ((by decide : (17:ℤ) ∣ 289).trans h)).resolve_right hnd
  have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp
    (by exact_mod_cast h17)
  subst p
  apply hnd
  exact (Int.mul_dvd_mul_iff_left (by decide : (17:ℤ) ≠ 0)).mp
    (show 17*17 ∣ 17*z.re^(17-1:ℕ) from h)

theorem drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s)
    (div : (17:ℤ)^s ∣ b*c) : (17:ℤ)^(s-1) ∣ b := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  by_cases h : 17 ∣ c
  · obtain ⟨v,rfl⟩ := h
    have nv : ¬17 ∣ v := fun g => hc (mul_dvd_mul_left (17:ℤ) g)
    apply pr.pow_dvd_of_dvd_mul_right _ nv
    have e : (17:ℤ)^s = 17*17^(s-1) := by rw [← pow_succ',Nat.sub_add_cancel hs]
    rwa [e,mul_left_comm b,Int.mul_dvd_mul_iff_left (by decide : (17:ℤ) ≠ 0)] at div
  · exact (pow_dvd_pow _ (Nat.sub_le s 1)).trans (pr.pow_dvd_of_dvd_mul_right _ h div)


theorem prime_factor_bound {p s : ℕ} (hp : p.Prime) (hd : 0 < d)
    (pe : 2 < p) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^p).im) :
    (17:ℤ)^s ≤ 4*z.re^2+1 := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have d1 : 17 ∣ (z^p).im := (dvd_pow_self _ (by omega : s ≠ 0)).trans div
  rw [(shrink_pow z p).2] at div
  by_cases hb : 17 ∣ z.im
  · have he := drop_factor (not_double hp hz hy hb) (by omega) div
    have l := Int.le_of_dvd hy he
    have hle : (17:ℤ)^s ≤ (z.im)^2 := by
      have h' := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 17) (by omega : s ≤ (s-1)*2)
      rw [pow_mul] at h'
      exact h'.trans (pow_le_pow_left₀ (by positivity) l 2)
    rw [norm_def] at hz
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ d from hd) (sq_nonneg z.im)]
  · obtain ⟨t,_,ht,htp,ti⟩ := scalar_index hz hp.pos d1
    have tp := (hp.eq_one_or_self_of_dvd t htp).resolve_left (by
      rintro rfl; rw [pow_one] at ti; exact hb ti)
    have sv := pr.pow_dvd_of_dvd_mul_left s hb div
    have eq : (shrink z).norm = -1 := by
      simp only [shrink,norm_def]; rw [norm_def] at hz; nlinarith
    have ep := rank_three_dvd hp (by omega) eq rfl hs pe sv
    rw [ep, pow_succ _ 2, sq (shrink z), im_mul, re_mul, im_mul] at sv
    simp only [shrink,mul_one,one_mul] at sv
    rw [norm_def] at hz
    apply Int.le_of_dvd (by positivity)
    rw [show 4*z.re^2+1 = z.re*z.re + d*z.im^2+(z.re+z.re)*z.re by nlinarith]
    exact sv


theorem long_power {p s : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^p).im) (hn : (z^p).norm = -1) :
    (17:ℤ)^(3*s) ≤ 16*(z^p).re^2 := by
  have pe : 2 < p := by
    by_contra! h
    rw [show p = 2 by have := hp.two_le; omega, sq, norm_mul, hz] at hn
    contradiction
  have hl := prime_factor_bound hp hd pe hz hx hy hs div
  have lo : 4*z.re^3+3*z.re ≤ (z^p).re := by
    have h : (z^3).re = 4*z.re^3+3*z.re := by
      rw [pow_succ _ 2,sq,re_mul,re_mul,im_mul]
      rw [norm_def] at hz
      linear_combination -3*z.re*hz
    rw [← h,show p=3+(p-3) by omega,pow_add,re_mul]
    obtain ⟨rx,ry⟩ := growth hd hx hy (p-3)
    obtain ⟨a,b⟩ := growth hd hx hy 3
    have : 0 ≤ (z^(p-3)).im := le_trans (by positivity) ry
    have : 0 ≤ (z^3).im := le_trans (by positivity) b
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by omega) rx)
      (by positivity)
  rw [Nat.mul_comm,pow_mul]
  calc
    _ ≤ (4*z.re^2+1)^3 := pow_le_pow_left₀ (by positivity) hl _
    _ ≤ 16*(4*z.re^3+3*z.re)^2 := by
      have : 1 ≤ z.re := hx
      nlinarith [one_le_pow₀ this (n:=2),sq_nonneg (z.re^2),sq_nonneg (z.re^3)]
    _ ≤ _ := by gcongr

theorem no_power {s : ℕ} (hd : 0 < d)
    (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^k).im)
    (hn : (z^k).norm = -1) (short : 16*(z^k).re^2 < (17:ℤ)^(3*s)) :
    k = 1 := by
  by_contra ne
  obtain ⟨p,hp,⟨m,hm⟩⟩ := Nat.exists_prime_and_dvd ne
  have pm : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hk)
  have e : z^k = (z^m)^p := by rw [← pow_mul,mul_comm,← hm]
  rw [e] at div hn short
  have hw : (z^m).norm = -1 := by
    by_contra h
    have he : (z^m).norm = 1 := by
      have h1 : ((z^m).norm-1)*((z^m).norm+1) = 0 := by nlinarith [norm_sq_pow hz m]
      rcases mul_eq_zero.mp h1 with h1|h1 <;> omega
    have h1 (j : ℕ) : ((z^m)^j).norm = 1 := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ (z^m),Zsqrtd.norm_mul,he,ih,one_mul]
    rw [h1] at hn
    contradiction
  obtain ⟨u,v⟩ := growth hd hx hy m
  exact short.not_ge (long_power hp hd hw (by omega)
    (lt_of_lt_of_le (by positivity) v) hs div hn)


theorem minimal {s : ℕ} (hd : 1 < d) (hz : z.norm = -1)
    (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s)
    (div : (17:ℤ)^s ∣ z.im) (short : 16*z.re^2 < (17:ℤ)^(3*s)) :
    ∃ g : Solution₁ d, IsFundamental g ∧ (g : ℤ√d) = z^2 := by
  obtain ⟨g,w,k,hg,hw,u,v,hk,hsq,e⟩ := generator hd hz hx hy
  subst z
  have ke := no_power (by omega) hw u v hk hs div hz short
  rw [ke,pow_one] at *
  exact ⟨g,hg,hsq.symm⟩

theorem short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5^n) :
    16*(x:ℤ)^2 < (17:ℤ)^(3*(n/2)) := by
  have hh (s : ℕ) (hs : 4 ≤ s) : 16*((5:ℤ)^(2*s+1))^2 < 17^(3*s) := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ s _ ih =>
      rw [show 2*(s+1)+1=2*s+1+2 by omega, pow_add, mul_pow,
        show 3*(s+1)=3*s+3 by omega,pow_add (17:ℤ)]
      nlinarith [show 0 < (17:ℤ)^(3*s) by positivity]
  apply lt_of_le_of_lt _ (hh (n/2) (by omega))
  have he : (x:ℤ) ≤ 5^n := by exact_mod_cast hx.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (he.trans (pow_le_pow_right₀ (by decide) (by omega))) 2) (by decide)


open Weight Finset Real

theorem gcd_small {D g : ℕ} (hd : Squarefree D) (h : g^2 ∣ 2^2*D) : g ≤ 2 := by
  let c := g.gcd 2
  have cp : 0 < c := Nat.gcd_pos_of_pos_right _ (by decide)
  have p : (g/c).Coprime (2/c) := Nat.coprime_div_gcd_div_gcd cp
  have d1 : c*(g/c) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have d2 : c*(2/c) = 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have e : (g/c)^2 ∣ (2/c)^2*D := by
    rw [← Nat.mul_dvd_mul_iff_left (pow_pos cp 2), ← mul_assoc,← mul_pow,← mul_pow,d1,d2]
    exact h
  have l := (Nat.Coprime.pow_right 2 (p.pow_left 2)).dvd_of_dvd_mul_left e
  have t := Nat.isUnit_iff.mp (hd (g/c) (by rwa [← sq]))
  have le := Nat.le_of_dvd (by decide : 0 < 2) (show c ∣ 2 from Nat.gcd_dvd_right _ _)
  rw [t,mul_one] at d1
  omega

theorem first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : Reduced (D:ℤ) a) :
    (triple s).1 ≤ 2 := by
  obtain ⟨f,r,h⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
  let g := (triple s).1
  have l : g ∣ (triple s).1*(triple s).2.1 := dvd_mul_right _ _
  have b : g ∣ f := by unfold g; rw [← h.gcd]; exact Nat.gcd_dvd_right _ _
  have q : g^2 ∣ s.q.toNat := by rw [← h.eq,sq]; exact mul_dvd_mul l b
  have qi : (g:ℤ)^2 ∣ s.q := by
    have u := Int.natCast_dvd_natCast.mpr q
    rwa [Nat.cast_pow,Int.toNat_of_nonneg s.pos.le] at u
  have hi : (g:ℤ) ∣ 2*s.p := by
    have l' := (Int.natCast_dvd_natCast.mpr l).trans h.left
    have b' := (Int.natCast_dvd_natCast.mpr b).trans h.right
    simpa only [sub_add_add_cancel,← two_mul] using dvd_add l' b'
  have v : (g:ℤ)^2 ∣ (2:ℤ)^2 * (D:ℤ) := by
    have h1 := dvd_mul_of_dvd_right (qi.trans s.factor) ((2:ℤ)^2)
    have h2 := pow_dvd_pow_of_dvd hi 2
    rw [show (2:ℤ)^2 * (D:ℤ) = 2^2 * ((D:ℤ)-s.p^2)+(2*s.p)^2 by ring]
    exact dvd_add h1 h2
  apply gcd_small hd
  exact_mod_cast v


def small_box (B : ℕ) := Icc 1 2 ×ˢ (Icc 1 B ×ˢ Icc 1 B)

theorem smaller_fee (B : ℕ) (h : 0 < B) :
    ∑ c ∈ small_box B, fee B c ≤ B*(1+log B)*(3/2) := by
  have b : 0 < (B:ℝ) := by positivity
  have harm : ∑ i ∈ Icc 1 B, (i:ℝ)⁻¹ ≤ 1+log B := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log B
  unfold small_box
  simp only [sum_product]
  calc
    _ ≤ ∑ i ∈ Icc (1:ℕ) 2, ∑ j ∈ Icc 1 B, (B:ℝ)*(i:ℝ)⁻¹*(j:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have ip : 0 < i := (mem_Icc.mp hi).1
      have jp : 0 < j := (mem_Icc.mp hj).1
      have ss := (sum_cost_aux (B/(i:ℝ)/j) (by positivity) B).1
      simpa only [fee,cost,mass,Nat.cast_mul,div_eq_mul_inv,
        mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using ss
    _ = (B:ℝ)*(∑ i ∈ Icc 1 B, (i:ℝ)⁻¹)*(3/2) := by
      rw [show Icc (1:ℕ) 2 = {1,2} by decide]
      simp [← Finset.mul_sum]; ring
    _ ≤ _ := by gcongr

theorem small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a^2 < (D:ℤ))
    (hu : (D:ℤ) < (a+1)^2) (hd : Squarefree D) :
    let B := 2*a.toNat+1
    ∃ w : ℤ√(D:ℤ), 0 < w.re ∧ 0 < w.im ∧ w.norm^2=1 ∧ log (size a w) ≤ B*(1+log B)*(3/2) := by
  let B := 2*a.toNat+1
  obtain ⟨n,pn,e,hi⟩ := first_period hl hu (start ha D)
  obtain ⟨w,hw,hy,l⟩ := orbit_cost ha hl hu n
  rw [e] at hw
  refine ⟨w,hw.re,hy pn,by simpa [start] using hw.norm,l.trans ?_⟩
  let f := fun i => triple ((step hl hu)^[i] (start ha D))
  have sub : (range n).image f ⊆ small_box B := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    let s := (step hl hu)^[i] (start ha D)
    obtain ⟨m,k⟩ := mem_product.mp (in_box s).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp m).1,first_coord hd s⟩,k⟩
  apply le_trans _ (smaller_fee B (by unfold B; omega))
  rw [← sum_image (f:=fee B) (g:=f) hi]
  exact sum_le_sum_of_subset_of_nonneg sub (by intros; exact le_max_left _ _)


theorem squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n)
    (hx : x < 5^n) (hD : Squarefree D) (hy : 17^(n/2) ∣ y)
    (eq : x^2+1 = D*y^2) :
    let B := 2*D.sqrt+1
    (↑(n/2:ℕ):ℝ)*log 17 ≤ B*(1+log B)*(3/2) := by
  let z : ℤ√(D:ℤ) := ⟨x,y⟩
  have hx' : 0 < z.re := Int.natCast_pos.mpr hp
  have he : (x:ℤ)^2+1 = (D:ℤ)*(y:ℤ)^2 := by exact_mod_cast eq
  have hz : z.norm = -1 := by
    simp only [z,norm_def]; nlinarith
  have yp : 0 < y := by
    by_contra! h
    rw [show y=0 by omega] at eq
    simp at eq
  have hd : 1 < (D:ℤ) := by
    by_contra! h
    have hn : D ≤ 1 := by omega
    interval_cases D
    · simp at eq
    · rw [one_mul] at eq
      have : x < y := by nlinarith
      nlinarith
  obtain ⟨g,hg,eg⟩ := minimal hd hz hx' (Int.natCast_pos.mpr yp)
    (show 2 ≤ n/2 by omega) (show (17:ℤ)^(n/2) ∣ (y:ℤ) by exact_mod_cast hy)
    (short_enough hn hx)

  let a : ℤ := D.sqrt
  have h₁ : a^2 < (D:ℤ) := by
    have h : a*a ≤ (D:ℤ) := by unfold a; exact_mod_cast Nat.sqrt_le D
    rw [sq]
    exact lt_of_le_of_ne h (fun e => hg.d_nonsquare ⟨a,e.symm⟩)
  have h₂ : (D:ℤ) < (a+1)^2 := by
    unfold a; rw [sq]; exact_mod_cast Nat.lt_succ_sqrt D
  have ha : 0 < a := by
    have an : 0 ≤ a := by unfold a; positivity
    by_contra! h
    rw [show a=0 by omega] at h₂
    norm_num at h₂; omega
  have lo : ((17:ℤ)^(n/2))^2 ≤ g.x := by
    change _ ≤ (g:ℤ√(D:ℤ)).re
    rw [eg,sq z,re_mul]
    simp only [z]
    have low : (17:ℤ)^(n/2) ≤ (y:ℤ) := by exact_mod_cast Nat.le_of_dvd yp hy
    nlinarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg (y:ℤ)),
      pow_le_pow_left₀ (by positivity) low 2]
  obtain ⟨w,wx,wy,wn,l⟩ := small_unit ha h₁ h₂ hD
  let u : Solution₁ (D:ℤ) := ⟨w^2,norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,norm_mul,← sq,wn])⟩
  have ux : u.x = w.re*w.re + (D:ℤ)*w.im*w.im := by
    change (w^2).re = _; rw [sq,re_mul]
  have hux : 1 < u.x := by
    rw [ux]
    have h : 0 < (D:ℤ)*w.im*w.im := by have := hg.d_pos; positivity
    nlinarith
  have hi : u.x ≤ size a w ^ 2 := by
    rw [ux]; unfold size
    nlinarith [mul_le_mul_of_nonneg_right h₂.le (sq_nonneg w.im),
      show 0 < (a+1)*w.re*w.im by positivity]
  have v := le_of_sq_le_sq (lo.trans ((hg.x_le_x hux).trans hi)) (by unfold size; positivity)
  rw [← Real.log_pow]
  simp only [a,Int.toNat_natCast] at l
  exact (log_le_log (by positivity) (by exact_mod_cast v)).trans l


theorem squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n)
    (hx : x < 5^n) (hD : Squarefree D) (hy : 17^(n/2) ∣ y)
    (eq : x^2+1 = D*y^2) : 6250000000000 < D := by
  let B := 2*D.sqrt+1
  have h : ((n/2:ℕ):ℝ)*log 17 ≤ B*(1+log B)*(3/2) :=
    squarefree_height hp (by omega) hx hD hy eq
  by_contra! hle
  have ht : D.sqrt ≤ 2500000 :=
    (Nat.sqrt_le_sqrt hle).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  have bl : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by unfold B; omega)
  have bu : (B:ℝ) ≤ 5000001 := by exact_mod_cast (show B ≤ 5000001 by unfold B; omega)
  have lo := Real.log_nonneg bl
  have hi : log B ≤ 16 := by
    apply le_trans (log_le_log (by linarith) bu)
    have e : 2.7 < exp 1 := by linarith [Real.exp_one_gt_d9]
    apply le_of_lt
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    rw [show (16:ℝ) = (↑(16:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact lt_trans (by norm_num : (5000001:ℝ)<2.7^16)
      (pow_lt_pow_left₀ e (by norm_num) (by decide))
  have hu : (B:ℝ)*(1+log B)*(3/2) ≤ 5000001*(1+16:ℝ)*(3/2) := by gcongr
  have ns : (52500000:ℝ) ≤ (↑(n/2:ℕ):ℝ) :=
    by exact_mod_cast (show 52500000 ≤ n/2 by omega)
  nlinarith [log17,h.trans hu]

end OMA.A274721.KernelBound


namespace OMA.A274721
open OMA.S_oeis_a274721

theorem exceptional_squarefree {n : ℕ} (e : Exception n) :
    ∃ D b : ℕ, Squarefree D ∧ 6250000000000 < D ∧
      (a n)^2+1 = D * (17^(n/2)*b)^2 ∧
      (D*(17^(n/2)*b)^2 ≤ (limit5 n)^2) ∧
      let B := 2*D.sqrt+1
      (↑(n/2:ℕ):ℝ) * Real.log 17 ≤ B * (1 + Real.log B) * (3/2) := by
  obtain ⟨M,eq,_,_,bd,_⟩ := exceptional_cofactor e
  obtain ⟨D,b,db,sf⟩ := Nat.sq_mul_squarefree (17^(n%2)*M)
  have l := exception_large e
  have hx : 0 < a n := by
    by_contra! h
    have h1 := Nat.le_of_dvd (show 0 < (a n)^2+1 by positivity) (show 17^n ∣ _ from ⟨M,eq⟩)
    rw [show a n = 0 by omega] at h1
    have h2 : 1 < (17:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
    norm_num at h1
    omega
  have he : (a n)^2+1 = D * (17^(n/2)*b)^2 := by
    rw [eq,mul_pow,← pow_mul,mul_comm D, mul_assoc,db,← mul_assoc,← pow_add,
      show n/2*2+n%2 = n by omega]
  have ha := (exception17 e).2.1
  exact ⟨D,b,sf,KernelBound.squarefree_large hx l ha sf (dvd_mul_right _ _) he,
    he,by rwa [← he, eq],KernelBound.squarefree_height hx (by omega) ha sf (dvd_mul_right _ _) he⟩

end OMA.A274721


namespace OMA.A274721.Quality
open UniqueFactorizationMonoid

theorem block_power {a b : ℕ} (h : 17*a^1000 < b^1000) :
    17^121*a^121000 < b^121000 := by
  have e : 17^121*a^(1000*121) < b^(1000*121) := by
    rw [pow_mul a,pow_mul b,← mul_pow]
    exact Nat.pow_lt_pow_left h (by decide)
  rw [show 1000*121 = (121000:ℕ) by decide] at e
  exact e

theorem quality_base {n : ℕ} (hn : 121000 ≤ n) :
    17^121 * (5^213)^n < ((17:ℕ)^121)^n := by
  induction n, hn using Nat.le_induction with
  | base => exact block_power (by decide +kernel)
  | succ n _ ih =>
    rw [pow_succ (5^213), pow_succ (17^121), ← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by decide) (by positivity)

theorem rad_bound {n x M : ℕ} (eq : x^2+1 = 17^n*M) :
    radical (x^2 * (x^2+1)) ∣ x * (17*M) := by
  rw [eq]
  exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
    (radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
      radical_dvd_self)))

theorem high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5^n) (dx : 17^n ∣ x^2+1) :
    radical (x^2 * (x^2+1)) ^ 121 < (x^2+1)^75 := by
  obtain ⟨M,eq⟩ := dx
  have xp : 0 < x := by
    by_contra! h
    have le := Nat.le_of_dvd (by positivity : 0 < x^2+1) (show 17^n ∣ _ from ⟨M,eq⟩)
    rw [show x=0 by omega] at le
    exact (one_lt_pow₀ (by decide : 1 < (17:ℕ)) (by omega : n≠0)).not_ge (by simpa using le)
  have mp : 0 < M := Nat.pos_of_mul_pos_left (by rw [← eq]; positivity)
  let C := x^2+1
  let R := radical (x^2*C)
  have cl : C ≤ (5^n)^2 := Nat.pow_lt_pow_left hx (by decide)
  have bd : 17^n * R ≤ 17*x*C := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) (rad_bound eq)))
    unfold C; rw [eq]; exact le_of_eq (by ring)
  apply Nat.lt_of_mul_lt_mul_left (a:=(17^n)^121)
  calc
    (17^n)^121 * R^121 = (17^n*R)^121 := (mul_pow _ _ _).symm
    _ ≤ (17*x*C)^121 := Nat.pow_le_pow_left bd _
    _ = 17^121*(x^121*C^46)*C^75 := by ring
    _ ≤ 17^121*((5^n)^121*((5^n)^2)^46)*C^75 := by gcongr
    _ = 17^121*(5^213)^n*C^75 := by
      rw [← pow_mul (5^n), ← pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm n]
    _ < (17^121)^n*C^75 := Nat.mul_lt_mul_of_pos_right (quality_base hn)
      (by unfold C; positivity)
    _ = (17^n)^121*C^75 := by rw [← pow_mul,← pow_mul, Nat.mul_comm 121 n]



end OMA.A274721.Quality

namespace OMA.A274721
open OMA.S_oeis_a274721 UniqueFactorizationMonoid

theorem exceptional_quality {n : ℕ} (e : Exception n) :
    radical ((a n)^2*((a n)^2+1))^121 < ((a n)^2+1)^75 := by
  have hn := exception_large e
  obtain ⟨_,lt,d,_⟩ := exception17 e
  exact Quality.high (by omega) lt d

theorem from_quality (h : ∀ x k : ℕ, 105000000 < k → 17^k ∣ x^2+1 →
    (x^2+1)^75 ≤ radical (x^2*(x^2+1))^121) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  exact (exceptional_quality e).not_ge (h _ n (exception_large e) (exception17 e).2.2.1)

def PellObstruction (n D : ℕ) (g : Pell.Solution₁ (D:ℤ)) : Prop :=
  Squarefree D ∧ 6250000000000 < D ∧ Pell.IsFundamental g ∧
    (∃ x : ℕ, g.x = 2*(x:ℤ)^2+1) ∧
    (17:ℤ)^n ∣ g.x+1 ∧ ¬(17:ℤ)^(n+1) ∣ g.x+1 ∧
    g.x+1 ≤ 2*(limit5 n:ℤ)^2

theorem cancel_two {j x : ℕ} :
    (17:ℤ)^j ∣ 2*((x:ℤ)^2+1) ↔ 17^j ∣ x^2+1 := by
  have e : (17:ℕ)^j ∣ 2*(x^2+1) ↔ 17^j ∣ x^2+1 :=
    ⟨fun d => (Nat.Coprime.pow_left j (by decide : Nat.Coprime 17 2)).dvd_of_dvd_mul_left d,
      fun d => dvd_mul_of_dvd_right d _⟩
  exact_mod_cast e

theorem pell_criterion {n : ℕ} (hn : 1 < n) :
    Exception n ↔ 105000000 < n ∧
      ∃ (D : ℕ) (g : Pell.Solution₁ (D:ℤ)), PellObstruction n D g := by
  constructor
  · intro e
    have l := exception_large e
    obtain ⟨_,lt,dx,dn⟩ := exception17 e
    obtain ⟨D,b,sf,bd,eq,h,_⟩ := exceptional_squarefree e
    let y := 17^(n/2)*b
    let z : ℤ√(D:ℤ) := ⟨a n,y⟩
    have hx : 0 < a n := by
      have t := Nat.le_of_dvd (by positivity) dx
      have g : 1 < (17:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
      by_contra! h
      rw [show a n=0 by omega] at t
      norm_num at t; omega
    have hy : 0 < y := by
      change (a n)^2+1 = D*y^2 at eq
      by_contra! h
      rw [show y=0 by omega] at eq
      simp at eq
    have he : (a n:ℤ)^2+1 = (D:ℤ)*(y:ℤ)^2 := by exact_mod_cast eq
    have hz : z.norm = -1 := by simp only [z,Zsqrtd.norm_def]; nlinarith
    obtain ⟨g,hg,eg⟩ := KernelBound.minimal (by omega : 1 < (D:ℤ)) hz
      (Int.natCast_pos.mpr hx) (Int.natCast_pos.mpr hy) (show 2 ≤ n/2 by omega)
      (show (17:ℤ)^(n/2) ∣ (y:ℤ) by unfold y; push_cast; exact dvd_mul_right _ _)
      (KernelBound.short_enough (by omega) lt)
    have xg : g.x = 2*(a n:ℤ)^2+1 := by
      change (g:ℤ√(D:ℤ)).re = _
      rw [eg,sq,Zsqrtd.re_mul]; simp only [z]; nlinarith
    refine ⟨l,D,g,sf,bd,hg,⟨_,xg⟩,?_⟩
    rw [show g.x+1 = 2*((a n:ℤ)^2+1) by linarith,cancel_two,cancel_two]
    rw [← eq] at h
    exact ⟨dx,dn,mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by decide)⟩
  · rintro ⟨_,D,g,_,_,_,⟨x,hx⟩,dx,dn,le⟩
    have he : g.x+1 = 2*((x:ℤ)^2+1) := by linarith
    rw [he,cancel_two] at dx dn
    rw [he] at le
    have h : x^2+1 ≤ (limit5 n)^2 := by
      exact_mod_cast le_of_mul_le_mul_left le (by decide : (0:ℤ) < 2)
    apply (exception_iff_short hn).mpr
    exact ⟨x,lt_of_not_ge (fun he => by have := Nat.pow_le_pow_left he 2; omega),dx,dn⟩

end OMA.A274721



namespace OMA.A274721.Interpolation
open Polynomial
noncomputable section

def theta (P : ℂ[X]) := X * derivative P

theorem theta_coeff (P : ℂ[X]) (j : ℕ) : (theta P).coeff j = P.coeff j * j := by
  cases j with
  | zero => simp [theta]
  | succ n => simp [theta,coeff_derivative]

theorem theta_le (P : ℂ[X]) : (theta P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [theta_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]

def wr (n : ℕ) (F G : ℂ[X]) := C (n:ℂ)*(F*G) + F*theta G - theta F*G

theorem wr_le (n : ℕ) (F G : ℂ[X]) :
    (wr n F G).natDegree ≤ F.natDegree + G.natDegree := by
  unfold wr
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le)
    · exact natDegree_mul_le.trans (Nat.add_le_add_left (theta_le _) _)
  · exact natDegree_mul_le.trans (Nat.add_le_add_right (theta_le _) _)



theorem wr_ne {n : ℕ} {F G : ℂ[X]} (hf : F ≠ 0) (hg : G ≠ 0)
    (hn : F.natDegree < n) : wr n F G ≠ 0 := by
  have e : (wr n F G).coeff (F.natDegree + G.natDegree) =
      ((n:ℂ) + G.natDegree - F.natDegree) * F.leadingCoeff * G.leadingCoeff := by
    rw [wr,coeff_sub,coeff_add,coeff_C_mul,coeff_mul_degree_add_degree,
      coeff_mul_add_eq_of_natDegree_le le_rfl (theta_le G),
      coeff_mul_add_eq_of_natDegree_le (theta_le F) le_rfl,theta_coeff,theta_coeff,
      coeff_natDegree,coeff_natDegree]
    ring
  have h : (n:ℂ) + G.natDegree - F.natDegree ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show n + G.natDegree ≠ F.natDegree by omega)
  intro he
  rw [he,coeff_zero] at e
  exact mul_ne_zero (mul_ne_zero h (leadingCoeff_ne_zero.mpr hf))
    (leadingCoeff_ne_zero.mpr hg) e.symm

theorem theta_shift (n : ℕ) (c : ℂ) (F G : ℂ[X]) :
    theta (F + C c * X^n * G) =
      theta F + C c * X^n * (C (n:ℂ) * G + theta G) := by
  cases n with
  | zero => simp [theta]; ring
  | succ m =>
    simp only [theta,map_add,derivative_mul,derivative_C,derivative_X_pow,
      Nat.add_sub_cancel]
    rw [pow_succ]
    ring

theorem wr_id (n : ℕ) (c : ℂ) (F G : ℂ[X]) :
    wr n F G = (F + C c * X^n * G) * (C (n:ℂ) * G + theta G) -
      theta (F + C c * X^n * G) * G := by
  rw [theta_shift,wr]
  ring


theorem theta_dvd {P R : ℂ[X]} {k : ℕ} (h : R^(k+1) ∣ P) :
    R^k ∣ theta P := by
  obtain ⟨Q,rfl⟩ := h
  unfold theta
  apply dvd_mul_of_dvd_right
  rw [derivative_mul,derivative_pow,Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow R (by omega)) _)

theorem wr_dvd {n k : ℕ} {F G R : ℂ[X]} {c : ℂ}
    (h : R^(k+1) ∣ F + C c * X^n * G) : R^k ∣ wr n F G := by
  rw [wr_id n c]
  exact dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow R (by omega : k ≤ k+1)).trans h) _)
    (dvd_mul_of_dvd_left (theta_dvd h) _)

theorem three_roots {P : ℂ[X]} {u v w : ℂ} {a b d : ℕ}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : (X-C u)^a ∣ P) (hv : (X-C v)^b ∣ P) (hw : (X-C w)^d ∣ P)
    (h : P.natDegree < a+b+d) : P = 0 := by
  by_contra ne
  have cop : ∀ {s t : ℂ} {k j : ℕ}, s ≠ t → IsCoprime ((X-C s)^k) ((X-C t)^j) :=
    fun e => (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr e))).pow
  have dv := ((cop huw).mul_left (cop hvw)).mul_dvd ((cop huv).mul_dvd hu hv) hw
  have bd := natDegree_le_of_dvd dv ne
  have nn : ∀ (t : ℂ) (j : ℕ), (X-C t)^j ≠ 0 := fun t j => pow_ne_zero j (X_sub_C_ne_zero t)
  rw [natDegree_mul (mul_ne_zero (nn _ _) (nn _ _)) (nn _ _),
    natDegree_mul (nn _ _) (nn _ _)] at bd
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at bd
  exact h.not_ge bd


theorem strip_shift {r c : ℂ} {k n : ℕ} {G : ℂ[X]} (hr : r ≠ 0) (hc : c ≠ 0)
    (h : (X-C r)^k ∣ 0 + C c * X^n * G) : (X-C r)^k ∣ G := by
  have cp : IsCoprime (X-C r) X := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hr))
  apply (show IsCoprime ((X-C r)^k) (X^n) from cp.pow).dvd_of_dvd_mul_left
  have d := dvd_mul_of_dvd_right h (C c⁻¹)
  rwa [zero_add,mul_assoc (C c),← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at d

/-- Injectivity of the two-block interpolation system with three distinct centres. -/
theorem interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : ℂ[X]}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0)
    (hl : l ≤ n) (hf : F.natDegree < l) (hg : G.natDegree < l)
    (hcount : 2*l ≤ 2*k+j+1)
    (hu : (X-C u)^(k+1) ∣ F + C 1 * X^n * G)
    (hv : (X-C v)^(k+1) ∣ F + C 1 * X^n * G)
    (hw : (X-C w)^(j+1) ∣ F + C c * X^n * G) :
    F = 0 ∧ G = 0 := by
  by_cases ef : F = 0
  · subst F
    exact ⟨rfl,three_roots huv huw hvw (strip_shift hu0 one_ne_zero hu)
      (strip_shift hv0 one_ne_zero hv) (strip_shift hw0 hc hw) (by omega)⟩
  by_cases eg : G = 0
  · simp only [eg,mul_zero,add_zero] at hu hv hw
    exact ⟨three_roots huv huw hvw hu hv hw (by omega),eg⟩
  have bd := wr_le n F G
  exact False.elim (wr_ne ef eg (hf.trans_le hl)
    (three_roots huv huw hvw (wr_dvd hu) (wr_dvd hv) (wr_dvd hw) (by omega)))

end
end OMA.A274721.Interpolation


namespace OMA.A274721.Interpolation
noncomputable section
open Polynomial ComplexConjugate


abbrev ι := GaussianInt.toComplex
def q : GaussianInt[X] := X^2 - (C I * X + 1)
def α : ℂ := ι J / ι (star J)
def zeta (u : ℂ) : ℂ := (u + Complex.I)/2

theorem q_monic : q.Monic := by
  unfold q
  apply monic_X_pow_sub
  compute_degree!

theorem q_deg : q.natDegree = 2 := by
  unfold q
  compute_degree!

theorem pi_star : J * star J = 17 := by decide

theorem pi_ne : ι J ≠ 0 := by
  apply (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
  decide

theorem pibar_ne : ι (star J) ≠ 0 := by
  apply (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
  decide

theorem alpha_ne : α ≠ 0 := div_ne_zero pi_ne pibar_ne

theorem map_I : ι I = Complex.I := by
  change ((I : GaussianInt) : ℂ) = _
  simp [GaussianInt.toComplex_def,I]

theorem map_q : q.map ι = X^2 - (C Complex.I * X + 1) := by
  simp [q,map_I]

theorem roots_zeta {u : ℂ} (h : u^2 = 3) :
    (X-C (zeta u)) ∣ q.map ι := by
  rw [dvd_iff_isRoot,IsRoot.def,map_q]
  simp only [eval_sub,eval_pow,eval_X,eval_add,eval_mul,eval_C,eval_one,zeta]
  linear_combination h / 4 - Complex.I_sq / 4

theorem q_alpha : ι (star J)^2 * (q.map ι).eval α = -Complex.I := by
  rw [map_q]
  simp only [eval_sub,eval_pow,eval_X,eval_add,eval_mul,eval_C,eval_one,α]
  have he : J^2 - (I * J * star J + star J ^2) = -I := by decide
  have eh := congrArg ι he
  simp only [map_sub,map_pow,map_add,map_mul,map_neg,map_I] at eh
  rw [← eh]
  have := pibar_ne
  field_simp


theorem zeta_ne {u : ℂ} (h : u^2 = 3) : zeta u ≠ 0 := by
  intro e
  have t := roots_zeta h
  rw [e,dvd_iff_isRoot,IsRoot.def,map_q] at t
  simp at t

theorem zeta_ne_alpha {u : ℂ} (h : u^2 = 3) : zeta u ≠ α := by
  intro e
  have t := roots_zeta h
  rw [e,dvd_iff_isRoot,IsRoot.def] at t
  have m := q_alpha
  rw [t,mul_zero,eq_comm,neg_eq_zero] at m
  exact Complex.I_ne_zero m

theorem inject_q {n l K D : ℕ} {c : ℂ} {F G : ℂ[X]}
    (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l) (hg : G.natDegree < l)
    (hk : 0 < K) (hd : 0 < D) (hcount : 2*l+2 ≤ 2*K+D)
    (hq : (q.map ι)^K ∣ F + X^n * G)
    (ha : (X-C α)^D ∣ F + C c * X^n * G) :
    F = 0 ∧ G = 0 := by
  let u : ℂ := ↑(Real.sqrt 3)
  have hu : u^2 = 3 := by
    unfold u
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hv : (-u)^2 = 3 := by rw [neg_sq,hu]
  have ne : zeta u ≠ zeta (-u) := by
    intro e
    have t : u = 0 := by unfold zeta at e; linear_combination e
    rw [t] at hu
    norm_num at hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply interpolation ne (zeta_ne_alpha hu) (zeta_ne_alpha hv) (zeta_ne hu)
    (zeta_ne hv) alpha_ne hc hl hf hg (k:=k) (j:=j) (by omega) _ _ ha
  · simpa only [map_one,one_mul] using (pow_dvd_pow_of_dvd (roots_zeta hu) (k+1)).trans hq
  · simpa only [map_one,one_mul] using (pow_dvd_pow_of_dvd (roots_zeta hv) (k+1)).trans hq

variable {l : ℕ}

def block (v : Fin l → ℂ) : ℂ[X] := ∑ i : Fin l, C (v i) * X^i.val

theorem block_deg (v : Fin l → ℂ) (hl : 0 < l) : (block v).natDegree < l := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hl (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem block_coeff (v : Fin l → ℂ) (j : Fin l) : (block v).coeff j.val = v j := by
  simp only [block,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp


theorem minor_exists {m r : Type} [Fintype m] [DecidableEq m] [Fintype r]
    (A : Matrix r m GaussianInt)
    (hi : ∀ v, (A.map ι).mulVec v = 0 → v = 0) :
    ∃ f : m ↪ r, (A.submatrix f id).det ≠ 0 := by
  classical
  let B := A.map ι
  have inj : Function.Injective B.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply hi
    rw [Matrix.mulVec_sub,show (A.map ι).mulVec x = _ from h,sub_self]
  obtain ⟨κ,a,ha,H,li⟩ := exists_linearIndependent' ℂ B.row
  let := Fintype.ofInjective a ha
  have cc : Fintype.card m = Fintype.card κ := by
    rw [← finrank_span_eq_card li,H,← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card (Matrix.mulVec_injective_iff.mp inj)]
  let f := Fintype.equivOfCardEq cc
  let g : m ↪ r := ⟨a ∘ f,ha.comp f.injective⟩
  have t : IsUnit (B.submatrix g id) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (li.comp f f.injective)
  have b := (Matrix.isUnit_iff_isUnit_det _).mp t
  refine ⟨g,fun z => b.ne_zero ?_⟩
  have e := congrArg ι z
  rw [RingHom.map_det,map_zero] at e
  exact e

def remq (k e : ℕ) : GaussianInt[X] := X^e %ₘ q^k

theorem remq_deg {k : ℕ} (hk : 0 < k) (e : ℕ) :
    (remq k e).natDegree < 2*k := by
  have d : (q^k).natDegree = 2*k := by rw [natDegree_pow,q_deg,mul_comm]
  have ne : q^k ≠ 1 := by
    intro h
    rw [h,natDegree_one] at d
    omega
  rw [← d]
  exact natDegree_modByMonic_lt _ (q_monic.pow k) ne

theorem remq_sub (k e : ℕ) :
    (q.map ι)^k ∣ X^e - (remq k e).map ι := by
  rw [remq,modByMonic_eq_sub_mul_div]
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_mul,
    sub_sub_cancel]
  exact dvd_mul_right _ _


def remBlock (k b : ℕ) (v : Fin l → ℂ) : ℂ[X] :=
  ∑ i, C (v i) * (remq k (b+i.val)).map ι

theorem remBlock_dvd (k b : ℕ) (v : Fin l → ℂ) :
    (q.map ι)^k ∣ X^b * block v - remBlock k b v := by
  unfold block remBlock
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [mul_left_comm,← mul_sub,← pow_add]
  exact dvd_mul_of_dvd_right (remq_sub _ _) _

theorem remBlock_coeff (k b h : ℕ) (v : Fin l → ℂ) :
    (remBlock k b v).coeff h = ∑ i, ι ((remq k (b+i.val)).coeff h) * v i := by
  simp only [remBlock,finsetSum_coeff,coeff_C_mul,coeff_map]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem remBlock_high {k h : ℕ} (hk : 0 < k) (hh : 2*k ≤ h)
    (b : ℕ) (v : Fin l → ℂ) : (remBlock k b v).coeff h = 0 := by
  rw [remBlock_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_eq_zero_of_natDegree_lt ((remq_deg hk _).trans_le hh),map_zero,zero_mul]

theorem blocks_dvd {k : ℕ} (hk : 0 < k) (n : ℕ) (f g : Fin l → ℂ)
    (h : ∀ j : Fin (2*k), (remBlock k 0 f).coeff j + (remBlock k n g).coeff j = 0) :
    (q.map ι)^k ∣ block f + X^n * block g := by
  have e : remBlock k 0 f + remBlock k n g = 0 := by
    ext j
    rw [coeff_add,coeff_zero]
    by_cases hj : j < 2*k
    · exact h ⟨j,hj⟩
    · rw [remBlock_high hk (le_of_not_gt hj),remBlock_high hk (le_of_not_gt hj),add_zero]
  have d := dvd_add (remBlock_dvd k 0 f) (remBlock_dvd k n g)
  rwa [pow_zero,one_mul,sub_add_sub_comm,e,sub_zero] at d

def jet (l b : ℕ) (c : GaussianInt) (h i : ℕ) : GaussianInt :=
  J^i * star J^(l-1-i) * c * ((b+i).choose h : GaussianInt)

theorem jet_id (b : ℕ) (c : GaussianInt) (h : ℕ) (i : Fin l) :
    ι (jet l b c h i.val) * α^b =
    ι (star J)^(l-1) * ι c * α^h * (taylor α (X^(b+i.val))).coeff h := by
  rw [jet,taylor_X_pow,coeff_X_add_C_pow]
  simp only [map_mul,map_pow,map_natCast]
  by_cases he : h ≤ b+i.val
  · have e : α^h * α^(b+i.val-h) = α^(b+i.val) := by rw [← pow_add,Nat.add_sub_of_le he]
    have hm : ι J^i.val * ι (star J)^(l-1-i.val) = ι (star J)^(l-1) * α^i.val := by
      have t : ι (star J)^(l-1) = ι (star J)^(l-1-i.val) * ι (star J)^i.val := by
        rw [← pow_add,Nat.sub_add_cancel (by omega)]
      have := pibar_ne
      rw [t,α,div_pow]
      field_simp
    rw [hm]
    rw [pow_add] at e
    linear_combination -(ι (star J)^(l-1) * ι c * ((b+i.val).choose h : ℂ)) * e
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge he)]


theorem jet_sum (b : ℕ) (c : GaussianInt) (h : ℕ) (v : Fin l → ℂ) :
    (∑ i, ι (jet l b c h i.val) * v i) * α^b =
    ι (star J)^(l-1) * ι c * α^h * (taylor α (X^b * block v)).coeff h := by
  unfold block
  rw [Finset.mul_sum,map_sum,finsetSum_coeff,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm,jet_id,mul_left_comm (X^b),← pow_add,
    taylor_mul,taylor_C,coeff_C_mul]
  ring

def twist (n : ℕ) (c : GaussianInt) : ℂ := ι (star c) / (ι c * α^n)

theorem twist_ne (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : twist n c ≠ 0 := by
  have hinj : ∀ {x}, ι x ≠ 0 ↔ x ≠ 0 := fun {_} => map_ne_zero_iff ι GaussianInt.toComplex_injective
  exact div_ne_zero (hinj.mpr (star_ne_zero.mpr hc))
    (mul_ne_zero (hinj.mpr hc) (pow_ne_zero _ alpha_ne))

theorem jets_dvd {n D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (f g : Fin l → ℂ)
    (hj : ∀ h : Fin D, (∑ i, ι (jet l 0 c h i.val) * f i) +
      (∑ i, ι (jet l n (star c) h i.val) * g i) = 0) :
    (X-C α)^D ∣ block f + C (twist n c) * X^n * block g := by
  have tc : ι c * α^n * twist n c = ι (star c) := by
    apply mul_div_cancel₀
    exact mul_ne_zero ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc)
      (pow_ne_zero _ alpha_ne)
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro h hh
  rw [map_add,mul_assoc,taylor_mul,taylor_C,coeff_add,coeff_C_mul]
  have a := jet_sum 0 c h f
  rw [pow_zero,mul_one,pow_zero,one_mul] at a
  have b := jet_sum n (star c) h g
  have e := congrArg (· * α^n) (hj ⟨h,hh⟩)
  change ((_ + _) * α^n) = 0 * α^n at e
  simp only [add_mul,a,b,zero_mul] at e
  rw [← tc] at e
  have h1 : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc
  have h2 := pibar_ne
  have h3 := alpha_ne
  apply mul_left_cancel₀ (show ι (star J)^(l-1) * ι c * α^h * α^n ≠ 0 by positivity)
  rw [mul_zero]
  linear_combination e

abbrev Col (l : ℕ) := Fin l ⊕ Fin l
abbrev Row (k D : ℕ) := Fin (2*k) ⊕ Fin D

def mat (n l k D : ℕ) (c : GaussianInt) : Matrix (Row k D) (Col l) GaussianInt :=
  Matrix.of fun r i => match r,i with
    | .inl h,.inl j => (remq k (0+j.val)).coeff h.val
    | .inl h,.inr j => (remq k (n+j.val)).coeff h.val
    | .inr h,.inl j => jet l 0 c h.val j.val
    | .inr h,.inr j => jet l n (star c) h.val j.val


theorem mat_inj {n k D : ℕ} {c : GaussianInt} (hc : c ≠ 0)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D)
    (v : Col l → ℂ) (hv : ((mat n l k D c).map ι).mulVec v = 0) : v = 0 := by
  let f : Fin l → ℂ := fun i => v (.inl i)
  let g : Fin l → ℂ := fun i => v (.inr i)
  have hq := blocks_dvd hk n f g (by
    intro j
    rw [remBlock_coeff,remBlock_coeff]
    have e := congrFun hv (.inl j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e)
  have ha : (X-C α)^D ∣ block f + C (twist n c) * X^n * block g := by
    apply jets_dvd hc
    intro j
    have e := congrFun hv (.inr j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e
  obtain ⟨hf,hg⟩ := inject_q (twist_ne n hc) hln (block_deg f hl) (block_deg g hl)
    hk hd hc' hq ha
  funext i
  cases i with
  | inl j => change f j = 0; rw [← block_coeff f j,hf,coeff_zero]
  | inr j => change g j = 0; rw [← block_coeff g j,hg,coeff_zero]

def idx : Col l → ℕ := Sum.elim Fin.val Fin.val

theorem deficit_sum (l d : ℕ) (hd : d ≤ l) :
    (∑ i : Col l, (d - idx i)) = d*(d+1) := by
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin l, (d - i.val)) + (∑ i : Fin l, (d - i.val)) = _
  rw [Fin.sum_univ_eq_sum_range]
  have e : ∑ i ∈ Finset.range l, (d-i) = ∑ i ∈ Finset.range d, (d-i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hd)
    intro i _ hi
    simp only [Finset.mem_range] at hi
    omega
  rw [e]
  have h : ∑ i ∈ Finset.range d, (d-i) = ∑ i ∈ Finset.range d, (i+1) := by
    rw [← Finset.sum_range_reflect (fun i => i+1) d]
    exact Finset.sum_congr rfl (fun i hi => by simp only [Finset.mem_range] at hi; omega)
  rw [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  have p := Finset.sum_range_id_mul_two d
  rw [Nat.mul_sub, Nat.mul_one] at p
  rw [Nat.mul_add, Nat.mul_one]
  have hsq := Nat.le_mul_self d
  omega


def fee (t : ℕ) := t * (t/2) - t/2*(t/2+1)

theorem exponent_bound (s : Finset (Col l)) (σ : Equiv.Perm (Col l)) :
    fee s.card ≤ ∑ i ∈ s, idx (σ i) := by
  let d := s.card/2
  have hd : d ≤ l := by
    have h := Finset.card_le_univ s
    simp [Col] at h
    omega
  have sm : (∑ i ∈ s, (d-idx (σ i))) ≤ d*(d+1) := by
    rw [← deficit_sum l d hd,← Equiv.sum_comp σ (fun j => d-idx j)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h : (∑ _i ∈ s, d) ≤ ∑ i ∈ s, (idx (σ i) + (d-idx (σ i))) :=
    Finset.sum_le_sum fun i _ => by omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at h
  exact Nat.sub_le_iff_le_add.mpr (h.trans (Nat.add_le_add_left sm _))

def mirror (l : ℕ) : Equiv.Perm (Col l) := Equiv.sumCongr Fin.revPerm Fin.revPerm

theorem idx_mirror (i : Col l) : idx (mirror l i) = l-1-idx i := by
  cases i with
  | inl j | inr j =>
    change j.rev.val = l-1-j.val
    rw [Fin.val_rev]
    omega

variable {n k D : ℕ}

def weighted : Row k D → Bool := Sum.elim (fun _ => false) (fun _ => true)

def selected (f : Col l ↪ Row k D) : Finset (Col l) :=
  Finset.univ.filter fun j => weighted (f j)

theorem mat_cell (c : GaussianInt) (r : Row k D) (i : Col l)
    (h : weighted r = true) :
    J^(idx i) * star J^(idx (mirror l i)) ∣ mat n l k D c r i := by
  rw [idx_mirror]
  cases r with
  | inl j => contradiction
  | inr j =>
    cases i <;> exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem det_factor (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17 : GaussianInt)^fee (selected f).card ∣ ((mat n l k D c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let s := selected f
  let A := mat n l k D c
  rw [← Equiv.prod_comp σ.symm (fun i => ((mat n l k D c).submatrix f id) (σ i) i)]
  simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ s))
  have h : (∏ j ∈ s, J^(idx (σ.symm j)) * star J^(idx (mirror l (σ.symm j)))) ∣
      ∏ j ∈ s, A (f j) (σ.symm j) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    exact mat_cell _ _ _ (Finset.mem_filter.mp hj).2
  apply dvd_trans _ h
  rw [← pi_star,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  exact mul_dvd_mul (pow_dvd_pow _ (exponent_bound s σ.symm))
    (pow_dvd_pow _ (exponent_bound s (σ.symm.trans (mirror l))))


theorem det_bound (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D c).submatrix f id).det ≠ 0) :
    (17:ℝ)^fee (selected f).card ≤ mag ((mat n l k D c).submatrix f id).det := by
  obtain ⟨a,ha⟩ := det_factor n c f
  have na : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    exact ne ha
  rw [ha,mag_mul]
  have g (m : ℕ) : mag (17^m) = (17:ℝ)^m := by
    have h17 : GaussianInt.toComplex 17 = (17:ℂ) := by exact map_ofNat _ _
    rw [mag,map_pow,norm_pow,h17]
    norm_num
  rw [g]
  exact le_mul_of_one_le_right (by positivity) (mag_lb na)

theorem large_minor (n : ℕ) {c : GaussianInt} (hc : c ≠ 0)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, (17:ℝ)^fee (selected f).card ≤
      mag ((mat n l k D c).submatrix f id).det := by
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj hc hl hln hk hd hc')
  exact ⟨f,det_bound n c f hf⟩

theorem no_short_from_minors (n : ℕ) {c : GaussianInt}
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D)
    (small : ∀ f : Col l ↪ Row k D, mag ((mat n l k D c).submatrix f id).det <
      (17:ℝ)^fee (selected f).card) : ¬Short n c := by
  intro sc
  have ne : c ≠ 0 := by
    intro e
    have := sc.1
    simp [e] at this
  obtain ⟨f,hf⟩ := large_minor n ne hl hln hk hd hc'
  exact (small f).not_ge hf




end
end OMA.A274721.Interpolation

namespace OMA.A274721.Interpolation
noncomputable section
open Polynomial ComplexConjugate
variable {l k D n : ℕ}

def entry (e h : ℕ) : ℂ := α^e * (e.choose h : ℂ)

def model (n l k D : ℕ) : Matrix (Row k D) (Col l) ℂ[X] :=
  Matrix.of fun r i => match r,i with
    | .inl h,.inl j => C (ι ((remq k (0+j.val)).coeff h.val))
    | .inl h,.inr j => C (ι ((remq k (n+j.val)).coeff h.val))
    | .inr h,.inl j => C (entry j.val h.val)
    | .inr h,.inr j => C (entry (n+j.val) h.val) * (1+X)

theorem cell_deg (r : Row k D) (i : Col l) :
    (model n l k D r i).natDegree ≤ if weighted r then 1 else 0 := by
  cases r <;> cases i <;> simp [model,weighted]
  compute_degree!

def minorPoly (n : ℕ) (f : Col l ↪ Row k D) : ℂ[X] :=
  ((model n l k D).submatrix f id).det

theorem minor_deg (n : ℕ) (f : Col l ↪ Row k D) :
    (minorPoly n f).natDegree ≤ (selected f).card := by
  rw [minorPoly,Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h : (∑ i, if weighted (f (σ i)) then (1:ℕ) else 0) = (selected f).card := by
    rw [Equiv.sum_comp σ (fun j => if weighted (f j) then (1:ℕ) else 0)]
    simp [Finset.sum_boole,selected]
  apply natDegree_mul_le.trans
  rw [natDegree_intCast,zero_add]
  apply (natDegree_prod_le _ _).trans
  rw [← h]
  exact Finset.sum_le_sum fun _ _ => cell_deg _ _

def delta (n : ℕ) (c : GaussianInt) := twist n c - 1

theorem jet_scale (i : Fin l) (h : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
    ι (jet l n (star c) h i.val) =
      (ι (star J)^(l-1) * ι c) * (entry (n+i.val) h * (1+delta n c)) := by
  rw [entry,delta,add_sub_cancel,twist,jet]
  simp only [map_mul,map_pow,map_natCast,pow_add]
  have he : ι (star J)^(l-1) = ι (star J)^(l-1-i.val) * ι (star J)^i.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he]
  have hn : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc
  have := alpha_ne
  have := pi_ne
  have := pibar_ne
  unfold α
  rw [div_pow,div_pow]
  field_simp


theorem jet_scale_base (i : Fin l) (h : ℕ) (c : GaussianInt) :
    ι (jet l 0 c h i.val) =
      (ι (star J)^(l-1) * ι c) * entry i.val h := by
  have he : ι (star J)^(l-1) = ι (star J)^(l-1-i.val) * ι (star J)^i.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [jet,entry,he,α,div_pow]
  simp only [map_mul,map_pow,map_natCast,zero_add]
  have := pibar_ne
  field_simp

theorem cell_scale {c : GaussianInt} (hc : c ≠ 0) (r : Row k D) (i : Col l) :
    ι (mat n l k D c r i) =
    (if weighted r then ι (star J)^(l-1) * ι c else 1) *
      (model n l k D r i).eval (delta n c) := by
  cases r with
  | inl h => cases i <;> simp [mat,model,weighted]
  | inr h =>
    cases i with
    | inl j => simpa [mat,model,weighted] using jet_scale_base j h.val c
    | inr j => simpa [mat,model,weighted] using jet_scale (n:=n) j h.val hc

theorem minor_scale (n : ℕ) (f : Col l ↪ Row k D) {c : GaussianInt} (hc : c ≠ 0) :
    ι ((mat n l k D c).submatrix f id).det =
      (ι (star J)^(l-1) * ι c)^(selected f).card * (minorPoly n f).eval (delta n c) := by
  let u : Col l → ℂ := fun i => if weighted (f i) then ι (star J)^(l-1) * ι c else 1
  have hu : ∏ i, u i = (ι (star J)^(l-1) * ι c)^(selected f).card := by
    rw [← Finset.prod_const,selected,Finset.prod_filter]
  rw [← hu,minorPoly,← coe_evalRingHom, RingHom.map_det, RingHom.map_det,← Matrix.det_mul_column]
  congr 1
  ext i j : 1
  exact cell_scale hc _ _

theorem delta_identity (n : ℕ) {c : GaussianInt} (h : (J^n*c).im = -1) :
    delta n c * ι (J^n*c) = 2 * Complex.I := by
  have ne : c ≠ 0 := by
    intro e
    have := h
    simp [e] at this
  have hn : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr ne
  have he : star (J^n*c) - J^n*c = 2*I := by
    have hh := h
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_star,
      Zsqrtd.im_star,hh] <;> norm_num [I]
  have e := congrArg ι he
  rw [map_sub,star_mul,star_pow,map_mul,map_mul,map_pow,map_pow,map_mul,map_I,map_ofNat] at e
  rw [← e,delta,twist,α,map_mul,map_pow,div_pow]
  have hp := pi_ne
  have hb := pibar_ne
  field_simp


theorem length_bound {c : GaussianInt} (h : Short n c) (hn : 1 < n) :
    ‖ι (J^n*c)‖ ≤ (5:ℝ)^n := by
  have he : (J^n*c).norm.natAbs ≤ (5^n)^2 := by
    rw [Zsqrtd.norm_mul,norm_power,Int.natAbs_mul,Int.natAbs_pow]
    exact h.2.2.trans (Nat.pow_le_pow_left (limit_spec hn).1.le 2)
  have e : ‖ι (J^n*c)‖^2 ≤ ((5:ℝ)^n)^2 := by
    change mag (J^n*c)^2 ≤ _
    rw [mag_sq,← GaussianInt.abs_natCast_norm]
    exact_mod_cast he
  exact le_of_sq_le_sq e (by positivity)

theorem length_star : ‖ι (star J)‖ = ‖ι J‖ := by
  change ‖((star J : GaussianInt) : ℂ)‖ = _
  rw [GaussianInt.toComplex_star,Complex.norm_conj]

theorem length_eq : ‖ι J‖ = Real.sqrt 17 := by
  rw [← Real.sqrt_sq (norm_nonneg (ι J))]
  change Real.sqrt (mag J ^ 2) = _
  rw [mag_sq,show J.norm = 17 by decide]
  norm_num

def weight (P : ℂ[X]) (t n : ℕ) : ℝ :=
   ∑ s ∈ Finset.range (t+1), ‖P.coeff s‖ * 2^s * ((5:ℝ)^n)^(t-s)

theorem weight_bound {P : ℂ[X]} {t : ℕ} (hd : P.natDegree ≤ t)
    {B : ℝ} {z : ℂ} (hb : 0 ≤ B) (hb' : B ≤ (5:ℝ)^n) (hz : ‖z‖ * B = 2) :
    ‖P.eval z‖ * B^t ≤ weight P t n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hb t)).trans
  rw [Finset.sum_mul,weight]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul,norm_pow]
  calc
    _ = ‖P.coeff i‖ * (‖z‖ * B)^i * B^(t-i) := by
      rw [mul_pow,mul_assoc,mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le hi']
    _ ≤ _ := by rw [hz]; gcongr

def bound (n : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (Real.sqrt 17 ^ (l-1))^(selected f).card *
    weight (minorPoly n f) (selected f).card n

theorem minor_upper (f : Col l ↪ Row k D) {c : GaussianInt} (h : Short n c) (hn : 1 < n) :
    mag ((mat n l k D c).submatrix f id).det * (Real.sqrt 17 ^ n)^(selected f).card ≤
      bound n f := by
  have ne : c ≠ 0 := by
    intro e
    have := h.1
    simp [e] at this
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h.1)
  simp only [norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one] at b
  have hh := weight_bound (minor_deg n f) (norm_nonneg _) (length_bound h hn) b
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq] at hh
  unfold mag
  change ‖ι _‖ * _ ≤ _
  rw [minor_scale n f ne,norm_mul,norm_pow,norm_mul,norm_pow,length_star,length_eq,bound]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by rw [mul_pow,mul_pow]; ring)


theorem necessary_minor {c : GaussianInt} (h : Short n c) (hn : 1 < n)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, (17:ℝ)^fee (selected f).card *
      (Real.sqrt 17 ^ n)^(selected f).card ≤ bound n f := by
  have ne : c ≠ 0 := by
    intro e
    have := h.1
    simp [e] at this
  obtain ⟨f,hf⟩ := large_minor n ne hl hln hk hd hc'
  exact ⟨f,(mul_le_mul_of_nonneg_right hf (by positivity)).trans (minor_upper f h hn)⟩

def Good (n l k D : ℕ) : Prop :=
  0 < l ∧ l ≤ n ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, bound n f < (17:ℝ)^fee (selected f).card *
      (Real.sqrt 17 ^ n)^(selected f).card

theorem no_exception (hn : 1 < n) (hg : Good n l k D) : ¬Exception n := by
  rintro e
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨hl,hln,hk,hd,hcount,h⟩ := hg
  obtain ⟨f,hf⟩ := necessary_minor hc hn hl hln hk hd hcount
  exact (h f).not_ge hf

open OMA.S_oeis_a274721

theorem from_interpolation (cover : ∀ n : ℕ, 105000000 < n → ∃ l k D, Good n l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra h
  have e : Exception n := ⟨hn,h⟩
  obtain ⟨l,k,D,p⟩ := cover n (exception_large e)
  exact no_exception hn p e

end
end OMA.A274721.Interpolation


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation Polynomial ComplexConjugate
def A₀ := α^1821
def d := A₀ - 1
theorem norm_pi : ‖ι J‖ ^ 2 = 17 := by
  rw [length_eq, Real.sq_sqrt (by norm_num)]
theorem norm_alpha : ‖α‖ = 1 := by
  rw [α,norm_div,length_star,div_self (norm_ne_zero_iff.mpr pi_ne)]
theorem unit_a : ‖A₀‖ = 1 := by rw [A₀,norm_pow,norm_alpha,one_pow]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem return_calc :
    let z := J^1821 - star J^1821
    (17:ℤ)^1821 ≤ 65536^2*z.norm ∧ 44000^2*z.norm ≤ 17^1821 := by
  decide +kernel

theorem return_est : (1:ℝ) ≤ 65536*‖d‖ ∧ 44000*‖d‖ ≤ 1 := by
  have h := return_calc
  let z := J^1821 - star J^1821
  have h' : (17:ℝ)^1821 ≤ 65536^2*(z.norm:ℝ) ∧
      (44000:ℝ)^2*(z.norm:ℝ) ≤ 17^1821 := by
        have cast (x y : ℤ) (g : x ≤ 65536^2*y ∧ 44000^2*y ≤ x) :
            (x:ℝ) ≤ 65536^2*(y:ℝ) ∧ (44000:ℝ)^2*(y:ℝ) ≤ (x:ℝ) := by exact_mod_cast g
        simpa only [Int.cast_pow,Int.cast_ofNat] using cast (17^1821) z.norm h
  have e : z.norm = ‖d‖^2 * (17:ℝ)^1821 := by
    have e' : ι z = d * ι (star J)^1821 := by
      rw [show z = _ from rfl,map_sub,map_pow,map_pow,d,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 1821,
      pow_mul,norm_pi]
  rw [e,← mul_assoc,← mul_assoc] at h'
  have p : (0:ℝ)<17^1821 := by positivity
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (le_mul_iff_one_le_left p).mp h'.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (mul_le_iff_le_one_left p).mp h'.2
theorem d_ne : d ≠ 0 := by
  intro h
  have e := return_est.1
  norm_num [h] at e

theorem a_ne : A₀ ≠ 0 := norm_pos_iff.mp (by rw [unit_a]; norm_num)

theorem a_one : A₀ ≠ 1 := sub_ne_zero.mp d_ne

theorem norm_short {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) : c ≠ 0 := by
  intro e
  have := h
  simp [e] at this

theorem norm_w {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) : ‖twist n c‖ = 1 := by
  have e : ι (star c) = conj (ι c) := GaussianInt.toComplex_star c
  rw [twist,e,norm_div,Complex.norm_conj,norm_mul,norm_pow,norm_alpha,one_pow,mul_one,
    div_self (norm_ne_zero_iff.mpr ((map_ne_zero_iff ι
      GaussianInt.toComplex_injective).mpr (norm_short h)))]

theorem diff_w {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) :
    ‖twist n c - 1‖ * 4^n ≤ 2 := by
  have e := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h)
  simp only [delta,norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,
    norm_pow] at e
  refine le_trans ?_ (le_of_eq e)
  have h1 : 1 ≤ ‖ι c‖ := mag_lb (norm_short h)
  have h2 : 4 ≤ ‖ι J‖ := by nlinarith [norm_pi,norm_nonneg (ι J)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) h2 n).trans
    (le_mul_of_one_le_right (by positivity) h1)) (norm_nonneg _)

theorem diff_pow (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j - 1‖ ≤ j * ‖z-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show z^j*z-1 = (z^j-1)*z + (z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ih _

theorem tiny {K n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1)
    (hk : 7 ≤ K) (hn : 14*K ≤ n) {j : ℕ} (hj : j < 1900) :
    ‖twist n c ^ j - 1‖ * 4^(13*K) ≤ 1 := by
  have e : (j:ℝ) * 2 ≤ 4^K := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk)
    have : (j:ℝ) < 1900 := by exact_mod_cast hj
    linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^K by positivity)
  rw [one_mul,mul_assoc,← pow_add,show 13*K+K=14*K by omega]
  calc
    _ ≤ ((j:ℝ)*‖twist n c - 1‖)*4^n := by
      exact mul_le_mul (diff_pow _ (norm_w h) _) (pow_le_pow_right₀ (by norm_num) hn)
        (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (diff_w h)
      (by positivity : (0:ℝ) ≤ j)).trans e


def bin (t h : ℕ) : ℂ := t.choose h
def shift (K t h : ℕ) : ℂ := Ring.choose ((t:ℂ)-K) h

theorem shift_zero (K t : ℕ) : shift K t 0 = 1 := Ring.choose_zero_right _

theorem shift_high {K t : ℕ} (ht : K ≤ t) (h : ℕ) :
    shift K t h = bin (t-K) h := by
  unfold shift bin
  rw [← Nat.cast_sub ht,Ring.choose_natCast]

theorem shift_vand (K t h : ℕ) :
    ∑ a ∈ Finset.range (h+1), shift K 0 (h-a) * bin t a = shift K t h := by
  have e := Ring.add_choose_eq h (Commute.all (t:ℂ) (-(K:ℂ)))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (t:ℂ) a * Ring.choose (-(K:ℂ)) b) h] at e
  simp only [Ring.choose_natCast] at e
  unfold shift bin
  simp only [Nat.cast_zero,zero_add,sub_eq_add_neg]
  rw [e]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem shift_bound {K a : ℕ} (hk : 0 < K) (ha : a ≤ K) :
    ‖shift K 0 a‖ ≤ (4:ℝ)^K := by
  rw [shift,Nat.cast_zero,zero_sub,Ring.choose_neg]
  have e : (K:ℂ)+a-1 = ↑(K+a-1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ K+a),Nat.cast_add,Nat.cast_one]
  rw [e,Ring.choose_natCast]
  have h : (K+a-1).choose a ≤ 4^K := by
    apply (Nat.choose_le_two_pow _ _).trans
    rw [show 4=(2:ℕ)^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rcases Int.units_eq_one_or (a:ℤ).negOnePow with r|r <;>
    rw [r] <;> simp <;> exact_mod_cast h


end
end OMA.A274721.Near


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation

def M (K : ℕ) : ℝ := (5/2:ℝ)^K
def U (K : ℕ) : ℝ := (101/100:ℝ)^K
def v : ℝ := 16*‖d‖

theorem M_pos (K : ℕ) : 0 < M K := by unfold M; positivity
theorem U_ge (K : ℕ) : 1 ≤ U K := one_le_pow₀ (by norm_num)
theorem v_pos : 0 < v := mul_pos (by norm_num) (norm_pos_iff.mpr d_ne)
theorem v_up : v * 102 ≤ 1/2 := by unfold v; linarith [return_est.2]
theorem v_low : 1 ≤ (4:ℝ)^6 * v := by unfold v; linarith [return_est.1]

theorem bin_major (e t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖bin e t‖ * r^t ≤ (r+1)^e := by
  by_cases ht : t ≤ e
  · rw [add_pow]
    have h := Finset.single_le_sum
      (f:=fun j => r^j * (1:ℝ)^(e-j) * (e.choose j:ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
    rw [bin,Complex.norm_natCast,mul_comm]
    simpa only [one_pow,mul_one] using h
  · rw [bin,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,norm_zero,zero_mul]
    positivity

variable {K e h : ℕ}

theorem bin_bound (he : e ≤ 15*K) (t : ℕ) : ‖bin e t‖ ≤ M K * 16^t := by
  have b := bin_major e t (show 0 ≤ (1/16:ℝ) by norm_num)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((16:ℝ)⁻¹+1)^(15*K) := pow_le_pow_right₀ (by norm_num) he
    _ ≤ M K := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem high_bound (hh : h ≤ K) (u : ℕ) : ‖bin (h+u) h‖ ≤ U K * 102^u := by
  have H := bin_major (h+u) h (show (0:ℝ) ≤ 101 by norm_num)
  rw [show (101:ℝ)+1 = 102 by norm_num,pow_add] at H
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<101^h)
  refine H.trans ?_
  rw [mul_right_comm (U K)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← div_le_iff₀ (by positivity),← div_pow]
  exact (pow_le_pow_left₀ (by positivity) (by norm_num : (102/101:ℝ)≤101/100) h).trans
    (pow_le_pow_right₀ (by norm_num) hh)

theorem half_geom (m : ℕ) : ∑ i ∈ Finset.range m, (1/2:ℝ)^i ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ',← Finset.mul_sum]
    linarith

def term (K e h t : ℕ) := shift K t h * d^t * bin e t

theorem term_high (he : e ≤ 15*K) (hh : h ≤ K) (u : ℕ) :
    ‖term K e h (K+h+u)‖ ≤ M K * U K * v^(K+h) * (1/2:ℝ)^u := by
  rw [term,shift_high (by omega : K ≤ K+h+u),show K+h+u-K=h+u by omega,
    norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ U K * 102^u * ‖d‖^(K+h+u) * (M K * 16^(K+h+u)) := by
      have := M_pos K
      have := U_ge K
      gcongr
      · exact high_bound hh _
      · exact bin_bound he _
    _ = M K * U K * v^(K+h) * (v * 102)^u := by
      rw [v,pow_add _ (K+h),pow_add _ (K+h)]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      have := M_pos K
      have := U_ge K
      have := v_pos
      gcongr
      exact v_up


def totalTerm (K e h : ℕ) := ∑ t ∈ Finset.range (e+1), term K e h t
def firstTerm (K e h : ℕ) := ∑ t ∈ Finset.range K, term K e h t

theorem tail_identity (K e h : ℕ) :
    totalTerm K e h - firstTerm K e h =
      ∑ i ∈ Finset.range (e+1), term K e h (K+h+i) := by
  have a : totalTerm K e h = ∑ t ∈ Finset.range (K+h+(e+1)), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t _ ht
    simp only [Finset.mem_range] at ht
    simp [term,bin,Nat.choose_eq_zero_of_lt (by omega : e<t)]
  have b : firstTerm K e h = ∑ t ∈ Finset.range (K+h), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t ht ht'
    simp only [Finset.mem_range] at ht ht'
    rw [term,shift_high (by omega),bin,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [a,b,Finset.sum_range_add _ (K+h),add_sub_cancel_left]

theorem tail_bound (he : e ≤ 15*K) (hh : h ≤ K) :
    ‖totalTerm K e h - firstTerm K e h‖ ≤ 2 * M K * U K * v^(K+h) := by
  rw [tail_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (e+1)) (fun u _ => term_high he hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos K
  have := U_ge K
  have := v_pos
  exact (mul_le_mul_of_nonneg_left (half_geom (e+1)) (by positivity)).trans_eq (by ring)

theorem expand_bin (e a : ℕ) :
    (d/A₀)^a * (A₀^e * bin e a) =
    ∑ t ∈ Finset.range (e+1), bin t a * d^t * bin e t := by
  by_cases h : a ≤ e
  · have eq : (d/A₀)^a * (A₀^e * bin e a) = d^a * bin e a * A₀^(e-a) := by
      rw [div_pow,show A₀^e = A₀^a * A₀^(e-a) by rw [← pow_add,Nat.add_sub_of_le h]]
      have := a_ne
      field_simp
    have first : ∑ t ∈ Finset.range a, bin t a * d^t * bin e t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp [bin,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp ht)]
    rw [eq,show e+1=a+(e-a+1) by omega,Finset.sum_range_add,first,zero_add]
    rw [show A₀^(e-a) = (d+1)^(e-a) by rw [d,sub_add_cancel],add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have b : bin e (a+j)*bin (a+j) a = bin e a * bin (e-a) j := by
      unfold bin
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n:=e) (s:=a) (k:=a+j) (by omega)) :
        e.choose (a+j)*(a+j).choose a = e.choose a*(e-a).choose j)
    rw [one_pow,mul_one,pow_add]
    unfold bin at *
    linear_combination -(d^a * d^j) * b
  · have a' : e < a := by omega
    rw [bin,Nat.choose_eq_zero_of_lt a',Nat.cast_zero,mul_zero,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    have := Finset.mem_range.mp ht
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : t<a)]

def factor (K h a : ℕ) := shift K 0 (h-a) * (d/A₀)^a

theorem total_identity (K e h : ℕ) :
    ∑ a ∈ Finset.range (h+1), factor K h a * (A₀^e * bin e a) = totalTerm K e h := by
  simp only [factor,mul_assoc (shift K 0 _),expand_bin,Finset.mul_sum]
  rw [Finset.sum_comm,totalTerm]
  apply Finset.sum_congr rfl
  intro t _
  rw [term,← shift_vand,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem factor_bound (he : e ≤ 15*K) (hk : 0 < K) (hh : h ≤ K)
    (a : ℕ) :
    ‖factor K h a * (A₀^e * bin e a)‖ ≤ 4^K * M K * (1/2:ℝ)^a := by
  rw [factor,norm_mul,norm_mul,norm_pow,norm_div,norm_mul,norm_pow,unit_a,one_pow,
    div_one,one_mul]
  have := M_pos K
  calc
    _ ≤ (4:ℝ)^K * ‖d‖^a * (M K * 16^a) := by
      gcongr
      · exact shift_bound hk (by omega)
      · exact bin_bound he _
    _ = 4^K * M K * v^a := by rw [v,mul_pow]; ring
    _ ≤ _ := by
      have := v_pos
      gcongr
      linarith [v_up]

theorem total_bound (he : e ≤ 15*K) (hk : 0 < K) (hh : h ≤ K) :
    ‖totalTerm K e h‖ ≤ 2 * 4^K * M K := by
  rw [← total_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (h+1)) (fun u _ =>
    factor_bound he hk hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos K
  exact (mul_le_mul_of_nonneg_left (half_geom (h+1)) (by positivity)).trans_eq (by ring)

theorem error_scale {t : ℝ} (ht : t * 4^(13*K) ≤ 1) (hh : h ≤ K) :
    t * 4^K ≤ v^(K+h) := by
  have hv := v_pos
  have hv' : v ≤ 1 := by linarith [v_up]
  calc
    _ ≤ v^(2*K) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^(12*K) by positivity)
      rw [mul_assoc,← pow_add,show K+12*K=13*K by omega,
        show 12*K=6*(2*K) by omega,pow_mul _ 6,← mul_pow,mul_comm v]
      exact ht.trans (one_le_pow₀ v_low)
    _ ≤ _ := pow_le_pow_of_le_one hv.le hv' (by omega)

def tailSize (K h : ℕ) : ℝ := 4 * M K * U K * v^(K+h)

theorem combined_bound {n j : ℕ} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (he : e ≤ 15*K) (hk : 7 ≤ K) (hn : 14*K ≤ n) (hh : h ≤ K) (hj : j < 1900) :
    ‖twist n c ^ j * totalTerm K e h - firstTerm K e h‖ ≤ tailSize K h := by
  rw [show twist n c ^ j * totalTerm K e h - firstTerm K e h =
    (twist n c ^ j - 1) * totalTerm K e h + (totalTerm K e h - firstTerm K e h) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have e1 := error_scale (tiny sc hk hn hj) hh
  have hM := M_pos K
  have hU := U_ge K
  have hv := v_pos
  have e2 : ‖twist n c ^ j - 1‖ * ‖totalTerm K e h‖ ≤ 2 * M K * U K * v^(K+h) := by
    calc
      _ ≤ ‖twist n c ^ j - 1‖ * (2 * 4^K * M K) :=
        mul_le_mul_of_nonneg_left (total_bound he (by omega) hh) (norm_nonneg _)
      _ = 2 * M K * (‖twist n c ^ j - 1‖ * 4^K) := by ring
      _ ≤ 2 * M K * v^(K+h) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU) (by positivity)
  unfold tailSize
  exact (add_le_add e2 (tail_bound he hh)).trans_eq (by ring)

end
end OMA.A274721.Near


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation Polynomial

variable {K n : ℕ}

def poly (x : Fin K → ℂ) : ℂ[X] :=
  ∑ h, C (x h / (h.val.factorial:ℂ)) * descPochhammer ℂ h.val

theorem poly_deg (x : Fin K → ℂ) (hk : 0 < K) : (poly x).natDegree < K := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hk (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  omega

theorem poly_eval (x : Fin K → ℂ) (e : ℕ) :
    (poly x).eval (e:ℂ) = ∑ h, bin e h.val * x h := by
  rw [poly,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,bin]
  have f : (i.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
  field_simp

theorem poly_inj (x : Fin K → ℂ) (z : poly x = 0) : x = 0 := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h := poly_eval x j.val
    rw [z,eval_zero,Finset.sum_eq_single j] at h
    · simpa [bin] using h.symm
    · intro i _ e
      rcases lt_or_gt_of_ne e with r|r
      · rw [ih i r,Pi.zero_apply,mul_zero]
      · simp [bin,Nat.choose_eq_zero_of_lt (show j.val < i.val from r)]
    · simp

abbrev Lines (K : ℕ) := Fin 1900 × Fin (K/920+1)
abbrev Steps (K : ℕ) := Fin 1900 × Fin (K/920)

def start (n j : ℕ) := (n*j+1820)/1821
def arg (n : ℕ) (r : Lines K) := start n r.1.val + r.2.val
def base (s : Steps K) : Lines K := (s.1,s.2.castSucc)
def nextLine (s : Steps K) : Lines K := (s.1,s.2.succ)
def remExp (n : ℕ) (r : Lines K) := 1821 * arg n r - n*r.1.val

theorem arg_step (s : Steps K) (n : ℕ) : arg n (nextLine s) = arg n (base s) + 1 := by
  simp [arg,nextLine,base,add_assoc]

theorem arg_bounds (n : ℕ) (r : Lines K) (hk : 100000 ≤ K) :
    n*r.1.val ≤ 1821*arg n r ∧ 1821*arg n r ≤ n*r.1.val+2*K := by
  unfold arg start
  omega

theorem arg_upper (r : Lines K) (hk : 100000 ≤ K) (hn : n/14 = K) : arg n r ≤ 15*K := by
  have a := (arg_bounds n r hk).2
  have b := Nat.mul_le_mul_left n (show r.1.val ≤ 1900 by omega)
  omega

theorem arg_mono (hk : 100000 ≤ K) (hn : 14*K ≤ n) {r s : Lines K}
    (h : r.1 < s.1) : arg n r < arg n s := by
  have a := (arg_bounds n r hk).2
  have b := (arg_bounds n s hk).1
  have q := Nat.mul_le_mul_left n (show r.1.val+1 ≤ s.1.val from h)
  rw [Nat.mul_add,Nat.mul_one] at q
  omega

theorem arg_inj (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    Function.Injective (arg (K:=K) n) := by
  intro r s he
  have a : r.1 = s.1 := by
    rcases lt_trichotomy r.1 s.1 with h|h|h
    · exact False.elim ((arg_mono hk hn h).ne he)
    · exact h
    · exact False.elim ((arg_mono hk hn h).ne he.symm)
  unfold arg at he
  rw [a] at he
  exact Prod.ext a (Fin.ext (Nat.add_left_cancel he))

theorem nodes_inj (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    Function.Injective (fun s : Steps K => (arg n (base s) : ℂ)) := by
  intro r s h
  change (arg n (base r):ℂ) = arg n (base s) at h
  have p := arg_inj hk hn (show arg n (base r) = arg n (base s) by exact_mod_cast h)
  have hh := congrArg Prod.fst p
  have hh2 := congrArg (fun t : Lines K => t.2.val) p
  exact Prod.ext hh (Fin.ext hh2)

theorem many_steps (hk : 100000 ≤ K) : 2*K < Fintype.card (Steps K) := by
  simp only [Steps,Fintype.card_prod,Fintype.card_fin]
  omega


def osc (n : ℕ) (c : GaussianInt) (r : Lines K) : ℂ := A₀^arg n r * twist n c ^ r.1.val

theorem osc_step (n : ℕ) (c : GaussianInt) (s : Steps K) :
    osc n c (nextLine s) = A₀ * osc n c (base s) := by
  rw [osc,osc,arg_step,pow_succ',mul_assoc]
  rfl

theorem osc_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (r : Lines K) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n (norm_short sc)))

def cross (F G : ℂ[X]) : ℂ[X] :=
  taylor 1 F * G - C A₀ * (F * taylor 1 G)

theorem cross_zero {F G : ℂ[X]} (eq : cross F G = 0) : F = 0 ∨ G = 0 := by
  rw [cross,sub_eq_zero] at eq
  have e := congrArg leadingCoeff eq
  simp only [leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_C] at e
  by_contra! h
  have hm : F.leadingCoeff * G.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr h.1) (leadingCoeff_ne_zero.mpr h.2)
  exact a_one (mul_right_cancel₀ hm (e.symm.trans (one_mul _).symm))

theorem cross_degree {F G : ℂ[X]} (hf : F.natDegree < K) (hg : G.natDegree < K) :
    (cross F G).natDegree ≤ 2*K := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n) (hf : F.natDegree < K) (hg : G.natDegree < K)
    (rel : ∀ r : Lines K, F.eval (arg n r : ℂ) + osc n c r * G.eval (arg n r : ℂ) = 0) :
    F = 0 ∧ G = 0 := by
  have z : cross F G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) _
      ((cross_degree hf hg).trans_lt (many_steps hk))
    intro s
    rw [cross,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,taylor_eval,taylor_eval]
    have e := rel (nextLine s)
    rw [osc_step,arg_step,Nat.cast_succ] at e
    linear_combination (G.eval (arg n (base s):ℂ)) * e -
      (A₀ * G.eval ((arg n (base s):ℂ)+1)) * rel (base s)
  rcases cross_zero z with f|g
  · refine ⟨f,eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega)⟩
    intro s
    simpa only [f,eval_zero,zero_add,mul_eq_zero,osc_ne sc,false_or] using rel (base s)
  · refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega),g⟩
    intro s
    simpa only [g,eval_zero,mul_zero,add_zero] using rel (base s)


def den (K : ℕ) (c : GaussianInt) := (star J)^(2*K) * c^1900

def numerator (n : ℕ) (c : GaussianInt) (r : Lines K) :=
  J^remExp n r * (star J)^(2*K-remExp n r) * (star c)^r.1.val * c^(1900-r.1.val)

theorem num_id {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K) (r : Lines K) :
    ι (numerator n c r) = ι (den K c) * osc n c r := by
  obtain ⟨lo,up⟩ := arg_bounds n r hk
  have hr : remExp n r ≤ 2*K := by unfold remExp; omega
  have he : 1821 * arg n r = remExp n r + n*r.1.val := by unfold remExp; omega
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  simp only [numerator,den,osc,twist,A₀,← pow_mul α 1821,he,map_mul,map_pow,
    pow_add α,pow_mul α n,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(2*K) = ι (star J)^(2*K-remExp n r) * ι (star J)^(remExp n r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^1900 = ι c^(1900-r.1.val) * ι c^r.1.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [eq,eq']
  field_simp
  rw [α,div_pow]
  field_simp

def integral (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((arg n r).choose h.val : GaussianInt)
    | .inr h => numerator n c r * ((arg n r).choose h.val : GaussianInt)

def grid (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) ℂ :=
  Matrix.of fun r i => match i with
    | .inl h => bin (arg n r) h.val
    | .inr h => osc n c r * bin (arg n r) h.val

def scaleCol (c : GaussianInt) : Col K → ℂ := Sum.elim (fun _ => 1) (fun _ => ι (den K c))

theorem integral_scale {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K)
    (r : Lines K) (i : Col K) :
    ι (integral n K c r i) = scaleCol c i * grid n K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n)
    (x : Col K → ℂ) (hx : (grid n K c).mulVec x = 0) : x = 0 := by
  let a : Fin K → ℂ := fun i => x (.inl i)
  let b : Fin K → ℂ := fun i => x (.inr i)
  have rel : ∀ r : Lines K, (poly a).eval (arg n r : ℂ) +
      osc n c r * (poly b).eval (arg n r : ℂ) = 0 := by
    intro r
    rw [poly_eval,poly_eval,Finset.mul_sum]
    have e := congrFun hx r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,grid,
      Matrix.of_apply,mul_assoc,Pi.zero_apply] using e
  obtain ⟨ha,hb⟩ := no_relation sc hk hn (poly_deg a (by omega)) (poly_deg b (by omega)) rel
  funext j
  cases j with
  | inl i => exact congrFun (poly_inj a ha) i
  | inr i => exact congrFun (poly_inj b hb) i


theorem scale_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (i : Col K) :
    scaleCol c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den K _) ≠ 0
    rw [den,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ pibar_ne)
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        (norm_short sc)))

theorem integral_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n)
    (x : Col K → ℂ) (hx : ((integral n K c).map ι).mulVec x = 0) :
    x = 0 := by
  have a := grid_inj sc hk hn (fun i => scaleCol c i * x i) (by
    funext r
    have e := congrFun hx r
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,integral_scale sc hk] at e
    simp only [Matrix.mulVec,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    ring)
  funext i
  exact (mul_eq_zero.mp (congrFun a i)).resolve_left (scale_ne sc i)

theorem den_abs (K : ℕ) (c : GaussianInt) :
    ‖ι (den K c)‖ = 17^K * mag c ^ 1900 := by
  rw [den,map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,length_star,pow_mul,norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    ∃ f : Col K ↪ Lines K, 1 ≤ (17^K * mag c ^ 1900)^K *
      ‖((grid n K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  refine ⟨f, (mag_lb hf).trans_eq ?_⟩
  have u : ι.mapMatrix ((integral n K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol c j * ((grid n K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hk _ _
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs]

end
end OMA.A274721.Near


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation
variable {K n : ℕ}

def upper (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun a h => if a.val ≤ h.val then factor K h.val a.val else 0

def lower (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun t h => -(shift K t.val h.val * d^t.val)

def trMat (K : ℕ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.fromBlocks 1 (lower K) 0 (upper K)

theorem det_trMat (K : ℕ) : ‖(trMat K).det‖ = ∏ h : Fin K, ‖d‖^h.val := by
  have ht : (upper K).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    exact if_neg (not_le_of_gt hij)
  rw [trMat,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_of_isUpperTriangular ht,norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [upper,factor,shift_zero,unit_a]

theorem upper_act (K e : ℕ) (h : Fin K) (z : ℂ) :
    ∑ a : Fin K, (A₀^e * z * bin e a.val) * upper K a h =
      z * totalTerm K e h.val := by
  let g (a : ℕ) := if a ≤ h.val then factor K h.val a * (A₀^e * bin e a) else 0
  have e1 : ∑ a ∈ Finset.range K, g a = totalTerm K e h.val := by
    rw [← total_identity]
    have e2 : ∑ a ∈ Finset.range (h.val+1), g a = ∑ a ∈ Finset.range K, g a := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro a _ ha
      simp only [Finset.mem_range] at ha
      exact if_neg (by omega)
    rw [← e2]
    apply Finset.sum_congr rfl
    intro a ha
    exact if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  rw [← e1,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [upper,Matrix.of_apply,g]
  split <;> ring

theorem lower_act (K e : ℕ) (h : Fin K) :
    ∑ t : Fin K, bin e t.val * lower K t h = -firstTerm K e h.val := by
  rw [firstTerm,← Fin.sum_univ_eq_sum_range,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lower,Matrix.of_apply,term]
  ring

def sub (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) :=
  (grid n K c).submatrix f id

theorem left_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inl h) = bin (arg n (f i)) h.val := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,trMat,Matrix.one_apply,sub,grid]

theorem right_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inr h) =
      twist n c ^ (f i).1.val * totalTerm K (arg n (f i)) h.val -
        firstTerm K (arg n (f i)) h.val := by
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,trMat,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,sub,Matrix.submatrix_apply,id_eq,
    grid,Matrix.of_apply,osc,lower_act,upper_act]
  ring


theorem det_estimate {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ)
    (W : I → ℝ) (hb : ∀ i j, ‖B i j‖ ≤ W j) :
    ‖B.det‖ ≤ (Fintype.card I).factorial * ∏ j, W j := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, ∏ j, W j := by
      apply Finset.sum_le_sum
      intro σ _
      have es : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      rw [norm_mul,es,one_mul,norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb (σ i) i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

def widths (K : ℕ) : Col K → ℝ :=
  Sum.elim (fun i => M K * 16^i.val) (fun i => tailSize K i.val)

theorem width_bound {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K) (hn : n/14 = K)
    (f : Col K ↪ Lines K) (i j : Col K) : ‖(sub n c f * trMat K) i j‖ ≤ widths K j := by
  have he := arg_upper (f i) hk hn
  cases j with
  | inl h => rw [left_col]; exact bin_bound he h.val
  | inr h =>
    rw [right_col]
    exact combined_bound sc he (by omega) (by omega) (by omega) (f i).1.isLt

def coeffBase : ℝ := (5/2)^2 * (101/100) * (16*16/44000)

theorem width_product (K : ℕ) :
    ∏ j : Col K, widths K j ≤ (4*coeffBase^K)^K * ‖(trMat K).det‖ := by
  let S := ∑ h : Fin K, h.val
  have e : S*2 = K*(K-1) := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun j => j),Finset.sum_range_id_mul_two]
  have v1 : ∏ h : Fin K, (16:ℝ)^(h.val*2) ≤ (16^K)^K := by
    rw [Finset.prod_pow_eq_pow_sum,← Finset.sum_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    change S*2 ≤ _
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have vb : M K * M K * U K * v^K * 16^K ≤ coeffBase^K := by
    rw [M,U,← mul_pow,← mul_pow,← mul_pow,← mul_pow]
    have := v_pos
    apply pow_le_pow_left₀ (by positivity)
    unfold v coeffBase
    linarith [return_est.2]
  rw [det_trMat,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  let T := 4 * (M K * M K * U K * v^K)
  have id1 (h : Fin K) : widths K (.inl h) * widths K (.inr h) =
      T * 16^(h.val*2) * ‖d‖^h.val := by
    change M K * 16^h.val * tailSize K h.val = _
    rw [tailSize,pow_add,pow_mul]
    unfold T
    rw [show v^h.val = 16^h.val * ‖d‖^h.val from mul_pow _ _ _]
    ring
  simp only [id1,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : 0 ≤ T := by have := M_pos K; have := U_ge K; have := v_pos; unfold T; positivity
  apply (mul_le_mul_of_nonneg_left v1 (pow_nonneg ht K)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show T * 16^K = 4 * (M K * M K * U K * v^K * 16^K) by unfold T; ring]
  gcongr


theorem upper_grid {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K)
    (hn : n/14 = K) (f : Col K ↪ Lines K) :
    ‖(sub n c f).det‖ ≤ ((2*K).factorial:ℝ) * (4*coeffBase^K)^K := by
  have h := det_estimate _ _ (width_bound sc hk hn f)
  rw [Matrix.det_mul,norm_mul,show Fintype.card (Col K) = 2*K by simp [Col,two_mul]] at h
  have pos : 0 < ‖(trMat K).det‖ := by
    rw [det_trMat]
    apply Finset.prod_pos
    exact fun i _ => pow_pos (norm_pos_iff.mpr d_ne) _
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [mul_assoc _ _ ‖(trMat K).det‖]
  exact h.trans (mul_le_mul_of_nonneg_left (width_product K) (by positivity))

theorem factor_est (hk : 200 ≤ K) : 16 * (K:ℝ)^2 ≤ (11/10:ℝ)^K := by
  induction K, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (11/10:ℝ),Nat.cast_succ]
    have a : (200:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (by positivity : (0:ℝ) ≤ k)]

theorem total_est {z : ℝ} (hk : 100000 ≤ K) (hz : 0 ≤ z) (hc : z ≤ (6/5:ℝ)^K) :
    (17^K * z)^K * (((2*K).factorial:ℝ) * (4*coeffBase^K)^K) < 1 := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have hp : 0 < coeffBase := by unfold coeffBase; positivity
  have a : 0 < K := by omega
  calc
    _ ≤ (17^K * (6/5:ℝ)^K)^K * (((2*(K:ℝ))^2)^K * (4*coeffBase^K)^K) := by gcongr
    _ = (16 * (K:ℝ)^2 * (17*(6/5)*coeffBase)^K)^K := by
      rw [← mul_pow,← mul_pow,← mul_pow]
      congr 1
      simp only [mul_pow]
      ring
    _ ≤ ((11/10:ℝ)^K * (17*(6/5)*coeffBase)^K)^K := by
      have h := factor_est (show 200 ≤ K by omega)
      gcongr
    _ < 1 := by
      rw [← mul_pow,← pow_mul]
      exact pow_lt_one₀ (by positivity) (by unfold coeffBase; norm_num)
        (Nat.mul_ne_zero a.ne' a.ne')

theorem exponential {c : GaussianInt} (sc : (J^n*c).im = -1) (hn : 105000000 < n) :
    (6/5:ℝ)^(n/14) < mag c ^ 1900 := by
  let K := n/14
  have hk : 100000 ≤ K := by unfold K; omega
  obtain ⟨f,hf⟩ := lower_grid sc hk (by unfold K; omega)
  have b := upper_grid sc hk rfl f
  by_contra! hc
  have hm : 0 ≤ mag c := norm_nonneg _
  have e := total_est hk (pow_nonneg hm 1900) hc
  exact e.not_ge (hf.trans (mul_le_mul_of_nonneg_left b (by positivity)))

end
end OMA.A274721.Near


namespace OMA.A274721.Near
noncomputable section

theorem small_base : (100001 / 100000 : ℝ)^14250 < 6/5 := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -1/100001 by norm_num) 14250
  have e : (5/6:ℝ) < (100000/100001:ℝ)^14250 := by
    rw [show (100000/100001:ℝ) = 1 + (-1)/100001 by norm_num]
    apply lt_of_lt_of_le _ h
    norm_num
  have t := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<5/6) e
  rw [one_div,one_div,← inv_pow,inv_div,inv_div] at t
  exact t

theorem norm_floor {c : GaussianInt} {n : ℕ} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (100001/100000:ℝ)^n < mag c ^ 2 := by
  have h := exponential sc hn
  apply lt_of_pow_lt_pow_left₀ 950 (by positivity)
  rw [← pow_mul,← pow_mul]
  apply lt_trans _ h
  calc
    _ ≤ (100001/100000:ℝ)^(14250*(n/14)) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((100001/100000:ℝ)^14250)^(n/14) := pow_mul _ _ _
    _ < _ := pow_lt_pow_left₀ small_base (by positivity) (by omega)

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (100001/100000):ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := norm_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  exact mul_lt_mul_of_pos_left bn (by positivity)


theorem power_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a^n + n*(b-a) ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ a^n := one_le_pow₀ ha
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have ht := mul_le_mul_of_nonneg_right ih (show 0 ≤ b by linarith)
    have hq := mul_nonneg (show 0 ≤ (n:ℝ)*(b-a) by
      exact mul_nonneg (by positivity) (by linarith)) (show 0 ≤ b-1 by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hab)]

theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (412312/100000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 412312/100000
  let b : ℝ := 17 * (100001/100000)
  have h1 := power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith

end
end OMA.A274721.Near


namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

def A₀ := -(α^109)
def d := A₀ - 1
theorem unit_a : ‖A₀‖ = 1 := by rw [A₀,norm_neg,norm_pow,norm_alpha,one_pow]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem return_calc :
    let z := -(J^109) - star J^109
    (17:ℤ)^109 ≤ 580^2*z.norm ∧ 579^2*z.norm ≤ 17^109 := by
  decide +kernel

theorem return_est : (1:ℝ) ≤ 580*‖d‖ ∧ 579*‖d‖ ≤ 1 := by
  have h := return_calc
  let z := -(J^109) - star J^109
  have h' : (17:ℝ)^109 ≤ 580^2*(z.norm:ℝ) ∧
      (579:ℝ)^2*(z.norm:ℝ) ≤ 17^109 := by exact_mod_cast h
  have e : z.norm = ‖d‖^2 * (17:ℝ)^109 := by
    have e' : ι z = d * ι (star J)^109 := by
      rw [show z = _ from rfl,map_sub,map_neg,map_pow,map_pow,d,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 109,
      pow_mul,norm_pi]
  rw [e,← mul_assoc,← mul_assoc] at h'
  have p : (0:ℝ)<17^109 := by positivity
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (le_mul_iff_one_le_left p).mp h'.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (mul_le_iff_le_one_left p).mp h'.2


theorem d_ne : d ≠ 0 := by
  intro h
  have e := return_est.1
  norm_num [h] at e

theorem a_ne : A₀ ≠ 0 := norm_pos_iff.mp (by rw [unit_a]; norm_num)

theorem a_one : A₀ ≠ 1 := sub_ne_zero.mp d_ne

theorem diff_w {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) :
    ‖twist n c - 1‖ * (103/25)^n ≤ 2 := by
  have e := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h)
  simp only [delta,norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,
    norm_pow] at e
  refine le_trans ?_ (le_of_eq e)
  have h1 : 1 ≤ ‖ι c‖ := mag_lb (norm_short h)
  have h2 : 103/25 ≤ ‖ι J‖ := by nlinarith [norm_pi,norm_nonneg (ι J)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) h2 n).trans
    (le_mul_of_one_le_right (by positivity) h1)) (norm_nonneg _)

theorem tiny {K n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1)
    (hn : 9*K+9 ≤ n) {j : ℕ} (hj : j < 64) :
    ‖twist n c ^ j - 1‖ * (580^2)^K ≤ 1 := by
  have e : (j:ℝ) * 2 ≤ (103/25:ℝ)^9 := by
    have : (j:ℝ) < 64 := by exact_mod_cast hj
    linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (103/25:ℝ)^9 by positivity)
  rw [one_mul,mul_assoc]
  have f : ((580:ℝ)^2)^K * (103/25:ℝ)^9 ≤ (103/25:ℝ)^n := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num) hn)
    rw [pow_add,pow_mul]
    gcongr
    norm_num
  calc
    _ ≤ ((j:ℝ)*‖twist n c - 1‖)*(103/25:ℝ)^n :=
      mul_le_mul (diff_pow _ (norm_w h) _) f (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (diff_w h)
      (by positivity : (0:ℝ) ≤ j)).trans e

def M (e : ℕ) : ℝ := (3/2:ℝ)^e
def v : ℝ := 2*‖d‖
theorem M_pos (e : ℕ) : 0 < M e := by unfold M; positivity
theorem v_pos : 0 < v := mul_pos (by norm_num) (norm_pos_iff.mpr d_ne)
theorem v_up : v * 102 ≤ 1/2 := by unfold v; linarith [return_est.2]
theorem v_low : 2 ≤ (580:ℝ) * v := by unfold v; linarith [return_est.1]

variable {K e h : ℕ}

theorem bin_bound (e t : ℕ) : ‖bin e t‖ ≤ M e * 2^t := by
  have b := bin_major e t (show 0 ≤ (1/2:ℝ) by norm_num)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
  simpa only [M,show (2:ℝ)⁻¹+1=3/2 by norm_num] using b

def term (K e h t : ℕ) := shift K t h * d^t * bin e t

theorem term_high (hh : h ≤ K) (u : ℕ) :
    ‖term K e h (K+h+u)‖ ≤ M e * U K * v^(K+h) * (1/2:ℝ)^u := by
  rw [term,shift_high (by omega : K ≤ K+h+u),show K+h+u-K=h+u by omega,
    norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ U K * 102^u * ‖d‖^(K+h+u) * (M e * 2^(K+h+u)) := by
      have := M_pos e
      have := U_ge K
      gcongr
      · exact high_bound hh _
      · exact bin_bound e _
    _ = M e * U K * v^(K+h) * (v * 102)^u := by
      rw [v,pow_add _ (K+h),pow_add _ (K+h)]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      have := M_pos e
      have := U_ge K
      have := v_pos
      gcongr
      exact v_up


def totalTerm (K e h : ℕ) := ∑ t ∈ Finset.range (e+1), term K e h t
def firstTerm (K e h : ℕ) := ∑ t ∈ Finset.range K, term K e h t

theorem tail_identity (K e h : ℕ) :
    totalTerm K e h - firstTerm K e h =
      ∑ i ∈ Finset.range (e+1), term K e h (K+h+i) := by
  have a : totalTerm K e h = ∑ t ∈ Finset.range (K+h+(e+1)), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t _ ht
    simp only [Finset.mem_range] at ht
    simp [term,bin,Nat.choose_eq_zero_of_lt (by omega : e<t)]
  have b : firstTerm K e h = ∑ t ∈ Finset.range (K+h), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t ht ht'
    simp only [Finset.mem_range] at ht ht'
    rw [term,shift_high (by omega),bin,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [a,b,Finset.sum_range_add _ (K+h),add_sub_cancel_left]

theorem tail_bound (hh : h ≤ K) :
    ‖totalTerm K e h - firstTerm K e h‖ ≤ 2 * M e * U K * v^(K+h) := by
  rw [tail_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (e+1)) (fun u _ => term_high (e:=e) hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos e
  have := U_ge K
  have := v_pos
  exact (mul_le_mul_of_nonneg_left (half_geom (e+1)) (by positivity)).trans_eq (by ring)

theorem expand_bin (e a : ℕ) :
    (d/A₀)^a * (A₀^e * bin e a) =
    ∑ t ∈ Finset.range (e+1), bin t a * d^t * bin e t := by
  by_cases h : a ≤ e
  · have eq : (d/A₀)^a * (A₀^e * bin e a) = d^a * bin e a * A₀^(e-a) := by
      rw [div_pow,show A₀^e = A₀^a * A₀^(e-a) by rw [← pow_add,Nat.add_sub_of_le h]]
      have := a_ne
      field_simp
    have first : ∑ t ∈ Finset.range a, bin t a * d^t * bin e t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp [bin,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp ht)]
    rw [eq,show e+1=a+(e-a+1) by omega,Finset.sum_range_add,first,zero_add]
    rw [show A₀^(e-a) = (d+1)^(e-a) by rw [d,sub_add_cancel],add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have b : bin e (a+j)*bin (a+j) a = bin e a * bin (e-a) j := by
      unfold bin
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n:=e) (s:=a) (k:=a+j) (by omega)) :
        e.choose (a+j)*(a+j).choose a = e.choose a*(e-a).choose j)
    rw [one_pow,mul_one,pow_add]
    unfold bin at *
    linear_combination -(d^a * d^j) * b
  · have a' : e < a := by omega
    rw [bin,Nat.choose_eq_zero_of_lt a',Nat.cast_zero,mul_zero,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    have := Finset.mem_range.mp ht
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : t<a)]

def factor (K h a : ℕ) := shift K 0 (h-a) * (d/A₀)^a

theorem total_identity (K e h : ℕ) :
    ∑ a ∈ Finset.range (h+1), factor K h a * (A₀^e * bin e a) = totalTerm K e h := by
  simp only [factor,mul_assoc (shift K 0 _),expand_bin,Finset.mul_sum]
  rw [Finset.sum_comm,totalTerm]
  apply Finset.sum_congr rfl
  intro t _
  rw [term,← shift_vand,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem factor_bound (hk : 0 < K) (hh : h ≤ K)
    (a : ℕ) :
    ‖factor K h a * (A₀^e * bin e a)‖ ≤ 4^K * M e * (1/2:ℝ)^a := by
  rw [factor,norm_mul,norm_mul,norm_pow,norm_div,norm_mul,norm_pow,unit_a,one_pow,
    div_one,one_mul]
  have := M_pos e
  calc
    _ ≤ (4:ℝ)^K * ‖d‖^a * (M e * 2^a) := by
      gcongr
      · exact shift_bound hk (by omega)
      · exact bin_bound e _
    _ = 4^K * M e * v^a := by rw [v,mul_pow]; ring
    _ ≤ _ := by
      have := v_pos
      gcongr
      linarith [v_up]

theorem total_bound (hk : 0 < K) (hh : h ≤ K) :
    ‖totalTerm K e h‖ ≤ 2 * 4^K * M e := by
  rw [← total_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (h+1)) (fun u _ =>
    factor_bound (e:=e) hk hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos e
  exact (mul_le_mul_of_nonneg_left (half_geom (h+1)) (by positivity)).trans_eq (by ring)

theorem error_scale {t : ℝ} (ht : t * ((580:ℝ)^2)^K ≤ 1) (hh : h ≤ K) :
    t * 4^K ≤ v^(K+h) := by
  have hv := v_pos
  have hv' : v ≤ 1 := by linarith [v_up]
  calc
    _ ≤ v^(2*K) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((580:ℝ)^2)^K by positivity)
      rw [mul_right_comm,pow_mul,← mul_pow]
      apply le_trans (mul_le_of_le_one_left (by positivity) ht)
      apply pow_le_pow_left₀ (by norm_num)
      rw [← mul_pow,mul_comm v]
      nlinarith [v_low]
    _ ≤ _ := pow_le_pow_of_le_one hv.le hv' (by omega)

def tailSize (K e h : ℕ) : ℝ := 4 * M e * U K * v^(K+h)

theorem combined_bound {n j : ℕ} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 7 ≤ K) (hn : 9*K+9 ≤ n) (hh : h ≤ K) (hj : j < 64) :
    ‖twist n c ^ j * totalTerm K e h - firstTerm K e h‖ ≤ tailSize K e h := by
  rw [show twist n c ^ j * totalTerm K e h - firstTerm K e h =
    (twist n c ^ j - 1) * totalTerm K e h + (totalTerm K e h - firstTerm K e h) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have e1 := error_scale (tiny sc hn hj) hh
  have hM := M_pos e
  have hU := U_ge K
  have hv := v_pos
  have e2 : ‖twist n c ^ j - 1‖ * ‖totalTerm K e h‖ ≤ 2 * M e * U K * v^(K+h) := by
    calc
      _ ≤ ‖twist n c ^ j - 1‖ * (2 * 4^K * M e) :=
        mul_le_mul_of_nonneg_left (total_bound (e:=e) (by omega) hh) (norm_nonneg _)
      _ = 2 * M e * (‖twist n c ^ j - 1‖ * 4^K) := by ring
      _ ≤ 2 * M e * v^(K+h) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU) (by positivity)
  unfold tailSize
  exact (add_le_add e2 (tail_bound (e:=e) hh)).trans_eq (by ring)

end
end OMA.A274721.Sharp

namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

variable {K n : ℕ}

def spanE (K : ℕ) := 438*(K/128)

abbrev Lines (K : ℕ) := Fin 64 × Fin (K/32+2)
abbrev Steps (K : ℕ) := Fin 64 × Fin (K/32+1)

def start (n j : ℕ) := (n*j+108)/109
def arg (n : ℕ) (r : Lines K) := start n r.1.val + r.2.val
def base (s : Steps K) : Lines K := (s.1,s.2.castSucc)
def nextLine (s : Steps K) : Lines K := (s.1,s.2.succ)
def remExp (n : ℕ) (r : Lines K) := 109 * arg n r - n*r.1.val

theorem arg_step (s : Steps K) (n : ℕ) : arg n (nextLine s) = arg n (base s) + 1 := by
  simp [arg,nextLine,base,add_assoc]

theorem arg_bounds (n : ℕ) (r : Lines K) (hk : 100000 ≤ K) :
    n*r.1.val ≤ 109*arg n r ∧ 109*arg n r ≤ n*r.1.val+spanE K := by
  unfold arg start spanE
  omega

theorem arg_mono (hk : 100000 ≤ K) (hn : 9*K ≤ n) {r s : Lines K}
    (h : r.1 < s.1) : arg n r < arg n s := by
  have a := (arg_bounds n r hk).2
  unfold spanE at a
  have b := (arg_bounds n s hk).1
  have q := Nat.mul_le_mul_left n (show r.1.val+1 ≤ s.1.val from h)
  rw [Nat.mul_add,Nat.mul_one] at q
  omega

theorem arg_inj (hk : 100000 ≤ K) (hn : 9*K ≤ n) :
    Function.Injective (arg (K:=K) n) := by
  intro r s he
  have a : r.1 = s.1 := by
    rcases lt_trichotomy r.1 s.1 with h|h|h
    · exact False.elim ((arg_mono hk hn h).ne he)
    · exact h
    · exact False.elim ((arg_mono hk hn h).ne he.symm)
  unfold arg at he
  rw [a] at he
  exact Prod.ext a (Fin.ext (Nat.add_left_cancel he))

theorem nodes_inj (hk : 100000 ≤ K) (hn : 9*K ≤ n) :
    Function.Injective (fun s : Steps K => (arg n (base s) : ℂ)) := by
  intro r s h
  change (arg n (base r):ℂ) = arg n (base s) at h
  have p := arg_inj hk hn (show arg n (base r) = arg n (base s) by exact_mod_cast h)
  have hh := congrArg Prod.fst p
  have hh2 := congrArg (fun t : Lines K => t.2.val) p
  exact Prod.ext hh (Fin.ext hh2)

theorem many_steps (_hk : 100000 ≤ K) : 2*K < Fintype.card (Steps K) := by
  simp only [Steps,Fintype.card_prod,Fintype.card_fin]
  omega


def osc (n : ℕ) (c : GaussianInt) (r : Lines K) : ℂ := A₀^arg n r * twist n c ^ r.1.val

theorem osc_step (n : ℕ) (c : GaussianInt) (s : Steps K) :
    osc n c (nextLine s) = A₀ * osc n c (base s) := by
  rw [osc,osc,arg_step,pow_succ',mul_assoc]
  rfl

theorem osc_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (r : Lines K) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n (norm_short sc)))

def cross (F G : ℂ[X]) : ℂ[X] :=
  taylor 1 F * G - C A₀ * (F * taylor 1 G)

theorem cross_zero {F G : ℂ[X]} (eq : cross F G = 0) : F = 0 ∨ G = 0 := by
  rw [cross,sub_eq_zero] at eq
  have e := congrArg leadingCoeff eq
  simp only [leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_C] at e
  by_contra! h
  have hm : F.leadingCoeff * G.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr h.1) (leadingCoeff_ne_zero.mpr h.2)
  exact a_one (mul_right_cancel₀ hm (e.symm.trans (one_mul _).symm))

theorem cross_degree {F G : ℂ[X]} (hf : F.natDegree < K) (hg : G.natDegree < K) :
    (cross F G).natDegree ≤ 2*K := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 9*K ≤ n) (hf : F.natDegree < K) (hg : G.natDegree < K)
    (rel : ∀ r : Lines K, F.eval (arg n r : ℂ) + osc n c r * G.eval (arg n r : ℂ) = 0) :
    F = 0 ∧ G = 0 := by
  have z : cross F G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) _
      ((cross_degree hf hg).trans_lt (many_steps hk))
    intro s
    rw [cross,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,taylor_eval,taylor_eval]
    have e := rel (nextLine s)
    rw [osc_step,arg_step,Nat.cast_succ] at e
    linear_combination (G.eval (arg n (base s):ℂ)) * e -
      (A₀ * G.eval ((arg n (base s):ℂ)+1)) * rel (base s)
  rcases cross_zero z with f|g
  · refine ⟨f,eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega)⟩
    intro s
    simpa only [f,eval_zero,zero_add,mul_eq_zero,osc_ne sc,false_or] using rel (base s)
  · refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega),g⟩
    intro s
    simpa only [g,eval_zero,mul_zero,add_zero] using rel (base s)


def den (K : ℕ) (c : GaussianInt) := (star J)^(spanE K) * c^64

def numerator (n : ℕ) (c : GaussianInt) (r : Lines K) :=
  (-1)^arg n r * (J^remExp n r * (star J)^(spanE K-remExp n r) * (star c)^r.1.val * c^(64-r.1.val))

theorem num_id {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K) (r : Lines K) :
    ι (numerator n c r) = ι (den K c) * osc n c r := by
  obtain ⟨lo,up⟩ := arg_bounds n r hk
  have hr : remExp n r ≤ spanE K := by unfold remExp; omega
  have he : 109 * arg n r = remExp n r + n*r.1.val := by unfold remExp; omega
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  simp only [numerator,den,osc,twist,A₀,show -(α^109) = (-1:ℂ) * α^109 by ring,mul_pow (-1:ℂ),map_neg,map_one,← pow_mul α 109,he,map_mul,map_pow,
    pow_add α,pow_mul α n,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(spanE K) = ι (star J)^(spanE K-remExp n r) * ι (star J)^(remExp n r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^64 = ι c^(64-r.1.val) * ι c^r.1.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [eq,eq']
  field_simp
  rw [α,div_pow]
  field_simp

def integral (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((arg n r).choose h.val : GaussianInt)
    | .inr h => numerator n c r * ((arg n r).choose h.val : GaussianInt)

def grid (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) ℂ :=
  Matrix.of fun r i => match i with
    | .inl h => bin (arg n r) h.val
    | .inr h => osc n c r * bin (arg n r) h.val

def scaleCol (c : GaussianInt) : Col K → ℂ := Sum.elim (fun _ => 1) (fun _ => ι (den K c))

theorem integral_scale {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K)
    (r : Lines K) (i : Col K) :
    ι (integral n K c r i) = scaleCol c i * grid n K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 9*K ≤ n)
    (x : Col K → ℂ) (hx : (grid n K c).mulVec x = 0) : x = 0 := by
  let a : Fin K → ℂ := fun i => x (.inl i)
  let b : Fin K → ℂ := fun i => x (.inr i)
  have rel : ∀ r : Lines K, (poly a).eval (arg n r : ℂ) +
      osc n c r * (poly b).eval (arg n r : ℂ) = 0 := by
    intro r
    rw [poly_eval,poly_eval,Finset.mul_sum]
    have e := congrFun hx r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,grid,
      Matrix.of_apply,mul_assoc,Pi.zero_apply] using e
  obtain ⟨ha,hb⟩ := no_relation sc hk hn (poly_deg a (by omega)) (poly_deg b (by omega)) rel
  funext j
  cases j with
  | inl i => exact congrFun (poly_inj a ha) i
  | inr i => exact congrFun (poly_inj b hb) i


theorem scale_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (i : Col K) :
    scaleCol c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den K _) ≠ 0
    rw [den,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ pibar_ne)
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        (norm_short sc)))

theorem integral_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 9*K ≤ n)
    (x : Col K → ℂ) (hx : ((integral n K c).map ι).mulVec x = 0) :
    x = 0 := by
  have a := grid_inj sc hk hn (fun i => scaleCol c i * x i) (by
    funext r
    have e := congrFun hx r
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,integral_scale sc hk] at e
    simp only [Matrix.mulVec,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    ring)
  funext i
  exact (mul_eq_zero.mp (congrFun a i)).resolve_left (scale_ne sc i)


end
end OMA.A274721.Sharp

namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation
variable {K n r : ℕ}

theorem embed_sum {A B : Type} [Fintype A] [Fintype B] (f : A ↪ B) (w : B → ℕ) :
    ∑ i, w (f i) ≤ ∑ x, w x := by
  rw [← Finset.sum_map Finset.univ f w]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem floor_sum {A B : Type} [Fintype A] [Fintype B] (f : A ↪ B) (w : B → ℕ) (d : ℕ) :
    Fintype.card A * d ≤ (∑ i, w (f i)) + ∑ x, (d-w x) := by
  have a := Finset.sum_le_sum (s:=(Finset.univ : Finset A))
    (f:=fun _ => d) (g:=fun i => w (f i) + (d-w (f i))) (fun i _ => by omega)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_add_distrib] at a
  exact a.trans (Nat.add_le_add_left (embed_sum f (fun x => d-w x)) _)

theorem range_sum (m d : ℕ) (hd : d ≤ m) :
    (∑ i : Fin m, (d-i.val)) + (∑ i : Fin m, (d-i.val)) = d*(d+1) := by
  simpa only [Fintype.sum_sum_type,idx,Sum.elim_inl,Sum.elim_inr] using deficit_sum m d hd

theorem first_cost (hr : 10000 ≤ r) (he : K = 128*r) (f : Fin K ↪ Lines K) :
    15*K ≤ ∑ i, (f i).1.val := by
  have a := floor_sum f (fun x => x.1.val) 32
  have h : (∑ x : Lines K, (32-x.1.val)) = (K/32+2)*528 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  rw [h,Fintype.card_fin] at a
  omega

theorem second_cost (hr : 10000 ≤ r) (he : K = 128*r) (f : Fin K ↪ Lines K) :
    108*r*K ≤ 109 * ∑ i, (f i).2.val := by
  have a := floor_sum f (fun x => x.2.val) (2*r)
  have h : (∑ x : Lines K, (2*r-x.2.val)) = 64*(r*(2*r+1)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    have g := range_sum (K/32+2) (2*r) (by omega)
    congr 1
    nlinarith
  rw [h,Fintype.card_fin] at a
  have := Nat.mul_le_mul_right r hr
  have hk := congrArg (fun z => z*r) he
  nlinarith

def reflect (K : ℕ) : Equiv.Perm (Lines K) := Equiv.prodCongr Fin.revPerm Fin.revPerm

theorem exponent_cost (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (f : Fin K ↪ Lines K) :
    108*r*K ≤ ∑ i, remExp n (f i) := by
  refine (second_cost hr he f).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold remExp arg start
  omega

theorem other_cost (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (f : Fin K ↪ Lines K) :
    108*r*K ≤ ∑ i, (spanE K - remExp n (f i)) := by
  refine (second_cost hr he (f.trans (reflect K).toEmbedding)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change 109*(f i).2.rev.val ≤ _
  rw [Fin.val_rev]
  unfold spanE remExp arg start
  omega

theorem other_first (hr : 10000 ≤ r) (he : K = 128*r)
    (f : Fin K ↪ Lines K) :
    15*K ≤ ∑ i, (64-(f i).1.val) := by
  refine (first_cost hr he (f.trans (reflect K).toEmbedding)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  change (f i).1.rev.val ≤ _
  rw [Fin.val_rev]
  omega

theorem arg_sum (hr : 10000 ≤ r) (he : K = 128*r) (hn : n ≤ 1153*r)
    (f : Col K ↪ Lines K) :
    ∑ i, arg n (f i) ≤ 676*r*K := by
  have a : 109*(∑ i, arg n (f i)) ≤ n*(∑ i, (f i).1.val) + 2*K*spanE K := by
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (arg_bounds n (f i) (by omega)).2)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      ← Finset.mul_sum,← Finset.mul_sum,show Fintype.card (Col K) = 2*K by simp [Col,two_mul]] at b
    exact b
  have h : (∑ x : Lines K, x.1.val) = (K/32+2)*2016 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  have b := Nat.mul_le_mul hn ((embed_sum f (fun x => x.1.val)).trans_eq h)
  conv at b => rhs; rw [show K/32+2=4*r+2 by omega]
  rw [show spanE K = 438*r by unfold spanE; omega] at a
  have m := Nat.mul_le_mul_right r hr
  have hk := congrArg (fun z => z*r) he
  nlinarith

end
end OMA.A274721.Sharp

namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation
variable {K n r : ℕ}

def common (r K : ℕ) (c : GaussianInt) :=
  (J^(108*r*K) * star J^(108*r*K)) * star c^(15*K) * c^(15*K)

theorem numerator_prod (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (c : GaussianInt) (f : Fin K ↪ Lines K) :
    common r K c ∣ ∏ i, numerator n c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost hr he n f))
    (pow_dvd_pow (star J) (other_cost hr he n f)))
    (pow_dvd_pow (star c) (first_cost hr he f))) (pow_dvd_pow c (other_first hr he f))

theorem shared_divisor (hr : 10000 ≤ r) (he : K = 128*r)
    (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) :
    common r K c ∣ ((integral n K c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Lines K := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  apply (numerator_prod hr he n c g).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_mul_right _ _

theorem common_abs (r K : ℕ) (c : GaussianInt) :
    mag (common r K c) = (17^(108*r) * mag c ^ 30)^K := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm (108*r*K) 2,pow_mul,h1,mul_assoc,← pow_add,mul_pow,
    ← pow_mul,← pow_mul,show 15*K+15*K=30*K by omega]

theorem den_abs (he : K = 128*r) (c : GaussianInt) :
    ‖ι (den K c)‖ = 17^(219*r) * mag c ^ 64 := by
  rw [den,map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,length_star,
    show spanE K = 2*(219*r) by unfold spanE; omega,pow_mul,Near.norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hr : 10000 ≤ r) (he : K = 128*r) (hn : 9*K ≤ n) :
    ∃ f : Col K ↪ Lines K, 1 ≤ (17^(111*r) * mag c ^ 34)^K *
      ‖((grid n K c).submatrix f id).det‖ := by
  have hk : 100000 ≤ K := by omega
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  obtain ⟨x,hx⟩ := shared_divisor hr he n c f
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; contradiction
  have pos : 0 < mag (common r K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  apply le_trans (b:=mag (((integral n K c).submatrix f id).det))
  · rw [hx,mag_mul]
    exact le_mul_of_one_le_right pos.le (mag_lb hnz)
  have u : ι.mapMatrix ((integral n K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol c j * ((grid n K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hk _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs he,common_abs,← mul_assoc,← mul_pow]
  congr 2
  rw [show 219*r = 108*r+111*r by omega,pow_add,show 64=30+34 by decide,pow_add]
  ring

end
end OMA.A274721.Sharp

namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

variable {K n r : ℕ}

def upper (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun a h => if a.val ≤ h.val then factor K h.val a.val else 0

def lower (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun t h => -(shift K t.val h.val * d^t.val)

def trMat (K : ℕ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.fromBlocks 1 (lower K) 0 (upper K)

theorem det_trMat (K : ℕ) : ‖(trMat K).det‖ = ∏ h : Fin K, ‖d‖^h.val := by
  have ht : (upper K).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    exact if_neg (not_le_of_gt hij)
  rw [trMat,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_of_isUpperTriangular ht,norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [upper,factor,shift_zero,unit_a]

theorem upper_act (K e : ℕ) (h : Fin K) (z : ℂ) :
    ∑ a : Fin K, (A₀^e * z * bin e a.val) * upper K a h =
      z * totalTerm K e h.val := by
  let g (a : ℕ) := if a ≤ h.val then factor K h.val a * (A₀^e * bin e a) else 0
  have e1 : ∑ a ∈ Finset.range K, g a = totalTerm K e h.val := by
    rw [← total_identity]
    have e2 : ∑ a ∈ Finset.range (h.val+1), g a = ∑ a ∈ Finset.range K, g a := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro a _ ha
      simp only [Finset.mem_range] at ha
      exact if_neg (by omega)
    rw [← e2]
    apply Finset.sum_congr rfl
    intro a ha
    exact if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  rw [← e1,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [upper,Matrix.of_apply,g]
  split <;> ring

theorem lower_act (K e : ℕ) (h : Fin K) :
    ∑ t : Fin K, bin e t.val * lower K t h = -firstTerm K e h.val := by
  rw [firstTerm,← Fin.sum_univ_eq_sum_range,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lower,Matrix.of_apply,term]
  ring

def sub (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) :=
  (grid n K c).submatrix f id

theorem left_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inl h) = bin (arg n (f i)) h.val := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,trMat,Matrix.one_apply,sub,grid]

theorem right_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inr h) =
      twist n c ^ (f i).1.val * totalTerm K (arg n (f i)) h.val -
        firstTerm K (arg n (f i)) h.val := by
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,trMat,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,sub,Matrix.submatrix_apply,id_eq,
    grid,Matrix.of_apply,osc,lower_act,upper_act]
  ring


theorem det_estimate {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ)
    (B₀ W : I → ℝ) (hb : ∀ i j, ‖B i j‖ ≤ B₀ i * W j) :
    ‖B.det‖ ≤ (Fintype.card I).factorial * ((∏ i, B₀ i) * ∏ j, W j) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, ((∏ i, B₀ i) * ∏ j, W j) := by
      apply Finset.sum_le_sum
      intro σ _
      have es : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      rw [norm_mul,es,one_mul,norm_prod]
      rw [← Equiv.prod_comp σ B₀,← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb (σ i) i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

def widths (K : ℕ) : Col K → ℝ :=
  Sum.elim (fun i => 2^i.val) (fun i => 4 * U K * v^(K+i.val))

theorem width_bound {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K)
    (hn : 9*K+9 ≤ n) (f : Col K ↪ Lines K) (i j : Col K) :
    ‖(sub n c f * trMat K) i j‖ ≤ M (arg n (f i)) * widths K j := by
  cases j with
  | inl h => rw [left_col]; exact bin_bound _ _
  | inr h =>
    rw [right_col]
    apply (combined_bound sc (by omega) hn (by omega) (f i).1.isLt).trans_eq
    simp only [widths,Sum.elim_inr,tailSize]
    ring

def coeffBase : ℝ := 101/100 * (2*2/579)

theorem width_product (K : ℕ) :
    ∏ j : Col K, widths K j ≤ (4*coeffBase^K)^K * ‖(trMat K).det‖ := by
  let S := ∑ h : Fin K, h.val
  have e : S*2 = K*(K-1) := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun j => j),Finset.sum_range_id_mul_two]
  have v1 : ∏ h : Fin K, (2:ℝ)^(h.val*2) ≤ (2^K)^K := by
    rw [Finset.prod_pow_eq_pow_sum,← Finset.sum_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    change S*2 ≤ _
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have vb : U K * v^K * 2^K ≤ coeffBase^K := by
    rw [U,← mul_pow,← mul_pow]
    have := v_pos
    apply pow_le_pow_left₀ (by positivity)
    unfold v coeffBase
    linarith [return_est.2]
  rw [det_trMat,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  let T := 4 * (U K * v^K)
  have id1 (h : Fin K) : widths K (.inl h) * widths K (.inr h) =
      T * 2^(h.val*2) * ‖d‖^h.val := by
    change 2^h.val * (4 * U K * v^(K+h.val)) = _
    rw [pow_add,pow_mul]
    unfold T
    rw [show v^h.val = 2^h.val * ‖d‖^h.val from mul_pow _ _ _]
    ring
  simp only [id1,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : 0 ≤ T := by have := U_ge K; have := v_pos; unfold T; positivity
  apply (mul_le_mul_of_nonneg_left v1 (pow_nonneg ht K)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show T * 2^K = 4 * (U K * v^K * 2^K) by unfold T; ring]
  gcongr


theorem upper_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hr : 10000 ≤ r) (he : K = 128*r) (hlo : 9*K+9 ≤ n) (hhi : n ≤ 1153*r)
    (f : Col K ↪ Lines K) :
    ‖(sub n c f).det‖ ≤ ((2*K).factorial:ℝ) *
      (((3/2:ℝ)^(676*r))^K * (4*coeffBase^K)^K) := by
  have hk : 100000 ≤ K := by omega
  have h := det_estimate _ _ _ (width_bound sc hk hlo f)
  rw [Matrix.det_mul,norm_mul,show Fintype.card (Col K) = 2*K by simp [Col,two_mul]] at h
  have pos : 0 < ‖(trMat K).det‖ := by
    rw [det_trMat]
    apply Finset.prod_pos
    exact fun i _ => pow_pos (norm_pos_iff.mpr d_ne) _
  have hM : ∏ i, M (arg n (f i)) ≤ ((3/2:ℝ)^(676*r))^K := by
    simp only [M,Finset.prod_pow_eq_pow_sum,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (arg_sum hr he hhi f)
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [mul_assoc _ _ ‖(trMat K).det‖,mul_assoc _ _ ‖(trMat K).det‖]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have cp : 0 ≤ coeffBase := by unfold coeffBase; positivity
  exact (mul_le_mul_of_nonneg_left (width_product K)
    (Finset.prod_nonneg fun _ _ => (M_pos _).le)).trans
      (mul_le_mul_of_nonneg_right hM (by positivity))


end
end OMA.A274721.Sharp

namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation
variable {K n r : ℕ}

theorem factor_est (hk : 5000 ≤ K) : 16 * (K:ℝ)^2 ≤ (101/100:ℝ)^K := by
  induction K, hk using Nat.le_induction with
  | base =>
    rw [show 5000=100*50 by decide,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ (101/100:ℝ)^100) 50)
    norm_num
  | succ k hk ih =>
    rw [pow_succ (101/100:ℝ),Nat.cast_succ]
    have a : (5000:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (by positivity : (0:ℝ) ≤ k)]

theorem score : (17:ℝ)^111*(3/2)^676*((101/100)*(7/5)*coeffBase)^128 < 1 := by
  rw [show 676 = 4*169 by decide,pow_mul (3/2:ℝ)]
  unfold coeffBase
  norm_num

theorem final_factor (hr : 10000 ≤ r) (he : K = 128*r) :
    16*(K:ℝ)^2 * (17^(111*r) * (3/2)^(676*r) * ((7/5)*coeffBase)^K) < 1 := by
  have hp : 0 < coeffBase := by unfold coeffBase; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (factor_est (show 5000 ≤ K by omega)) (by positivity))
  rw [he,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
  apply pow_lt_one₀ (by positivity) _ (by omega)
  rw [mul_left_comm,← mul_pow,← mul_assoc (101/100:ℝ)]
  exact score

theorem total_est {z : ℝ} (hr : 10000 ≤ r) (he : K = 128*r)
    (hz : 0 ≤ z) (hc : z ≤ (7/5:ℝ)^K) :
    (17^(111*r) * z)^K * (((2*K).factorial:ℝ) *
      (((3/2:ℝ)^(676*r))^K * (4*coeffBase^K)^K)) < 1 := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have hp : 0 < coeffBase := by unfold coeffBase; positivity
  calc
    _ ≤ (17^(111*r) * (7/5:ℝ)^K)^K * (((2*(K:ℝ))^2)^K *
        (((3/2:ℝ)^(676*r))^K * (4*coeffBase^K)^K)) := by gcongr
    _ = (16*(K:ℝ)^2 * (17^(111*r) * (3/2)^(676*r) * ((7/5)*coeffBase)^K))^K := by
      rw [← mul_pow,← mul_pow,← mul_pow]
      congr 1
      simp only [mul_pow]
      ring
    _ < 1 := pow_lt_one₀ (by positivity) (final_factor hr he) (by omega)

theorem exponential {c : GaussianInt} (sc : (J^n*c).im = -1) (hn : 105000000 < n) :
    (7/5:ℝ)^(128*((n-9)/1152)) < mag c ^ 34 := by
  let r := (n-9)/1152
  let K := 128*r
  have hr : 10000 ≤ r := by unfold r; omega
  have hlo : 9*K+9 ≤ n := by unfold K r; omega
  have hhi : n ≤ 1153*r := by unfold r; omega
  obtain ⟨f,hf⟩ := lower_grid sc hr (rfl : K = 128*r) (by omega)
  have b := upper_grid sc hr (rfl : K = 128*r) hlo hhi f
  by_contra! hc
  have hm : 0 ≤ mag c := norm_nonneg _
  have e := total_est hr (rfl : K = 128*r) (pow_nonneg hm 34) hc
  exact e.not_ge (hf.trans (mul_le_mul_of_nonneg_left b (by positivity)))

theorem small_base : (100109/100000:ℝ)^307 < 7/5 := by
  rw [show 307=3*102+1 by decide,pow_succ,pow_mul]
  norm_num

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (100109/100000:ℝ)^n < mag c := by
  apply lt_of_pow_lt_pow_left₀ 34 (norm_nonneg _)
  rw [← pow_mul]
  apply lt_trans _ (exponential sc hn)
  calc
    _ ≤ (100109/100000:ℝ)^(307*(128*((n-9)/1152))) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((100109/100000:ℝ)^307)^(128*((n-9)/1152)) := pow_mul _ _ _
    _ < _ := pow_lt_pow_left₀ small_base (by positivity) (by omega)

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (100109/100000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (41275/10000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 41275/10000
  let b : ℝ := 17 * (100109/100000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith

end
end OMA.A274721.Sharp

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

def lin (a b : ℂ) : ℂ[X] := C a + C b * X

def block (N i : ℕ) (a b c d : ℂ) := (lin a b)^i * (lin c d)^(N-i)
def P (N e : ℕ) := block N e 1 (-1) 1 1

theorem degree_block (hi : i ≤ N) (a b c d : ℂ) :
    (block N i a b c d).natDegree ≤ N := by
  have small (u v : ℂ) : (lin u v).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  simpa [Nat.add_sub_of_le hi] using Nat.add_le_add (Nat.mul_le_mul_left i (small a b))
    (Nat.mul_le_mul_left (N-i) (small c d))

theorem lin_coeff (a b : ℂ) (N h : ℕ) :
    ((lin a b)^N).coeff h = N.choose h * b^h * a^(N-h) := by
  rw [lin,add_comm,add_pow,finsetSum_coeff]
  by_cases hh : h ≤ N
  · rw [Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr (by omega))]
    · simp only [mul_pow,← map_pow,← C_eq_natCast]
      rw [mul_assoc, mul_assoc,coeff_C_mul,← map_mul,coeff_X_pow_mul',if_pos le_rfl]
      rw [Nat.sub_self,coeff_C,if_pos rfl]
      ring
    · intro l _ ne
      simp only [mul_pow,← map_pow,← C_eq_natCast]
      rw [mul_assoc,mul_assoc,coeff_C_mul,← map_mul,coeff_X_pow_mul']
      split
      · rw [coeff_C, if_neg (by omega),mul_zero]
      · rw [mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul]
    apply Finset.sum_eq_zero
    intro l hl
    have lt := Finset.mem_range.mp hl
    simp only [mul_pow,← map_pow,← C_eq_natCast]
    rw [mul_assoc,mul_assoc,coeff_C_mul,← map_mul,coeff_X_pow_mul',if_pos (by omega),
      coeff_C,if_neg (by omega),mul_zero]

theorem weighted (N h : ℕ) (a b c d x y : ℂ) :
    ∑ i ∈ Finset.range (N+1), (N.choose i : ℂ) * x^i * y^(N-i) *
      (block N i a b c d).coeff h =
      (N.choose h : ℂ) * (x*b+y*d)^h * (x*a+y*c)^(N-h) := by
  rw [← lin_coeff]
  have id1 : lin (x*a+y*c) (x*b+y*d) = C x * lin a b + C y * lin c d := by
    simp only [lin,map_add,map_mul]
    ring
  rw [id1,add_pow,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow,← map_pow,← map_pow,← C_eq_natCast]
  rw [show C (x^i) * lin a b^i * (C (y^(N-i)) * lin c d^(N-i)) * C (N.choose i:ℂ) =
    C ((N.choose i:ℂ)*x^i*y^(N-i)) * block N i a b c d by
      simp only [map_mul,block];ring,coeff_C_mul]

theorem p_eval (N e : ℕ) (z : ℂ) :
    (P N e).eval z = (1-z)^e * (1+z)^(N-e) := by
  simp [P,block,lin,sub_eq_add_neg]

theorem p_real (N e h : ℕ) : conj ((P N e).coeff h) = (P N e).coeff h := by
  rw [← coeff_map]
  simp [P,block,lin]

theorem ortho (hh : h ≤ N) :
    ∑ e ∈ Finset.range (N+1), (N.choose e : ℝ) * ‖(P N e).coeff h‖^2 =
      2^N * (N.choose h:ℝ) := by
  have a : ∑ e ∈ Finset.range (N+1),
      C ((N.choose e:ℂ)*(P N e).coeff h) * P N e =
      C ((2:ℂ)^N * N.choose h) * X^h := by
    apply Polynomial.funext
    intro z
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C,p_eval,eval_pow,eval_X]
    have t := weighted N h 1 (-1) 1 1 (1-z) (1+z)
    rw [show (1-z)*(-1)+(1+z)*1 = 2*z by ring,
      show (1-z)*1+(1+z)*1 = 2 by ring,mul_pow] at t
    rw [show (2:ℂ)^N = 2^h*2^(N-h) by rw [← pow_add,Nat.add_sub_of_le hh]]
    convert t using 1
    · apply Finset.sum_congr rfl
      intro i _
      unfold P
      ring
    · ring
  have b := congrArg (fun f : ℂ[X] => f.coeff h) a
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,if_true,mul_one] at b
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ b
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,p_real]

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

def T (N i : ℕ) (a b : ℂ) := block N i b a a b

theorem reciprocal (hi : i ≤ N) (a b : ℂ) (h : ℕ) :
    (N.choose i:ℂ)*(T N i a b).coeff h =
    (N.choose h:ℂ)*(T N h a b).coeff i := by
  have key : ∑ j ∈ Finset.range (N+1), C ((N.choose j:ℂ)*(T N j a b).coeff h) * X^j =
      C (N.choose h:ℂ) * T N h a b := by
    apply Polynomial.funext
    intro z
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    have g := weighted N h b a a b z 1
    simp only [one_pow,mul_one,one_mul] at g
    rw [T,block,lin,lin]
    simp only [eval_mul,eval_pow,eval_add,eval_X,eval_C]
    rw [show b+a*z=z*a+b by ring,show a+b*z=z*b+a by ring,← mul_assoc,← g]
    apply Finset.sum_congr rfl
    intro j _
    unfold T
    ring
  have u := congrArg (fun p : ℂ[X] => p.coeff i) key
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow] at u
  simpa [Finset.sum_ite_eq',hi,Nat.lt_succ_of_le hi] using u

theorem append_lin {y M : ℝ} (hy : 0 ≤ y) (p : ℂ[X])
    (hp : ∀ h, ‖p.coeff h‖ * y^h ≤ M) (a b : ℂ) (h : ℕ) :
    ‖(lin a b * p).coeff h‖ * y^h ≤ (‖a‖+‖b‖*y)*M := by
  rw [lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity))
  rw [norm_mul,norm_mul,add_mul,add_mul,mul_assoc ‖a‖]
  apply add_le_add (mul_le_mul_of_nonneg_left (hp h) (norm_nonneg _))
  cases h with
  | zero =>
    have hm := hp 0
    rw [pow_zero,mul_one] at hm
    simp only [coeff_X_mul_zero,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans hm)
  | succ h =>
    rw [coeff_X_mul,pow_succ]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (hp h) (show 0 ≤ ‖b‖*y by positivity))

theorem append_many {y M : ℝ} (hy : 0 ≤ y) (p : ℂ[X])
    (hp : ∀ h, ‖p.coeff h‖ * y^h ≤ M) (a b : ℂ) (m h : ℕ) :
    ‖((lin a b)^m * p).coeff h‖ * y^h ≤ (‖a‖+‖b‖*y)^m*M := by
  induction m generalizing h with
  | zero => simpa using hp h
  | succ m ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact append_lin hy _ ih a b h

theorem row_norm (N i h : ℕ) (a b : ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ‖(T N i a b).coeff h‖ * y^h ≤ (‖b‖+‖a‖*y)^i * (‖a‖+‖b‖*y)^(N-i) := by
  have hu (l : ℕ) : ‖(1:ℂ[X]).coeff l‖ * y^l ≤ 1 := by
    by_cases hl : l=0 <;> simp [coeff_one,hl]
  have hv := append_many hy 1 hu a b (N-i)
  simp only [mul_one] at hv
  exact append_many hy _ hv b a i h

def q : ℝ := 77/100
def p : ℝ := 13/10
theorem qpos : 0 < q := by unfold q; norm_num
theorem ppos : 0 < p := by unfold p; norm_num

theorem forward {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1/136)
    (hi : i ≤ N) (h : ℕ) :
    ‖(T N i a b).coeff h‖ * (q/72)^h ≤ (1001/1000:ℝ)^N * (p/72)^i := by
  have hq := qpos
  have hp := ppos
  apply (row_norm _ _ _ _ _ (by positivity)).trans
  calc
    _ ≤ ((1001/1000)*(p/72))^i * ((1001/1000):ℝ)^(N-i) := by
      gcongr
      · unfold q p; linarith
      · unfold q; linarith
    _ = _ := by rw [mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hi]

theorem backward {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1/136)
    (hh : h ≤ N) (i : ℕ) :
    ‖(T N h a b).coeff i‖ * (72*p)^i ≤ (1698/1000:ℝ)^N * (72*q)^h := by
  have hq := qpos
  have hp := ppos
  apply (row_norm _ _ _ _ _ (by positivity)).trans
  calc
    _ ≤ ((1698/1000)*(72*q))^h * ((1698/1000):ℝ)^(N-h) := by
      gcongr
      · unfold q p; linarith
      · unfold p; linarith
    _ = _ := by rw [mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le hh]

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

def W (N h : ℕ) : ℝ := Real.sqrt (N.choose h)
def Z (N : ℕ) := Real.sqrt ((2:ℝ)^N)
def H (N : ℕ) := Real.sqrt ((17/10:ℝ)^N)

theorem wp (hh : h ≤ N) : 0 < W N h := by
  unfold W
  have := Nat.choose_pos hh
  positivity
theorem ws (N i : ℕ) : W N i ^ 2 = N.choose i := Real.sq_sqrt (by positivity)
theorem zp (N : ℕ) : 0 < Z N := by unfold Z; positivity
theorem hp (N : ℕ) : 0 < H N := by unfold H; positivity

theorem p_bound (he : e ≤ N) (hh : h ≤ N) :
    W N e * ‖(P N e).coeff h‖ ≤ Z N * W N h := by
  apply le_of_sq_le_sq _ (mul_nonneg (zp N).le (wp hh).le)
  rw [mul_pow,mul_pow,ws,ws,Z,Real.sq_sqrt (by positivity),← ortho hh]
  exact Finset.single_le_sum (f:=fun i => (N.choose i:ℝ)*‖(P N i).coeff h‖^2)
    (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))

theorem t_bound {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1/136)
    (hi : i ≤ N) (hh : h ≤ N) :
    W N i * ‖(T N i a b).coeff h‖ * 72^i ≤ H N * W N h * 72^h := by
  have x := congrArg (fun z : ℂ => ‖z‖) (reciprocal hi a b h)
  simp only [norm_mul,Complex.norm_natCast] at x
  have hq := qpos
  have hpp := ppos
  have f := forward ha hb hi h
  rw [div_pow q,div_pow p,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at f
  have g := mul_le_mul_of_nonneg_left (backward ha hb hh i)
    (show (0:ℝ) ≤ N.choose h by positivity)
  rw [← mul_assoc,← x] at g
  have fg := mul_le_mul f g (by positivity) (by positivity)
  apply le_of_sq_le_sq _ (by have := hp N; have := wp hh; positivity)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,ws,ws,H,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < q^h*p^i by positivity)
  have y := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1001/1000)*(1698/1000))
    (by norm_num : (1001/1000:ℝ)*(1698/1000) ≤ 17/10) N
  rw [mul_pow] at y
  refine (le_of_eq ?_).trans (fg.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right y (by positivity : (0:ℝ) ≤ N.choose h))
      (by positivity : (0:ℝ) ≤ (72^h)^2)) (by positivity))))
  · simp only [mul_pow]; ring
  · simp only [mul_pow]; ring

theorem homogenize (he : e ≤ N) (x y : ℂ[X]) (hy : y ≠ 0) :
    ∑ i ∈ Finset.range (N+1), C ((P N e).coeff i) * (x^i*y^(N-i)) =
      (y-x)^e * (y+x)^(N-e) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s:={z : ℂ | y.eval z ≠ 0}) _ (by
    have h : {z : ℂ | y.eval z ≠ 0} = (y.roots.toFinset : Set ℂ)ᶜ := by
      ext z
      simp [mem_roots hy]
    rw [h]
    exact (Finset.finite_toSet _).infinite_compl)
  intro z hz
  change y.eval z ≠ 0 at hz
  change eval z _ = eval z _
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_sub,eval_add]
  have hd := degree_block he 1 (-1) 1 1
  change (P N e).natDegree ≤ N at hd
  calc
    _ = (P N e).eval (x.eval z / y.eval z) * y.eval z ^ N := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_pow,show y.eval z ^ N = y.eval z ^ i * y.eval z ^ (N-i) by
        rw [← pow_add,Nat.add_sub_of_le a]]
      field_simp
    _ = _ := by
      rw [p_eval,show y.eval z ^ N = y.eval z ^ e * y.eval z ^ (N-e) by
        rw [← pow_add,Nat.add_sub_of_le he],mul_mul_mul_comm,← mul_pow,← mul_pow]
      field_simp

theorem transfer (he : e ≤ N) (h : ℕ) (A : ℂ) (ha : (1+A)/2 ≠ 0) :
    A^e * (P N e).coeff h =
      ∑ i ∈ Finset.range (N+1), (P N e).coeff i *
        (T N i ((1+A)/2) ((1-A)/2)).coeff h := by
  let a := (1+A)/2
  let b := (1-A)/2
  have yn : lin a b ≠ 0 := by
    intro e
    have q := congrArg (eval 0) e
    simp [lin] at q
    exact ha q
  have g := homogenize he (lin b a) (lin a b) yn
  have sub : lin a b - lin b a = C A * lin 1 (-1) := by
    rw [lin,lin,lin,show a = b + A by unfold a b;ring,map_add]
    simp only [map_neg,map_one];ring
  have add : lin a b + lin b a = lin 1 1 := by
    rw [lin,lin,lin,show a = 1-b by unfold a b;ring,map_sub]
    ring
  rw [sub,add,mul_pow,← map_pow,mul_assoc] at g
  have u := congrArg (fun p : ℂ[X] => p.coeff h) g
  simp only [finsetSum_coeff,coeff_C_mul] at u
  exact u.symm

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation OMA.A274721.Near

def tr (N i h : ℕ) : ℂ :=
  if i ≤ h then (-2)^i * ((N-i).choose (h-i):ℂ) else 0

theorem triangular (he : e ≤ N) (hh : h < K) :
    (P N e).coeff h = ∑ i : Fin K, bin e i.val * tr N i.val h := by
  have x : P N e = ∑ i ∈ Finset.range (e+1),
      C (bin e i * (-2)^i) * (X^i * (X+C 1)^(N-i)) := by
    have m : lin 1 (-1) = C (-2)*X + (X+C 1) := by simp [lin,map_ofNat]; ring
    have n : lin 1 1 = X+C 1 := by simp [lin,add_comm]
    rw [P,block,m,n,add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have il := Finset.mem_range.mp hi
    rw [show N-i=e-i+(N-e) by omega,pow_add,mul_pow,bin,map_mul,map_pow,map_natCast]
    ring
  rw [x,finsetSum_coeff,Fin.sum_univ_eq_sum_range (fun i => bin e i * tr N i h)]
  have p (i : ℕ) :
      (C (bin e i * (-2)^i) * (X^i * (X+C 1)^(N-i))).coeff h = bin e i * tr N i h := by
    rw [coeff_C_mul,coeff_X_pow_mul',tr]
    split
    · rw [coeff_X_add_C_pow,one_pow,one_mul,mul_assoc]
    · simp
  simp only [p]
  rcases le_total (e+1) K with hk|hk
  · apply Finset.sum_subset (Finset.range_mono hk)
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : e < j)]
  · symm
    apply Finset.sum_subset (Finset.range_mono hk)
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [tr,if_neg (by omega : ¬j ≤ h)]

def B (K N : ℕ) : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i h => tr N i.val h.val
def D (K N : ℕ) : Matrix (Col K) (Col K) ℂ := Matrix.fromBlocks (B K N) 0 0 (B K N)

theorem det_D (K N : ℕ) : ‖(D K N).det‖ = 2^(K*(K-1)) := by
  have hu : (B K N).IsUpperTriangular := by
    intro i j h
    exact if_neg (not_le_of_gt (show j.val < i.val from h))
  rw [D,Matrix.det_fromBlocks_zero₂₁,Matrix.det_of_isUpperTriangular hu,norm_mul,norm_prod]
  have h (i : Fin K) : ‖B K N i i‖ = 2^i.val := by
    simp [B,tr,norm_pow]
  simp only [h,Finset.prod_pow_eq_pow_sum,← pow_add,← mul_two,
    Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id_mul_two]

def m0 (E : Col K → ℕ) (G : Col K → ℂ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun i j => Sum.elim (fun h : Fin K => bin (E i) h.val)
    (fun h : Fin K => G i * bin (E i) h.val) j

def m1 (N : ℕ) (E : Col K → ℕ) (G : Col K → ℂ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun i j => Sum.elim (fun h : Fin K => (P N (E i)).coeff h.val)
    (fun h : Fin K => G i * (P N (E i)).coeff h.val) j

theorem det_m1 (E : Col K → ℕ) (G : Col K → ℂ) (hE : ∀ i, E i ≤ N) :
    ‖(m1 N E G).det‖ = ‖(m0 E G).det‖ * 2^(K*(K-1)) := by
  have g : m1 N E G = m0 E G * D K N := by
    ext i j : 1
    cases j with
    | inl h =>
      simpa [m1,m0,D,B,Matrix.mul_apply,Fintype.sum_sum_type] using triangular (hE i) h.isLt
    | inr h =>
      simp [m1,m0,D,B,Matrix.mul_apply,Fintype.sum_sum_type,triangular (hE i) h.isLt,
        Finset.mul_sum,mul_assoc]
  rw [g,Matrix.det_mul,norm_mul,det_D]

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

abbrev Pick (K N : ℕ) := Fin K → Option (Fin (N+1))

def scale (A : ℂ) (s : Pick K N) : Col K → ℂ :=
  Sum.elim (fun _ => 1) fun h =>
    match s h with
    | none => 1
    | some i => (T N i.val ((1+A)/2) ((1-A)/2)).coeff h.val

def part (s : Pick K N) (E : Col K → ℕ) (err : Col K → ℂ) :
    Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun r => Sum.elim (fun h => (P N (E r)).coeff h.val) fun h =>
    match s h with
    | none => err r * (P N (E r)).coeff h.val
    | some i => (P N (E r)).coeff i.val

def pieces (s : Pick K N) (E : Col K → ℕ) (err : Col K → ℂ) (A : ℂ) :=
  Matrix.of fun r j => scale A s j * part s E err r j

def elem (N : ℕ) (A u : ℂ) (e h : ℕ) : Option (Fin (N+1)) → ℂ
  | none => u * (P N e).coeff h
  | some i => (T N i.val ((1+A)/2) ((1-A)/2)).coeff h * (P N e).coeff i.val

theorem expand_det (E : Col K → ℕ) (err : Col K → ℂ) (A : ℂ)
    (ha : (1+A)/2 ≠ 0) (hE : ∀ i, E i ≤ N) :
    (m1 N E (fun i => A^E i + err i)).det = ∑ s : Pick K N, (pieces s E err A).det := by
  have he (r : Col K) (h : Fin K) :
      (A^E r + err r)*(P N (E r)).coeff h.val =
      ∑ i, elem N A (err r) (E r) h.val i := by
    rw [add_mul,transfer (hE r) _ A ha,Fintype.sum_option,add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (P N (E r)).coeff i * (T N i ((1+A)/2) ((1-A)/2)).coeff h.val)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (s : Pick K N)
    (σ : Equiv.Perm (Col K)) => ((Equiv.Perm.sign σ:ℤ):ℂ) * ∏ j, pieces s E err A (σ j) j)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.prod_sum_type]
  simp only [m1,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,he]
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [pieces,scale,part]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [pieces,Matrix.of_apply,scale,part,Sum.elim_inr]
    cases s i <;> simp [elem]

def good (s : Pick K N) : Finset (Fin K) :=
  Finset.univ.filter (fun h => (s h).isSome)

def pickVal (s : Pick K N) (h : Fin K) : ℕ := (s h).elim 0 Fin.val

theorem take_some {s : Pick K N} {h : Fin K} (hs : h ∈ good s) :
    ∃ i, s h = some i := by
  simpa [good,Option.isSome_iff_exists] using hs

theorem distinct {s : Pick K N} {E : Col K → ℕ} {err : Col K → ℂ} {A : ℂ}
    (hne : (pieces s E err A).det ≠ 0) :
    (∀ h ∈ good s, K ≤ pickVal s h) ∧ Set.InjOn (pickVal s) (good s) := by
  have ne : (part s E err).det ≠ 0 := by
    intro h
    apply hne
    rw [pieces,Matrix.det_mul_row,h,mul_zero]
  constructor
  · intro h hh
    obtain ⟨i,eq⟩ := take_some hh
    simp only [pickVal,eq,Option.elim_some]
    by_contra! lt
    apply ne
    apply Matrix.det_zero_of_column_eq (i:=Sum.inl (⟨i.val,lt⟩:Fin K))
      (j:=Sum.inr h) (by simp)
    intro r
    simp [part,eq]
  · intro g hg h hh eg
    obtain ⟨i,ei⟩ := take_some hg
    obtain ⟨j,ej⟩ := take_some hh
    simp only [pickVal,ei,ej,Option.elim_some] at eg
    have ij : i = j := Fin.ext eg
    by_contra hne
    apply ne
    apply Matrix.det_zero_of_column_eq (i:=Sum.inr g) (j:=Sum.inr h) (by simpa)
    intro r
    simp [part,ei,ej,ij]

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

theorem deficit_le {s : Finset (Fin K)} (f : Fin K → ℕ) (hf : Set.InjOn f s) (d : ℕ) :
    2 * (∑ h ∈ s, (d-f h)) ≤ d*(d+1) := by
  let R := s.image f
  have b : ∑ i ∈ R, (d-i) ≤ ∑ i ∈ Finset.range d, (d-i) := by
    calc
      _ ≤ ∑ i ∈ R ∪ Finset.range d, (d-i) :=
        Finset.sum_le_sum_of_subset (Finset.subset_union_left)
      _ = _ := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro i _ hi
        exact Nat.sub_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi))
  unfold R at b
  rw [Finset.sum_image hf,← Fin.sum_univ_eq_sum_range (fun i => d-i)] at b
  have := Sharp.range_sum d d le_rfl
  omega

theorem index_bound {s : Pick K N} {E : Col K → ℕ} {err : Col K → ℂ} {A : ℂ}
    (hne : (pieces s E err A).det ≠ 0) {d : ℕ} (hd : K = 2*d) :
    ∑ h ∈ good s, (K+h.val) ≤ (∑ h ∈ good s, pickVal s h) + d*d := by
  obtain ⟨hi,hj⟩ := distinct hne
  have b := deficit_le (s:=good s) (fun h => pickVal s h - K) (by
    intro g hg h hh he
    apply hj hg hh
    have := hi g hg
    have := hi h hh
    dsimp at he
    omega) d
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro g _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => K+h.val)
    (g:=fun h => pickVal s h + (d-(pickVal s h - K)) + (d-1-(K-1-h.val))) (by
      intro h hh
      have := hi h hh
      omega)
  simp only [Finset.sum_add_distrib] at a ⊢
  have t : d*(d+1)+(d-1)*(d-1+1) = 2*(d*d) := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.succ_sub_one]; ring
  omega

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

def loss (s : Pick K N) : Col K → ℝ := Sum.elim (fun _ => 1)
  (fun h => (1/42:ℝ)^K * if h ∈ good s then 72^(K+h.val) / 72^pickVal s h else 1)

theorem loss_pos (s : Pick K N) (j : Col K) : 0 < loss s j := by
  cases j <;> simp only [loss,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · split <;> positivity

theorem loss_total {s : Pick K N} {E : Col K → ℕ} {err : Col K → ℂ} {A : ℂ}
    (hne : (pieces s E err A).det ≠ 0) {d : ℕ} (hd : K = 2*d) :
    ∏ j, loss s j ≤ ((1/42:ℝ)^K)^K * 72^(d*d) := by
  rw [Fintype.prod_sum_type]
  simp only [loss,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
    div_le_iff₀ (by positivity),mul_comm,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (index_bound hne hd)

theorem entry_bound {A : ℂ} {E : Col K → ℕ} {err : Col K → ℂ} (s : Pick K N)
    (ha : ‖(1+A)/2‖ ≤ 1) (hb : ‖(1-A)/2‖ ≤ 1/136)
    (hk : K ≤ N) (hc : H N ≤ (1/42:ℝ)^K * 72^K)
    (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ (1/42:ℝ)^K)
    (r j : Col K) :
    W N (E r) * ‖pieces s E err A r j‖ ≤ Z N * W N (idx j) * loss s j := by
  cases j with
  | inl h =>
    simpa [pieces,part,scale,idx,loss] using p_bound (hE r) (show h.val ≤ N by omega)
  | inr h =>
    have hh : h.val ≤ N := by omega
    have we := wp (hE r)
    have wh := wp hh
    have z := zp N
    simp only [pieces,part,scale,Matrix.of_apply,idx,loss,Sum.elim_inr]
    cases hs : s h with
    | none =>
      simp [good,hs, -one_div]
      calc
        _ = W N (E r) * ‖(P N (E r)).coeff h.val‖ * ‖err r‖ := by ring
        _ ≤ _ := mul_le_mul (p_bound (hE r) hh) (herr r) (norm_nonneg _) (by positivity)
    | some i =>
      have hi : i.val ≤ N := by omega
      simp [good,hs,pickVal, -one_div]
      let u := ‖(T N i.val ((1+A)/2) ((1-A)/2)).coeff h.val‖
      rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
      calc
        _ = (W N (E r) * ‖(P N (E r)).coeff i.val‖) * u * 72^i.val := by unfold u; ring
        _ ≤ Z N * W N i.val * u * 72^i.val := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p_bound (hE r) hi)
            (norm_nonneg _)) (by positivity)
        _ = Z N * (W N i.val * u * 72^i.val) := by ring
        _ ≤ Z N * (H N * W N h.val * 72^h.val) :=
          mul_le_mul_of_nonneg_left (t_bound ha hb hi hh) z.le
        _ ≤ Z N * ((1/42:ℝ)^K * 72^K * W N h.val * 72^h.val) := by gcongr
        _ = _ := by rw [pow_add]; ring

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

theorem w1 (hi : i ≤ N) : 1 ≤ W N i := by
  apply le_of_sq_le_sq _ (wp hi).le
  rw [one_pow,ws]
  exact_mod_cast Nat.choose_pos hi

theorem wZ (N i : ℕ) : W N i ≤ Z N := by
  apply le_of_sq_le_sq _ (zp N).le
  rw [ws,Z,Real.sq_sqrt (by positivity)]
  exact_mod_cast Nat.choose_le_two_pow N i

theorem wsym (hi : i ≤ N) : W N (N-i) = W N i := by
  simp [W,Nat.choose_symm hi]

def outside (hn : N = 2*K+23) : Col K ↪ Fin (N+1) where
  toFun := Sum.elim (fun i => ⟨i.val,by omega⟩) (fun i => ⟨N-i.val,by omega⟩)
  inj' := by
    intro a b
    cases a <;> cases b <;> simp [Fin.ext_iff] <;> omega

theorem wprod (hn : N = 2*K+23) {E : Col K → ℕ}
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) :
    (∏ i : Col K, W N (idx i)) ≤ (∏ i, W N (E i)) * Z N ^ 24 := by
  let f : Fin (N+1) → ℝ := fun i => W N i.val
  let g : Col K ↪ Fin (N+1) :=
    ⟨fun i => ⟨E i,Nat.lt_succ_of_le (hE i)⟩, fun _ _ he => hi (congrArg Fin.val he)⟩
  let s := Finset.univ.map g
  have a : (∏ i : Col K, W N (idx i)) = ∏ i ∈ Finset.univ.map (outside hn), f i := by
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    cases i with
    | inl i => rfl
    | inr i => exact (wsym (show i.val ≤ N by omega)).symm
  rw [a]
  have f1 (i : Fin (N+1)) : 1 ≤ f i := w1 (by omega)
  refine (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun i _ => zero_le_one.trans (f1 i)) (fun i _ _ => f1 i)).trans ?_
  rw [← Finset.prod_mul_prod_compl s f]
  have h : sᶜ.card = 24 := by
    simp only [s,Finset.card_compl,Finset.card_map,Finset.card_univ,Col,
      Fintype.card_sum,Fintype.card_fin]
    omega
  have b : (∏ i ∈ s, f i) = ∏ i, W N (E i) := Finset.prod_map _ _ _
  rw [b,← h,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => zero_le_one.trans (f1 i)) (fun i _ => wZ N _))
    (Finset.prod_nonneg fun i _ => (wp (hE i)).le)

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

theorem card_col (K : ℕ) : Fintype.card (Col K) = 2*K := by
  simp [Col,two_mul]

theorem piece_bound {A : ℂ} {E : Col K → ℕ} {err : Col K → ℂ} (s : Pick K N)
    (ha : ‖(1+A)/2‖ ≤ 1) (hb : ‖(1-A)/2‖ ≤ 1/136)
    {d : ℕ} (hd : K = 2*d) (hn : N = 2*K+23) (hc : H N ≤ (1/42:ℝ)^K * 72^K)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ (1/42:ℝ)^K) :
    ‖(pieces s E err A).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+24) * (((1/42:ℝ)^K)^K * 72^(d*d))) := by
  have zp' := zp N
  by_cases hne : (pieces s E err A).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (pieces s E err A) (fun r => Z N / W N (E r))
    (fun j => W N (idx j) * loss s j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact entry_bound s ha hb (by omega) hc hE herr r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (loss_total hne hd)
    (Finset.prod_nonneg fun j _ => (loss_pos s j).le) (by positivity)) (by positivity))
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,mul_assoc,
    mul_comm (Z N ^ 24)]
  exact mul_le_mul_of_nonneg_left (wprod hn hE hi) (by positivity)

def cost (N K d : ℕ) : ℝ :=
  (N+2:ℝ)^K * ((2*K).factorial *
    (2^(K*K+24*K+12*N) * (((1/42:ℝ)^K)^K * 72^(d*d))))

theorem det_bound {A : ℂ} {E : Col K → ℕ} {err : Col K → ℂ}
    (ha : ‖(1+A)/2‖ ≤ 1) (ha' : (1+A)/2 ≠ 0) (hb : ‖(1-A)/2‖ ≤ 1/136)
    {d : ℕ} (hd : K = 2*d) (hn : N = 2*K+23) (hc : H N ≤ (1/42:ℝ)^K * 72^K)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ (1/42:ℝ)^K) :
    ‖(m0 E (fun r => A^E r + err r)).det‖ ≤ cost N K d := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,expand_det _ _ _ ha' hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun s _ => piece_bound s ha hb hd hn hc hE hi herr)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+24) = (2:ℝ)^(K*K+24*K+12*N)*2^(K*(K-1)) := by
    rw [show 2*K+24 = 2*(K+12) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    rw [hn]
    cases K with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost]
  push_cast
  exact le_of_eq (by ring)

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation OMA.A274721.Near

def A₀ := (-Complex.I)*α^16
theorem unit_a : ‖A₀‖ = 1 := by simp [A₀,norm_alpha]

theorem return_calc :
    let z := (-I)*J^16 - star J^16
    (0:ℤ) < z.norm ∧ 68^2*z.norm ≤ 17^16 := by
  decide +kernel

theorem return_est : A₀ ≠ 1 ∧ 68*‖A₀-1‖ ≤ 1 := by
  have h := return_calc
  let z := (-I)*J^16 - star J^16
  have h' : (0:ℝ) < z.norm ∧ (68:ℝ)^2*(z.norm:ℝ) ≤ 17^16 := by exact_mod_cast h
  have e : z.norm = ‖A₀-1‖^2 * (17:ℝ)^16 := by
    have e' : ι z = (A₀-1) * ι (star J)^16 := by
      rw [show z = _ from rfl,map_sub,map_mul,map_neg,map_I,map_pow,map_pow,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 16,
      pow_mul,norm_pi]
  rw [e,← mul_assoc] at h'
  constructor
  · intro he
    simp [he] at h'
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (mul_le_iff_le_one_left (by positivity : (0:ℝ)<17^16)).mp h'.2

theorem a_ne : A₀ ≠ 0 := norm_pos_iff.mp (by rw [unit_a]; norm_num)
theorem a_one : A₀ ≠ 1 := return_est.1

theorem a_bounds : ‖(1+A₀)/2‖ ≤ 1 ∧ (1+A₀)/2 ≠ 0 ∧ ‖(1-A₀)/2‖ ≤ 1/136 := by
  rw [norm_div,norm_div,Complex.norm_ofNat,norm_sub_rev]
  refine ⟨?_,?_,?_⟩
  · have := norm_add_le (1:ℂ) A₀
    rw [unit_a,norm_one] at this
    linarith
  · apply div_ne_zero _ (by norm_num)
    intro h
    have g := return_est.2
    rw [show A₀ = -1 by linear_combination h,show (-1:ℂ)-1 = -2 by norm_num,
      norm_neg,Complex.norm_ofNat] at g
    norm_num at g
  · linarith [return_est.2]

theorem tiny {L : ℕ} {c : GaussianInt} (h : (J^(32*L)*c).im = -1)
    (hl : 10 ≤ L) {j : ℕ} (hj : j < 12) :
    ‖twist (32*L) c ^ j - 1‖ ≤ (1/42:ℝ)^(12*L) := by
  have e : (j:ℝ) * 2 ≤ (3/2:ℝ)^L := by
    have : (j:ℝ) < 12 := by exact_mod_cast hj
    exact le_trans (b:=(3/2:ℝ)^10) (by linarith) (pow_le_pow_right₀ (by norm_num) hl)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (103/25)^(32*L) by positivity)
  calc
    _ ≤ ((j:ℝ)*‖twist (32*L) c - 1‖)*(103/25:ℝ)^(32*L) :=
      mul_le_mul_of_nonneg_right (diff_pow _ (norm_w h) _) (by positivity)
    _ ≤ (3/2:ℝ)^L := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (Sharp.diff_w h)
      (by positivity : (0:ℝ) ≤ j)).trans e
    _ ≤ _ := by
      rw [pow_mul,pow_mul,← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

variable {K n : ℕ}

def spanE (K : ℕ) := 32*(K/12)+384

abbrev Lines (K : ℕ) := Fin 12 × Fin (2*(K/12)+2)
abbrev Steps (K : ℕ) := Fin 12 × Fin (2*(K/12)+1)

def start (n j : ℕ) := (2*(n/32)+2)*j
def arg (n : ℕ) (r : Lines K) := start n r.1.val + r.2.val
def base (s : Steps K) : Lines K := (s.1,s.2.castSucc)
def nextLine (s : Steps K) : Lines K := (s.1,s.2.succ)
def remExp (n : ℕ) (r : Lines K) := 16 * arg n r - n*r.1.val

theorem arg_step (s : Steps K) (n : ℕ) : arg n (nextLine s) = arg n (base s) + 1 := by
  simp [arg,nextLine,base,add_assoc]

theorem arg_form (hn : n = 32*(K/12)) (r : Lines K) :
    16*arg n r = 16*r.2.val + 32*r.1.val + n*r.1.val := by
  rw [hn,arg,start,show 32*(K/12)/32 = K/12 by omega]
  ring

theorem arg_bounds (hn : n = 32*(K/12)) (r : Lines K) :
    n*r.1.val ≤ 16*arg n r ∧ 16*arg n r ≤ n*r.1.val+spanE K := by
  rw [arg_form hn]
  unfold spanE
  omega

theorem arg_up (hn : n = 32*(K/12)) (r : Lines K) :
    arg n r ≤ 2*K+23 := by
  have t := Nat.mul_le_mul_left (2*(n/32)+2) (show r.1.val ≤ 11 by omega)
  unfold arg start
  omega

theorem arg_mono (_hk : 0 < K ∧ K = 12*(K/12)) (hn : n = 32*(K/12)) {r s : Lines K}
    (h : r.1 < s.1) : arg n r < arg n s := by
  have q := Nat.mul_le_mul_left (2*(n/32)+2) (show r.1.val+1 ≤ s.1.val from h)
  rw [Nat.mul_add,Nat.mul_one] at q
  unfold arg start
  omega

theorem arg_inj (hk : 0 < K ∧ K = 12*(K/12)) (hn : n = 32*(K/12)) :
    Function.Injective (arg (K:=K) n) := by
  intro r s he
  have a : r.1 = s.1 := by
    rcases lt_trichotomy r.1 s.1 with h|h|h
    · exact False.elim ((arg_mono hk hn h).ne he)
    · exact h
    · exact False.elim ((arg_mono hk hn h).ne he.symm)
  unfold arg at he
  rw [a] at he
  exact Prod.ext a (Fin.ext (Nat.add_left_cancel he))

theorem nodes_inj (hk : 0 < K ∧ K = 12*(K/12)) (hn : n = 32*(K/12)) :
    Function.Injective (fun s : Steps K => (arg n (base s) : ℂ)) := by
  intro r s h
  change (arg n (base r):ℂ) = arg n (base s) at h
  have p := arg_inj hk hn (show arg n (base r) = arg n (base s) by exact_mod_cast h)
  have hh := congrArg Prod.fst p
  have hh2 := congrArg (fun t : Lines K => t.2.val) p
  exact Prod.ext hh (Fin.ext hh2)

theorem many_steps (_hk : 0 < K ∧ K = 12*(K/12)) : 2*K < Fintype.card (Steps K) := by
  simp only [Steps,Fintype.card_prod,Fintype.card_fin]
  omega


def osc (n : ℕ) (c : GaussianInt) (r : Lines K) : ℂ := A₀^arg n r * twist n c ^ r.1.val

theorem osc_step (n : ℕ) (c : GaussianInt) (s : Steps K) :
    osc n c (nextLine s) = A₀ * osc n c (base s) := by
  rw [osc,osc,arg_step,pow_succ',mul_assoc]
  rfl

theorem osc_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (r : Lines K) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n (norm_short sc)))

def cross (F G : ℂ[X]) : ℂ[X] :=
  taylor 1 F * G - C A₀ * (F * taylor 1 G)

theorem cross_zero {F G : ℂ[X]} (eq : cross F G = 0) : F = 0 ∨ G = 0 := by
  rw [cross,sub_eq_zero] at eq
  have e := congrArg leadingCoeff eq
  simp only [leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_C] at e
  by_contra! h
  have hm : F.leadingCoeff * G.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr h.1) (leadingCoeff_ne_zero.mpr h.2)
  exact a_one (mul_right_cancel₀ hm (e.symm.trans (one_mul _).symm))

theorem cross_degree {F G : ℂ[X]} (hf : F.natDegree < K) (hg : G.natDegree < K) :
    (cross F G).natDegree ≤ 2*K := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K = 12*(K/12)) (hn : n = 32*(K/12)) (hf : F.natDegree < K) (hg : G.natDegree < K)
    (rel : ∀ r : Lines K, F.eval (arg n r : ℂ) + osc n c r * G.eval (arg n r : ℂ) = 0) :
    F = 0 ∧ G = 0 := by
  have z : cross F G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) _
      ((cross_degree hf hg).trans_lt (many_steps hk))
    intro s
    rw [cross,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,taylor_eval,taylor_eval]
    have e := rel (nextLine s)
    rw [osc_step,arg_step,Nat.cast_succ] at e
    linear_combination (G.eval (arg n (base s):ℂ)) * e -
      (A₀ * G.eval ((arg n (base s):ℂ)+1)) * rel (base s)
  rcases cross_zero z with f|g
  · refine ⟨f,eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega)⟩
    intro s
    simpa only [f,eval_zero,zero_add,mul_eq_zero,osc_ne sc,false_or] using rel (base s)
  · refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega),g⟩
    intro s
    simpa only [g,eval_zero,mul_zero,add_zero] using rel (base s)


def den (K : ℕ) (c : GaussianInt) := (star J)^(spanE K) * c^12

def numerator (n : ℕ) (c : GaussianInt) (r : Lines K) :=
  (-I)^arg n r * (J^remExp n r * (star J)^(spanE K-remExp n r) * (star c)^r.1.val * c^(12-r.1.val))

theorem num_id {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : n = 32*(K/12)) (r : Lines K) :
    ι (numerator n c r) = ι (den K c) * osc n c r := by
  obtain ⟨lo,up⟩ := arg_bounds hk r
  have hr : remExp n r ≤ spanE K := by unfold remExp; omega
  have he : 16 * arg n r = remExp n r + n*r.1.val := by unfold remExp; omega
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  simp only [numerator,den,osc,twist,A₀,mul_pow (-Complex.I),map_neg,map_I,← pow_mul α 16,he,map_mul,map_pow,
    pow_add α,pow_mul α n,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(spanE K) = ι (star J)^(spanE K-remExp n r) * ι (star J)^(remExp n r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^12 = ι c^(12-r.1.val) * ι c^r.1.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [eq,eq']
  field_simp
  rw [α,div_pow]
  field_simp

def integral (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((arg n r).choose h.val : GaussianInt)
    | .inr h => numerator n c r * ((arg n r).choose h.val : GaussianInt)

def grid (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) ℂ :=
  Matrix.of fun r i => match i with
    | .inl h => bin (arg n r) h.val
    | .inr h => osc n c r * bin (arg n r) h.val

def scaleCol (c : GaussianInt) : Col K → ℂ := Sum.elim (fun _ => 1) (fun _ => ι (den K c))

theorem integral_scale {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : n = 32*(K/12))
    (r : Lines K) (i : Col K) :
    ι (integral n K c r i) = scaleCol c i * grid n K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K = 12*(K/12)) (hn : n = 32*(K/12))
    (x : Col K → ℂ) (hx : (grid n K c).mulVec x = 0) : x = 0 := by
  let a : Fin K → ℂ := fun i => x (.inl i)
  let b : Fin K → ℂ := fun i => x (.inr i)
  have rel : ∀ r : Lines K, (poly a).eval (arg n r : ℂ) +
      osc n c r * (poly b).eval (arg n r : ℂ) = 0 := by
    intro r
    rw [poly_eval,poly_eval,Finset.mul_sum]
    have e := congrFun hx r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,grid,
      Matrix.of_apply,mul_assoc,Pi.zero_apply] using e
  obtain ⟨ha,hb⟩ := no_relation sc hk hn (poly_deg a (by omega)) (poly_deg b (by omega)) rel
  funext j
  cases j with
  | inl i => exact congrFun (poly_inj a ha) i
  | inr i => exact congrFun (poly_inj b hb) i


theorem scale_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (i : Col K) :
    scaleCol c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den K _) ≠ 0
    rw [den,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ pibar_ne)
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        (norm_short sc)))

theorem integral_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K = 12*(K/12)) (hn : n = 32*(K/12))
    (x : Col K → ℂ) (hx : ((integral n K c).map ι).mulVec x = 0) :
    x = 0 := by
  have a := grid_inj sc hk hn (fun i => scaleCol c i * x i) (by
    funext r
    have e := congrFun hx r
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,integral_scale sc hn] at e
    simp only [Matrix.mulVec,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    ring)
  funext i
  exact (mul_eq_zero.mp (congrFun a i)).resolve_left (scale_ne sc i)


end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation
variable {L : ℕ}

theorem first_cost (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    2*K ≤ ∑ i, (f i).1.val := by
  have a := Sharp.floor_sum f (fun x => x.1.val) 6
  have h : (∑ x : Lines K, (6-x.1.val)) = (2*(K/12)+2)*21 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  rw [h,Fintype.card_fin] at a
  omega

theorem second_cost (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    (8*L-8)*K ≤ 16 * ∑ i, (f i).2.val := by
  have a := Sharp.floor_sum f (fun x => x.2.val) L
  have h : (∑ x : Lines K, (L-x.2.val)) = 6*(L*(L+1)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    have g := Sharp.range_sum (2*(K/12)+2) L (by omega)
    omega
  rw [h,Fintype.card_fin] at a
  have b := congrArg (fun z => z*L) he
  rw [Nat.sub_mul]
  have t : 8*K ≤ 8*L*K := by
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith

def reflect (K : ℕ) : Equiv.Perm (Lines K) := Equiv.prodCongr Fin.revPerm Fin.revPerm

theorem rem_form (hn : n = 32*(K/12)) (r : Lines K) :
    remExp n r = 16*r.2.val + 32*r.1.val := by
  rw [remExp,arg_form hn,Nat.add_sub_cancel]

theorem exponent_cost (hl : 10 ≤ L) (he : K = 12*L)
    (hn : n = 32*(K/12)) (f : Fin K ↪ Lines K) :
    (8*L-8)*K ≤ ∑ i, remExp n (f i) := by
  refine (second_cost hl he f).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [rem_form hn]
  omega

theorem other_cost (hl : 10 ≤ L) (he : K = 12*L)
    (hn : n = 32*(K/12)) (f : Fin K ↪ Lines K) :
    (8*L-8)*K ≤ ∑ i, (spanE K - remExp n (f i)) := by
  refine (second_cost hl he (f.trans (reflect K).toEmbedding)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change 16*(f i).2.rev.val ≤ _
  rw [Fin.val_rev,rem_form hn]
  unfold spanE
  omega

theorem other_first (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    3*K ≤ ∑ i, (12-(f i).1.val) := by
  have b := first_cost hl he (f.trans (reflect K).toEmbedding)
  have h : 3*K = 2*K + ∑ _ : Fin K, 1 := by simp; omega
  rw [h]
  apply le_trans (Nat.add_le_add_right b _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change (f i).1.rev.val+1 ≤ _
  rw [Fin.val_rev]
  omega

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open OMA.A274721.Interpolation
variable {K n r : ℕ}

def common (r K : ℕ) (c : GaussianInt) :=
  (J^((8*r-8)*K) * star J^((8*r-8)*K)) * star c^(2*K) * c^(3*K)

theorem numerator_prod (hr : 10 ≤ r) (he : K = 12*r)
    (hn : n = 32*(K/12)) (c : GaussianInt) (f : Fin K ↪ Lines K) :
    common r K c ∣ ∏ i, numerator n c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost hr he hn f))
    (pow_dvd_pow (star J) (other_cost hr he hn f)))
    (pow_dvd_pow (star c) (first_cost hr he f))) (pow_dvd_pow c (other_first hr he f))

theorem shared_divisor (hr : 10 ≤ r) (he : K = 12*r)
    (hn : n = 32*(K/12)) (c : GaussianInt) (f : Col K ↪ Lines K) :
    common r K c ∣ ((integral n K c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Lines K := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  apply (numerator_prod hr he hn c g).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_mul_right _ _

theorem common_abs (r K : ℕ) (c : GaussianInt) :
    mag (common r K c) = (17^((8*r-8)) * mag c ^ 5)^K := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm ((8*r-8)*K) 2,pow_mul,h1,mul_assoc,← pow_add,mul_pow,
    ← pow_mul,← pow_mul,show 2*K+3*K=5*K by omega]

theorem den_abs (he : K = 12*r) (c : GaussianInt) :
    ‖ι (den K c)‖ = 17^((16*r+192)) * mag c ^ 12 := by
  rw [den,map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,length_star,
    show spanE K = 2*((16*r+192)) by unfold spanE; omega,pow_mul,Near.norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hr : 10 ≤ r) (he : K = 12*r) (hn : n = 32*(K/12)) :
    ∃ f : Col K ↪ Lines K, 1 ≤ (17^((8*r+200)) * mag c ^ 7)^K *
      ‖((grid n K c).submatrix f id).det‖ := by
  have hk : 0 < K ∧ K = 12*(K/12) := by omega
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  obtain ⟨x,hx⟩ := shared_divisor hr he hn c f
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; contradiction
  have pos : 0 < mag (common r K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  apply le_trans (b:=mag (((integral n K c).submatrix f id).det))
  · rw [hx,mag_mul]
    exact le_mul_of_one_le_right pos.le (mag_lb hnz)
  have u : ι.mapMatrix ((integral n K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol c j * ((grid n K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hn _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs he,common_abs,← mul_assoc,← mul_pow]
  congr 2
  rw [show (16*r+192) = (8*r-8)+(8*r+200) by omega,pow_add,show 12=5+7 by decide,pow_add]
  ring

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation
variable {L : ℕ}

def ε : ℝ := 1001/1000

theorem e1 : 1 ≤ ε := by unfold ε; norm_num
theorem epos : 0 < ε := zero_lt_one.trans_le e1
theorem exp_bound {a b : ℕ} (h : 1000*a ≤ b) : (2:ℝ)^a ≤ ε^b := by
  have q := Near.power_diff (le_refl 1) e1 1000
  have t : 2 ≤ ε^1000 := by
    apply le_trans _ q
    rw [one_pow,ε]
    norm_num
  apply le_trans _ (pow_le_pow_right₀ e1 h)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) t _

theorem h_ineq (hk : 12000 ≤ K) (hn : N = 2*K+23) :
    H N ≤ (1/42:ℝ)^K * 72^K := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [H,Real.sq_sqrt (by positivity),hn,pow_add]
  calc
    _ ≤ (17/10:ℝ)^(2*K) * ε^(2*K) := by
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num)
        (by norm_num : (17/10:ℝ) ≤ 2) 23).trans (exp_bound (by omega))) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm 2 K]
      exact pow_le_pow_left₀ (by have := epos; positivity) (by unfold ε; norm_num) _

theorem upper_grid {c : GaussianInt} (sc : (J^(32*L)*c).im = -1)
    (hl : 1000 ≤ L) (he : K = 12*L) (f : Col K ↪ Lines K) :
    ‖((grid (32*L) K c).submatrix f id).det‖ ≤ cost (2*K+23) K (6*L) := by
  let E (r : Col K) := arg (32*L) (f r)
  let err (r : Col K) := A₀^E r * (twist (32*L) c ^ (f r).1.val - 1)
  have er (r : Col K) : ‖err r‖ ≤ (1/42:ℝ)^K := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact (tiny sc (by omega) (f r).1.isLt).trans_eq (by rw [he])
  have eq : (grid (32*L) K c).submatrix f id = m0 E (fun r => A₀^E r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,osc,err,E]
      ring
  rw [eq]
  exact det_bound a_bounds.1 a_bounds.2.1 a_bounds.2.2 (by omega) rfl
    (h_ineq (by omega) rfl) (fun i => arg_up (by omega) (f i))
    ((arg_inj (by omega) (by omega)).comp f.injective) er

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

variable {L : ℕ}

theorem e_linear (hk : 20000 ≤ K) : (K:ℝ) ≤ ε^K := by
  induction K, hk using Nat.le_induction with
  | base =>
    exact le_trans (by norm_num : ((20000:ℕ):ℝ) ≤ 2^20) (exp_bound (by decide))
  | succ k hk ih =>
    rw [Nat.cast_succ,pow_succ]
    have a : (20000:ℝ) ≤ k := by exact_mod_cast hk
    apply le_trans _ (mul_le_mul_of_nonneg_right ih epos.le)
    unfold ε
    linarith

theorem exp_cost (hk : 2000000 ≤ K) :
    (17:ℝ)^200 * (3*K) * (2*K)^2 * 2^49 ≤ (201/200:ℝ)^K := by
  have x := e_linear (show 20000 ≤ K by omega)
  have hp := epos
  have t : (17:ℝ)^200 * 12 * 2^49 ≤ ε^K := by
    apply le_trans _ (exp_bound (a:=1060) (by omega))
    rw [show 1060=10*106 by decide,pow_mul]
    norm_num
  calc
    _ = ((17:ℝ)^200 * 12 * 2^49) * (K:ℝ)^3 := by ring
    _ ≤ ε^K * (ε^K)^3 := by gcongr
    _ = (ε^4)^K := by rw [← pow_mul ε 4,Nat.mul_comm 4 K,pow_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by unfold ε; norm_num) _

theorem final_factor (hl : 3000000 ≤ L) (he : K = 12*L) :
    (17:ℝ)^(8*L+200) * (27/25)^K * (3*K) * (2*K)^2 *
      2^(K+49) * (1/42)^K * 72^(3*L) < 1 := by
  have a := exp_cost (show 2000000 ≤ K by omega)
  calc
    _ = (17^200 * (3*(K:ℝ)) * (2*K)^2 * 2^49) *
          (17^(8*L) * 72^(3*L) * (2*(27/25)*(1/42))^K) := by
      rw [pow_add,pow_add]
      simp only [mul_pow]
      ring
    _ ≤ (201/200:ℝ)^K * (17^(8*L) * 72^(3*L) * (2*(27/25)*(1/42))^K) :=
      mul_le_mul_of_nonneg_right a (by positivity)
    _ < 1 := by
      rw [he,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
      apply pow_lt_one₀ (by positivity) _ (by omega)
      norm_num

set_option maxRecDepth 4000 in
theorem total_est {z : ℝ} (hl : 3000000 ≤ L) (he : K = 12*L)
    (hz : 0 ≤ z) (hc : z ≤ (27/25:ℝ)^K) :
    ((17:ℝ)^(8*L+200) * z)^K * cost (2*K+23) K (6*L) < 1 := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have e1' : ((↑(2*K+23:ℕ):ℝ) + 2) ≤ 3*K := by
    have a : (25:ℝ) ≤ K := by exact_mod_cast (show 25 ≤ K by omega)
    push_cast
    linarith
  have e2 : K*K+24*K+12*(2*K+23) ≤ (K+49)*K := by
    rw [Nat.add_mul K 49 K]
    rw [Nat.add_assoc]
    apply Nat.add_le_add_left
    linarith
  have e3 : 6*L*(6*L) = 3*L*K := by rw [he]; ring
  unfold cost
  rw [e3]
  calc
    _ ≤ (17^(8*L+200) * (27/25:ℝ)^K)^K * ((3*(K:ℝ))^K * (((2*(K:ℝ))^2)^K *
        (2^((K+49)*K) * (((1/42:ℝ)^K)^K * 72^(3*L*K))))) := by gcongr; norm_num
    _ = ((17:ℝ)^(8*L+200) * (27/25)^K * (3*K) * (2*K)^2 *
        2^(K+49) * (1/42)^K * 72^(3*L))^K := by
      rw [pow_mul (2:ℝ) (K+49),pow_mul (72:ℝ) (3*L)]
      simp only [mul_pow]
      ring
    _ < 1 := pow_lt_one₀ (by positivity) (final_factor hl he) (by omega)

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation
variable {L : ℕ}

theorem exponential {c : GaussianInt} (sc : (J^(32*L)*c).im = -1)
    (hl : 3000000 ≤ L) : (27/25:ℝ)^(12*L) < mag c ^ 7 := by
  obtain ⟨f,hf⟩ := lower_grid sc (by omega : 10 ≤ L) (rfl : 12*L = 12*L) (by omega)
  have b := upper_grid sc (by omega) (rfl : 12*L = 12*L) f
  by_contra! hc
  have hm : 0 ≤ mag c := norm_nonneg _
  have e := total_est hl (rfl : 12*L = 12*L) (pow_nonneg hm 7) hc
  exact e.not_ge (hf.trans (mul_le_mul_of_nonneg_left b (by positivity)))

theorem small_base : (10041/10000:ℝ)^224 * ε ≤ (27/25:ℝ)^12 := by
  rw [show 224=56*4 by decide,pow_mul]
  unfold ε
  norm_num

theorem absorb (hl : 3000000 ≤ L) (hn : n ≤ 32*L+31) :
    ((5:ℝ)^31 * (10041/10000)^n)^7 ≤ (27/25:ℝ)^(12*L) := by
  have t : ((5:ℝ)^31 * (10041/10000)^31)^7 ≤ ε^L := by
    rw [← mul_pow,← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (5:ℝ)*(10041/10000) ≤ 2^3) _).trans ?_
    rw [← pow_mul]
    exact exp_bound (by omega)
  calc
    _ ≤ ((5:ℝ)^31 * (10041/10000)^(32*L+31))^7 := by gcongr; norm_num
    _ = ((10041/10000:ℝ)^224)^L * ((5:ℝ)^31 * (10041/10000)^31)^7 := by
      rw [pow_add,mul_left_comm,mul_pow,← pow_mul,← pow_mul]
      rw [show 32*L*7 = 224*L by ring]
    _ ≤ ((10041/10000:ℝ)^224)^L * ε^L := mul_le_mul_of_nonneg_left t (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,pow_mul (27/25:ℝ)]
      exact pow_le_pow_left₀ (by have := epos; positivity) small_base _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (10041/10000:ℝ)^n < mag c := by
  let L := n/32
  have hl : 3000000 ≤ L := by unfold L; omega
  have hb : n ≤ 32*L+31 := by unfold L; omega
  have he : 32*L+(n-32*L) = n := by unfold L; omega
  have sc' : (J^(32*L)*(J^(n-32*L)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hl hb).trans_lt (exponential sc' hl)
  rw [mag_mul,show mag (J^(n-32*L)) = mag J ^ (n-32*L) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  by_contra! h
  apply a.not_ge
  have j : mag J^(n-32*L) ≤ 5^31 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  gcongr

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (10041/10000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (414/100:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 414/100
  let b : ℝ := 17 * (10041/10000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith

end
end OMA.A274721.Rotation


namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem cn (x : ℂ) : conj x * x = (↑(‖x‖^2):ℂ) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem gram (a b c d : ℂ) :
    (‖a‖^2+‖c‖^2)*(‖b‖^2+‖d‖^2) - ‖conj a*b+conj c*d‖^2 =
    ‖a*d-b*c‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,← cn,
    map_sub,map_add,map_mul,starRingEnd_self_apply]
  ring

theorem eigen {x y : ℝ} (z : ℂ) (h0 : 0 ≤ y) (hy : y < 1)
    (he : x*y-‖z‖^2 = 1) (ht : x+y ≤ 5/2) :
    ∃ L : ℝ, 1 ≤ L ∧ L ≤ 2 ∧ (L-y)*(L-x) = ‖z‖^2 ∧ x+y = L+L⁻¹ := by
  have h : 2 ≤ x+y := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 2-x-y by linarith)]
  let s := Real.sqrt ((x+y)^2-4)
  have hs : s^2 = (x+y)^2-4 := Real.sq_sqrt (by nlinarith)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  have up : s ≤ 3/2 := by nlinarith
  let L := (x+y+s)/2
  have hl : 1 ≤ L := by unfold L; linarith
  refine ⟨L,hl,by unfold L; linarith,?_,?_⟩
  · unfold L; nlinarith
  · have hn : L ≠ 0 := by linarith
    have eq : (x+y-L)*L = 1 := by unfold L; nlinarith
    rw [← sub_eq_iff_eq_add']
    field_simp
    exact (mul_comm _ _).trans eq

theorem shear {a b : ℂ} (hu : ‖a‖^2+‖b‖^2 = 1) (hb : ‖b‖ ≤ 1/136) (hb' : b ≠ 0) :
    let u := (96:ℂ)*b
    let v := b/96
    ‖a‖^2+‖v‖^2 < 1 ∧
    ‖u‖^2+‖a‖^2+(‖a‖^2+‖v‖^2) ≤ 5/2 := by
  dsimp
  rw [norm_mul,norm_div,Complex.norm_ofNat]
  have ht := norm_pos_iff.mpr hb'
  constructor <;> nlinarith

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def Frame (a b c d l r : ℂ) : Prop :=
  conj a*a+conj c*c=l ∧ conj b*b+conj d*d=r ∧ conj a*b+conj c*d=0

theorem vector {x y L : ℝ} {z : ℂ} (hy : y < 1) (hl : 1 ≤ L)
    (he : (L-y)*(L-x)=‖z‖^2) :
    ∃ u w : ℂ, conj u*u+conj w*w=1 ∧
      x*u+z*w=L*u ∧ conj z*u+y*w=L*w := by
  let m := Real.sqrt ((L-y)^2+‖z‖^2)
  have h : 0 < L-y := by linarith
  have mp : 0 < m := by unfold m; positivity
  have m0 : (m:ℂ) ≠ 0 := by exact_mod_cast mp.ne'
  have n : (m:ℂ)^2 = (L-y:ℂ)^2+conj z*z := by
    rw [cn]
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ (L-y)^2+‖z‖^2 by positivity)
  have t : (L-y:ℂ)*(L-x:ℂ)=conj z*z := by
    rw [cn]
    exact_mod_cast he
  refine ⟨(L-y:ℂ)/m,conj z/m,?_,?_,?_⟩
  · simp [div_eq_mul_inv]
    field_simp
    linear_combination -n
  · field_simp
    linear_combination -t
  · field_simp
    ring

theorem rotate {a b c d u w l r : ℂ} (hu : conj u*u+conj w*w=1)
    (hx : (conj a*a+conj c*c)*u+(conj a*b+conj c*d)*w=l*u)
    (hy : (conj b*a+conj d*c)*u+(conj b*b+conj d*d)*w=l*w)
    (ht : conj a*a+conj c*c+(conj b*b+conj d*d)=l+r) :
    Frame (a*u+b*w) (-a*conj w+b*conj u) (c*u+d*w) (-c*conj w+d*conj u) l r := by
  have e : conj (a*u+b*w)*(a*u+b*w)+conj (c*u+d*w)*(c*u+d*w)=l := by
    simp only [map_add,map_mul]
    linear_combination conj u * hx + conj w * hy + l * hu
  refine ⟨e,?_,?_⟩
  · simp only [map_add,map_mul,map_neg,starRingEnd_self_apply] at e ⊢
    linear_combination ht + (conj a*a+conj c*c+(conj b*b+conj d*d))*hu - e
  · apply (map_eq_zero_iff (starRingEnd ℂ) (by exact (starRingEnd ℂ).injective)).mp
    simp only [map_add,map_mul,map_neg,starRingEnd_self_apply]
    linear_combination -w * hx + u * hy

theorem svd (a b c d : ℂ) (h : ‖a*d-b*c‖=1) (hy : ‖b‖^2+‖d‖^2<1)
    (ht : ‖a‖^2+‖c‖^2+(‖b‖^2+‖d‖^2) ≤ 5/2) :
    ∃ (L : ℝ) (u w : ℂ), (1 ≤ L ∧ L ≤ 2) ∧ conj u*u+conj w*w=1 ∧
    Frame (a*u+b*w) (-a*conj w+b*conj u) (c*u+d*w) (-c*conj w+d*conj u) L (↑(L⁻¹):ℂ) := by
  obtain ⟨L,hl,hl',he,hh⟩ := eigen (conj a*b+conj c*d) (by positivity) hy
    ((gram a b c d).trans (by rw [h,one_pow])) ht
  obtain ⟨u,w,hu,hx,hw⟩ := vector hy hl he
  refine ⟨L,u,w,⟨hl,hl'⟩,hu,rotate hu ?_ ?_ ?_⟩
  · simp only [Complex.ofReal_add] at hx
    rw [cn,cn c]
    exact hx
  · simp only [Complex.ofReal_add,map_add,map_mul,starRingEnd_self_apply] at hw
    rw [cn b,cn d]
    convert hw using 1
    ring
  · rw [cn,cn c,cn b,cn d]
    exact_mod_cast hh

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

variable {a b c f : ℂ} {l r : ℝ}

theorem mixed (hf : Frame a b c f l r) (z : ℂ) :
    (conj a+conj b*z)*b+(conj c+conj f*z)*f = r*z ∧
    (conj a+conj b*z)*a+(conj c+conj f*z)*c = l := by
  rcases hf with ⟨h₁,h₂,h₃⟩
  have g := congrArg (starRingEnd ℂ) h₃
  simp only [map_add,map_mul,map_zero,starRingEnd_self_apply] at g
  constructor
  · linear_combination h₃ + z * h₂
  · linear_combination h₁ + z * g

theorem ortho_frame (hf : Frame a b c f l r) (_hh : h ≤ N) :
    ∑ e ∈ Finset.range (N+1), (N.choose e : ℝ) * ‖(block N e a b c f).coeff h‖^2 =
      (N.choose h:ℝ)*r^h*l^(N-h) := by
  have ha : ∑ e ∈ Finset.range (N+1),
      C ((N.choose e:ℂ)*(block N e a b c f).coeff h) *
        (block N e a b c f).map (starRingEnd ℂ) =
      C ((N.choose h:ℂ)*r^h*l^(N-h)) * X^h := by
    apply Polynomial.funext
    intro z
    rw [eval_finsetSum]
    have t := weighted N h a b c f (conj a+conj b*z) (conj c+conj f*z)
    rw [(mixed hf z).1,(mixed hf z).2,mul_pow] at t
    simp [Rotation.block,lin] at t ⊢
    convert t using 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring
  have ht := congrArg (fun p : ℂ[X] => p.coeff h) ha
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,if_true,mul_one,coeff_map] at ht
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]

theorem frame_bound (hf : Frame a b c f l r) (hi : i ≤ N) (hh : h ≤ N) :
    (W N i * ‖(block N i a b c f).coeff h‖)^2 ≤ W N h ^ 2 * r^h * l^(N-h) := by
  rw [mul_pow,ws,ws,← ortho_frame hf hh]
  exact Finset.single_le_sum (f:=fun i => (N.choose i:ℝ)*‖(block N i a b c f).coeff h‖^2)
    (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))

def cap (N d h : ℕ) : ℝ := Real.sqrt 2 ^ (N-2*min h d)

theorem cap_pos (N d h : ℕ) : 0 < cap N d h := by unfold cap; positivity

theorem frame_up (hf : Frame a b c f l (↑(l⁻¹):ℂ)) (hl : 1 ≤ l ∧ l ≤ 2)
    (hi : i ≤ N) (hh : h ≤ N) (hd : 2*d ≤ N) :
    W N i * ‖(block N i a b c f).coeff h‖ ≤ W N h * cap N d h := by
  have hl0 := zero_lt_one.trans_le hl.1
  have q := min_le_left h d
  have u := min_le_right h d
  have wh := wp hh
  apply le_of_sq_le_sq _ (mul_nonneg wh.le (cap_pos _ _ _).le)
  refine (frame_bound (l:=l) (r:=l⁻¹) hf hi hh).trans ?_
  rw [mul_pow,cap,← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt (by norm_num),
    mul_assoc,inv_pow,inv_mul_eq_div]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have y : l^(N-h) ≤ 2^(N-2*min h d)*l^h := by
    calc
      _ ≤ l^(N-2*min h d+h) := pow_le_pow_right₀ hl.1 (by omega)
      _ ≤ _ := by rw [pow_add]; gcongr; exact hl.2
  exact y

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}
theorem block_subst (a b c f : ℂ) (he : e ≤ N) (x y : ℂ[X]) (hy : y ≠ 0) :
    ∑ i ∈ Finset.range (N+1), C ((Rotation.block N e a b c f).coeff i) * (x^i*y^(N-i)) =
      (C a * y+C b * x)^e * (C c * y+C f * x)^(N-e) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s:={z : ℂ | y.eval z ≠ 0}) _ (by
    have h : {z : ℂ | y.eval z ≠ 0} = (y.roots.toFinset : Set ℂ)ᶜ := by
      ext z
      simp [mem_roots hy]
    rw [h]
    exact (Finset.finite_toSet _).infinite_compl)
  intro z hz
  change y.eval z ≠ 0 at hz
  change eval z _ = eval z _
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add]
  have hd := degree_block he a b c f
  change (Rotation.block N e a b c f).natDegree ≤ N at hd
  calc
    _ = (Rotation.block N e a b c f).eval (x.eval z / y.eval z) * y.eval z ^ N := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_pow,show y.eval z ^ N = y.eval z ^ i * y.eval z ^ (N-i) by
        rw [← pow_add,Nat.add_sub_of_le a]]
      field_simp
    _ = _ := by
      simp only [Rotation.block,lin,eval_mul,eval_pow,eval_add,eval_C,eval_X]
      rw [show y.eval z ^ N = y.eval z ^ e * y.eval z ^ (N-e) by
        rw [← pow_add,Nat.add_sub_of_le he],mul_mul_mul_comm,← mul_pow,← mul_pow]
      field_simp


theorem repl {u w : ℂ} (hu : conj u*u+conj w*w=1) (a b : ℂ) :
    C (a*u+b*w)*lin (conj u) (conj w) + C (-a*conj w+b*conj u)*lin (-w) u =
    lin a b := by
  have g := congrArg (C : ℂ →+* ℂ[X]) hu
  simp only [lin,map_add,map_mul,map_one,map_neg] at g ⊢
  linear_combination (C a + C b * X) * g

theorem product_formula {u w : ℂ} (hu : conj u*u+conj w*w=1)
    (a b c f : ℂ) (hi : i ≤ N) (h : ℕ) :
    (Rotation.block N i a b c f).coeff h =
      ∑ j : Fin (N+1),
        (Rotation.block N i (a*u+b*w) (-a*conj w+b*conj u) (c*u+f*w) (-c*conj w+f*conj u)).coeff j.val *
        (Rotation.block N j.val (-w) u (conj u) (conj w)).coeff h := by
  have hn : lin (conj u) (conj w) ≠ 0 := by
    intro he
    have h0 := congrArg (eval 0) he
    have h1 := congrArg (eval 1) he
    simp [lin] at h0
    simp [lin,h0] at h1
    simp [h0,h1] at hu
  have g := block_subst (a*u+b*w) (-a*conj w+b*conj u) (c*u+f*w) (-c*conj w+f*conj u)
    hi (lin (-w) u) (lin (conj u) (conj w)) hn
  rw [repl hu,repl hu] at g
  have v := congrArg (fun p : ℂ[X] => p.coeff h) g
  simp only [finsetSum_coeff,coeff_C_mul] at v
  rw [Fin.sum_univ_eq_sum_range (fun j => (Rotation.block N i (a*u+b*w)
    (-a*conj w+b*conj u) (c*u+f*w) (-c*conj w+f*conj u)).coeff j *
      (Rotation.block N j (-w) u (conj u) (conj w)).coeff h)]
  exact v.symm

theorem comp_coeff (p : ℂ[X]) (x : ℂ) (h : ℕ) :
    (p.comp (C x * X)).coeff h = p.coeff h * x^h := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
      ← mul_assoc,← map_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    split <;> simp_all

theorem scaling (N i h : ℕ) (a b : ℂ) :
    (96:ℂ)^i * (T N i a b).coeff h =
    (Rotation.block N i (96*b) a a (b/96)).coeff h * 96^h := by
  let g := Rotation.block N i (96*b) a a (b/96)
  have t : C ((96:ℂ)^i) * T N i a b = g.comp (C 96 * X) := by
    simp only [g,Rotation.block,T,mul_comp,pow_comp]
    simp only [lin,add_comp,mul_comp,C_comp,X_comp,map_mul]
    have h1 : C (b/96) * (C (96:ℂ) * X) = C b * X := by rw [← mul_assoc,← map_mul]; norm_num
    rw [h1]
    rw [map_pow,← mul_assoc,← mul_pow]
    congr 2
    ring
  have e := congrArg (fun p : ℂ[X] => p.coeff h) t
  rw [coeff_C_mul] at e
  exact e.trans (comp_coeff _ _ _)

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

structure Factors (N d : ℕ) where
  U : Fin (N+1) → Fin (N+1) → ℂ
  V : Fin (N+1) → ℕ → ℂ
  ub : ∀ i j, W N i.val * ‖U i j‖ ≤ W N j.val * cap N d j.val / 96^i.val
  vb : ∀ j h, h ≤ N → W N j.val * ‖V j h‖ ≤ W N h * 96^h
  identity : ∀ (i : Fin (N+1)) h, (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h

theorem exists_factors (hd : 2*d ≤ N) : Nonempty (Factors N d) := by
  let a := (1+A₀)/2
  let b := (1-A₀)/2
  have bs : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr a_one.symm) (by norm_num)
  have ua : ‖a‖^2+‖b‖^2=1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,← cn,← cn,Complex.ofReal_one]
    have x : conj A₀ * A₀ = 1 := by rw [cn,unit_a,one_pow,Complex.ofReal_one]
    simp [a,b,div_eq_mul_inv,map_ofNat]
    linear_combination x / 2
  have e : ‖96*b*(b/96)-a*a‖ = 1 := by
    rw [show 96*b*(b/96)-a*a = -A₀ by unfold a b;ring,norm_neg,unit_a]
  obtain ⟨y,t⟩ := shear ua a_bounds.2.2 bs
  obtain ⟨L,u,w,hL,hu,hf⟩ := svd _ _ _ _ e y t
  let X (i : Fin (N+1)) := Rotation.block N i.val
    (96*b*u+a*w) (-(96*b)*conj w+a*conj u) (a*u+b/96*w) (-a*conj w+b/96*conj u)
  let Y (j : Fin (N+1)) := Rotation.block N j.val (-w) u (conj u) (conj w)
  refine ⟨⟨fun i j => (X i).coeff j.val / 96^i.val,fun j h => (Y j).coeff h * 96^h,
    ?_,?_,?_⟩⟩
  · intro i j
    rw [norm_div,norm_pow,Complex.norm_ofNat,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (frame_up hf hL (by omega) (by omega) hd) (by positivity)
  · intro j h hh
    have hf' : Frame (-w) u (conj u) (conj w) 1 1 := by
      simp only [Frame,map_neg,starRingEnd_self_apply]
      refine ⟨?_,?_,?_⟩
      · linear_combination hu
      · linear_combination hu
      · ring
    have g := frame_bound (l:=1) (r:=1) (by simpa using hf') (show j.val ≤ N by omega) hh
    simp only [one_pow,mul_one] at g
    rw [norm_mul,norm_pow,Complex.norm_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq g (wp hh).le) (by positivity)
  · intro i h
    change (T N i.val a b).coeff h = _
    apply mul_left_cancel₀ (show (96:ℂ)^i.val ≠ 0 by exact pow_ne_zero _ (by norm_num))
    rw [scaling,product_formula hu _ _ _ _ (by omega),Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (X i).coeff j.val * (Y j).coeff h * 96^h = _
    field_simp

theorem action {E : ℕ} (g : Factors N d) (he : E ≤ N) (h : ℕ) :
    A₀^E * (Rotation.P N E).coeff h =
      ∑ j, (∑ i : Fin (N+1), (Rotation.P N E).coeff i.val * g.U i j) * g.V j h := by
  rw [transfer he _ _ a_bounds.2.1,
    ← Fin.sum_univ_eq_sum_range (fun i => (Rotation.P N E).coeff i *
      (T N i ((1+A₀)/2) ((1-A₀)/2)).coeff h)]
  simp only [g.identity,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def two (F G : Col K → Fin K → ℂ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.of fun r => Sum.elim (F r) (G r)

theorem expand {I : Type} [Fintype I] (F G : Col K → Fin K → ℂ)
    (B : Col K → Fin K → I → ℂ) (eq : ∀ r h, G r h = ∑ i, B r h i) :
    (two F G).det = ∑ s : Fin K → I, (two F (fun r h => B r h (s h))).det := by
  classical
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (s : Fin K → I)
    (σ : Equiv.Perm (Col K)) => ((Equiv.Perm.sign σ:ℤ):ℂ) *
      ∏ j, two F (fun r h => B r h (s h)) (σ j) j)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  simp only [Fintype.prod_sum_type,two,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,eq]
  rw [Fintype.prod_sum,Finset.mul_sum]

abbrev Index (N : ℕ) := Fin (N+1)
abbrev Take (K N : ℕ) := Fin K → Index N

def left (N : ℕ) (E : Col K → ℕ) (r : Col K) (h : Fin K) := (Rotation.P N (E r)).coeff h.val

def mix (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (r : Col K) (h : Fin K) : Option (Index N) → ℂ
  | none => err r * left N E r h
  | some j => (∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j) * g.V j h.val

def first (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :=
  two (left N E) (fun r h => mix g E err r h (s h))

theorem step1 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (hE : ∀ r, E r ≤ N) :
    (m1 N E (fun r => A₀^E r + err r)).det =
      ∑ s : Pick K N, (first g E err s).det := by
  exact expand (left N E) (fun r h => (A₀^E r + err r)*left N E r h) (mix g E err) (by
    intro r h
    rw [Fintype.sum_option,add_mul,add_comm]
    simp only [mix,left,action g (hE r)])

theorem unique_j {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ} {s : Pick K N}
    (ne : (first g E err s).det ≠ 0) : Set.InjOn (pickVal s) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => err r * left N E r h
    | some j => ∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j
  let v : Col K → ℂ := Sum.elim (fun _ => 1) (fun h => (s h).elim 1 (fun j => g.V j h.val))
  have eq : first g E err s = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [first,two,v]
    | inr h =>
      simp only [first,two,v,Matrix.of_apply,Sum.elim_inr,base]
      cases s h <;> simp [mix,mul_comm]
  rw [eq,Matrix.det_mul_row] at ne
  intro h hh k hk u
  obtain ⟨i,hi⟩ := take_some hh
  obtain ⟨j,hj⟩ := take_some hk
  simp only [pickVal,hi,hj,Option.elim_some] at u
  have ij : i = j := Fin.ext u
  by_contra hn
  apply (mul_ne_zero_iff.mp ne).2
  apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
  intro r
  simp [two,base,hi,hj,ij]

def atoms (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (s : Pick K N) (r : Col K) (h : Fin K) (i : Index N) : ℂ :=
  match s h with
  | none => if i = 0 then err r * left N E r h else 0
  | some j => (Rotation.P N (E r)).coeff i.val * g.U i j * g.V j h.val

def second (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) (t : Take K N) :=
  two (left N E) (fun r h => atoms g E err s r h (t h))

theorem step2 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :
    (first g E err s).det = ∑ t : Take K N, (second g E err s t).det := by
  exact expand (left N E) _ (atoms g E err s) (by
    intro r h
    unfold atoms
    cases s h <;> simp [mix,Finset.sum_mul])

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem unique_i {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    (∀ h ∈ good s, K ≤ (t h).val) ∧ Set.InjOn (fun h => (t h).val) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => if t h = 0 then err r * left N E r h else 0
    | some _ => (Rotation.P N (E r)).coeff (t h).val
  let v : Col K → ℂ := Sum.elim (fun _ => 1)
    (fun h => (s h).elim 1 (fun j => g.U (t h) j * g.V j h.val))
  have eq : second g E err s t = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [second,two,v]
    | inr h =>
      simp only [second,two,v,Matrix.of_apply,Sum.elim_inr,base,atoms]
      cases s h <;> simp; ring
  rw [eq,Matrix.det_mul_row] at ne
  have b := (mul_ne_zero_iff.mp ne).2
  constructor
  · intro h hh
    obtain ⟨i,hi⟩ := take_some hh
    by_contra! lt
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inl (⟨(t h).val,lt⟩:Fin K))
      (j:=Sum.inr h) (by simp)
    intro r
    simp [two,base,hi,left]
  · intro h hh k hk u
    obtain ⟨i,hi⟩ := take_some hh
    obtain ⟨j,hj⟩ := take_some hk
    dsimp at u
    by_contra hn
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
    intro r
    simp [two,base,hi,hj,u]

theorem i_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    ∑ h ∈ good s, (2*d+h.val) ≤ (∑ h ∈ good s, (t h).val) + d*d := by
  obtain ⟨hi,hj⟩ := unique_i ne
  have b := deficit_le (s:=good s) (fun h => (t h).val - K) (by
    intro a ha h hh he
    apply hj ha hh
    have := hi a ha
    have := hi h hh
    dsimp at he ⊢
    omega) d
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro a _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => 2*d+h.val)
    (g:=fun h => (t h).val + (d-((t h).val - K)) + (d-1-(K-1-h.val))) (by
      intro h hh
      have := hi h hh
      omega)
  simp only [Finset.sum_add_distrib] at a ⊢
  have t : d*(d+1)+(d-1)*(d-1+1) = 2*(d*d) := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.succ_sub_one]; ring
  omega

theorem j_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} (ne : (first g E err s).det ≠ 0) (hd : 2*d ≤ N) :
    ∑ h ∈ good s, (N-2*min (pickVal s h) d) ≤
      (good s).card*(N-2*d) + d*(d+1) := by
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => N-2*min (pickVal s h) d)
    (g:=fun h => (N-2*d) + 2*(d-pickVal s h)) (fun h _ => by omega)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at a
  exact a.trans (Nat.add_le_add_left (deficit_le _ (unique_j ne) d) _)

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def ratio (d : ℕ) (s : Pick K N) (t : Take K N) (h : Fin K) :=
  (96:ℝ)^(2*d+h.val)/96^(t h).val * (cap N d (pickVal s h) / Real.sqrt 2^(N-2*d))

def weight (d : ℕ) (D : ℝ) (s : Pick K N) (t : Take K N) : Col K → ℝ :=
  Sum.elim (fun _ => 1) (fun h => D * if h ∈ good s then ratio d s t h else 1)

theorem weight_pos {D : ℝ} (hD : 0 < D) (d : ℕ) (s : Pick K N) (t : Take K N)
    (j : Col K) : 0 < weight d D s t j := by
  cases j <;> simp only [weight,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · unfold ratio cap
    split <;> positivity

theorem weight_total {D : ℝ} (hD : 0 < D) {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (h1 : (first g E err s).det ≠ 0)
    (h2 : (second g E err s t).det ≠ 0) (hd : 2*d ≤ N) :
    ∏ j, weight d D s t j ≤ D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))) := by
  rw [Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold ratio cap
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
    Finset.prod_const]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
    exact pow_le_pow_right₀ (by norm_num) (i_total h2)
  · rw [div_le_iff₀ (by positivity),← pow_mul,mul_comm,← pow_add,Nat.mul_comm (N-2*d)]
    exact pow_le_pow_right₀ (by norm_num) (j_total h1 hd)

theorem pair_cost {D : ℝ} (hD : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N) (hs : s h = some j) :
    cap N d j.val / 96^(t h).val * 96^h.val ≤ D * ratio d s t h := by
  unfold ratio
  rw [pickVal,hs,Option.elim_some,pow_add]
  have hp := cap_pos N d j.val
  calc
    _ = Real.sqrt 2^(N-2*d) * (cap N d j.val / 96^(t h).val * 96^h.val /
        Real.sqrt 2^(N-2*d)) := by field_simp
    _ ≤ D * 96^(2*d) * (cap N d j.val / 96^(t h).val * 96^h.val /
        Real.sqrt 2^(N-2*d)) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by ring

theorem atom_bound {D : ℝ} (hD : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (g : Factors N d) (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N)
    (hs : s h = some j) (he : e ≤ N) (hh : h.val ≤ N) :
    W N e * ‖(Rotation.P N e).coeff (t h).val * g.U (t h) j * g.V j h.val‖ ≤
      Z N * W N h.val * (D * ratio d s t h) := by
  have hf := wp (show (t h).val ≤ N by have := (t h).isLt; omega)
  have hw := wp hh
  have hz := zp N
  rw [norm_mul,norm_mul,← mul_assoc,← mul_assoc]
  calc
    _ ≤ Z N * W N (t h).val * ‖g.U (t h) j‖ * ‖g.V j h.val‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p_bound he (by omega))
        (norm_nonneg _)) (norm_nonneg _)
    _ = Z N * (W N (t h).val * ‖g.U (t h) j‖) * ‖g.V j h.val‖ := by ring
    _ ≤ Z N * (W N j.val * cap N d j.val / 96^(t h).val) * ‖g.V j h.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.ub _ _) hz.le) (norm_nonneg _)
    _ = Z N * (cap N d j.val / 96^(t h).val) * (W N j.val * ‖g.V j h.val‖) := by ring
    _ ≤ Z N * (cap N d j.val / 96^(t h).val) * (W N h.val * 96^h.val) :=
      mul_le_mul_of_nonneg_left (g.vb _ _ hh) (by have := cap_pos N d j.val; positivity)
    _ = Z N * W N h.val * (cap N d j.val / 96^(t h).val * 96^h.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_cost hD s t h j hs) (by positivity)

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem coefficient {E : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (hk : K ≤ N) (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (t : Take K N) (r j : Col K) :
    W N (E r) * ‖second g E err s t r j‖ ≤ Z N * W N (idx j) * weight d D s t j := by
  cases j with
  | inl h =>
    simpa [second,two,idx,weight,left] using p_bound (hE r) (show h.val ≤ N by omega)
  | inr h =>
    have hh : h.val ≤ N := by omega
    have we := wp (hE r)
    have wh := wp hh
    have z := zp N
    simp only [second,two,Matrix.of_apply,idx,weight,Sum.elim_inr,atoms]
    cases hs : s h with
    | none =>
      have hn : h ∉ good s := by simp [good,hs]
      rw [if_neg hn,mul_one]
      change W N (E r) * ‖if t h = 0 then err r * left N E r h else (0:ℂ)‖ ≤ _
      split
      · simp only [norm_mul]
        calc
          _ = W N (E r) * ‖(Rotation.P N (E r)).coeff h.val‖ * ‖err r‖ := by unfold left;ring
          _ ≤ _ := mul_le_mul (p_bound (hE r) hh) (herr r) (norm_nonneg _) (by positivity)
      · rw [norm_zero,mul_zero]; positivity
    | some i =>
      rw [if_pos (show h ∈ good s by simp [good,hs])]
      exact atom_bound hq g s t h i hs (hE r) hh

theorem inner {E : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (hd : 2*d ≤ N) (hn : N = 2*K+23)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g E err s).det ≠ 0) (t : Take K N) :
    ‖(second g E err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+24) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))))) := by
  have zp' := zp N
  by_cases hne : (second g E err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g E err s t) (fun r => Z N / W N (E r))
    (fun j => W N (idx j) * weight d D s t j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hD hq (by omega) hE herr s t r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hD h1 hne hd)
    (Finset.prod_nonneg fun j _ => (weight_pos hD d s t j).le) (by positivity)) (by positivity))
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,mul_assoc,
    mul_comm (Z N ^ 24)]
  exact mul_le_mul_of_nonneg_left (wprod hn hE hi) (by positivity)


def cost (N K d : ℕ) (D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*K+24*K+12*N) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))))))

theorem det_bound {E : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (hd : 2*d ≤ N) (hn : N = 2*K+23)
    (hE : ∀ r, E r ≤ N) (hi : Function.Injective E) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 E (fun r => A₀^E r + err r)).det‖ ≤ cost N K d D := by
  obtain ⟨g⟩ := exists_factors hd
  have h (s : Pick K N) : ‖(first g E err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+24) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1)))))) := by
    have := zp N
    by_cases h1 : (first g E err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g hD hq hd hn hE hi herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+24) = (2:ℝ)^(K*K+24*K+12*N)*2^(K*(K-1)) := by
    rw [show 2*K+24 = 2*(K+12) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    rw [hn]
    cases K with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Rotation
variable {K n r : ℕ}

variable {L : ℕ}
theorem first_cost (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    30*L-42 ≤ ∑ i, (f i).1.val := by
  have a := Sharp.floor_sum f (fun x => x.1.val) 6
  have h : (∑ x : Lines K, (6-x.1.val)) = (2*(K/12)+2)*21 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
    congr 1
  rw [h,Fintype.card_fin] at a
  omega

theorem other_first (hl : 10 ≤ L) (he : K = 12*L) (f : Fin K ↪ Lines K) :
    42*L-42 ≤ ∑ i, (12-(f i).1.val) := by
  have b := first_cost hl he (f.trans (reflect K).toEmbedding)
  have h : 42*L-42 = (30*L-42) + ∑ _ : Fin K, 1 := by simp; omega
  rw [h]
  apply le_trans (Nat.add_le_add_right b _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change (f i).1.rev.val+1 ≤ _
  rw [Fin.val_rev]
  omega


def common (r K : ℕ) (c : GaussianInt) :=
  (J^((8*r-8)*K) * star J^((8*r-8)*K)) * star c^(30*r-42) * c^(42*r-42)

theorem numerator_prod (hr : 10 ≤ r) (he : K = 12*r)
    (hn : n = 32*(K/12)) (c : GaussianInt) (f : Fin K ↪ Lines K) :
    common r K c ∣ ∏ i, numerator n c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost hr he hn f))
    (pow_dvd_pow (star J) (other_cost hr he hn f)))
    (pow_dvd_pow (star c) (first_cost hr he f))) (pow_dvd_pow c (other_first hr he f))

theorem shared_divisor (hr : 10 ≤ r) (he : K = 12*r)
    (hn : n = 32*(K/12)) (c : GaussianInt) (f : Col K ↪ Lines K) :
    common r K c ∣ ((integral n K c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Lines K := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  apply (numerator_prod hr he hn c g).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_mul_right _ _

theorem common_abs (hr : 10 ≤ r) (he : K = 12*r) (c : GaussianInt) :
    mag (common r K c) = (17^(8*r-8))^K * mag c ^ (6*K-84) := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm ((8*r-8)*K) 2,pow_mul,h1,mul_assoc,← pow_add,
    ← pow_mul,show 30*r-42+(42*r-42)=6*K-84 by omega]

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hr : 10 ≤ r) (he : K = 12*r) (hn : n = 32*(K/12)) :
    ∃ f : Col K ↪ Lines K, 1 ≤ ((17^(8*r+200))^K * mag c ^ (6*K+84)) *
      ‖((grid n K c).submatrix f id).det‖ := by
  have hk : 0 < K ∧ K = 12*(K/12) := by omega
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  obtain ⟨x,hx⟩ := shared_divisor hr he hn c f
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; contradiction
  have pos : 0 < mag (common r K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  apply le_trans (b:=mag (((integral n K c).submatrix f id).det))
  · rw [hx,mag_mul]
    exact le_mul_of_one_le_right pos.le (mag_lb hnz)
  have u : ι.mapMatrix ((integral n K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol c j * ((grid n K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hn _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs he,common_abs hr he,← mul_assoc,mul_pow,
    show 16*r+192 = (8*r-8)+(8*r+200) by omega,pow_add,mul_pow,← pow_mul (mag c),
    show 12*K = (6*K-84)+(6*K+84) by omega,pow_add (mag c)]
  ring

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

open OMA.A274721.Near

def B : ℝ := 5057/5000

theorem bpos : 0 < B := by unfold B; norm_num

theorem a45 (hr : 1500000 ≤ R) (hk : K = 24*R) (hd : d = 11*R) (hn : N = 2*K+23) :
    Real.sqrt 2 ^ (N-2*d) * 45^K ≤ 96^(2*d) := by
  have t : (Real.sqrt 2)^23 ≤ ε^R := by
    refine le_trans ?_ (exp_bound (a:=23) (by omega))
    gcongr
    norm_num
  rw [show N-2*d = 26*R+23 by omega,pow_add,show 26*R = 2*(13*R) by omega,pow_mul,
    Real.sq_sqrt (by norm_num),hk,show 2*d=22*R by omega]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by positivity))
    (by positivity))
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by have := epos; positivity) (by unfold ε; norm_num) _

theorem b45 (hr : 1500000 ≤ R) (hk : K = 24*R) :
    (22:ℝ)*45^K ≤ (4123/1000)^(64*R)*B^(64*R) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=R) (by omega))
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [hk,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by have := epos; positivity) (by unfold ε B; norm_num) _

theorem small_error {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) (hk : K = 24*R) {j : ℕ} (hj : j < 12) :
    ‖twist (64*R) c ^ j - 1‖ ≤ B^(64*R) / (45^K * mag c) := by
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(64*R) by positivity)
  refine le_trans ?_ (b45 hr hk)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (64*R))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(64*R) * ‖twist (64*R) c ^ j - 1‖) * (45^K * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ 45^K * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (64*R) c - 1‖ * (‖ι J‖^(64*R) * ‖ι c‖))) * 45^K := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem upper_grid {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) (hk : K = 24*R) (f : Col K ↪ Lines K)
    (hc : mag c ≤ B^(64*R)) :
    ‖((grid (64*R) K c).submatrix f id).det‖ ≤
      cost (2*K+23) K (11*R) (B^(64*R) / (45^K * mag c)) := by
  let E (r : Col K) := arg (64*R) (f r)
  let err (r : Col K) := A₀^E r * (twist (64*R) c ^ (f r).1.val - 1)
  have er (r : Col K) : ‖err r‖ ≤ B^(64*R) / (45^K * mag c) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact small_error sc hr hk (f r).1.isLt
  have eq : (grid (64*R) K c).submatrix f id = m0 E (fun r => A₀^E r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,osc,err,E]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have bp := bpos
  refine det_bound (by positivity) ?_ (by omega) rfl (fun i => arg_up (by omega) (f i))
    ((arg_inj (by omega) (by omega)).comp f.injective) er
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_assoc]
  exact mul_le_mul (a45 hr hk rfl rfl) hc hp.le (by positivity) |>.trans_eq (mul_comm _ _)

def raw (K R : ℕ) :=
  ((17:ℝ)^(16*R+200))^K * (B^(64*R))^(6*K+84) *
    cost (2*K+23) K (11*R) (1/45^K)

theorem compare {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) (hk : K = 24*R) (hc : mag c ≤ B^(64*R)) :
    1 ≤ raw K R := by
  obtain ⟨f,hf⟩ := lower_grid sc (r:=2*R) (by omega) (by omega : K = 12*(2*R)) (by omega)
  have h := upper_grid sc hr hk f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have hb := bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [raw,show 8*(2*R)+200 = 16*R+200 by omega]
  unfold cost
  rw [show 6*K+84 = (5*K+84)+K by omega,pow_add (mag c),pow_add (B^(64*R)),
    div_pow,div_pow,mul_pow ((45:ℝ)^K),one_pow]
  field_simp
  gcongr

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def baseRate : ℝ := 503/500

theorem exp_cost (hk : 2000000 ≤ K) :
    (17:ℝ)^200 * (3*K)^2 * (2*K)^2 * 2^56 ≤ baseRate^K := by
  have x := e_linear (show 20000 ≤ K by omega)
  have hp := epos
  have t : (17:ℝ)^200 * 36 * 2^56 ≤ ε^K := by
    apply le_trans _ (exp_bound (a:=1100) (by omega))
    rw [show 1100=10*110 by decide,pow_mul]
    norm_num
  calc
    _ = ((17:ℝ)^200 * 36 * 2^56) * (K:ℝ)^4 := by ring
    _ ≤ ε^K * (ε^K)^4 := by gcongr
    _ = (ε^5)^K := by rw [← pow_mul ε 5,Nat.mul_comm 5 K,pow_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by unfold ε baseRate; norm_num) _

theorem frac (_hr : 1500000 ≤ R) (hk : K = 24*R) :
    (B^(64*R))^(6*K+84) ≤ ((80:ℝ)^R)^K * (2^7)^K := by
  have h : B^384 ≤ 80 := by
    rw [show 384=64*6 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by have := bpos; positivity)
      (by unfold B;norm_num : B^64 ≤ 207/100) _).trans (by norm_num)
  rw [pow_add]
  have := bpos
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [pow_mul (B^(64*R)) 6,← pow_mul B _ 6,show 64*R*6=384*R by ring,pow_mul]
    gcongr
  · rw [pow_mul B 64,← pow_mul _ R 84,← pow_mul (2:ℝ),show 7*K=2*(R*84) by omega,pow_mul (2:ℝ)]
    exact pow_le_pow_left₀ (by positivity) (by unfold B; norm_num) _

theorem sqrt_bound (hr : 1500000 ≤ R) :
    Real.sqrt 2 ^ (11*R*(11*R+1)) ≤ (2:ℝ)^(61*(R*R)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt (by norm_num),← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

def rate : ℝ :=
  baseRate^576 * 17^384 * 80^24 * 2^637 * 96^121 / 45^576

theorem rate_lt : rate < 1 := by
  unfold rate
  rw [div_lt_one (by positivity),show 576=24*24 by decide,pow_mul,pow_mul (45:ℝ),
    show 384=16*24 by decide,pow_mul (17:ℝ),
    show 637=26*24+13 by decide,pow_add,pow_mul (2:ℝ)]
  have t : baseRate^24 * 17^16 * 80 * 2^26 ≤ (45:ℝ)^24 / 14498734194 := by
    unfold baseRate
    norm_num
  have p := bpos
  have h : 0 < baseRate := by unfold baseRate; norm_num
  rw [← mul_assoc _ (((2:ℝ)^26)^24),← mul_pow,← mul_pow,← mul_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) t 24) (by positivity)) (by positivity))
  rw [div_pow]
  field_simp
  norm_num

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem raw_lt (hr : 1500000 ≤ R) (hk : K = 24*R) : raw K R < 1 := by
  have h0 := bpos
  have hp : 0 < baseRate := by unfold baseRate; norm_num
  have fac : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have a : ((↑(2*K+23:ℕ):ℝ) + 2) ≤ 3*K := by
    have t : (25:ℝ) ≤ K := by exact_mod_cast (show 25 ≤ K by omega)
    push_cast
    linarith
  have j : K*K+24*K+12*(2*K+23) ≤ K*K+49*K := by
    rw [Nat.add_assoc]
    apply Nat.add_le_add_left
    linarith
  have c := frac hr hk
  have f := sqrt_bound hr
  have p := exp_cost (show 2000000 ≤ K by omega)
  unfold raw cost
  calc
    _ ≤ ((17:ℝ)^(16*R+200))^K * ((80^R)^K * (2^7)^K) *
      ((3*K:ℝ)^(K+K) * (((2*(K:ℝ))^2)^K * (2^(K*K+49*K) *
        ((1/45^K)^K * (96^(11*R*(11*R)) * 2^(61*(R*R))))))) := by
      gcongr
      norm_num
    _ = ((17:ℝ)^200 * (3*K)^2 * (2*K)^2 * 2^56)^K *
        ((17^(16*R))^K * (80^R)^K * 2^(K*K) * (1/45^K)^K *
          96^(11*R*(11*R)) * 2^(61*(R*R))) := by
      rw [pow_add (17:ℝ),mul_pow,pow_add (3*(K:ℝ)),pow_add (2:ℝ) (K*K),
        show (56:ℕ) = 7+49 by decide,pow_add (2:ℝ) 7,pow_mul (2:ℝ) 49]
      simp only [mul_pow,pow_two]
      ring
    _ ≤ (baseRate^K)^K * ((17^(16*R))^K * (80^R)^K * 2^(K*K) * (1/45^K)^K *
          96^(11*R*(11*R)) * 2^(61*(R*R))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) p _) (by positivity)
    _ = rate^(R*R) := by
      unfold rate
      simp only [mul_pow,div_pow,one_pow,← pow_mul,hk]
      rw [show 637*(R*R)=24*R*(24*R)+61*(R*R) by ring,pow_add]
      ring
    _ < 1 := pow_lt_one₀ (by unfold rate;positivity) rate_lt (by positivity)

theorem exponential {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) : B^(64*R) < mag c := by
  by_contra! hc
  exact (raw_lt hr rfl).not_ge (compare sc hr rfl hc)

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

def G : ℝ := 101139/100000

theorem absorb (hr : 1500000 ≤ R) (hn : n ≤ 64*R+63) :
    (5:ℝ)^63 * G^n ≤ B^(64*R) := by
  have h : (5:ℝ)^63 * G^63 ≤ Real.sqrt ε ^ R := by
    apply le_of_sq_le_sq _ (by have := epos; positivity)
    rw [← pow_mul,Nat.mul_comm R 2,pow_mul,Real.sq_sqrt epos.le,← mul_pow,← pow_mul]
    refine le_trans ?_ (exp_bound (a:=3*(63*2)) (by omega))
    rw [pow_mul (2:ℝ) 3]
    exact pow_le_pow_left₀ (by unfold G; positivity) (by unfold G; norm_num) _
  have v : Real.sqrt ε * G^64 ≤ B^64 := by
    apply le_of_sq_le_sq _ (by have := bpos; positivity)
    rw [mul_pow,Real.sq_sqrt epos.le]
    unfold G ε B
    norm_num
  have g : 1 ≤ G := by unfold G; norm_num
  have gp := zero_lt_one.trans_le g
  calc
    _ ≤ (5:ℝ)^63 * G^(64*R+63) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g hn) (by positivity)
    _ = (5^63 * G^63) * (G^64)^R := by rw [pow_add,pow_mul]; ring
    _ ≤ (Real.sqrt ε * G^64)^R := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [pow_mul B]
      exact pow_le_pow_left₀ (by have := epos; positivity) v _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (101139/100000:ℝ)^n < mag c := by
  let R := n/64
  have hr : 1500000 ≤ R := by unfold R; omega
  have hb : n ≤ 64*R+63 := by unfold R; omega
  have he : 64*R+(n-64*R) = n := by unfold R; omega
  have sc' : (J^(64*R)*(J^(n-64*R)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hr hb).trans_lt (exponential sc' hr)
  rw [mag_mul,show mag (J^(n-64*R)) = mag J ^ (n-64*R) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-64*R) ≤ 5^63 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra! h
  exact a.not_ge (mul_le_mul j h hm (by positivity))

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (101139/100000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (417/100:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 417/100
  let b : ℝ := 17 * (101139/100000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith

end
end OMA.A274721.Split

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem pair_aux {m x y : ℝ} (hx : 0 < x) (hz : 0 < 2*y-x)
    (hm : 2*y ≤ m) :
    ((m-y)/y)^2 ≤ ((m-x)/x)*((m-(2*y-x))/(2*y-x)) := by
  have hy : 0 < y := by linarith
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ m*(m-2*y)*(x-y)^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  linarith only [h]

def ratio (Q h : ℕ) := ((92*Q:ℕ) - (h+1) : ℝ) / (h+1)

theorem ratio_pair (hq : 0 < Q) (hi : i < 45) (v u : Fin Q) :
    (((91-i:ℕ):ℝ) / (i+1)) ^ 2 ≤
      ratio Q (i*Q+v.val+u.val) * ratio Q (i*Q+v.rev.val+u.rev.val) := by
  let x := i*Q+v.val+u.val+1
  let y := (i+1)*Q
  have xx : 0 < (x:ℝ) := by unfold x; positivity
  have m : 2*y ≤ 92*Q := by
    unfold y
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have rx : i*Q+v.rev.val+u.rev.val+1+x = 2*y := by
    rw [Fin.val_rev,Fin.val_rev]
    unfold x y
    rw [Nat.add_mul]; omega
  have r : ((i*Q+v.rev.val+u.rev.val+1:ℕ):ℝ) = 2*y-x := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast rx
  have g : (0:ℝ) < 2*y-x := by rw [← r]; positivity
  have a : (((91-i:ℕ):ℝ) / (i+1)) = (↑(92*Q:ℕ)-y:ℝ)/y := by
    rw [Nat.cast_sub (by omega)]
    unfold y
    have q : (Q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring
  rw [a]
  have p := pair_aux (m:=↑(92*Q:ℕ)) xx g (by exact_mod_cast m)
  rw [← r] at p
  unfold x at p
  push_cast at p
  unfold ratio
  push_cast
  exact p

def line (N Q i : ℕ) : ℝ := ∏ v : Fin Q, W N (i*Q+v.val)

theorem line_pos (_hq : 0 < Q) (hn : N+1 = 92*Q) (hi : i < 92) :
    0 < line N Q i := by
  apply Finset.prod_pos
  intro v _
  apply wp
  have h := Nat.mul_le_mul_right Q (show i+1 ≤ 92 by omega)
  rw [Nat.add_mul] at h
  omega

theorem choose_step (hn : N+1 = 92*Q) (h : ℕ) (hh : h < N) :
    W N (h+1)^2 = W N h^2 * ratio Q h := by
  rw [ws,ws,ratio,← hn,← mul_div_assoc]
  rw [eq_div_iff (by positivity)]
  have e := Nat.choose_succ_right_eq N h
  rw [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub,← Nat.cast_sub hh.le]
  exact_mod_cast e


end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem telescope (hn : N+1 = 92*Q) (h k : ℕ) (hh : h+k ≤ N) :
    W N (h+k)^2 = W N h^2 * ∏ u ∈ Finset.range k, ratio Q (h+u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,choose_step hn _ (by omega),ih (by omega),
      Finset.prod_range_succ,mul_assoc]

def box (Q i : ℕ) : ℝ := ∏ v : Fin Q, ∏ u : Fin Q, ratio Q (i*Q+v.val+u.val)

theorem line_box (hn : N+1 = 92*Q) (hi : i < 45) :
    line N Q (i+1)^2 = line N Q i^2 * box Q i := by
  rw [line,line,box,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have a := Nat.mul_le_mul_right Q (show i+2 ≤ 92 by omega)
  rw [Nat.add_mul] at a
  rw [Nat.add_mul,one_mul,Nat.add_right_comm,
    Fin.prod_univ_eq_prod_range (fun u => ratio Q (i*Q+v.val+u)),
    telescope hn _ _ (by omega)]

theorem box_bound (hq : 0 < Q) (hi : i < 45) :
    ((((91-i:ℕ):ℝ)/(i+1))^(Q*Q)) ≤ box Q i := by
  have hp (v u : Fin Q) : 0 ≤ ratio Q (i*Q+v.val+u.val) := by
    have a := Nat.mul_le_mul_right Q (show i+2 ≤ 92 by omega)
    rw [Nat.add_mul] at a
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show i*Q+v.val+u.val+1 ≤ 92*Q by omega))
  apply le_of_sq_le_sq _ (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun u _ => hp v u)
  have t : box Q i = ∏ v : Fin Q, ∏ u : Fin Q, ratio Q (i*Q+v.rev.val+u.rev.val) := by
    rw [box,← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin Q))
      (fun v => ∏ u : Fin Q, ratio Q (i*Q+v.val+u.val))]
    apply Finset.prod_congr rfl
    intro v _
    exact (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin Q))
      (fun u => ratio Q (i*Q+v.rev.val+u.val))).symm
  change _ ≤ box Q i ^ 2
  rw [sq (box Q i),t]
  conv_rhs => lhs; rw [← t,box]
  rw [← Finset.prod_mul_distrib,← pow_mul,Nat.mul_comm _ 2,pow_mul,pow_mul]
  let c := (((91-i:ℕ):ℝ)/(i+1))^2
  have p : (c^Q)^Q = ∏ _ : Fin Q, ∏ _ : Fin Q, c := by simp
  rw [p]
  apply Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
  intro v _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun u _ => ratio_pair hq hi v u)

def value : ℕ → ℕ
  | 0 => 1
  | i+1 => value i * (91-i) / (i+1)

set_option maxHeartbeats 1000000 in
theorem val_test : ∀ i : Fin 46, 0 < value i.val ∧
    value (i.val+1) * (i.val+1) = value i.val * (91-i.val) := by
  decide +kernel

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def jump (h : ℕ) : ℕ := if h < 4 then 0 else if h < 28 then (h+2)/6 else 5
def band (h : ℕ) : ℕ :=
  if h < 4 then h else if h < 28 then h+1+2*jump h else h+10
def off (h : ℕ) : ℕ := band h + 2 - 8*jump h

theorem band_lower (h : ℕ) : h ≤ band h := by unfold band; split_ifs <;> omega
theorem band_hi {h : ℕ} (hh : h < 36) : band h < 46 := by
  unfold band jump; split_ifs <;> omega
theorem band_strict : StrictMono band := by
  intro i j h
  unfold band jump
  split_ifs <;> omega

theorem increasing (hn : N+1 = 92*Q) (hq : 0 < Q) {a b : ℕ} (ha : a ≤ b) (hb : b < 46) :
    (value b:ℝ)^(Q*Q) * line N Q a^2 ≤ (value a:ℝ)^(Q*Q) * line N Q b^2 := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have e : (value (b+1):ℝ) = value b * (((91-b:ℕ):ℝ)/(b+1)) := by
      rw [← mul_div_assoc,eq_div_iff (by positivity)]
      exact_mod_cast (val_test (⟨b,by omega⟩ : Fin 46)).2
    rw [e,mul_pow,line_box hn (show b < 45 by omega)]
    have u := box_bound hq (show b < 45 by omega)
    rw [mul_right_comm ((value b:ℝ)^(Q*Q)),← mul_assoc ((value a:ℝ)^(Q*Q))]
    exact mul_le_mul (ih (by omega)) u (by positivity) (by positivity)

def mulN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => mulN f i * f i

theorem mulN_prod (f : ℕ → ℕ) (n : ℕ) :
    (∏ i : Fin n, f i.val) = mulN f n := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero => simp [mulN]
  | succ n ih => rw [Finset.prod_range_succ,ih,mulN]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem aux300 : (2:ℕ)^300 * mulN value 36 ≤ mulN (fun i => value (band i)) 36 := by
  decide +kernel

theorem folded (hn : N+1 = 92*Q) (hq : 0 < Q) :
    (2:ℝ)^(300*(Q*Q)) * (∏ h : Fin 36, line N Q h.val)^2 ≤
      (∏ h : Fin 36, line N Q (band h.val))^2 := by
  have t := Finset.prod_le_prod (s:=Finset.univ) (fun (h : Fin 36) _ => by exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
    (fun (h : Fin 36) _ => increasing hn hq (band_lower h.val) (band_hi h.isLt))
  simp only [Finset.prod_mul_distrib,Finset.prod_pow,← Nat.cast_prod,mulN_prod] at t
  have y : 0 < (mulN value 36 : ℝ) := by
    rw [← mulN_prod]
    have h : 0 < ∏ i : Fin 36, value i.val := Finset.prod_pos
      (fun i _ => (val_test (⟨i.val,by omega⟩ : Fin 46)).1)
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (pow_pos y (Q*Q))
  rw [← mul_assoc,pow_mul (2:ℝ),← mul_pow,mul_comm (mulN value 36:ℝ)]
  refine le_trans ?_ t
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast aux300) _) (sq_nonneg _)

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

abbrev Cell := Col 36
abbrev Rows (Q : ℕ) := Cell × Fin Q

def index : Cell → ℕ := Sum.elim (fun h => band h.val) (fun h => 91-band h.val)
def group : Cell → ℕ := Sum.elim (fun h => jump h.val) (fun h => 11-jump h.val)
def place : Cell → ℕ := Sum.elim (fun h => off h.val) (fun h => 7-off h.val)

theorem bounds (x : Cell) :
    group x < 12 ∧ place x < 8 ∧ index x < 92 ∧ index x + 2 = 8*group x+place x := by
  cases x <;> simp only [group,index,place,Sum.elim_inl,Sum.elim_inr,off,band,jump] <;>
    split_ifs <;> omega

theorem inj_index : Function.Injective index := by
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      intro h
      exact congrArg Sum.inl (Fin.ext (band_strict.injective h))
    | inr b =>
      simp only [index,Sum.elim_inl,Sum.elim_inr]
      have := band_hi a.isLt
      have := band_hi b.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      simp only [index,Sum.elim_inl,Sum.elim_inr]
      have := band_hi a.isLt
      have := band_hi b.isLt
      omega
    | inr b =>
      simp only [index,Sum.elim_inr]
      intro h
      have := band_hi a.isLt
      have := band_hi b.isLt
      exact congrArg Sum.inr (Fin.ext (band_strict.injective (by omega)))

def E (r : Rows Q) := index r.1 * Q + r.2.val

theorem e_bound (hn : N+1 = 92*Q) (r : Rows Q) : E r ≤ N := by
  have a := Nat.mul_le_mul_right Q (show index r.1+1 ≤ 92 from (bounds r.1).2.2.1)
  unfold E
  rw [Nat.add_mul] at a
  omega

theorem e_inj : Function.Injective (E (Q:=Q)) := by
  intro r s he
  have m (r s : Rows Q) (lt : index r.1 < index s.1) : E r < E s := by
    have a := Nat.mul_le_mul_right Q (show index r.1+1 ≤ index s.1 from lt)
    rw [Nat.add_mul] at a
    unfold E
    omega
  have h : r.1=s.1 := by
    apply inj_index
    rcases lt_trichotomy (index r.1) (index s.1) with q|q|q
    · exact False.elim ((m r s q).ne he)
    · exact q
    · exact False.elim ((m s r q).ne he.symm)
  unfold E at he
  rw [h] at he
  exact Prod.ext h (Fin.ext (Nat.add_left_cancel he))

theorem rows_card (Q : ℕ) : Fintype.card (Rows Q) = 72*Q := by
  simp [Rows,Cell,Col]

theorem mirror (hn : N+1 = 92*Q) {a : ℕ} (ha : a < 46) :
    line N Q (91-a) = line N Q a := by
  rw [line,line,← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin Q))
    (fun v => W N (a*Q+v.val))]
  apply Finset.prod_congr rfl
  intro v _
  change W _ _ = W _ (a*Q+v.rev.val)
  rw [Fin.val_rev]
  have h := Nat.mul_le_mul_right Q (show a+1 ≤ 92 by omega)
  rw [Nat.add_mul] at h
  rw [Nat.sub_mul, show 91*Q-a*Q+v.val=N-(a*Q+(Q-(v.val+1))) by omega]
  exact wsym (by omega)

theorem prod_rows (hn : N+1 = 92*Q) :
    (∏ r : Rows Q, W N (E r)) = (∏ i : Fin 36, line N Q (band i.val))^2 := by
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type,sq]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact mirror hn (band_hi i.isLt)

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem low (hn : N+1 = 92*Q) (hq : 0 < Q) (hk : K+72=36*Q) :
    ∏ i : Fin K, W N i.val ≤ ∏ h : Fin 36, line N Q h.val := by
  let g (i : Fin K) : Fin 36 × Fin Q :=
    (⟨i.val/Q,(Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩,⟨i.val%Q,Nat.mod_lt _ hq⟩)
  let t (p : Fin 36 × Fin Q) := p.1.val*Q+p.2.val
  have q (i : Fin K) : t (g i)=i.val := by
    change i.val/Q*Q+i.val%Q=i.val
    rw [Nat.mul_comm,Nat.div_add_mod]
  let f : Fin K ↪ Fin 36 × Fin Q :=
    ⟨g,fun i j he => Fin.ext (by rw [← q i,← q j,he])⟩
  have u (i : Fin 36 × Fin Q) : 1 ≤ W N (t i) := by
    apply w1
    have h := Nat.mul_le_mul_right Q (show i.1.val+1 ≤ 36 from i.1.isLt)
    rw [Nat.add_mul] at h
    unfold t
    omega
  have a := Finset.prod_le_prod_of_subset_of_one_le (f:=fun i => W N (t i))
    (Finset.subset_univ (Finset.univ.map f))
    (fun i _ => zero_le_one.trans (u i)) (fun i _ _ => u i)
  rw [Finset.prod_map,Fintype.prod_prod_type] at a
  have x (i : Fin K) : t (f i)=i.val := q i
  simp only [x] at a
  exact a

theorem wprod (hn : N+1 = 92*Q) (hq : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) :
    (∏ i : Col K, W N (idx i)) * 2^(300*(Q*Q)) ≤
      (∏ i, W N (E (f i))) * Z N ^ 144 := by
  have a : (∏ i : Col K, W N (idx i)) ≤ (∏ i : Fin 36, line N Q i.val)^2 := by
    rw [Fintype.prod_sum_type]
    simp only [idx,Sum.elim_inl,Sum.elim_inr,← sq]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (wp (by omega : i.val ≤ N)).le)
      (low hn hq hk) _
  have b := (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(300*(Q*Q)))).trans
    (folded hn hq)
  rw [mul_comm (∏ i : Col K, W N (idx i))]
  refine b.trans ?_
  let s := Finset.univ.map f
  rw [← prod_rows hn,← Finset.prod_mul_prod_compl s (fun r => W N (E r))]
  have h : sᶜ.card = 144 := by
    simp only [s,Finset.card_compl,Finset.card_map,Finset.card_univ,rows_card,card_col]
    omega
  have g : (∏ i ∈ s, W N (E i)) = ∏ i, W N (E (f i)) := Finset.prod_map _ _ _
  rw [g,← h,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => (wp (e_bound hn i)).le) (fun i _ => wZ N _))
    (Finset.prod_nonneg fun i _ => (wp (e_bound hn (f i))).le)

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}
open OMA.A274721.Split
theorem inner {Y : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g Y err s).det ≠ 0) (t : Take K N) :
    ‖(second g Y err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))))) := by
  have zp' := zp N
  by_cases hne : (second g Y err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g Y err s t) (fun r => Z N / W N (Y r))
    (fun j => W N (idx j) * weight d D s t j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hD hq (by omega) hE herr s t r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hD h1 hne hd)
    (Finset.prod_nonneg fun j _ => (weight_pos hD d s t j).le) (by positivity)) (by positivity))
  have b := wprod hn hu hk f
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [he]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ Z N^(2*K))).trans_eq
    (by simp only [Function.comp_apply];ring)

def cost (N K d Q : ℕ) (D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*(N+1-K)+72*N) / 2^(300*(Q*Q)) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1))))))

theorem det_bound {Y : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) ≤ D * 96^(2*d))
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 Y (fun r => A₀^Y r + err r)).det‖ ≤ cost N K d Q D := by
  obtain ⟨g⟩ := exists_factors hd
  have h (s : Pick K N) : ‖(first g Y err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (96^(d*d) * Real.sqrt 2^(d*(d+1)))))) := by
    have := zp N
    by_cases h1 : (first g Y err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g hD hq hd hn hu hk f he hE herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+144) = (2:ℝ)^(K*(N+1-K)+72*N)*2^(K*(K-1)) := by
    rw [show 2*K+144 = 2*(K+72) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    have a : K*(N+1-K)+K*(K-1) = K*N := by
      rw [← Nat.mul_add]
      by_cases b : K=0
      · simp [b]
      rw [show N+1-K+(K-1)=N by omega]
    rw [Nat.add_right_comm _ (72*N),a]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

open OMA.A274721.Near (norm_short)

abbrev Steps (Q : ℕ) := Cell × Fin (Q-1)
def base (s : Steps Q) : Rows Q := (s.1,⟨s.2.val,by omega⟩)
def nextLine (s : Steps Q) : Rows Q := (s.1,⟨s.2.val+1,by omega⟩)

theorem arg_step (s : Steps Q) : E (nextLine s) = E (base s) + 1 := by
  simp [E,nextLine,base,Nat.add_assoc]

theorem nodes_inj (Q : ℕ) :
    Function.Injective (fun s : Steps Q => (E (base s) : ℂ)) := by
  intro r s h
  change (E (base r):ℂ) = E (base s) at h
  have p := e_inj (show E (base r) = E (base s) by exact_mod_cast h)
  have a := congrArg Prod.fst p
  have b := congrArg (fun t : Rows Q => t.2.val) p
  exact Prod.ext a (Fin.ext b)

theorem many_steps (hk : K+72=36*Q) : 2*K < Fintype.card (Steps Q) := by
  change 2*K < Fintype.card (Rows (Q-1))
  rw [rows_card]
  omega

def osc (n : ℕ) (c : GaussianInt) (r : Rows Q) : ℂ :=
  A₀^E r * twist n c ^ group r.1

theorem osc_step (n : ℕ) (c : GaussianInt) (s : Steps Q) :
    osc n c (nextLine s) = A₀ * osc n c (base s) := by
  rw [osc,osc,arg_step,pow_succ',mul_assoc]
  rfl

theorem osc_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (r : Rows Q) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n (norm_short sc)))

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : K+72=36*Q) (hf : F.natDegree < K) (hg : G.natDegree < K)
    (rel : ∀ r : Rows Q, F.eval (E r : ℂ) + osc n c r * G.eval (E r : ℂ) = 0) :
    F = 0 ∧ G = 0 := by
  have z : cross F G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj Q) _
      ((cross_degree hf hg).trans_lt (many_steps hk))
    intro s
    rw [cross,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,taylor_eval,taylor_eval]
    have e := rel (nextLine s)
    rw [osc_step,arg_step,Nat.cast_succ] at e
    linear_combination (G.eval (E (base s):ℂ)) * e -
      (A₀ * G.eval ((E (base s):ℂ)+1)) * rel (base s)
  rcases cross_zero z with f|g
  · refine ⟨f,eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj Q) ?_
      (by have := many_steps hk; omega)⟩
    intro s
    simpa only [f,eval_zero,zero_add,mul_eq_zero,osc_ne sc,false_or] using rel (base s)
  · refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj Q) ?_
      (by have := many_steps hk; omega),g⟩
    intro s
    simpa only [g,eval_zero,mul_zero,add_zero] using rel (base s)



def remExp (r : Rows Q) := 16*(place r.1*Q+r.2.val)
def spanE (Q : ℕ) := 128*Q

theorem arg_form (r : Rows Q) : 16*E r + 32*Q = remExp r + 128*Q*group r.1 := by
  have h := congrArg (fun i => i*Q) (bounds r.1).2.2.2
  unfold E remExp
  linarith

theorem rem_upper (r : Rows Q) : remExp r ≤ spanE Q := by
  unfold remExp spanE
  have h := Nat.mul_le_mul_right Q (show place r.1+1 ≤ 8 from (bounds r.1).2.1)
  rw [Nat.add_mul] at h
  omega

def den (Q : ℕ) (c : GaussianInt) := (J^(32*Q) * (star J)^(96*Q)) * c^12
def numerator (c : GaussianInt) (r : Rows Q) :=
  (-I)^E r * (J^remExp r * (star J)^(spanE Q-remExp r) *
    (star c)^group r.1 * c^(12-group r.1))

theorem num_id {c : GaussianInt} (sc : (J^n*c).im = -1) (hn : n=128*Q) (r : Rows Q) :
    ι (numerator c r) = ι (den Q c) * osc n c r := by
  have hr := rem_upper r
  have he : 16*E r + 32*Q = remExp r + n*group r.1 := by rw [hn,arg_form]
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  have hd : ι (J^(32*Q) * (star J)^(96*Q)) = ι (star J)^(spanE Q) * α^(32*Q) := by
    rw [map_mul,map_pow,map_pow,α,div_pow,
      show spanE Q = 96*Q+32*Q by unfold spanE;omega,pow_add]
    field_simp
  rw [den,map_mul,hd]
  simp only [numerator,osc,twist,A₀,mul_pow (-Complex.I),map_neg,map_I,
    ← pow_mul α 16,map_mul,map_pow,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(spanE Q) = ι (star J)^(spanE Q-remExp r) * ι (star J)^(remExp r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^12 = ι c^(12-group r.1) * ι c^group r.1 := by
    rw [← pow_add,Nat.sub_add_cancel (bounds r.1).1.le]
  have key : α^(16*E r) * α^(32*Q) = α^(remExp r) * (α^n)^group r.1 := by
    rw [← pow_add,he,pow_add,pow_mul α n]
  have t : ι J ^ remExp r = α^(remExp r) * ι (star J)^remExp r := by
    rw [α,div_pow]; field_simp
  rw [eq,eq',t]
  field_simp
  linear_combination -(ι (star c)^group r.1) * key

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}
open OMA.A274721.Near (bin norm_short poly poly_deg poly_eval poly_inj)
def integral (Q K : ℕ) (c : GaussianInt) : Matrix (Rows Q) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((E r).choose h.val : GaussianInt)
    | .inr h => numerator c r * ((E r).choose h.val : GaussianInt)

def grid (n Q K : ℕ) (c : GaussianInt) : Matrix (Rows Q) (Col K) ℂ :=
  Matrix.of fun r i => match i with
    | .inl h => bin (E r) h.val
    | .inr h => osc n c r * bin (E r) h.val

def scaleCol (Q : ℕ) (c : GaussianInt) : Col K → ℂ := Sum.elim (fun _ => 1) (fun _ => ι (den Q c))

theorem integral_scale {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : n = 128*Q)
    (r : Rows Q) (i : Col K) :
    ι (integral Q K c r i) = scaleCol Q c i * grid n Q K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K+72=36*Q) (_hn : n = 128*Q)
    (x : Col K → ℂ) (hx : (grid n Q K c).mulVec x = 0) : x = 0 := by
  let a : Fin K → ℂ := fun i => x (.inl i)
  let b : Fin K → ℂ := fun i => x (.inr i)
  have rel : ∀ r : Rows Q, (poly a).eval (E r : ℂ) +
      osc n c r * (poly b).eval (E r : ℂ) = 0 := by
    intro r
    rw [poly_eval,poly_eval,Finset.mul_sum]
    have e := congrFun hx r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,grid,
      Matrix.of_apply,mul_assoc,Pi.zero_apply] using e
  obtain ⟨ha,hb⟩ := no_relation sc hk.2 (poly_deg a (by omega)) (poly_deg b (by omega)) rel
  funext j
  cases j with
  | inl i => exact congrFun (poly_inj a ha) i
  | inr i => exact congrFun (poly_inj b hb) i


theorem scale_ne (Q : ℕ) {c : GaussianInt} (sc : (J^n*c).im = -1) (i : Col K) :
    scaleCol Q c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den Q _) ≠ 0
    simp only [den,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ pi_ne) (pow_ne_zero _ pibar_ne))
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        (norm_short sc)))

theorem integral_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K+72=36*Q) (hn : n = 128*Q)
    (x : Col K → ℂ) (hx : ((integral Q K c).map ι).mulVec x = 0) :
    x = 0 := by
  have a := grid_inj sc hk hn (fun i => scaleCol Q c i * x i) (by
    funext r
    have e := congrFun hx r
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,integral_scale sc hn] at e
    simp only [Matrix.mulVec,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    ring)
  funext i
  exact (mul_eq_zero.mp (congrFun a i)).resolve_left (scale_ne Q sc i)


end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def swap : Equiv.Perm Cell := Equiv.sumComm _ _
def flip (Q : ℕ) : Equiv.Perm (Rows Q) := Equiv.prodCongr swap Fin.revPerm

theorem si (a : Fin 36) : swap (.inl a) = .inr a := rfl
theorem sj (a : Fin 36) : swap (.inr a) = .inl a := rfl

theorem reflect_group (r : Rows Q) : group (flip Q r).1 = 11-group r.1 := by
  have h := bounds (swap r.1)
  change group (swap r.1) = _
  cases hr : r.1 <;> rw [hr] at h <;>
    simp only [group,si,sj,
      Sum.elim_inl,Sum.elim_inr] at *; omega

theorem reflect_place (r : Rows Q) : place (flip Q r).1 = 7-place r.1 := by
  have h := bounds (swap r.1)
  change place (swap r.1) = _
  cases hr : r.1 <;> rw [hr] at h <;>
    simp only [place,si,sj,
      Sum.elim_inl,Sum.elim_inr] at *; omega

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumN f i + f i

theorem sumN_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ i : Fin n, f i.val) = sumN f n := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [Finset.sum_range_succ,ih,sumN]

theorem sum_g : ∑ a : Cell, (6-group a) = 116 := by
  simp only [Fintype.sum_sum_type,group,Sum.elim_inl,Sum.elim_inr]
  rw [sumN_sum (fun h => 6-jump h),
    sumN_sum (fun h => 6-(11-jump h))]
  decide +kernel

theorem sum_p : ∑ a : Cell, (7-2*place a) = 112 := by
  simp only [Fintype.sum_sum_type,place,Sum.elim_inl,Sum.elim_inr]
  rw [sumN_sum (fun h => 7-2*off h),
    sumN_sum (fun h => 7-2*(7-off h))]
  decide +kernel

theorem sum_c : ∑ a : Cell, (if place a < 4 then 1 else 0 : ℕ) = 36 := by
  simp only [Fintype.sum_sum_type,place,Sum.elim_inl,Sum.elim_inr]
  refine (congrArg₂ (· + ·) (sumN_sum (fun h => if off h < 4 then 1 else 0) 36)
    (sumN_sum (fun h => if 7-off h < 4 then 1 else 0) 36)).trans ?_
  decide +kernel

theorem band_def (p Q : ℕ) :
    2 * (∑ v : Fin Q, (4*Q-(p*Q+v.val))) =
      (7-2*p)*(Q*Q) + (if p < 4 then 1 else 0)*Q := by
  by_cases h : p < 4
  · have h1 := Nat.mul_le_mul_right Q (show p+1 ≤ 4 from h)
    rw [Nat.add_mul] at h1
    have e : ∑ v : Fin Q, (4*Q-(p*Q+v.val)) =
        ∑ v : Fin Q, ((3*Q-p*Q)+(Q-v.val)) := by
      apply Finset.sum_congr rfl
      intro v _
      omega
    rw [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,if_pos h]
    have a := Sharp.range_sum Q Q le_rfl
    rw [Nat.mul_add,two_mul (∑ v : Fin Q, (Q-v.val)),a,Nat.mul_sub,Nat.sub_mul]
    have b := Nat.mul_le_mul_right (Q*Q) (show 2*p ≤ 7 by omega)
    have c := Nat.mul_le_mul_left Q (show p*Q ≤ 3*Q by omega)
    have t : 2*p*(Q*Q)=2*(Q*(p*Q)) := by ring
    have u : Q*(3*Q)=3*(Q*Q) := by ring
    rw [Nat.mul_add Q Q 1]
    omega
  · have a := Nat.mul_le_mul_right Q (le_of_not_gt h)
    have b (v : Fin Q) : 4*Q-(p*Q+v.val)=0 := by omega
    simp [b,h,show 7-2*p=0 by omega]

theorem total_def (Q : ℕ) :
    ∑ r : Rows Q, (4*Q-(place r.1*Q+r.2.val)) = 56*(Q*Q)+18*Q := by
  rw [Fintype.sum_prod_type]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Finset.mul_sum]
  simp only [band_def,Finset.sum_add_distrib,← Finset.sum_mul,sum_p,sum_c]
  omega

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def pay (Q : ℕ) := 896*(Q*Q)+288*Q
def shared (Q K : ℕ) := 64*Q*K-pay Q

theorem first_cost (f : Fin K ↪ Rows Q) :
    6*K-116*Q ≤ ∑ i, group (f i).1 := by
  have a := Sharp.floor_sum f (fun x => group x.1) 6
  have h : (∑ x : Rows Q, (6-group x.1)) = Q*116 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      ← Finset.mul_sum,sum_g]
  rw [h,Fintype.card_fin,Nat.mul_comm Q 116] at a
  omega

theorem other_first (hq : 800000 ≤ Q) (hk : K+72=36*Q) (f : Fin K ↪ Rows Q) :
    7*K-116*Q ≤ ∑ i, (12-group (f i).1) := by
  have b := first_cost (f.trans (flip Q).toEmbedding)
  have h : 7*K-116*Q = (6*K-116*Q) + ∑ _ : Fin K, 1 := by simp; omega
  rw [h]
  apply le_trans (Nat.add_le_add_right b _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  change group (flip Q (f i)).1 + 1 ≤ _
  rw [reflect_group]
  have := (bounds (f i).1).1
  omega

theorem exponent_cost (f : Fin K ↪ Rows Q) :
    shared Q K ≤ ∑ i, remExp (f i) := by
  have a := Sharp.floor_sum f (fun x => place x.1*Q+x.2.val) (4*Q)
  rw [Fintype.card_fin,total_def] at a
  simp only [remExp,← Finset.mul_sum]
  unfold shared pay
  apply Nat.sub_le_iff_le_add.mpr
  linarith

theorem other_cost (f : Fin K ↪ Rows Q) :
    shared Q K ≤ ∑ i, (spanE Q-remExp (f i)) := by
  refine (exponent_cost (f.trans (flip Q).toEmbedding)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  change remExp (flip Q (f i)) ≤ _
  rw [remExp,reflect_place,remExp,spanE,Nat.sub_mul]
  have a := Nat.mul_le_mul_right Q (show place (f i).1+1 ≤ 8 from (bounds (f i).1).2.1)
  rw [Nat.add_mul] at a
  change 16*(7*Q-place (f i).1*Q+(f i).2.rev.val) ≤ _
  rw [Fin.val_rev]
  omega

def common (Q K : ℕ) (c : GaussianInt) :=
  (J^(shared Q K) * star J^(shared Q K)) * star c^(6*K-116*Q) * c^(7*K-116*Q)

theorem numerator_prod (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Fin K ↪ Rows Q) :
    common Q K c ∣ ∏ i, numerator c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost f)) (pow_dvd_pow (star J) (other_cost f)))
    (pow_dvd_pow (star c) (first_cost f))) (pow_dvd_pow c (other_first hq hk f))

theorem shared_divisor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) :
    common Q K c ∣ ((integral Q K c).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Rows Q := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  apply (numerator_prod hq hk c g).trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact dvd_mul_right _ _

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem common_abs (Q K : ℕ) (c : GaussianInt) :
    mag (common Q K c) = 17^(shared Q K) * mag c ^ ((6*K-116*Q)+(7*K-116*Q)) := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm (shared Q K) 2,pow_mul,h1,mul_assoc,← pow_add]

theorem den_abs (Q : ℕ) (c : GaussianInt) :
    ‖ι (den Q c)‖ = 17^(64*Q) * mag c ^ 12 := by
  rw [den,map_mul,map_mul,map_pow,map_pow,map_pow,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_pow,length_star,← pow_add,show 32*Q+96*Q=2*(64*Q) by omega,pow_mul,Near.norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : n = 128*Q) :
    ∃ f : Col K ↪ Rows Q, 1 ≤ (17^(pay Q) * mag c ^ (232*Q-K)) *
      ‖((grid n Q K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc ⟨by omega,hk⟩ hn)
  obtain ⟨x,hx⟩ := shared_divisor hq hk c f
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; contradiction
  have pos : 0 < mag (common Q K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one]
  apply le_trans (b:=mag (((integral Q K c).submatrix f id).det))
  · rw [hx,mag_mul]
    exact le_mul_of_one_le_right pos.le (mag_lb hnz)
  have u : ι.mapMatrix ((integral Q K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol Q c j * ((grid n Q K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hn _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  have hx : 64*Q*K = shared Q K + pay Q := by
    rw [shared,Nat.sub_add_cancel]
    unfold pay
    have u := congrArg (fun i => i*Q) hk
    have v := Nat.mul_le_mul_right Q hq
    nlinarith
  rw [den_abs,common_abs,← mul_assoc,mul_pow,← pow_mul (17:ℝ),← pow_mul (mag c),
    hx,pow_add,show 12*K = ((6*K-116*Q)+(7*K-116*Q))+(232*Q-K) by omega,
    pow_add (mag c)]
  ring

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def B : ℝ := 1019/1000

theorem bpos : 0 < B := by unfold B; norm_num

theorem scale265 (hn : N+1 = 92*Q) :
    Real.sqrt 2 ^ (N-2*(22*Q)) * 2^(265*Q) ≤ 96^(2*(22*Q)) := by
  have h : Real.sqrt 2 ^ (N-2*(22*Q)) ≤ Real.sqrt 2^(2*(24*Q)) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(265*Q))).trans ?_
  rw [pow_mul,Real.sq_sqrt (by norm_num),← pow_add,show 24*Q+265*Q=289*Q by omega,
    show 2*(22*Q)=44*Q by omega,pow_mul,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 289=17*17 by decide,pow_mul]
  norm_num

theorem base265 (hq : 800000 ≤ Q) :
    (22:ℝ)*2^(265*Q) ≤ (4123/1000)^(128*Q)*B^(128*Q) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=Q) (by omega))
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by have := epos; positivity)
  rw [show 265=5*53 by decide,pow_mul (2:ℝ)]
  unfold ε B
  norm_num

open OMA.A274721.Near (norm_short diff_pow norm_w)

theorem small_error {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hr : 800000 ≤ Q) {j : ℕ} (hj : j < 12) :
    ‖twist (128*Q) c ^ j - 1‖ ≤ B^(128*Q) / (2^(265*Q) * mag c) := by
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(128*Q) by positivity)
  refine le_trans ?_ (base265 hr)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (128*Q))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(128*Q) * ‖twist (128*Q) c ^ j - 1‖) * (2^(265*Q) * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ 2^(265*Q) * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (128*Q) c - 1‖ * (‖ι J‖^(128*Q) * ‖ι c‖))) * 2^(265*Q) := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem upper_grid {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q)
    (f : Col K ↪ Rows Q) (hc : mag c ≤ B^(128*Q)) :
    ‖((grid (128*Q) Q K c).submatrix f id).det‖ ≤
      cost N K (22*Q) Q (B^(128*Q) / (2^(265*Q) * mag c)) := by
  let Y := E ∘ f
  let err (r : Col K) := A₀^Y r * (twist (128*Q) c ^ group (f r).1 - 1)
  have er (r : Col K) : ‖err r‖ ≤ B^(128*Q) / (2^(265*Q) * mag c) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact small_error sc hq (bounds (f r).1).1
  have eq : (grid (128*Q) Q K c).submatrix f id = m0 Y (fun r => A₀^Y r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,osc,err,Y,
        Function.comp_apply]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have bp := bpos
  refine det_bound (by positivity) ?_ (by omega) hn (by omega) hk f rfl
    (fun i => e_bound hn (f i)) er
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul (scale265 hn) hc hp.le (by positivity)).trans_eq (mul_comm _ _)

def raw (N K Q : ℕ) :=
  (17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
    cost N K (22*Q) Q (1/2^(265*Q))

theorem compare {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) (hc : mag c ≤ B^(128*Q)) :
    1 ≤ raw N K Q := by
  obtain ⟨f,hf⟩ := lower_grid sc hq hk rfl
  have h := upper_grid sc hq hk hn f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have hb := bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  unfold raw cost
  rw [show 232*Q-K = (232*Q-2*K)+K by omega,pow_add (mag c),pow_add (B^(128*Q)),
    div_pow,div_pow,mul_pow ((2:ℝ)^(265*Q)),one_pow]
  field_simp
  gcongr

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem anchor (hq : 800000 ≤ Q) :
    (17:ℝ)^pay Q ≤ 2^(3669*(Q*Q)) := by
  have h : pay Q ≤ 897*(Q*Q) := by
    unfold pay
    nlinarith
  apply le_trans (pow_le_pow_right₀ (by norm_num) h)
  rw [pow_mul,pow_mul (2:ℝ)]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 897=56*16+1 by decide,show 3669=229*16+5 by decide,
    pow_succ,pow_mul (17:ℝ),pow_add,pow_mul (2:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)
    (by positivity) (by positivity)

theorem shift_cost (hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (B^(128*Q))^(232*Q-K) ≤ 2^(693*(Q*Q)) := by
  have a : 1 ≤ B := by unfold B; norm_num
  have b : B^128 ≤ 45/4 := by unfold B; norm_num
  have h : 232*Q-K ≤ 198*Q := by omega
  apply le_trans (pow_le_pow_right₀ (one_le_pow₀ a) h)
  rw [pow_mul B,← pow_mul (B^128),show Q*(198*Q)=2*(99*(Q*Q)) by ring,pow_mul,
    show 693*(Q*Q) = 7*(99*(Q*Q)) by ring,pow_mul (2:ℝ)]
  have := bpos
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ (by positivity) b 2).trans (by norm_num)) _

theorem r_cost (Q : ℕ) :
    (96:ℝ)^(22*Q*(22*Q)) ≤ 2^(3190*(Q*Q)) := by
  rw [show 22*Q*(22*Q)=22*(22*(Q*Q)) by ring,show 3190*(Q*Q)=145*(22*(Q*Q)) by ring,
    pow_mul (96:ℝ),pow_mul (2:ℝ)]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem s_cost (hq : 800000 ≤ Q) :
    Real.sqrt 2^(22*Q*(22*Q+1)) ≤ (2:ℝ)^(243*(Q*Q)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt (by norm_num),← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

theorem large_power {r : ℕ} (hr : 30 ≤ r) : 20000*(r+1) ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

theorem poly_cost (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    (N+2:ℝ)^(K+K) * (2*K).factorial ≤ 2^(2*(Q*Q)) := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^(2*K)) := by
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have t : (2*(K:ℝ)) ≤ N+2 := by exact_mod_cast (show 2*K ≤ N+2 by omega)
  have b : (N:ℝ)+2 ≤ 2^(Q/100) := by
    exact_mod_cast (show N+2 ≤ 20000*(Q/100+1) by omega).trans
      (large_power (by omega))
  have a : (Q/100)*(K+K+2*K) ≤ 2*(Q*Q) := by
    have y := Nat.mul_le_mul (show 100*(Q/100) ≤ Q by omega)
      (show K+K+2*K ≤ 144*Q by omega)
    nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (e.trans (pow_le_pow_left₀ (by positivity) t _)) (by positivity)) ?_
  rw [← pow_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) b _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) a

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem exp1 (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    K*(N+1-K)+72*N ≤ 2017*(Q*Q) := by
  rw [show N+1-K=56*Q+72 by omega]
  have a := Nat.mul_le_mul (show K ≤ 36*Q by omega) (le_refl (56*Q+72))
  nlinarith

theorem exp2 (hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    9814*(Q*Q) < 300*(Q*Q) + 265*Q*K := by
  have a := congrArg (fun i => i*Q) hk
  nlinarith

set_option maxHeartbeats 800000 in
theorem raw_lt (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    raw N K Q < 1 := by
  let p := Q*Q
  have hb := bpos
  calc
    _ = ((17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
          ((N+2:ℝ)^(K+K) * (2*K).factorial) * 2^(K*(N+1-K)+72*N) *
          96^(22*Q*(22*Q)) * Real.sqrt 2^(22*Q*(22*Q+1))) /
          (2^(300*p)*2^(265*Q*K)) := by
      unfold raw cost p
      rw [div_pow,one_pow,pow_mul (2:ℝ) (265*Q)]
      ring
    _ < 1 := by
      rw [div_lt_one (by positivity),← pow_add]
      have a := mul_le_mul (anchor hq) (shift_cost hq hk) (by positivity) (by positivity)
      have b := mul_le_mul a (poly_cost hq hk hn) (by positivity) (by positivity)
      have c := mul_le_mul b (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (exp1 hq hk hn))
        (by positivity) (by positivity)
      have g := mul_le_mul c (r_cost Q) (by positivity) (by positivity)
      refine lt_of_le_of_lt (mul_le_mul g (s_cost hq) (by positivity) (by positivity)) ?_
      simp only [← pow_add]
      apply pow_lt_pow_right₀ (by norm_num)
      unfold p
      exact lt_of_eq_of_lt (by ring) (exp2 hq hk)

theorem exponential {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) : B^(128*Q) < mag c := by
  have hk : 36*Q-72+72=36*Q := by omega
  have hn : 92*Q-1+1=92*Q := by omega
  by_contra! hc
  exact (raw_lt hq hk hn).not_ge (compare sc hq hk hn hc)

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}
def G : ℝ := 10187/10000

theorem absorb (hr : 800000 ≤ Q) (hn : n ≤ 128*Q+127) :
    (5:ℝ)^127 * G^n ≤ B^(128*Q) := by
  have h : (5:ℝ)^127 * G^127 ≤ Real.sqrt ε ^ Q := by
    apply le_of_sq_le_sq _ (by have := epos; positivity)
    rw [← pow_mul,Nat.mul_comm Q 2,pow_mul,Real.sq_sqrt epos.le,← mul_pow,← pow_mul]
    refine le_trans ?_ (exp_bound (a:=3*(127*2)) (by omega))
    rw [pow_mul (2:ℝ) 3]
    exact pow_le_pow_left₀ (by unfold G; positivity) (by unfold G; norm_num) _
  have v : Real.sqrt ε * G^128 ≤ B^128 := by
    apply le_of_sq_le_sq _ (by have := bpos; positivity)
    rw [mul_pow,Real.sq_sqrt epos.le]
    unfold G ε B
    norm_num
  have g : 1 ≤ G := by unfold G; norm_num
  have gp := zero_lt_one.trans_le g
  calc
    _ ≤ (5:ℝ)^127 * G^(128*Q+127) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g hn) (by positivity)
    _ = (5^127 * G^127) * (G^128)^Q := by rw [pow_add,pow_mul]; ring
    _ ≤ (Real.sqrt ε * G^128)^Q := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [pow_mul B]
      exact pow_le_pow_left₀ (by have := epos; positivity) v _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (10187/10000:ℝ)^n < mag c := by
  let Q := n/128
  have hr : 800000 ≤ Q := by unfold Q; omega
  have hb : n ≤ 128*Q+127 := by unfold Q; omega
  have he : 128*Q+(n-128*Q) = n := by unfold Q; omega
  have sc' : (J^(128*Q)*(J^(n-128*Q)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hr hb).trans_lt (exponential sc' hr)
  rw [mag_mul,show mag (J^(n-128*Q)) = mag J ^ (n-128*Q) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-128*Q) ≤ 5^127 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra! h
  exact a.not_ge (mul_le_mul j h hm (by positivity))

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (10187/10000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (42/10:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 42/10
  let b : ℝ := 17 * (10187/10000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith

end
end OMA.A274721.Bands


namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

open OMA.S_oeis_a274721

def InWindow (n x : ℕ) : Prop :=
  (42/10:ℝ)^n < x ∧ x < limit5 n ∧ 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1

theorem window_iff : Exception n ↔ 105000000 < n ∧ ∃! x, InWindow n x := by
  constructor
  · intro he
    have hl := exception_large he
    obtain ⟨x,hx,dx,ex⟩ := (exception_iff_short he.1).mp he
    refine ⟨hl,x,⟨root_size hl dx,hx,dx,ex⟩,?_⟩
    rintro y ⟨_,hy,dy,_⟩
    have b := (limit_spec he.1).1
    have p : 2*5^n < (17:ℕ)^n := by
      have w : 2 < (3:ℕ)^n := lt_of_lt_of_le (by decide : 2 < (3:ℕ)^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        _ < 3^n * 5^n := Nat.mul_lt_mul_of_pos_right w (by positivity)
        _ ≤ 17^n := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) n
    by_contra ne
    have := root_sum (by decide) (by decide) (by omega) dy dx ne (by omega) (by omega)
    omega
  · rintro ⟨hl,x,⟨_,hx,dx,ex⟩,_⟩
    exact (exception_iff_short (by omega)).mpr ⟨x,hx,dx,ex⟩

theorem small_limit (hn : 1 < n) (h : (limit5 n : ℝ) ≤ (42/10:ℝ)^n) :
    a n = A034939 n ∨ a n = 5^n - A034939 n := by
  by_contra bad
  obtain ⟨_,x,⟨l,u,_⟩,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact l.not_ge ((show (x:ℝ) < limit5 n by exact_mod_cast u).le.trans h)

theorem from_window (cover : ∀ n x : ℕ, 105000000 < n → ¬ InWindow n x) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  obtain ⟨l,x,hx,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact cover n x l hx

end
end OMA.A274721.Bands

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

section
variable {β : Type} [DecidableEq β] [Fintype β] {ι₀ R : Type} [DecidableEq ι₀] [CommRing R]

theorem term_bound (s : Finset ι₀) (r : ι₀ → ℕ) (t : ι₀ → Option β)
    (F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R) (w : ι₀ → ι₀ → R) (hw : F w ≠ 0)
    (v : ℕ → β → ι₀ → R)
    (hv : ∀ i a, t i = some a → w i = v (r i) a) :
    s.card - (s.image r).card * Fintype.card β ≤ (s.filter fun i => t i = none).card := by
  let u := s.filter fun i => t i ≠ none
  let b := (s.image r) ×ˢ (Finset.univ : Finset (Option β)).erase none
  let g (i : ι₀) := (r i,t i)
  have hc : u.card ≤ b.card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2,Finset.mem_univ _⟩⟩
    · intro i hi j hj eq
      have er := congrArg Prod.fst eq
      have ea := congrArg Prod.snd eq
      change r i = r j at er
      change t i = t j at ea
      by_contra ne
      apply hw
      apply F.map_eq_zero_of_eq w _ ne
      cases ei : t i with
      | none => exact False.elim ((Finset.mem_filter.mp hi).2 ei)
      | some a =>
        cases ej : t j with
        | none => exact False.elim ((Finset.mem_filter.mp hj).2 ej)
        | some d =>
          simp only [ei,ej,Option.some.injEq] at ea
          rw [hv i a ei,hv j d ej,er,ea]
  simp [b,Finset.card_erase_of_mem] at hc
  have h := Finset.card_filter_add_card_filter_not (s:=s) (fun i => t i = none)
  change _ + u.card = _ at h
  omega

open scoped Matrix
variable [Fintype ι₀]

theorem det_residues (M : Matrix ι₀ ι₀ R) (s : Finset ι₀) (r : ι₀ → ℕ)
    (p : R) (v : ℕ → β → ι₀ → R) (a : ι₀ → β → R) (z : ι₀ → ι₀ → R)
    (h : ∀ i : ι₀, Mᵀ i = p • z i + ∑ j, a i j • v (r i) j) :
    p^(s.card - (s.image r).card * Fintype.card β) ∣ M.det := by
  let F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R := Matrix.detRowAlternating
  let b (i : ι₀) : Option β → R
    | none => p
    | some j => a i j
  let u (i : ι₀) : Option β → ι₀ → R
    | none => z i
    | some j => v (r i) j
  have he : M.det = F.toMultilinearMap (fun i => ∑ j, b i j • u i j) := by
    have ee : (fun i => ∑ j, b i j • u i j) = Mᵀ := by
      funext i
      rw [Fintype.sum_option,h i]
    rw [ee,← Matrix.det_transpose]
    rfl
  rw [he,MultilinearMap.map_sum]
  apply Finset.dvd_sum
  intro t _
  change _ ∣ F (fun i => b i (t i) • u i (t i))
  rw [F.map_smul_univ,smul_eq_mul]
  by_cases hz : F (fun i => u i (t i)) = 0
  · rw [hz,mul_zero]; exact dvd_zero _
  apply dvd_mul_of_dvd_left
  have hb := term_bound s r t F (fun i => u i (t i)) hz v (by
    intro i a e
    rw [e])
  let w := s.filter fun i => t i = none
  apply dvd_trans (pow_dvd_pow p hb)
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset w Finset.univ (fun i => b i (t i))
    (Finset.subset_univ _))
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]
end

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem fresh (hp : p.Prime) (A B : GaussianInt[X]) :
    ∃ Z : GaussianInt[X], (A+B)^p = A^p+B^p + C (p:GaussianInt) * Z := by
  rw [add_pow_prime_eq hp,map_natCast]
  generalize (∑ j ∈ Finset.Ioo 0 p,
    A ^ (j - 1) * B ^ (p - j - 1) * (↑(p.choose j / p) : GaussianInt[X])) = W
  exact ⟨A*B*W,by ring⟩

theorem q_fresh (hp : p.Prime) :
    ∃ Z : GaussianInt[X], (X^p)^2 = 1 + C (I^p) * X^p + q^p + C (p:GaussianInt)*Z := by
  obtain ⟨U,u⟩ := fresh hp q (C I * X + 1)
  obtain ⟨V,v⟩ := fresh hp (C I * X) 1
  rw [show q+(C I * X+1) = X^2 by unfold q; ring, v, mul_pow, one_pow,← map_pow] at u
  rw [← pow_mul,Nat.mul_comm,pow_mul] at u
  exact ⟨U+V,by rw [u]; ring⟩

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem expand_q (hp : p.Prime) (r t : ℕ) :
    ∃ (a b : GaussianInt) (U V : GaussianInt[X]),
      X^(r+p*t) = C a * X^r + C b * X^(r+p) + C (p:GaussianInt)*U + q^p*V := by
  obtain ⟨Z,hz⟩ := q_fresh hp
  induction t with
  | zero => exact ⟨1,0,0,0,by simp⟩
  | succ t ih =>
    obtain ⟨a,b,U,V,h⟩ := ih
    refine ⟨b,a+b*I^p,U*X^p+C b*X^r*Z,V*X^p+C b*X^r,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,h,pow_add X r p,map_add,map_mul]
    linear_combination C b*X^r*hz

theorem residue_q (hp : p.Prime) (hk : k ≤ p) (e : ℕ) :
    ∃ (a b : GaussianInt) (U : GaussianInt[X]), ∀ h,
      (remq k e).coeff h = a * (remq k (e%p)).coeff h +
        b * (remq k (e%p+p)).coeff h + (p:GaussianInt) * U.coeff h := by
  obtain ⟨a,b,U,V,h⟩ := expand_q hp (e%p) (e/p)
  rw [Nat.mod_add_div] at h
  have eq : q^p * V %ₘ q^k = 0 := by
    rw [modByMonic_eq_zero_iff_dvd (q_monic.pow k)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  refine ⟨a,b,U %ₘ q^k,?_⟩
  intro j
  simp only [remq,h,add_modByMonic,eq,add_zero,← smul_eq_C_mul,smul_modByMonic,
    coeff_add,coeff_smul,smul_eq_mul]

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem expand_binomial (hp : p.Prime) (r t : ℕ) :
    ∃ U V : GaussianInt[X], (X+1)^(r+p*t) = (X+1)^r + C (p:GaussianInt)*U + V*X^p := by
  obtain ⟨Z,hz⟩ := fresh hp X 1
  rw [one_pow] at hz
  induction t with
  | zero => exact ⟨0,0,by simp⟩
  | succ t ih =>
    obtain ⟨U,V,h⟩ := ih
    let B := (X+1 : GaussianInt[X])^(r+p*t)
    refine ⟨U+B*Z,V+B,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,hz]
    unfold B
    linear_combination h

theorem residue_binomial (hp : p.Prime) (e : ℕ) :
    ∃ U : GaussianInt[X], ∀ h < p,
      (e.choose h : GaussianInt) = ((e%p).choose h : GaussianInt) + (p:GaussianInt) * U.coeff h := by
  obtain ⟨U,V,h⟩ := expand_binomial hp (e%p) (e/p)
  rw [Nat.mod_add_div] at h
  refine ⟨U,?_⟩
  intro i hi
  have he := congrArg (fun z => Polynomial.coeff z i) h
  have e1 (j : ℕ) : ((X+1:GaussianInt[X])^j).coeff i = (j.choose i : GaussianInt) := by
    simpa using coeff_X_add_C_pow (1:GaussianInt) j i
  simpa only [coeff_add,e1,coeff_C_mul,coeff_mul_X_pow' _ _ _,if_neg hi.not_ge,add_zero] using he

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def exponent (n : ℕ) : Col l → ℕ := Sum.elim (fun j => 0+j.val) (fun j => n+j.val)

def scalar (c : GaussianInt) (i : Col l) : GaussianInt :=
  J^(idx i) * star J^(l-1-idx i) * Sum.elim (fun _ => c) (fun _ => star c) i

theorem mat_q (n : ℕ) (c : GaussianInt) (i : Col l) (h : Fin (2*k)) :
    mat n l k D c (.inl h) i = (remq k (exponent n i)).coeff h.val := by
  cases i <;> rfl

theorem mat_bin (n : ℕ) (c : GaussianInt) (i : Col l) (h : Fin D) :
    mat n l k D c (.inr h) i = scalar c i * ((exponent n i).choose h.val : GaussianInt) := by
  cases i <;> rfl

def generators (p k D r : ℕ) : Fin 3 → Row k D → GaussianInt :=
  ![Sum.elim (fun j => (remq k r).coeff j.val) (fun _ => 0),
    Sum.elim (fun j => (remq k (r+p)).coeff j.val) (fun _ => 0),
    Sum.elim (fun _ => 0) (fun j => (r.choose j.val : GaussianInt))]

theorem column (hp : p.Prime) (hk : k ≤ p) (hd : D ≤ p) (n : ℕ) (c : GaussianInt)
    (i : Col l) :
    ∃ (a : Fin 3 → GaussianInt) (z : Row k D → GaussianInt), ∀ j,
      mat n l k D c j i = (p:GaussianInt) * z j +
        ∑ t, a t * generators p k D (exponent n i % p) t j := by
  obtain ⟨a,b,U,hq⟩ := residue_q hp hk (exponent n i)
  obtain ⟨V,hv⟩ := residue_binomial hp (exponent n i)
  refine ⟨![a,b,scalar c i],Sum.elim (fun j => U.coeff j.val)
    (fun j => scalar c i * V.coeff j.val),?_⟩
  intro j
  rw [Fin.sum_univ_three]
  cases j with
  | inl j =>
    rw [mat_q,hq]
    simp [generators]
    ring
  | inr j =>
    rw [mat_bin,hv j.val (lt_of_lt_of_le j.isLt hd)]
    simp [generators]
    ring

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def loss (n p : ℕ) (s : Finset (Col l)) : ℕ :=
  s.card - (s.image fun i => exponent n i % p).card * Fintype.card (Fin 3)

def gain (n l p : ℕ) : ℕ := (Finset.univ : Finset (Finset (Col l))).sup (loss n p)

theorem minor_dvd_set (hp : p.Prime) (hk : k ≤ p) (hd : D ≤ p)
    (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) (s : Finset (Col l)) :
    (p:GaussianInt)^loss n p s ∣ ((mat n l k D c).submatrix f id).det := by
  choose a z ha using column (l:=l) hp hk hd n c
  apply det_residues _ s (fun i => exponent n i % p) (p:GaussianInt)
    (fun r t j => generators p k D r t (f j)) a (fun i j => z i (f j))
  intro i
  funext j
  simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply]
  exact ha i (f j)

theorem minor_dvd (hp : p.Prime) (hk : k ≤ p) (hd : D ≤ p)
    (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^gain n l p ∣ ((mat n l k D c).submatrix f id).det := by
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Finset (Col l))) Finset.univ_nonempty (loss n p)
  rw [gain,hs]
  exact minor_dvd_set hp hk hd _ _ _ _

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem cube (hp : p.Prime) :
    ∃ Z : GaussianInt[X],
      X^(3*p) = C (I^p) + C (p:GaussianInt)*Z + q^p * (X+C I)^p := by
  obtain ⟨U,h⟩ := fresh hp (q * (X+C I)) (C I)
  have e : q * (X+C I) + C I = X^3 := by
    have hI : (C I)^2 = (-1:GaussianInt[X]) := by
      rw [← map_pow,show I^2 = -1 by decide,map_neg,map_one]
    unfold q
    linear_combination -X*hI
  rw [e,← pow_mul,mul_pow,← map_pow] at h
  exact ⟨U,by rw [h]; ring⟩

theorem cube_expand (hp : p.Prime) (r t : ℕ) :
    ∃ (a : GaussianInt) (U V : GaussianInt[X]),
      X^(r+3*p*t) = C a * X^r + C (p:GaussianInt)*U + q^p*V := by
  obtain ⟨Z,hz⟩ := cube hp
  induction t with
  | zero => exact ⟨1,0,0,by simp⟩
  | succ t ih =>
    obtain ⟨a,U,V,h⟩ := ih
    let A : GaussianInt[X] := X^(r+3*p*t)
    refine ⟨a*I^p,U*C (I^p)+A*Z,V*C (I^p)+A*(X+C I)^p,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,hz,map_mul]
    unfold A
    linear_combination C (I^p)*h

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def high (k p j : ℕ) := (q^p * X^j) %ₘ q^k

theorem high_sum (hk : p ≤ k) (V : GaussianInt[X]) :
    ∃ b : Fin (2*(k-p)) → GaussianInt,
      (q^p * V) %ₘ q^k = ∑ j, b j • high k p j.val := by
  have d : (q^(k-p)).degree ≤ (↑(2*(k-p):ℕ)) := by
    rw [degree_eq_natDegree (q_monic.pow _).ne_zero,natDegree_pow,q_deg,mul_comm (k-p)]
  let b (j : Fin (2*(k-p))) := (V %ₘ q^(k-p)).coeff j.val
  have e : V %ₘ q^(k-p) = ∑ j, b j • (X^j.val : GaussianInt[X]) := by
    simp only [b,smul_eq_C_mul,C_mul_X_pow_eq_monomial]
    exact (sum_modByMonic_coeff (p:=V) (q_monic.pow _) d).symm
  refine ⟨b,?_⟩
  have he : V = (∑ j, b j • (X^j.val : GaussianInt[X])) + q^(k-p) * (V /ₘ q^(k-p)) :=
    by rw [← e,modByMonic_add_div]
  conv_lhs => rw [he,mul_add,← mul_assoc (q^p) (q^(k-p)),← pow_add,Nat.add_sub_of_le hk,
    add_modByMonic,self_mul_modByMonic (q_monic.pow _),add_zero]
  rw [Finset.mul_sum,← modByMonicHom_apply,map_sum]
  simp only [mul_smul_comm,map_smul,modByMonicHom_apply,high]

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem periodic (hp : p.Prime) (hk : p ≤ k) (e : ℕ) :
    ∃ (a : GaussianInt) (U : GaussianInt[X]) (b : Fin (2*(k-p)) → GaussianInt), ∀ h,
      (remq k e).coeff h = (p:GaussianInt) * U.coeff h +
        (a * (remq k (e%(3*p))).coeff h + ∑ j, b j * (high k p j.val).coeff h) := by
  obtain ⟨a,U,V,h⟩ := cube_expand hp (e%(3*p)) (e/(3*p))
  rw [Nat.mod_add_div] at h
  obtain ⟨b,hb⟩ := high_sum hk V
  refine ⟨a,U %ₘ q^k,b,?_⟩
  intro j
  simp only [remq,h,add_modByMonic,hb,← smul_eq_C_mul,smul_modByMonic,
    coeff_add,coeff_smul,smul_eq_mul,finsetSum_coeff]
  ring

def residues (n l p : ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Col l => exponent n i % (3*p))

def residueIdx (n p : ℕ) (i : Col l) : ↥(residues n l p) :=
  ⟨exponent n i % (3*p),Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

abbrev Labels (n l p k D : ℕ) := ↥(residues n l p) ⊕ (Fin (2*(k-p)) ⊕ Fin D)

def vectors (n l p k D : ℕ) : Labels n l p k D → Row k D → GaussianInt
  | .inl r => Sum.elim (fun h => (remq k r.val).coeff h.val) (fun _ => 0)
  | .inr (.inl j) => Sum.elim (fun h => (high k p j.val).coeff h.val) (fun _ => 0)
  | .inr (.inr j) => Sum.elim (fun _ => 0) (fun h => if j = h then 1 else 0)

theorem periodic_column (hp : p.Prime) (hk : p ≤ k) (n : ℕ) (c : GaussianInt) (i : Col l) :
    ∃ (u : Labels n l p k D → GaussianInt) (z : Row k D → GaussianInt), ∀ j,
      mat n l k D c j i = (p:GaussianInt) * z j +
        ∑ t, u t * vectors n l p k D t j := by
  obtain ⟨a,U,b,h⟩ := periodic hp hk (exponent n i)
  let u : Labels n l p k D → GaussianInt := Sum.elim
    (fun r => if r = residueIdx n p i then a else 0)
    (Sum.elim b (fun j => mat n l k D c (.inr j) i))
  refine ⟨u,Sum.elim (fun j => U.coeff j.val) (fun _ => 0),?_⟩
  intro j
  cases j with
  | inl j =>
    rw [mat_q,h]
    simp [Fintype.sum_sum_type,u,vectors]
    exact Or.inl rfl
  | inr j =>
    simp [Fintype.sum_sum_type,u,vectors]

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def periodGain (n l p k D : ℕ) : ℕ :=
  2*l - ((residues n l p).card + (2*(k-p) + D))

theorem period_dvd (hp : p.Prime) (hk : p ≤ k)
    (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^periodGain n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  choose a z ha using periodic_column (D:=D) (l:=l) hp hk n c
  have u := det_residues ((mat n l k D c).submatrix f id) Finset.univ (fun _ => 0)
    (p:GaussianInt) (fun _ t j => vectors n l p k D t (f j)) a (fun i j => z i (f j)) (by
      intro i
      funext j
      simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,Finset.sum_apply]
      exact ha i (f j))
  apply dvd_trans _ u
  apply pow_dvd_pow
  have h : (Finset.univ.image (fun _ : Col l => (0:ℕ))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    simp
  have b := Nat.mul_le_mul_right (Fintype.card (Labels n l p k D)) h
  rw [one_mul] at b
  simp only [periodGain,Finset.card_univ,Col,Fintype.card_sum,Fintype.card_fin,Labels,
    Fintype.card_coe] at b ⊢
  omega

def fullGain (n l p k D : ℕ) :=
  max (if k ≤ p ∧ D ≤ p then gain n l p else 0)
    (if p ≤ k then periodGain n l p k D else 0)

theorem full_dvd (hp : p.Prime) (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^fullGain n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  unfold fullGain
  rcases le_total (if k ≤ p ∧ D ≤ p then gain n l p else 0)
      (if p ≤ k then periodGain n l p k D else 0) with h|h
  · rw [max_eq_right h]
    split
    · exact period_dvd hp (by assumption) _ _ _
    · simp
  · rw [max_eq_left h]
    split
    · exact minor_dvd hp (by tauto) (by tauto) _ _ _
    · simp

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def primes (n l : ℕ) : Finset ℕ :=
  (Finset.range (n+l)).filter fun p => p.Prime ∧ p ≠ 17

def factor (n l k D : ℕ) : ℕ :=
  ∏ p ∈ primes n l, p ^ fullGain n l p k D

theorem cop {p b : ℕ} (hp : p.Prime) (hb : b.Prime) (hne : p ≠ b) :
    IsCoprime (p:GaussianInt) (b:GaussianInt) := by
  simpa using (((Nat.coprime_primes hp hb).mpr hne).isCoprime.map (Int.castRingHom GaussianInt))

theorem combined (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17:GaussianInt)^fee (selected f).card * (factor n l k D : GaussianInt) ∣
      ((mat n l k D c).submatrix f id).det := by
  have hp {p : ℕ} (h : p ∈ primes n l) := (Finset.mem_filter.mp h).2
  simp only [factor,Nat.cast_prod,Nat.cast_pow]
  apply IsCoprime.mul_dvd _ (det_factor n c f)
  · apply Finset.prod_dvd_of_coprime
    · intro p hp' b hb ne
      exact (cop (hp hp').1 (hp hb).1 ne).pow
    · intro p h
      exact full_dvd (hp h).1 n c f
  · apply IsCoprime.prod_right
    intro p h
    have e := cop (by decide : Nat.Prime 17) (hp h).1 (hp h).2.symm
    norm_num at e
    exact e.pow

theorem lower (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D c).submatrix f id).det ≠ 0) :
    (17:ℝ)^fee (selected f).card * (factor n l k D:ℝ) ≤
      mag ((mat n l k D c).submatrix f id).det := by
  obtain ⟨a,ha⟩ := combined n c f
  have na : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    exact ne ha
  rw [ha,mag_mul,mag_mul]
  have e (m : ℕ) : mag (m:GaussianInt) = (m:ℝ) := by
    simp [mag]
  have g (m : ℕ) : mag (17^m) = (17:ℝ)^m := by
    simpa using e (17^m)
  rw [g,e]
  exact le_mul_of_one_le_right (by positivity) (mag_lb na)

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def Improved (n l k D : ℕ) : Prop :=
  0 < l ∧ l ≤ n ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, bound n f < (17:ℝ)^fee (selected f).card *
      (factor n l k D:ℝ) * (Real.sqrt 17 ^ n)^(selected f).card

theorem no_exception (hn : 1 < n) (hg : Improved n l k D) : ¬ Exception n := by
  intro e
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨hl,hln,hk,hd,hcount,h⟩ := hg
  have ne : c ≠ 0 := by
    intro hz
    have := hc.1
    simp [hz] at this
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj ne hl hln hk hd hcount)
  exact (h f).not_ge ((mul_le_mul_of_nonneg_right (lower n c f hf)
    (by positivity)).trans (minor_upper f hc hn))

open OMA.S_oeis_a274721

theorem from_improved (cover : ∀ n : ℕ, 105000000 < n → ∃ l k D, Improved n l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra h
  have e : Exception n := ⟨hn,h⟩
  obtain ⟨l,k,D,p⟩ := cover n (exception_large e)
  exact no_exception hn p e

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

variable {a b w : ℕ}

def pair (h : a+p+w ≤ l) (i : Fin w × Bool) : Fin l :=
  ⟨a+i.1.val+(if i.2 then p else 0),by split <;> omega⟩

theorem pair_inj (h : a+p+w ≤ l) (hw : w ≤ p) : Function.Injective (pair h) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have t := congrArg Fin.val e
  cases u <;> cases v <;> simp [pair] at t ⊢ <;> first | exact Fin.ext (by omega) | omega

abbrev Four (w : ℕ) := (Fin w × Bool) ⊕ (Fin w × Bool)

def quad (ha : a+p+w ≤ l) (hb : b+p+w ≤ l) : Four w → Col l :=
  Sum.map (pair ha) (pair hb)

theorem quad_inj (ha : a+p+w ≤ l) (hb : b+p+w ≤ l) (hw : w ≤ p) :
    Function.Injective (quad ha hb) := by
  intro i j eq
  cases i <;> cases j <;> simp [quad] at eq ⊢
  · exact pair_inj ha hw eq
  · exact pair_inj hb hw eq

theorem quad_mod (ha : a+p+w ≤ l) (hb : b+p+w ≤ l) (e : a+2*p = n+b) (i : Four w) :
    ∃ j : Fin w, exponent n (quad ha hb i) % p = (a+j.val) % p := by
  rcases i with ⟨i,u⟩|⟨i,u⟩
  · refine ⟨i,?_⟩
    cases u <;> simp [quad,exponent,pair]
  · refine ⟨i,?_⟩
    cases u
    · change (n+(b+i.val+0))%p = _
      rw [show n+(b+i.val+0) = a+i.val+p+p by omega,Nat.add_mod_right,Nat.add_mod_right]
    · change (n+(b+i.val+p))%p = _
      rw [show n+(b+i.val+p) = a+i.val+p+p+p by omega,Nat.add_mod_right,
        Nat.add_mod_right,Nat.add_mod_right]

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def distN (n t : ℕ) := n-t + (t-n)

theorem residue_bound (n l p : ℕ) :
    (residues n l p).card ≤ l + distN n (3*p) := by
  let a := n-3*p
  let b := 3*p-n
  let t := n-a
  let s := Finset.range (l+distN n (3*p))
  have hs : residues n l p ⊆ s.image (fun i => (t+i)%(3*p)) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    cases i with
    | inl i =>
      refine Finset.mem_image.mpr ⟨b+i.val,Finset.mem_range.mpr ?_,?_⟩
      · unfold distN b
        omega
      · change (t+(b+i.val))%(3*p) = (0+i.val)%(3*p)
        have e : t + (b+i.val) = i.val + 3*p := by unfold t a b; omega
        rw [e,Nat.add_mod_right,zero_add]
    | inr i =>
      refine Finset.mem_image.mpr ⟨a+i.val,Finset.mem_range.mpr ?_,?_⟩
      · unfold distN a
        omega
      · change (t+(a+i.val))%(3*p) = (n+i.val)%(3*p)
        rw [show t+(a+i.val) = n+i.val by unfold t a; omega]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (le_of_eq (Finset.card_range _)))

theorem period_lower (n l p k D : ℕ) :
    l - distN n (3*p) - 2*(k-p) - D ≤ periodGain n l p k D := by
  unfold periodGain
  have := residue_bound n l p
  omega

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem quad_gain {a b w : ℕ} (ha : a+p+w ≤ l) (hb : b+p+w ≤ l)
    (hw : w ≤ p) (e : a+2*p = n+b) :
    w ≤ gain n l p := by
  let s := Finset.univ.image (quad ha hb)
  have hs : s.card = 4*w := by
    unfold s
    rw [Finset.card_image_of_injective _ (quad_inj ha hb hw)]
    simp [Four]
    omega
  let t := Finset.univ.image (fun j : Fin w => (a+j.val)%p)
  have ht : t.card ≤ w := Finset.card_image_le.trans (by simp)
  have sub : (s.image fun i => exponent n i % p) ⊆ t := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,hj⟩ := quad_mod ha hb e u
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩
  have h := (Finset.card_le_card sub).trans ht
  have g : loss n p s ≤ gain n l p := Finset.le_sup (Finset.mem_univ s)
  rw [loss,hs,Fintype.card_fin] at g
  omega

theorem gain_lower (n l p : ℕ) : min p (l-p-distN n (2*p)) ≤ gain n l p := by
  by_cases h : min p (l-p-distN n (2*p)) = 0
  · rw [h]; omega
  unfold distN at *
  apply quad_gain (a:=n-2*p) (b:=2*p-n) <;> omega

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def exponentLB (n l p k D : ℕ) :=
  max (if k ≤ p ∧ D ≤ p then min p (l-p-distN n (2*p)) else 0)
    (if p ≤ k then l-distN n (3*p)-2*(k-p)-D else 0)

def productLB (n l k D : ℕ) : ℕ :=
  ∏ p ∈ primes n l, p ^ exponentLB n l p k D

theorem exponent_le (n l p k D : ℕ) :
    exponentLB n l p k D ≤ fullGain n l p k D := by
  unfold exponentLB fullGain
  apply max_le_max
  · split <;> first | exact gain_lower _ _ _ | exact le_rfl
  · split <;> first | exact period_lower _ _ _ _ _ | exact le_rfl

theorem product_le (n l k D : ℕ) : productLB n l k D ≤ factor n l k D := by
  apply Finset.prod_le_prod' 
  intro p h
  have hp := (Finset.mem_filter.mp h).2.1
  exact Nat.pow_le_pow_right hp.pos (exponent_le n l p k D)

theorem needed (e : Exception n)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, (17:ℝ)^fee (selected f).card * (productLB n l k D:ℝ) *
      (Real.sqrt 17 ^ n)^(selected f).card ≤ bound n f := by
  by_contra! h
  refine no_exception e.1 (l:=l) (k:=k) (D:=D) ⟨hl,hln,hk,hd,hc,?_⟩ e
  intro f
  apply (h f).trans_le
  have b : (productLB n l k D:ℝ) ≤ factor n l k D := by exact_mod_cast product_le n l k D
  gcongr

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

def index (r : ℕ) : Col l → ℕ := Sum.elim (fun j => j.val+r) (fun j => j.val)

def reflect (l : ℕ) : Equiv.Perm (Col l) :=
  (mirror l).trans (Equiv.sumComm _ _)

def cut (l r t : ℕ) := min l (min t ((t+r)/2))

def charge (l r t : ℕ) :=
  t*cut l r t - ∑ i : Col l, (cut l r t - index r i)

theorem lower_sum (r : ℕ) (u : Finset (Col l)) (σ : Equiv.Perm (Col l)) :
    charge l r u.card ≤ ∑ i ∈ u, index r (σ i) := by
  let d := cut l r u.card
  have h : (∑ i ∈ u, (d-index r (σ i))) ≤ ∑ i : Col l, (d-index r i) := by
    rw [← Equiv.sum_comp σ (fun i => d-index r i)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have z : (∑ _i ∈ u, d) ≤ ∑ i ∈ u, (index r (σ i) + (d-index r (σ i))) :=
    Finset.sum_le_sum fun i _ => by omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at z
  exact Nat.sub_le_iff_le_add.mpr (z.trans (Nat.add_le_add_left h _))

theorem cell (c : GaussianInt) (r : ℕ) (j : Row k D) (i : Col l)
    (h : weighted j = true) :
    J^(index r i) * star J^(index r (reflect l i)) ∣ mat s l k D (J^r*c) j i := by
  cases j with
  | inl j => contradiction
  | inr j =>
    cases i with
    | inl i =>
      change J^(i.val+r) * star J^i.rev.val ∣ jet l 0 (J^r*c) j.val i.val
      rw [show i.rev.val = l-1-i.val by rw [Fin.val_rev]; omega,pow_add,jet]
      exact ⟨c * ((0+i.val).choose j.val : GaussianInt),by ring⟩
    | inr i =>
      change J^i.val * star J^(i.rev.val+r) ∣ jet l s (star (J^r*c)) j.val i.val
      rw [show i.rev.val = l-1-i.val by rw [Fin.val_rev]; omega,pow_add,jet,star_mul,star_pow]
      exact ⟨star c * ((s+i.val).choose j.val : GaussianInt),by ring⟩

end
end OMA.A274721.Interpolation.Shifted

namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

theorem det_factor (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17 : GaussianInt)^charge l r (selected f).card ∣ ((mat n l k D (J^r*c)).submatrix f id).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let s := selected f
  let A := mat n l k D (J^r*c)
  rw [← Equiv.prod_comp σ.symm (fun i => ((mat n l k D (J^r*c)).submatrix f id) (σ i) i)]
  simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ s))
  have h : (∏ j ∈ s, J^(index r (σ.symm j)) * star J^(index r (reflect l (σ.symm j)))) ∣
      ∏ j ∈ s, A (f j) (σ.symm j) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    exact cell _ _ _ _ (Finset.mem_filter.mp hj).2
  apply dvd_trans _ h
  rw [← pi_star,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  exact mul_dvd_mul (pow_dvd_pow _ (lower_sum r s σ.symm))
    (pow_dvd_pow _ (lower_sum r s (σ.symm.trans (reflect l))))


theorem combined (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17:GaussianInt)^charge l r (selected f).card * (PrimeFactor.factor n l k D : GaussianInt) ∣
      ((mat n l k D (J^r*c)).submatrix f id).det := by
  have hp {p : ℕ} (h : p ∈ primes n l) := (Finset.mem_filter.mp h).2
  simp only [PrimeFactor.factor,Nat.cast_prod,Nat.cast_pow]
  apply IsCoprime.mul_dvd _ (det_factor n r c f)
  · apply Finset.prod_dvd_of_coprime
    · intro p hp' b hb ne
      exact (cop (hp hp').1 (hp hb).1 ne).pow
    · intro p h
      exact full_dvd (hp h).1 n (J^r*c) f
  · apply IsCoprime.prod_right
    intro p h
    have e := cop (by decide : Nat.Prime 17) (hp h).1 (hp h).2.symm
    norm_num at e
    exact e.pow

theorem lower (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D (J^r*c)).submatrix f id).det ≠ 0) :
    (17:ℝ)^charge l r (selected f).card * (PrimeFactor.factor n l k D:ℝ) ≤
      mag ((mat n l k D (J^r*c)).submatrix f id).det := by
  obtain ⟨a,ha⟩ := combined n r c f
  have na : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    exact ne ha
  rw [ha,mag_mul,mag_mul]
  have e (m : ℕ) : mag (m:GaussianInt) = (m:ℝ) := by
    simp [mag]
  have g (m : ℕ) : mag (17^m) = (17:ℝ)^m := by
    simpa using e (17^m)
  rw [g,e]
  exact le_mul_of_one_le_right (by positivity) (mag_lb na)

end
end OMA.A274721.Interpolation.Shifted

namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

def bound (s n : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (Real.sqrt 17 ^ (l-1))^(selected f).card *
    weight (minorPoly s f) (selected f).card n

theorem minor_upper (f : Col l ↪ Row k D) {c : GaussianInt} (h : (J^s*c).im = -1)
    (hn : ‖ι (J^s*c)‖ ≤ (5:ℝ)^n) :
    mag ((mat s l k D c).submatrix f id).det * (Real.sqrt 17 ^ s)^(selected f).card ≤
      bound s n f := by
  have ne : c ≠ 0 := by
    intro e
    have := h
    simp [e] at this
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity s h)
  simp only [norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one] at b
  have hh := weight_bound (minor_deg s f) (norm_nonneg _) hn b
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq] at hh
  unfold mag
  change ‖ι _‖ * _ ≤ _
  rw [minor_scale s f ne,norm_mul,norm_pow,norm_mul,norm_pow,length_star,length_eq,bound]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by rw [mul_pow,mul_pow]; ring)



end
end OMA.A274721.Interpolation.Shifted

namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

def cost (s r : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (17:ℝ)^charge l r (selected f).card * (productLB s l k D:ℝ) *
    (Real.sqrt 17 ^ s)^(selected f).card

theorem necessary (e : Exception n) (eq : s+r=n)
    (hl : 0 < l) (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (hc : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, cost s r f ≤ bound s n f := by
  obtain ⟨c,h⟩ := (criterion e.1).mp e
  have ht : J^s*(J^r*c) = J^n*c := by rw [← mul_assoc,← pow_add,eq]
  have hi : (J^s*(J^r*c)).im = -1 := by rw [ht]; exact h.1
  have hn : ‖ι (J^s*(J^r*c))‖ ≤ (5:ℝ)^n := by rw [ht]; exact length_bound h e.1
  have ne : J^r*c ≠ 0 := by intro he; simp [he] at hi
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj ne hl hls hk hd hc)
  refine ⟨f,le_trans ?_ (minor_upper f hi hn)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (lower s r c f hf)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast product_le s l k D) (by positivity)

def Sufficient (n s r l k D : ℕ) : Prop :=
  s+r=n ∧ 0 < l ∧ l ≤ s ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, bound s n f < cost s r f

open OMA.S_oeis_a274721

theorem from_shift (cover : ∀ n : ℕ, 105000000 < n → ∃ s r l k D, Sufficient n s r l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨s,r,l,k,D,eq,hl,hls,hk,hd,hc,h⟩ := cover n (exception_large e)
  obtain ⟨f,hf⟩ := necessary e eq hl hls hk hd hc
  exact (h f).not_ge hf

end
end OMA.A274721.Interpolation.Shifted

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def beta (c : GaussianInt) := ι (star c) / ι c

theorem nonzero (hc : Short n c) : c ≠ 0 := by
  intro e
  have := hc.1
  simp [e] at this

theorem dist_eq (hc : Short n c) :
    ‖beta c - α^n‖ * ‖ι (J^n*c)‖ = 2 := by
  have e : beta c - α^n = delta n c * α^n := by
    rw [beta,delta,twist]
    have := alpha_ne
    have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
    field_simp
  have ha : ‖α‖ = 1 := by
    rw [α,norm_div,length_star,length_eq,div_self (by positivity)]
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity n hc.1)
  simp only [norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one] at b
  rwa [e,norm_mul,norm_pow,ha,one_pow,mul_one]

def integralEval (P : GaussianInt[X]) (d : ℕ) (c : GaussianInt) :=
  ∑ i ∈ Finset.range (d+1), P.coeff i * (star c)^i * c^(d-i)

theorem map_integralEval {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (hd : P.natDegree ≤ d) (hc : φ c ≠ 0) :
    φ (integralEval P d c) = (P.map φ).eval (φ (star c) / φ c) * φ c ^ d := by
  rw [integralEval,map_sum,eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hd)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul,map_mul,map_pow,map_pow,coeff_map,div_pow]
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le hi',pow_add]
  field_simp

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def size (n d : ℕ) (P : GaussianInt[X]) :=
  weight (taylor (α^n) (P.map ι)) d n

theorem vanishing_of_eval {z : ℂ} (hc : Short n c) (hd : P.natDegree ≤ d)
    (he : (P.map ι).eval (beta c) = z)
    (hw : ‖z‖ * ‖ι (J^n*c)‖^d < (Real.sqrt 17 ^ n)^d) :
    integralEval P d c = 0 := by
  by_contra hne
  have hl := mag_lb hne
  change 1 ≤ ‖ι _‖ at hl
  have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  rw [map_integralEval ι hd hc',← beta,he,norm_mul,norm_pow] at hl
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq,mul_pow,mul_left_comm] at hw
  exact hw.not_ge (le_mul_of_one_le_right (by positivity) hl)

theorem vanishes (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hw : size n d P < (Real.sqrt 17 ^ n)^d) :
    integralEval P d c = 0 := by
  have ht : (taylor (α^n) (P.map ι)).natDegree ≤ d := by
    rw [natDegree_taylor]
    exact natDegree_map_le.trans hd
  have h := weight_bound ht (norm_nonneg _) (length_bound hc hn) (dist_eq hc)
  rw [taylor_eval,sub_add_cancel] at h
  exact vanishing_of_eval hc hd rfl (h.trans_lt hw)

theorem vanishes_complex (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hw : size n d P < (Real.sqrt 17 ^ n)^d) :
    (P.map ι).eval (beta c) = 0 := by
  have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have e := map_integralEval ι hd hc'
  rw [vanishes hc hn hd hw,map_zero,← beta] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hc')

theorem common_root {K : Type*} [Field K] {p q : K[X]} {x : K}
    (hp : p.eval x = 0) (hq : q.eval x = 0) : ¬ IsCoprime p q := by
  intro he
  exact (he.map (evalRingHom x)).ne_zero_or_ne_zero.elim (· hp) (· hq)

def Small (n d : ℕ) (P : GaussianInt[X]) : Prop :=
  P.natDegree ≤ d ∧ size n d P < (Real.sqrt 17 ^ n)^d

open OMA.S_oeis_a274721

theorem from_pair (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d m P Q, Small n d P ∧ Small n m Q ∧ IsCoprime (P.map ι) (Q.map ι)) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,m,P,Q,⟨hp,sp⟩,⟨hq,sq⟩,cop⟩ := cover n (exception_large e)
  exact common_root (vanishes_complex hc hn hp sp) (vanishes_complex hc hn hq sq) cop

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem weight_deriv (Q : ℂ[X]) (n : ℕ) (hh : h ≤ d) :
    2^h * weight (hasseDeriv h Q) (d-h) n ≤ (d.choose h : ℝ) * weight Q d n := by
  let f : ℕ → ℝ := fun i => ‖Q.coeff i‖ * 2^i * ((5:ℝ)^n)^(d-i)
  have hs : Finset.Ico h (d+1) ⊆ Finset.range (d+1) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc
    _ ≤ (d.choose h : ℝ) * ∑ i ∈ Finset.Ico h (d+1), f i := by
      rw [Finset.sum_Ico_eq_sum_range,show d+1-h = d-h+1 by omega,weight,
        Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hch : ((i+h).choose h : ℝ) ≤ d.choose h := by
        exact_mod_cast Nat.choose_le_choose h (show i+h ≤ d by omega)
      dsimp [f]
      rw [hasseDeriv_coeff,norm_mul,Complex.norm_natCast,add_comm h i,
        show d-(i+h) = d-h-i by omega,pow_add]
      have hpos : 0 ≤ ‖Q.coeff (i+h)‖ * (2^i * 2^h) * ((5:ℝ)^n)^(d-h-i) := by positivity
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hch hpos)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by dsimp [f]; positivity

theorem hasse_map {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (P : GaussianInt[X]) (h : ℕ) :
    (hasseDeriv h P).map φ = hasseDeriv h (P.map φ) := by
  ext i
  simp [hasseDeriv_coeff]

theorem commute (Q : ℂ[X]) (a : ℂ) (h : ℕ) :
    taylor a (hasseDeriv h Q) = hasseDeriv h (taylor a Q) := by
  apply Polynomial.funext
  intro x
  rw [taylor_eval,← taylor_coeff x,taylor_taylor,taylor_coeff]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def SmallAt (n d : ℕ) (P : GaussianInt[X]) (h : ℕ) : Prop :=
  (d.choose h : ℝ) * size n d P < 2^h * (Real.sqrt 17 ^ n)^(d-h)

theorem SmallAt.deriv (ha : SmallAt n d P h) (hd : P.natDegree ≤ d) (hh : h ≤ d) :
    Small n (d-h) (hasseDeriv h P) := by
  refine ⟨(natDegree_hasseDeriv_le P h).trans (Nat.sub_le_sub_right hd h),?_⟩
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^h by positivity)
  rw [size,hasse_map,commute]
  exact (weight_deriv _ _ hh).trans_lt ha

theorem multiplicity (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hs : ∀ h < m, SmallAt n d P h) :
    (X - C (beta c)) ^ m ∣ (P.map ι) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  have hi' := (hs i hi).deriv hd (by omega)
  rw [taylor_coeff,← hasse_map]
  exact vanishes_complex hc hn hi'.1 hi'.2

theorem ordinary_deriv (ha : SmallAt n d P 1) (hd : P.natDegree ≤ d) (hh : 1 ≤ d) :
    Small n (d-1) (derivative P) := by
  rw [← hasseDeriv_one]
  exact ha.deriv hd hh

open OMA.S_oeis_a274721

theorem from_derivative (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P, 1 ≤ d ∧ Small n d P ∧ SmallAt n d P 1 ∧
      IsCoprime (P.map ι) (derivative (P.map ι))) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  apply from_pair
  intro n hn
  obtain ⟨d,P,hd,hp,ha,cop⟩ := cover n hn
  refine ⟨d,d-1,P,derivative P,hp,ordinary_deriv ha hp.1 hd,?_⟩
  rwa [← hasseDeriv_one,hasse_map,hasseDeriv_one]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] (φ : GaussianInt →+* K)

theorem projective (hc : Short n c) (ht : (2:K) ≠ 0) :
    φ c ≠ 0 ∨ φ (star c) ≠ 0 := by
  by_contra! e
  have hd : star (J^n*c) - J^n*c = 2*I := by
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_star,
      Zsqrtd.im_star,hc.1] <;> norm_num [I]
  have he := congrArg φ hd
  rw [map_sub,star_mul,map_mul,map_mul,e.1,e.2,zero_mul,mul_zero,sub_zero,
    map_mul,map_ofNat] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_left ht
  have hs := congrArg φ (show I * I = -1 by decide)
  simp [hi] at hs

theorem homogeneous_top (hz : φ c = 0) (P : GaussianInt[X]) (d : ℕ) :
    φ (integralEval P d c) = φ (P.coeff d) * φ (star c)^d := by
  rw [integralEval,map_sum,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [map_mul,map_pow,hz,zero_pow (by omega : d-i ≠ 0),mul_zero]

theorem survives (hc : Short n c) (ht : (2:K) ≠ 0) (hn : 1 < n)
    (hp : Small n d P) (htop : φ (P.coeff d) ≠ 0) : φ c ≠ 0 := by
  intro hz
  have e := homogeneous_top φ hz P d
  rw [vanishes hc hn hp.1 hp.2,map_zero] at e
  exact (mul_ne_zero htop (pow_ne_zero _ ((projective φ hc ht).resolve_left (by simp [hz])))) e.symm

theorem vanishes_mod (hc : Short n c) (hn : 1 < n)
    (hp : Small n d P) (hz : φ c ≠ 0) :
    (P.map φ).eval (φ (star c) / φ c) = 0 := by
  have e := map_integralEval φ hp.1 hz
  rw [vanishes hc hn hp.1 hp.2,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hz)

theorem char17 [CharP K 17] (hc : Short n c) :
    φ c ≠ 0 ∧ φ (star c) ≠ 0 := by
  have e := congrArg φ (Zsqrtd.norm_eq_mul_conj c)
  rw [map_intCast,map_mul] at e
  suffices hne : φ c * φ (star c) ≠ 0 from (mul_ne_zero_iff.mp hne)
  rw [← e,Ne,CharP.intCast_eq_zero_iff]
  intro hd
  exact hc.2.1 (Int.natAbs_dvd_natAbs.mpr hd)

def mod17 : GaussianInt →+* ZMod 17 :=
  Zsqrtd.lift (d := -1) ⟨-4, by decide⟩

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] (φ : GaussianInt →+* K)

theorem multiplicity_mod (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hs : ∀ h < m, SmallAt n d P h) (hz : φ c ≠ 0) :
    (X - C (φ (star c) / φ c)) ^ m ∣ (P.map φ) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  rw [taylor_coeff,← hasse_map]
  exact vanishes_mod φ hc hn ((hs i hi).deriv hd (by omega)) hz

open OMA.S_oeis_a274721

theorem from_reductions (ht : (2:K) ≠ 0) (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d m P Q, Small n d P ∧ Small n m Q ∧ φ (P.coeff d) ≠ 0 ∧
      ∀ x : K, (P.map φ).eval x ≠ 0 ∨ (Q.map φ).eval x ≠ 0) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,m,P,Q,hp,hq,htop,red⟩ := cover n (exception_large e)
  have h := survives φ hc ht hn hp htop
  exact (red _).elim (· (vanishes_mod φ hc hn hp h)) (· (vanishes_mod φ hc hn hq h))

theorem from_mod_deriv (ht : (2:K) ≠ 0) (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P, 1 ≤ d ∧ Small n d P ∧ SmallAt n d P 1 ∧ φ (P.coeff d) ≠ 0 ∧
      IsCoprime (P.map φ) (derivative (P.map φ))) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  apply from_reductions φ ht
  intro n hn
  obtain ⟨d,P,hd,hp,ha,htop,cop⟩ := cover n hn
  refine ⟨d,d-1,P,derivative P,hp,ordinary_deriv ha hp.1 hd,htop,?_⟩
  rw [← hasseDeriv_one,hasse_map,hasseDeriv_one]
  exact fun x => (cop.map (evalRingHom x)).ne_zero_or_ne_zero

theorem from_mod17 (cover : ∀ n : ℕ, 105000000 < n → ∀ x : ZMod 17, x ≠ 0 →
    ∃ d P, Small n d P ∧ (P.map mod17).eval x ≠ 0) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  obtain ⟨d,P,hp,h⟩ := cover n (exception_large e) _ (div_ne_zero h₂ h₁)
  exact h (vanishes_mod (K := ZMod 17) mod17 hc hn hp h₁)

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] {q : ℕ} {x : K} {Q : K[X]}

theorem residue_sum (hv : X^q - C (x^q) ∣ Q) (r : ℕ) :
    ∑ j ∈ Finset.range (Q.natDegree+1),
      (if (j : ZMod q) = (r : ZMod q) then Q.coeff j * x^j else 0) = 0 := by
  classical
  let f : K →+* AddMonoidAlgebra K (ZMod q) := AddMonoidAlgebra.singleZeroRingHom
  let y : AddMonoidAlgebra K (ZMod q) := AddMonoidAlgebra.single 1 x
  have he (j : ℕ) : y^j = AddMonoidAlgebra.single (j : ZMod q) (x^j) := by
    rw [show y = AddMonoidAlgebra.single (1 : ZMod q) x from rfl,
      AddMonoidAlgebra.single_pow,nsmul_eq_mul,mul_one]
  have hf (z : K) : f z = AddMonoidAlgebra.single 0 z := rfl
  have hd := map_dvd (eval₂RingHom f y) hv
  rw [map_sub,map_pow,show eval₂RingHom f y X = y from eval₂_X _ _,
    show eval₂RingHom f y (C (x^q)) = f (x^q) from eval₂_C _ _,he,ZMod.natCast_self,hf,sub_self,
    zero_dvd_iff] at hd
  change eval₂ f y Q = 0 at hd
  rw [eval₂_eq_sum_range] at hd
  have hh := congrArg (fun a : AddMonoidAlgebra K (ZMod q) => a.coeff (r : ZMod q)) hd
  simp only [he,hf,AddMonoidAlgebra.single_mul_single,zero_add,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hh
  exact hh

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem collision {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {Q : K[X]} {x : K} {s r : ℕ} (hx : x ≠ 0) (hv : (X - C x)^(p^s) ∣ Q)
    (hr : Q.coeff r ≠ 0) : ∃ j ≠ r, j ≡ r [MOD p^s] ∧ Q.coeff j ≠ 0 := by
  rw [sub_pow_char_pow (p := p),← map_pow] at hv
  have h := residue_sum hv r
  by_contra! hn
  have hmem : r ∈ Finset.range (Q.natDegree+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hr))
  rw [Finset.sum_eq_single_of_mem r hmem,if_pos rfl] at h
  · exact mul_ne_zero hr (pow_ne_zero _ hx) h
  · intro i _ hi
    split
    next e => rw [hn i hi ((ZMod.natCast_eq_natCast_iff _ _ _).mp e),zero_mul]
    next => rfl

def Isolated (P : GaussianInt[X]) (s r : ℕ) : Prop :=
  mod17 (P.coeff r) ≠ 0 ∧ ∀ j ≠ r, j ≡ r [MOD 17^s] → mod17 (P.coeff j) = 0

theorem no_isolated (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    {s r : ℕ} (hm : 17^s ≤ d+1) (hs : ∀ h < 17^s, SmallAt n d P h) :
    ¬ Isolated P s r := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  have hv := multiplicity_mod (K := ZMod 17) mod17 hc hn hd hm hs h₁
  rintro ⟨hr,hi⟩
  have hr' : (P.map mod17).coeff r ≠ 0 := by rwa [coeff_map]
  obtain ⟨j,hj,he,hne⟩ := collision (div_ne_zero h₂ h₁) hv hr'
  exact hne (by rw [coeff_map,hi j hj he])

open OMA.S_oeis_a274721

theorem from_isolated (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P s r, P.natDegree ≤ d ∧ 17^s ≤ d+1 ∧ (∀ h < 17^s, SmallAt n d P h) ∧
      Isolated P s r) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,P,s,r,hd,hm,hs,hi⟩ := cover n (exception_large e)
  exact no_isolated hc hn hd hm hs hi

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def binary {R : Type*} [CommRing R] (Q : R[X]) (d : ℕ) (u v : R[X]) :=
  ∑ i ∈ Finset.range (d+1), C (Q.coeff i) * u^i * v^(d-i)

theorem eval_binary {Q u v : ℂ[X]} (hd : Q.natDegree ≤ d) {x : ℂ} (hx : v.eval x ≠ 0) :
    (binary Q d u v).eval x = Q.eval (u.eval x / v.eval x) * v.eval x ^ d := by
  rw [binary,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,div_pow]
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le hi',pow_add]
  field_simp

theorem binary_taylor {Q : ℂ[X]} (hd : Q.natDegree ≤ d) (u v : ℂ[X])
    (hv : v ≠ 0) (a : ℂ) :
    binary Q d u v = binary (taylor a Q) d (u-C a*v) v := by
  apply mul_right_cancel₀ hv
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul]
  by_cases hx : v.eval x = 0
  · simp [hx]
  have hd' : (taylor a Q).natDegree ≤ d := by rwa [natDegree_taylor]
  rw [eval_binary hd hx,eval_binary hd' hx,taylor_eval,eval_sub,eval_mul,eval_C,sub_div,
    mul_div_cancel_right₀ _ hx,sub_add_cancel]

theorem coeff_affine {R : Type*} [CommRing R] (a b : R) (d h : ℕ) :
    ((C a + C b * X)^d).coeff h = a^(d-h) * ↑(d.choose h) * b^h := by
  rw [← coeff_X_add_C_pow,← comp_C_mul_X_coeff,pow_comp,add_comp,X_comp,C_comp,add_comm]

theorem coeff_binary_const (Q : ℂ[X]) (a b z : ℂ) (d h : ℕ) :
    (binary Q d (C z) (C a + C b * X)).coeff h =
      ∑ i ∈ Finset.range (d+1), Q.coeff i * z^i *
        (a^(d-i-h) * ↑((d-i).choose h) * b^h) := by
  rw [binary,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_pow,← C_mul,coeff_C_mul,coeff_affine]

def transformed (n d : ℕ) (c : GaussianInt) (P : GaussianInt[X]) : GaussianInt[X] :=
  binary P d (C (star c) + C (J^n) * X) (C c + C ((star J)^n) * X)

theorem map_transformed (n d : ℕ) (c : GaussianInt) (P : GaussianInt[X]) :
    (transformed n d c P).map ι =
      binary (P.map ι) d (C (ι (star c)) + C (ι J ^ n) * X)
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  simp [transformed,binary,Polynomial.map_sum]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def offset (n : ℕ) (c : GaussianInt) := ι (star c) - α^n * ι c

theorem offset_length (hc : Short n c) :
    ‖offset n c‖ * (Real.sqrt 17)^n = 2 := by
  have e : offset n c = (beta c - α^n) * ι c := by
    rw [offset,beta,sub_mul,div_mul_cancel₀]
    exact (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have h := dist_eq hc
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq,mul_comm ((Real.sqrt 17)^n)] at h
  rwa [e,norm_mul,mul_assoc]

theorem shift_nonzero (hc : Short n c) :
    C (ι c) + C (ι (star J) ^ n) * X ≠ 0 := by
  intro e
  have he := congrArg (Polynomial.eval (0 : ℂ)) e
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,eval_zero] at he
  exact ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)) he

theorem shifted_expansion (hc : Short n c) (hd : P.natDegree ≤ d) :
    (transformed n d c P).map ι =
      binary (taylor (α^n) (P.map ι)) d (C (offset n c))
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  rw [map_transformed,binary_taylor (natDegree_map_le.trans hd) _ _ (shift_nonzero hc) (α^n)]
  have e : α^n * ι (star J)^n = ι J ^ n := by
    rw [α,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ pibar_ne)]
  rw [offset,map_sub,map_mul,← e,map_mul]
  congr 1
  ring

def orderWeight (n d h : ℕ) (Q : ℂ[X]) :=
  ∑ i ∈ Finset.range (d+1), ‖Q.coeff i‖ * 2^i *
    ((5:ℝ)^n)^(d-i-h) * ((d-i).choose h : ℝ) * ((Real.sqrt 17)^n)^(2*h)

theorem scaled {L R x y u : ℝ} {i : ℕ} (hx : x * L = 2) (hy : L * y ≤ R)
    (hu : 0 ≤ u) (hy' : 0 ≤ y) (hl : 0 ≤ L) (hi : i ≤ d) :
    u * x^i * (y^(d-i-h) * ((d-i).choose h : ℝ) * L^h) * L^d ≤
    u * 2^i * R^(d-i-h) * ((d-i).choose h : ℝ) * L^(2*h) := by
  by_cases hh : h ≤ d-i
  · calc
      _ = u * (x*L)^i * (L*y)^(d-i-h) * ((d-i).choose h : ℝ) * L^(2*h) := by
        conv_lhs => arg 2; rw [show d = i+(d-i-h)+h by omega,pow_add,pow_add]
        rw [mul_pow,mul_pow,two_mul,pow_add]
        ring
      _ ≤ _ := by rw [hx]; gcongr
  · simp [Nat.choose_eq_zero_of_lt (by omega : d-i < h)]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem bound_transform (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) (h : ℕ) :
    ‖ι ((transformed n d c P).coeff h)‖ * ((Real.sqrt 17)^n)^d ≤
      orderWeight n d h (taylor (α^n) (P.map ι)) := by
  rw [← coeff_map,shifted_expansion hc hd,coeff_binary_const]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.sum_mul,orderWeight]
  apply Finset.sum_le_sum
  intro i hi
  have hy := length_bound hc hn
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq] at hy
  simp only [norm_mul,norm_pow,Complex.norm_natCast,length_star,length_eq]
  exact scaled (offset_length hc) hy (norm_nonneg _) (norm_nonneg _) (by positivity)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

def Tight (n d : ℕ) (P : GaussianInt[X]) (h : ℕ) : Prop :=
  orderWeight n d h (taylor (α^n) (P.map ι)) < ((Real.sqrt 17)^n)^d

theorem Tight.zero (hw : Tight n d P h) (hc : Short n c) (hn : 1 < n)
    (hd : P.natDegree ≤ d) : (transformed n d c P).coeff h = 0 := by
  by_contra hne
  have hl := mag_lb hne
  change 1 ≤ ‖ι _‖ at hl
  exact hw.not_ge ((le_mul_of_one_le_left (by positivity) hl).trans
    (bound_transform hc hn hd h))

theorem Tight.basic (hw : Tight n d P 0) :
    size n d P < (Real.sqrt 17 ^ n)^d := by
  simpa [Tight,size,weight,orderWeight] using hw

theorem coeff_binary_initial (Q : ℂ[X]) (a b z : ℂ) (hh : h ≤ d)
    (hv : ∀ j < h, Q.coeff j = 0) :
    (binary Q d (C z * X) (C a + C b * X)).coeff h =
      Q.coeff h * z^h * a^(d-h) := by
  rw [binary,finsetSum_coeff,Finset.sum_eq_single_of_mem h
    (Finset.mem_range.mpr (by omega : h < d+1))]
  · rw [mul_pow,mul_assoc (C (Q.coeff h)),mul_assoc,← C_pow,
      coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      coeff_zero_eq_eval_zero]
    simp [mul_assoc]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj' | hj'
    · simp [hv j hj']
    · rw [mul_pow,mul_assoc (C (Q.coeff j)),mul_assoc,← C_pow,
        coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega)]
      simp

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def slope (n : ℕ) (c : GaussianInt) := ι J^n - beta c * ι (star J)^n

theorem slope_ne (hc : Short n c) : slope n c ≠ 0 := by
  intro e
  have he : beta c = α^n := by
    rw [α,div_pow,eq_div_iff (pow_ne_zero _ pibar_ne)]
    exact (sub_eq_zero.mp e).symm
  have hf := dist_eq hc
  simp [he] at hf

theorem centered_expansion (hc : Short n c) (hd : P.natDegree ≤ d) :
    (transformed n d c P).map ι =
      binary (taylor (beta c) (P.map ι)) d (C (slope n c)*X)
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  rw [map_transformed,binary_taylor (natDegree_map_le.trans hd) _ _ (shift_nonzero hc) (beta c)]
  have e : beta c * ι c = ι (star c) := by
    rw [beta,div_mul_cancel₀]
    exact (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  congr 1
  rw [slope,map_sub,map_mul,← e,map_mul]
  ring

theorem order_zero (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (h : ℕ) (hh : h < m) :
    (taylor (beta c) (P.map ι)).coeff h = 0 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have e := congrArg ι ((hw h hh).zero hc hn hd)
    rw [map_zero,← coeff_map,centered_expansion hc hd,
      coeff_binary_initial _ _ _ _ (by omega : h ≤ d)
        (fun j hj => ih j hj (hj.trans hh))] at e
    have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
      (pow_ne_zero _ hne))).resolve_right (pow_ne_zero _ (slope_ne hc))

theorem order_dvd (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) :
    (X - C (beta c)) ^ m ∣ (P.map ι) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  exact order_zero hc hn hd hm hw

theorem order_integral (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (hh : h < m) :
    integralEval (hasseDeriv h P) (d-h) c = 0 := by
  have e := order_zero hc hn hd hm hw h hh
  rw [taylor_coeff,← hasse_map] at e
  have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have hd' := (natDegree_hasseDeriv_le P h).trans (Nat.sub_le_sub_right hd h)
  apply GaussianInt.toComplex_injective
  change ι _ = ι _
  rw [map_integralEval ι hd' hne,← beta,e,zero_mul,map_zero]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem order_dvd_mod {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (hz : φ c ≠ 0) :
    (X - C (φ (star c) / φ c)) ^ m ∣ (P.map φ) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  rw [taylor_coeff,← hasse_map]
  have hd' := (natDegree_hasseDeriv_le P i).trans (Nat.sub_le_sub_right hd i)
  have e := map_integralEval φ hd' hz
  rw [order_integral hc hn hd hm hw hi,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hz)

theorem tight_not_isolated (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    {s r : ℕ} (hm : 17^s ≤ d+1) (hs : ∀ h < 17^s, Tight n d P h) :
    ¬ Isolated P s r := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  have hv := order_dvd_mod (K := ZMod 17) mod17 hc hn hd hm hs h₁
  rintro ⟨hr,hi⟩
  have hr' : (P.map mod17).coeff r ≠ 0 := by rwa [coeff_map]
  obtain ⟨j,hj,he,hne⟩ := collision (div_ne_zero h₂ h₁) hv hr'
  exact hne (by rw [coeff_map,hi j hj he])

open OMA.S_oeis_a274721

theorem from_tight (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P s r, P.natDegree ≤ d ∧ 17^s ≤ d+1 ∧ (∀ h < 17^s, Tight n d P h) ∧
      Isolated P s r) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,P,s,r,hd,hm,hs,hi⟩ := cover n (exception_large e)
  exact tight_not_isolated hc hn hd hm hs hi

end
end OMA.A274721.Interpolation.SmallPoly


namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def order : Col K → ℕ := Sum.elim Fin.val Fin.val
def side : Col K → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem pair_inj {i j : Col K} (h : side i = side j) (ho : order i = order j) : i = j := by
  cases i <;> cases j <;> simp_all [order,side,Fin.ext_iff]

theorem order_lt (j : Col K) : order j < K := by cases j <;> exact Fin.isLt _

theorem few_high (p : ℕ) (s : Finset (Col K)) (σ : Equiv.Perm (Col K)) :
    (s.filter fun i => ¬ order (σ i) < p).card ≤ 2*(K-p) := by
  let t := (Finset.univ : Finset Bool) ×ˢ Finset.range (K-p)
  have h : (s.filter fun i => ¬ order (σ i) < p).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun i => (side (σ i), order (σ i) - p))
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      have := order_lt (σ i)
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by dsimp;omega)⟩
    · intro i hi j hj eq
      have := (Finset.mem_filter.mp hi).2
      have := (Finset.mem_filter.mp hj).2
      apply σ.injective
      apply pair_inj (congrArg Prod.fst eq)
      have e : order (σ i) - p = order (σ j) - p := congrArg Prod.snd eq
      omega
  simpa [t] using h

theorem residual_factor {M : Matrix (Col K) (Col K) GaussianInt} (p : ℕ)
    (s : Finset (Col K)) (h : ∀ i ∈ s, ∀ j, order j < p → (p:GaussianInt) ∣ M i j) :
    (p:GaussianInt)^(s.card-2*(K-p)) ∣ M.det := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let u := s.filter fun i => order (σ i) < p
  have hc : s.card-2*(K-p) ≤ u.card := by
    have := few_high p s σ
    have ha := Finset.card_filter_add_card_filter_not (s:=s) (fun i => order (σ i) < p)
    unfold u
    omega
  apply (pow_dvd_pow (p:GaussianInt) hc).trans
  rw [← Finset.prod_const]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset u Finset.univ _ (Finset.subset_univ _))
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact h i (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hi).2

def half (K e : ℕ) (b : Bool) (j : Col K) : GaussianInt :=
  if side j = b then (e.choose (order j) : GaussianInt) else 0

theorem half_sub (hp : p.Prime) (e : ℕ) (b : Bool) (j : Col K) (hj : order j < p) :
    (p:GaussianInt) ∣ half K e b j - half K (e%p) b j := by
  obtain ⟨U,h⟩ := residue_binomial hp e
  unfold half
  split
  · rw [h _ hj,add_sub_cancel_left]
    exact dvd_mul_right _ _
  · simp

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

theorem split_rows (M : Matrix (Col K) (Col K) GaussianInt)
    (u : Col K → Bool → Col K → GaussianInt)
    (z : Col K → Bool → GaussianInt)
    (he : ∀ i, M i = ∑ b, z i b • u i b) :
    M.det = ∑ s : Col K → Bool, (∏ i, z i (s i)) *
      (Matrix.of fun i => u i (s i)).det := by
  let F : (Col K → GaussianInt) [⋀^Col K]→ₗ[GaussianInt] GaussianInt := Matrix.detRowAlternating
  have e : M.det = F.toMultilinearMap (fun i => ∑ b, z i b • u i b) := by
    rw [show (fun i => ∑ b, z i b • u i b) = M from funext (fun i => (he i).symm)]
    rfl
  rw [e,MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change F (fun i => z i (s i) • u i (s i)) = _
  rw [F.map_smul_univ,smul_eq_mul]
  rfl

def block (e : Col K → ℕ) (b : Col K → Bool) : Matrix (Col K) (Col K) GaussianInt :=
  Matrix.of fun i => half K (e i) (b i)

def gain (p : ℕ) (e : Col K → ℕ) (s : Finset (Col K)) :=
  s.card - (s.image fun i => e i % p).card * 2 - 2*(K-p)

theorem block_factor (hp : p.Prime) (e : Col K → ℕ) (b : Col K → Bool)
    (s : Finset (Col K)) :
    (p:GaussianInt)^gain p e s ∣ (block e b).det := by
  let u (i : Col K) (t : Bool) := if t then half K (e i % p) (b i)
    else half K (e i) (b i) - half K (e i % p) (b i)
  rw [split_rows _ u (fun _ _ => 1) (by
    intro i
    rw [Fintype.sum_bool,one_smul,one_smul]
    simp [block,u]
    rfl)]
  apply Finset.dvd_sum
  intro t _
  apply dvd_mul_of_dvd_right
  let M := Matrix.of (fun i => u i (t i))
  by_cases hm : M.det = 0
  · rw [show (Matrix.of fun i => u i (t i)).det = 0 from hm]; exact dvd_zero _
  have hc := term_bound s (fun i => e i % p) (fun i => if t i then some (b i) else none)
    Matrix.detRowAlternating (fun i => u i (t i)) hm (half K) (by
      intro i a h
      cases ht : t i <;> simp [ht] at h
      simp [u,h])
  simp only [Fintype.card_bool,ite_eq_right_iff,reduceCtorEq,imp_false] at hc
  refine dvd_trans (pow_dvd_pow (p:GaussianInt) (Nat.sub_le_sub_right hc (2*(K-p)))) ?_
  apply residual_factor
  intro i hi j hj
  have h := (Finset.mem_filter.mp hi).2
  simp only [Matrix.of_apply,u,if_neg h,Pi.sub_apply]
  exact half_sub hp _ _ _ hj

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def scale (c : GaussianInt) (r : Rows Q) (v : Bool) : GaussianInt :=
  if v then numerator c r else 1

theorem split_integral (c : GaussianInt) (f : Col K ↪ Rows Q) :
    ((integral Q K c).submatrix f id).det =
      ∑ b : Col K → Bool, (∏ i, scale c (f i) (b i)) * (block (E ∘ f) b).det := by
  apply split_rows _ (fun i => half K (E (f i))) (fun i => scale c (f i))
  intro i
  rw [Fintype.sum_bool]
  funext j
  cases j <;> simp [integral,half,side,order,scale]

theorem scalar_factor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) (b : Col K → Bool)
    (hne : (block (E ∘ f) b).det ≠ 0) :
    common Q K c ∣ ∏ i, scale c (f i) (b i) := by
  rw [Matrix.det_apply'] at hne
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr (i : Fin K) : b (σ (Sum.inr i)) = true := by
    have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2 (Sum.inr i) (Finset.mem_univ _)
    cases e : b (σ (Sum.inr i))
    · simp [block,half,side,e] at h
    · rfl
  rw [← Equiv.prod_comp σ (fun i => scale c (f i) (b i)),Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Rows Q := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  simp only [scale,hr,if_true]
  exact numerator_prod hq hk c g

theorem joint_factor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) (t : Finset ℕ) (w : ℕ → ℕ)
    (ht : ∀ p ∈ t, p.Prime)
    (hs : ∀ p ∈ t, ∃ s, w p ≤ gain p (E ∘ f) s) :
    common Q K c * (↑(∏ p ∈ t, p^(w p)) : GaussianInt) ∣
      ((integral Q K c).submatrix f id).det := by
  rw [split_integral]
  apply Finset.dvd_sum
  intro b _
  by_cases e : (block (E ∘ f) b).det = 0
  · rw [e,mul_zero]; exact dvd_zero _
  apply mul_dvd_mul (scalar_factor hq hk c f b e)
  simp only [Nat.cast_prod,Nat.cast_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq' h
    exact (cop (ht p hp) (ht q hq') h).pow
  · intro p hp
    obtain ⟨s,h⟩ := hs p hp
    exact (pow_dvd_pow _ h).trans (block_factor (ht p hp) _ _ _)

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def live (i : ℕ) : Bool := decide (i ≤ 3 ∨ (88 ≤ i ∧ i < 92) ∨
  (7 ≤ i ∧ i ≤ 84 ∧ (i%8 ≤ 4 ∨ i%8 = 7)) ∨ (38 ≤ i ∧ i ≤ 53))

set_option maxHeartbeats 4000000 in
theorem table_live : ∀ i : Fin 92, live i.val → ∃ u : Cell, index u = i.val := by
  decide +kernel

theorem obtain_cell {i : ℕ} (h : live i) : ∃ u : Cell, index u = i := by
  have hi : i < 92 := by simp only [live,decide_eq_true_eq] at h; omega
  exact table_live ⟨i,hi⟩ h

def three (a u w b : ℕ) := live b && live (b+a+u) && live (b+2*a+w)
def count (a u w : ℕ) := Bands.sumN (fun b => if three a u w b then 1 else 0) 30

set_option maxHeartbeats 3000000 in
theorem table_count : ∀ i : Fin 11, ∀ j : Fin 2, ∀ k : Fin 3,
    j.val ≤ k.val → k.val ≤ j.val+1 → (i.val = 10 → k.val ≤ 1) →
    4 ≤ count (i.val+31) j.val k.val ∧
    76 ≤ count (i.val+31) j.val k.val + 2*(i.val+31) + k.val := by
  decide +kernel

theorem min_count {a u w : ℕ} (ha : 31 ≤ a) (ha' : a ≤ 41)
    (hu : u ≤ 1) (hw : u ≤ w) (hw' : w ≤ u+1) (he : a = 41 → w ≤ 1) :
    4 ≤ count a u w ∧ 76 ≤ count a u w + 2*a + w := by
  have h := table_count ⟨a-31,by omega⟩ ⟨u,by omega⟩ ⟨w,by omega⟩
  dsimp at h
  rw [Nat.sub_add_cancel ha] at h
  exact h hw hw' (by intro e;apply he;omega)

def bases (a u w : ℕ) : Finset ℕ := (Finset.range 30).filter fun b => three a u w b

theorem bases_card (a u w : ℕ) : (bases a u w).card = count a u w := by
  rw [bases,Finset.card_filter,count,← Bands.sumN_sum,Fin.sum_univ_eq_sum_range (fun b => if three a u w b then 1 else 0)]

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

theorem sum_div (hq : 0 < Q) (m : ℕ) :
    ∑ v ∈ Finset.range Q, (m+v)/Q = m := by
  induction m with
  | zero =>
    exact Finset.sum_eq_zero fun v hv => by
      rw [zero_add,Nat.div_eq_of_lt (Finset.mem_range.mp hv)]
  | succ m ih =>
    have h := Finset.sum_range_succ' (fun v => (m+v)/Q) Q
    rw [Finset.sum_range_succ,ih,Nat.add_div_right _ hq] at h
    rw [add_zero] at h
    refine Eq.trans (b:=∑ v ∈ Finset.range Q, (m+(v+1))/Q) ?_ (by omega)
    exact Finset.sum_congr rfl fun v _ => by rw [show m+1+v = m+(v+1) by omega]

def choices (Q p v : ℕ) := bases (p/Q) ((p+v)/Q-p/Q) ((2*p+v)/Q-2*(p/Q))

theorem choice_eq {v b : ℕ} (_hv : v < Q) : b ∈ choices Q p v ↔ b < 30 ∧
    live b ∧ live (b+(p+v)/Q) ∧ live (b+(2*p+v)/Q) := by
  have hu : p/Q ≤ (p+v)/Q := Nat.div_le_div_right (by omega)
  have hw : 2*(p/Q) ≤ (2*p+v)/Q :=
    (show 2*(p/Q) ≤ (p+p)/Q by rw [two_mul];exact Nat.div_add_div_le_add_div).trans
      (Nat.div_le_div_right (by omega))
  simp only [choices,bases,Finset.mem_filter,Finset.mem_range,three,Bool.and_eq_true,
    and_assoc,add_assoc b,Nat.add_sub_of_le hu,Nat.add_sub_of_le hw]

theorem count_choices (hq : 0 < Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q)
    {v : ℕ} (hv : v < Q) :
    4 ≤ (choices Q p v).card ∧ 76 ≤ (choices Q p v).card + (2*p+v)/Q := by
  have ha : 31 ≤ p/Q := (Nat.le_div_iff_mul_le hq).mpr hp
  have ha' : p/Q < 42 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have he : (2*p+v)/Q < 84 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have h0 := Nat.add_div (a:=p) (b:=v) hq
  rw [Nat.div_eq_of_lt hv] at h0
  have h1 := Nat.add_div (a:=p) (b:=p+v) hq
  rw [show p+(p+v)=2*p+v by omega] at h1
  rw [choices,bases_card]
  split at h0 <;> split at h1 <;>
    have := min_count (u:=(p+v)/Q-p/Q) (w:=(2*p+v)/Q-2*(p/Q)) ha (by omega)
      (by omega) (by omega) (by omega) (by omega) <;> omega

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def firsts (Q p : ℕ) : Finset ℕ :=
  ((Finset.range Q).sigma (choices Q p)).image fun vb => vb.1 + Q*vb.2

theorem firsts_card (Q p : ℕ) : (firsts Q p).card =
    ∑ v ∈ Finset.range Q, (choices Q p v).card := by
  rw [firsts,Finset.card_image_of_injOn,Finset.card_sigma]
  rintro ⟨v,b⟩ hv ⟨x,y⟩ hx e
  have h1 := Finset.mem_range.mp (Finset.mem_sigma.mp hv).1
  have h2 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  change v + Q*b = x + Q*y at e
  have eq := congrArg (fun i => i%Q) e
  change (v+Q*b)%Q = (x+Q*y)%Q at eq
  change v < Q at h1
  change x < Q at h2
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2] at eq
  subst x
  have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (Nat.add_left_cancel e)
  subst y
  rfl

theorem firsts_many (hq : 0 < Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q) :
    4*Q + 2*(36*Q-p) ≤ (firsts Q p).card := by
  rw [firsts_card]
  have h1 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => 4)
    (g:=fun v => (choices Q p v).card) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).1
  have h2 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => 76)
    (g:=fun v => (choices Q p v).card + (2*p+v)/Q) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).2
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h1 h2
  rw [Finset.sum_add_distrib,sum_div hq] at h2
  omega

theorem cell_in (hq : 0 < Q) (b v : ℕ) (h : live (b+v/Q)) :
    ∃ r : Rows Q, E r = v + Q*b := by
  obtain ⟨u,hu⟩ := obtain_cell h
  refine ⟨(u,⟨v%Q,Nat.mod_lt _ hq⟩),?_⟩
  change index u * Q + v%Q = _
  rw [hu,Nat.add_mul,Nat.mul_comm b,Nat.mul_comm (v/Q)]
  have := Nat.mod_add_div v Q
  omega

theorem firsts_mem (hq : 0 < Q) (hp : 31*Q ≤ p) {x : ℕ} (hx : x ∈ firsts Q p) :
    x < p ∧ (∃ r : Rows Q, E r = x) ∧ (∃ r : Rows Q, E r = x+p) ∧
      (∃ r : Rows Q, E r = x+2*p) := by
  obtain ⟨⟨v,b⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hv,hb⟩ := Finset.mem_sigma.mp h
  have hv' := Finset.mem_range.mp hv
  obtain ⟨hl,h₀,h₁,h₂⟩ := (choice_eq hv').mp hb
  change b < 30 at hl
  change v < Q at hv'
  dsimp
  refine ⟨?_,cell_in hq b v (by rwa [Nat.div_eq_of_lt hv',add_zero]),?_,?_⟩
  · have := Nat.mul_le_mul_left Q (show b ≤ 29 by omega)
    omega
  · rw [show v+Q*b+p = (p+v)+Q*b by omega]
    exact cell_in hq b _ h₁
  · rw [show v+Q*b+2*p = (2*p+v)+Q*b by omega]
    exact cell_in hq b _ h₂

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}


def active (Q p : ℕ) := (Finset.univ : Finset (Rows Q)).filter
  fun r => E r % p ∈ firsts Q p

theorem mem_active {r : Rows Q} : r ∈ active Q p ↔ E r % p ∈ firsts Q p := by
  rw [active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem many_active (hq : 0 < Q) (hp : 31*Q ≤ p) :
    (firsts Q p).card * 3 ≤ (active Q p).card := by
  let t := firsts Q p ×ˢ Finset.range 3
  let add (y : ℕ × ℕ) := y.1+p*y.2
  have hcard : (t.image add).card = (firsts Q p).card * 3 := by
    rw [Finset.card_image_of_injOn]
    · simp [t]
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
    have hx' : x < p := (firsts_mem hq hp (Finset.mem_product.mp hx).1).1
    have hy' : y < p := (firsts_mem hq hp (Finset.mem_product.mp hy).1).1
    change x+p*i = y+p*j at h
    have e : (x+p*i)%p = (y+p*j)%p := congrArg (fun z => z%p) h
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx',
      Nat.mod_eq_of_lt hy'] at e
    subst y
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel h)
    exact Prod.ext rfl this
  rw [← hcard]
  apply Finset.card_le_card_of_surjOn E
  intro x hx
  obtain ⟨⟨y,j⟩,h,rfl⟩ := Finset.mem_image.mp hx
  have hy : y ∈ firsts Q p := (Finset.mem_product.mp h).1
  have hj : j < 3 := Finset.mem_range.mp (Finset.mem_product.mp h).2
  obtain ⟨hlt,h₀,h₁,h₂⟩ := firsts_mem hq hp hy
  have hr : ∃ r : Rows Q, E r = y+p*j := by
    interval_cases j
    · simpa using h₀
    · simpa using h₁
    · simpa [Nat.mul_comm p 2] using h₂
  obtain ⟨r,he⟩ := hr
  refine ⟨r,(mem_active (r:=r) (p:=p)).mpr ?_,he⟩
  rwa [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem band_gain (hq : 0 < Q) (hk : K+72=36*Q) (hp : 31*Q ≤ p) (hp' : 2*p ≤ 83*Q)
    (f : Col K ↪ Rows Q) : ∃ s, 4*Q-144 ≤ gain p (E ∘ f) s := by
  let s := (Finset.univ : Finset (Col K)).filter fun i => f i ∈ active Q p
  refine ⟨s,?_⟩
  have hi : (s.image fun i => (E ∘ f) i % p).card ≤ (firsts Q p).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ha
    have h0 : f i ∈ active Q p := (Finset.mem_filter.mp h).2
    exact (mem_active (r:=f i) (p:=p)).mp h0
  have hc : (Finset.univ.filter fun i => f i ∉ active Q p).card ≤
      (Finset.univ.filter fun r => r ∉ active Q p).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      simp only [Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq] at hi ⊢
      exact hi
    · exact f.injective.injOn
  have h1 := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => f i ∈ active Q p)
  have h2 := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun r => r ∈ active Q p)
  rw [Finset.card_univ,card_col] at h1
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,rows_card] at h2
  have h3 := many_active hq hp
  have h4 := firsts_many hq hp hp'
  unfold gain
  change s.card + _ = _ at h1
  omega

end
end OMA.A274721.Gap

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

def L (n : ℕ) := log (n.factorial : ℝ)
def T (n : ℕ) := L n + L (n/30) - L (n/2) - L (n/3) - L (n/5)

theorem log_fact (hm : m ≤ n) :
    L m = ∑ i ∈ Finset.Ioc 0 n, (↑(m/i) : ℝ) * Λ i := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    have e : (Finset.Ioc 0 n).filter (fun i => i ∣ m+1) = (m+1).divisors := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.mem_divisors]
      constructor
      · intro h;exact ⟨h.2,by omega⟩
      · rintro ⟨h,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega),
          (Nat.le_of_dvd (by omega) h).trans hm⟩,h⟩
    have h : L (m+1) = L m + log (↑(m+1) : ℝ) := by
      rw [L,L,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
        (by positivity),add_comm]
    rw [h,ih (by omega),← ArithmeticFunction.vonMangoldt_sum,← e,Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.succ_div]
    split <;> simp [add_mul]

def step (x : ℕ) : ℝ :=
  x + (↑(x/30):ℝ) - ↑(x/2) - ↑(x/3) - ↑(x/5)

theorem flip_div (n i d : ℕ) : n/d/i = n/i/d := by
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm d]

theorem sum_T (n : ℕ) : T n =
    ∑ i ∈ Finset.Ioc 0 n, step (n/i) * Λ i := by
  unfold T
  rw [log_fact (le_refl n),log_fact (Nat.div_le_self n 30),log_fact (Nat.div_le_self n 2),
    log_fact (Nat.div_le_self n 3),log_fact (Nat.div_le_self n 5),← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [step,flip_div n i 30,flip_div n i 2,flip_div n i 3,flip_div n i 5]
  ring

theorem step_bound (x : ℕ) : 0 ≤ step x ∧ step x ≤ 1 ∧ (1 ≤ x → x < 6 → step x = 1) := by
  have u : x/2+x/3+x/5 ≤ x+x/30 := by omega
  have v : x+x/30 ≤ x/2+x/3+x/5+1 := by omega
  have u' : (↑(x/2):ℝ)+↑(x/3)+↑(x/5) ≤ x+↑(x/30) := by exact_mod_cast u
  have v' : (x:ℝ)+↑(x/30) ≤ ↑(x/2)+↑(x/3)+↑(x/5)+1 := by exact_mod_cast v
  refine ⟨by unfold step;linarith,by unfold step;linarith,?_⟩
  intro h1 h2
  interval_cases x <;> norm_num [step]

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem psi_step (n : ℕ) : T n ≤ ψ n ∧ ψ n ≤ T n + ψ (↑(n/6) : ℝ) := by
  rw [sum_T,Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast,Nat.floor_natCast]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left
      ArithmeticFunction.vonMangoldt_nonneg (step_bound _).2.1
  · have e : Finset.Ioc 0 (n/6) = (Finset.Ioc 0 n).filter (fun i => i ≤ n/6) := by
      ext i
      simp only [Finset.mem_Ioc,Finset.mem_filter];omega
    rw [e,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
    split
    · exact le_add_of_nonneg_left (mul_nonneg (step_bound _).1
        ArithmeticFunction.vonMangoldt_nonneg)
    next h =>
      have hx : 1 ≤ n/i := (Nat.le_div_iff_mul_le h1).mpr (by omega)
      have hy : n/i < 6 := (Nat.div_lt_iff_lt_mul h1).mpr (by omega)
      rw [(step_bound _).2.2 hx hy,one_mul,add_zero]

def primitive (x : ℝ) := x*log x-x

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    primitive y - primitive x ≤ (y-x)*log y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  unfold primitive
  linarith

theorem L_bound {m : ℕ} (h : 1 ≤ m) :
    primitive m ≤ L m ∧ L m ≤ primitive ((m:ℝ)+1)+1 := by
  induction m, h using Nat.le_induction with
  | base =>
    norm_num [primitive,L]
    linarith [Real.log_two_gt_d9]
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := by positivity
    have e : L (m+1) = L m + log ((m:ℝ)+1) := by
      rw [L,L,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),
        Nat.cast_add,Nat.cast_one,add_comm]
    rw [e,Nat.cast_add,Nat.cast_one]
    have h₁ := tangent hp (show 0 < (m:ℝ)+1 by positivity)
    have h₂ := tangent (show 0 < (m:ℝ)+1+1 by positivity) (by positivity : 0 < (m:ℝ)+1)
    constructor <;> linarith

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem L_approx {d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    |L (n/d) - primitive ((n:ℝ)/d)| ≤ log ((n:ℝ)+1)+1 := by
  let m := n/d
  let x := (n:ℝ)/d
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hn)
  have hmx : (m:ℝ) ≤ x := Nat.cast_div_le
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ x := hm'.trans hmx
  have hxy : x ≤ (m:ℝ)+1 := by
    have h : n < (m+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
    exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by exact_mod_cast h.le)
  have hmy : (m:ℝ)+1 ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n d) 1
  obtain ⟨l,u⟩ := L_bound hm
  have h₁ := (tangent (show 0 < (m:ℝ) by positivity) (show 0 < x by linarith)).trans
    (mul_le_mul (show x-m ≤ 1 by linarith) (log_le_log (by linarith) (hxy.trans hmy))
      (log_nonneg hx) (by norm_num))
  have h₂ := (tangent (show 0 < x by linarith) (show 0 < (m:ℝ)+1 by positivity)).trans
    (mul_le_mul (show (m:ℝ)+1-x ≤ 1 by linarith) (log_le_log (by positivity) hmy)
      (log_nonneg (by linarith)) (by norm_num))
  change |L m - primitive x| ≤ _
  rw [abs_le]
  constructor <;> linarith

def constant := (14*log 2 + 9*log 3 + 5*log 5)/30

theorem rate : 921/1000 ≤ constant ∧ constant ≤ 922/1000 := by
  have l : (2:ℝ)^1156 ≤ (2^14 * 3^9 * 5^5)^29 := by
    exact_mod_cast (by decide +kernel : (2:ℕ)^1156 ≤ (2^14 * 3^9 * 5^5)^29)
  have u : (2^14 * 3^9 * 5^5:ℝ)^29 ≤ 2^1157 := by
    exact_mod_cast (by decide +kernel : (2^14 * 3^9 * 5^5:ℕ)^29 ≤ 2^1157)
  have a := log_le_log (by positivity) l
  have b := log_le_log (by positivity) u
  rw [log_pow,log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at a b
  push_cast at a b
  unfold constant
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem log_linear {x : ℝ} (h : 0 < x) : log x ≤ x / 10000 + 10 := by
  have hb := log_le_log (by norm_num) (by norm_num : (10000:ℝ) ≤ 2^14)
  rw [log_pow] at hb
  push_cast at hb
  have ht := log_le_sub_one_of_pos (show 0 < x / 10000 by positivity)
  rw [log_div h.ne' (by norm_num)] at ht
  linarith [Real.log_two_lt_d9]

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem main_term {x : ℝ} (hx : 0 < x) :
    primitive x + primitive (x/30) - primitive (x/2) - primitive (x/3) -
      primitive (x/5) = x*constant := by
  unfold primitive constant
  rw [log_div hx.ne' (by norm_num),log_div hx.ne' (by norm_num),
    log_div hx.ne' (by norm_num),log_div hx.ne' (by norm_num),
    show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  ring

theorem T_bound (hn : 30 ≤ n) :
    920/1000*n - 500 ≤ T n ∧ T n ≤ 923/1000*n + 500 := by
  have h (d : ℕ) (hd : 0 < d) (hd' : d ≤ 30) := abs_le.mp
    (L_approx hd (hd'.trans hn))
  have a := h 1 (by decide) (by decide)
  simp only [Nat.div_one,Nat.cast_one,div_one] at a
  have b := h 30 (by decide) (by decide)
  have c := h 2 (by decide) (by decide)
  have d := h 3 (by decide) (by decide)
  have e := h 5 (by decide) (by decide)
  push_cast at b c d e
  have hn' : (0:ℝ) < n := by positivity
  have ma := main_term hn'
  have u := log_linear (show 0 < (n:ℝ)+1 by positivity)
  have l := mul_le_mul_of_nonneg_left rate.1 hn'.le
  have r := mul_le_mul_of_nonneg_left rate.2 hn'.le
  unfold T
  constructor <;> linarith

theorem psi_lower (hn : 30 ≤ n) :
    920/1000*n - 500 ≤ ψ n := (T_bound hn).1.trans (psi_step n).1

theorem psi_upper (n : ℕ) : ψ n ≤ 111/100*n + 1000*log ((n:ℝ)+1) + 1000 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 30 ≤ n
    · have hu := ih (n/6) (by omega)
      have hd : (↑(n/6):ℝ) ≤ n/6 := by simpa using (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=6))
      have : (0:ℝ) ≤ n := by positivity
      have ht : (2:ℝ)*(↑(n/6)+1) ≤ n+1 := by
        have h' : (30:ℝ) ≤ n := by exact_mod_cast h
        linarith
      have he := log_le_log (by positivity) ht
      rw [log_mul (by positivity) (by positivity)] at he
      linarith [(T_bound h).2,(psi_step n).2,Real.log_two_gt_d9]
    · have hn : (n:ℝ) < 30 := by exact_mod_cast Nat.lt_of_not_ge h
      have hl : log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
        push_cast
        linarith [Real.log_two_lt_d9]
      have hu := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
      have hlog := log_nonneg (show 1 ≤ (n:ℝ)+1 from le_add_of_nonneg_left (by positivity))
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem big_log {x : ℝ} (hx : 32000000 ≤ x) : 2 * √x * log x ≤ x/100 := by
  have hp : 0 < x := by linarith
  have hl : 5000 ≤ √x := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hg : log x ≤ 2*(√x / 10000 + 10) := by
    have h := log_linear (show 0 < √x by positivity)
    rw [Real.log_sqrt hp.le] at h
    linarith
  apply (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*√x by positivity)).trans
  nlinarith [Real.sq_sqrt hp.le]

theorem theta_lower (h : 32000000 ≤ n) :
    91/100*n-500 ≤ θ n := by
  have h' : (32000000:ℝ) ≤ n := by exact_mod_cast h
  linarith [psi_lower (show 30 ≤ n by omega),
    Chebyshev.psi_sub_theta_le (by linarith : (1:ℝ) ≤ n),big_log h']

theorem log_million {x : ℝ} (hx : 0 < x) : log x ≤ x / 1000000 + 14 := by
  have hb := log_le_log (by norm_num) (by norm_num : (1000000:ℝ) ≤ 2^20)
  rw [log_pow] at hb
  push_cast at hb
  have ht := log_le_sub_one_of_pos (show 0 < x / 1000000 by positivity)
  rw [log_div hx.ne' (by norm_num)] at ht
  linarith [Real.log_two_lt_d9]

theorem theta_upper (n : ℕ) : θ n ≤ 1111/1000*n + 15001 := by
  have hu := theta_le_psi (n:ℝ)
  linarith [psi_upper n,log_million (show 0 < (n:ℝ)+1 by positivity)]

theorem theta_gap (hq : 800000 ≤ Q) :
    3*(Q:ℝ) ≤ θ (↑(41*Q+Q/2) : ℝ) - θ (↑(31*Q) : ℝ) := by
  have hb := theta_lower (n:=41*Q+Q/2) (by omega)
  have ha := theta_upper (31*Q)
  have h : (800000:ℝ) ≤ Q := by exact_mod_cast hq
  have hf : (Q:ℝ) ≤ 2 * ↑(Q/2)+1 := by exact_mod_cast (show Q ≤ 2*(Q/2)+1 by omega)
  push_cast at ha hb ⊢
  linarith


end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

def band (Q : ℕ) := (Finset.Ioc (31*Q) (41*Q+Q/2)).filter Nat.Prime
def extra (Q : ℕ) : ℕ := ∏ p ∈ band Q, p^(4*Q-144)

theorem beam (p : ℕ) (hp : p ∈ band Q) :
    p.Prime ∧ 31*Q ≤ p ∧ 2*p ≤ 83*Q := by
  obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
  have := Finset.mem_Ioc.mp h
  exact ⟨hp,by omega,by omega⟩

theorem extra_pos (Q : ℕ) : 0 < extra Q :=
  Finset.prod_pos fun p hp => pow_pos (beam p hp).1.pos _

theorem band_log (Q : ℕ) :
    ∑ p ∈ band Q, log (p:ℝ) = θ (↑(41*Q+Q/2) : ℝ) - θ (↑(31*Q) : ℝ) := by
  rw [eq_sub_iff_add_eq,add_comm,band,theta,theta,Nat.floor_natCast,Nat.floor_natCast,
    Finset.sum_filter,Finset.sum_filter,Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (by omega) (by omega)

theorem extra_bound (hq : 800000 ≤ Q) : (2:ℝ)^(17*(Q*Q)) ≤ (extra Q : ℝ) := by
  have e := extra_pos Q
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,extra,Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,log_pow,← Finset.mul_sum,band_log]
    have h := mul_le_mul_of_nonneg_left (theta_gap hq) (Nat.cast_nonneg (α:=ℝ) (4*Q-144))
    refine le_trans ?_ h
    rw [Nat.cast_sub (by omega : 144 ≤ 4*Q)]
    push_cast
    have h' : (800000:ℝ) ≤ Q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (sq_nonneg (Q:ℝ))]
  · intro p hp
    have := (beam p hp).1.pos
    positivity

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}
open OMA.A274721.Bands
theorem lower_extra {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : n = 128*Q) :
    ∃ f : Col K ↪ Rows Q, 2^(17*(Q*Q)) ≤ (17^(pay Q) * mag c ^ (232*Q-K)) *
      ‖((grid n Q K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc ⟨by omega,hk⟩ hn)
  obtain ⟨x,hx⟩ := joint_factor hq hk c f (Primes.band Q) (fun _ => 4*Q-144)
    (fun p hp => (Primes.beam p hp).1) (fun p hp =>
      band_gain (by omega) hk (Primes.beam p hp).2.1 (Primes.beam p hp).2.2 f)
  change _ = common Q K c * (Primes.extra Q : GaussianInt) * x at hx
  rw [mul_assoc] at hx
  have hz : (2:ℝ)^(17*(Q*Q)) ≤ mag (Primes.extra Q : GaussianInt) := by
    unfold mag
    rw [map_natCast,Complex.norm_natCast]
    exact Primes.extra_bound hq
  have hnz : x ≠ 0 := by rintro rfl; rw [mul_zero,mul_zero] at hx; contradiction
  have pos : 0 < mag (common Q K c) :=
    lt_of_lt_of_le zero_lt_one (mag_lb (by intro e; rw [e,zero_mul] at hx; contradiction))
  refine ⟨f,?_⟩
  apply le_of_mul_le_mul_left _ pos
  apply le_trans (b:=mag (((integral Q K c).submatrix f id).det))
  · rw [hx,mag_mul,mag_mul]
    exact mul_le_mul_of_nonneg_left (hz.trans (le_mul_of_one_le_right (by unfold mag; positivity) (mag_lb hnz))) pos.le
  have u : ι.mapMatrix ((integral Q K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol Q c j * ((grid n Q K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hn _ _
  apply le_of_eq
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  have hx : 64*Q*K = shared Q K + pay Q := by
    rw [shared,Nat.sub_add_cancel]
    unfold pay
    have u := congrArg (fun i => i*Q) hk
    have v := Nat.mul_le_mul_right Q hq
    nlinarith
  rw [den_abs,common_abs,← mul_assoc,mul_pow,← pow_mul (17:ℝ),← pow_mul (mag c),
    hx,pow_add,show 12*K = ((6*K-116*Q)+(7*K-116*Q))+(232*Q-K) by omega,
    pow_add (mag c)]
  ring


end
end OMA.A274721.Gap

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Near in
theorem angle : ‖(1-Rotation.A₀)/2‖ ≤ 73322/10000000 := by
  let z := (-I)*J^16 - star J^16
  have h : (10000000:ℤ)^2 * z.norm ≤ (2*73322)^2 * 17^16 := by decide +kernel
  have h' : (10000000:ℝ)^2*(z.norm:ℝ) ≤ (2*73322)^2 * 17^16 := by exact_mod_cast h
  have e : z.norm = ‖Rotation.A₀-1‖^2 * (17:ℝ)^16 := by
    have e' : ι z = (Rotation.A₀-1) * ι (star J)^16 := by
      rw [show z = _ from rfl,map_sub,map_mul,map_neg,map_I,map_pow,map_pow,Rotation.A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 16,
      pow_mul,norm_pi]
  rw [e,← mul_assoc] at h'
  rw [norm_div,Complex.norm_ofNat,norm_sub_rev]
  apply le_of_sq_le_sq _ (by positivity)
  linarith

def τ : ℝ := 281/250

theorem τ_pos : 0 < τ := by norm_num [τ]
theorem τ_ge : 1 ≤ τ := by norm_num [τ]
theorem ratio_ge : 1 ≤ 91/τ := by norm_num [τ]
theorem τ_ne : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ_pos.ne'

theorem shear {a b : ℂ} (hu : ‖a‖^2+‖b‖^2 = 1) (hb : ‖b‖ ≤ 73322/10000000) :
    ‖a/(τ:ℂ)‖^2 + ‖b/91‖^2 < 1 ∧
    ‖91*b‖^2 + ‖(τ:ℂ)*a‖^2 + (‖a/(τ:ℂ)‖^2 + ‖b/91‖^2) ≤ 5/2 := by
  have h : ‖b‖^2 ≤ (73322/10000000:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simp only [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    τ]
  constructor <;> nlinarith [sq_nonneg ‖b‖]

theorem scaling (N i h : ℕ) (hi : i ≤ N) (a b : ℂ) :
    ((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N * (T N i a b).coeff h =
    (Rotation.block N i (91*b) (a/(τ:ℂ)) ((τ:ℂ)*a) (b/91)).coeff h *
      (91*(τ:ℂ))^h := by
  let g := Rotation.block N i (91*b) (a/(τ:ℂ)) ((τ:ℂ)*a) (b/91)
  have t : C (((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N) * T N i a b =
      g.comp (C (91*(τ:ℂ)) * X) := by
    have hs : ((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N = 91^i * (τ:ℂ)^(N-i) := by
      rw [div_pow]
      conv_lhs => arg 2; rw [← Nat.add_sub_of_le hi,pow_add]
      have := τ_ne
      field_simp
    rw [hs]
    simp only [g,Rotation.block,T,mul_comp,pow_comp,lin,add_comp,mul_comp,C_comp,X_comp]
    have h1 : C (a/(τ:ℂ)) * (C (91*(τ:ℂ)) * X) = C ((91:ℂ)*a) * X := by
      rw [← mul_assoc,← map_mul]
      have := τ_ne
      congr 2
      field_simp
    have h2 : C (b/91) * (C (91*(τ:ℂ)) * X) = C ((τ:ℂ)*b) * X := by
      rw [← mul_assoc,← map_mul]
      congr 2
      ring
    rw [h1,h2]
    simp only [map_mul,map_pow]
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow]
    congr 2 <;> ring
  have e := congrArg (fun p : ℂ[X] => p.coeff h) t
  rw [coeff_C_mul] at e
  exact e.trans (comp_coeff _ _ _)

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
structure Factors (N d : ℕ) where
  U : Fin (N+1) → Fin (N+1) → ℂ
  V : Fin (N+1) → ℕ → ℂ
  ub : ∀ i j, W N i.val * ‖U i j‖ ≤ W N j.val * cap N d j.val / ((91/τ)^i.val*τ^N)
  vb : ∀ j h, h ≤ N → W N j.val * ‖V j h‖ ≤ W N h * (91*τ)^h
  identity : ∀ (i : Fin (N+1)) h, (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h

theorem exists_factors (hd : 2*d ≤ N) : Nonempty (Factors N d) := by
  let a := (1+A₀)/2
  let b := (1-A₀)/2
  have ua : ‖a‖^2+‖b‖^2=1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,← cn,← cn,Complex.ofReal_one]
    have x : conj A₀ * A₀ = 1 := by rw [cn,unit_a,one_pow,Complex.ofReal_one]
    simp [a,b,div_eq_mul_inv,map_ofNat]
    linear_combination x / 2
  have e : ‖91*b*(b/91)-(a/(τ:ℂ))*((τ:ℂ)*a)‖ = 1 := by
    rw [show 91*b*(b/91)-(a/(τ:ℂ))*((τ:ℂ)*a) = -A₀ by
      have := τ_ne
      unfold a b
      field_simp
      ring,norm_neg,unit_a]
  obtain ⟨y,t⟩ := shear ua angle
  obtain ⟨L,u,w,hL,hu,hf⟩ := svd _ _ _ _ e y t
  have tp := τ_pos
  let X (i : Fin (N+1)) := Rotation.block N i.val
    (91*b*u+(a/(τ:ℂ))*w) (-(91*b)*conj w+(a/(τ:ℂ))*conj u)
    ((τ:ℂ)*a*u+b/91*w) (-((τ:ℂ)*a)*conj w+b/91*conj u)
  let Y (j : Fin (N+1)) := Rotation.block N j.val (-w) u (conj u) (conj w)
  refine ⟨⟨fun i j => (X i).coeff j.val / (((91:ℂ)/(τ:ℂ))^i.val*(τ:ℂ)^N),fun j h => (Y j).coeff h * (91*(τ:ℂ))^h,
    ?_,?_,?_⟩⟩
  · intro i j
    rw [norm_div,norm_mul,norm_pow,norm_pow,norm_div,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos τ_pos,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (frame_up hf hL (by omega) (by omega) hd) (by positivity)
  · intro j h hh
    have hf' : Frame (-w) u (conj u) (conj w) 1 1 := by
      simp only [Frame,map_neg,starRingEnd_self_apply]
      refine ⟨?_,?_,?_⟩
      · linear_combination hu
      · linear_combination hu
      · ring
    have g := frame_bound (l:=1) (r:=1) (by simpa using hf') (show j.val ≤ N by omega) hh
    simp only [one_pow,mul_one] at g
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos τ_pos,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq g (wp hh).le) (by positivity)
  · intro i h
    change (T N i.val a b).coeff h = _
    have tn := τ_ne
    have rn := div_ne_zero (by norm_num : (91:ℂ) ≠ 0) tn
    apply mul_left_cancel₀ (show ((91:ℂ)/(τ:ℂ))^i.val * (τ:ℂ)^N ≠ 0 from
      mul_ne_zero (pow_ne_zero _ rn) (pow_ne_zero _ tn))
    rw [scaling _ _ _ (by omega),product_formula hu _ _ _ _ (by omega),Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (X i).coeff j.val * (Y j).coeff h * (91*(τ:ℂ))^h = _
    field_simp

theorem action {E : ℕ} (g : Factors N d) (he : E ≤ N) (h : ℕ) :
    A₀^E * (Rotation.P N E).coeff h =
      ∑ j, (∑ i : Fin (N+1), (Rotation.P N E).coeff i.val * g.U i j) * g.V j h := by
  rw [transfer he _ _ a_bounds.2.1,
    ← Fin.sum_univ_eq_sum_range (fun i => (Rotation.P N E).coeff i *
      (T N i ((1+A₀)/2) ((1-A₀)/2)).coeff h)]
  simp only [g.identity,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def mix (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (r : Col K) (h : Fin K) : Option (Index N) → ℂ
  | none => err r * left N E r h
  | some j => (∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j) * g.V j h.val

def first (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :=
  two (left N E) (fun r h => mix g E err r h (s h))

theorem step1 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (hE : ∀ r, E r ≤ N) :
    (m1 N E (fun r => A₀^E r + err r)).det =
      ∑ s : Pick K N, (first g E err s).det := by
  exact expand (left N E) (fun r h => (A₀^E r + err r)*left N E r h) (mix g E err) (by
    intro r h
    rw [Fintype.sum_option,add_mul,add_comm]
    simp only [mix,left,action g (hE r)])

theorem unique_j {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ} {s : Pick K N}
    (ne : (first g E err s).det ≠ 0) : Set.InjOn (pickVal s) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => err r * left N E r h
    | some j => ∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j
  let v : Col K → ℂ := Sum.elim (fun _ => 1) (fun h => (s h).elim 1 (fun j => g.V j h.val))
  have eq : first g E err s = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [first,two,v]
    | inr h =>
      simp only [first,two,v,Matrix.of_apply,Sum.elim_inr,base]
      cases s h <;> simp [mix,mul_comm]
  rw [eq,Matrix.det_mul_row] at ne
  intro h hh k hk u
  obtain ⟨i,hi⟩ := take_some hh
  obtain ⟨j,hj⟩ := take_some hk
  simp only [pickVal,hi,hj,Option.elim_some] at u
  have ij : i = j := Fin.ext u
  by_contra hn
  apply (mul_ne_zero_iff.mp ne).2
  apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
  intro r
  simp [two,base,hi,hj,ij]

def atoms (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (s : Pick K N) (r : Col K) (h : Fin K) (i : Index N) : ℂ :=
  match s h with
  | none => if i = 0 then err r * left N E r h else 0
  | some j => (Rotation.P N (E r)).coeff i.val * g.U i j * g.V j h.val

def second (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) (t : Take K N) :=
  two (left N E) (fun r h => atoms g E err s r h (t h))

theorem step2 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :
    (first g E err s).det = ∑ t : Take K N, (second g E err s t).det := by
  exact expand (left N E) _ (atoms g E err s) (by
    intro r h
    unfold atoms
    cases s h <;> simp [mix,Finset.sum_mul])

theorem unique_i {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    (∀ h ∈ good s, K ≤ (t h).val) ∧ Set.InjOn (fun h => (t h).val) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => if t h = 0 then err r * left N E r h else 0
    | some _ => (Rotation.P N (E r)).coeff (t h).val
  let v : Col K → ℂ := Sum.elim (fun _ => 1)
    (fun h => (s h).elim 1 (fun j => g.U (t h) j * g.V j h.val))
  have eq : second g E err s t = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [second,two,v]
    | inr h =>
      simp only [second,two,v,Matrix.of_apply,Sum.elim_inr,base,atoms]
      cases s h <;> simp; ring
  rw [eq,Matrix.det_mul_row] at ne
  have b := (mul_ne_zero_iff.mp ne).2
  constructor
  · intro h hh
    obtain ⟨i,hi⟩ := take_some hh
    by_contra! lt
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inl (⟨(t h).val,lt⟩:Fin K))
      (j:=Sum.inr h) (by simp)
    intro r
    simp [two,base,hi,left]
  · intro h hh k hk u
    obtain ⟨i,hi⟩ := take_some hh
    obtain ⟨j,hj⟩ := take_some hk
    dsimp at u
    by_contra hn
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
    intro r
    simp [two,base,hi,hj,u]

theorem i_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    ∑ h ∈ good s, (2*d+h.val) ≤ (∑ h ∈ good s, (t h).val) + d*d := by
  obtain ⟨hi,hj⟩ := unique_i ne
  have b := deficit_le (s:=good s) (fun h => (t h).val - K) (by
    intro a ha h hh he
    apply hj ha hh
    have := hi a ha
    have := hi h hh
    dsimp at he ⊢
    omega) d
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro a _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => 2*d+h.val)
    (g:=fun h => (t h).val + (d-((t h).val - K)) + (d-1-(K-1-h.val))) (by
      intro h hh
      have := hi h hh
      omega)
  simp only [Finset.sum_add_distrib] at a ⊢
  have t : d*(d+1)+(d-1)*(d-1+1) = 2*(d*d) := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.succ_sub_one]; ring
  omega

theorem j_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} (ne : (first g E err s).det ≠ 0) (hd : 2*d ≤ N) :
    ∑ h ∈ good s, (N-2*min (pickVal s h) d) ≤
      (good s).card*(N-2*d) + d*(d+1) := by
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => N-2*min (pickVal s h) d)
    (g:=fun h => (N-2*d) + 2*(d-pickVal s h)) (fun h _ => by omega)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at a
  exact a.trans (Nat.add_le_add_left (deficit_le _ (unique_j ne) d) _)


theorem h_total (s : Pick K N) (d : ℕ) :
    (∑ h ∈ good s, (2*d+2*h.val)) ≤ (good s).card*(2*K)+d*d := by
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro a _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => 2*d+2*h.val)
    (g:=fun h => 2*K + 2*(d-1-(K-1-h.val))) (by intro h _; omega)
  conv_rhs at a => rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum]
  refine a.trans (Nat.add_le_add_left (c.trans ?_) _)
  cases d with
  | zero => decide
  | succ d => exact Nat.mul_le_mul (by omega) (by omega)

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def ratio (d : ℕ) (s : Pick K N) (t : Take K N) (h : Fin K) :=
  ((91/τ)^(2*d+h.val)/(91/τ)^(t h).val *
    (τ^(2*d+2*h.val) / τ^(2*K))) * (cap N d (pickVal s h) / Real.sqrt 2^(N-2*d))

def weight (d : ℕ) (D : ℝ) (s : Pick K N) (t : Take K N) : Col K → ℝ :=
  Sum.elim (fun _ => 1) (fun h => D * if h ∈ good s then ratio d s t h else 1)

theorem weight_pos {D : ℝ} (hD : 0 < D) (d : ℕ) (s : Pick K N) (t : Take K N)
    (j : Col K) : 0 < weight d D s t j := by
  cases j <;> simp only [weight,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · unfold ratio cap
    have := τ_pos
    split <;> positivity

theorem weight_total {D : ℝ} (hD : 0 < D) {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (h1 : (first g E err s).det ≠ 0)
    (h2 : (second g E err s t).det ≠ 0) (hd : 2*d ≤ N) :
    ∏ j, weight d D s t j ≤ D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))) := by
  rw [Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold ratio cap

  have := τ_pos
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  conv_rhs => rw [show (91:ℝ) = 91/τ*τ by exact (div_mul_cancel₀ _ τ_pos.ne').symm,mul_pow]
  simp only [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_const,smul_eq_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
      exact pow_le_pow_right₀ ratio_ge (i_total h2)
    · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
      exact pow_le_pow_right₀ τ_ge (h_total s d)
  · rw [div_le_iff₀ (by positivity),mul_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (j_total h1 hd)

theorem pair_cost {D : ℝ} (hD : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N) (hs : s h = some j) :
    cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val ≤ D * ratio d s t h := by
  unfold ratio
  rw [pickVal,hs,Option.elim_some]
  have hp := cap_pos N d j.val
  have tp := τ_pos
  let w := cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val /
    (Real.sqrt 2^(N-2*d) * τ^(2*K))
  calc
    _ = Real.sqrt 2^(N-2*d) * τ^(2*K) * w := by unfold w; field_simp
    _ ≤ D * 91^(2*d) * τ^N * w := mul_le_mul_of_nonneg_right hD (by unfold w; positivity)
    _ = _ := by
      unfold w
      simp only [pow_add,div_pow,mul_pow,two_mul h.val,pow_add]
      field_simp

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
theorem atom_bound {D : ℝ} (hD : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (g : Factors N d) (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N)
    (hs : s h = some j) (he : e ≤ N) (hh : h.val ≤ N) :
    W N e * ‖(Rotation.P N e).coeff (t h).val * g.U (t h) j * g.V j h.val‖ ≤
      Z N * W N h.val * (D * ratio d s t h) := by
  have tp := τ_pos
  have hf := wp (show (t h).val ≤ N by have := (t h).isLt; omega)
  have hw := wp hh
  have hz := zp N
  rw [norm_mul,norm_mul,← mul_assoc,← mul_assoc]
  calc
    _ ≤ Z N * W N (t h).val * ‖g.U (t h) j‖ * ‖g.V j h.val‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p_bound he (by omega))
        (norm_nonneg _)) (norm_nonneg _)
    _ = Z N * (W N (t h).val * ‖g.U (t h) j‖) * ‖g.V j h.val‖ := by ring
    _ ≤ Z N * (W N j.val * cap N d j.val / ((91/τ)^(t h).val * τ^N)) * ‖g.V j h.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.ub _ _) hz.le) (norm_nonneg _)
    _ = Z N * (cap N d j.val / ((91/τ)^(t h).val * τ^N)) * (W N j.val * ‖g.V j h.val‖) := by ring
    _ ≤ Z N * (cap N d j.val / ((91/τ)^(t h).val * τ^N)) * (W N h.val * (91*τ)^h.val) :=
      mul_le_mul_of_nonneg_left (g.vb _ _ hh) (by have := cap_pos N d j.val; positivity)
    _ = Z N * W N h.val * (cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_cost hD s t h j hs) (by positivity)

theorem coefficient {E : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hk : K ≤ N) (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (t : Take K N) (r j : Col K) :
    W N (E r) * ‖second g E err s t r j‖ ≤ Z N * W N (idx j) * weight d D s t j := by
  cases j with
  | inl h =>
    simpa [second,two,idx,weight,left] using p_bound (hE r) (show h.val ≤ N by omega)
  | inr h =>
    have hh : h.val ≤ N := by omega
    have we := wp (hE r)
    have wh := wp hh
    have z := zp N
    simp only [second,two,Matrix.of_apply,idx,weight,Sum.elim_inr,atoms]
    cases hs : s h with
    | none =>
      have hn : h ∉ good s := by simp [good,hs]
      rw [if_neg hn,mul_one]
      change W N (E r) * ‖if t h = 0 then err r * left N E r h else (0:ℂ)‖ ≤ _
      split
      · simp only [norm_mul]
        calc
          _ = W N (E r) * ‖(Rotation.P N (E r)).coeff h.val‖ * ‖err r‖ := by unfold left;ring
          _ ≤ _ := mul_le_mul (p_bound (hE r) hh) (herr r) (norm_nonneg _) (by positivity)
      · rw [norm_zero,mul_zero]; positivity
    | some i =>
      rw [if_pos (show h ∈ good s by simp [good,hs])]
      exact atom_bound hq g s t h i hs (hE r) hh

open OMA.A274721.Bands (Rows E wprod)
theorem inner {Y : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g Y err s).det ≠ 0) (t : Take K N) :
    ‖(second g Y err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))))) := by
  have zp' := zp N
  by_cases hne : (second g Y err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g Y err s t) (fun r => Z N / W N (Y r))
    (fun j => W N (idx j) * weight d D s t j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hD hq (by omega) hE herr s t r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hD h1 hne hd)
    (Finset.prod_nonneg fun j _ => (weight_pos hD d s t j).le) (by positivity)) (by positivity))
  have b := wprod hn hu hk f
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [he]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ Z N^(2*K))).trans_eq
    (by simp only [Function.comp_apply];ring)

def cost (N K d Q : ℕ) (D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*(N+1-K)+72*N) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))))))

theorem det_bound {Y : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 Y (fun r => A₀^Y r + err r)).det‖ ≤ cost N K d Q D := by
  obtain ⟨g⟩ := exists_factors hd
  have h (s : Pick K N) : ‖(first g Y err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1)))))) := by
    have := zp N
    by_cases h1 : (first g Y err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g hD hq hd hn hu hk f he hE herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+144) = (2:ℝ)^(K*(N+1-K)+72*N)*2^(K*(K-1)) := by
    rw [show 2*K+144 = 2*(K+72) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    have a : K*(N+1-K)+K*(K-1) = K*N := by
      rw [← Nat.mul_add]
      by_cases b : K=0
      · simp [b]
      rw [show N+1-K+(K-1)=N by omega]
    rw [Nat.add_right_comm _ (72*N),a]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}

def S : ℝ := 2^265 * (1636/1000)
def B : ℝ := 102256/100000
theorem spos : 0 < S := by unfold S; positivity
theorem bpos : 0 < B := by unfold B; positivity

theorem scale_S (hn : N+1 = 92*Q) (hk : K+72=36*Q) :
    Real.sqrt 2 ^ (N-2*(22*Q)) * τ^(2*K) * S^Q ≤ 91^(2*(22*Q)) * τ^N := by
  have h : Real.sqrt 2 ^ (N-2*(22*Q)) ≤ Real.sqrt 2^(2*(24*Q)) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have tp := τ_pos
  have a := spos
  have h1 : (2:ℝ)^24 * S ≤ 91^44 * τ^20 := by
    unfold τ S
    rw [show 265=53*5 by decide,pow_mul]
    norm_num
  rw [pow_mul,Real.sq_sqrt (by norm_num)] at h
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_nonneg a.le _)) (pow_nonneg tp.le _)).trans ?_
  rw [pow_mul,← mul_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 Q)
    (pow_nonneg tp.le _)).trans
  rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add,show 2*(22*Q)=44*Q by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ τ_ge (by omega)) (by positivity)

theorem base_S (hq : 800000 ≤ Q) :
    (22:ℝ)*S^Q ≤ (4123/1000)^(128*Q)*B^(128*Q) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=Q) (by omega))
  have := spos
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by have := epos; positivity)
  unfold ε B S
  rw [show 265=53*5 by decide,pow_mul (2:ℝ)]
  norm_num

open OMA.A274721.Near (norm_short diff_pow norm_w)

theorem small_error {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hr : 800000 ≤ Q) {j : ℕ} (hj : j < 12) :
    ‖twist (128*Q) c ^ j - 1‖ ≤ B^(128*Q) / (S^Q * mag c) := by
  have := spos
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(128*Q) by positivity)
  refine le_trans ?_ (base_S hr)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (128*Q))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(128*Q) * ‖twist (128*Q) c ^ j - 1‖) * (S^Q * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ S^Q * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (128*Q) c - 1‖ * (‖ι J‖^(128*Q) * ‖ι c‖))) * S^Q := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)
theorem upper_grid {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q)
    (f : Col K ↪ Rows Q) (hc : mag c ≤ B^(128*Q)) :
    ‖((grid (128*Q) Q K c).submatrix f id).det‖ ≤
      cost N K (22*Q) Q (B^(128*Q) / (S^Q * mag c)) := by
  let Y := E ∘ f
  let err (r : Col K) := A₀^Y r * (twist (128*Q) c ^ group (f r).1 - 1)
  have er (r : Col K) : ‖err r‖ ≤ B^(128*Q) / (S^Q * mag c) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact small_error sc hq (bounds (f r).1).1
  have eq : (grid (128*Q) Q K c).submatrix f id = m0 Y (fun r => A₀^Y r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,Bands.grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,Bands.osc,err,Y,
        Function.comp_apply]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have tp := τ_pos
  have bp := bpos
  refine det_bound (by positivity) ?_ (by omega) hn (by omega) hk f rfl
    (fun i => e_bound hn (f i)) er
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul (scale_S hn hk) hc hp.le (by positivity)).trans_eq (by ring)

def raw (N K Q : ℕ) :=
  (17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
    cost N K (22*Q) Q (1/S^Q)

theorem compare {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) (hc : mag c ≤ B^(128*Q)) :
    2^(17*(Q*Q)) ≤ raw N K Q := by
  obtain ⟨f,hf⟩ := Gap.lower_extra sc hq hk rfl
  have h := upper_grid sc hq hk hn f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have hb := bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  unfold raw cost
  rw [show 232*Q-K = (232*Q-2*K)+K by omega,pow_add (mag c),pow_add (B^(128*Q)),
    div_pow,div_pow,mul_pow (S^Q),one_pow]
  field_simp
  gcongr

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)

theorem power_comparison {x : ℝ} {a b u v : ℕ} (hx : 0 ≤ x) (ha : a ≠ 0)
    (hab : x^a ≤ 2^b) (h : b*u ≤ v*a) : x^u ≤ 2^v := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg hx _) (by positivity) ha).mp
  rw [← pow_mul,← pow_mul,Nat.mul_comm u,pow_mul x]
  apply (pow_le_pow_left₀ (pow_nonneg hx a) hab u).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem anchor (hq : 800000 ≤ Q) : (17:ℝ)^pay Q ≤ 2^(3663*(Q*Q)) := by
  apply power_comparison (a:=57) (b:=233) (by norm_num) (by decide) (by norm_num)
  unfold pay
  nlinarith [Nat.mul_le_mul_right Q hq]

theorem r_cost (Q : ℕ) :
    (91:ℝ)^(22*Q*(22*Q)) ≤ 2^(3150*(Q*Q)) := by
  apply power_comparison (a:=61) (b:=397) (by norm_num) (by decide) (by
    rw [show 397=198*2+1 by decide,pow_succ (2:ℝ),pow_mul]; norm_num)
  nlinarith

theorem shift_cost (_hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (B^(128*Q))^(232*Q-K) ≤ 2^(808*(Q*Q)+300*Q) := by
  have b : B^128 ≤ 1739/100 := by unfold B; norm_num
  have bp := bpos
  rw [pow_mul B,← pow_mul (B^128),show 232*Q-K = 196*Q+72 by omega]
  refine le_trans (pow_le_pow_left₀ (by positivity) b _) ?_
  apply power_comparison (a:=33) (b:=136) (by norm_num) (by decide) (by norm_num)
  nlinarith

theorem exp_grid (hk : K+72=36*Q) (hn : N+1=92*Q) :
    K*(N+1-K)+72*N ≤ 2016*(Q*Q)+10000*Q := by
  rw [show N+1-K=56*Q+72 by omega]
  have a := Nat.mul_le_mul (show K ≤ 36*Q by omega) (le_refl (56*Q+72))
  nlinarith

theorem sqrt_grid (Q : ℕ) :
    Real.sqrt 2^(22*Q*(22*Q+1)) ≤ 2^(242*(Q*Q)+11*Q) := by
  rw [show 22*Q*(22*Q+1) = 2*(242*(Q*Q)+11*Q) by ring,
    pow_mul,Real.sq_sqrt (by norm_num)]

theorem margin (hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (2:ℝ)^(9881*(Q*Q)+10311*Q) < 2^(17*(Q*Q))*(2^(300*(Q*Q))*(S^Q)^K) := by
  have sp := spos
  conv_rhs => rw [← mul_assoc,← pow_add]
  apply lt_of_pow_lt_pow_left₀ 17 (by positivity)
  rw [mul_pow,← pow_mul (S^Q),← pow_mul S,Nat.mul_comm K 17,← Nat.mul_assoc Q 17 K,
    Nat.mul_comm Q 17,Nat.mul_assoc 17 Q K,pow_mul S]
  have h : (2:ℝ)^(265*17+12) ≤ S^17 := by
    unfold S
    rw [mul_pow,← pow_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h (Q*K)) (by positivity))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  nlinarith [congrArg (fun i => i*Q) hk,Nat.mul_le_mul_right Q hq]

end
end OMA.A274721.Tilt


namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)
set_option maxHeartbeats 800000 in
theorem raw_lt (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    raw N K Q < 2^(17*(Q*Q)) := by
  let p := Q*Q
  have sp := spos
  have hb := bpos
  calc
    _ = ((17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
          ((N+2:ℝ)^(K+K) * (2*K).factorial) * 2^(K*(N+1-K)+72*N) *
          91^(22*Q*(22*Q)) * Real.sqrt 2^(22*Q*(22*Q+1))) /
          (2^(300*p)*(S^Q)^K) := by
      unfold raw cost p
      rw [div_pow,one_pow]
      ring
    _ < 2^(17*(Q*Q)) := by
      rw [div_lt_iff₀ (by positivity)]
      have a := mul_le_mul (anchor hq) (shift_cost hq hk) (by positivity) (by positivity)
      have b := mul_le_mul a (poly_cost hq hk hn) (by positivity) (by positivity)
      have c := mul_le_mul b (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (exp_grid hk hn))
        (by positivity) (by positivity)
      have g := mul_le_mul c (r_cost Q) (by positivity) (by positivity)
      refine lt_of_le_of_lt (mul_le_mul g (sqrt_grid Q) (by positivity) (by positivity)) ?_
      simp only [← pow_add]
      exact lt_of_eq_of_lt (by congr 1; ring) (margin hq hk)

theorem exponential {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) : B^(128*Q) < mag c := by
  have hk : 36*Q-72+72=36*Q := by omega
  have hn : 92*Q-1+1=92*Q := by omega
  by_contra! hc
  exact (raw_lt hq hk hn).not_ge (compare sc hq hk hn hc)


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def G : ℝ := 102254/100000

theorem absorb (hr : 800000 ≤ Q) (hn : n ≤ 128*Q+127) :
    (5:ℝ)^127 * G^n ≤ B^(128*Q) := by
  have h : (5:ℝ)^127 * G^127 ≤ Real.sqrt ε ^ Q := by
    apply le_of_sq_le_sq _ (by have := epos; positivity)
    rw [← pow_mul,Nat.mul_comm Q 2,pow_mul,Real.sq_sqrt epos.le,← mul_pow,← pow_mul]
    refine le_trans ?_ (exp_bound (a:=3*(127*2)) (by omega))
    rw [pow_mul (2:ℝ) 3]
    exact pow_le_pow_left₀ (by unfold G; positivity) (by unfold G; norm_num) _
  have v : Real.sqrt ε * G^128 ≤ B^128 := by
    apply le_of_sq_le_sq _ (by have := bpos; positivity)
    rw [mul_pow,Real.sq_sqrt epos.le]
    unfold G ε B
    norm_num
  have g : 1 ≤ G := by unfold G; norm_num
  have gp := zero_lt_one.trans_le g
  calc
    _ ≤ (5:ℝ)^127 * G^(128*Q+127) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g hn) (by positivity)
    _ = (5^127 * G^127) * (G^128)^Q := by rw [pow_add,pow_mul]; ring
    _ ≤ (Real.sqrt ε * G^128)^Q := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [pow_mul B]
      exact pow_le_pow_left₀ (by have := epos; positivity) v _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (102254/100000:ℝ)^n < mag c := by
  let Q := n/128
  have hr : 800000 ≤ Q := by unfold Q; omega
  have hb : n ≤ 128*Q+127 := by unfold Q; omega
  have he : 128*Q+(n-128*Q) = n := by unfold Q; omega
  have sc' : (J^(128*Q)*(J^(n-128*Q)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hr hb).trans_lt (exponential sc' hr)
  rw [mag_mul,show mag (J^(n-128*Q)) = mag J ^ (n-128*Q) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-128*Q) ≤ 5^127 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra! h
  exact a.not_ge (mul_le_mul j h hm (by positivity))

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (102254/100000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (4216/1000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 4216/1000
  let b : ℝ := 17 * (102254/100000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith


open OMA.S_oeis_a274721

def InWindow (n x : ℕ) : Prop :=
  (4216/1000:ℝ)^n < x ∧ x < limit5 n ∧ 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1

theorem window_iff : Exception n ↔ 105000000 < n ∧ ∃! x, InWindow n x := by
  constructor
  · intro he
    have hl := exception_large he
    obtain ⟨x,hx,dx,ex⟩ := (exception_iff_short he.1).mp he
    refine ⟨hl,x,⟨root_size hl dx,hx,dx,ex⟩,?_⟩
    rintro y ⟨_,hy,dy,_⟩
    have b := (limit_spec he.1).1
    have p : 2*5^n < (17:ℕ)^n := by
      have w : 2 < (3:ℕ)^n := lt_of_lt_of_le (by decide : 2 < (3:ℕ)^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        _ < 3^n * 5^n := Nat.mul_lt_mul_of_pos_right w (by positivity)
        _ ≤ 17^n := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) n
    by_contra ne
    have := root_sum (by decide) (by decide) (by omega) dy dx ne (by omega) (by omega)
    omega
  · rintro ⟨hl,x,⟨_,hx,dx,ex⟩,_⟩
    exact (exception_iff_short (by omega)).mpr ⟨x,hx,dx,ex⟩

theorem small_limit (hn : 1 < n) (h : (limit5 n : ℝ) ≤ (4216/1000:ℝ)^n) :
    a n = A034939 n ∨ a n = 5^n - A034939 n := by
  by_contra bad
  obtain ⟨_,x,⟨l,u,_⟩,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact l.not_ge ((show (x:ℝ) < limit5 n by exact_mod_cast u).le.trans h)

theorem from_window (cover : ∀ n x : ℕ, 105000000 < n → ¬ InWindow n x) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  obtain ⟨l,x,hx,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact cover n x l hx


end
end OMA.A274721.Tilt

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem primitive_linear (hab : IsCoprime a b) :
    (C a * X - C b).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro g hg
  rw [C_dvd_iff_dvd_coeff] at hg
  apply hab.isUnit_of_dvd'
  · simpa [coeff_C_mul_X] using hg 1
  · simpa [coeff_C_mul_X] using hg 0

theorem integral_descent {Q : GaussianInt[X]} (hq : Q.IsPrimitive)
    (hd : Q.map ι ∣ P.map ι) : Q ∣ P := by
  let K := FractionRing GaussianInt
  let f : K →+* ℂ := IsFractionRing.lift (show Function.Injective ι from
    GaussianInt.toComplex_injective)
  have he : f.comp (algebraMap GaussianInt K) = ι := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap (K := K) (show Function.Injective ι from
      GaussianInt.toComplex_injective) x
  apply hq.dvd_of_fraction_map_dvd_fraction_map (K := K)
  rwa [← Polynomial.map_dvd_map' f,Polynomial.map_map,Polynomial.map_map,he]

theorem linear_power (ha : a ≠ 0) (hab : IsCoprime a b)
    (hd : (X - C (ι b / ι a))^m ∣ P.map ι) :
    (C a * X - C b)^m ∣ P := by
  have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr ha
  have hp (u : ℕ) : ((C a * X - C b)^u).IsPrimitive := by
    let _ : NormalizedGCDMonoid GaussianInt := Classical.choice inferInstance
    induction u with
    | zero => rw [pow_zero]; exact isPrimitive_one
    | succ u ih => rw [pow_succ]; exact ih.mul (primitive_linear hab)
  apply integral_descent (hp m)
  rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,map_C,
    show C (ι a)*X-C (ι b) = C (ι a)*(X-C (ι b / ι a)) by
      rw [mul_sub,← C_mul,mul_div_cancel₀ _ hne],mul_pow]
  have hu : IsUnit (C (ι a) ^ m) := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)).pow _
  simpa only [one_mul] using mul_dvd_mul (show C (ι a)^m ∣ 1 from hu.dvd) hd

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem reduce_coordinates (hc : Short n c) :
    ∃ g a b : GaussianInt, g ≠ 0 ∧ a ≠ 0 ∧ IsCoprime a b ∧ c = g*a ∧ star c = g*b := by
  let g := EuclideanDomain.gcd c (star c)
  obtain ⟨a,ha⟩ := EuclideanDomain.gcd_dvd_left c (star c)
  obtain ⟨b,hb⟩ := EuclideanDomain.gcd_dvd_right c (star c)
  change c = g*a at ha
  change star c = g*b at hb
  have u : g ≠ 0 ∧ a ≠ 0 := mul_ne_zero_iff.mp (ha ▸ nonzero hc : g*a ≠ 0)
  refine ⟨g,a,b,u.1,u.2,?_,ha,hb⟩
  let x := EuclideanDomain.gcdA c (star c)
  let y := EuclideanDomain.gcdB c (star c)
  have e : g = c*x+star c*y := EuclideanDomain.gcd_eq_gcd_ab _ _
  rw [hb,ha] at e
  refine ⟨x,y,?_⟩
  apply mul_left_cancel₀ u.1
  calc
    g*(x*a+y*b) = g*a*x+g*b*y := by ring
    _ = g*1 := by rw [← e,mul_one]

theorem small_gcd {g : GaussianInt} (hc : Short n c) (ha : g ∣ c) (hb : g ∣ star c) :
    mag g ≤ 2 := by
  have he : star (J^n*c) - J^n*c = 2*I := by
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_star,
      Zsqrtd.im_star,hc.1] <;> norm_num [I]
  rw [star_mul,mul_comm (star c)] at he
  have hd : g ∣ 2*I := he ▸ dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)
  obtain ⟨z,hz⟩ := hd
  have h : mag g * mag z = 2 := by
    rw [← mag_mul,← hz]
    change ‖ι _‖ = _
    rw [map_mul,map_ofNat,map_I,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one]
  have hnz : z ≠ 0 := by
    rintro rfl
    simp [mag] at h
  exact (le_mul_of_one_le_right (by unfold mag; positivity) (mag_lb hnz)).trans_eq h

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem coeff_powers (ha : a ≠ 0) (hd : P.natDegree ≤ d)
    (hp : (C a * X - C b)^m ∣ P) (i : ℕ) :
    a^(m+i-d) * b^(m-i) ∣ P.coeff i := by
  obtain ⟨Q,rfl⟩ := hp
  by_cases hq : Q = 0
  · simp [hq]
  have hn : (C a*X-C b).natDegree = 1 := by
    rw [natDegree_sub_C,natDegree_C_mul_X _ ha]
  have hz : C a * X - C b ≠ 0 := by intro e; simp [e] at hn
  rw [natDegree_mul (pow_ne_zero m hz) hq,natDegree_pow,hn,mul_one] at hd
  rw [coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨j,k⟩ hj
  have h : j+k=i := by simpa using hj
  change _ ∣ ((C a * X - C b)^m).coeff j * Q.coeff k
  by_cases hk : Q.natDegree < k
  · rw [coeff_eq_zero_of_natDegree_lt hk,mul_zero]
    exact dvd_zero _
  apply dvd_mul_of_dvd_left
  rw [sub_eq_add_neg,add_comm (C a * X),← map_neg,coeff_affine]
  have he : a^(m+i-d) ∣ a^j := pow_dvd_pow _ (by omega)
  have hf : b^(m-i) ∣ (-b)^(m-j) := by
    rw [neg_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  rw [mul_comm _ (a^j)]
  exact mul_dvd_mul he (dvd_mul_of_dvd_left hf _)

theorem lead_power (ha : a ≠ 0) (hp : (C a * X - C b)^m ∣ P) :
    a^m ∣ P.leadingCoeff := by
  have h := coeff_powers ha le_rfl hp P.natDegree
  rw [Nat.add_sub_cancel,coeff_natDegree] at h
  exact (dvd_mul_right _ _).trans h

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem coprime_norm (hc : Short n c) : IsCoprime (c * star c) 17 := by
  have ht := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).mpr
    hc.2.1).symm.isCoprime.map (Int.castRingHom GaussianInt)
  rw [← Zsqrtd.norm_eq_mul_conj]
  simpa [GaussianInt.abs_natCast_norm] using ht

structure ReducedPair (c a b : GaussianInt) : Prop where
  left_ne : a ≠ 0
  cop : IsCoprime a b
  cop_a : IsCoprime a 17
  cop_b : IsCoprime b 17
  ratio : beta c = ι b / ι a
  bound : mag c ≤ 2 * mag a
  equal : mag b = mag a

theorem reduced_pair (hc : Short n c) : ∃ a b, ReducedPair c a b := by
  obtain ⟨g,a,b,hg,ha,hab,h1,h2⟩ := reduce_coordinates hc
  have he : mag (star c) = mag c := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have hc' := coprime_norm hc
  have h := small_gcd hc ⟨a,h1⟩ ⟨b,h2⟩
  rw [h2,h1,mag_mul,mag_mul] at he
  refine ⟨a,b,ha,hab,hc'.of_isCoprime_of_dvd_left ?_,hc'.of_isCoprime_of_dvd_left ?_,?_,?_,?_⟩
  · apply dvd_mul_of_dvd_left
    rw [h1]
    exact dvd_mul_left _ _
  · apply dvd_mul_of_dvd_right
    rw [h2]
    exact dvd_mul_left _ _
  · rw [beta,h2,h1,map_mul,map_mul]
    exact mul_div_mul_left _ _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hg)
  · rw [h1,mag_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · exact mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans_le (mag_lb hg))) he

theorem ReducedPair.power_dvd (h : ReducedPair c a b) (hc : Short n c) (hn : 1 < n)
    (hd : P.natDegree ≤ d) (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) :
    (C a * X - C b)^m ∣ P := by
  apply linear_power h.left_ne h.cop
  rw [← h.ratio]
  exact order_dvd hc hn hd hm hw

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem ReducedPair.star_dvd (h : ReducedPair c a b) : a ∣ star b := by
  have hn : a.norm = b.norm := by
    have e := congrArg (fun x : ℝ => x^2) h.equal.symm
    simp only [mag_sq] at e
    exact_mod_cast e
  apply h.cop.dvd_of_dvd_mul_left
  rw [← Zsqrtd.norm_eq_mul_conj,← hn,Zsqrtd.norm_eq_mul_conj]
  exact dvd_mul_right _ _

def ends (n t : ℕ) : Set GaussianInt :=
  {z | ∃ (P : GaussianInt[X]) (d m i : ℕ), P.natDegree ≤ d ∧ m ≤ d+1 ∧
    (∀ h < m, Tight n d P h) ∧
    (d+t ≤ m+i ∧ z = P.coeff i ∨ i+t ≤ m ∧ z = star (P.coeff i))}

theorem ReducedPair.ends_dvd (h : ReducedPair c a b) (hc : Short n c) (hn : 1 < n)
    {z : GaussianInt} (hz : z ∈ ends n m) : a^m ∣ z := by
  obtain ⟨P,d,t,i,hd,ht,hw,he⟩ := hz
  have e := coeff_powers h.left_ne hd (h.power_dvd hc hn hd ht hw) i
  rcases he with ⟨hi,rfl⟩|⟨hi,rfl⟩
  · exact (pow_dvd_pow a (by omega : m ≤ t+i-d)).trans ((dvd_mul_right _ _).trans e)
  · obtain ⟨u,hu⟩ := (dvd_mul_left _ _).trans e
    rw [hu,star_mul,star_pow]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow a (by omega : m ≤ t-i)).trans
      (pow_dvd_pow_of_dvd h.star_dvd _)) _

theorem ReducedPair.span_dvd (h : ReducedPair c a b) (hc : Short n c) (hn : 1 < n)
    {z : GaussianInt} (hz : z ∈ Ideal.span (ends n m)) : a^m ∣ z := by
  have he : Ideal.span (ends n m) ≤ Ideal.span {a^m} := by
    apply Ideal.span_le.mpr
    intro u hu
    exact Ideal.mem_span_singleton.mpr (h.ends_dvd hc hn hu)
  exact Ideal.mem_span_singleton.mp (he hz)

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem ReducedPair.den_bound (h : ReducedPair c a b) (hc : Short n c)
    (hn : 105000000 < n) :
    (102254/100000:ℝ)^n / 2 < mag a := by
  rw [div_lt_iff₀ (by norm_num),mul_comm (mag a)]
  exact (Tilt.mag_floor hc.1 hn).trans_le h.bound

theorem span_obstruction (hc : Short n c) (hn : 105000000 < n)
    (hm : 0 < m) {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hs : 17^k * z ∈ Ideal.span (ends n m)) :
    ((102254/100000:ℝ)^n / 2)^m < mag z := by
  obtain ⟨a,b,h⟩ := reduced_pair hc
  have e : a^m ∣ z := h.cop_a.pow.dvd_of_dvd_mul_left
    (h.span_dvd hc (by omega) hs)
  obtain ⟨w,hw⟩ := e
  have hw' : w ≠ 0 := fun he => hz (by rw [hw,he,mul_zero])
  rw [hw,mag_mul,show mag (a^m) = mag a ^ m by simp [mag]]
  have lb := h.den_bound hc hn
  apply (pow_lt_pow_left₀ lb (by positivity) hm.ne').trans_le
  exact le_mul_of_one_le_right (by unfold mag; positivity) (mag_lb hw')

def ShortCombination (n : ℕ) : Prop :=
  ∃ (m k : ℕ) (z : GaussianInt), 0 < m ∧ z ≠ 0 ∧
    mag z ≤ ((102254/100000:ℝ)^n / 2)^m ∧ 17^k * z ∈ Ideal.span (ends n m)

theorem no_combination (he : Exception n) : ¬ ShortCombination n := by
  obtain ⟨c,hc⟩ := (criterion he.1).mp he
  rintro ⟨m,k,z,hm,hz,hb,hs⟩
  exact (span_obstruction hc (exception_large he) hm hz hs).not_ge hb

open OMA.S_oeis_a274721

theorem from_combination (cover : ∀ n : ℕ, 105000000 < n → ShortCombination n) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  exact no_combination e (cover n (exception_large e))

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

variable {β γ : Type} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  {ι₀ R : Type} [DecidableEq ι₀] [CommRing R]

def tag (x : ℕ) : β ⊕ γ → (ℕ × β) ⊕ γ
  | .inl a => .inl (x,a)
  | .inr b => .inr b

theorem count (s : Finset ι₀) (r : ι₀ → ℕ) (t : ι₀ → Option (β ⊕ γ))
    (F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R) (w : ι₀ → ι₀ → R) (hw : F w ≠ 0)
    (v : (ℕ × β) ⊕ γ → ι₀ → R)
    (hv : ∀ i a, t i = some a → w i = v (tag (r i) a)) :
    s.card - ((s.image r).card * Fintype.card β + Fintype.card γ) ≤
      (s.filter fun i => t i = none).card := by
  let u := s.filter fun i => t i ≠ none
  let b := ((s.image r) ×ˢ (Finset.univ : Finset β)).disjSum (Finset.univ : Finset γ)
  let g (i : ι₀) := (t i).map (tag (r i))
  have hc : u.card ≤ (b.image some).card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      cases e : t i with
      | none => exact False.elim (he e)
      | some a =>
        refine Finset.mem_image.mpr ⟨tag (r i) a,?_,by simp [g,e]⟩
        cases a <;> simp [b,tag,Finset.mem_image_of_mem r hi]
    · intro i hi j hj eq
      by_contra ne
      apply hw
      apply F.map_eq_zero_of_eq w _ ne
      cases ei : t i with
      | none => exact False.elim ((Finset.mem_filter.mp hi).2 ei)
      | some a =>
        cases ej : t j with
        | none => exact False.elim ((Finset.mem_filter.mp hj).2 ej)
        | some d =>
          simp only [g,ei,ej,Option.map_some,Option.some.injEq] at eq
          rw [hv i a ei,hv j d ej,eq]
  have he := hc.trans Finset.card_image_le
  simp [b] at he
  have h := Finset.card_filter_add_card_filter_not (s:=s) (fun i => t i = none)
  change _ + u.card = _ at h
  omega

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

variable {β γ : Type} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  {ι₀ R : Type} [DecidableEq ι₀] [CommRing R]
open scoped Matrix
variable [Fintype ι₀]

theorem mixed_det (M : Matrix ι₀ ι₀ R) (s : Finset ι₀) (r : ι₀ → ℕ)
    (p : R) (v : (ℕ × β) ⊕ γ → ι₀ → R) (a : ι₀ → β ⊕ γ → R) (z : ι₀ → ι₀ → R)
    (h : ∀ i : ι₀, Mᵀ i = p • z i + ∑ j, a i j • v (tag (r i) j)) :
    p^(s.card - ((s.image r).card * Fintype.card β + Fintype.card γ)) ∣ M.det := by
  let F : (ι₀ → R) [⋀^ι₀]→ₗ[R] R := Matrix.detRowAlternating
  let b (i : ι₀) : Option (β ⊕ γ) → R
    | none => p
    | some j => a i j
  let u (i : ι₀) : Option (β ⊕ γ) → ι₀ → R
    | none => z i
    | some j => v (tag (r i) j)
  have he : M.det = F.toMultilinearMap (fun i => ∑ j, b i j • u i j) := by
    have ee : (fun i => ∑ j, b i j • u i j) = Mᵀ := by
      funext i
      rw [Fintype.sum_option,h i]
    rw [ee,← Matrix.det_transpose]
    rfl
  rw [he,MultilinearMap.map_sum]
  apply Finset.dvd_sum
  intro t _
  change _ ∣ F (fun i => b i (t i) • u i (t i))
  rw [F.map_smul_univ,smul_eq_mul]
  by_cases hz : F (fun i => u i (t i)) = 0
  · rw [hz,mul_zero]; exact dvd_zero _
  apply dvd_mul_of_dvd_left
  have hb := count s r t F (fun i => u i (t i)) hz v (by
    intro i a e
    rw [e])
  let w := s.filter fun i => t i = none
  apply dvd_trans (pow_dvd_pow p hb)
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset w Finset.univ (fun i => b i (t i))
    (Finset.subset_univ _))
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

def phi (p : ℕ) : GaussianInt[X] := X^2 - (C (I^p) * X + 1)

theorem phi_monic (p : ℕ) : (phi p).Monic := by
  unfold phi
  apply monic_X_pow_sub
  compute_degree!

theorem phi_degree (p : ℕ) : (phi p).natDegree = 2 := by
  unfold phi
  compute_degree!

theorem phi_power (hp : p.Prime) (r : ℕ) :
    ∃ Z : GaussianInt[X], ((phi p)^r).comp (X^p) = q^(p*r)+C (p:GaussianInt)*Z := by
  obtain ⟨U,h⟩ := q_fresh hp
  have e : (phi p).comp (X^p) = q^p + C (p:GaussianInt)*U := by
    rw [phi,sub_comp,pow_comp,X_comp,add_comp,mul_comp,C_comp,X_comp,one_comp,h]
    ring
  rw [pow_comp,pow_mul]
  have ht : C (p:GaussianInt) ∣ (phi p).comp (X^p) - q^p := by
    rw [e,add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨Z,hz⟩ := ht.trans (sub_dvd_pow_sub_pow _ _ r)
  exact ⟨Z,by rw [← hz];ring⟩

theorem reduce_powers (m : ℕ) (P V A : GaussianInt[X]) (hm : P.Monic)
    (hd : P.degree ≤ (m:ℕ)) :
    ∃ (a : Fin m → GaussianInt) (B : GaussianInt[X]),
      A.comp V = (∑ i, a i • (V^i.val)) + P.comp V * B := by
  let a (j : Fin m) := (A %ₘ P).coeff j.val
  have e : A %ₘ P = ∑ j, a j • (X^j.val : GaussianInt[X]) := by
    simp only [a,smul_eq_C_mul,C_mul_X_pow_eq_monomial]
    exact (sum_modByMonic_coeff (p:=A) hm hd).symm
  refine ⟨a,(A /ₘ P).comp V,?_⟩
  conv_lhs => rw [← modByMonic_add_div A P,e]
  simp only [add_comp,mul_comp,sum_comp,smul_eq_C_mul,C_comp,pow_comp,X_comp]

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

theorem decompose_q (hp : p.Prime) (e r : ℕ) :
    ∃ (a : Fin (2*r) → GaussianInt) (U V : GaussianInt[X]),
      X^e = C (p:GaussianInt)*U +
        (∑ j, a j • (X^(e%p+p*j.val) : GaussianInt[X])) + q^(p*r)*V := by
  have hd : ((phi p)^r).degree ≤ (↑(2*r:ℕ)) := by
    rw [degree_eq_natDegree ((phi_monic p).pow r).ne_zero,natDegree_pow,phi_degree,mul_comm]
  obtain ⟨a,B,hb⟩ := reduce_powers (2*r) _ (X^p) (X^(e/p)) ((phi_monic p).pow r) hd
  obtain ⟨Z,hz⟩ := phi_power hp r
  rw [pow_comp,X_comp,hz] at hb
  refine ⟨a,X^(e%p)*Z*B,X^(e%p)*B,?_⟩
  calc
    (X^e : GaussianInt[X]) = X^(e%p)*(X^p)^(e/p) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = _ := by
      rw [hb,mul_add,Finset.mul_sum]
      simp only [pow_add,pow_mul,mul_smul_comm]
      ring

theorem high_all (k m : ℕ) (V : GaussianInt[X]) :
    ∃ b : Fin (2*(k-m)) → GaussianInt,
      (q^m * V) %ₘ q^k = ∑ j, b j • high k m j.val := by
  rcases le_total m k with h | h
  · exact high_sum h V
  · refine ⟨0,?_⟩
    simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero]
    rw [modByMonic_eq_zero_iff_dvd (q_monic.pow k)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _

theorem layered_q (hp : p.Prime) (k e r : ℕ) :
    ∃ (a : Fin (2*r) → GaussianInt) (b : Fin (2*(k-p*r)) → GaussianInt)
      (U : GaussianInt[X]), ∀ h,
      (remq k e).coeff h = (p:GaussianInt) * U.coeff h +
        (∑ j, a j * (remq k (e%p+p*j.val)).coeff h) +
        ∑ j, b j * (high k (p*r) j.val).coeff h := by
  obtain ⟨a,U,V,hu⟩ := decompose_q hp e r
  obtain ⟨b,hb⟩ := high_all k (p*r) V
  refine ⟨a,b,U %ₘ q^k,?_⟩
  intro j
  rw [remq,hu,add_modByMonic,hb,add_modByMonic,← smul_eq_C_mul,smul_modByMonic]
  have he : (∑ j, a j • (X^(e%p+p*j.val) : GaussianInt[X])) %ₘ q^k =
      ∑ j, a j • remq k (e%p+p*j.val) := by
    rw [← modByMonicHom_apply,map_sum]
    simp only [map_smul,modByMonicHom_apply,remq]
  rw [he]
  simp only [coeff_add,coeff_smul,smul_eq_mul,finsetSum_coeff]

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

theorem decompose_bin (hp : p.Prime) (e t : ℕ) :
    ∃ (a : Fin t → GaussianInt) (U V : GaussianInt[X]),
      (X+1)^e = C (p:GaussianInt)*U +
        (∑ j, a j • ((X+1)^(e%p)*X^(p*j.val) : GaussianInt[X])) + V*X^(p*t) := by
  have hd : (X^t : GaussianInt[X]).degree ≤ (↑t) := by rw [degree_X_pow]
  obtain ⟨a,B,hb⟩ := reduce_powers t _ (X^p) ((X+1)^(e/p)) (monic_X_pow t) hd
  rw [pow_comp,add_comp,X_comp,one_comp,pow_comp,X_comp] at hb
  obtain ⟨Z,hz⟩ := fresh hp X 1
  rw [one_pow] at hz
  have ht : C (p:GaussianInt) ∣ (X+1)^p - (X^p+1) := by
    rw [hz,add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨W,hw⟩ := ht.trans (sub_dvd_pow_sub_pow _ _ (e/p))
  have hw' := (sub_eq_iff_eq_add.mp hw)
  refine ⟨a,(X+1)^(e%p)*W,(X+1)^(e%p)*B,?_⟩
  calc
    ((X+1)^e : GaussianInt[X]) = (X+1)^(e%p)*((X+1)^p)^(e/p) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = _ := by
      rw [hw',hb,mul_add,mul_add _ (∑ j, a j • ((X^p)^j.val : GaussianInt[X])),Finset.mul_sum]
      simp only [pow_mul,mul_smul_comm]
      ring

def low (p u j : ℕ) : GaussianInt[X] := (X+1)^u * X^(p*j)

theorem layered_bin (hp : p.Prime) (D e t : ℕ) :
    ∃ (a : Fin t → GaussianInt) (b : Fin (D-p*t) → GaussianInt)
      (U : GaussianInt[X]), ∀ h : Fin D,
      (e.choose h.val : GaussianInt) = (p:GaussianInt) * U.coeff h.val +
        (∑ j, a j * (low p (e%p) j.val).coeff h.val) +
        ∑ j, b j * (if h.val = p*t+j.val then 1 else 0) := by
  obtain ⟨a,U,V,hu⟩ := decompose_bin hp e t
  refine ⟨a,fun j => V.coeff j.val,U,?_⟩
  intro h
  have he := congrArg (fun P : GaussianInt[X] => P.coeff h.val) hu
  have e1 : ((X+1:GaussianInt[X])^e).coeff h.val = (e.choose h.val : GaussianInt) := by
    simpa using coeff_X_add_C_pow (1:GaussianInt) e h.val
  rw [← e1,he]
  simp only [coeff_add,coeff_C_mul,finsetSum_coeff,coeff_smul,smul_eq_mul,low,coeff_mul_X_pow']
  congr 1
  split
  next e =>
    let i : Fin (D-p*t) := ⟨h.val-p*t,by omega⟩
    rw [Finset.sum_eq_single i]
    · rw [if_pos (by dsimp [i]; omega),mul_one]
    · intro j _ hne
      rw [if_neg (by intro hx; apply hne; ext; dsimp [i];omega),mul_zero]
    · simp
  next e =>
    symm
    exact Finset.sum_eq_zero (by intro j _; rw [if_neg (by omega),mul_zero])

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

abbrev Local (r t : ℕ) := Fin (2*r) ⊕ Fin t
abbrev Shared (p k D r t : ℕ) := Fin (2*(k-p*r)) ⊕ Fin (D-p*t)

def vector (p k D r t : ℕ) : (ℕ × Local r t) ⊕ Shared p k D r t → Row k D → GaussianInt
  | .inl (u,.inl i) => Sum.elim (fun h => (remq k (u+p*i.val)).coeff h.val) (fun _ => 0)
  | .inl (u,.inr i) => Sum.elim (fun _ => 0) (fun h => (low p u i.val).coeff h.val)
  | .inr (.inl i) => Sum.elim (fun h => (high k (p*r) i.val).coeff h.val) (fun _ => 0)
  | .inr (.inr i) => Sum.elim (fun _ => 0) (fun h => if h.val = p*t+i.val then 1 else 0)

theorem layered_column (hp : p.Prime) (k D r t n : ℕ) (c : GaussianInt) (i : Col l) :
    ∃ (a : Local r t ⊕ Shared p k D r t → GaussianInt) (z : Row k D → GaussianInt),
      ∀ j, mat n l k D c j i = (p:GaussianInt) * z j +
        ∑ w, a w * vector p k D r t (tag (exponent n i % p) w) j := by
  obtain ⟨a,b,U,hq⟩ := layered_q hp k (exponent n i) r
  obtain ⟨g,h,V,hv⟩ := layered_bin hp D (exponent n i) t
  refine ⟨Sum.elim (Sum.elim a (fun j => scalar c i * g j))
    (Sum.elim b (fun j => scalar c i * h j)),
    Sum.elim (fun j => U.coeff j.val) (fun j => scalar c i * V.coeff j.val),?_⟩
  intro j
  cases j with
  | inl j =>
    rw [mat_q,hq]
    simp [Fintype.sum_sum_type,tag,vector]
    ring
  | inr j =>
    rw [mat_bin,hv]
    simp [Fintype.sum_sum_type,tag,vector,mul_add,Finset.mul_sum,mul_assoc]
    ring

def surplus (n p k D r t : ℕ) (s : Finset (Col l)) :=
  s.card - ((s.image fun i => exponent n i % p).card * (2*r+t) + (2*(k-p*r)+(D-p*t)))

theorem surplus_dvd (hp : p.Prime) (r t n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (s : Finset (Col l)) :
    (p:GaussianInt)^surplus n p k D r t s ∣ ((mat n l k D c).submatrix f id).det := by
  choose a z ha using layered_column (l:=l) hp k D r t n c
  have h := mixed_det ((mat n l k D c).submatrix f id) s (fun i => exponent n i % p)
    (p:GaussianInt) (fun w j => vector p k D r t w (f j)) a (fun i j => z i (f j)) (by
      intro i
      funext j
      simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,Finset.sum_apply]
      exact ha i (f j))
  simpa only [Local,Shared,Fintype.card_sum,Fintype.card_fin,surplus] using h

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

section
variable {α : Type} [Fintype α]

def classSize (f : α → ℕ) (j : ℕ) := (Finset.univ.filter fun i => f i = j).card

def excess (f : α → ℕ) (u : ℕ) :=
  ∑ j ∈ Finset.univ.image f, (classSize f j - u)

theorem excess_bound (f : α → ℕ) (u : ℕ) (s : Finset α) :
    s.card - (s.image f).card * u ≤ excess f u := by
  have he : s.card ≤ ∑ j ∈ s.image f, ((classSize f j - u) + u) := by
    conv_lhs => rw [Finset.card_eq_sum_card_image f s]
    apply Finset.sum_le_sum
    intro i _
    have h : (s.filter fun a => f a = i).card ≤ classSize f i :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    omega
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at he
  apply le_trans (Nat.sub_le_iff_le_add.mpr he)
  exact Finset.sum_le_sum_of_subset (Finset.image_mono f (Finset.subset_univ _))

theorem excess_eq (f : α → ℕ) (u : ℕ) :
    ∃ s : Finset α, s.card - (s.image f).card * u = excess f u := by
  let t := (Finset.univ.image f).filter fun j => u < classSize f j
  let s := Finset.univ.filter fun i => f i ∈ t
  have he : excess f u = ∑ j ∈ t, (classSize f j - u) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj he
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => he (Finset.mem_filter.mpr ⟨hj,h⟩))
  have hf : excess f u + t.card*u = s.card := by
    rw [he,← smul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    rw [show s.card = ∑ j ∈ t, classSize f j from
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ t f).symm]
    exact Finset.sum_congr rfl fun _ hj => Nat.sub_add_cancel (Finset.mem_filter.mp hj).2.le
  have hu : s.image f ⊆ t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hi).2
  refine ⟨s,le_antisymm (excess_bound f u s) ?_⟩
  have := Nat.mul_le_mul_right u (Finset.card_le_card hu)
  omega

end

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

def value (n l p k D r t : ℕ) :=
  excess (fun i : Col l => exponent n i % p) (2*r+t) - (2*(k-p*r)+(D-p*t))

theorem value_dvd (hp : p.Prime) (r t n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^value n l p k D r t ∣ ((mat n l k D c).submatrix f id).det := by
  obtain ⟨s,h⟩ := excess_eq (fun i : Col l => exponent n i % p) (2*r+t)
  rw [value,← h,Nat.sub_sub]
  exact surplus_dvd hp r t n c f s

abbrev Cut (k D : ℕ) := Fin (k+2) × Fin (D+2)

def best (n l p k D : ℕ) :=
  (Finset.univ : Finset (Cut k D)).sup fun j => value n l p k D j.1 j.2

theorem best_dvd (hp : p.Prime) (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^best n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Cut k D)) Finset.univ_nonempty (fun j => value n l p k D j.1 j.2)
  rw [best,hu]
  exact value_dvd hp _ _ _ _ _

theorem best_lower (hr : r ≤ k+1) (ht : t ≤ D+1) (n l p : ℕ) :
    value n l p k D r t ≤ best n l p k D := by
  let z : Cut k D := (⟨r,by omega⟩,⟨t,by omega⟩)
  exact Finset.le_sup (f := fun j : Cut k D => value n l p k D j.1 j.2) (Finset.mem_univ z)

theorem gain_eq (n l p : ℕ) :
    gain n l p = excess (fun i : Col l => exponent n i % p) 3 := by
  unfold gain
  apply le_antisymm
  · apply Finset.sup_le
    intro s _
    exact excess_bound _ _ s
  · obtain ⟨s,hs⟩ := excess_eq (fun i : Col l => exponent n i % p) 3
    rw [← hs]
    exact Finset.le_sup (f:=loss n p) (Finset.mem_univ s)

theorem basic (n l p k D : ℕ) :
    min p (l-p-distN n (2*p)) - (2*(k-p)+(D-p)) ≤ best n l p k D := by
  have h := gain_lower n l p
  rw [gain_eq] at h
  apply le_trans _ (best_lower (r:=1) (t:=1) (by omega) (by omega) n l p)
  simp only [value,mul_one]
  exact Nat.sub_le_sub_right h _

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

def strength (n l p k D : ℕ) :=
  max (best n l p k D) (if p ≤ k then periodGain n l p k D else 0)

def divisor (n l k D : ℕ) : ℕ :=
  ∏ p ∈ primes n l, p ^ strength n l p k D

theorem strength_dvd (hp : p.Prime) (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^strength n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  unfold strength
  rcases le_total (best n l p k D) (if p ≤ k then periodGain n l p k D else 0) with h|h
  · rw [max_eq_right h]
    split
    · exact period_dvd hp (by assumption) _ _ _
    · simp
  · rw [max_eq_left h]
    exact best_dvd hp _ _ _

theorem dominates (n l p k D : ℕ) : fullGain n l p k D ≤ strength n l p k D := by
  unfold fullGain strength
  apply max_le_max _ le_rfl
  split
  next eq =>
    refine le_trans ?_ (best_lower (r:=1) (t:=1) (by omega) (by omega) n l p)
    simp [gain_eq,value,Nat.sub_eq_zero_of_le eq.1,Nat.sub_eq_zero_of_le eq.2]
  next => exact Nat.zero_le _

theorem factor_le (n l k D : ℕ) : PrimeFactor.factor n l k D ≤ divisor n l k D := by
  apply Finset.prod_le_prod'
  intro p h
  have hp := (Finset.mem_filter.mp h).2.1
  exact Nat.pow_le_pow_right hp.pos (dominates n l p k D)

open OMA.A274721.Interpolation.Shifted (charge)

theorem joint (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (17:GaussianInt)^charge l r (selected f).card * (divisor n l k D : GaussianInt) ∣
      ((mat n l k D (J^r*c)).submatrix f id).det := by
  have hp {p : ℕ} (h : p ∈ primes n l) := (Finset.mem_filter.mp h).2
  simp only [divisor,Nat.cast_prod,Nat.cast_pow]
  apply IsCoprime.mul_dvd _ (Shifted.det_factor n r c f)
  · apply Finset.prod_dvd_of_coprime
    · intro p hp' b hb ne
      exact (cop (hp hp').1 (hp hb).1 ne).pow
    · intro p h
      exact strength_dvd (hp h).1 n (J^r*c) f
  · apply IsCoprime.prod_right
    intro p h
    have e := cop (by decide : Nat.Prime 17) (hp h).1 (hp h).2.symm
    norm_num at e
    exact e.pow

theorem minor_lower (n r : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (ne : ((mat n l k D (J^r*c)).submatrix f id).det ≠ 0) :
    (17:ℝ)^charge l r (selected f).card * (divisor n l k D:ℝ) ≤
      mag ((mat n l k D (J^r*c)).submatrix f id).det := by
  obtain ⟨a,ha⟩ := joint n r c f
  have na : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    exact ne ha
  rw [ha,mag_mul,mag_mul]
  have e (m : ℕ) : mag (m:GaussianInt) = (m:ℝ) := by
    simp [mag]
  have g (m : ℕ) : mag (17^m) = (17:ℝ)^m := by
    simpa using e (17^m)
  rw [g,e]
  exact le_mul_of_one_le_right (by positivity) (mag_lb na)

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

open OMA.A274721.Interpolation.Shifted (charge)
variable {s : ℕ}
def cost (s r : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (17:ℝ)^charge l r (selected f).card * (divisor s l k D:ℝ) *
    (Real.sqrt 17 ^ s)^(selected f).card

theorem necessary (e : Exception n) (eq : s+r=n)
    (hl : 0 < l) (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (hc : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, cost s r f ≤ Shifted.bound s n f := by
  obtain ⟨c,h⟩ := (criterion e.1).mp e
  have ht : J^s*(J^r*c) = J^n*c := by rw [← mul_assoc,← pow_add,eq]
  have hi : (J^s*(J^r*c)).im = -1 := by rw [ht]; exact h.1
  have hn : ‖ι (J^s*(J^r*c))‖ ≤ (5:ℝ)^n := by rw [ht]; exact length_bound h e.1
  have ne : J^r*c ≠ 0 := by intro he; simp [he] at hi
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj ne hl hls hk hd hc)
  refine ⟨f,le_trans ?_ (Shifted.minor_upper f hi hn)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact minor_lower s r c f hf

def Sufficient (n s r l k D : ℕ) : Prop :=
  s+r=n ∧ 0 < l ∧ l ≤ s ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, Shifted.bound s n f < cost s r f

open OMA.S_oeis_a274721

theorem from_layers (cover : ∀ n : ℕ, 105000000 < n → ∃ s r l k D, Sufficient n s r l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨s,r,l,k,D,eq,hl,hls,hk,hd,hc,h⟩ := cover n (exception_large e)
  obtain ⟨f,hf⟩ := necessary e eq hl hls hk hd hc
  exact (h f).not_ge hf

end
end OMA.A274721.Interpolation.Layers

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem cross_dvd {P F G A B T : ℂ[X]} (h : P ∣ A + T * B) (g : P ∣ F + T * G) :
    P ∣ A*G-B*F := by
  have he : A*G-B*F = (A+T*B)*G-B*(F+T*G) := by ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right g _)

def Fits (n k D : ℕ) (u : ℂ) (A B : ℂ[X]) :=
  (q.map ι)^k ∣ A + X^n * B ∧ (X-C α)^D ∣ A + C u * X^n * B

theorem same {A B F G : ℂ[X]} {u : ℂ} (hk : 2*k+D+2 = 2*l)
    (ha : A.natDegree+1 < l) (hb : B.natDegree+1 < l)
    (hf : F.natDegree < l) (hg : G.natDegree < l)
    (hx : Fits n k D u A B) (hy : Fits n k D u F G) : A*G = B*F := by
  let v : ℂ := ↑(Real.sqrt 3)
  have hu : v^2 = 3 := by unfold v; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hv : (-v)^2 = 3 := by rw [neg_sq,hu]
  have ne : zeta v ≠ zeta (-v) := by
    intro e
    have t : v = 0 := by unfold zeta at e; linear_combination e
    rw [t] at hu
    norm_num at hu
  have e := cross_dvd hx.1 hy.1
  apply sub_eq_zero.mp
  apply three_roots ne (zeta_ne_alpha hu) (zeta_ne_alpha hv)
    ((pow_dvd_pow_of_dvd (roots_zeta hu) k).trans e)
    ((pow_dvd_pow_of_dvd (roots_zeta hv) k).trans e) (cross_dvd hx.2 hy.2)
  exact (natDegree_sub_le _ _).trans_lt (max_lt
    ((natDegree_mul_le).trans_lt (by omega)) ((natDegree_mul_le).trans_lt (by omega)))

theorem companion {A B F G : ℂ[X]} (ha : A ≠ 0) (hb : B.natDegree ≤ A.natDegree)
    (he : A*G = B*F) : G.natDegree ≤ F.natDegree := by
  by_cases hg : G = 0
  · simp [hg]
  have h := natDegree_mul_le (p:=B) (q:=F)
  rw [← he,natDegree_mul ha hg] at h
  omega

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

def fstP (v : Col l → ℂ) := block (fun i => v (.inl i))
def sndP (v : Col l → ℂ) := block (fun i => v (.inr i))

theorem blocks_zero {v : Col l → ℂ} (h : fstP v = 0 ∧ sndP v = 0) : v = 0 := by
  funext i
  cases i with
  | inl j =>
    have t := block_coeff (fun i => v (.inl i)) j
    rw [← t,show block _ = 0 from h.1,coeff_zero]
    rfl
  | inr j =>
    have t := block_coeff (fun i => v (.inr i)) j
    rw [← t,show block _ = 0 from h.2,coeff_zero]
    rfl

theorem degree_drop {P : ℂ[X]} (hl : 1 < l) (h : P.natDegree < l)
    (he : P.coeff (l-1) = 0) : P.natDegree < l-1 := by
  by_contra! hc
  have e : P.natDegree = l-1 := by omega
  rw [← e,coeff_natDegree,leadingCoeff_eq_zero] at he
  simp [he] at e
  omega

theorem fits_of_kernel (hc : c ≠ 0) (hk : 0 < k)
    (v : Col l → ℂ) (hv : ((mat n l k D c).map ι).mulVec v = 0) :
    Fits n k D (twist n c) (fstP v) (sndP v) := by
  constructor
  · apply blocks_dvd hk
    intro j
    rw [remBlock_coeff,remBlock_coeff]
    have e := congrFun hv (.inl j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e
  · apply jets_dvd hc
    intro j
    have e := congrFun hv (.inr j)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at e
    exact e

theorem vanish (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2 = 2*l) (v : Col l → ℂ)
    (hv : Fits n k D (twist n c) (fstP v) (sndP v))
    (hf : (fstP v).natDegree < l-2) (hg : (sndP v).natDegree < l-2) : v = 0 := by
  apply blocks_zero
  exact inject_q (twist_ne n hc) (by omega : l-2 ≤ n) hf hg hk hd (by omega) hv.1 hv.2

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem control (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2 = 2*l) :
    ∃ i j : Col l, ∀ v, ((mat n l k D c).map ι).mulVec v = 0 →
      v i = 0 → v j = 0 → v = 0 := by
  have h3 : 3 ≤ l := by omega
  let u : Fin l := ⟨l-1,by omega⟩
  let w : Fin l := ⟨l-2,by omega⟩
  have fb (v : Col l → ℂ) : (fstP v).natDegree < l := block_deg _ (by omega)
  have gb (v : Col l → ℂ) : (sndP v).natDegree < l := block_deg _ (by omega)
  have fd (v : Col l → ℂ) (hv : v (.inl u) = 0) : (fstP v).natDegree < l-1 :=
    degree_drop (by omega) (fb v) ((block_coeff _ u).trans hv)
  have gd (v : Col l → ℂ) (hv : v (.inr u) = 0) : (sndP v).natDegree < l-1 :=
    degree_drop (by omega) (gb v) ((block_coeff _ u).trans hv)
  by_cases h : ∀ v, ((mat n l k D c).map ι).mulVec v = 0 →
      v (.inl u) = 0 → v (.inr u) = 0 → v = 0
  · exact ⟨_,_,h⟩
  push Not at h
  obtain ⟨x,hx,hf,hg,hne⟩ := h
  have xfit := fits_of_kernel hc hk x hx
  have h1 := fd x hf
  have h2 := gd x hg
  have alt : (fstP x ≠ 0 ∧ (sndP x).natDegree ≤ (fstP x).natDegree) ∨
      (sndP x ≠ 0 ∧ (fstP x).natDegree ≤ (sndP x).natDegree) := by
    by_cases ef : fstP x = 0
    · exact Or.inr ⟨fun eg => hne (blocks_zero ⟨ef,eg⟩),by simp [ef]⟩
    rcases le_or_gt (sndP x).natDegree (fstP x).natDegree with ho|ho
    · exact Or.inl ⟨ef,ho⟩
    · exact Or.inr ⟨by intro eg; simp [eg] at ho, ho.le⟩
  rcases alt with ⟨hn,ht⟩|⟨hn,ht⟩
  · refine ⟨.inl u,.inl w,?_⟩
    intro v hv hu hw
    have vf := fits_of_kernel hc hk v hv
    have e := same he (by omega) (by omega) (fb v) (gb v) xfit vf
    have ht' : (fstP v).natDegree < l-2 :=
      degree_drop (l:=l-1) (by omega) (fd v hu) ((block_coeff _ w).trans hw)
    exact vanish hc hk hd hl he v vf ht' ((companion hn ht e).trans_lt ht')
  · refine ⟨.inr u,.inr w,?_⟩
    intro v hv hu hw
    have vf := fits_of_kernel hc hk v hv
    have e := same he (by omega) (by omega) (fb v) (gb v) xfit vf
    have ht' : (sndP v).natDegree < l-2 :=
      degree_drop (l:=l-1) (by omega) (gd v hu) ((block_coeff _ w).trans hw)
    exact vanish hc hk hd hl he v vf ((companion hn ht e.symm).trans_lt ht') ht'

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem independent {m r : Type} [Fintype m] [Fintype r] (A : Matrix r m ℂ)
    (hc : Fintype.card r + 2 = Fintype.card m)
    (h : ∃ i j : m, ∀ v, A.mulVec v = 0 → v i = 0 → v j = 0 → v = 0) :
    LinearIndependent ℂ A.row := by
  obtain ⟨i,j,hij⟩ := h
  let K := LinearMap.ker A.mulVecLin
  let f : K →ₗ[ℂ] ℂ × ℂ :=
    ((LinearMap.proj i).prod (LinearMap.proj j)).comp K.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    have h1 : v.val i = 0 := congrArg Prod.fst hv
    have h2 : v.val j = 0 := congrArg Prod.snd hv
    exact Subtype.ext (hij _ v.property h1 h2)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod,Module.finrank_self] at hle
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  rw [linearIndependent_iff_card_le_finrank_span,Set.finrank,← Matrix.rank_eq_finrank_span_row]
  change Fintype.card r ≤ Module.finrank ℂ (LinearMap.range A.mulVecLin)
  unfold K at hle
  omega

theorem full_rows (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2 = 2*l) :
    LinearIndependent ℂ ((mat n l k D c).map ι).row := by
  apply independent _ _ (control hc hk hd hl he)
  simp [Row,Col]
  omega

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem minor_extending {m r u : Type} [Fintype m] [DecidableEq m] [Fintype r]
    (A : Matrix r m GaussianInt) (e : u ↪ r)
    (hi : ∀ v, (A.map ι).mulVec v = 0 → v = 0)
    (hl : LinearIndependent ℂ ((A.map ι).row ∘ e)) :
    ∃ f : m ↪ r, Set.range e ⊆ Set.range f ∧ (A.submatrix f id).det ≠ 0 := by
  classical
  let B := A.map ι
  have inj : Function.Injective B.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply hi
    rw [Matrix.mulVec_sub,show (A.map ι).mulVec x = _ from h,sub_self]
  have hs : LinearIndepOn ℂ B.row (Set.range e) :=
    (linearIndepOn_range_iff e.injective _).mpr hl
  let sub := Set.subset_univ (Set.range e)
  let S := hs.extend sub
  have hS : Set.range e ⊆ S := hs.subset_extend sub
  have li : LinearIndependent ℂ (B.row ∘ (Subtype.val : S → r)) :=
    hs.linearIndepOn_extend sub
  have H : Submodule.span ℂ (Set.range (B.row ∘ (Subtype.val : S → r))) =
      Submodule.span ℂ (Set.range B.row) := by
    rw [Set.range_comp,Subtype.range_coe]
    simpa using hs.span_image_extend_eq_span_image sub
  have cc : Fintype.card m = Fintype.card S := by
    rw [← finrank_span_eq_card li,H,← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card (Matrix.mulVec_injective_iff.mp inj)]
  let f := Fintype.equivOfCardEq cc
  let g : m ↪ r := ⟨Subtype.val ∘ f,Subtype.val_injective.comp f.injective⟩
  have t : IsUnit (B.submatrix g id) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (li.comp f f.injective)
  have b := (Matrix.isUnit_iff_isUnit_det _).mp t
  refine ⟨g,?_,fun z => b.ne_zero ?_⟩
  · intro j hj
    obtain ⟨i,h⟩ := f.surjective (⟨j,hS hj⟩ : S)
    exact ⟨i,congrArg Subtype.val h⟩
  · have a := congrArg ι z
    rw [RingHom.map_det,map_zero] at a
    exact a

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

def keep (k D : ℕ) : Row k D ↪ Row k (D+4) :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    ⟨fun i => ⟨i.val,by omega⟩, by intro i j e; exact Fin.ext (congrArg (@Fin.val (D+4)) e)⟩

theorem nonzero_minor (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < D) (hl : l ≤ n)
    (he : 2*k+D+2=2*l) :
    ∃ f : Col l ↪ Row k (D+4), Set.range (keep k D) ⊆ Set.range f ∧
      ((mat n l k (D+4) c).submatrix f id).det ≠ 0 := by
  apply minor_extending _ (keep k D) (mat_inj hc (by omega) hl hk (by omega) (by omega))
  have eq : (((mat n l k (D+4) c).map ι).row ∘ keep k D) =
      ((mat n l k D c).map ι).row := by
    funext j i
    cases j <;> cases i <;> rfl
  rw [eq]
  exact full_rows hc hk hd hl he

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem selected_card {f : Col l ↪ Row k (D+4)}
    (hs : Set.range (keep k D) ⊆ Set.range f) (he : 2*k+D+2=2*l) :
    (selected f).card = D+2 := by
  let T := Finset.univ.filter (fun i => ¬ weighted (f i) = true)
  have h : T.image f = Finset.univ.image (Sum.inl : Fin (2*k) → Row k (D+4)) := by
    ext j
    simp only [T,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    cases j with
    | inl j =>
      obtain ⟨i,hi⟩ := hs (show Sum.inl j ∈ Set.range (keep k D) from ⟨Sum.inl j,rfl⟩)
      exact iff_of_true ⟨i,by rw [hi]; exact Bool.false_ne_true,hi⟩ ⟨j,rfl⟩
    | inr j =>
      constructor
      · rintro ⟨i,h,hj⟩
        rw [hj] at h
        exact (h rfl).elim
      · rintro ⟨i,h⟩
        contradiction
  have ht : T.card = 2*k := by
    rw [← Finset.card_image_of_injective T f.injective,h,
      Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ,Fintype.card_fin]
  have hh : (selected f).card + T.card = Fintype.card (Col l) :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) _ |>.trans Finset.card_univ
  rw [ht] at hh
  simp only [Col,Fintype.card_sum,Fintype.card_fin] at hh
  omega

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

open OMA.A274721.Interpolation.Shifted (charge)
open OMA.A274721.Interpolation.Layers (divisor minor_lower)
variable {r : ℕ}

def cost (s r l k D : ℕ) : ℝ :=
  (17:ℝ)^charge l r (D+2) * (divisor s l k (D+4):ℝ) *
    (Real.sqrt 17 ^ s)^(D+2)

theorem necessary (e : Exception n) (eq : s+r=n)
    (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (he : 2*k+D+2=2*l) :
    ∃ f : Col l ↪ Row k (D+4), Set.range (keep k D) ⊆ Set.range f ∧
      cost s r l k D ≤ Shifted.bound s n f := by
  obtain ⟨c,h⟩ := (criterion e.1).mp e
  have ht : J^s*(J^r*c) = J^n*c := by rw [← mul_assoc,← pow_add,eq]
  have hi : (J^s*(J^r*c)).im = -1 := by rw [ht]; exact h.1
  have hn : ‖ι (J^s*(J^r*c))‖ ≤ (5:ℝ)^n := by rw [ht]; exact length_bound h e.1
  have ne : J^r*c ≠ 0 := by intro he; simp [he] at hi
  obtain ⟨f,hs,hf⟩ := nonzero_minor ne hk hd hls he
  refine ⟨f,hs,le_trans ?_ (Shifted.minor_upper f hi hn)⟩
  rw [cost,← selected_card hs he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact minor_lower s r c f hf

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

def last (k D : ℕ) : Fin 4 ↪ Row k (D+4) where
  toFun j := .inr ⟨D+j.val,by omega⟩
  inj' := by
    intro i j h
    have a := congrArg (@Fin.val (D+4)) (Sum.inr.inj h)
    exact Fin.ext (Nat.add_left_cancel a)

def rows (k D : ℕ) (t : Finset (Fin 4)) : Set (Row k (D+4)) :=
  Set.range (keep k D) ∪ last k D '' (↑t : Set (Fin 4))

theorem rows_card (k D : ℕ) (t : Finset (Fin 4)) :
    (rows k D t).ncard = 2*k+D+t.card := by
  have hd : Disjoint (Set.range (keep k D)) (last k D '' (↑t : Set (Fin 4))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,_,h⟩
    cases i with
    | inl i => contradiction
    | inr i =>
      have a : D+j.val = i.val := congrArg (@Fin.val (D+4)) (Sum.inr.inj h)
      omega
  rw [rows,Set.ncard_union_eq hd,Set.ncard_range_of_injective (keep k D).injective,
    Set.ncard_image_of_injective _ (last k D).injective,Set.ncard_coe_finset]
  simp [Row,Nat.card_eq_fintype_card]

def choices : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2

theorem choices_card : choices.card = 6 := by
  rw [choices,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  decide

theorem classify {f : Col l ↪ Row k (D+4)}
    (hs : Set.range (keep k D) ⊆ Set.range f) (he : 2*k+D+2=2*l) :
    ∃ t ∈ choices, Set.range f = rows k D t := by
  classical
  let t := Finset.univ.filter fun i : Fin 4 => last k D i ∈ Set.range f
  have ht : ∀ i, i ∈ t ↔ last k D i ∈ Set.range f := by simp [t]
  have eq : Set.range f = rows k D t := by
    apply Set.Subset.antisymm _ (Set.union_subset hs ?_)
    · rintro (i|j) h
      · exact Or.inl ⟨Sum.inl i,rfl⟩
      by_cases hj : j.val < D
      · exact Or.inl ⟨Sum.inr ⟨j.val,hj⟩,rfl⟩
      let i : Fin 4 := ⟨j.val-D,by omega⟩
      have hi : last k D i = Sum.inr j := congrArg Sum.inr (Fin.ext (Nat.add_sub_of_le (by omega)))
      exact Or.inr ⟨i,(ht i).mpr (hi.symm ▸ h),hi⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact (ht i).mp hi
  refine ⟨t,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,eq⟩
  have e := congrArg Set.ncard eq
  rw [rows_card,Set.ncard_range_of_injective f.injective,Nat.card_eq_fintype_card] at e
  simp only [Col,Fintype.card_sum,Fintype.card_fin] at e
  omega

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

theorem signed {f g : Col l ↪ Row k D} (h : Set.range f = Set.range g) (s : ℕ) :
    minorPoly s f = minorPoly s g ∨ minorPoly s f = -minorPoly s g := by
  let a := Equiv.ofInjective f f.injective
  let b := Equiv.ofInjective g g.injective
  let u := a.trans (Equiv.setCongr h)
  let σ := u.trans b.symm
  have e : (g : Col l → Row k D) ∘ σ = f := by
    funext i
    exact congrArg Subtype.val (b.apply_symm_apply (u i))
  have q := Matrix.det_permute σ ((model s l k D).submatrix g id)
  rw [Matrix.submatrix_submatrix,e,Function.id_comp] at q
  unfold minorPoly
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t
  · left
    simpa [t] using q
  · right
    simpa [t] using q

theorem bound_eq {f g : Col l ↪ Row k (D+4)} (hs : Set.range (keep k D) ⊆ Set.range f)
    (he : 2*k+D+2=2*l) (h : Set.range f = Set.range g) (s n : ℕ) :
    Shifted.bound s n f = Shifted.bound s n g := by
  have hg : Set.range (keep k D) ⊆ Set.range g := h ▸ hs
  rw [Shifted.bound,Shifted.bound,selected_card hs he,selected_card hg he]
  rcases signed h s with e|e
  · rw [e]
  · simp [e,weight]

end
end OMA.A274721.Interpolation.Prefix

namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

open scoped Classical

def pick {t : Finset (Fin 4)} (he : 2*k+D+2=2*l) (ht : t ∈ choices) :
    Col l ↪ Row k (D+4) :=
  let h : Fintype.card (Col l) = Fintype.card (rows k D t) := by
    rw [← Nat.card_eq_fintype_card (α := ↥(rows k D t)),Nat.card_coe_set_eq]
    rw [rows_card,(Finset.mem_powersetCard.mp ht).2,he]
    simp [Col,two_mul]
  (Fintype.equivOfCardEq h).toEmbedding.trans (Function.Embedding.subtype _)

theorem pick_range {t : Finset (Fin 4)} (he : 2*k+D+2=2*l) (ht : t ∈ choices) :
    Set.range (pick he ht) = rows k D t := by
  unfold pick
  generalize_proofs hc
  let e := Fintype.equivOfCardEq hc
  change Set.range ((Subtype.val : rows k D t → _) ∘ e) = _
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_coe]

variable {r : ℕ}

theorem one_of_six (e : Exception n) (eq : s+r=n)
    (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (he : 2*k+D+2=2*l) :
    ∃ t, ∃ ht : t ∈ choices, cost s r l k D ≤ Shifted.bound s n (pick he ht) := by
  obtain ⟨f,hs,hf⟩ := necessary e eq hls hk hd he
  obtain ⟨t,ht,h⟩ := classify hs he
  exact ⟨t,ht,hf.trans_eq (bound_eq hs he (h.trans (pick_range he ht).symm) s n)⟩

def Sufficient (n s r l k D : ℕ) : Prop :=
  s+r=n ∧ l ≤ s ∧ 0 < k ∧ 0 < D ∧ ∃ he : 2*k+D+2=2*l,
    ∀ t, ∀ ht : t ∈ choices, Shifted.bound s n (pick he ht) < cost s r l k D

open OMA.S_oeis_a274721

theorem from_six (cover : ∀ n : ℕ, 105000000 < n → ∃ s r l k D, Sufficient n s r l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨s,r,l,k,D,eq,hls,hk,hd,he,h⟩ := cover n (exception_large e)
  obtain ⟨t,ht,hf⟩ := one_of_six e eq hls hk hd he
  exact (h t ht).not_ge hf

end
end OMA.A274721.Interpolation.Prefix
#print axioms OMA.A274721.f_zero
#print axioms OMA.A274721.f_pascal
#print axioms OMA.A274721.f_rec
#print axioms OMA.A274721.tr_lin
#print axioms OMA.A274721.u_rec
#print axioms OMA.A274721.tr_rec
#print axioms OMA.A274721.tr_no_pair
#print axioms OMA.A274721.tr_u_dvd
#print axioms OMA.A274721.tr_v_dvd
#print axioms OMA.A274721.tr_pascal
#print axioms OMA.A274721.tr_constant
#print axioms OMA.A274721.mag_mul
#print axioms OMA.A274721.mag_sub
#print axioms OMA.A274721.mag_sq
#print axioms OMA.A274721.mag_lb
#print axioms OMA.A274721.f_bound
#print axioms OMA.A274721.tr_f_bound
#print axioms OMA.A274721.tr_u_neg
#print axioms OMA.A274721.tr_u_bound
#print axioms OMA.A274721.weights_rec
#print axioms OMA.A274721.weights_dvd
#print axioms OMA.A274721.weights_bound
#print axioms OMA.A274721.rates
#print axioms OMA.A274721.no_small_pair
#print axioms OMA.A274721.div_A
#print axioms OMA.A274721.div_B
#print axioms OMA.A274721.mag_A
#print axioms OMA.A274721.mag_B
#print axioms OMA.A274721.exclude_signed
#print axioms OMA.A274721.tail13
#print axioms OMA.A274721.possible_prime
#print axioms OMA.A274721.max_witness
#print axioms OMA.A274721.eligible
#print axioms OMA.A274721.root_sum
#print axioms OMA.A274721.root_exists
#print axioms OMA.A274721.first_root
#print axioms OMA.A274721.mate_five
#print axioms OMA.A274721.limit_spec
#print axioms OMA.A274721.exact_five
#print axioms OMA.A274721.least_properties
#print axioms OMA.A274721.from_five
#print axioms OMA.A274721.checks_sound
#print axioms OMA.A274721.exclude13
#print axioms OMA.A274721.small17
#print axioms OMA.A274721.reduction
#print axioms OMA.A274721.margin_nat
#print axioms OMA.A274721.margin
#print axioms OMA.A274721.oriented
#print axioms OMA.A274721.oriented_dvd
#print axioms OMA.A274721.oriented_bound
#print axioms OMA.A274721.oriented_zero
#print axioms OMA.A274721.mag_sub_I
#print axioms OMA.A274721.mag_add_I
#print axioms OMA.A274721.nonzero_plus
#print axioms OMA.A274721.single_identity
#print axioms OMA.A274721.single_nonzero
#print axioms OMA.A274721.parameters
#print axioms OMA.A274721.separated17
#print axioms OMA.A274721.unique17
#print axioms OMA.A274721.exception17
#print axioms OMA.A274721.at_most_one
#print axioms OMA.A274721.total_eq
#print axioms OMA.A274721.square_columns
#print axioms OMA.A274721.block_root
#print axioms OMA.A274721.block_size
#print axioms OMA.A274721.prefix_ok
#print axioms OMA.A274721.block_range
#print axioms OMA.A274721.testBalanced
#print axioms OMA.A274721.initial
#print axioms OMA.A274721.exception_large
#print axioms OMA.A274721.verified
#print axioms OMA.A274721.limit_min
#print axioms OMA.A274721.limit_eq
#print axioms OMA.A274721.eligible17
#print axioms OMA.A274721.exception_iff_short
#print axioms OMA.A274721.norm_power
#print axioms OMA.A274721.norm_quot
#print axioms OMA.A274721.criterion
#print axioms OMA.A274721.bezout_criterion
#print axioms OMA.A274721.PellAux.norm_sq_pow
#print axioms OMA.A274721.PellAux.im_dvd
#print axioms OMA.A274721.PellAux.growth
#print axioms OMA.A274721.PellAux.scalar_real
#print axioms OMA.A274721.PellAux.diff_dvd
#print axioms OMA.A274721.PellAux.scalar_index
#print axioms OMA.A274721.PellAux.first_terms
#print axioms OMA.A274721.PellAux.prime_step
#print axioms OMA.A274721.PellAux.index_bound
#print axioms OMA.A274721.PellAux.coe_power
#print axioms OMA.A274721.PellAux.generator
#print axioms OMA.A274721.PellAux.Reduced.pos
#print axioms OMA.A274721.PellAux.Reduced.digit_bounds
#print axioms OMA.A274721.PellAux.Reduced.nxt_eq
#print axioms OMA.A274721.PellAux.Reduced.nxt_bounds
#print axioms OMA.A274721.PellAux.Reduced.nxt_dvd
#print axioms OMA.A274721.PellAux.Reduced.den_eq
#print axioms OMA.A274721.PellAux.Reduced.den_bounds
#print axioms OMA.A274721.PellAux.Reduced.unique
#print axioms OMA.A274721.PellAux.Reduced.digit_unique
#print axioms OMA.A274721.PellAux.Reduced.step_inj
#print axioms OMA.A274721.PellAux.Reduced.code_inj
#print axioms OMA.A274721.PellAux.Reduced.returns
#print axioms OMA.A274721.PellAux.Reduced.advance
#print axioms OMA.A274721.PellAux.Reduced.orbit
#print axioms OMA.A274721.PellAux.Reduced.fund_bound
#print axioms OMA.A274721.PellAux.lucas_eq
#print axioms OMA.A274721.PellAux.tiny_rank
#print axioms OMA.A274721.PellAux.lucas_small
#print axioms OMA.A274721.PellAux.rank_three_dvd
#print axioms OMA.A274721.PellAux.rank_three
#print axioms OMA.A274721.PellAux.not17
#print axioms OMA.A274721.PellAux.no17pell
#print axioms OMA.A274721.PellAux.not17power
#print axioms OMA.A274721.PellAux.exact_index
#print axioms OMA.A274721.PellAux.fundamental
#print axioms OMA.A274721.PellAux.pell_bound
#print axioms OMA.A274721.PellAux.cofactor_bound
#print axioms OMA.A274721.PellAux.numeric_bound
#print axioms OMA.A274721.Weight.split_mod
#print axioms OMA.A274721.Weight.enc
#print axioms OMA.A274721.Weight.same
#print axioms OMA.A274721.Weight.triple_inj
#print axioms OMA.A274721.Weight.in_box
#print axioms OMA.A274721.Weight.log_aux
#print axioms OMA.A274721.Weight.sum_cost_aux
#print axioms OMA.A274721.Weight.fee_total
#print axioms OMA.A274721.Weight.step_cost
#print axioms OMA.A274721.Weight.first_period
#print axioms OMA.A274721.Weight.orbit_cost
#print axioms OMA.A274721.Weight.short_unit
#print axioms OMA.A274721.Weight.height
#print axioms OMA.A274721.Weight.log17
#print axioms OMA.A274721.Weight.logB
#print axioms OMA.A274721.Weight.cofactor
#print axioms OMA.A274721.exceptional_cofactor
#print axioms OMA.A274721.KernelBound.shrink_pow
#print axioms OMA.A274721.KernelBound.not_double
#print axioms OMA.A274721.KernelBound.drop_factor
#print axioms OMA.A274721.KernelBound.prime_factor_bound
#print axioms OMA.A274721.KernelBound.long_power
#print axioms OMA.A274721.KernelBound.no_power
#print axioms OMA.A274721.KernelBound.minimal
#print axioms OMA.A274721.KernelBound.short_enough
#print axioms OMA.A274721.KernelBound.gcd_small
#print axioms OMA.A274721.KernelBound.first_coord
#print axioms OMA.A274721.KernelBound.smaller_fee
#print axioms OMA.A274721.KernelBound.small_unit
#print axioms OMA.A274721.KernelBound.squarefree_height
#print axioms OMA.A274721.KernelBound.squarefree_large
#print axioms OMA.A274721.exceptional_squarefree
#print axioms OMA.A274721.Quality.block_power
#print axioms OMA.A274721.Quality.quality_base
#print axioms OMA.A274721.Quality.rad_bound
#print axioms OMA.A274721.Quality.high
#print axioms OMA.A274721.exceptional_quality
#print axioms OMA.A274721.from_quality
#print axioms OMA.A274721.cancel_two
#print axioms OMA.A274721.pell_criterion
#print axioms OMA.A274721.Interpolation.theta_coeff
#print axioms OMA.A274721.Interpolation.theta_le
#print axioms OMA.A274721.Interpolation.wr_le
#print axioms OMA.A274721.Interpolation.wr_ne
#print axioms OMA.A274721.Interpolation.theta_shift
#print axioms OMA.A274721.Interpolation.wr_id
#print axioms OMA.A274721.Interpolation.theta_dvd
#print axioms OMA.A274721.Interpolation.wr_dvd
#print axioms OMA.A274721.Interpolation.three_roots
#print axioms OMA.A274721.Interpolation.strip_shift
#print axioms OMA.A274721.Interpolation.interpolation
#print axioms OMA.A274721.Interpolation.q_monic
#print axioms OMA.A274721.Interpolation.q_deg
#print axioms OMA.A274721.Interpolation.pi_star
#print axioms OMA.A274721.Interpolation.pi_ne
#print axioms OMA.A274721.Interpolation.pibar_ne
#print axioms OMA.A274721.Interpolation.alpha_ne
#print axioms OMA.A274721.Interpolation.map_I
#print axioms OMA.A274721.Interpolation.map_q
#print axioms OMA.A274721.Interpolation.roots_zeta
#print axioms OMA.A274721.Interpolation.q_alpha
#print axioms OMA.A274721.Interpolation.zeta_ne
#print axioms OMA.A274721.Interpolation.zeta_ne_alpha
#print axioms OMA.A274721.Interpolation.inject_q
#print axioms OMA.A274721.Interpolation.block_deg
#print axioms OMA.A274721.Interpolation.block_coeff
#print axioms OMA.A274721.Interpolation.minor_exists
#print axioms OMA.A274721.Interpolation.remq_deg
#print axioms OMA.A274721.Interpolation.remq_sub
#print axioms OMA.A274721.Interpolation.remBlock_dvd
#print axioms OMA.A274721.Interpolation.remBlock_coeff
#print axioms OMA.A274721.Interpolation.remBlock_high
#print axioms OMA.A274721.Interpolation.blocks_dvd
#print axioms OMA.A274721.Interpolation.jet_id
#print axioms OMA.A274721.Interpolation.jet_sum
#print axioms OMA.A274721.Interpolation.twist_ne
#print axioms OMA.A274721.Interpolation.jets_dvd
#print axioms OMA.A274721.Interpolation.mat_inj
#print axioms OMA.A274721.Interpolation.deficit_sum
#print axioms OMA.A274721.Interpolation.exponent_bound
#print axioms OMA.A274721.Interpolation.idx_mirror
#print axioms OMA.A274721.Interpolation.mat_cell
#print axioms OMA.A274721.Interpolation.det_factor
#print axioms OMA.A274721.Interpolation.det_bound
#print axioms OMA.A274721.Interpolation.large_minor
#print axioms OMA.A274721.Interpolation.no_short_from_minors
#print axioms OMA.A274721.Interpolation.cell_deg
#print axioms OMA.A274721.Interpolation.minor_deg
#print axioms OMA.A274721.Interpolation.jet_scale
#print axioms OMA.A274721.Interpolation.jet_scale_base
#print axioms OMA.A274721.Interpolation.cell_scale
#print axioms OMA.A274721.Interpolation.minor_scale
#print axioms OMA.A274721.Interpolation.delta_identity
#print axioms OMA.A274721.Interpolation.length_bound
#print axioms OMA.A274721.Interpolation.length_star
#print axioms OMA.A274721.Interpolation.length_eq
#print axioms OMA.A274721.Interpolation.weight_bound
#print axioms OMA.A274721.Interpolation.minor_upper
#print axioms OMA.A274721.Interpolation.necessary_minor
#print axioms OMA.A274721.Interpolation.no_exception
#print axioms OMA.A274721.Interpolation.from_interpolation
#print axioms OMA.A274721.Near.norm_pi
#print axioms OMA.A274721.Near.norm_alpha
#print axioms OMA.A274721.Near.unit_a
#print axioms OMA.A274721.Near.return_calc
#print axioms OMA.A274721.Near.return_est
#print axioms OMA.A274721.Near.d_ne
#print axioms OMA.A274721.Near.a_ne
#print axioms OMA.A274721.Near.a_one
#print axioms OMA.A274721.Near.norm_short
#print axioms OMA.A274721.Near.norm_w
#print axioms OMA.A274721.Near.diff_w
#print axioms OMA.A274721.Near.diff_pow
#print axioms OMA.A274721.Near.tiny
#print axioms OMA.A274721.Near.shift_zero
#print axioms OMA.A274721.Near.shift_high
#print axioms OMA.A274721.Near.shift_vand
#print axioms OMA.A274721.Near.shift_bound
#print axioms OMA.A274721.Near.M_pos
#print axioms OMA.A274721.Near.U_ge
#print axioms OMA.A274721.Near.v_pos
#print axioms OMA.A274721.Near.v_up
#print axioms OMA.A274721.Near.v_low
#print axioms OMA.A274721.Near.bin_major
#print axioms OMA.A274721.Near.bin_bound
#print axioms OMA.A274721.Near.high_bound
#print axioms OMA.A274721.Near.half_geom
#print axioms OMA.A274721.Near.term_high
#print axioms OMA.A274721.Near.tail_identity
#print axioms OMA.A274721.Near.tail_bound
#print axioms OMA.A274721.Near.expand_bin
#print axioms OMA.A274721.Near.total_identity
#print axioms OMA.A274721.Near.factor_bound
#print axioms OMA.A274721.Near.total_bound
#print axioms OMA.A274721.Near.error_scale
#print axioms OMA.A274721.Near.combined_bound
#print axioms OMA.A274721.Near.poly_deg
#print axioms OMA.A274721.Near.poly_eval
#print axioms OMA.A274721.Near.poly_inj
#print axioms OMA.A274721.Near.arg_step
#print axioms OMA.A274721.Near.arg_bounds
#print axioms OMA.A274721.Near.arg_upper
#print axioms OMA.A274721.Near.arg_mono
#print axioms OMA.A274721.Near.arg_inj
#print axioms OMA.A274721.Near.nodes_inj
#print axioms OMA.A274721.Near.many_steps
#print axioms OMA.A274721.Near.osc_step
#print axioms OMA.A274721.Near.osc_ne
#print axioms OMA.A274721.Near.cross_zero
#print axioms OMA.A274721.Near.cross_degree
#print axioms OMA.A274721.Near.no_relation
#print axioms OMA.A274721.Near.num_id
#print axioms OMA.A274721.Near.integral_scale
#print axioms OMA.A274721.Near.grid_inj
#print axioms OMA.A274721.Near.scale_ne
#print axioms OMA.A274721.Near.integral_inj
#print axioms OMA.A274721.Near.den_abs
#print axioms OMA.A274721.Near.lower_grid
#print axioms OMA.A274721.Near.det_trMat
#print axioms OMA.A274721.Near.upper_act
#print axioms OMA.A274721.Near.lower_act
#print axioms OMA.A274721.Near.left_col
#print axioms OMA.A274721.Near.right_col
#print axioms OMA.A274721.Near.det_estimate
#print axioms OMA.A274721.Near.width_bound
#print axioms OMA.A274721.Near.width_product
#print axioms OMA.A274721.Near.upper_grid
#print axioms OMA.A274721.Near.factor_est
#print axioms OMA.A274721.Near.total_est
#print axioms OMA.A274721.Near.exponential
#print axioms OMA.A274721.Near.small_base
#print axioms OMA.A274721.Near.norm_floor
#print axioms OMA.A274721.Near.large_root
#print axioms OMA.A274721.Near.power_diff
#print axioms OMA.A274721.Near.root_size
#print axioms OMA.A274721.Sharp.unit_a
#print axioms OMA.A274721.Sharp.return_calc
#print axioms OMA.A274721.Sharp.return_est
#print axioms OMA.A274721.Sharp.d_ne
#print axioms OMA.A274721.Sharp.a_ne
#print axioms OMA.A274721.Sharp.a_one
#print axioms OMA.A274721.Sharp.diff_w
#print axioms OMA.A274721.Sharp.tiny
#print axioms OMA.A274721.Sharp.M_pos
#print axioms OMA.A274721.Sharp.v_pos
#print axioms OMA.A274721.Sharp.v_up
#print axioms OMA.A274721.Sharp.v_low
#print axioms OMA.A274721.Sharp.bin_bound
#print axioms OMA.A274721.Sharp.term_high
#print axioms OMA.A274721.Sharp.tail_identity
#print axioms OMA.A274721.Sharp.tail_bound
#print axioms OMA.A274721.Sharp.expand_bin
#print axioms OMA.A274721.Sharp.total_identity
#print axioms OMA.A274721.Sharp.factor_bound
#print axioms OMA.A274721.Sharp.total_bound
#print axioms OMA.A274721.Sharp.error_scale
#print axioms OMA.A274721.Sharp.combined_bound
#print axioms OMA.A274721.Sharp.arg_step
#print axioms OMA.A274721.Sharp.arg_bounds
#print axioms OMA.A274721.Sharp.arg_mono
#print axioms OMA.A274721.Sharp.arg_inj
#print axioms OMA.A274721.Sharp.nodes_inj
#print axioms OMA.A274721.Sharp.many_steps
#print axioms OMA.A274721.Sharp.osc_step
#print axioms OMA.A274721.Sharp.osc_ne
#print axioms OMA.A274721.Sharp.cross_zero
#print axioms OMA.A274721.Sharp.cross_degree
#print axioms OMA.A274721.Sharp.no_relation
#print axioms OMA.A274721.Sharp.num_id
#print axioms OMA.A274721.Sharp.integral_scale
#print axioms OMA.A274721.Sharp.grid_inj
#print axioms OMA.A274721.Sharp.scale_ne
#print axioms OMA.A274721.Sharp.integral_inj
#print axioms OMA.A274721.Sharp.embed_sum
#print axioms OMA.A274721.Sharp.floor_sum
#print axioms OMA.A274721.Sharp.range_sum
#print axioms OMA.A274721.Sharp.first_cost
#print axioms OMA.A274721.Sharp.second_cost
#print axioms OMA.A274721.Sharp.exponent_cost
#print axioms OMA.A274721.Sharp.other_cost
#print axioms OMA.A274721.Sharp.other_first
#print axioms OMA.A274721.Sharp.arg_sum
#print axioms OMA.A274721.Sharp.numerator_prod
#print axioms OMA.A274721.Sharp.shared_divisor
#print axioms OMA.A274721.Sharp.common_abs
#print axioms OMA.A274721.Sharp.den_abs
#print axioms OMA.A274721.Sharp.lower_grid
#print axioms OMA.A274721.Sharp.det_trMat
#print axioms OMA.A274721.Sharp.upper_act
#print axioms OMA.A274721.Sharp.lower_act
#print axioms OMA.A274721.Sharp.left_col
#print axioms OMA.A274721.Sharp.right_col
#print axioms OMA.A274721.Sharp.det_estimate
#print axioms OMA.A274721.Sharp.width_bound
#print axioms OMA.A274721.Sharp.width_product
#print axioms OMA.A274721.Sharp.upper_grid
#print axioms OMA.A274721.Sharp.factor_est
#print axioms OMA.A274721.Sharp.score
#print axioms OMA.A274721.Sharp.final_factor
#print axioms OMA.A274721.Sharp.total_est
#print axioms OMA.A274721.Sharp.exponential
#print axioms OMA.A274721.Sharp.small_base
#print axioms OMA.A274721.Sharp.mag_floor
#print axioms OMA.A274721.Sharp.large_root
#print axioms OMA.A274721.Sharp.root_size
#print axioms OMA.A274721.Rotation.degree_block
#print axioms OMA.A274721.Rotation.lin_coeff
#print axioms OMA.A274721.Rotation.weighted
#print axioms OMA.A274721.Rotation.p_eval
#print axioms OMA.A274721.Rotation.p_real
#print axioms OMA.A274721.Rotation.ortho
#print axioms OMA.A274721.Rotation.reciprocal
#print axioms OMA.A274721.Rotation.append_lin
#print axioms OMA.A274721.Rotation.append_many
#print axioms OMA.A274721.Rotation.row_norm
#print axioms OMA.A274721.Rotation.qpos
#print axioms OMA.A274721.Rotation.ppos
#print axioms OMA.A274721.Rotation.forward
#print axioms OMA.A274721.Rotation.backward
#print axioms OMA.A274721.Rotation.wp
#print axioms OMA.A274721.Rotation.ws
#print axioms OMA.A274721.Rotation.zp
#print axioms OMA.A274721.Rotation.hp
#print axioms OMA.A274721.Rotation.p_bound
#print axioms OMA.A274721.Rotation.t_bound
#print axioms OMA.A274721.Rotation.homogenize
#print axioms OMA.A274721.Rotation.transfer
#print axioms OMA.A274721.Rotation.triangular
#print axioms OMA.A274721.Rotation.det_D
#print axioms OMA.A274721.Rotation.det_m1
#print axioms OMA.A274721.Rotation.expand_det
#print axioms OMA.A274721.Rotation.take_some
#print axioms OMA.A274721.Rotation.distinct
#print axioms OMA.A274721.Rotation.deficit_le
#print axioms OMA.A274721.Rotation.index_bound
#print axioms OMA.A274721.Rotation.loss_pos
#print axioms OMA.A274721.Rotation.loss_total
#print axioms OMA.A274721.Rotation.entry_bound
#print axioms OMA.A274721.Rotation.w1
#print axioms OMA.A274721.Rotation.wZ
#print axioms OMA.A274721.Rotation.wsym
#print axioms OMA.A274721.Rotation.wprod
#print axioms OMA.A274721.Rotation.card_col
#print axioms OMA.A274721.Rotation.piece_bound
#print axioms OMA.A274721.Rotation.det_bound
#print axioms OMA.A274721.Rotation.unit_a
#print axioms OMA.A274721.Rotation.return_calc
#print axioms OMA.A274721.Rotation.return_est
#print axioms OMA.A274721.Rotation.a_ne
#print axioms OMA.A274721.Rotation.a_one
#print axioms OMA.A274721.Rotation.a_bounds
#print axioms OMA.A274721.Rotation.tiny
#print axioms OMA.A274721.Rotation.arg_step
#print axioms OMA.A274721.Rotation.arg_form
#print axioms OMA.A274721.Rotation.arg_bounds
#print axioms OMA.A274721.Rotation.arg_up
#print axioms OMA.A274721.Rotation.arg_mono
#print axioms OMA.A274721.Rotation.arg_inj
#print axioms OMA.A274721.Rotation.nodes_inj
#print axioms OMA.A274721.Rotation.many_steps
#print axioms OMA.A274721.Rotation.osc_step
#print axioms OMA.A274721.Rotation.osc_ne
#print axioms OMA.A274721.Rotation.cross_zero
#print axioms OMA.A274721.Rotation.cross_degree
#print axioms OMA.A274721.Rotation.no_relation
#print axioms OMA.A274721.Rotation.num_id
#print axioms OMA.A274721.Rotation.integral_scale
#print axioms OMA.A274721.Rotation.grid_inj
#print axioms OMA.A274721.Rotation.scale_ne
#print axioms OMA.A274721.Rotation.integral_inj
#print axioms OMA.A274721.Rotation.first_cost
#print axioms OMA.A274721.Rotation.second_cost
#print axioms OMA.A274721.Rotation.rem_form
#print axioms OMA.A274721.Rotation.exponent_cost
#print axioms OMA.A274721.Rotation.other_cost
#print axioms OMA.A274721.Rotation.other_first
#print axioms OMA.A274721.Rotation.numerator_prod
#print axioms OMA.A274721.Rotation.shared_divisor
#print axioms OMA.A274721.Rotation.common_abs
#print axioms OMA.A274721.Rotation.den_abs
#print axioms OMA.A274721.Rotation.lower_grid
#print axioms OMA.A274721.Rotation.e1
#print axioms OMA.A274721.Rotation.epos
#print axioms OMA.A274721.Rotation.exp_bound
#print axioms OMA.A274721.Rotation.h_ineq
#print axioms OMA.A274721.Rotation.upper_grid
#print axioms OMA.A274721.Rotation.e_linear
#print axioms OMA.A274721.Rotation.exp_cost
#print axioms OMA.A274721.Rotation.final_factor
#print axioms OMA.A274721.Rotation.total_est
#print axioms OMA.A274721.Rotation.exponential
#print axioms OMA.A274721.Rotation.small_base
#print axioms OMA.A274721.Rotation.absorb
#print axioms OMA.A274721.Rotation.mag_floor
#print axioms OMA.A274721.Rotation.large_root
#print axioms OMA.A274721.Rotation.root_size
#print axioms OMA.A274721.Split.cn
#print axioms OMA.A274721.Split.gram
#print axioms OMA.A274721.Split.eigen
#print axioms OMA.A274721.Split.shear
#print axioms OMA.A274721.Split.vector
#print axioms OMA.A274721.Split.rotate
#print axioms OMA.A274721.Split.svd
#print axioms OMA.A274721.Split.mixed
#print axioms OMA.A274721.Split.ortho_frame
#print axioms OMA.A274721.Split.frame_bound
#print axioms OMA.A274721.Split.cap_pos
#print axioms OMA.A274721.Split.frame_up
#print axioms OMA.A274721.Split.block_subst
#print axioms OMA.A274721.Split.repl
#print axioms OMA.A274721.Split.product_formula
#print axioms OMA.A274721.Split.comp_coeff
#print axioms OMA.A274721.Split.scaling
#print axioms OMA.A274721.Split.exists_factors
#print axioms OMA.A274721.Split.action
#print axioms OMA.A274721.Split.expand
#print axioms OMA.A274721.Split.step1
#print axioms OMA.A274721.Split.unique_j
#print axioms OMA.A274721.Split.step2
#print axioms OMA.A274721.Split.unique_i
#print axioms OMA.A274721.Split.i_total
#print axioms OMA.A274721.Split.j_total
#print axioms OMA.A274721.Split.weight_pos
#print axioms OMA.A274721.Split.weight_total
#print axioms OMA.A274721.Split.pair_cost
#print axioms OMA.A274721.Split.atom_bound
#print axioms OMA.A274721.Split.coefficient
#print axioms OMA.A274721.Split.inner
#print axioms OMA.A274721.Split.det_bound
#print axioms OMA.A274721.Split.first_cost
#print axioms OMA.A274721.Split.other_first
#print axioms OMA.A274721.Split.numerator_prod
#print axioms OMA.A274721.Split.shared_divisor
#print axioms OMA.A274721.Split.common_abs
#print axioms OMA.A274721.Split.lower_grid
#print axioms OMA.A274721.Split.bpos
#print axioms OMA.A274721.Split.a45
#print axioms OMA.A274721.Split.b45
#print axioms OMA.A274721.Split.small_error
#print axioms OMA.A274721.Split.upper_grid
#print axioms OMA.A274721.Split.compare
#print axioms OMA.A274721.Split.exp_cost
#print axioms OMA.A274721.Split.frac
#print axioms OMA.A274721.Split.sqrt_bound
#print axioms OMA.A274721.Split.rate_lt
#print axioms OMA.A274721.Split.raw_lt
#print axioms OMA.A274721.Split.exponential
#print axioms OMA.A274721.Split.absorb
#print axioms OMA.A274721.Split.mag_floor
#print axioms OMA.A274721.Split.large_root
#print axioms OMA.A274721.Split.root_size
#print axioms OMA.A274721.Bands.pair_aux
#print axioms OMA.A274721.Bands.ratio_pair
#print axioms OMA.A274721.Bands.line_pos
#print axioms OMA.A274721.Bands.choose_step
#print axioms OMA.A274721.Bands.telescope
#print axioms OMA.A274721.Bands.line_box
#print axioms OMA.A274721.Bands.box_bound
#print axioms OMA.A274721.Bands.val_test
#print axioms OMA.A274721.Bands.band_lower
#print axioms OMA.A274721.Bands.band_hi
#print axioms OMA.A274721.Bands.band_strict
#print axioms OMA.A274721.Bands.increasing
#print axioms OMA.A274721.Bands.mulN_prod
#print axioms OMA.A274721.Bands.aux300
#print axioms OMA.A274721.Bands.folded
#print axioms OMA.A274721.Bands.bounds
#print axioms OMA.A274721.Bands.inj_index
#print axioms OMA.A274721.Bands.e_bound
#print axioms OMA.A274721.Bands.e_inj
#print axioms OMA.A274721.Bands.rows_card
#print axioms OMA.A274721.Bands.mirror
#print axioms OMA.A274721.Bands.prod_rows
#print axioms OMA.A274721.Bands.low
#print axioms OMA.A274721.Bands.wprod
#print axioms OMA.A274721.Bands.inner
#print axioms OMA.A274721.Bands.det_bound
#print axioms OMA.A274721.Bands.arg_step
#print axioms OMA.A274721.Bands.nodes_inj
#print axioms OMA.A274721.Bands.many_steps
#print axioms OMA.A274721.Bands.osc_step
#print axioms OMA.A274721.Bands.osc_ne
#print axioms OMA.A274721.Bands.no_relation
#print axioms OMA.A274721.Bands.arg_form
#print axioms OMA.A274721.Bands.rem_upper
#print axioms OMA.A274721.Bands.num_id
#print axioms OMA.A274721.Bands.integral_scale
#print axioms OMA.A274721.Bands.grid_inj
#print axioms OMA.A274721.Bands.scale_ne
#print axioms OMA.A274721.Bands.integral_inj
#print axioms OMA.A274721.Bands.si
#print axioms OMA.A274721.Bands.sj
#print axioms OMA.A274721.Bands.reflect_group
#print axioms OMA.A274721.Bands.reflect_place
#print axioms OMA.A274721.Bands.sumN_sum
#print axioms OMA.A274721.Bands.sum_g
#print axioms OMA.A274721.Bands.sum_p
#print axioms OMA.A274721.Bands.sum_c
#print axioms OMA.A274721.Bands.band_def
#print axioms OMA.A274721.Bands.total_def
#print axioms OMA.A274721.Bands.first_cost
#print axioms OMA.A274721.Bands.other_first
#print axioms OMA.A274721.Bands.exponent_cost
#print axioms OMA.A274721.Bands.other_cost
#print axioms OMA.A274721.Bands.numerator_prod
#print axioms OMA.A274721.Bands.shared_divisor
#print axioms OMA.A274721.Bands.common_abs
#print axioms OMA.A274721.Bands.den_abs
#print axioms OMA.A274721.Bands.lower_grid
#print axioms OMA.A274721.Bands.bpos
#print axioms OMA.A274721.Bands.scale265
#print axioms OMA.A274721.Bands.base265
#print axioms OMA.A274721.Bands.small_error
#print axioms OMA.A274721.Bands.upper_grid
#print axioms OMA.A274721.Bands.compare
#print axioms OMA.A274721.Bands.anchor
#print axioms OMA.A274721.Bands.shift_cost
#print axioms OMA.A274721.Bands.r_cost
#print axioms OMA.A274721.Bands.s_cost
#print axioms OMA.A274721.Bands.large_power
#print axioms OMA.A274721.Bands.poly_cost
#print axioms OMA.A274721.Bands.exp1
#print axioms OMA.A274721.Bands.exp2
#print axioms OMA.A274721.Bands.raw_lt
#print axioms OMA.A274721.Bands.exponential
#print axioms OMA.A274721.Bands.absorb
#print axioms OMA.A274721.Bands.mag_floor
#print axioms OMA.A274721.Bands.large_root
#print axioms OMA.A274721.Bands.root_size
#print axioms OMA.A274721.Bands.window_iff
#print axioms OMA.A274721.Bands.small_limit
#print axioms OMA.A274721.Bands.from_window
#print axioms OMA.A274721.Interpolation.PrimeFactor.term_bound
#print axioms OMA.A274721.Interpolation.PrimeFactor.det_residues
#print axioms OMA.A274721.Interpolation.PrimeFactor.fresh
#print axioms OMA.A274721.Interpolation.PrimeFactor.q_fresh
#print axioms OMA.A274721.Interpolation.PrimeFactor.expand_q
#print axioms OMA.A274721.Interpolation.PrimeFactor.residue_q
#print axioms OMA.A274721.Interpolation.PrimeFactor.expand_binomial
#print axioms OMA.A274721.Interpolation.PrimeFactor.residue_binomial
#print axioms OMA.A274721.Interpolation.PrimeFactor.mat_q
#print axioms OMA.A274721.Interpolation.PrimeFactor.mat_bin
#print axioms OMA.A274721.Interpolation.PrimeFactor.column
#print axioms OMA.A274721.Interpolation.PrimeFactor.minor_dvd_set
#print axioms OMA.A274721.Interpolation.PrimeFactor.minor_dvd
#print axioms OMA.A274721.Interpolation.PrimeFactor.cube
#print axioms OMA.A274721.Interpolation.PrimeFactor.cube_expand
#print axioms OMA.A274721.Interpolation.PrimeFactor.high_sum
#print axioms OMA.A274721.Interpolation.PrimeFactor.periodic
#print axioms OMA.A274721.Interpolation.PrimeFactor.periodic_column
#print axioms OMA.A274721.Interpolation.PrimeFactor.period_dvd
#print axioms OMA.A274721.Interpolation.PrimeFactor.full_dvd
#print axioms OMA.A274721.Interpolation.PrimeFactor.cop
#print axioms OMA.A274721.Interpolation.PrimeFactor.combined
#print axioms OMA.A274721.Interpolation.PrimeFactor.lower
#print axioms OMA.A274721.Interpolation.PrimeFactor.no_exception
#print axioms OMA.A274721.Interpolation.PrimeFactor.from_improved
#print axioms OMA.A274721.Interpolation.PrimeFactor.pair_inj
#print axioms OMA.A274721.Interpolation.PrimeFactor.quad_inj
#print axioms OMA.A274721.Interpolation.PrimeFactor.quad_mod
#print axioms OMA.A274721.Interpolation.PrimeFactor.residue_bound
#print axioms OMA.A274721.Interpolation.PrimeFactor.period_lower
#print axioms OMA.A274721.Interpolation.PrimeFactor.quad_gain
#print axioms OMA.A274721.Interpolation.PrimeFactor.gain_lower
#print axioms OMA.A274721.Interpolation.PrimeFactor.exponent_le
#print axioms OMA.A274721.Interpolation.PrimeFactor.product_le
#print axioms OMA.A274721.Interpolation.PrimeFactor.needed
#print axioms OMA.A274721.Interpolation.Shifted.lower_sum
#print axioms OMA.A274721.Interpolation.Shifted.cell
#print axioms OMA.A274721.Interpolation.Shifted.det_factor
#print axioms OMA.A274721.Interpolation.Shifted.combined
#print axioms OMA.A274721.Interpolation.Shifted.lower
#print axioms OMA.A274721.Interpolation.Shifted.minor_upper
#print axioms OMA.A274721.Interpolation.Shifted.necessary
#print axioms OMA.A274721.Interpolation.Shifted.from_shift
#print axioms OMA.A274721.Interpolation.SmallPoly.nonzero
#print axioms OMA.A274721.Interpolation.SmallPoly.dist_eq
#print axioms OMA.A274721.Interpolation.SmallPoly.map_integralEval
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishing_of_eval
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishes
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishes_complex
#print axioms OMA.A274721.Interpolation.SmallPoly.common_root
#print axioms OMA.A274721.Interpolation.SmallPoly.from_pair
#print axioms OMA.A274721.Interpolation.SmallPoly.weight_deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.hasse_map
#print axioms OMA.A274721.Interpolation.SmallPoly.commute
#print axioms OMA.A274721.Interpolation.SmallPoly.SmallAt.deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.multiplicity
#print axioms OMA.A274721.Interpolation.SmallPoly.ordinary_deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.from_derivative
#print axioms OMA.A274721.Interpolation.SmallPoly.projective
#print axioms OMA.A274721.Interpolation.SmallPoly.homogeneous_top
#print axioms OMA.A274721.Interpolation.SmallPoly.survives
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishes_mod
#print axioms OMA.A274721.Interpolation.SmallPoly.char17
#print axioms OMA.A274721.Interpolation.SmallPoly.multiplicity_mod
#print axioms OMA.A274721.Interpolation.SmallPoly.from_reductions
#print axioms OMA.A274721.Interpolation.SmallPoly.from_mod_deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.from_mod17
#print axioms OMA.A274721.Interpolation.SmallPoly.residue_sum
#print axioms OMA.A274721.Interpolation.SmallPoly.collision
#print axioms OMA.A274721.Interpolation.SmallPoly.no_isolated
#print axioms OMA.A274721.Interpolation.SmallPoly.from_isolated
#print axioms OMA.A274721.Interpolation.SmallPoly.eval_binary
#print axioms OMA.A274721.Interpolation.SmallPoly.binary_taylor
#print axioms OMA.A274721.Interpolation.SmallPoly.coeff_affine
#print axioms OMA.A274721.Interpolation.SmallPoly.coeff_binary_const
#print axioms OMA.A274721.Interpolation.SmallPoly.map_transformed
#print axioms OMA.A274721.Interpolation.SmallPoly.offset_length
#print axioms OMA.A274721.Interpolation.SmallPoly.shift_nonzero
#print axioms OMA.A274721.Interpolation.SmallPoly.shifted_expansion
#print axioms OMA.A274721.Interpolation.SmallPoly.scaled
#print axioms OMA.A274721.Interpolation.SmallPoly.bound_transform
#print axioms OMA.A274721.Interpolation.SmallPoly.Tight.zero
#print axioms OMA.A274721.Interpolation.SmallPoly.Tight.basic
#print axioms OMA.A274721.Interpolation.SmallPoly.coeff_binary_initial
#print axioms OMA.A274721.Interpolation.SmallPoly.slope_ne
#print axioms OMA.A274721.Interpolation.SmallPoly.centered_expansion
#print axioms OMA.A274721.Interpolation.SmallPoly.order_zero
#print axioms OMA.A274721.Interpolation.SmallPoly.order_dvd
#print axioms OMA.A274721.Interpolation.SmallPoly.order_integral
#print axioms OMA.A274721.Interpolation.SmallPoly.order_dvd_mod
#print axioms OMA.A274721.Interpolation.SmallPoly.tight_not_isolated
#print axioms OMA.A274721.Interpolation.SmallPoly.from_tight
#print axioms OMA.A274721.Gap.pair_inj
#print axioms OMA.A274721.Gap.order_lt
#print axioms OMA.A274721.Gap.few_high
#print axioms OMA.A274721.Gap.residual_factor
#print axioms OMA.A274721.Gap.half_sub
#print axioms OMA.A274721.Gap.split_rows
#print axioms OMA.A274721.Gap.block_factor
#print axioms OMA.A274721.Gap.split_integral
#print axioms OMA.A274721.Gap.scalar_factor
#print axioms OMA.A274721.Gap.joint_factor
#print axioms OMA.A274721.Gap.table_live
#print axioms OMA.A274721.Gap.obtain_cell
#print axioms OMA.A274721.Gap.table_count
#print axioms OMA.A274721.Gap.min_count
#print axioms OMA.A274721.Gap.bases_card
#print axioms OMA.A274721.Gap.sum_div
#print axioms OMA.A274721.Gap.choice_eq
#print axioms OMA.A274721.Gap.count_choices
#print axioms OMA.A274721.Gap.firsts_card
#print axioms OMA.A274721.Gap.firsts_many
#print axioms OMA.A274721.Gap.cell_in
#print axioms OMA.A274721.Gap.firsts_mem
#print axioms OMA.A274721.Gap.mem_active
#print axioms OMA.A274721.Gap.many_active
#print axioms OMA.A274721.Gap.band_gain
#print axioms OMA.A274721.Gap.Primes.log_fact
#print axioms OMA.A274721.Gap.Primes.flip_div
#print axioms OMA.A274721.Gap.Primes.sum_T
#print axioms OMA.A274721.Gap.Primes.step_bound
#print axioms OMA.A274721.Gap.Primes.psi_step
#print axioms OMA.A274721.Gap.Primes.tangent
#print axioms OMA.A274721.Gap.Primes.L_bound
#print axioms OMA.A274721.Gap.Primes.L_approx
#print axioms OMA.A274721.Gap.Primes.rate
#print axioms OMA.A274721.Gap.Primes.log_linear
#print axioms OMA.A274721.Gap.Primes.main_term
#print axioms OMA.A274721.Gap.Primes.T_bound
#print axioms OMA.A274721.Gap.Primes.psi_lower
#print axioms OMA.A274721.Gap.Primes.psi_upper
#print axioms OMA.A274721.Gap.Primes.big_log
#print axioms OMA.A274721.Gap.Primes.theta_lower
#print axioms OMA.A274721.Gap.Primes.log_million
#print axioms OMA.A274721.Gap.Primes.theta_upper
#print axioms OMA.A274721.Gap.Primes.theta_gap
#print axioms OMA.A274721.Gap.Primes.beam
#print axioms OMA.A274721.Gap.Primes.extra_pos
#print axioms OMA.A274721.Gap.Primes.band_log
#print axioms OMA.A274721.Gap.Primes.extra_bound
#print axioms OMA.A274721.Gap.lower_extra
#print axioms OMA.A274721.Tilt.angle
#print axioms OMA.A274721.Tilt.τ_pos
#print axioms OMA.A274721.Tilt.τ_ge
#print axioms OMA.A274721.Tilt.ratio_ge
#print axioms OMA.A274721.Tilt.τ_ne
#print axioms OMA.A274721.Tilt.shear
#print axioms OMA.A274721.Tilt.scaling
#print axioms OMA.A274721.Tilt.exists_factors
#print axioms OMA.A274721.Tilt.action
#print axioms OMA.A274721.Tilt.step1
#print axioms OMA.A274721.Tilt.unique_j
#print axioms OMA.A274721.Tilt.step2
#print axioms OMA.A274721.Tilt.unique_i
#print axioms OMA.A274721.Tilt.i_total
#print axioms OMA.A274721.Tilt.j_total
#print axioms OMA.A274721.Tilt.h_total
#print axioms OMA.A274721.Tilt.weight_pos
#print axioms OMA.A274721.Tilt.weight_total
#print axioms OMA.A274721.Tilt.pair_cost
#print axioms OMA.A274721.Tilt.atom_bound
#print axioms OMA.A274721.Tilt.coefficient
#print axioms OMA.A274721.Tilt.inner
#print axioms OMA.A274721.Tilt.det_bound
#print axioms OMA.A274721.Tilt.spos
#print axioms OMA.A274721.Tilt.bpos
#print axioms OMA.A274721.Tilt.scale_S
#print axioms OMA.A274721.Tilt.base_S
#print axioms OMA.A274721.Tilt.small_error
#print axioms OMA.A274721.Tilt.upper_grid
#print axioms OMA.A274721.Tilt.compare
#print axioms OMA.A274721.Tilt.power_comparison
#print axioms OMA.A274721.Tilt.anchor
#print axioms OMA.A274721.Tilt.r_cost
#print axioms OMA.A274721.Tilt.shift_cost
#print axioms OMA.A274721.Tilt.exp_grid
#print axioms OMA.A274721.Tilt.sqrt_grid
#print axioms OMA.A274721.Tilt.margin
#print axioms OMA.A274721.Tilt.raw_lt
#print axioms OMA.A274721.Tilt.exponential
#print axioms OMA.A274721.Tilt.absorb
#print axioms OMA.A274721.Tilt.mag_floor
#print axioms OMA.A274721.Tilt.large_root
#print axioms OMA.A274721.Tilt.root_size
#print axioms OMA.A274721.Tilt.window_iff
#print axioms OMA.A274721.Tilt.small_limit
#print axioms OMA.A274721.Tilt.from_window
#print axioms OMA.A274721.Interpolation.SmallPoly.primitive_linear
#print axioms OMA.A274721.Interpolation.SmallPoly.integral_descent
#print axioms OMA.A274721.Interpolation.SmallPoly.linear_power
#print axioms OMA.A274721.Interpolation.SmallPoly.reduce_coordinates
#print axioms OMA.A274721.Interpolation.SmallPoly.small_gcd
#print axioms OMA.A274721.Interpolation.SmallPoly.coeff_powers
#print axioms OMA.A274721.Interpolation.SmallPoly.lead_power
#print axioms OMA.A274721.Interpolation.SmallPoly.coprime_norm
#print axioms OMA.A274721.Interpolation.SmallPoly.reduced_pair
#print axioms OMA.A274721.Interpolation.SmallPoly.ReducedPair.power_dvd
#print axioms OMA.A274721.Interpolation.SmallPoly.ReducedPair.star_dvd
#print axioms OMA.A274721.Interpolation.SmallPoly.ReducedPair.ends_dvd
#print axioms OMA.A274721.Interpolation.SmallPoly.ReducedPair.span_dvd
#print axioms OMA.A274721.Interpolation.SmallPoly.ReducedPair.den_bound
#print axioms OMA.A274721.Interpolation.SmallPoly.span_obstruction
#print axioms OMA.A274721.Interpolation.SmallPoly.no_combination
#print axioms OMA.A274721.Interpolation.SmallPoly.from_combination
#print axioms OMA.A274721.Interpolation.Layers.count
#print axioms OMA.A274721.Interpolation.Layers.mixed_det
#print axioms OMA.A274721.Interpolation.Layers.phi_monic
#print axioms OMA.A274721.Interpolation.Layers.phi_degree
#print axioms OMA.A274721.Interpolation.Layers.phi_power
#print axioms OMA.A274721.Interpolation.Layers.reduce_powers
#print axioms OMA.A274721.Interpolation.Layers.decompose_q
#print axioms OMA.A274721.Interpolation.Layers.high_all
#print axioms OMA.A274721.Interpolation.Layers.layered_q
#print axioms OMA.A274721.Interpolation.Layers.decompose_bin
#print axioms OMA.A274721.Interpolation.Layers.layered_bin
#print axioms OMA.A274721.Interpolation.Layers.layered_column
#print axioms OMA.A274721.Interpolation.Layers.surplus_dvd
#print axioms OMA.A274721.Interpolation.Layers.excess_bound
#print axioms OMA.A274721.Interpolation.Layers.excess_eq
#print axioms OMA.A274721.Interpolation.Layers.value_dvd
#print axioms OMA.A274721.Interpolation.Layers.best_dvd
#print axioms OMA.A274721.Interpolation.Layers.best_lower
#print axioms OMA.A274721.Interpolation.Layers.gain_eq
#print axioms OMA.A274721.Interpolation.Layers.basic
#print axioms OMA.A274721.Interpolation.Layers.strength_dvd
#print axioms OMA.A274721.Interpolation.Layers.dominates
#print axioms OMA.A274721.Interpolation.Layers.factor_le
#print axioms OMA.A274721.Interpolation.Layers.joint
#print axioms OMA.A274721.Interpolation.Layers.minor_lower
#print axioms OMA.A274721.Interpolation.Layers.necessary
#print axioms OMA.A274721.Interpolation.Layers.from_layers
#print axioms OMA.A274721.Interpolation.Prefix.cross_dvd
#print axioms OMA.A274721.Interpolation.Prefix.same
#print axioms OMA.A274721.Interpolation.Prefix.companion
#print axioms OMA.A274721.Interpolation.Prefix.blocks_zero
#print axioms OMA.A274721.Interpolation.Prefix.degree_drop
#print axioms OMA.A274721.Interpolation.Prefix.fits_of_kernel
#print axioms OMA.A274721.Interpolation.Prefix.vanish
#print axioms OMA.A274721.Interpolation.Prefix.control
#print axioms OMA.A274721.Interpolation.Prefix.independent
#print axioms OMA.A274721.Interpolation.Prefix.full_rows
#print axioms OMA.A274721.Interpolation.Prefix.minor_extending
#print axioms OMA.A274721.Interpolation.Prefix.nonzero_minor
#print axioms OMA.A274721.Interpolation.Prefix.selected_card
#print axioms OMA.A274721.Interpolation.Prefix.necessary
#print axioms OMA.A274721.Interpolation.Prefix.rows_card
#print axioms OMA.A274721.Interpolation.Prefix.choices_card
#print axioms OMA.A274721.Interpolation.Prefix.classify
#print axioms OMA.A274721.Interpolation.Prefix.signed
#print axioms OMA.A274721.Interpolation.Prefix.bound_eq
#print axioms OMA.A274721.Interpolation.Prefix.pick_range
#print axioms OMA.A274721.Interpolation.Prefix.one_of_six
#print axioms OMA.A274721.Interpolation.Prefix.from_six
