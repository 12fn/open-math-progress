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

theorem exact_five {n : ℕ} (hn : 1 < n) :
    ∃ x : ℕ, x < 5^n ∧ maxExp (x^2+1) = n := by
  obtain ⟨pos,lt,dvd⟩ := first_root n (by omega)
  let r := A034939 n
  let s := 5^n-r
  have sum : r+s = 5^n := Nat.add_sub_of_le lt.le
  have lt' : s < 5^n := by change 0 < r at pos; omega
  have d : 5^n ∣ s^2+1 := by
    have e := Nat.dvd_sub (dvd_add (dvd_mul_left (5^n) s) dvd)
      (dvd_mul_left (5^n) r)
    rw [← sum, show A034939 n = r from rfl, show s*(r+s)+(r^2+1)-r*(r+s)=s^2+1 by
      apply Nat.sub_eq_of_eq_add; ring] at e
    rwa [← sum]
  by_cases he : 5^(n+1) ∣ r^2+1
  · refine ⟨s,lt',eligible hn lt' d ?_⟩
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
  · exact ⟨r,lt,eligible hn lt dvd he⟩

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

