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

end OMA.A274721

namespace OMA.A274721.Interpolation
noncomputable section
open Polynomial ComplexConjugate

abbrev ι := GaussianInt.toComplex
def α : ℂ := ι J / ι (star J)
def zeta (u : ℂ) : ℂ := (u + Complex.I)/2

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

variable {l : ℕ}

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

def twist (n : ℕ) (c : GaussianInt) : ℂ := ι (star c) / (ι c * α^n)

theorem twist_ne (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : twist n c ≠ 0 := by
  have hinj : ∀ {x}, ι x ≠ 0 ↔ x ≠ 0 := fun {_} => map_ne_zero_iff ι GaussianInt.toComplex_injective
  exact div_ne_zero (hinj.mpr (star_ne_zero.mpr hc))
    (mul_ne_zero (hinj.mpr hc) (pow_ne_zero _ alpha_ne))

abbrev Col (l : ℕ) := Fin l ⊕ Fin l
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

variable {n k D : ℕ}

end
end OMA.A274721.Interpolation

namespace OMA.A274721.Interpolation
noncomputable section
open Polynomial ComplexConjugate
variable {l k D n : ℕ}

def delta (n : ℕ) (c : GaussianInt) := twist n c - 1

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

open OMA.S_oeis_a274721

end
end OMA.A274721.Interpolation

namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation Polynomial ComplexConjugate
theorem norm_pi : ‖ι J‖ ^ 2 = 17 := by
  rw [length_eq, Real.sq_sqrt (by norm_num)]
theorem norm_alpha : ‖α‖ = 1 := by
  rw [α,norm_div,length_star,div_self (norm_ne_zero_iff.mpr pi_ne)]
theorem norm_short {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) : c ≠ 0 := by
  intro e
  have := h
  simp [e] at this

theorem norm_w {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) : ‖twist n c‖ = 1 := by
  have e : ι (star c) = conj (ι c) := GaussianInt.toComplex_star c
  rw [twist,e,norm_div,Complex.norm_conj,norm_mul,norm_pow,norm_alpha,one_pow,mul_one,
    div_self (norm_ne_zero_iff.mpr ((map_ne_zero_iff ι
      GaussianInt.toComplex_injective).mpr (norm_short h)))]

theorem diff_pow (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j - 1‖ ≤ j * ‖z-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show z^j*z-1 = (z^j-1)*z + (z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ih _

def bin (t h : ℕ) : ℂ := t.choose h
end
end OMA.A274721.Near

namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation

def U (K : ℕ) : ℝ := (101/100:ℝ)^K
variable {K e h : ℕ}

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
def start (n j : ℕ) := (n*j+1820)/1821
def arg (n : ℕ) (r : Lines K) := start n r.1.val + r.2.val
def remExp (n : ℕ) (r : Lines K) := 1821 * arg n r - n*r.1.val

def numerator (n : ℕ) (c : GaussianInt) (r : Lines K) :=
  J^remExp n r * (star J)^(2*K-remExp n r) * (star c)^r.1.val * c^(1900-r.1.val)

def integral (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((arg n r).choose h.val : GaussianInt)
    | .inr h => numerator n c r * ((arg n r).choose h.val : GaussianInt)

end
end OMA.A274721.Near

namespace OMA.A274721.Near
noncomputable section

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

end
end OMA.A274721.Near

namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

def M (e : ℕ) : ℝ := (3/2:ℝ)^e
variable {K e h : ℕ}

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

end
end OMA.A274721.Sharp

namespace OMA.A274721.Sharp
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

variable {K n r : ℕ}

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

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

def W (N h : ℕ) : ℝ := Real.sqrt (N.choose h)
def Z (N : ℕ) := Real.sqrt ((2:ℝ)^N)
theorem wp (hh : h ≤ N) : 0 < W N h := by
  unfold W
  have := Nat.choose_pos hh
  positivity
theorem ws (N i : ℕ) : W N i ^ 2 = N.choose i := Real.sq_sqrt (by positivity)
theorem zp (N : ℕ) : 0 < Z N := by unfold Z; positivity
theorem p_bound (he : e ≤ N) (hh : h ≤ N) :
    W N e * ‖(P N e).coeff h‖ ≤ Z N * W N h := by
  apply le_of_sq_le_sq _ (mul_nonneg (zp N).le (wp hh).le)
  rw [mul_pow,mul_pow,ws,ws,Z,Real.sq_sqrt (by positivity),← ortho hh]
  exact Finset.single_le_sum (f:=fun i => (N.choose i:ℝ)*‖(P N i).coeff h‖^2)
    (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))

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

def good (s : Pick K N) : Finset (Fin K) :=
  Finset.univ.filter (fun h => (s h).isSome)

def pickVal (s : Pick K N) (h : Fin K) : ℕ := (s h).elim 0 Fin.val

theorem take_some {s : Pick K N} {h : Fin K} (hs : h ∈ good s) :
    ∃ i, s h = some i := by
  simpa [good,Option.isSome_iff_exists] using hs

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

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation

theorem card_col (K : ℕ) : Fintype.card (Col K) = 2*K := by
  simp [Col,two_mul]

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

end
end OMA.A274721.Rotation

namespace OMA.A274721.Rotation
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Near Polynomial

variable {K n : ℕ}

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

end
end OMA.A274721.Rotation

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem cn (x : ℂ) : conj x * x = (↑(‖x‖^2):ℂ) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end
end OMA.A274721.Split

namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

variable {a b c f : ℂ} {l r : ℝ}

def cap (N d h : ℕ) : ℝ := Real.sqrt 2 ^ (N-2*min h d)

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

def atoms (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (s : Pick K N) (r : Col K) (h : Fin K) (i : Index N) : ℂ :=
  match s h with
  | none => if i = 0 then err r * left N E r h else 0
  | some j => (Rotation.P N (E r)).coeff i.val * g.U i j * g.V j h.val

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

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def mulN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => mulN f i * f i

theorem mulN_prod (f : ℕ → ℕ) (n : ℕ) :
    (∏ i : Fin n, f i.val) = mulN f n := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero => simp [mulN]
  | succ n ih => rw [Finset.prod_range_succ,ih,mulN]

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumN f i + f i

theorem sumN_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ i : Fin n, f i.val) = sumN f n := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [Finset.sum_range_succ,ih,sumN]

end
end OMA.A274721.Bands

namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

theorem large_power {r : ℕ} (hr : 30 ≤ r) : 20000*(r+1) ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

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

theorem cop {p b : ℕ} (hp : p.Prime) (hb : b.Prime) (hne : p ≠ b) :
    IsCoprime (p:GaussianInt) (b:GaussianInt) := by
  simpa using (((Nat.coprime_primes hp hb).mpr hne).isCoprime.map (Int.castRingHom GaussianInt))

end
end OMA.A274721.Interpolation.PrimeFactor

namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor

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

theorem log_million {x : ℝ} (hx : 0 < x) : log x ≤ x / 1000000 + 14 := by
  have hb := log_le_log (by norm_num) (by norm_num : (1000000:ℝ) ≤ 2^20)
  rw [log_pow] at hb
  push_cast at hb
  have ht := log_le_sub_one_of_pos (show 0 < x / 1000000 by positivity)
  rw [log_div hx.ne' (by norm_num)] at ht
  linarith [Real.log_two_lt_d9]

end
end OMA.A274721.Gap.Primes

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn cap two expand Index Take left)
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

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn cap two expand Index Take left)
variable {N K n Q d i h e : ℕ}

theorem power_comparison {x : ℝ} {a b u v : ℕ} (hx : 0 ≤ x) (ha : a ≠ 0)
    (hab : x^a ≤ 2^b) (h : b*u ≤ v*a) : x^u ≤ 2^v := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg hx _) (by positivity) ha).mp
  rw [← pow_mul,← pow_mul,Nat.mul_comm u,pow_mul x]
  apply (pow_le_pow_left₀ (pow_nonneg hx a) hab u).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h

end
end OMA.A274721.Tilt

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}

def H (x j : ℕ) : ℝ :=
  if j ≤ x then (x !:ℝ) / ((x-j)! * (↑(x+j)!:ℝ)) else 0
def L (x j : ℕ) : ℝ := H x j / (x+j+1:ℝ)

theorem hrec (x j : ℕ) : H x (j+1) = (x-j:ℝ) * L x j := by
  unfold L
  rcases lt_trichotomy x j with ha|rfl|ha
  · simp [H,ha.not_ge,show ¬ j+1 ≤ x by omega]
  · simp [H]
  · rw [H,H,if_pos (show j+1 ≤ x from ha),if_pos ha.le,← Nat.add_assoc,Nat.factorial_succ (x+j),
      show x-j=x-(j+1)+1 by omega,Nat.factorial_succ (x-(j+1))]
    push_cast
    have hx : (x:ℝ) - j = ↑(x-(j+1))+1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hx]
    field_simp

theorem hmul (x j : ℕ) : H x j = (x+j+1:ℝ) * L x j := by
  rw [L,mul_div_cancel₀ _ (by positivity)]

theorem trick (x y j : ℕ) :
    (x+y+1:ℝ)*((2*(j:ℝ)+1)*L x j*L y j) =
      H x j * H y j - H x (j+1)*H y (j+1) := by
  rw [hrec,hrec,hmul x j,hmul y j]
  ring

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}

theorem neg_pair (j : ℕ) : (-1:ℝ)^j * (-1)^j = 1 := by
  rw [← mul_pow];norm_num

theorem negative (N j : ℕ) :
    ((1-X:ℝ[X])^N).coeff j = (-1:ℝ)^j * N.choose j := by
  rw [show (1-X:ℝ[X]) = C (-1) * (X+C (-1)) by simp; ring,
    mul_pow,← C_pow,coeff_C_mul,coeff_X_add_C_pow]
  by_cases h : j ≤ N
  · rw [← mul_assoc,show (-1:ℝ)^N = (-1)^j * (-1)^(N-j) by
      rw [← pow_add,Nat.add_sub_of_le h],mul_assoc ((-1:ℝ)^j),neg_pair,mul_one]
  · simp [Nat.choose_eq_zero_of_lt (by omega : N < j)]

def pair (N x i : ℕ) : ℝ := (-1:ℝ)^i * N.choose i * N.choose (2*x-i)

theorem signed_sum (N x : ℕ) : ∑ i ∈ Finset.range (2*x+1), pair N x i =
    (-1:ℝ)^x * N.choose x := by
  have e : ((1-X:ℝ[X])^N) * ((1+X:ℝ[X])^N) =
      expand ℝ 2 ((1-X)^N) := by
    rw [← mul_pow,map_pow,map_sub,map_one,expand_X]
    ring
  have h := congrArg (fun p : ℝ[X] => p.coeff (2*x)) e
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((1-X:ℝ[X])^N).coeff i * ((1+X:ℝ[X])^N).coeff j),
    coeff_expand_mul' (by decide),negative] at h
  simpa only [negative,coeff_one_add_X_pow,pair] using h

theorem double_sum (f : ℕ → ℝ) (x : ℕ)
    (hs : ∀ i < x, f i = f (2*x-i)) :
    ∑ i ∈ Finset.range (2*x+1), f i =
      f x + 2 * ∑ j ∈ Finset.range x, f (x+(j+1)) := by
  have e : ∑ i ∈ Finset.range x, f i = ∑ j ∈ Finset.range x, f (x+(j+1)) := by
    rw [← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.mp hj
      rw [hs _ (by omega)]
      congr 1
      omega
  rw [show 2*x+1=x+1+x by omega,Finset.sum_range_add,Finset.sum_range_succ,e]
  simp_rw [show ∀ j : ℕ, x+1+j=x+(j+1) from fun j => by omega]
  ring

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}

def U (x y j : ℕ) : ℝ := (-1:ℝ)^j * (H x j * H y j)

theorem pair_swap (N x : ℕ) (i : ℕ) (hi : i < x) :
    pair N x i = pair N x (2*x-i) := by
  have e : (-1:ℝ)^(2*x-i) = (-1)^i := by
    rw [show 2*x-i = (x-i)+(x-i)+i by omega,pow_add,pow_add,neg_pair,one_mul]
  unfold pair
  rw [show 2*x-(2*x-i)=i by omega,e]
  ring

theorem pair_form (y : ℕ) (hj : j ≤ x) :
    pair (x+y) x (x+j) = ((-1:ℝ)^x * (x+y).choose x * (x+y)!) * U x y j := by
  rw [pair,show 2*x-(x+j) = x-j by omega,U,H,H,if_pos hj]
  split
  next h =>
    rw [Nat.cast_choose ℝ (show x+j ≤ x+y by omega),
      Nat.cast_choose ℝ (show x-j ≤ x+y by omega),
      Nat.cast_choose ℝ (show x ≤ x+y by omega),
      show x+y-(x+j)=y-j by omega,show x+y-(x-j)=y+j by omega,show x+y-x=y by omega,
      pow_add]
    field_simp
  next h => simp [Nat.choose_eq_zero_of_lt (show x+y < x+j by omega)]

theorem middle (x y : ℕ) :
    U x y 0 + 2*∑ j ∈ Finset.range x, U x y (j+1) = 1 / ((x+y)!:ℝ) := by
  let a : ℝ := (-1:ℝ)^x * (x+y).choose x
  have ha : a ≠ 0 := by
    have : 0 < (x+y).choose x := Nat.choose_pos (by omega)
    unfold a
    positivity
  have h := signed_sum (x+y) x
  rw [double_sum _ x (pair_swap _ _)] at h
  have h' : ∑ j ∈ Finset.range x, pair (x+y) x (x+(j+1)) =
      a * (x+y)! * ∑ j ∈ Finset.range x, U x y (j+1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => pair_form y (show j+1 ≤ x from Finset.mem_range.mp hj)
  rw [h', show pair (x+y) x x = a * (x+y)! * U x y 0 from pair_form y (Nat.zero_le x)] at h
  apply mul_left_cancel₀ (mul_ne_zero ha (show ((x+y)!:ℝ) ≠ 0 by positivity))
  conv_rhs => rw [mul_assoc,mul_div_cancel₀ _ (by positivity),mul_one]
  change a * (x+y)! * _ + _ = a at h
  linear_combination h

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}

def D (j : ℕ) : ℝ := (-1:ℝ)^j * (2*j+1)

theorem lu (hx : x ≤ N) (y : ℕ) :
    ∑ j ∈ Finset.range (N+1), D j * L x j * L y j = 1 / ((x+y+1)!:ℝ) := by
  have e : ∑ j ∈ Finset.range (N+1), D j * L x j * L y j =
      ∑ j ∈ Finset.range (x+1), D j * L x j * L y j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    simp [L,H,show ¬ i ≤ x by simp only [Finset.mem_range] at hi;omega]
  rw [e,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_add]
  apply mul_left_cancel₀ (show (x+y+1:ℝ) ≠ 0 by positivity)
  rw [Finset.mul_sum,mul_one_div,div_mul_eq_div_div,show (x+y+1:ℝ)/(x+y+1) = 1 from div_self (by positivity)]
  calc
    _ = ∑ j ∈ Finset.range (x+1), (U x y j + U x y (j+1)) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold U D
      rw [pow_succ]
      linear_combination (-1:ℝ)^j * trick x y j
    _ = _ := by
      rw [← middle x y,Finset.sum_add_distrib,Finset.sum_range_succ' (U x y),
        Finset.sum_range_succ (fun j => U x y (j+1)),
        show U x y (x+1) = 0 by simp [U,H]]
      ring

theorem pascal_lu (hv : v < K) (hi : K ≤ i) (hi' : i ≤ N) :
    (i.choose v : ℝ) =
      ∑ j ∈ Finset.range (N+1), ((i !:ℝ) * L (i-K) j) * (D j * L (K-1-v) j / v !) := by
  rw [Nat.cast_choose ℝ (show v ≤ i by omega),show i-v=i-K+(K-1-v)+1 by omega]
  have h := lu (N:=N) (x:=i-K) (by omega) (K-1-v)
  rw [show (i !:ℝ) / (↑v ! * ↑(i-K+(K-1-v)+1)!) =
      ((i !:ℝ)/↑v !) * (1 / (↑(i-K+(K-1-v)+1)!:ℝ)) by ring,
      ← h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

def a : ℂ := (1+A₀)/2
def b : ℂ := (1-A₀)/2
def r : ℂ := b/a
def c : ℂ := a-r*b

theorem lin_eq : lin b a = C c * X + C r * lin a b := by
  have ha : a ≠ 0 := a_bounds.2.1
  have e : r*a=b := div_mul_cancel₀ _ ha
  simp only [lin,c,map_sub,map_mul]
  rw [mul_add (C r),← map_mul _ r a,e]
  ring

theorem expand (hi : i ≤ N) :
    T N i a b =
      ∑ v ∈ Finset.range (i+1), C (i.choose v * r^(i-v) * c^v) *
      (X^v * (lin a b)^(N-v)) := by
  rw [T,block,lin_eq,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have h := Finset.mem_range.mp hv
  rw [show N-v = (i-v)+(N-i) by omega,pow_add]
  simp only [mul_pow,map_mul,map_pow,map_natCast]
  ring

def last (N h v : ℕ) : ℂ :=
  c^v * ((N-v).choose (h-v) * b^(h-v) * a^(N-h))

theorem tcoeff (hh : h < i) (hi : i ≤ N) :
    (T N i a b).coeff h =
      ∑ v ∈ Finset.range (h+1), (i.choose v:ℂ) * r^(i-v) * last N h v := by
  rw [expand hi,finsetSum_coeff]
  refine Eq.trans (b:=∑ v ∈ Finset.range (h+1),
    (C (i.choose v * r^(i-v) * c^v) * (X^v * (lin a b)^(N-v))).coeff h)
    (Finset.sum_subset (Finset.range_mono (show h+1 ≤ i+1 by omega)) (by
      intro v _ hv
      simp only [Finset.mem_range] at hv
      rw [coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),mul_zero])).symm ?_
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := Finset.mem_range.mp hv
  rw [coeff_C_mul,coeff_X_pow_mul',if_pos (by omega),lin_coeff,
    show N-v-(h-v)=N-h by omega,last]
  ring

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

def leftF (K i j : ℕ) : ℂ := (i !:ℂ) * L (i-K) j * r^(i-K)
def rightF (K j v : ℕ) : ℂ :=
  (D j:ℂ) * L (K-1-v) j / v ! * r^(K-v)
def tailF (N K j h : ℕ) : ℂ :=
  ∑ v ∈ Finset.range (h+1), rightF K j v * last N h v

theorem join (hv : v < K) (hi : K ≤ i) (hi' : i ≤ N) :
    (i.choose v:ℂ) * r^(i-v) =
    ∑ j ∈ Finset.range (N+1), leftF K i j * rightF K j v := by
  have h := congrArg (fun x : ℝ => (x:ℂ)) (pascal_lu hv hi hi')
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_div] at h
  rw [h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show i-v=i-K+(K-v) by omega,pow_add,leftF,rightF]
  ring

theorem tail_zero (hh : h < K) (hj : K ≤ j) : tailF N K j h = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  simp [rightF,L,H,show ¬ j ≤ K-1-v by omega]

theorem tjoin (hh : h < K) (hi : K ≤ i) (hi' : i ≤ N) :
    (T N i a b).coeff h =
    ∑ j ∈ Finset.range (N+1), leftF K i j * tailF N K j h := by
  rw [tcoeff (hh.trans_le hi) hi']
  simp only [tailF,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.range (N+1))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [join (by have := Finset.mem_range.mp hv;omega : v < K) hi hi',Finset.sum_mul]
  simp only [mul_assoc]

def rowF (K i j : ℕ) : ℂ :=
  if K ≤ i then (if j < K then leftF K i j else 0) else (if j = i+K then 1 else 0)
def colF (N K j h : ℕ) : ℂ :=
  if j < K then tailF N K j h else (T N (j-K) a b).coeff h

theorem joined (hk : 2*K ≤ N) (hh : h < K) (hi' : i ≤ N) :
    (T N i a b).coeff h =
    ∑ j ∈ Finset.range (N+1), rowF K i j * colF N K j h := by
  by_cases hi : K ≤ i
  · rw [tjoin hh hi hi']
    apply Finset.sum_congr rfl
    intro j _
    rw [rowF,colF,if_pos hi]
    split
    · rfl
    next hj => rw [tail_zero hh (by omega : K ≤ j),mul_zero,zero_mul]
  · rw [Finset.sum_eq_single_of_mem (i+K) (Finset.mem_range.mpr (by omega))]
    · simp [rowF,colF,hi,show ¬ i+K < K by omega]
    · intro j _ hj
      simp [rowF,hi,hj]

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

theorem central (j : ℕ) : 4^j ≤ (2*j+1)*(2*j).choose j := by
  by_cases h : 4 ≤ j
  · apply (Nat.four_pow_lt_mul_centralBinom j h).le.trans
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_le_mul_right _ (by omega)
  · interval_cases j <;> decide

theorem factorial_est (hx : j ≤ x) :
    (4:ℝ)^j * j ! * x ! ≤ (x+j+1:ℝ) * (x+j)! := by
  have h : 4^j ≤ (x+j+1)*(x+j).choose j := (central j).trans
    (Nat.mul_le_mul (by omega) (Nat.choose_le_choose j (by omega)))
  have e := Nat.choose_mul_factorial_mul_factorial (show j ≤ x+j by omega)
  rw [Nat.add_sub_cancel] at e
  have a := Nat.mul_le_mul_right (j ! * x !) h
  rw [mul_assoc (x+j+1),← mul_assoc ((x+j).choose j),e,← mul_assoc] at a
  exact_mod_cast a

theorem L_nonneg (x j : ℕ) : 0 ≤ L x j := by
  unfold L H
  split <;> positivity

theorem L_bound (hx : j ≤ x) :
    L x j ≤ 1 / ((4:ℝ)^j * j ! * (x-j)!) := by
  rw [L,H,if_pos hx]
  field_simp
  nlinarith only [factorial_est hx]

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

open Real (exp)

theorem exp_L (x j : ℕ) {R t : ℝ} (hr : 0 ≤ R) (ht : 0 < t) :
    t^j * (R^x * L x j) ≤ exp (R + R*t/4) := by
  by_cases hx : j ≤ x
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (L_bound hx)
      (pow_nonneg hr x)) (pow_nonneg ht.le j)).trans ?_
    rw [Real.exp_add]
    apply le_trans _ (mul_le_mul (Real.pow_div_factorial_le_exp R hr (x-j))
      (Real.pow_div_factorial_le_exp (R*t/4) (by positivity) j) (by positivity)
      (Real.exp_pos _).le)
    rw [div_pow,mul_pow,show R^x=R^(x-j)*R^j by rw [← pow_add,Nat.sub_add_cancel hx]]
    exact le_of_eq (by ring)
  · simp only [L,H,if_neg hx,zero_div,mul_zero]
    exact (Real.exp_pos _).le

theorem wstep (hn : N+1 = 92*Q) (hi : i < N) :
    W N (i+1) * (↑(i+1)!:ℝ) ≤ W N i * i ! * (46*Q) := by
  have h : (N.choose (i+1):ℝ) * (i+1) = N.choose i * (↑(N-i):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N i
  have w := wp hi.le
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_assoc,mul_right_comm (W N i)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  have hq : (↑(N-i):ℝ) + (i+1:ℝ) = 92*Q := by
    exact_mod_cast (show N-i+(i+1)=92*Q by omega)
  have hx : (↑(N-i):ℝ)*(i+1:ℝ) ≤ (46*Q:ℝ)^2 := by
    nlinarith [sq_nonneg ((↑(N-i):ℝ)-(i+1))]
  rw [mul_pow,mul_pow,ws,ws,sq ((i:ℝ)+1),← mul_assoc,h,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem wspan (hn : N+1 = 92*Q) (hv : v ≤ i) (hi : i ≤ N) :
    W N i * (i !:ℝ) ≤ W N v * v ! * (46*Q)^(i-v) := by
  induction i, hv using Nat.le_induction with
  | base => simp
  | succ i hv ih =>
    apply (wstep hn hi).trans
    rw [show i+1-v=i-v+1 by omega,pow_succ,← mul_assoc _ _ (46*(Q:ℝ))]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

theorem wchoose (hv : v ≤ h) (hh : h ≤ N) :
    W N v * (N-v).choose (h-v) ≤ W N h * N.choose (h-v) := by
  have := wp hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,ws,ws]
  exact_mod_cast (show N.choose v * (N-v).choose (h-v)^2 ≤ N.choose h * N.choose (h-v)^2 by
    rw [sq,← mul_assoc,← Nat.choose_mul hv,mul_assoc,sq]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (by rw [← Nat.choose_symm hv];exact Nat.choose_le_choose _ hh)
      (Nat.choose_le_choose _ (by omega)))

theorem norms : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 73322/10000000 ∧ ‖r‖ ≤ 734/100000 ∧ ‖c‖ ≤ 1+1/10000 := by
  have ua : ‖a‖^2+‖b‖^2=1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,← Split.cn,← Split.cn,Complex.ofReal_one]
    have x : (starRingEnd ℂ) A₀ * A₀ = 1 := by
      rw [Split.cn,unit_a,one_pow,Complex.ofReal_one]
    simp [a,b,div_eq_mul_inv,map_ofNat]
    linear_combination x / 2
  have e : ‖b‖ ≤ 73322/10000000 := Tilt.angle
  have ha : ‖a‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
  have hl : 9999/10000 ≤ ‖a‖ := by nlinarith [norm_nonneg a,norm_nonneg b]
  have hr : ‖r‖ ≤ 734/100000 := by
    rw [r,norm_div,div_le_iff₀ (by linarith)]
    linarith
  refine ⟨ha,e,hr,(norm_sub_le a (r*b)).trans ?_⟩
  rw [norm_mul]
  nlinarith [norm_nonneg b]

theorem binomial (N j : ℕ) :
    (N.choose j:ℝ) * ‖b‖^j ≤ Real.exp ((N:ℝ) * (73322/10000000)) := by
  rw [Real.exp_nat_mul]
  apply le_trans (b:=(‖b‖+1)^N)
  · by_cases hj : j ≤ N
    · rw [add_pow]
      have h := Finset.single_le_sum
        (f:=fun i => ‖b‖^i * (1:ℝ)^(N-i) * N.choose i) (fun i _ => by positivity)
        (Finset.mem_range.mpr (show j < N+1 by omega))
      rw [mul_comm,← mul_one (‖b‖^j)]
      simpa only [one_pow,mul_one] using h
    · simp [Nat.choose_eq_zero_of_lt (by omega : N < j)];positivity
  · exact pow_le_pow_left₀ (by positivity)
      ((add_le_add_left norms.2.1 1).trans (Real.add_one_le_exp _)) _

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

theorem tail_estimate (hn : N+1=92*Q) (hv : v ≤ h) (hh : h ≤ N) :
    W N v * ‖last N h v‖ ≤ W N h * Real.exp (69/100 * Q) := by
  have wh := wp hh
  have wv := wp (hv.trans hh)
  have t : ‖c‖^v ≤ Real.exp ((N:ℝ)*(1/10000)) := by
    rw [Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) norms.2.2.2 v).trans
    apply (pow_le_pow_right₀ (by norm_num) (hv.trans hh)).trans
    rw [add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have t' : ‖a‖^(N-h) ≤ 1 := pow_le_one₀ (norm_nonneg _) norms.1
  have nt : (N:ℝ)+1=92*Q := by exact_mod_cast hn
  simp only [last,norm_mul,Complex.norm_natCast,norm_pow]
  calc
    _ = (W N v * (N-v).choose (h-v)) * ‖b‖^(h-v) * ‖c‖^v * ‖a‖^(N-h) := by ring
    _ ≤ (W N h * N.choose (h-v)) * ‖b‖^(h-v) * Real.exp ((N:ℝ)*(1/10000)) * 1 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (wchoose hv hh) (by positivity))
        t (by positivity) (by positivity)) t' (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_one,mul_assoc (W N h),mul_assoc (W N h)]
      apply mul_le_mul_of_nonneg_left _ wh.le
      apply (mul_le_mul_of_nonneg_right (binomial N (h-v)) (Real.exp_pos _).le).trans
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith

def R (Q : ℕ) : ℝ := 46*Q*‖r‖

theorem R_upper (Q : ℕ) : R Q ≤ 338/1000 * Q := by
  unfold R
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q,
    mul_le_mul_of_nonneg_left norms.2.2.1 (Nat.cast_nonneg (α:=ℝ) Q)]

theorem absD (j : ℕ) : |D j| = 2*j+1 := by
  simp only [D,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (show
    (0:ℝ) ≤ 2*j+1 by positivity)]

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

theorem pair_estimate (hn : N+1=92*Q) (hv : v < K) (hi : K ≤ i) (hi' : i ≤ N) (j : ℕ) :
    W N i * ‖leftF K i j * rightF K j v‖ ≤
      W N v * (R Q ^ (i-K) * L (i-K) j * (R Q ^ (K-1-v) * L (K-1-v) j) *
        R Q * (2*j+1)) := by
  let x := i-K
  let y := K-1-v
  have e : i-v=x+y+1 := by unfold x y;omega
  have h : K-v=y+1 := by unfold y;omega
  simp only [leftF,rightF,norm_mul,norm_div,norm_pow,Complex.norm_real,
    Complex.norm_natCast,Real.norm_eq_abs,absD,abs_of_nonneg (L_nonneg _ _)]
  rw [h]
  let z := L x j * L y j * ‖r‖^x * ‖r‖^(y+1) * (2*j+1) / (v !:ℝ)
  have hz : 0 ≤ z := by
    have := L_nonneg x j
    have := L_nonneg y j
    unfold z
    positivity
  calc
    _ = W N i * i ! * z := by unfold z x y;ring
    _ ≤ W N v * v ! * (46*Q)^(i-v) * z :=
      mul_le_mul_of_nonneg_right (wspan hn (by omega) hi') hz
    _ = _ := by
      rw [e,pow_succ,pow_add]
      unfold z R
      rw [mul_pow,mul_pow]
      dsimp [x,y]
      field_simp
      ring

theorem fall (Q x y j : ℕ) {t : ℝ} (ht : 0 < t) :
    R Q ^ x * L x j * (R Q ^ y * L y j) ≤
      Real.exp (2*R Q + R Q*t/2) / t^(2*j) := by
  have hr : 0 ≤ R Q := by unfold R;positivity
  have h := mul_le_mul (exp_L x j hr ht) (exp_L y j hr ht)
    (by have := L_nonneg y j;positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show R Q + R Q*t/4 + (R Q + R Q*t/4) = 2*R Q+R Q*t/2 by ring] at h
  rw [le_div_iff₀ (by positivity),pow_mul',sq]
  exact le_trans (le_of_eq (by ring)) h

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

open Real (exp)
def bound (Q j : ℕ) (t : ℝ) :=
  exp (69/100*Q) * (exp (2*R Q + R Q*t/2) / t^(2*j) * R Q * (2*j+1))

theorem term_bound (hn : N+1=92*Q) (hi : K ≤ i) (hi' : i ≤ N) (hh : h < K)
    (hv : v ≤ h) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    W N i * ‖leftF K i j * (rightF K j v * last N h v)‖ ≤ W N h * bound Q j t := by
  have wv := wp (show v ≤ N by omega)
  have hr : 0 ≤ R Q := by unfold R;positivity
  rw [← mul_assoc,norm_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (pair_estimate hn (hv.trans_lt hh) hi hi' j)
    (norm_nonneg _)).trans
  rw [mul_right_comm,bound,← mul_assoc (W N h)]
  exact mul_le_mul (tail_estimate hn hv (by omega))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fall _ _ _ _ ht) hr)
      (by positivity)) (by have := L_nonneg (i-K) j;have := L_nonneg (K-1-v) j;positivity)
    (by have := wp (show h ≤ N by omega);positivity)

theorem poly_exp (hq : 800000 ≤ Q) {z : ℝ} (hz : z ≤ 200*Q) : z ≤ exp (Q/100) := by
  have h : (800000:ℝ) ≤ Q := by exact_mod_cast hq
  have hp : (0:ℝ) < 200*Q := by linarith
  apply hz.trans
  rw [← Real.log_le_iff_le_exp hp]
  linarith [Gap.Primes.log_million hp]

theorem total_bound (hq : 800000 ≤ Q) (hn : N+1=92*Q) (hh : h ≤ N) (hj : j ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (↑(h+1:ℕ):ℝ) * bound Q j t ≤ exp ((14/10+169/1000*t)*Q) / t^(2*j) := by
  have hp : (N:ℝ)+1=92*Q := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ N := by exact_mod_cast hh
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  have hr : 0 ≤ R Q := by unfold R;positivity
  have e := R_upper Q
  have h₀ := poly_exp hq (show (h:ℝ)+1 ≤ 200*Q by linarith)
  have h₁ := poly_exp hq (show R Q ≤ 200*Q by linarith)
  have h₂ := poly_exp hq (show 2*(j:ℝ)+1 ≤ 200*Q by linarith)
  unfold bound
  push_cast
  apply (mul_le_mul h₀ (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
    (by positivity)) (by positivity)) (by positivity) (by positivity)).trans
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q]

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

open Real (exp)
theorem rotate_bound (hq : 800000 ≤ Q) (hn : N+1=92*Q) (hi : K ≤ i) (hi' : i ≤ N)
    (hh : h < K) (hj : j ≤ N) {t : ℝ} (ht : 0 < t) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤
      W N h * (exp ((14/10+169/1000*t)*Q) / t^(2*j)) := by
  have wh := wp (show h ≤ N by omega)
  rw [rowF,colF,if_pos hi]
  split
  · rw [tailF,Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wp hi').le).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.range (h+1))
      (g:=fun _ => W N h * bound Q j t) fun v hv =>
       term_bound hn hi hi' hh (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) j ht).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (total_bound hq hn (by omega) hj ht) wh.le
  · rw [zero_mul,norm_zero,mul_zero];positivity

theorem power_bound (Q j g w : ℕ) (hw : (14/10+169/1000*(2:ℝ)^g) ≤ w*(6931/10000:ℝ))
    {e : ℕ} (he : (w+267)*Q ≤ e+2*g*j) :
    exp ((14/10+169/1000*(2:ℝ)^g)*Q) / ((2:ℝ)^g)^(2*j) ≤
      2^e / ((2:ℝ)^267)^Q := by
  have he' : 14/10+169/1000*(2:ℝ)^g ≤ w*Real.log 2 :=
    hw.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity))
  have h : exp ((14/10+169/1000*(2:ℝ)^g)*Q) ≤ (2:ℝ)^(w*Q) := by
    rw [show (2:ℝ)^(w*Q)=exp (↑(w*Q:ℕ)*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],Real.exp_le_exp,Nat.cast_mul,
      mul_right_comm (w:ℝ)]
    exact mul_le_mul_of_nonneg_right he' (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by rw [Nat.add_mul] at he; nlinarith)

end
end OMA.A274721.Factorial

namespace OMA.A274721.Factorial
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Interpolation (Col)

def charge (Q j : ℕ) : ℕ :=
  if j < 2*Q then 273*Q-8*j
  else if j < 4*Q then 277*Q-10*j
  else if j < 8*Q then 285*Q-12*j
  else if j < 16*Q then 301*Q-14*j
  else if j < 20*Q then 332*Q-16*j
  else if j < 21*Q then 12*Q else 0

theorem charged (hq : 800000 ≤ Q) (hn : N+1=92*Q) (hi : K ≤ i) (hi' : i ≤ N)
    (hh : h < K) (hj : j ≤ N) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤ W N h * (2^(charge Q j) / ((2:ℝ)^267)^Q) := by
  have useScale (g w : ℕ) (hw : (14/10+169/1000*(2:ℝ)^g) ≤ w*(6931/10000:ℝ))
      (he : (w+267)*Q ≤ charge Q j+2*g*j) :=
    (rotate_bound hq hn hi hi' hh hj (show 0 < (2:ℝ)^g by positivity)).trans
      (mul_le_mul_of_nonneg_left (power_bound Q j g w hw he) (wp (by omega : h ≤ N)).le)
  unfold charge at useScale ⊢
  split_ifs at useScale ⊢
  · exact useScale 4 6 (by norm_num) (by omega)
  · exact useScale 5 10 (by norm_num) (by omega)
  · exact useScale 6 18 (by norm_num) (by omega)
  · exact useScale 7 34 (by norm_num) (by omega)
  all_goals exact useScale 8 65 (by norm_num) (by omega)

end
end OMA.A274721.Factorial

namespace OMA.A274721.Cut
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (charge charged rowF colF joined)
variable {N K n Q d i h e : ℕ}

structure Pair (N K : ℕ) where
  U : Index N → Index N → ℂ
  V : Index N → ℕ → ℂ
  identity : ∀ (i : Index N) {h}, h < K →
    (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h
  bound : ∀ Q, 800000 ≤ Q → N+1=92*Q → ∀ (i j : Index N) {h : ℕ}, h < K → K ≤ i.val →
    W N i.val * ‖U i j * V j h‖ ≤ W N h * (2^(charge Q j.val) / ((2:ℝ)^267)^Q)

def factors (hk : 2*K ≤ N) : Pair N K where
  U := fun i j => rowF K i.val j.val
  V := fun j h => colF N K j.val h
  identity := by
    intro i h hh
    rw [Fin.sum_univ_eq_sum_range (fun j => rowF K i.val j * colF N K j h)]
    exact joined hk hh (by omega)
  bound := by
    intro Q hq hn i j h hh hi
    exact charged hq hn hi (by omega) hh (by omega)

end
end OMA.A274721.Cut

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (charge charged rowF colF joined)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (pair_aux mulN mulN_prod sumN sumN_sum)
def ratio (Q h : ℕ) := ((180*Q:ℕ) - (h+1) : ℝ) / (h+1)

theorem ratio_pair (hq : 0 < Q) (hi : i < 89) (v u : Fin Q) :
    (((179-i:ℕ):ℝ) / (i+1)) ^ 2 ≤
      ratio Q (i*Q+v.val+u.val) * ratio Q (i*Q+v.rev.val+u.rev.val) := by
  let x := i*Q+v.val+u.val+1
  let y := (i+1)*Q
  have xx : 0 < (x:ℝ) := by unfold x; positivity
  have m : 2*y ≤ 180*Q := by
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
  have a : (((179-i:ℕ):ℝ) / (i+1)) = (↑(180*Q:ℕ)-y:ℝ)/y := by
    rw [Nat.cast_sub (by omega)]
    unfold y
    have q : (Q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring
  rw [a]
  have p := pair_aux (m:=↑(180*Q:ℕ)) xx g (by exact_mod_cast m)
  rw [← r] at p
  unfold x at p
  push_cast at p
  unfold ratio
  push_cast
  exact p

def line (N Q i : ℕ) : ℝ := ∏ v : Fin Q, W N (i*Q+v.val)

theorem choose_step (hn : N+1 = 180*Q) (h : ℕ) (hh : h < N) :
    W N (h+1)^2 = W N h^2 * ratio Q h := by
  rw [ws,ws,ratio,← hn,← mul_div_assoc]
  rw [eq_div_iff (by positivity)]
  have e := Nat.choose_succ_right_eq N h
  rw [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub,← Nat.cast_sub hh.le]
  exact_mod_cast e

theorem telescope (hn : N+1 = 180*Q) (h k : ℕ) (hh : h+k ≤ N) :
    W N (h+k)^2 = W N h^2 * ∏ u ∈ Finset.range k, ratio Q (h+u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,choose_step hn _ (by omega),ih (by omega),
      Finset.prod_range_succ,mul_assoc]

def box (Q i : ℕ) : ℝ := ∏ v : Fin Q, ∏ u : Fin Q, ratio Q (i*Q+v.val+u.val)

theorem line_box (hn : N+1 = 180*Q) (hi : i < 89) :
    line N Q (i+1)^2 = line N Q i^2 * box Q i := by
  rw [line,line,box,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have a := Nat.mul_le_mul_right Q (show i+2 ≤ 180 by omega)
  rw [Nat.add_mul] at a
  rw [Nat.add_mul,one_mul,Nat.add_right_comm,
    Fin.prod_univ_eq_prod_range (fun u => ratio Q (i*Q+v.val+u)),
    telescope hn _ _ (by omega)]

theorem box_bound (hq : 0 < Q) (hi : i < 89) :
    ((((179-i:ℕ):ℝ)/(i+1))^(Q*Q)) ≤ box Q i := by
  have hp (v u : Fin Q) : 0 ≤ ratio Q (i*Q+v.val+u.val) := by
    have a := Nat.mul_le_mul_right Q (show i+2 ≤ 180 by omega)
    rw [Nat.add_mul] at a
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show i*Q+v.val+u.val+1 ≤ 180*Q by omega))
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
  let c := (((179-i:ℕ):ℝ)/(i+1))^2
  have p : (c^Q)^Q = ∏ _ : Fin Q, ∏ _ : Fin Q, c := by simp
  rw [p]
  apply Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
  intro v _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun u _ => ratio_pair hq hi v u)

def value : ℕ → ℕ
  | 0 => 1
  | i+1 => value i * (179-i) / (i+1)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem val_test : ∀ i : Fin 90, 0 < value i.val ∧
    value (i.val+1) * (i.val+1) = value i.val * (179-i.val) := by
  decide +kernel

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (charge charged rowF colF joined)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (mulN mulN_prod sumN sumN_sum)
def jump (h : ℕ) : ℕ :=
  if h < 5 then 0 else if h < 14 then 1 else if h < 25 then 2 else
    if h < 37 then 3 else if h < 51 then 4 else 5

def band (h : ℕ) : ℕ :=
  if h < 5 then h else if h < 14 then h+9 else if h < 25 then h+15 else
    if h < 37 then h+19 else if h < 51 then h+22 else h+24

def off (h : ℕ) : ℕ := band h + 6 - 16*jump h

theorem band_lower (h : ℕ) : h ≤ band h := by unfold band; split_ifs <;> omega
theorem band_hi {h : ℕ} (hh : h < 65) : band h < 90 := by
  unfold band; split_ifs <;> omega
theorem band_strict : StrictMono band := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold band
  split_ifs <;> omega

theorem increasing (hn : N+1 = 180*Q) (hq : 0 < Q) {a b : ℕ} (ha : a ≤ b) (hb : b < 90) :
    (value b:ℝ)^(Q*Q) * line N Q a^2 ≤ (value a:ℝ)^(Q*Q) * line N Q b^2 := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have e : (value (b+1):ℝ) = value b * (((179-b:ℕ):ℝ)/(b+1)) := by
      rw [← mul_div_assoc,eq_div_iff (by positivity)]
      exact_mod_cast (val_test (⟨b,by omega⟩ : Fin 90)).2
    rw [e,mul_pow,line_box hn (show b < 89 by omega)]
    have u := box_bound hq (show b < 89 by omega)
    rw [mul_right_comm ((value b:ℝ)^(Q*Q)),← mul_assoc ((value a:ℝ)^(Q*Q))]
    exact mul_le_mul (ih (by omega)) u (by positivity) (by positivity)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem aux1711 : (2:ℕ)^1711 * mulN value 65 ≤ mulN (fun i => value (band i)) 65 := by
  decide +kernel

theorem folded (hn : N+1 = 180*Q) (hq : 0 < Q) :
    (2:ℝ)^(1711*(Q*Q)) * (∏ h : Fin 65, line N Q h.val)^2 ≤
      (∏ h : Fin 65, line N Q (band h.val))^2 := by
  have t := Finset.prod_le_prod (s:=Finset.univ) (fun (h : Fin 65) _ => by exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
    (fun (h : Fin 65) _ => increasing hn hq (band_lower h.val) (band_hi h.isLt))
  simp only [Finset.prod_mul_distrib,Finset.prod_pow,← Nat.cast_prod,mulN_prod] at t
  have y : 0 < (mulN value 65 : ℝ) := by
    rw [← mulN_prod]
    have h : 0 < ∏ i : Fin 65, value i.val := Finset.prod_pos
      (fun i _ => (val_test (⟨i.val,by omega⟩ : Fin 90)).1)
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (pow_pos y (Q*Q))
  rw [← mul_assoc,pow_mul (2:ℝ),← mul_pow,mul_comm (mulN value 65:ℝ)]
  refine le_trans ?_ t
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast aux1711) _) (sq_nonneg _)

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (charge charged rowF colF joined)
variable {N K n Q d i h e : ℕ}
abbrev Cell := Col 65
abbrev Rows (Q : ℕ) := Cell × Fin Q

def index : Cell → ℕ := Sum.elim (fun h => band h.val) (fun h => 179-band h.val)
def group : Cell → ℕ := Sum.elim (fun h => jump h.val) (fun h => 11-jump h.val)
def place : Cell → ℕ := Sum.elim (fun h => off h.val) (fun h => 15-off h.val)

set_option maxHeartbeats 800000 in
theorem bounds (x : Cell) :
    group x < 12 ∧ place x < 16 ∧ index x < 180 ∧ index x + 6 = 16*group x+place x := by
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

theorem e_bound (hn : N+1 = 180*Q) (r : Rows Q) : E r ≤ N := by
  have a := Nat.mul_le_mul_right Q (show index r.1+1 ≤ 180 from (bounds r.1).2.2.1)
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

theorem rows_card (Q : ℕ) : Fintype.card (Rows Q) = 130*Q := by
  simp [Rows,Cell,Col]

theorem mirror (hn : N+1 = 180*Q) {a : ℕ} (ha : a < 90) :
    line N Q (179-a) = line N Q a := by
  rw [line,line,← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin Q))
    (fun v => W N (a*Q+v.val))]
  apply Finset.prod_congr rfl
  intro v _
  change W _ _ = W _ (a*Q+v.rev.val)
  rw [Fin.val_rev]
  have h := Nat.mul_le_mul_right Q (show a+1 ≤ 180 by omega)
  rw [Nat.add_mul] at h
  rw [Nat.sub_mul, show 179*Q-a*Q+v.val=N-(a*Q+(Q-(v.val+1))) by omega]
  exact wsym (by omega)

theorem prod_rows (hn : N+1 = 180*Q) :
    (∏ r : Rows Q, W N (E r)) = (∏ i : Fin 65, line N Q (band i.val))^2 := by
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type,sq]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact mirror hn (band_hi i.isLt)

theorem low (hn : N+1 = 180*Q) (hq : 0 < Q) (hk : K+130=65*Q) :
    ∏ i : Fin K, W N i.val ≤ ∏ h : Fin 65, line N Q h.val := by
  let g (i : Fin K) : Fin 65 × Fin Q :=
    (⟨i.val/Q,(Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩,⟨i.val%Q,Nat.mod_lt _ hq⟩)
  let t (p : Fin 65 × Fin Q) := p.1.val*Q+p.2.val
  have q (i : Fin K) : t (g i)=i.val := by
    change i.val/Q*Q+i.val%Q=i.val
    rw [Nat.mul_comm,Nat.div_add_mod]
  let f : Fin K ↪ Fin 65 × Fin Q :=
    ⟨g,fun i j he => Fin.ext (by rw [← q i,← q j,he])⟩
  have u (i : Fin 65 × Fin Q) : 1 ≤ W N (t i) := by
    apply w1
    have h := Nat.mul_le_mul_right Q (show i.1.val+1 ≤ 65 from i.1.isLt)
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

theorem wprod (hn : N+1 = 180*Q) (hq : 0 < Q) (hk : K+130=65*Q)
    (f : Col K ↪ Rows Q) :
    (∏ i : Col K, W N (idx i)) * 2^(1711*(Q*Q)) ≤
      (∏ i, W N (E (f i))) * Z N ^ 260 := by
  have a : (∏ i : Col K, W N (idx i)) ≤ (∏ i : Fin 65, line N Q i.val)^2 := by
    rw [Fintype.prod_sum_type]
    simp only [idx,Sum.elim_inl,Sum.elim_inr,← sq]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (wp (by omega : i.val ≤ N)).le)
      (low hn hq hk) _
  have b := (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(1711*(Q*Q)))).trans
    (folded hn hq)
  rw [mul_comm (∏ i : Col K, W N (idx i))]
  refine b.trans ?_
  let s := Finset.univ.map f
  rw [← prod_rows hn,← Finset.prod_mul_prod_compl s (fun r => W N (E r))]
  have h : sᶜ.card = 260 := by
    simp only [s,Finset.card_compl,Finset.card_map,Finset.card_univ,rows_card,card_col]
    omega
  have g : (∏ i ∈ s, W N (E i)) = ∏ i, W N (E (f i)) := Finset.prod_map _ _ _
  rw [g,← h,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => (wp (e_bound hn i)).le) (fun i _ => wZ N _))
    (Finset.prod_nonneg fun i _ => (wp (e_bound hn (f i))).le)

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (charge charged rowF colF joined)
variable {N K n Q d i h e : ℕ}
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

theorem many_steps (hk : K+130=65*Q) : 2*K < Fintype.card (Steps Q) := by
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
    (hk : K+130=65*Q) (hf : F.natDegree < K) (hg : G.natDegree < K)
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
def spanE (Q : ℕ) := 256*Q

theorem arg_form (r : Rows Q) : 16*E r + 96*Q = remExp r + 256*Q*group r.1 := by
  have h := congrArg (fun i => i*Q) (bounds r.1).2.2.2
  unfold E remExp
  linarith

theorem rem_upper (r : Rows Q) : remExp r ≤ spanE Q := by
  unfold remExp spanE
  have h := Nat.mul_le_mul_right Q (show place r.1+1 ≤ 16 from (bounds r.1).2.1)
  rw [Nat.add_mul] at h
  omega

def den (Q : ℕ) (c : GaussianInt) := (J^(96*Q) * (star J)^(160*Q)) * c^12
def numerator (c : GaussianInt) (r : Rows Q) :=
  (-I)^E r * (J^remExp r * (star J)^(spanE Q-remExp r) *
    (star c)^group r.1 * c^(12-group r.1))

theorem num_id {c : GaussianInt} (sc : (J^n*c).im = -1) (hn : n=256*Q) (r : Rows Q) :
    ι (numerator c r) = ι (den Q c) * osc n c r := by
  have hr := rem_upper r
  have he : 16*E r + 96*Q = remExp r + n*group r.1 := by rw [hn,arg_form]
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  have hd : ι (J^(96*Q) * (star J)^(160*Q)) = ι (star J)^(spanE Q) * α^(96*Q) := by
    rw [map_mul,map_pow,map_pow,α,div_pow,
      show spanE Q = 160*Q+96*Q by unfold spanE;omega,pow_add]
    field_simp
  rw [den,map_mul,hd]
  simp only [numerator,osc,twist,A₀,mul_pow (-Complex.I),map_neg,map_I,
    ← pow_mul α 16,map_mul,map_pow,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(spanE Q) = ι (star J)^(spanE Q-remExp r) * ι (star J)^(remExp r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^12 = ι c^(12-group r.1) * ι c^group r.1 := by
    rw [← pow_add,Nat.sub_add_cancel (bounds r.1).1.le]
  have key : α^(16*E r) * α^(96*Q) = α^(remExp r) * (α^n)^group r.1 := by
    rw [← pow_add,he,pow_add,pow_mul α n]
  have t : ι J ^ remExp r = α^(remExp r) * ι (star J)^remExp r := by
    rw [α,div_pow]; field_simp
  rw [eq,eq',t]
  field_simp
  linear_combination -(ι (star c)^group r.1) * key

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

theorem integral_scale {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : n = 256*Q)
    (r : Rows Q) (i : Col K) :
    ι (integral Q K c r i) = scaleCol Q c i * grid n Q K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 0 < K ∧ K+130=65*Q) (_hn : n = 256*Q)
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
    (hk : 0 < K ∧ K+130=65*Q) (hn : n = 256*Q)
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
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (charge charged rowF colF joined)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (sumN sumN_sum)
def swap : Equiv.Perm Cell := Equiv.sumComm _ _
def flip (Q : ℕ) : Equiv.Perm (Rows Q) := Equiv.prodCongr swap Fin.revPerm

theorem si (a : Fin 65) : swap (.inl a) = .inr a := rfl
theorem sj (a : Fin 65) : swap (.inr a) = .inl a := rfl

theorem reflect_group (r : Rows Q) : group (flip Q r).1 = 11-group r.1 := by
  have h := bounds (swap r.1)
  change group (swap r.1) = _
  cases hr : r.1 <;> rw [hr] at h <;>
    simp only [group,si,sj,
      Sum.elim_inl,Sum.elim_inr] at *; omega

theorem reflect_place (r : Rows Q) : place (flip Q r).1 = 15-place r.1 := by
  have h := bounds (swap r.1)
  change place (swap r.1) = _
  cases hr : r.1 <;> rw [hr] at h <;>
    simp only [place,si,sj,
      Sum.elim_inl,Sum.elim_inr] at *; omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem sum_g : ∑ a : Cell, (6-group a) = 197 := by
  simp only [Fintype.sum_sum_type,group,Sum.elim_inl,Sum.elim_inr]
  rw [sumN_sum (fun h => 6-jump h),
    sumN_sum (fun h => 6-(11-jump h))]
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem sum_p : ∑ a : Cell, (15-2*place a) = 383 := by
  simp only [Fintype.sum_sum_type,place,Sum.elim_inl,Sum.elim_inr]
  rw [sumN_sum (fun h => 15-2*off h),
    sumN_sum (fun h => 15-2*(15-off h))]
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem sum_c : ∑ a : Cell, (if place a < 8 then 1 else 0 : ℕ) = 65 := by
  simp only [Fintype.sum_sum_type,place,Sum.elim_inl,Sum.elim_inr]
  refine (congrArg₂ (· + ·) (sumN_sum (fun h => if off h < 8 then 1 else 0) 65)
    (sumN_sum (fun h => if 15-off h < 8 then 1 else 0) 65)).trans ?_
  decide +kernel

theorem band_def (p Q : ℕ) :
    2 * (∑ v : Fin Q, (8*Q-(p*Q+v.val))) =
      (15-2*p)*(Q*Q) + (if p < 8 then 1 else 0)*Q := by
  by_cases h : p < 8
  · have h1 := Nat.mul_le_mul_right Q (show p+1 ≤ 8 from h)
    rw [Nat.add_mul] at h1
    have e : ∑ v : Fin Q, (8*Q-(p*Q+v.val)) =
        ∑ v : Fin Q, ((7*Q-p*Q)+(Q-v.val)) := by
      apply Finset.sum_congr rfl
      intro v _
      omega
    rw [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,if_pos h]
    have a := Sharp.range_sum Q Q le_rfl
    rw [Nat.mul_add,two_mul (∑ v : Fin Q, (Q-v.val)),a,Nat.mul_sub,Nat.sub_mul]
    have b := Nat.mul_le_mul_right (Q*Q) (show 2*p ≤ 15 by omega)
    have c := Nat.mul_le_mul_left Q (show p*Q ≤ 7*Q by omega)
    have t : 2*p*(Q*Q)=2*(Q*(p*Q)) := by ring
    have u : Q*(7*Q)=7*(Q*Q) := by ring
    rw [Nat.mul_add Q Q 1]
    omega
  · have a := Nat.mul_le_mul_right Q (le_of_not_gt h)
    have b (v : Fin Q) : 8*Q-(p*Q+v.val)=0 := by omega
    simp [b,h,show 15-2*p=0 by omega]

theorem total_def (Q : ℕ) :
    2 * (∑ r : Rows Q, (8*Q-(place r.1*Q+r.2.val))) = 383*(Q*Q)+65*Q := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  simp only [band_def,Finset.sum_add_distrib,← Finset.sum_mul,sum_p,sum_c]

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (charge charged rowF colF joined)
variable {N K n Q d i h e : ℕ}
def pay (Q : ℕ) := 3064*(Q*Q)+520*Q
def shared (Q K : ℕ) := 128*Q*K-pay Q

theorem first_cost (f : Fin K ↪ Rows Q) :
    6*K-197*Q ≤ ∑ i, group (f i).1 := by
  have a := Sharp.floor_sum f (fun x => group x.1) 6
  have h : (∑ x : Rows Q, (6-group x.1)) = Q*197 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      ← Finset.mul_sum,sum_g]
  rw [h,Fintype.card_fin,Nat.mul_comm Q 197] at a
  omega

theorem other_first (hq : 400000 ≤ Q) (hk : K+130=65*Q) (f : Fin K ↪ Rows Q) :
    7*K-197*Q ≤ ∑ i, (12-group (f i).1) := by
  have b := first_cost (f.trans (flip Q).toEmbedding)
  have h : 7*K-197*Q = (6*K-197*Q) + ∑ _ : Fin K, 1 := by simp; omega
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
  have a := Sharp.floor_sum f (fun x => place x.1*Q+x.2.val) (8*Q)
  rw [Fintype.card_fin] at a
  have b := total_def Q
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
  have a := Nat.mul_le_mul_right Q (show place (f i).1+1 ≤ 16 from (bounds (f i).1).2.1)
  rw [Nat.add_mul] at a
  change 16*(15*Q-place (f i).1*Q+(f i).2.rev.val) ≤ _
  rw [Fin.val_rev]
  omega

def common (Q K : ℕ) (c : GaussianInt) :=
  (J^(shared Q K) * star J^(shared Q K)) * star c^(6*K-197*Q) * c^(7*K-197*Q)

theorem numerator_prod (hq : 400000 ≤ Q) (hk : K+130=65*Q)
    (c : GaussianInt) (f : Fin K ↪ Rows Q) :
    common Q K c ∣ ∏ i, numerator c (f i) := by
  simp only [numerator,common,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow J (exponent_cost f)) (pow_dvd_pow (star J) (other_cost f)))
    (pow_dvd_pow (star c) (first_cost f))) (pow_dvd_pow c (other_first hq hk f))

theorem common_abs (Q K : ℕ) (c : GaussianInt) :
    mag (common Q K c) = 17^(shared Q K) * mag c ^ ((6*K-197*Q)+(7*K-197*Q)) := by
  have h1 : mag J ^ 2 = 17 := Near.norm_pi
  have h2 (a : GaussianInt) : mag (star a) = mag a := by
    unfold mag
    rw [GaussianInt.toComplex_star,Complex.norm_conj]
  have h3 (a : GaussianInt) (i : ℕ) : mag (a^i) = mag a ^ i := by simp [mag]
  rw [common,mag_mul,mag_mul,mag_mul,h3,h3,h3,h3,h2,h2,← pow_two,← pow_mul,
    Nat.mul_comm (shared Q K) 2,pow_mul,h1,mul_assoc,← pow_add]

theorem den_abs (Q : ℕ) (c : GaussianInt) :
    ‖ι (den Q c)‖ = 17^(128*Q) * mag c ^ 12 := by
  rw [den,map_mul,map_mul,map_pow,map_pow,map_pow,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_pow,length_star,← pow_add,show 96*Q+160*Q=2*(128*Q) by omega,pow_mul,Near.norm_pi]
  rfl

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (exp_L L L_nonneg norms a b c r last wchoose binomial leftF rightF rowF colF tailF absD)
open Real (exp)
theorem wstep (hn : N+1 = 180*Q) (hi : i < N) :
    W N (i+1) * (↑(i+1)!:ℝ) ≤ W N i * i ! * (90*Q) := by
  have h : (N.choose (i+1):ℝ) * (i+1) = N.choose i * (↑(N-i):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N i
  have w := wp hi.le
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_assoc,mul_right_comm (W N i)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  have hq : (↑(N-i):ℝ) + (i+1:ℝ) = 180*Q := by
    exact_mod_cast (show N-i+(i+1)=180*Q by omega)
  have hx : (↑(N-i):ℝ)*(i+1:ℝ) ≤ (90*Q:ℝ)^2 := by
    nlinarith [sq_nonneg ((↑(N-i):ℝ)-(i+1))]
  rw [mul_pow,mul_pow,ws,ws,sq ((i:ℝ)+1),← mul_assoc,h,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem wspan (hn : N+1 = 180*Q) (hv : v ≤ i) (hi : i ≤ N) :
    W N i * (i !:ℝ) ≤ W N v * v ! * (90*Q)^(i-v) := by
  induction i, hv using Nat.le_induction with
  | base => simp
  | succ i hv ih =>
    apply (wstep hn hi).trans
    rw [show i+1-v=i-v+1 by omega,pow_succ,← mul_assoc _ _ (90*(Q:ℝ))]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
theorem tail_estimate (hn : N+1=180*Q) (hv : v ≤ h) (hh : h ≤ N) :
    W N v * ‖last N h v‖ ≤ W N h * Real.exp (134/100 * Q) := by
  have wh := wp hh
  have wv := wp (hv.trans hh)
  have t : ‖c‖^v ≤ Real.exp ((N:ℝ)*(1/10000)) := by
    rw [Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) norms.2.2.2 v).trans
    apply (pow_le_pow_right₀ (by norm_num) (hv.trans hh)).trans
    rw [add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have t' : ‖a‖^(N-h) ≤ 1 := pow_le_one₀ (norm_nonneg _) norms.1
  have nt : (N:ℝ)+1=180*Q := by exact_mod_cast hn
  simp only [last,norm_mul,Complex.norm_natCast,norm_pow]
  calc
    _ = (W N v * (N-v).choose (h-v)) * ‖b‖^(h-v) * ‖c‖^v * ‖a‖^(N-h) := by ring
    _ ≤ (W N h * N.choose (h-v)) * ‖b‖^(h-v) * Real.exp ((N:ℝ)*(1/10000)) * 1 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (wchoose hv hh) (by positivity))
        t (by positivity) (by positivity)) t' (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_one,mul_assoc (W N h),mul_assoc (W N h)]
      apply mul_le_mul_of_nonneg_left _ wh.le
      apply (mul_le_mul_of_nonneg_right (binomial N (h-v)) (Real.exp_pos _).le).trans
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith

def R (Q : ℕ) : ℝ := 90*Q*‖r‖

theorem R_upper (Q : ℕ) : R Q ≤ 6606/10000 * Q := by
  unfold R
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q,
    mul_le_mul_of_nonneg_left norms.2.2.1 (Nat.cast_nonneg (α:=ℝ) Q)]

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (exp_L L L_nonneg norms a b c r last wchoose binomial leftF rightF rowF colF tailF absD)
open Real (exp)
theorem pair_estimate (hn : N+1=180*Q) (hv : v < K) (hi : K ≤ i) (hi' : i ≤ N) (j : ℕ) :
    W N i * ‖leftF K i j * rightF K j v‖ ≤
      W N v * (R Q ^ (i-K) * L (i-K) j * (R Q ^ (K-1-v) * L (K-1-v) j) *
        R Q * (2*j+1)) := by
  let x := i-K
  let y := K-1-v
  have e : i-v=x+y+1 := by unfold x y;omega
  have h : K-v=y+1 := by unfold y;omega
  simp only [leftF,rightF,norm_mul,norm_div,norm_pow,Complex.norm_real,
    Complex.norm_natCast,Real.norm_eq_abs,absD,abs_of_nonneg (L_nonneg _ _)]
  rw [h]
  let z := L x j * L y j * ‖r‖^x * ‖r‖^(y+1) * (2*j+1) / (v !:ℝ)
  have hz : 0 ≤ z := by
    have := L_nonneg x j
    have := L_nonneg y j
    unfold z
    positivity
  calc
    _ = W N i * i ! * z := by unfold z x y;ring
    _ ≤ W N v * v ! * (90*Q)^(i-v) * z :=
      mul_le_mul_of_nonneg_right (wspan hn (by omega) hi') hz
    _ = _ := by
      rw [e,pow_succ,pow_add]
      unfold z R
      rw [mul_pow,mul_pow]
      dsimp [x,y]
      field_simp
      ring

theorem fall (Q x y j : ℕ) {t : ℝ} (ht : 0 < t) :
    R Q ^ x * L x j * (R Q ^ y * L y j) ≤
      Real.exp (2*R Q + R Q*t/2) / t^(2*j) := by
  have hr : 0 ≤ R Q := by unfold R;positivity
  have h := mul_le_mul (exp_L x j hr ht) (exp_L y j hr ht)
    (by have := L_nonneg y j;positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show R Q + R Q*t/4 + (R Q + R Q*t/4) = 2*R Q+R Q*t/2 by ring] at h
  rw [le_div_iff₀ (by positivity),pow_mul',sq]
  exact le_trans (le_of_eq (by ring)) h
def bound (Q j : ℕ) (t : ℝ) :=
  exp (134/100*Q) * (exp (2*R Q + R Q*t/2) / t^(2*j) * R Q * (2*j+1))

theorem term_bound (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N) (hh : h < K)
    (hv : v ≤ h) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    W N i * ‖leftF K i j * (rightF K j v * last N h v)‖ ≤ W N h * bound Q j t := by
  have wv := wp (show v ≤ N by omega)
  have hr : 0 ≤ R Q := by unfold R;positivity
  rw [← mul_assoc,norm_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (pair_estimate hn (hv.trans_lt hh) hi hi' j)
    (norm_nonneg _)).trans
  rw [mul_right_comm,bound,← mul_assoc (W N h)]
  exact mul_le_mul (tail_estimate hn hv (by omega))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fall _ _ _ _ ht) hr)
      (by positivity)) (by have := L_nonneg (i-K) j;have := L_nonneg (K-1-v) j;positivity)
    (by have := wp (show h ≤ N by omega);positivity)

theorem poly_exp (hq : 400000 ≤ Q) {z : ℝ} (hz : z ≤ 400*Q) : z ≤ exp (Q/100) := by
  have h : (400000:ℝ) ≤ Q := by exact_mod_cast hq
  have hp : (0:ℝ) < 400*Q := by linarith
  apply hz.trans
  rw [← Real.log_le_iff_le_exp hp]
  linarith [Gap.Primes.log_million hp]

theorem total_bound (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hh : h ≤ N) (hj : j ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (↑(h+1:ℕ):ℝ) * bound Q j t ≤ exp ((27/10+3303/10000*t)*Q) / t^(2*j) := by
  have hp : (N:ℝ)+1=180*Q := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ N := by exact_mod_cast hh
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  have hr : 0 ≤ R Q := by unfold R;positivity
  have e := R_upper Q
  have h₀ := poly_exp hq (show (h:ℝ)+1 ≤ 400*Q by linarith)
  have h₁ := poly_exp hq (show R Q ≤ 400*Q by linarith)
  have h₂ := poly_exp hq (show 2*(j:ℝ)+1 ≤ 400*Q by linarith)
  unfold bound
  push_cast
  apply (mul_le_mul h₀ (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
    (by positivity)) (by positivity)) (by positivity) (by positivity)).trans
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q]

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (exp_L L L_nonneg norms a b c r last wchoose binomial leftF rightF rowF colF tailF absD)
open Real (exp)
theorem rotate_bound (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N)
    (hh : h < K) (hj : j ≤ N) {t : ℝ} (ht : 0 < t) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤
      W N h * (exp ((27/10+3303/10000*t)*Q) / t^(2*j)) := by
  have wh := wp (show h ≤ N by omega)
  rw [rowF,colF,if_pos hi]
  split
  · rw [tailF,Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wp hi').le).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.range (h+1))
      (g:=fun _ => W N h * bound Q j t) fun v hv =>
       term_bound hn hi hi' hh (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) j ht).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (total_bound hq hn (by omega) hj ht) wh.le
  · rw [zero_mul,norm_zero,mul_zero];positivity

theorem power_bound (Q j g w : ℕ) (hw : (27/10+3303/10000*(2:ℝ)^g) ≤ w*(6931/10000:ℝ))
    {e : ℕ} (he : (w+535)*Q ≤ e+2*g*j) :
    exp ((27/10+3303/10000*(2:ℝ)^g)*Q) / ((2:ℝ)^g)^(2*j) ≤
      2^e / ((2:ℝ)^535)^Q := by
  have he' : 27/10+3303/10000*(2:ℝ)^g ≤ w*Real.log 2 :=
    hw.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity))
  have h : exp ((27/10+3303/10000*(2:ℝ)^g)*Q) ≤ (2:ℝ)^(w*Q) := by
    rw [show (2:ℝ)^(w*Q)=exp (↑(w*Q:ℕ)*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],Real.exp_le_exp,Nat.cast_mul,
      mul_right_comm (w:ℝ)]
    exact mul_le_mul_of_nonneg_right he' (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by rw [Nat.add_mul] at he; nlinarith)
def charge (Q j : ℕ) : ℕ :=
  if j < 4*Q then 547*Q-8*j
  else if j < 8*Q then 555*Q-10*j
  else if j < 15*Q then 570*Q-12*j
  else if j < 31*Q then 600*Q-14*j
  else if j < 41*Q then 661*Q-16*j
  else if j < 42*Q then 5*Q else 0

theorem charged (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N)
    (hh : h < K) (hj : j ≤ N) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤ W N h * (2^(charge Q j) / ((2:ℝ)^535)^Q) := by
  have useScale (g w : ℕ) (hw : (27/10+3303/10000*(2:ℝ)^g) ≤ w*(6931/10000:ℝ))
      (he : (w+535)*Q ≤ charge Q j+2*g*j) :=
    (rotate_bound hq hn hi hi' hh hj (show 0 < (2:ℝ)^g by positivity)).trans
      (mul_le_mul_of_nonneg_left (power_bound Q j g w hw he) (wp (by omega : h ≤ N)).le)
  unfold charge at useScale ⊢
  split_ifs at useScale ⊢
  · exact useScale 4 12 (by norm_num) (by omega)
  · exact useScale 5 20 (by norm_num) (by omega)
  · exact useScale 6 35 (by norm_num) (by omega)
  · exact useScale 7 65 (by norm_num) (by omega)
  all_goals exact useScale 8 126 (by norm_num) (by omega)

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
variable {N K n Q d i h e : ℕ}
structure Pair (N K : ℕ) where
  U : Index N → Index N → ℂ
  V : Index N → ℕ → ℂ
  identity : ∀ (i : Index N) {h}, h < K →
    (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h
  bound : ∀ Q, 400000 ≤ Q → N+1=180*Q → ∀ (i j : Index N) {h : ℕ}, h < K → K ≤ i.val →
    W N i.val * ‖U i j * V j h‖ ≤ W N h * (2^(charge Q j.val) / ((2:ℝ)^535)^Q)

def factors (hk : 2*K ≤ N) : Pair N K where
  U := fun i j => rowF K i.val j.val
  V := fun j h => colF N K j.val h
  identity := by
    intro i h hh
    rw [Fin.sum_univ_eq_sum_range (fun j => rowF K i.val j * colF N K j h)]
    exact joined hk hh (by omega)
  bound := by
    intro Q hq hn i j h hh hi
    exact charged hq hn hi (by omega) hh (by omega)

end
end OMA.A274721.Wide

namespace OMA.A274721.Wide
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Tilt (power_comparison)
open OMA.A274721.Bands (large_power)
theorem poly_cost (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q) :
    (N+2:ℝ)^(K+K) * (2*K).factorial ≤ 2^(3*(Q*Q)) := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^(2*K)) := by
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have t : (2*(K:ℝ)) ≤ N+2 := by exact_mod_cast (show 2*K ≤ N+2 by omega)
  have b : (N:ℝ)+2 ≤ 2^(Q/100) := by
    exact_mod_cast (show N+2 ≤ 20000*(Q/100+1) by omega).trans
      (large_power (by omega))
  have a : (Q/100)*(K+K+2*K) ≤ 3*(Q*Q) := by
    have y := Nat.mul_le_mul (show 100*(Q/100) ≤ Q by omega)
      (show K+K+2*K ≤ 260*Q by omega)
    nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (e.trans (pow_le_pow_left₀ (by positivity) t _)) (by positivity)) ?_
  rw [← pow_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) b _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) a

theorem anchor (hq : 400000 ≤ Q) : (17:ℝ)^pay Q ≤ 2^(12525*(Q*Q)) := by
  apply power_comparison (a:=57) (b:=233) (by norm_num) (by decide) (by norm_num)
  unfold pay
  nlinarith [Nat.mul_le_mul_right Q hq]

theorem exp_grid (hk : K+130=65*Q) (hn : N+1=180*Q) :
    K*(N+1-K)+130*N ≤ 7475*(Q*Q)+32000*Q := by
  rw [show N+1-K=115*Q+130 by omega]
  have a := Nat.mul_le_mul (show K ≤ 65*Q by omega) (le_refl (115*Q+130))
  nlinarith

end
end OMA.A274721.Wide

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
def pot (Q i : ℕ) : ℝ :=
  ∑ t ∈ Finset.range i, (((t:ℝ)+1)-90*Q)^2 / (16200*(Q:ℝ)^2)

theorem pot_step (Q i : ℕ) :
    pot Q (i+1) = pot Q i + (((i:ℝ)+1)-90*Q)^2 / (16200*(Q:ℝ)^2) :=
  Finset.sum_range_succ _ _

theorem pot_mono (Q : ℕ) : Monotone (pot Q) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [pot_step]
  exact le_add_of_nonneg_right (by positivity)

theorem gain_step {u : ℝ} (hq : 0 < Q) :
    u*(180*Q-u) ≤ (90*(Q:ℝ))^2 * exp (-2*((u-90*Q)^2/(16200*Q^2))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _))
  have : (Q:ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  ring

theorem ratio_step (hn : N+1 = 180*Q) (hi : i < N) :
    W N (i+1) * (↑(i+1)!:ℝ) ≤ W N i * i ! * (90*Q) * exp (pot Q i - pot Q (i+1)) := by
  have h : (N.choose (i+1):ℝ) * (i+1) = N.choose i * (↑(N-i):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N i
  have w := wp hi.le
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_assoc,mul_right_comm (W N i),
    mul_right_comm (W N i * (90*(Q:ℝ)))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  have hq : (↑(N-i):ℝ) + (i+1:ℝ) = 180*Q := by
    exact_mod_cast (show N-i+(i+1)=180*Q by omega)
  rw [mul_pow,mul_pow,mul_pow,ws,ws,sq ((i:ℝ)+1),← mul_assoc,h,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_nat_mul,pot_step,show (↑(N-i):ℝ) = 180*Q-(i+1) by linarith,mul_comm _ ((i:ℝ)+1)]
  rw [show (↑(2:ℕ):ℝ)*(pot Q i - (pot Q i + (((i:ℝ)+1)-90*Q)^2 / (16200*(Q:ℝ)^2))) =
    -2*((((i:ℝ)+1)-90*Q)^2 / (16200*(Q:ℝ)^2)) by push_cast;ring]
  exact gain_step (by omega)

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
theorem ratio_span (hn : N+1 = 180*Q) (hv : v ≤ i) (hi : i ≤ N) :
    W N i * (i !:ℝ) ≤ W N v * v ! * (90*Q)^(i-v) * exp (pot Q v - pot Q i) := by
  induction i, hv using Nat.le_induction with
  | base => simp
  | succ i hv ih =>
    apply (ratio_step hn hi).trans
    rw [show i+1-v=i-v+1 by omega,pow_succ,
      show pot Q v - pot Q (i+1) = pot Q v - pot Q i + (pot Q i - pot Q (i+1)) by ring,
      Real.exp_add]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ih (by omega))
      (by positivity : 0 ≤ 90*(Q:ℝ))) (Real.exp_pos _).le).trans_eq (by ring)

theorem central (Q K j : ℕ) (hk : j < K) :
    pot Q (K+j) - pot Q (K-1-j) =
      (2*(j:ℝ)+1)*(((K:ℝ)-90*Q)^2+j*((j:ℝ)+1)/3)/(16200*(Q:ℝ)^2) := by
  induction j with
  | zero =>
    have e := pot_step Q (K-1)
    rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega)] at e
    simp only [Nat.add_zero,Nat.sub_zero]
    rw [e]
    push_cast
    ring
  | succ j ih =>
    have e := pot_step Q (K-1-(j+1))
    rw [show K-1-(j+1)+1=K-1-j by omega,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at e
    have h := ih (by omega)
    rw [e] at h
    rw [← Nat.add_assoc,pot_step]
    push_cast at h ⊢
    linear_combination h

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
theorem central_bound {q k y z : ℝ} (hq : 0 < q) (hk : k ≤ 65*q)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (625+z^2)/8100*y-2*z^3/24300*q ≤
      (2*y+1)*((k-90*q)^2+y*(y+1)/3)/(16200*q^2) := by
  have h0 : (25*q)^2 ≤ (k-90*q)^2 := by
    rw [← neg_sq (k-90*q)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [le_div_iff₀ (by positivity)]
  have h := mul_nonneg (sq_nonneg (y-z*q)) (show 0 ≤ y+2*z*q by positivity)
  calc
    _ ≤ 2*y*((25*q)^2+y*y/3) := by linarith
    _ ≤ _ := by gcongr <;> linarith

def rebate (Q j : ℕ) (z : ℝ) :=
  (625+z^2)/8100*j-2*z^3/24300*Q

theorem pot_gain (hq : 0 < Q) (hk : K ≤ 65*Q) (hv : j ≤ K-1-v)
    (hv' : v < K) (hi : K ≤ i) (hj : j ≤ i-K) {z : ℝ} (hz : 0 ≤ z) :
    rebate Q j z ≤ pot Q i - pot Q v := by
  refine le_trans ?_ (sub_le_sub (pot_mono Q (show K+j ≤ i by omega))
    (pot_mono Q (show v ≤ K-1-j by omega)))
  rw [central _ _ _ (by omega)]
  exact central_bound (by positivity) (by exact_mod_cast hk) (by positivity) hz

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
theorem tail_coeff (hn : N+1=180*Q) (hv : v ≤ h) (hh : h ≤ N) :
    W N v * (N-v).choose (h-v) * ‖b‖^(h-v) ≤ W N h * exp ((90*(Q:ℝ))*‖b‖) := by
  have wv := wp (hv.trans hh)
  have wh := wp hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp _ (by positivity) (h-v)) wh.le)
  rw [mul_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < W N v * (v !:ℝ) by positivity)
  have e : W N v ^ 2 * (N-v).choose (h-v) * v ! * (h-v)! = W N h ^ 2 * h ! := by
    rw [ws,ws]
    exact_mod_cast (show N.choose v * (N-v).choose (h-v) * v ! * (h-v)! = N.choose h * (h !) by
      rw [← Nat.choose_mul hv,mul_assoc _ (h.choose v),mul_assoc (N.choose h),Nat.choose_mul_factorial_mul_factorial hv])
  calc
    _ = (W N v ^ 2 * (N-v).choose (h-v) * v ! * (h-v)!) * ‖b‖^(h-v) := by ring
    _ = W N h * h ! * (W N h * ‖b‖^(h-v)) := by rw [e];ring
    _ ≤ W N v * v ! * (90*Q)^(h-v) * (W N h * ‖b‖^(h-v)) :=
      mul_le_mul_of_nonneg_right (Wide.wspan hn hv hh) (by positivity)
    _ = _ := by ring

theorem tail_estimate (hn : N+1=180*Q) (hv : v ≤ h) (hh : h ≤ N) :
    W N v * ‖last N h v‖ ≤ W N h * Real.exp (68/100 * Q) := by
  have wh := wp hh
  have wv := wp (hv.trans hh)
  have t : ‖c‖^v ≤ Real.exp ((N:ℝ)*(1/10000)) := by
    rw [Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) norms.2.2.2 v).trans
    apply (pow_le_pow_right₀ (by norm_num) (hv.trans hh)).trans
    rw [add_comm]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have t' : ‖a‖^(N-h) ≤ 1 := pow_le_one₀ (norm_nonneg _) norms.1
  have nt : (N:ℝ)+1=180*Q := by exact_mod_cast hn
  simp only [last,norm_mul,Complex.norm_natCast,norm_pow]
  calc
    _ = (W N v * (N-v).choose (h-v)) * ‖b‖^(h-v) * ‖c‖^v * ‖a‖^(N-h) := by ring
    _ ≤ (W N h * exp ((90*(Q:ℝ))*‖b‖)) * Real.exp ((N:ℝ)*(1/10000)) * 1 :=
      mul_le_mul (mul_le_mul (tail_coeff hn hv hh)
        t (by positivity) (by positivity)) t' (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_one,mul_assoc (W N h)]
      apply mul_le_mul_of_nonneg_left _ wh.le
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left norms.2.1 (Nat.cast_nonneg (α:=ℝ) Q)]

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
theorem pair_estimate (hn : N+1=180*Q) (hv : v < K) (hi : K ≤ i) (hi' : i ≤ N) (j : ℕ)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w) :
    W N i * ‖leftF K i j * rightF K j v‖ ≤
      W N v * (R Q ^ (i-K) * L (i-K) j * (R Q ^ (K-1-v) * L (K-1-v) j) *
        R Q * (2*j+1)) * exp (-rebate Q j w) := by
  let x := i-K
  let y := K-1-v
  have e : i-v=x+y+1 := by unfold x y;omega
  have h : K-v=y+1 := by unfold y;omega
  simp only [leftF,rightF,norm_mul,norm_div,norm_pow,Complex.norm_real,
    Complex.norm_natCast,Real.norm_eq_abs,absD,abs_of_nonneg (L_nonneg _ _)]
  rw [h]
  let z := L x j * L y j * ‖r‖^x * ‖r‖^(y+1) * (2*j+1) / (v !:ℝ)
  have hz : 0 ≤ z := by
    have := L_nonneg x j
    have := L_nonneg y j
    unfold z
    positivity
  have hg : exp (pot Q v - pot Q i) * z ≤ exp (-rebate Q j w) * z := by
    by_cases hx : j ≤ x
    · by_cases hy : j ≤ y
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hz
        linarith [pot_gain (show 0 < Q by omega) hk hy hv hi hx hw]
      · simp [z,L,Factorial.H,hy]
    · simp [z,L,Factorial.H,hx]
  calc
    _ = W N i * i ! * z := by unfold z x y;ring
    _ ≤ W N v * v ! * (90*Q)^(i-v) * exp (pot Q v - pot Q i) * z :=
      mul_le_mul_of_nonneg_right (ratio_span hn (by omega) hi') hz
    _ ≤ W N v * v ! * (90*Q)^(i-v) * (exp (-rebate Q j w) * z) := by
      rw [mul_assoc _ (exp _) z]
      exact mul_le_mul_of_nonneg_left hg (by have := wp (show v ≤ N by omega);positivity)
    _ = _ := by
      rw [e,pow_succ,pow_add]
      unfold z R
      rw [mul_pow,mul_pow]
      dsimp [x,y]
      field_simp
      ring

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
def bound (Q j : ℕ) (t : ℝ) :=
  exp (68/100*Q) * (exp (2*R Q + R Q*t/2) / t^(2*j) * R Q * (2*j+1))

theorem term_bound (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N) (hh : h < K)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w) (hv : v ≤ h) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    W N i * ‖leftF K i j * (rightF K j v * last N h v)‖ ≤ W N h * bound Q j t * exp (-rebate Q j w) := by
  have wv := wp (show v ≤ N by omega)
  have hr : 0 ≤ R Q := by unfold R;positivity
  rw [← mul_assoc,norm_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (pair_estimate hn (hv.trans_lt hh) hi hi' j hk hw)
    (norm_nonneg _)).trans
  rw [mul_right_comm _ (exp _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_right_comm,bound,← mul_assoc (W N h)]
  exact mul_le_mul (tail_estimate hn hv (by omega))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fall _ _ _ _ ht) hr)
      (by positivity)) (by have := L_nonneg (i-K) j;have := L_nonneg (K-1-v) j;positivity)
    (by have := wp (show h ≤ N by omega);positivity)

theorem total_bound (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hh : h ≤ N) (hj : j ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (↑(h+1:ℕ):ℝ) * bound Q j t ≤ exp ((204/100+3303/10000*t)*Q) / t^(2*j) := by
  have hp : (N:ℝ)+1=180*Q := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ N := by exact_mod_cast hh
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  have hr : 0 ≤ R Q := by unfold R;positivity
  have e := R_upper Q
  have h₀ := poly_exp hq (show (h:ℝ)+1 ≤ 400*Q by linarith)
  have h₁ := poly_exp hq (show R Q ≤ 400*Q by linarith)
  have h₂ := poly_exp hq (show 2*(j:ℝ)+1 ≤ 400*Q by linarith)
  unfold bound
  push_cast
  apply (mul_le_mul h₀ (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
    (by positivity)) (by positivity)) (by positivity) (by positivity)).trans
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q]

theorem rotate_bound (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w)
    (hh : h < K) (hj : j ≤ N) {t : ℝ} (ht : 0 < t) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤
      W N h * (exp ((204/100+3303/10000*t)*Q) / t^(2*j)) * exp (-rebate Q j w) := by
  have wh := wp (show h ≤ N by omega)
  rw [rowF,colF,if_pos hi]
  split
  · rw [tailF,Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wp hi').le).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.range (h+1))
      (g:=fun _ => W N h * bound Q j t * exp (-rebate Q j w)) fun v hv =>
       term_bound hn hi hi' hh hk hw (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) j ht).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_left_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (total_bound hq hn (by omega) hj ht) wh.le
  · rw [zero_mul,norm_zero,mul_zero];positivity

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open Real (log)

theorem log_scale {g : ℕ} {t : ℝ} (_ht : 0 < t) (hg : (2:ℝ)^g ≤ t^4) :
    g * log 2 ≤ 4 * log t := by
  have h := Real.log_le_log (by positivity) hg
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  exact h

theorem log_rate {g u v : ℕ} {w t : ℝ}
    (hw : 0 ≤ w) (ht : 0 < t) (hg : (2:ℝ)^g ≤ t^4)
    (hu : 204/100+3303/10000*t+2*w^3/24300 ≤ ((u:ℝ)/100-536)*(6931/10000))
    (hv : ((v:ℝ)/100-g/2)*(6932/10000) ≤ (625+w^2)/8100) :
    204/100+3303/10000*t+2*w^3/24300 ≤ ((u:ℝ)/100-536)*log 2 ∧
    v/100 * log 2 ≤ (625+w^2)/8100 + 2*log t := by
  have h := log_scale ht hg
  have u0 : 0 ≤ (u:ℝ)/100-536 := by
    linarith [show 0 ≤ w^3 by positivity]
  constructor
  · refine hu.trans (mul_le_mul_of_nonneg_left ?_ u0)
    linarith [Real.log_two_gt_d9]
  · have h' : ((v:ℝ)/100-g/2)*log 2 ≤ (625+w^2)/8100 := by
      rcases le_total 0 ((v:ℝ)/100-g/2) with h₁|h₁
      · exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] :
          log 2 ≤ 6932/10000) h₁).trans hv
      · exact (mul_nonpos_of_nonpos_of_nonneg h₁ (by linarith [Real.log_two_gt_d9])).trans
          (by positivity)
    linarith

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
def piece (Q j u v : ℕ) := (u*Q+99-v*j)/100

theorem piece_bound (Q j u v : ℕ) : u*Q ≤ 100*piece Q j u v + v*j := by
  unfold piece
  omega

open Real (log)
theorem scaled (Q j u v g : ℕ) {w t : ℝ} (hw : 0 ≤ w) (ht : 0 < t)
    (hg : (2:ℝ)^g ≤ t^4)
    (hu : 204/100+3303/10000*t+2*w^3/24300 ≤ ((u:ℝ)/100-536)*(6931/10000))
    (hv : ((v:ℝ)/100-g/2)*(6932/10000) ≤ (625+w^2)/8100) :
    exp ((204/100+3303/10000*t)*Q) / t^(2*j) * exp (-rebate Q j w) ≤
      2^(piece Q j u v) / ((2:ℝ)^536)^Q := by
  obtain ⟨h₁,h₂⟩ := log_rate hw ht hg hu hv
  have h₃ : (u:ℝ)*Q ≤ 100*(piece Q j u v:ℝ) + v*j := by exact_mod_cast piece_bound Q j u v
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_pow,Real.log_exp,Real.log_exp,rebate]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) Q),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ log 2 by linarith [Real.log_two_gt_d9])]

end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
def charge (Q j : ℕ) :=
  min (piece Q j 54165 511) (
  min (piece Q j 54973 911) (
  min (piece Q j 56056 1112) (
  min (piece Q j 57548 1264) (
  min (piece Q j 59065 1365) (
  min (piece Q j 61334 1472) (
  min (piece Q j 62811 1526) (
  min (piece Q j 64708 1584) (
  (piece Q j 66913 1641)))))))))

set_option maxHeartbeats 2400000 in
theorem charged (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hk : K ≤ 65*Q)
    (hi : K ≤ i) (hi' : i ≤ N) (hh : h < K) (hj : j ≤ N) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤ W N h * (2^(charge Q j) / ((2:ℝ)^536)^Q) := by
  let P (l : ℕ) := W N i * ‖rowF K i j * colF N K j h‖ ≤
    W N h * (2^l / ((2:ℝ)^536)^Q)
  have both {u v} (a : P u) (b : P v) : P (min u v) := by
    rcases le_total u v with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have line (u v g : ℕ) (w t : ℝ) (hw : 0 ≤ w) (ht : 0 < t)
      (hg : (2:ℝ)^g ≤ t^4)
      (hu : 204/100+3303/10000*t+2*w^3/24300 ≤ ((u:ℝ)/100-536)*(6931/10000))
      (hv : ((v:ℝ)/100-g/2)*(6932/10000) ≤ (625+w^2)/8100) : P (piece Q j u v) := by
    apply (rotate_bound hq hn hi hi' hk hw hh hj ht).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (scaled Q j u v g hw ht hg hu hv)
      (wp (show h ≤ N by omega)).le
  change P (charge Q j)
  unfold charge
  repeat' apply both
  · exact line 54165 511 10 0 (566/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 54973 911 18 0 (2263/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 56056 1112 22 7 (4526/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 57548 1264 25 13 (7611/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 59065 1365 27 15 (10764/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 61334 1472 29 25 (15222/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 62811 1526 30 29 (18102/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 64708 1584 31 36 (21527/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact line 66913 1641 32 41 (25600/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
end
end OMA.A274721.Curve

namespace OMA.A274721.Curve
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
variable {N K n Q d i h e : ℕ}

structure Pair (N K : ℕ) where
  U : Index N → Index N → ℂ
  V : Index N → ℕ → ℂ
  identity : ∀ (i : Index N) {h}, h < K →
    (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h
  bound : ∀ Q, 400000 ≤ Q → N+1=180*Q → K ≤ 65*Q → ∀ (i j : Index N) {h : ℕ}, h < K → K ≤ i.val →
    W N i.val * ‖U i j * V j h‖ ≤ W N h * (2^(charge Q j.val) / ((2:ℝ)^536)^Q)

def factors (hk : 2*K ≤ N) : Pair N K where
  U := fun i j => rowF K i.val j.val
  V := fun j h => colF N K j.val h
  identity := by
    intro i h hh
    rw [Fin.sum_univ_eq_sum_range (fun j => rowF K i.val j * colF N K j h)]
    exact joined hk hh (by omega)
  bound := by
    intro Q hq hn hK i j h hh hi
    exact charged hq hn hK hi (by omega) hh (by omega)

theorem action {E : ℕ} (g : Pair N K) (he : E ≤ N) (hh : h < K) :
    A₀^E * (Rotation.P N E).coeff h =
      ∑ j, (∑ i : Index N, (Rotation.P N E).coeff i.val * g.U i j) * g.V j h := by
  rw [transfer he _ _ a_bounds.2.1,
    ← Fin.sum_univ_eq_sum_range (fun i => (Rotation.P N E).coeff i *
      (T N i ((1+A₀)/2) ((1-A₀)/2)).coeff h)]
  simp only [fun i => g.identity i hh,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

def mix (g : Pair N K) (E : Col K → ℕ) (err : Col K → ℂ)
    (r : Col K) (h : Fin K) : Option (Index N) → ℂ
  | none => err r * left N E r h
  | some j => (∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j) * g.V j h.val

def first (g : Pair N K) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :=
  two (left N E) (fun r h => mix g E err r h (s h))

theorem step1 (g : Pair N K) (E : Col K → ℕ) (err : Col K → ℂ) (hE : ∀ r, E r ≤ N) :
    (m1 N E (fun r => A₀^E r + err r)).det =
      ∑ s : Pick K N, (first g E err s).det := by
  exact expand (left N E) (fun r h => (A₀^E r + err r)*left N E r h) (mix g E err) (by
    intro r h
    rw [Fintype.sum_option,add_mul,add_comm]
    simp only [mix,left,action g (hE r) h.isLt])

theorem unique_j {g : Pair N K} {E : Col K → ℕ} {err : Col K → ℂ} {s : Pick K N}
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

def atoms (g : Pair N K) (E : Col K → ℕ) (err : Col K → ℂ)
    (s : Pick K N) (r : Col K) (h : Fin K) (i : Index N) : ℂ :=
  match s h with
  | none => if i = 0 then err r * left N E r h else 0
  | some j => (Rotation.P N (E r)).coeff i.val * g.U i j * g.V j h.val

def second (g : Pair N K) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) (t : Take K N) :=
  two (left N E) (fun r h => atoms g E err s r h (t h))

theorem step2 (g : Pair N K) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :
    (first g E err s).det = ∑ t : Take K N, (second g E err s t).det := by
  exact expand (left N E) _ (atoms g E err s) (by
    intro r h
    unfold atoms
    cases s h <;> simp [mix,Finset.sum_mul])

theorem unique_i {g : Pair N K} {E : Col K → ℕ} {err : Col K → ℂ}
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

end
end OMA.A274721.Curve

namespace OMA.A274721.Decay
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (rebate tail_estimate pair_estimate piece scaled)
theorem step (h j : ℕ) : L (j+(h+1)) j * ((h+1:ℝ)*(2*j+h+2)) =
    L (j+h) j * (j+h+1:ℝ) := by
  rw [L,L,Factorial.H,Factorial.H,if_pos (by omega),if_pos (by omega),
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    show j+(h+1)+j = (j+h+j)+1 by omega,← Nat.add_assoc,
    Nat.factorial_succ (j+h),Nat.factorial_succ (j+h+j),Nat.factorial_succ h]
  push_cast
  field_simp
  ring

theorem local_bound (hj : 5*Q ≤ j) (hh : h ≤ 2*Q) :
    L (j+h) j * (h !:ℝ) ≤ (7/12:ℝ)^h / (4^j * j !) := by
  induction h with
  | zero => simpa using Factorial.L_bound (show j ≤ j from le_rfl)
  | succ h ih =>
    have u := ih (by omega)
    have d := step h j
    have b : (j+h+1:ℝ) ≤ 7/12*(2*j+h+2) := by
      have ha : 5*(Q:ℝ) ≤ j := by exact_mod_cast hj
      have hb : (h:ℝ)+1 ≤ 2*Q := by exact_mod_cast hh
      linarith
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2*j+h+2)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    calc
      _ = L (j+h) j * h ! * (j+h+1:ℝ) := by linear_combination (↑(h !):ℝ)*d
      _ ≤ _ := (mul_le_mul u b (by positivity) (by positivity)).trans_eq (by rw [pow_succ];ring)
end
end OMA.A274721.Decay

namespace OMA.A274721.Decay
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (rebate tail_estimate pair_estimate piece scaled)
theorem far (hh : 2*Q ≤ h) : R Q ^ h / (h !:ℝ) ≤ 1 := by
  have hr : 0 ≤ R Q := by unfold R;positivity
  have a := Real.pow_div_factorial_le_exp (4*R Q) (by positivity) h
  rw [mul_pow,mul_div_assoc] at a
  apply le_of_mul_le_mul_left _ (show 0 < (4:ℝ)^h by positivity)
  rw [mul_one]
  refine a.trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  have u : 2*(Q:ℝ) ≤ h := by exact_mod_cast hh
  linarith [R_upper Q,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) h),
    Nat.cast_nonneg (α:=ℝ) Q]

theorem L_short (hj : 5*Q ≤ j) (h : ℕ) :
    R Q^h * L (j+h) j ≤ exp (7/12*R Q)/(4^j * j !) := by
  have hr : 0 ≤ R Q := by unfold R;positivity
  rcases le_total h (2*Q) with he|he
  · have u := local_bound hj he
    have w := Real.pow_div_factorial_le_exp (7/12*R Q) (by positivity) h
    calc
      _ = (R Q^h / h !) * (L (j+h) j * h !) := by field_simp
      _ ≤ (R Q^h / h !) * ((7/12:ℝ)^h / (4^j * j !)) :=
        mul_le_mul_of_nonneg_left u (by positivity)
      _ = ((7/12*R Q)^h / h !) / (4^j * j !) := by rw [mul_pow];ring
      _ ≤ _ := div_le_div_of_nonneg_right w (by positivity)
  · have u := Factorial.L_bound (show j ≤ j+h by omega)
    rw [Nat.add_sub_cancel_left] at u
    calc
      _ ≤ R Q^h * (1 / ((4:ℝ)^j*j !*h !)) := mul_le_mul_of_nonneg_left u (by positivity)
      _ = (R Q^h / h !) / (4^j * j !) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((far he).trans
        (Real.one_le_exp_iff.mpr (by positivity))) (by positivity)
end
end OMA.A274721.Decay

namespace OMA.A274721.Decay
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (rebate tail_estimate pair_estimate piece scaled)
theorem local_exp (hj : 5*Q ≤ j) (x : ℕ) {t : ℝ} (ht : 0 < t) :
    t^j * (R Q^x * L x j) ≤ exp (7/12*R Q+R Q*t/4) := by
  have hr : 0 ≤ R Q := by unfold R;positivity
  by_cases p : j ≤ x
  · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Real.exp_add,pow_add]
    calc
      _ = (t^j * R Q^j) * (R Q^h * L (j+h) j) := by ring
      _ ≤ (t^j * R Q^j) * (exp (7/12*R Q)/(4^j * j !)) :=
        mul_le_mul_of_nonneg_left (L_short hj h) (by positivity)
      _ = exp (7/12*R Q) * ((R Q*t/4)^j / j !) := by rw [div_pow,mul_pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity)
  · simp only [L,Factorial.H,if_neg p,zero_div,mul_zero]
    exact (Real.exp_pos _).le

theorem local_fall (hj : 5*Q ≤ j) (x y : ℕ) {t : ℝ} (ht : 0 < t) :
    R Q^x * L x j * (R Q^y * L y j) ≤
      exp (7/6 * R Q + R Q*t/2) / t^(2*j) := by
  have hr : 0 ≤ R Q := by unfold R;positivity
  have h := mul_le_mul (local_exp hj x ht) (local_exp hj y ht)
    (by have := L_nonneg y j;positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,
    show 7/12*R Q + R Q*t/4 + (7/12*R Q + R Q*t/4) = 7/6*R Q+R Q*t/2 by ring] at h
  rw [le_div_iff₀ (by positivity),pow_mul',sq]
  exact le_trans (le_of_eq (by ring)) h

end
end OMA.A274721.Decay

namespace OMA.A274721.Arc
noncomputable section
open OMA.A274721.Interpolation
open OMA.A274721.Wide (Rows E Cell index e_inj inj_index group place rows_card integral numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
open OMA.A274721.Gap (sum_div gain split_rows block half block_factor)
variable {K Q p n : ℕ}

def live (i : ℕ) : Bool := decide (i < 180) && Nat.testBit 1484698411484103025472178664034041830307756521019129887 i

set_option maxHeartbeats 4000000 in
theorem table_live : ∀ i : Fin 180, live i.val → ∃ u : Cell, index u = i.val := by
  decide +kernel

theorem obtain_cell {i : ℕ} (h : live i) : ∃ u : Cell, index u = i := by
  have hi : i < 180 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  exact table_live ⟨i,hi⟩ h

def three (a u w b : ℕ) := live b && live (b+a+u) && live (b+2*a+w)
def count (a u w : ℕ) := Bands.sumN (fun b => if three a u w b then 1 else 0) 60

def award (Q p : ℕ) := if 61*Q ≤ p ∧ p ≤ 74*Q then 4 else 2

end
end OMA.A274721.Arc

namespace OMA.A274721.Arc
noncomputable section
open OMA.A274721.Interpolation
open OMA.A274721.Wide (Rows E Cell index e_inj inj_index group place rows_card integral numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
open OMA.A274721.Gap (sum_div gain split_rows block half block_factor)
variable {K Q p n : ℕ}

def points (a w : ℕ) := if 61 ≤ a ∧ 2*a+w ≤ 148 then 4 else 2

set_option maxHeartbeats 4000000 in
theorem table_count : ∀ i : Fin 16, ∀ j : Fin 2, ∀ k : Fin 3,
    j.val ≤ k.val → k.val ≤ j.val+1 → (i.val = 15 → k.val = 0) →
    points (i.val+60) k.val ≤ count (i.val+60) j.val k.val ∧
    130 + points (i.val+60) k.val ≤ count (i.val+60) j.val k.val + 2*(i.val+60) + k.val := by
  decide +kernel

theorem min_count {a u w : ℕ} (ha : 60 ≤ a) (ha' : a ≤ 75)
    (hu : u ≤ 1) (hw : u ≤ w) (hw' : w ≤ u+1) (he : a = 75 → w = 0) :
    points a w ≤ count a u w ∧ 130 + points a w ≤ count a u w + 2*a + w := by
  have h := table_count ⟨a-60,by omega⟩ ⟨u,by omega⟩ ⟨w,by omega⟩
  dsimp at h
  rw [Nat.sub_add_cancel ha] at h
  exact h hw hw' (by intro e;apply he;omega)

def bases (a u w : ℕ) : Finset ℕ := (Finset.range 60).filter fun b => three a u w b

theorem bases_card (a u w : ℕ) : (bases a u w).card = count a u w := by
  rw [bases,Finset.card_filter,count,← Bands.sumN_sum,Fin.sum_univ_eq_sum_range (fun b => if three a u w b then 1 else 0)]

end
end OMA.A274721.Arc

namespace OMA.A274721.Arc
noncomputable section
open OMA.A274721.Interpolation
open OMA.A274721.Wide (Rows E Cell index e_inj inj_index group place rows_card integral numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
open OMA.A274721.Gap (sum_div gain split_rows block half block_factor)
variable {K Q p n : ℕ}
def choices (Q p v : ℕ) := bases (p/Q) ((p+v)/Q-p/Q) ((2*p+v)/Q-2*(p/Q))

theorem choice_eq {v b : ℕ} (_hv : v < Q) : b ∈ choices Q p v ↔ b < 60 ∧
    live b ∧ live (b+(p+v)/Q) ∧ live (b+(2*p+v)/Q) := by
  have hu : p/Q ≤ (p+v)/Q := Nat.div_le_div_right (by omega)
  have hw : 2*(p/Q) ≤ (2*p+v)/Q :=
    (show 2*(p/Q) ≤ (p+p)/Q by rw [two_mul];exact Nat.div_add_div_le_add_div).trans
      (Nat.div_le_div_right (by omega))
  simp only [choices,bases,Finset.mem_filter,Finset.mem_range,three,Bool.and_eq_true,
    and_assoc,add_assoc b,Nat.add_sub_of_le hu,Nat.add_sub_of_le hw]

theorem count_choices (hq : 0 < Q) (hp : 60*Q ≤ p) (hp' : p ≤ 75*Q)
    {v : ℕ} (hv : v < Q) :
    award Q p ≤ (choices Q p v).card ∧
    130 + award Q p ≤ (choices Q p v).card + (2*p+v)/Q := by
  have ha : 60 ≤ p/Q := (Nat.le_div_iff_mul_le hq).mpr hp
  have ha' : p/Q < 76 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have he : (2*p+v)/Q < 151 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have h0 := Nat.add_div (a:=p) (b:=v) hq
  rw [Nat.div_eq_of_lt hv] at h0
  have h1 := Nat.add_div (a:=p) (b:=p+v) hq
  rw [show p+(p+v)=2*p+v by omega] at h1
  rw [choices,bases_card]
  have h2 : award Q p ≤ points (p/Q) ((2*p+v)/Q-2*(p/Q)) := by
    unfold award points
    split
    · rename_i h
      have : 61 ≤ p/Q := (Nat.le_div_iff_mul_le hq).mpr h.1
      have : (2*p+v)/Q < 149 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      split <;> omega
    · split <;> omega
  split at h0 <;> split at h1 <;>
    have := min_count (u:=(p+v)/Q-p/Q) (w:=(2*p+v)/Q-2*(p/Q)) ha (by omega)
      (by omega) (by omega) (by omega) (by omega) <;> omega

end
end OMA.A274721.Arc

namespace OMA.A274721.Arc
noncomputable section
open OMA.A274721.Interpolation
open OMA.A274721.Wide (Rows E Cell index e_inj inj_index group place rows_card integral numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
open OMA.A274721.Gap (sum_div gain split_rows block half block_factor)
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

theorem firsts_many (hq : 0 < Q) (hp : 60*Q ≤ p) (hp' : p ≤ 75*Q) :
    Q * award Q p + 2*(65*Q-p) ≤ (firsts Q p).card := by
  rw [firsts_card]
  have h1 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => award Q p)
    (g:=fun v => (choices Q p v).card) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).1
  have h2 := Finset.sum_le_sum (s:=Finset.range Q) (f:=fun _ => 130 + award Q p)
    (g:=fun v => (choices Q p v).card + (2*p+v)/Q) fun _ hv =>
      (count_choices hq hp hp' (Finset.mem_range.mp hv)).2
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h1 h2
  rw [Finset.sum_add_distrib,sum_div hq, Nat.mul_add] at h2
  omega

theorem cell_in (hq : 0 < Q) (b v : ℕ) (h : live (b+v/Q)) :
    ∃ r : Rows Q, E r = v + Q*b := by
  obtain ⟨u,hu⟩ := obtain_cell h
  refine ⟨(u,⟨v%Q,Nat.mod_lt _ hq⟩),?_⟩
  change index u * Q + v%Q = _
  rw [hu,Nat.add_mul,Nat.mul_comm b,Nat.mul_comm (v/Q)]
  have := Nat.mod_add_div v Q
  omega

theorem firsts_mem (hq : 0 < Q) (hp : 60*Q ≤ p) {x : ℕ} (hx : x ∈ firsts Q p) :
    x < p ∧ (∃ r : Rows Q, E r = x) ∧ (∃ r : Rows Q, E r = x+p) ∧
      (∃ r : Rows Q, E r = x+2*p) := by
  obtain ⟨⟨v,b⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hv,hb⟩ := Finset.mem_sigma.mp h
  have hv' := Finset.mem_range.mp hv
  obtain ⟨hl,h₀,h₁,h₂⟩ := (choice_eq hv').mp hb
  change b < 60 at hl
  change v < Q at hv'
  dsimp
  refine ⟨?_,cell_in hq b v (by rwa [Nat.div_eq_of_lt hv',add_zero]),?_,?_⟩
  · have := Nat.mul_le_mul_left Q (show b ≤ 59 by omega)
    omega
  · rw [show v+Q*b+p = (p+v)+Q*b by omega]
    exact cell_in hq b _ h₁
  · rw [show v+Q*b+2*p = (2*p+v)+Q*b by omega]
    exact cell_in hq b _ h₂

end
end OMA.A274721.Arc

namespace OMA.A274721.Arc
noncomputable section
open OMA.A274721.Interpolation
open OMA.A274721.Wide (Rows E Cell index e_inj inj_index group place rows_card integral numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
open OMA.A274721.Gap (sum_div gain split_rows block half block_factor)
variable {K Q p n : ℕ}
def active (Q p : ℕ) := (Finset.univ : Finset (Rows Q)).filter
  fun r => E r % p ∈ firsts Q p

theorem mem_active {r : Rows Q} : r ∈ active Q p ↔ E r % p ∈ firsts Q p := by
  rw [active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem many_active (hq : 0 < Q) (hp : 60*Q ≤ p) :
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
theorem band_gain (hq : 0 < Q) (hk : K+130=65*Q) (hp : 60*Q ≤ p) (hp' : p ≤ 75*Q)
    (f : Col K ↪ Rows Q) : ∃ s, Q * award Q p-260 ≤ gain p (E ∘ f) s := by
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
end OMA.A274721.Arc

namespace OMA.A274721.Arc
noncomputable section
open OMA.A274721.Interpolation
open OMA.A274721.Wide (Rows E Cell index e_inj inj_index group place rows_card integral numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
open OMA.A274721.Gap (sum_div gain split_rows block half block_factor)
variable {K Q p n : ℕ}
open OMA.A274721.Gap (side order)
open OMA.A274721.Interpolation.PrimeFactor (cop)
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

theorem scalar_factor (hq : 400000 ≤ Q) (hk : K+130=65*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) (b : Col K → Bool)
    (hne : (block (E ∘ f) b).det ≠ 0) :
    common Q K c ∣ ∏ i, scale c (f i) (b i) := by
  rw [Matrix.det_apply'] at hne
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr (i : Fin K) : b (σ (Sum.inr i)) = true := by
    have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2 (Sum.inr i) (Finset.mem_univ _)
    cases e : b (σ (Sum.inr i))
    · simp [Gap.block,half,side,e] at h
    · rfl
  rw [← Equiv.prod_comp σ (fun i => scale c (f i) (b i)),Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Rows Q := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  simp only [scale,hr,if_true]
  exact numerator_prod hq hk c g

theorem joint_factor (hq : 400000 ≤ Q) (hk : K+130=65*Q)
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
end OMA.A274721.Arc

namespace OMA.A274721.Arc.Mass
noncomputable section
open Real Chebyshev OMA.A274721.Gap.Primes
open scoped ArithmeticFunction
variable {n m Q i : ℕ}

def jump (j : ℕ) : ℕ := j+j/30-(j/2+j/3+j/5)

theorem jump_cast (x : ℕ) : (jump x:ℝ) = step x := by
  have h : x/2+x/3+x/5 ≤ x+x/30 := by omega
  rw [jump, Nat.cast_sub h, step]
  push_cast
  ring

def lhs (j : ℕ) := jump (j/8) + jump (j/75) + jump (j/120)
def rhs (j : ℕ) := jump (j/10) + jump (j/60) + jump (j/100)

set_option maxHeartbeats 2000000 in
theorem count_steps : ∀ j : Fin 600, 10 ≤ j.val →
    lhs j.val ≤ rhs j.val + if 150 ≤ j.val then 1 else 0 := by
  decide +kernel

def coeff (Q i : ℕ) :=
  step (75*Q/i) + step (8*Q/i) + step (5*Q/i) -
    (step (60*Q/i) + step (10*Q/i) + step (6*Q/i))

theorem coeff_le (Q i : ℕ) : coeff Q i ≤ 3 := by
  unfold coeff
  linarith [(step_bound (75*Q/i)).2.1,(step_bound (8*Q/i)).2.1,
    (step_bound (5*Q/i)).2.1,(step_bound (60*Q/i)).1,(step_bound (10*Q/i)).1,
    (step_bound (6*Q/i)).1]

end
end OMA.A274721.Arc.Mass

namespace OMA.A274721.Arc.Mass
noncomputable section
open Real Chebyshev OMA.A274721.Gap.Primes
open scoped ArithmeticFunction
variable {n m Q i : ℕ}

theorem step_div {d k : ℕ} (Q i : ℕ) (h : d*k=600) (hd : 0 < d) :
    (jump (600*Q/i/d):ℝ) = step (k*Q/i) := by
  rw [jump_cast,flip_div,← h,Nat.mul_assoc,Nat.mul_div_cancel_left _ hd]

theorem coeff_eq (Q i : ℕ) :
    coeff Q i = (lhs (600*Q/i):ℝ) - rhs (600*Q/i) := by
  unfold lhs rhs coeff
  simp only [Nat.cast_add,
    step_div (d:=8) (k:=75) Q i (by decide) (by decide),
    step_div (d:=75) (k:=8) Q i (by decide) (by decide),
    step_div (d:=120) (k:=5) Q i (by decide) (by decide),
    step_div (d:=10) (k:=60) Q i (by decide) (by decide),
    step_div (d:=60) (k:=10) Q i (by decide) (by decide),
    step_div (d:=100) (k:=6) Q i (by decide) (by decide)]

theorem coeff_middle (h : Q < i) (h' : i ≤ 60*Q) :
    coeff Q i ≤ if i ≤ 4*Q then 1 else 0 := by
  have hi : 0 < i := by omega
  have hu : 600*Q/i < 600 := (Nat.div_lt_iff_lt_mul hi).mpr (by omega)
  have hl : 10 ≤ 600*Q/i := (Nat.le_div_iff_mul_le hi).mpr (by omega)
  have eq : 150 ≤ 600*Q/i ↔ i ≤ 4*Q := by rw [Nat.le_div_iff_mul_le hi]; omega
  have w : lhs (600*Q/i) ≤ rhs (600*Q/i) + if 150 ≤ 600*Q/i then 1 else 0 :=
    count_steps ⟨_,hu⟩ hl
  simp only [eq] at w
  rw [coeff_eq, sub_le_iff_le_add']
  split <;> rename_i hh <;> simp only [hh,↓reduceIte] at w <;> exact_mod_cast w

theorem coeff_outer (h : 60*Q < i) : coeff Q i ≤ 1 := by
  unfold coeff
  rw [Nat.div_eq_of_lt (show 8*Q < i by omega),Nat.div_eq_of_lt (show 5*Q < i by omega)]
  have z : step 0 = 0 := by norm_num [step]
  linarith [(step_bound (75*Q/i)).2.1,(step_bound (60*Q/i)).1,(step_bound (10*Q/i)).1,
    (step_bound (6*Q/i)).1]

end
end OMA.A274721.Arc.Mass

namespace OMA.A274721.Arc.Mass
noncomputable section
open Real Chebyshev OMA.A274721.Gap.Primes
open scoped ArithmeticFunction
variable {n m Q i : ℕ}

theorem sum_extend {f : ℕ → ℝ} (h : m ≤ n) :
    (∑ i ∈ Finset.Ioc 0 m, f i) =
    ∑ i ∈ Finset.Ioc 0 n, if i ≤ m then f i else 0 := by
  rw [← Finset.sum_filter, show (Finset.Ioc 0 n).filter (fun i => i ≤ m) =
    Finset.Ioc 0 m by ext i; simp only [Finset.mem_filter,Finset.mem_Ioc];omega]

theorem sum_psi (h : m ≤ n) :
    ψ (m:ℝ) = ∑ i ∈ Finset.Ioc 0 n, if i ≤ m then Λ i else 0 := by
  rw [Chebyshev.psi,Nat.floor_natCast,sum_extend h]

theorem T_extend (h : m ≤ n) :
    T m = ∑ i ∈ Finset.Ioc 0 n, step (m/i) * Λ i := by
  rw [sum_T,sum_extend h]
  refine Finset.sum_congr rfl ?_
  intro i _
  split
  · rfl
  next he =>
    rw [Nat.div_eq_of_lt (by omega : m < i)]
    norm_num [step]

def delta (Q : ℕ) := T (75*Q) + T (8*Q) + T (5*Q) - (T (60*Q) + T (10*Q) + T (6*Q))

theorem delta_eq (Q : ℕ) :
    delta Q = ∑ i ∈ Finset.Ioc 0 (75*Q), coeff Q i * Λ i := by
  unfold delta
  rw [sum_T, T_extend (show 8*Q ≤ 75*Q by omega), T_extend (show 5*Q ≤ 75*Q by omega),
    T_extend (show 60*Q ≤ 75*Q by omega),T_extend (show 10*Q ≤ 75*Q by omega),
    T_extend (show 6*Q ≤ 75*Q by omega)]
  simp only [coeff, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end
end OMA.A274721.Arc.Mass

namespace OMA.A274721.Arc.Mass
noncomputable section
open Real Chebyshev OMA.A274721.Gap.Primes
open scoped ArithmeticFunction
variable {n m Q i : ℕ}

theorem delta_le (Q : ℕ) :
    delta Q ≤ ψ (↑(75*Q) : ℝ) - ψ (↑(60*Q) : ℝ) + ψ (↑(4*Q) : ℝ) +
      2*ψ (Q:ℝ) := by
  rw [delta_eq, sum_psi (show 60*Q ≤ 75*Q by omega),sum_psi (show 4*Q ≤ 75*Q by omega),
    sum_psi (show Q ≤ 75*Q by omega),Chebyshev.psi,Nat.floor_natCast,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hp : 0 ≤ Λ i := ArithmeticFunction.vonMangoldt_nonneg
  by_cases h : i ≤ Q
  · rw [if_pos (show i ≤ 60*Q by omega), if_pos (show i ≤ 4*Q by omega), if_pos h]
    linarith [mul_le_mul_of_nonneg_right (coeff_le Q i) hp]
  rw [if_neg h]
  by_cases hm : i ≤ 60*Q
  · rw [if_pos hm]
    have hw := mul_le_mul_of_nonneg_right (coeff_middle (by omega) hm) hp
    split <;> rename_i h' <;> simp only [h',↓reduceIte] at hw <;> linarith
  rw [if_neg hm, if_neg (show ¬i ≤ 4*Q by omega)]
  linarith [mul_le_mul_of_nonneg_right (coeff_outer (by omega : 60*Q < i)) hp]

theorem delta_lower (hq : 400000 ≤ Q) :
    10812/1000*(Q:ℝ) - 3000 ≤ delta Q := by
  have h (k : ℕ) (hk : 0 < k) := T_bound (n:=k*Q) (by nlinarith)
  have a := (h 75 (by decide)).1
  have b := (h 8 (by decide)).1
  have c := (h 5 (by decide)).1
  have d := (h 60 (by decide)).2
  have e := (h 10 (by decide)).2
  have f := (h 6 (by decide)).2
  push_cast at *
  unfold delta
  linarith

theorem psi_cap (n : ℕ) : ψ (n:ℝ) ≤ 1111/1000*n+15001 := by
  linarith [psi_upper n,log_million (show 0 < (n:ℝ)+1 by positivity)]

end
end OMA.A274721.Arc.Mass

namespace OMA.A274721.Arc.Mass
noncomputable section
open Real Chebyshev OMA.A274721.Gap.Primes
open scoped ArithmeticFunction
variable {n m Q i : ℕ}
theorem lg {x : ℝ} (hx : 30000000 ≤ x) : 2 * √x * log x ≤ x/100 := by
  have hp : 0 < x := by linarith
  have hl : 5000 ≤ √x := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hg : log x ≤ 2*(√x / 10000 + 10) := by
    have h := log_linear (show 0 < √x by positivity)
    rw [Real.log_sqrt hp.le] at h
    linarith
  apply (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*√x by positivity)).trans
  nlinarith [Real.sq_sqrt hp.le]

theorem theta_gap (hq : 400000 ≤ Q) :
    16/5*(Q:ℝ) ≤ θ (↑(75*Q) : ℝ) - θ (↑(60*Q) : ℝ) := by
  have hu := theta_le_psi (↑(60*Q) : ℝ)
  have hl : (30000000:ℝ) ≤ (↑(75*Q):ℝ) := by
    exact_mod_cast (show 30000000 ≤ 75*Q by omega)
  have hx := Chebyshev.psi_sub_theta_le (by linarith : (1:ℝ) ≤ (↑(75*Q) : ℝ))
  have h := lg hl
  have hc := delta_le Q
  have hd := delta_lower hq
  have hf := psi_cap (4*Q)
  have hg := psi_cap Q
  have he : (400000:ℝ) ≤ Q := by exact_mod_cast hq
  push_cast at *
  linarith

end
end OMA.A274721.Arc.Mass

namespace OMA.A274721.Arc.Mass
noncomputable section
open Real Chebyshev OMA.A274721.Gap.Primes
open scoped ArithmeticFunction
variable {n m Q i : ℕ}
def band (Q : ℕ) := (Finset.Ioc (60*Q) (75*Q)).filter Nat.Prime
def extra (Q : ℕ) : ℕ := ∏ p ∈ band Q, p^(2*Q-260)

theorem beam (p : ℕ) (hp : p ∈ band Q) :
    p.Prime ∧ 60*Q ≤ p ∧ p ≤ 75*Q := by
  obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
  have := Finset.mem_Ioc.mp h
  exact ⟨hp,by omega,by omega⟩

theorem extra_pos (Q : ℕ) : 0 < extra Q :=
  Finset.prod_pos fun p hp => pow_pos (beam p hp).1.pos _

theorem band_log (Q : ℕ) :
    ∑ p ∈ band Q, log (p:ℝ) = θ (↑(75*Q) : ℝ) - θ (↑(60*Q) : ℝ) := by
  rw [eq_sub_iff_add_eq,add_comm,band,theta,theta,Nat.floor_natCast,Nat.floor_natCast,
    Finset.sum_filter,Finset.sum_filter,Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (by omega) (by omega)

theorem extra_bound (hq : 400000 ≤ Q) : (2:ℝ)^(9*(Q*Q)) ≤ (extra Q : ℝ) := by
  have e := extra_pos Q
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,extra,Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,log_pow,← Finset.mul_sum,band_log]
    have h := mul_le_mul_of_nonneg_left (theta_gap hq) (Nat.cast_nonneg (α:=ℝ) (2*Q-260))
    refine le_trans ?_ h
    rw [Nat.cast_sub (by omega : 260 ≤ 2*Q)]
    push_cast
    have h' : (400000:ℝ) ≤ Q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (sq_nonneg (Q:ℝ))]
  · intro p hp
    have := (beam p hp).1.pos
    positivity

end
end OMA.A274721.Arc.Mass

namespace OMA.A274721.Arc
noncomputable section
open OMA.A274721.Interpolation
open OMA.A274721.Wide (Rows E Cell index e_inj inj_index group place rows_card integral numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
open OMA.A274721.Gap (sum_div gain split_rows block half block_factor)
variable {K Q p n : ℕ}
open OMA.A274721.Wide
theorem award_min (Q p : ℕ) : 2*Q-260 ≤ Q*award Q p-260 := by
  unfold award
  split <;> omega

theorem lower_extra {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : n = 256*Q) :
    ∃ f : Col K ↪ Rows Q, 2^(9*(Q*Q)) ≤ (17^(pay Q) * mag c ^ (394*Q-K)) *
      ‖((grid n Q K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc ⟨by omega,hk⟩ hn)
  obtain ⟨x,hx⟩ := joint_factor hq hk c f (Mass.band Q) (fun _ => 2*Q-260)
    (fun p hp => (Mass.beam p hp).1) (fun p hp =>
      by
        obtain ⟨s,hs⟩ := band_gain (by omega) hk (Mass.beam p hp).2.1 (Mass.beam p hp).2.2 f
        refine ⟨s, le_trans ?_ hs⟩
        exact award_min Q p)
  change _ = common Q K c * (Mass.extra Q : GaussianInt) * x at hx
  rw [mul_assoc] at hx
  have hz : (2:ℝ)^(9*(Q*Q)) ≤ mag (Mass.extra Q : GaussianInt) := by
    unfold mag
    rw [map_natCast,Complex.norm_natCast]
    exact Mass.extra_bound hq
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
  have hx : 128*Q*K = shared Q K + pay Q := by
    rw [shared,Nat.sub_add_cancel]
    unfold pay
    have u := congrArg (fun i => i*Q) hk
    have v := Nat.mul_le_mul_right Q hq
    nlinarith
  rw [den_abs,common_abs,← mul_assoc,mul_pow,← pow_mul (17:ℝ),← pow_mul (mag c),
    hx,pow_add,show 12*K = ((6*K-197*Q)+(7*K-197*Q))+(394*Q-K) by omega,
    pow_add (mag c)]
  ring

end
end OMA.A274721.Arc

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem pow_norm (z : GaussianInt) (m : ℕ) : (z^m).norm = z.norm^m := by
  induction m with
  | zero => simp [Zsqrtd.norm_def]
  | succ m ih => rw [pow_succ,Zsqrtd.norm_mul,ih,pow_succ]

end
end OMA.A274721.Seventh

namespace OMA.A274721.ProductEstimate
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)

variable {N K n Q d i j h e : ℕ} {A : ℝ}
def step (Q j a : ℕ) := if j < a*Q then 1 else 0

def rebate (Q j : ℕ) := step Q j 31 +
  step Q j 32 +
  step Q j 33 +
  step Q j 34 +
  step Q j 34 +
  step Q j 35 +
  step Q j 36 +
  step Q j 37 +
  step Q j 38 +
  step Q j 39 +
  step Q j 39

theorem step_total {a : ℕ} (h : a ≤ 41) :
    ∑ j ∈ Finset.range (41*Q), step Q j a = a*Q := by
  have e : (Finset.range (41*Q)).filter (fun j => j < a*Q) = Finset.range (a*Q) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp (fun t => lt_of_lt_of_le t (Nat.mul_le_mul_right _ h))
  simp only [step,← Finset.sum_filter,e,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]

theorem rebate_total (Q : ℕ) : ∑ j ∈ Finset.range (41*Q), rebate Q j = 388*Q := by
  simp only [rebate,Finset.sum_add_distrib,step_total (by decide : 31 ≤ 41),
    step_total (by decide : 32 ≤ 41),
    step_total (by decide : 33 ≤ 41),
    step_total (by decide : 34 ≤ 41),
    step_total (by decide : 35 ≤ 41),
    step_total (by decide : 36 ≤ 41),
    step_total (by decide : 37 ≤ 41),
    step_total (by decide : 38 ≤ 41),
    step_total (by decide : 39 ≤ 41)]
  ring

theorem rebate_le (Q j : ℕ) : rebate Q j ≤ 11 := by
  have h (a : ℕ) : step Q j a ≤ 1 := by unfold step;split <;> omega
  unfold rebate
  linarith [h 31,h 32,h 33,h 34,h 35,h 36,h 37,h 38,h 39]

theorem vanish (hj : 41*Q ≤ j) : rebate Q j = 0 := by
  have h {a : ℕ} (e : a ≤ 41) : step Q j a = 0 :=
    if_neg ((le_trans (Nat.mul_le_mul_right _ e) hj).not_gt)
  simp only [rebate,h (by decide : 31 ≤ 41),
    h (by decide : 32 ≤ 41),
    h (by decide : 33 ≤ 41),
    h (by decide : 34 ≤ 41),
    h (by decide : 35 ≤ 41),
    h (by decide : 36 ≤ 41),
    h (by decide : 37 ≤ 41),
    h (by decide : 38 ≤ 41),
    h (by decide : 39 ≤ 41),Nat.add_zero]

end
end OMA.A274721.ProductEstimate

namespace OMA.A274721.ProductEstimate
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)

variable {N K n Q d i j h e : ℕ} {A : ℝ}
def height (w : GaussianInt) : ℝ := max 1 |(w.im:ℝ)|

theorem height_lb (w : GaussianInt) : 1 ≤ height w := le_max_left _ _

theorem delta_general (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
    delta n c * ι (J^n*c) = -2 * ((J^n*c).im:ℂ) * Complex.I := by
  have hn : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc
  have he (w : GaussianInt) : star w - w = -2 * (w.im:GaussianInt) * I := by
    apply Zsqrtd.ext <;> simp [I]
    ring
  have e := congrArg ι (he (J^n*c))
  rw [map_sub,star_mul,star_pow,map_mul,map_mul,map_pow,map_pow,map_mul,map_I,map_mul,
    map_neg,map_ofNat,map_intCast] at e
  rw [← e,delta,twist,α,map_mul,map_pow,div_pow]
  have hp := pi_ne
  have hb := pibar_ne
  field_simp

theorem twist_unit (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : ‖twist n c‖ = 1 := by
  have e : ι (star c) = conj (ι c) := GaussianInt.toComplex_star c
  rw [twist,e,norm_div,Complex.norm_conj,norm_mul,norm_pow,Near.norm_alpha,one_pow,mul_one,
    div_self (norm_ne_zero_iff.mpr ((map_ne_zero_iff ι
      GaussianInt.toComplex_injective).mpr hc))]

end
end OMA.A274721.ProductEstimate

namespace OMA.A274721.ProductEstimate
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)

variable {N K n Q d i j h e : ℕ} {A : ℝ}
variable {x y : ℕ}

theorem nondiv (hy : ¬17 ∣ y) : IsCoprime J (y:GaussianInt) := by
  have c := (show Prime (17:ℤ) by norm_num).coprime_iff_not_dvd.mpr
    (show ¬(17:ℤ) ∣ (y:ℤ) by exact_mod_cast hy)
  obtain ⟨u,v,h⟩ := c
  refine ⟨u*star J,v,?_⟩
  rw [mul_assoc,show star J*J=17 by decide]
  exact_mod_cast h

theorem choose_sign (hn : 1 ≤ n) (hd : 17^n ∣ x^2+y^2) :
    ∃ z : ℤ, z.natAbs = x ∧ (17:ℤ) ∣ z+4*y := by
  have d : (17:ℤ) ∣ (x:ℤ)^2+(y:ℤ)^2 := by
    exact_mod_cast (dvd_pow_self _ (show n ≠ 0 by omega)).trans hd
  have a : (17:ℤ) ∣ ((x:ℤ)+4*y)*(-x+4*y) := by
    rw [show ((x:ℤ)+4*y)*(-x+4*y)=17*(y:ℤ)^2-((x:ℤ)^2+(y:ℤ)^2) by ring]
    exact dvd_sub (dvd_mul_right _ _) d
  rcases (show Prime (17:ℤ) by norm_num).dvd_or_dvd a with h|h
  · exact ⟨x,by simp,h⟩
  · exact ⟨-x,by simp,h⟩

theorem orient_fraction (hn : 1 ≤ n) (hd : 17^n ∣ x^2+y^2) (hy : ¬17 ∣ y) :
    ∃ z : ℤ, z.natAbs = x ∧ J^n ∣ (z:GaussianInt)-y*I := by
  obtain ⟨z,hz,a⟩ := choose_sign hn hd
  obtain ⟨t,ht⟩ := a
  have e : (z:GaussianInt)+4*y=17*t := by exact_mod_cast ht
  have h : IsCoprime J ((z:GaussianInt)+y*I) := by
    have g : IsCoprime J (-4+I) := ⟨⟨2,-1⟩,2, by decide⟩
    rw [show (z:GaussianInt)+y*I = y*(-4+I)+J*(star J*t) by
      rw [← mul_assoc J, show J * star J = 17 by decide]
      linear_combination e]
    exact ((nondiv hy).mul_right g).add_mul_left_right _
  refine ⟨z,hz,(h.pow_left (m:=n)).dvd_of_dvd_mul_left ?_⟩
  have b : (17:ℤ)^n ∣ z^2+(y:ℤ)^2 := by
    rw [show z^2 = (x:ℤ)^2 by rw [← hz];simp]
    exact_mod_cast hd
  rw [show ((z:GaussianInt)+y*I)*(z-y*I) = (z:GaussianInt)^2-y^2*I^2 by ring,
    show I^2 = -1 by decide,mul_neg_one,sub_neg_eq_add]
  exact (pow_dvd_pow_of_dvd (show J ∣ (17:GaussianInt) from ⟨star J,by decide⟩) n).trans
    (by exact_mod_cast b)

end
end OMA.A274721.ProductEstimate

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem dims (hx : J^n ∣ X) (hy : (star J)^n ∣ Y)
    (ha : J^m ∣ Z) (hb : (star J)^m ∣ Z-V)
    (h1 : j+s ≤ t) (h2 : r ≤ j+d+1) :
    J^min (n*s) m * (star J)^min (n*r) m ∣ tr X Y (weights Z V d) t j := by
  have e : weights Z V d = fun k => (Z-V)*u d k + Z*v d k := by
    funext k
    unfold weights v
    ring
  rw [e,tr_lin]
  have xu : J^min (n*s) m ∣ tr X Y (u d) t j := by
    apply (pow_dvd_pow J (min_le_left _ m)).trans
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hx s).trans (tr_u_dvd d t s _ (by omega))
  have yv : (star J)^min (n*r) m ∣ tr X Y (v d) t j := by
    apply (pow_dvd_pow (star J) (min_le_left _ m)).trans
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hy r).trans (tr_v_dvd d t r _ (by omega))
  rw [mul_comm (Z-V)]
  exact dvd_add (mul_dvd_mul xu ((pow_dvd_pow _ (min_le_right _ _)).trans hb))
    (mul_dvd_mul ((pow_dvd_pow _ (min_le_right _ _)).trans ha) yv)

theorem lower (e : J^s * (star J)^r ∣ X) (d : X ≠ 0) :
    (17:ℝ)^(s+r) ≤ mag X ^ 2 := by
  have p := GaussianInt.norm_pos.mpr d
  have f : (17:ℤ)^(s+r) ∣ X.norm := by
    obtain ⟨Z,hZ⟩ := e
    rw [hZ,Zsqrtd.norm_mul,Zsqrtd.norm_mul,norm_power,Seventh.pow_norm,
      show (star J).norm = 17 by decide,pow_add]
    exact dvd_mul_right _ _
  rw [mag_sq]
  exact_mod_cast Int.le_of_dvd p f
end
end OMA.A274721.SplitGap

namespace OMA.A274721.QuarticGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w v q : ℤ} {X Y Z V : GaussianInt}
theorem coeff (h : 8*z*w=v*(z^4+6*z^2-3)) : z ∣ 3*v := by
  exact ⟨v*z^3+6*v*z-8*w,by linear_combination h⟩

theorem norm (h : 8*z*w=v*(z^4+6*z^2-3)) (e : 3*v=z*q) (p : z ≠ 0) :
    576*(w^2+v^2)=q^2*(z^2+1)^3*(z^2+1+8) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 p)
  have g : 24*w=q*(z^4+6*z^2-3) := by
    apply mul_left_cancel₀ p
    linear_combination 3*h+(z^4+6*z^2-3)*e
  linear_combination z^2*(24*w+q*(z^4+6*z^2-3))*g + 64*z^2*(3*v+z*q)*e

theorem prime (d : (17:ℤ) ∣ z^2+1) :
    IsCoprime (17:ℤ) (z^2+1+8) := by
  apply (show Prime (17:ℤ) by norm_num).coprime_iff_not_dvd.mpr
  intro a
  exact (by decide : ¬(17:ℤ) ∣ 8) ((dvd_add_right d).mp a)

theorem large (d : (17:ℤ) ∣ z^2+1) (t : (17:ℤ)^m ∣ w^2+v^2)
    (r : 576*(w^2+v^2)=q^2*(z^2+1)^3*(z^2+1+8)) (u : q ≠ 0) :
    (17:ℤ)^m ≤ q^2*(z^2+1)^3 := by
  apply Int.le_of_dvd (by positivity)
  apply (prime d).pow_left.dvd_of_dvd_mul_right
  rw [← r]
  exact dvd_mul_of_dvd_right t _
end
end OMA.A274721.QuarticGap

namespace OMA.A274721.QuarticGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w v q : ℤ} {X Y Z V : GaussianInt}
theorem height (p : z ≠ 0) (e : 3*v=z*q)
    (r : 576*(w^2+v^2)=q^2*(z^2+1)^3*(z^2+1+8)) :
    q^4*(z^2+1)^5 ≤ 5184*(w^2+v^2)*v^2 := by
  have u : 1 ≤ z^2 := sq_pos_of_ne_zero p
  have b : (z^2+1)^2 ≤ z^2*(z^2+1+8) := by nlinarith
  calc
    _ = q^4*(z^2+1)^3*(z^2+1)^2 := by ring
    _ ≤ q^4*(z^2+1)^3*(z^2*(z^2+1+8)) := by
      exact mul_le_mul_of_nonneg_left b (by positivity)
    _ = 576*(w^2+v^2)*(z*q)^2 := by rw [r];ring
    _ = _ := by rw [← e];ring

theorem obstruction (d : (17:ℤ) ∣ z^2+1) (t : (17:ℤ)^m ∣ w^2+v^2)
    (p : v ≠ 0) (h : 8*z*w=v*(z^4+6*z^2-3)) :
    (17:ℤ)^(5*m) ≤ (5184*(w^2+v^2)*v^2)^3 := by
  obtain ⟨q,e⟩ := coeff h
  have b : z ≠ 0 := by intro f; rw [f] at d;norm_num at d
  have g : q ≠ 0 := by intro f;rw [f,mul_zero] at e;omega
  have r := norm h e b
  have u := large d t r g
  rw [mul_comm 5 m,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) u 5).trans ?_
  calc
    _ ≤ (q^2*(z^2+1)^3)^5*q^2 :=
      le_mul_of_one_le_right (by positivity) (sq_pos_of_ne_zero g)
    _ = (q^4*(z^2+1)^5)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (height b e r) _
end
end OMA.A274721.QuarticGap

namespace OMA.A274721.QuarticGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w v q : ℤ} {X Y Z V : GaussianInt}
theorem prim (u : IsCoprime z v) (h : z^4+6*z^2*v^2-8*z*w*v^3-3*v^4=0) :
    z ∣ (3:ℤ) := by
  apply (IsCoprime.pow_right (n:=4) u).dvd_of_dvd_mul_right
  exact ⟨z^3+6*z*v^2-8*w*v^3,by linear_combination -h⟩

theorem decompose (h : z ≠ 0) : ∃ g a b : ℤ, g ≠ 0 ∧ z=g*a ∧ v=g*b ∧ IsCoprime a b := by
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left z v
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right z v
  have hg : (z.gcd v:ℤ) ≠ 0 := fun t => h (by rw [ha,t,zero_mul])
  refine ⟨_,a,b,hg,ha,hb,z.gcdA v,z.gcdB v,?_⟩
  apply mul_left_cancel₀ hg
  linear_combination (Int.gcdA z v)*(-ha)+(Int.gcdB z v)*(-hb) - Int.gcd_eq_gcd_ab z v

theorem reverse (hz : z ≠ 0) (hv : v ≠ 0)
    (h : z^4+6*z^2*v^2-8*z*w*v^3-3*v^4=0) : |z| ≤ 3*|v| := by
  obtain ⟨g,a,b,p,s,t,u⟩ := decompose (v:=v) hz
  rw [s,t] at h ⊢
  have d : a ∣ (3:ℤ) := by
    apply prim (w:=w) u
    apply mul_left_cancel₀ (pow_ne_zero 4 p)
    linear_combination h
  have f := Int.natAbs_le_of_dvd_ne_zero d (by decide)
  have w : |a| ≤ 3 := by rw [← Int.natCast_natAbs];omega
  have b0 : b ≠ 0 := fun e => hv (by rw [t,e,mul_zero])
  rw [abs_mul,abs_mul,mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left (w.trans (le_mul_of_one_le_right
    (by norm_num) (abs_pos.mpr b0))) (abs_nonneg _)
end
end OMA.A274721.QuarticGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
def G : ℝ := (17:ℝ) ^ ((1:ℝ)/1000)

theorem Gpow : G ^ 1000 = 17 := by
  unfold G
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem Ggt : 1 < G := Real.one_lt_rpow (by norm_num) (by norm_num)

theorem Gpos : 0 < G := zero_lt_one.trans Ggt

theorem step (e : 1000 ≤ k) : 2 < G^k := by
  refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ Ggt.le e)
  rw [Gpow]
  norm_num

theorem cnorm (X : GaussianInt) :
    mag X ^ 2 = (X.re:ℝ)^2 + (X.im:ℝ)^2 := by
  rw [mag_sq,Zsqrtd.norm]
  push_cast
  ring

theorem cstar (X : GaussianInt) : mag (star X) = mag X := by
  have p : 0 ≤ mag (star X) := norm_nonneg _
  have q : 0 ≤ mag X := norm_nonneg _
  have e : mag (star X)^2 = mag X^2 := by simp [cnorm]
  nlinarith

theorem cdiff (X : GaussianInt) : mag (X-star X) = 2*|(X.im:ℝ)| := by
  have p : 0 ≤ mag (X-star X) := norm_nonneg _
  have q : 0 ≤ |(X.im:ℝ)| := abs_nonneg _
  have e : mag (X-star X)^2 = (2*|(X.im:ℝ)|)^2 := by
    rw [cnorm,mul_pow,sq_abs]
    simp
    ring
  nlinarith

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
def Box (n a h : ℕ) (X : GaussianInt) : Prop :=
  J^n ∣ X ∧ X.im ≠ 0 ∧ mag X ≤ G^a ∧ |(X.im:ℝ)| ≤ G^h

theorem Box.nz (e : Box n a h X) : X ≠ 0 :=
  fun q => e.2.1 (by rw [q];rfl)

theorem Box.conj (e : Box n a h X) : (star J)^n ∣ star X := by
  obtain ⟨Q,q⟩ := e.1
  rw [q,star_mul,star_pow,mul_comm]
  exact dvd_mul_right _ _

theorem Box.diff (e : Box n a h X) : mag (X-star X) ≤ 2*G^h := by
  rw [cdiff]
  exact mul_le_mul_of_nonneg_left e.2.2.2 (by norm_num)

theorem Box.ne (e : Box n a h X) : X ≠ star X := by
  intro g
  have t := congrArg Zsqrtd.im g
  simp at t
  exact e.2.1 (by omega)

theorem bound (hx : Box n a h X) (hz : Box m b w Z)
    (p : h+1000 ≤ a) (M d j : ℕ) :
    mag (tr X (star X) (weights Z (Z-star Z) d) M j) ≤
      2^(j+2*M) * G^(b+(a-h)*d+h*M) + 2^(1+j+d+M) * G^(w+a*M) := by
  have gp := Gpos
  have xs := hx.2.2.1
  have ys := (cstar X).le.trans xs
  have pe : G^a = G^(a-h)*G^h := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have e : G^a / G^(a-h) = G^h := by
    rw [div_eq_iff (by positivity),mul_comm]
    exact pe
  have hC := tr_f_bound hx.diff ys (step (by omega : 1000 ≤ a-h)).le (by positivity)
    (by positivity) (by rw [e];linear_combination pe) M d j
  rw [e] at hC
  have hU := tr_u_bound xs ys (by positivity)
    (by linarith [pow_pos gp a] : 3*G^a ≤ 2*(2*G^a)) M d j
  unfold weights
  rw [tr_lin,neg_mul,← sub_eq_add_neg]
  refine (mag_sub _ _).trans ?_
  rw [mag_mul,mag_mul]
  refine le_trans (add_le_add (mul_le_mul hz.2.2.1 hC (norm_nonneg _) (by positivity))
    (mul_le_mul hz.diff hU (norm_nonneg _) (by positivity))) ?_
  apply add_le_add
  · refine le_trans (b:=G^b * (2^j * (G^(a-h))^d * (2^2*G^h)^M)) ?_ ?_
    · gcongr
      linarith [pow_pos gp h]
    · simp only [pow_add,mul_pow,pow_mul]
      exact le_of_eq (by ring)
  · simp only [pow_add,pow_one,mul_pow,pow_mul]
    exact le_of_eq (by ring)

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
theorem margin (hs : 0 < s) (hj : j+d ≤ s) (ht : M ≤ 2*s)
    (f : a + 6000*s ≤ 500*l) (g : b + 6000*s ≤ 500*l) :
    ((2:ℝ)^(j+2*M) * G^a + 2^(1+j+d+M) * G^b)^2 < 17^l := by
  have gp := Gpos
  have x : 2^(j+2*M) * G^a + 2^(1+j+d+M) * G^b ≤
      (2:ℝ)^(6*s)*G^(max a b) := by
    calc
      _ ≤ (2:ℝ)^(6*s-1)*G^(max a b)+2^(6*s-1)*G^(max a b) := by
        gcongr <;> first | exact Ggt.le | omega | norm_num
      _ = _ := by rw [← two_mul,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have z : (2:ℝ)^(6*s) * G^(max a b) < G^(500*l) := by
    calc
      _ < (G^1000)^(6*s)*G^(max a b) := by
        gcongr
        exact step (by decide)
      _ = G^(6000*s+max a b) := by rw [← pow_mul,← pow_add];congr 1;omega
      _ ≤ _ := pow_le_pow_right₀ Ggt.le (by omega)
  have u := pow_lt_pow_left₀ (x.trans_lt z) (by positivity) (by decide : (2:ℕ) ≠ 0)
  rwa [← pow_mul,show 500*l*2 = 1000*l by ring,pow_mul,Gpow] at u

def Fits (a h b w s d M l : ℕ) :=
  b+(a-h)*d+h*M+6000*s ≤ 500*l ∧ w+a*M+6000*s ≤ 500*l

theorem vanish (hx : Box n a h X) (hz : Box m b w Z)
    (p : h+1000 ≤ a) (hs : 0 < s) (hj : j+d ≤ s) (ht : M ≤ 2*s)
    (h1 : j+i ≤ M) (h2 : r ≤ j+d+1)
    (e : Fits a h b w s d M (min (n*i) m + min (n*r) m)) :
    tr X (star X) (weights Z (Z-star Z) d) M j = 0 := by
  by_contra bad
  have v := hz.conj
  rw [← sub_sub_cancel Z (star Z)] at v
  have g := SplitGap.dims hx.1 hx.conj hz.1 v h1 h2
  exact (margin hs hj ht e.1 e.2).not_ge ((SplitGap.lower g bad).trans
    (pow_le_pow_left₀ (norm_nonneg _) (bound hx hz p M d j) 2))

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
def Parallel (X Z : GaussianInt) := X.re*Z.im = X.im*Z.re
def Quartic (X Z : GaussianInt) :=
  8*X.re*Z.re*X.im^3=Z.im*(X.re^4+6*X.re^2*X.im^2-3*X.im^4)

theorem short_cross (hx : Box n a h X) (hz : Box m b w Z)
    (p : h+1000 ≤ a) (q : n ≤ m)
    (f : b+h+6000 ≤ 1000*n) (g : w+a+6000 ≤ 1000*n) : Parallel X Z := by
  have e : Fits a h b w 1 0 1 (min (n*1) m + min (n*1) m) := by
    unfold Fits
    simp only [mul_one,mul_zero,add_zero,min_eq_left q]
    omega
  have v := vanish (M:=1) (j:=0) hx hz p (by decide) (by decide) (by decide)
    (by decide) (by decide) e
  have u := congrArg Zsqrtd.im v
  norm_num [tr,weights,f_zero,OMA.A274721.u] at u
  unfold Parallel
  omega

theorem quartic_eq (X Z : GaussianInt) :
    (tr X (star X) (weights Z (Z-star Z) 1) 4 1).im =
      -4*(8*X.re*Z.re*X.im^3-Z.im*(X.re^4+6*X.re^2*X.im^2-3*X.im^4)) := by
  rw [single_identity]
  norm_num [pow_succ]
  ring

theorem single (hx : Box n a h X) (hz : Box m b w Z) (p : h+1000 ≤ a)
    (t : Fits a h b w 3 1 4 (min (n*3) m + min (n*3) m)) : Quartic X Z := by
  have v := vanish (M:=4) (j:=1) hx hz p (by decide) (by decide) (by decide)
    (by decide) (by decide) t
  rw [Nat.cast_one] at v
  have y := quartic_eq X Z
  rw [v,Zsqrtd.im_zero] at y
  unfold Quartic
  omega

theorem paired (hx : Box n a h X) (hz : Box m b w Z) (p : h+1000 ≤ a)
    (hs : 0<s) (hd : d<s)
    (e : Fits a h b w s d (2*s-d) (min (n*s) m + min (n*(s+1)) m)) : False := by
  have st : weights Z (Z-star Z) d 0 ≠ 0 := by
    simpa [weights,u,f,Ring.multichoose_one,sub_eq_add_neg] using hz.nz
  apply tr_no_pair (weights_rec Z (Z-star Z) d) st hx.nz
    (by simpa using hx.nz : star X ≠ 0) hx.ne (2*s-d) (↑(s-d)) (by omega) (by omega)
  · exact vanish hx hz p hs (by omega) (by omega) (by omega) (by omega) e
  · rw [show (↑(s-d):ℤ)-1 = ↑(s-d-1) by omega]
    rw [add_comm (min _ _)] at e
    exact vanish hx hz p hs (by omega) (by omega) (by omega) (by omega) e

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
abbrev Ratio := ℕ × ℕ
variable {P Q : Ratio}

def segment (P Q : Ratio) (u v x y : ℕ) : Bool :=
  decide (0 < P.2 ∧ 0 < Q.2 ∧
    u*P.2 + v*P.1 ≤ x*P.2 + y*P.1 ∧ u*Q.2 + v*Q.1 ≤ x*Q.2 + y*Q.1)

theorem line {u v x y : ℕ} (pq : segment P Q u v x y)
    (hp : P.1*n ≤ P.2*m) (hq : Q.2*m ≤ Q.1*n) :
    u*n+v*m ≤ x*n+y*m := by
  simp only [segment,decide_eq_true_eq] at pq
  obtain ⟨p,q,f,g⟩ := pq
  rcases le_total v y with e|e
  · apply le_of_mul_le_mul_left _ p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    linarith only [Nat.mul_le_mul_right n f,Nat.mul_le_mul_left j hp]
  · apply le_of_mul_le_mul_left _ q
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    linarith only [Nat.mul_le_mul_right n g,Nat.mul_le_mul_left j hq]

def cost (P Q : Ratio) (s r u v : ℕ) : Bool :=
  segment P Q u v 0 1000 && segment P Q u v (500*s) 500 &&
    segment P Q u v (500*(s+r)) 0

theorem cost_le (e : cost P Q s r a b)
    (hp : P.1*n ≤ P.2*m) (hq : Q.2*m ≤ Q.1*n) (hr : s ≤ r) :
    a*n+b*m ≤ 500*(min (n*s) m + min (n*r) m) := by
  simp only [cost,Bool.and_eq_true] at e
  have t := line e.1.1 hp hq
  have u := line e.1.2 hp hq
  have v := line e.2 hp hq
  rw [mul_assoc,mul_comm s n] at u
  rw [mul_assoc,add_mul,mul_comm s n,mul_comm r n] at v
  have g := Nat.mul_le_mul_left n hr
  omega

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
variable {P Q : Ratio}
def certify (A H B W : ℕ) (P Q : Ratio) (s d M r : ℕ) : Bool :=
  decide (s ≤ 45) && cost P Q s r (1+(A-H)*d+H*M) B &&
    cost P Q s r (1+A*M) W

theorem certified (e : certify A H B W P Q s d M r)
    (hn : 1000000 ≤ n) (hp : P.1*n ≤ P.2*m) (hq : Q.2*m ≤ Q.1*n) (hr : s ≤ r) :
    Fits (A*n) (H*n) (B*m) (W*m) s d M (min (n*s) m + min (n*r) m) := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at e
  have t := cost_le e.1.2 hp hq hr
  have u := cost_le e.2 hp hq hr
  have f : 6000*s ≤ n := by omega
  unfold Fits
  rw [← Nat.sub_mul]
  constructor
  · linarith only [t,f]
  · linarith only [u,f]

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
def Tail (A H B W k : ℕ) : Prop :=
  2*H ≤ A ∧ k ≤ 94 ∧
  32*(A*k+200*H+100*(B+1))+100*(A+B+1) ≤ 32*(100000+2*H*k)+200*H ∧
  32*(200*A+100*(W+1))+100*(W+1) ≤ 32*(100000+A*k)

theorem extend {c' : ℕ} (g : 32 ≤ s) (e : 32*a+b ≤ 32*c') : s*a+b ≤ s*c' := by
  have t : a ≤ c' := by omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le g
  linarith only [e,Nat.mul_le_mul_left u t]

theorem tail_coeff (e : Tail A H B W k) (g : 32 ≤ s)
    (d1 : k*s ≤ 100*d) (d2 : 100*d ≤ k*s+100) :
    d<s ∧ (A-H)*d + H*(2*s-d) + B*(s+1) + s ≤ 1000*s ∧
      A*(2*s-d) + W*(s+1) + s ≤ 1000*s := by
  have h := e.1
  have z := e.2.1
  have hd : d<s := by have := Nat.mul_le_mul_right s z;omega
  have f : A-H+H=A := Nat.sub_add_cancel (by omega)
  have u : 2*s-d+d=2*s := Nat.sub_add_cancel (by omega)
  have q := e.2.2.1
  have p := e.2.2.2
  have e1 : 32*(A*k+200*H+100*(B+1))+100*(A-2*H+B+1) ≤ 32*(100000+2*H*k) := by
    have v := Nat.sub_add_cancel h
    omega
  have t := extend g e1
  have y := extend g p
  have j := Nat.sub_add_cancel h
  refine ⟨hd,?_,?_⟩
  · linarith only [t,Nat.mul_le_mul_left (A-2*H) d2,congrArg (· * d) f,
      congrArg (· * H) u,congrArg (· * d) j,congrArg (· * (k*s+100)) j,j]
  · linarith only [y,Nat.mul_le_mul_left A d1,congrArg (· * A) u]

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
theorem tail_bounds (hn : 1000000 ≤ n) (e : Tail A H B W k)
    (g : 32 ≤ s) (p : n*s ≤ m) (q : m < n*(s+1))
    (d1 : k*s ≤ 100*d) (d2 : 100*d ≤ k*s+100) :
    d<s ∧ Fits (A*n) (H*n) (B*m) (W*m) s d (2*s-d)
      (min (n*s) m + min (n*(s+1)) m) := by
  have c := tail_coeff e g d1 d2
  refine ⟨c.1,?_⟩
  unfold Fits
  rw [min_eq_left p,min_eq_right q.le,← Nat.sub_mul]
  have t := Nat.mul_le_mul_right s (show 6000 ≤ n by omega)
  constructor
  · linarith only [Nat.mul_le_mul_left n c.2.1,Nat.mul_le_mul_left B q.le,p,t]
  · linarith only [Nat.mul_le_mul_left n c.2.2,Nat.mul_le_mul_left W q.le,p,t]

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
theorem norm_eq (X : GaussianInt) : X.norm = X.re^2 + X.im^2 := by
  simp [Zsqrtd.norm,sq]

theorem norm_div (h : J^n ∣ X) : (17:ℤ)^n ∣ X.re^2 + X.im^2 := by
  obtain ⟨c,t⟩ := h
  rw [← norm_eq,t,Zsqrtd.norm_mul,norm_power]
  exact dvd_mul_right _ _

theorem floor_mag (h : J^n ∣ X) (t : X.im ≠ 0) : G^(500*n) ≤ mag X := by
  have b : X ≠ 0 := fun e => t (by rw [e];rfl)
  have c := SplitGap.lower (show J^n * (star J)^0 ∣ X by simpa using h) b
  have e : (G^(500*n))^2 ≤ mag X^2 := by
    rw [← pow_mul,show 500*n*2=1000*n by ring,pow_mul,Gpow]
    simpa using c
  nlinarith [show 0 ≤ mag X from norm_nonneg _]

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
theorem five : 5 ≤ G^569 := by
  have gp := Gpos
  by_contra! f
  have u := pow_lt_pow_left₀ f (by positivity) (by decide : (1000:ℕ) ≠ 0)
  rw [← pow_mul,mul_comm,pow_mul,Gpow] at u
  exact u.not_ge (by exact_mod_cast (by decide +kernel : (5:ℕ)^1000 ≤ 17^569))

theorem of_short (h : Short n c) (hn : 1 < n) :
    Box n (569*n) (0*n) (J^n*c) := by
  refine ⟨dvd_mul_right _ _, by rw [h.1];decide, ?_,by rw [h.1];simp⟩
  rw [pow_mul]
  refine le_trans (b:=(5:ℝ)^n) ?_ (pow_le_pow_left₀ (by norm_num) five _)
  have v := h.2.2.trans (Nat.pow_le_pow_left (limit_spec hn).1.le 2)
  have w : (J^n*c).norm ≤ ((5:ℤ)^n)^2 := by
    rw [Zsqrtd.norm_mul,norm_power]
    refine le_trans (b:=(17:ℤ)^n*(c.norm.natAbs:ℤ)) ?_ (by exact_mod_cast v)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Int.natCast_natAbs]
    exact le_abs_self _
  have p : mag (J^n*c)^2 ≤ ((5:ℝ)^n)^2 := by rw [mag_sq];exact_mod_cast w
  nlinarith [show 0 ≤ (5:ℝ)^n by positivity]

end
end OMA.A274721.BoxGap

namespace OMA.A274721.WaveOrder
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem cop : IsCoprime J (star J) := ⟨⟨2,-1⟩,-2,by decide⟩

end
end OMA.A274721.WaveOrder

namespace OMA.A274721.WaveBox
noncomputable section
open WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)

variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem real_dvd (p : J^s ∣ (x:GaussianInt)) : (17:ℤ)^s ∣ x := by
  have t := map_dvd (starRingEnd GaussianInt) p
  simp only [map_pow,map_intCast,starRingEnd_apply] at t
  have v : J^s*(star J)^s ∣ (x:GaussianInt) := by
    obtain ⟨Y,e⟩ := t
    rw [e] at p ⊢
    rw [mul_comm (J^s)]
    exact mul_dvd_mul_left _ ((cop.pow (m:=s) (n:=s)).dvd_of_dvd_mul_left p)
  rw [← mul_pow,show J*star J = 17 by decide,show (17:GaussianInt)^s=((17^s:ℤ):GaussianInt) by norm_cast] at v
  obtain ⟨Y,e⟩ := v
  refine ⟨Y.re,?_⟩
  generalize (17:ℤ)^s = N at e ⊢
  simpa using congrArg Zsqrtd.re e

end
end OMA.A274721.WaveBox

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem cubic_bound (e : 4*g = v^2*(x^2+1)^2*(x^2+4))
    (t : (17:ℤ)^m ∣ g) (p : v≠0) : (17:ℤ)^(3*m) ≤ (8*g*v^2)^2 := by
  have a : (17:ℤ)^m ∣ v^2*(x^2+1)^2*(x^2+4) := by
    rw [← e];exact dvd_mul_of_dvd_right t _
  have prime : Prime (17:ℤ) := by norm_num
  have b : (1:ℤ)≤v^2 := by have := sq_pos_of_ne_zero p;omega
  rw [mul_comm 3,pow_mul]
  by_cases r : (17:ℤ) ∣ x^2+1
  · have l : ¬ (17:ℤ) ∣ x^2+4 := by
      intro h
      exact (by decide : ¬ (17:ℤ) ∣ 3) (show (17:ℤ) ∣ 3 by
        rw [show (3:ℤ)=x^2+4-(x^2+1) by ring];exact dvd_sub h r)
    have d := (prime.coprime_iff_not_dvd.mpr l).pow_left.dvd_of_dvd_mul_right a
    apply le_trans (pow_le_pow_left₀ (by positivity) (Int.le_of_dvd (by positivity) d) 3)
    rw [show 8*g*v^2=2*v^4*(x^2+1)^2*(x^2+4) by linear_combination 2*v^2*e]
    calc
      _ = v^6*(x^2+1)^4*(x^2+1)^2 := by ring
      _ ≤ v^6*(x^2+1)^4*(x^2+4)^2 := by gcongr;omega
      _ ≤ _ := by
        rw [show (2*v^4*(x^2+1)^2*(x^2+4))^2 =
          (4*v^2)*(v^6*(x^2+1)^4*(x^2+4)^2) by ring]
        exact le_mul_of_one_le_left (by positivity) (by omega)
  · rw [mul_right_comm] at a
    have d := (prime.coprime_iff_not_dvd.mpr r).pow.dvd_of_dvd_mul_right a
    apply le_trans (pow_le_pow_left₀ (by positivity) (Int.le_of_dvd (by positivity) d) 3)
    rw [show 8*g*v^2=2*v^4*(x^2+1)^2*(x^2+4) by linear_combination 2*v^2*e]
    have f : x^2+4 ≤ 4*v^2*(x^2+1)^4 := by
      calc
        _ ≤ 4*1*(x^2+1) := by nlinarith
        _ ≤ _ := by gcongr;exact le_self_pow₀ (by nlinarith) (by decide)
    convert mul_le_mul_of_nonneg_left f (by positivity : 0≤v^6*(x^2+4)^2) using 1 <;> ring
end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem square_bound (e : (x^2-1)*v= -2*x*y)
    (t : (17:ℤ)^m ∣ y^2+v^2) (p : v≠0) :
    (17:ℤ)^(3*m) ≤ (8*(y^2+v^2)*v^2)^2 := by
  have i : x ∣ v := ⟨x*v+2*y, by linear_combination -e⟩
  obtain ⟨q,rfl⟩ := i
  have hx := left_ne_zero_of_mul p
  have hq := right_ne_zero_of_mul p
  have r : 2*y= -(x^2-1)*q := by
    apply mul_left_cancel₀ hx
    linear_combination e
  have l : 4*(y^2+(x*q)^2)=q^2*(x^2+1)^2 := by
    linear_combination (2*y-(x^2-1)*q)*r
  have d : (17:ℤ)^m ∣ q^2*(x^2+1)^2 := by rw [← l];exact dvd_mul_of_dvd_right t _
  have a := Int.le_of_dvd (by positivity) d
  rw [mul_comm 3,pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) a 3)
  rw [show 8*(y^2+(x*q)^2)*(x*q)^2=2*q^4*(x^2+1)^2*x^2 by linear_combination 2*(x*q)^2*l]
  have b : (x^2+1)^2 ≤ 4*q^2*(x^2)^2 := by
    have w : (1:ℤ)≤q^2 := by have := sq_pos_of_ne_zero hq;omega
    calc
      _ ≤ (2*x^2)^2 := pow_le_pow_left₀ (by positivity) (by have := sq_pos_of_ne_zero hx;omega) _
      _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  convert mul_le_mul_of_nonneg_left b (by positivity : 0≤q^6*(x^2+1)^4) using 1 <;> ring
end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
def Cubic (X Z : GaussianInt) : Prop :=
  Z.im*X.re*(X.re^2+3*X.im^2)=2*Z.re*X.im^3

def Double (X Z : GaussianInt) : Prop :=
  (X.re^2-X.im^2)*Z.im=2*X.re*X.im*Z.re

theorem third (hx : Box n a h X) (hz : Box m b w Z) (p : h+1000 ≤ a)
    (t : Fits a h b w 2 0 3 (min (n*2) m + min (n*2) m)) : Cubic X Z := by
  have v := vanish (M:=3) (j:=1) hx hz p (by decide) (by decide) (by decide)
    (by decide) (by decide) t
  have u := congrArg Zsqrtd.im v
  norm_num [tr,weights,f_zero,OMA.A274721.u] at u
  unfold Cubic
  linarith only [u]

theorem second (hx : Box n a h X) (hz : Box m b w Z) (p : h+1000 ≤ a)
    (t : Fits a h b w 2 1 2 (min (n*2) m + min (n*2) m)) : Double X Z := by
  have v := vanish (M:=2) (j:=0) hx hz p (by decide) (by decide) (by decide)
    (by decide) (by decide) t
  have u := congrArg Zsqrtd.im v
  norm_num [tr,weights,f,Ring.multichoose_one,OMA.A274721.u] at u
  unfold Double
  linarith only [u]
end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem cubic_formula (e : v*x*(x^2+3)= -2*y) :
    4*(y^2+v^2)=v^2*(x^2+1)^2*(x^2+4) := by
  linear_combination (2*y-v*x*(x^2+3))*e

theorem integral_ratio (p : z ≠ 0) (e : -1*z*(z^2+3*v^2)=2*y*v^3) :
    ∃ x : ℤ, z=x*v := by
  obtain ⟨g,a,b,r,s,t,u⟩ := QuarticGap.decompose (v:=v) p
  rw [s,t] at e ⊢
  have d : b ∣ a^3 := by
    refine ⟨-3*a*b-2*y*b^2,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 r)
    linear_combination -e
  obtain ⟨w,h⟩ := (u.symm.pow_right).dvd_of_dvd_mul_left (show b ∣ a^3*1 by simpa)
  exact ⟨a*w, by linear_combination (g*a)*h⟩

theorem cubic_rev (h : Cubic X Z) (p : X.re ≠ 0) (q : X.im ≠ 0)
    (t : Z.im = -1) : 4*(Z.re^2+Z.im^2) = Z.im^2*((X.re/X.im)^2+1)^2*((X.re/X.im)^2+4) := by
  unfold Cubic at h
  rw [t] at h ⊢
  obtain ⟨x,he⟩ := integral_ratio p h
  rw [he,Int.mul_ediv_cancel _ q]
  rw [← neg_sq Z.re]
  apply cubic_formula
  rw [he] at h
  apply mul_right_cancel₀ (pow_ne_zero 3 q)
  linear_combination h

theorem cubic_left (h : Cubic X Z) (t : X.im = -1) :
    4*(Z.re^2+Z.im^2) = Z.im^2*(X.re^2+1)^2*(X.re^2+4) := by
  unfold Cubic at h
  rw [t] at h
  apply cubic_formula
  linear_combination h
end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
variable {D : ℕ}
def Slim (D n : ℕ) (X : GaussianInt) :=
  J^n ∣ X ∧ X.im ≠ 0 ∧ mag X * |(X.im:ℝ)| ≤ G^((500+D)*n)

theorem Slim.im (e : Slim D n X) : |(X.im:ℝ)| ≤ G^(D*n) := by
  have gp := Gpos
  apply le_of_mul_le_mul_left _ (pow_pos gp (500*n))
  rw [← pow_add,show 500*n+D*n=(500+D)*n by ring]
  exact (mul_le_mul_of_nonneg_right (floor_mag e.1 e.2.1) (abs_nonneg _)).trans e.2.2

theorem Slim.box (e : Slim D n X) (p : a+h=(500+D)) (q : G^(h*n) ≤ |(X.im:ℝ)|)
    (u : |(X.im:ℝ)| ≤ G^(H*n)) : Box n (a*n) (H*n) X := by
  have gp := Gpos
  refine ⟨e.1,e.2.1,?_,u⟩
  apply le_of_mul_le_mul_right _ (pow_pos gp (h*n))
  rw [← pow_add,← add_mul,p]
  exact (mul_le_mul_of_nonneg_left q (show 0 ≤ mag X from norm_nonneg _)).trans e.2.2

theorem Slim.first (e : Slim D n X) : G^(0*n) ≤ |(X.im:ℝ)| := by
  rw [zero_mul,pow_zero]
  exact_mod_cast (show (1:ℤ) ≤ |X.im| from abs_pos.mpr e.2.1)

end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem Slim.narrow (e : Slim 180 n X) (g : 1000000 ≤ n) : 3*|X.im| < |X.re| := by
  by_contra! b
  have u := e.im
  have f : |(X.re:ℝ)| ≤ 3*|(X.im:ℝ)| := by exact_mod_cast b
  have t : mag X ≤ 4*|(X.im:ℝ)| := by
    have v := pow_le_pow_left₀ (abs_nonneg _) f 2
    rw [mul_pow,sq_abs,sq_abs] at v
    nlinarith [cnorm X,sq_abs (X.im:ℝ),abs_nonneg (X.im:ℝ)]
  have i : G^(500*n) < G^(500*n) := by
    have gp := Gpos
    calc
      _ ≤ mag X := floor_mag e.1 e.2.1
      _ ≤ 4*G^(180*n) := t.trans (by gcongr)
      _ < G^1000*G^(180*n) := by gcongr;rw [Gpow];norm_num
      _ ≤ G^(500*n) := by rw [← pow_add]; exact pow_le_pow_right₀ Ggt.le (by omega)
  exact (lt_irrefl _) i

theorem Slim.reject (e : Slim 180 n X) (g : 1000000 ≤ n) (i : Z.im = -1) :
    ¬ Quartic X Z := by
  intro h
  have t := e.narrow g
  have p : X.re ≠ 0 := by intro a;rw [a,abs_zero] at t; linarith [abs_nonneg X.im]
  unfold Quartic at h
  rw [i] at h
  exact t.not_ge (QuarticGap.reverse (w:=-Z.re) p e.2.1 (by linear_combination h))

theorem Slim.small (e : Slim 220 n X) (g : 1000000 ≤ n) :
    (5184*(X.re^2+X.im^2)*X.im^2)^3 < (17:ℤ)^(5*n) := by
  have gp := Gpos
  have t : (5184*((X.re:ℝ)^2+X.im^2)*X.im^2)^3 < (17:ℝ)^(5*n) := by
    rw [← cnorm, mul_assoc (5184:ℝ), ← sq_abs (X.im:ℝ), ← mul_pow]
    calc
      _ ≤ (5184*(G^(720*n))^2)^3 := by
        have l : 0 ≤ mag X := norm_nonneg _
        gcongr
        exact e.2.2
      _ < ((G^1000)^4*(G^(720*n))^2)^3 := by gcongr;rw [Gpow];norm_num
      _ ≤ _ := by
        rw [← Gpow,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ Ggt.le (by omega)
  exact_mod_cast t

theorem Slim.reject_left (e : Slim 220 m Z) (g : 1000000 ≤ m) (h : 0<n)
    (t : J^n ∣ X) (i : X.im = -1) : ¬ Quartic X Z := by
  intro u
  unfold Quartic at u
  rw [i] at u
  have q := norm_div t
  rw [i] at q
  norm_num at q
  have p : (17:ℤ) ∣ X.re^2+1 := (dvd_pow_self _ h.ne').trans q
  have d := norm_div e.1
  have f : (17:ℤ)^m ∣ (-Z.re)^2 + Z.im^2 := by rwa [neg_sq]
  have b := QuarticGap.obstruction p f e.2.1 (by linear_combination u)
  rw [neg_sq] at b
  exact (e.small g).not_ge b
theorem Slim.tiny (e : Slim 220 n X) (g : 1000000 ≤ n) :
    (8*(X.re^2+X.im^2)*X.im^2)^2 < (17:ℤ)^(3*n) := by
  have gp := Gpos
  have t : (8*((X.re:ℝ)^2+X.im^2)*X.im^2)^2 < (17:ℝ)^(3*n) := by
    rw [← cnorm, mul_assoc (8:ℝ), ← sq_abs (X.im:ℝ), ← mul_pow]
    calc
      _ ≤ (8*(G^(720*n))^2)^2 := by
        have l : 0 ≤ mag X := norm_nonneg _
        gcongr
        exact e.2.2
      _ < ((G^1000)^4*(G^(720*n))^2)^2 := by gcongr;rw [Gpow];norm_num
      _ ≤ _ := by
        rw [← Gpow,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ Ggt.le (by omega)
  exact_mod_cast t

end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
def Blocked (X Z : GaussianInt) (W : ℕ) : Prop :=
  ¬ Quartic X Z ∧ ¬ Cubic X Z ∧ (0<W → ¬ Double X Z)

theorem Slim.block_right (e : Slim 180 n X) (g : 1000000 ≤ n) (r : n ≤ m)
    (h : Box m (569*m) (0*m) Z) (i : Z.im = -1) : Blocked X Z 0 := by
  refine ⟨e.reject g i,?_,by omega⟩
  intro t
  have p : X.re ≠ 0 := by
    intro k
    have w := e.narrow g
    rw [k,abs_zero] at w
    linarith [abs_nonneg X.im]
  have f : Slim 220 m Z := by
    refine ⟨h.1,h.2.1,?_⟩
    rw [i];norm_num
    exact h.2.2.1.trans (pow_le_pow_right₀ Ggt.le (by omega))
  exact (f.tiny (by omega)).not_ge
    (cubic_bound (cubic_rev t p e.2.1 i) (norm_div h.1) h.2.1)

theorem Slim.block_left (e : Slim 220 m Z) (g : 1000000 ≤ m) (h : 0<n)
    (t : J^n ∣ X) (i : X.im = -1) : Blocked X Z W := by
  refine ⟨e.reject_left g h t i,?_,?_⟩
  · intro u
    exact (e.tiny g).not_ge (cubic_bound (cubic_left u i) (norm_div e.1) e.2.1)
  · intro _ u
    unfold Double at u
    rw [i] at u
    exact (e.tiny g).not_ge
      (square_bound (x:=X.re) (by linear_combination u) (norm_div e.1) e.2.1)
end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
variable {P Q : Ratio}
abbrev Row8 := Ratio × ℕ × ℕ × ℕ

def checkStep (A H B W : ℕ) (P Q : Ratio) (s d : ℕ) : ℕ → Bool
  | 0 => decide (0<s ∧ d<s) && certify A H B W P Q s d (2*s-d) (s+1)
  | 1 => certify A H B W P Q 3 1 4 3
  | 2 => certify A H B W P Q 2 0 3 2
  | _ => decide (0<W) && certify A H B W P Q 2 1 2 2

def verify8 (A H B W : ℕ) (P : Ratio) : List Row8 → Bool
  | [] => decide (32 * P.2 ≤ P.1)
  | (Q,s,d,v)::L => checkStep A H B W P Q s d v && verify8 A H B W Q L

def checks8 (A H B W : ℕ) (P : Ratio) (L : List Row8) :=
  segment (1,1) P (1+H) B 1000 0 && segment (1,1) P (1+A) W 1000 0 &&
  verify8 A H B W P L

theorem traverse8 (hx : Box n (A*n) (H*n) X) (hz : Box m (B*m) (W*m) Z)
    (hn : 1000000 ≤ n) (p : H*n+1000 ≤ A*n) (q : m ≤ 32*n) (o : Blocked X Z W)
    {L : List Row8} (e : verify8 A H B W P L) (hp : P.1*n < P.2*m) :
    False := by
  induction L generalizing P with
  | nil =>
    simp only [verify8,decide_eq_true_eq] at e
    linarith only [Nat.mul_le_mul_right n e,Nat.mul_le_mul_left P.2 q,hp]
  | cons row L ih =>
    obtain ⟨Q,s,d,t⟩ := row
    simp only [verify8,Bool.and_eq_true] at e
    rcases lt_or_ge (Q.1*n) (Q.2*m) with g | g
    · exact ih e.2 g
    rcases t with _|⟨_|⟨_|t⟩⟩
    · simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at e
      exact paired hx hz p e.1.1.1 e.1.1.2
        (certified e.1.2 hn hp.le g (by omega))
    · exact o.1 (single hx hz p (certified e.1 hn hp.le g le_rfl))
    · exact o.2.1 (third hx hz p (certified e.1 hn hp.le g le_rfl))
    · simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at e
      exact o.2.2 e.1.1 (second hx hz p (certified e.1.2 hn hp.le g le_rfl))

theorem small_ratio8 (hx : Box n (A*n) (H*n) X) (hz : Box m (B*m) (W*m) Z)
    (hn : 1000000 ≤ n) (p : H*n+1000 ≤ A*n) (r : n ≤ m) (q : m ≤ 32*n) (o : Blocked X Z W)
    {L : List Row8} (e : checks8 A H B W P L) : Parallel X Z := by
  simp only [checks8,Bool.and_eq_true] at e
  rcases lt_or_ge (P.1*n) (P.2*m) with g | g
  · exact (traverse8 hx hz hn p q o e.2 g).elim
  have u : (1,1).1*n ≤ (1,1).2*m := by simpa using r
  apply short_cross hx hz p r
  · linarith only [hn,line e.1.1 u g]
  · linarith only [hn,line e.1.2 u g]

def Rule8 (A H B W : ℕ) :=
  ∃ (k : ℕ) (P : Ratio) (L : List Row8), Tail A H B W k ∧ checks8 A H B W P L

theorem apply_rule8 (e : Rule8 A H B W) (hx : Box n (A*n) (H*n) X)
    (hz : Box m (B*m) (W*m) Z) (hn : 1000000 ≤ n) (p : H*n+1000 ≤ A*n) (r : n ≤ m) (o : Blocked X Z W) :
    Parallel X Z := by
  obtain ⟨k,P,L,t,f⟩ := e
  by_cases u : m ≤ 32*n
  · exact small_ratio8 hx hz hn p r u o f
  let s := m/n
  let d := (k*s+99)/100
  have g : 32 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have l := Nat.mul_div_le m n
  have v : m < n*(s+1) := by
    rw [mul_comm]
    by_contra! he
    have bad := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr he
    unfold s at bad
    omega
  have y := tail_bounds (d:=d) hn t g l v (by unfold d;omega) (by unfold d;omega)
  exact (paired hx hz p (by omega) y.1 y.2).elim

end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem strip0 : Rule8 680 13 569 0 := by
  refine ⟨55, (986,569),
    [((1473,569),1,0,0), ((1793,569),2,1,0), ((2280,569),3,1,1),
     ((2767,569),3,1,0), ((407,69),5,3,0), ((4061,569),5,2,0),
     ((4701,569),7,4,0), ((5355,569),7,3,0), ((5995,569),9,5,0),
     ((6969,569),10,5,0), ((7609,569),12,7,0), ((8583,569),13,7,0),
     ((9877,569),15,8,0), ((11171,569),17,9,0), ((12465,569),19,10,0),
     ((14079,569),22,12,0), ((15693,569),25,14,0), ((17641,569),27,14,0),
     ((19575,569),31,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip1 : Rule8 667 26 569 0 := by
  refine ⟨53, (973,569),
    [((1447,569),1,0,0), ((1780,569),2,1,0), ((2254,569),3,1,1),
     ((2728,569),3,1,0), ((3061,569),4,2,0), ((394,69),5,3,0),
     ((4009,569),5,2,0), ((4675,569),7,4,0), ((5623,569),8,4,0),
     ((6571,569),9,4,0), ((7570,569),12,7,0), ((8518,569),13,7,0),
     ((9799,569),15,8,0), ((11080,569),17,9,0), ((12694,569),20,11,0),
     ((14590,569),22,11,0), ((16537,569),26,14,0), ((18766,569),29,15,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip2 : Rule8 654 39 569 0 := by
  refine ⟨51, (960,569),
    [((1421,569),1,0,0), ((1882,569),2,0,2), ((2228,569),3,1,1),
     ((2689,569),3,1,0), ((3035,569),4,2,0), ((127,23),5,3,0),
     ((3957,569),5,2,0), ((4649,569),7,4,0), ((5571,569),8,4,0),
     ((6493,569),9,4,0), ((7761,569),11,5,0), ((9029,569),13,6,0),
     ((10643,569),16,8,0), ((12487,569),18,8,0), ((14447,569),22,11,0),
     ((16637,569),25,12,0), ((19173,569),29,14,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip3 : Rule8 641 93 569 0 := by
  refine ⟨46, (906,569),
    [((1313,569),1,0,0), ((1720,569),2,0,2), ((2079,569),3,1,1),
     ((2486,569),3,1,0), ((5,1),4,2,0), ((3300,569),4,1,0),
     ((4018,569),6,3,0), ((4473,569),6,2,0), ((5191,569),8,4,0),
     ((6005,569),9,4,0), ((6819,569),10,4,0), ((7537,569),12,6,0),
     ((8351,569),13,6,0), ((9165,569),14,6,0), ((10338,569),16,7,0),
     ((11511,569),18,8,0), ((12684,569),20,9,0), ((13857,569),22,10,0),
     ((15030,569),24,11,0), ((16562,569),27,13,0), ((18190,569),29,13,0),
     ((19818,569),31,13,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip4 : Rule8 587 133 569 0 := by
  refine ⟨36, (866,569),
    [((1233,569),1,0,0), ((1600,569),2,0,2), ((2013,569),3,1,1),
     ((2380,569),3,1,0), ((293,69),4,2,0), ((3114,569),4,1,0),
     ((3527,569),5,2,0), ((4261,569),6,2,0), ((4995,569),7,2,0),
     ((5821,569),9,4,0), ((6876,569),10,3,0), ((8023,569),12,4,0),
     ((9583,569),15,6,0), ((11051,569),17,6,0), ((12932,569),20,7,0),
     ((14905,569),24,10,0), ((17107,569),27,10,0), ((19814,569),32,13,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip5 : Rule8 547 176 569 0 := by
  refine ⟨23, (823,569),
    [((1147,569),1,0,0), ((1471,569),2,0,2), ((1924,569),3,1,1),
     ((248,69),3,1,0), ((2443,569),3,0,0), ((2896,569),4,1,0),
     ((3544,569),5,1,0), ((4192,569),6,1,0), ((4840,569),7,1,0),
     ((5488,569),8,1,0), ((6394,569),10,3,0), ((7237,569),11,2,0),
     ((8338,569),13,3,0), ((9439,569),15,4,0), ((10735,569),17,4,0),
     ((12031,569),19,4,0), ((13585,569),22,6,0), ((15334,569),25,7,0),
     ((17278,569),28,7,0), ((19480,569),32,9,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip6 : Rule8 504 180 569 0 := by
  refine ⟨18, (819,569),
    [((1139,569),1,0,0), ((1459,569),2,0,2), ((1955,569),3,1,1),
     ((2419,569),3,0,0), ((3059,569),4,0,0), ((3699,569),5,0,0),
     ((4339,569),6,0,0), ((5475,569),8,1,0), ((6755,569),10,1,0),
     ((8387,569),13,3,0), ((10307,569),16,3,0), ((12227,569),19,3,0),
     ((14643,569),23,4,0), ((17699,569),28,5,0), ((21251,569),34,7,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip7 : Rule8 569 0 720 20 := by
  refine ⟨35, (111,80),
    [((1499,720),1,0,0), ((1999,720),2,0,2), ((833,240),2,0,0),
     ((293,72),3,1,0), ((17,4),3,0,0), ((131,24),4,1,0),
     ((4361,720),5,2,0), ((1787,240),6,2,0), ((6361,720),7,2,0),
     ((487,45),9,3,0), ((9223,720),11,4,0), ((1247,80),13,4,0),
     ((13223,720),15,4,0), ((2609,120),18,5,0), ((1543,60),22,7,0),
     ((21947,720),26,8,0), ((2883,80),30,8,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip8 : Rule8 569 0 700 39 := by
  refine ⟨39, (999,700),
    [((1499,700),1,0,0), ((1999,700),2,0,2), ((357,100),2,0,0),
     ((293,70),3,1,0), ((861,200),4,2,0), ((393,70),4,1,0),
     ((623,100),5,2,0), ((5361,700),6,2,0), ((6361,700),7,2,0),
     ((1948,175),9,3,0), ((9223,700),11,4,0), ((11223,700),13,4,0),
     ((6827,350),16,5,0), ((3217,140),19,6,0), ((18947,700),23,8,0),
     ((11189,350),27,9,0), ((1312,35),32,11,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip9 : Rule8 569 0 681 64 := by
  refine ⟨43, (333,227),
    [((1499,681),1,0,0), ((1999,681),2,0,2), ((810,227),3,1,1),
     ((2930,681),3,1,0), ((861,181),4,2,0), ((1310,227),4,1,0),
     ((4792,681),6,3,0), ((5792,681),7,3,0), ((2264,227),8,3,0),
     ((2741,227),10,4,0), ((3218,227),12,5,0), ((11654,681),14,5,0),
     ((4695,227),17,6,0), ((5649,227),21,8,0), ((6603,227),25,10,0),
     ((23240,681),29,11,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip10 : Rule8 569 0 656 80 := by
  refine ⟨46, (999,656),
    [((1499,656),1,0,0), ((1999,656),2,0,2), ((1215,328),3,1,1),
     ((1465,328),3,1,0), ((3361,656),4,2,0), ((4361,656),5,2,0),
     ((5361,656),6,2,0), ((849,82),8,3,0), ((8223,656),10,4,0),
     ((10085,656),13,6,0), ((12085,656),15,6,0), ((3629,164),18,7,0),
     ((8689,328),22,9,0), ((20809,656),26,10,0), ((12551,328),32,13,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip11 : Rule8 569 0 640 90 := by
  refine ⟨49, (999,640),
    [((1499,640),1,0,0), ((1999,640),2,0,2), ((243,64),3,1,1),
     ((3361,640),4,2,0), ((4361,640),5,2,0), ((5361,640),6,2,0),
     ((849,80),8,3,0), ((8223,640),10,4,0), ((2017,128),13,6,0),
     ((3129,160),16,7,0), ((7689,320),20,9,0), ((18809,640),24,10,0),
     ((11551,320),30,13,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip12 : Rule8 569 0 630 151 := by
  refine ⟨55, (111,70),
    [((143,63),2,1,3), ((193,63),2,1,0), ((27,7),3,1,1),
     ((654,151),3,1,0), ((3361,630),4,2,0), ((632,105),5,3,0),
     ((947,151),5,2,0), ((2396,315),6,3,0), ((1741,210),7,4,0),
     ((889,90),8,4,0), ((1417,126),10,6,0), ((77,6),11,6,0),
     ((1586,105),13,7,0), ((3649,210),15,8,0), ((2063,105),17,9,0),
     ((1424,63),20,11,0), ((8051,315),23,13,0), ((18533,630),26,14,0),
     ((3494,105),29,15,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip13 : Rule8 569 0 569 168 := by
  refine ⟨62, (999,569),
    [((1430,569),2,1,3), ((1930,569),2,1,0), ((2430,569),3,1,1),
     ((3361,569),4,2,0), ((4223,569),6,4,0), ((5223,569),7,4,0),
     ((6654,569),9,5,0), ((8516,569),12,7,0), ((10378,569),15,9,0),
     ((12671,569),19,12,0), ((15533,569),23,14,0), ((18826,569),28,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip14 : Rule8 569 0 552 211 := by
  refine ⟨68, (333,184),
    [((715,276),2,1,3), ((965,276),2,1,0), ((787,184),3,2,0),
     ((349,69),4,3,0), ((1085,211),4,2,0), ((158,23),5,3,0),
     ((2327,276),7,5,0), ((2827,276),8,5,0), ((6947,552),11,8,0),
     ((4189,276),13,9,0), ((1280,69),16,11,0), ((2017,92),19,13,0),
     ((14395,552),23,16,0), ((17257,552),27,18,0), ((3425,92),32,21,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem strip15 : Rule8 569 0 509 220 := by
  refine ⟨73, (43,22),
    [((1430,509),2,1,3), ((18,5),2,1,0), ((2361,509),3,2,0),
     ((3223,509),5,4,0), ((4223,509),6,4,0), ((5516,509),9,7,0),
     ((6947,509),11,8,0), ((8809,509),14,10,0), ((11102,509),18,13,0),
     ((2999,110),22,15,0), ((17550,509),29,21,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem on_right (hx : Slim 180 n X) (hz : Box m (569*m) (0*m) Z) (i : Z.im = -1)
    (g : 1000000 ≤ n) (t : n ≤ m) : Parallel X Z := by
  have test {a h l : ℕ} (q : Rule8 a l 569 0) (r : a+h=680) (p : l*n+1000 ≤ a*n)
      (b : G^(h*n) ≤ |(X.im:ℝ)|) (u : |(X.im:ℝ)| ≤ G^(l*n)) : Parallel X Z :=
    apply_rule8 q (hx.box r b u) hz g p t (hx.block_right g t hz i)
  rcases le_total |(X.im:ℝ)| (G^(13*n)) with u0|u0
  · exact test strip0 (by decide) (by omega) hx.first u0
  rcases le_total |(X.im:ℝ)| (G^(26*n)) with u1|u1
  · exact test strip1 (by decide) (by omega) u0 u1
  rcases le_total |(X.im:ℝ)| (G^(39*n)) with u2|u2
  · exact test strip2 (by decide) (by omega) u1 u2
  rcases le_total |(X.im:ℝ)| (G^(93*n)) with u3|u3
  · exact test strip3 (by decide) (by omega) u2 u3
  rcases le_total |(X.im:ℝ)| (G^(133*n)) with u4|u4
  · exact test strip4 (by decide) (by omega) u3 u4
  rcases le_total |(X.im:ℝ)| (G^(176*n)) with u5|u5
  · exact test strip5 (by decide) (by omega) u4 u5
  exact test strip6 (by decide) (by omega) u5 hx.im

theorem on_left (hx : Box n (569*n) (0*n) X) (i : X.im = -1) (hz : Slim 220 m Z)
    (g : 1000000 ≤ n) (t : n ≤ m) : Parallel X Z := by
  have test {a h l : ℕ} (q : Rule8 569 0 a l) (r : a+h=720)
      (b : G^(h*m) ≤ |(Z.im:ℝ)|) (u : |(Z.im:ℝ)| ≤ G^(l*m)) : Parallel X Z :=
    apply_rule8 q hx (hz.box r b u) g (by omega) t (hz.block_left (by omega) (by omega) hx.1 i)
  rcases le_total |(Z.im:ℝ)| (G^(20*m)) with u0|u0
  · exact test strip7 (by decide) hz.first u0
  rcases le_total |(Z.im:ℝ)| (G^(39*m)) with u1|u1
  · exact test strip8 (by decide) u0 u1
  rcases le_total |(Z.im:ℝ)| (G^(64*m)) with u2|u2
  · exact test strip9 (by decide) u1 u2
  rcases le_total |(Z.im:ℝ)| (G^(80*m)) with u3|u3
  · exact test strip10 (by decide) u2 u3
  rcases le_total |(Z.im:ℝ)| (G^(90*m)) with u4|u4
  · exact test strip11 (by decide) u3 u4
  rcases le_total |(Z.im:ℝ)| (G^(151*m)) with u5|u5
  · exact test strip12 (by decide) u4 u5
  rcases le_total |(Z.im:ℝ)| (G^(168*m)) with u6|u6
  · exact test strip13 (by decide) u5 u6
  rcases le_total |(Z.im:ℝ)| (G^(211*m)) with u7|u7
  · exact test strip14 (by decide) u6 u7
  exact test strip15 (by decide) u7 hz.im

end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem multiple (p : Parallel X Z) (i : X.im = -1) : Z = (-Z.im:ℤ)*X := by
  unfold Parallel at p
  rw [i] at p
  apply Zsqrtd.ext <;> simp [i]
  linear_combination p

theorem forced_dvd (h : Short n c) (t : n ≤ m) (u : J^m ∣ Z)
    (p : Parallel (J^n*c) Z) : (17:ℤ)^(m-n) ∣ Z.im := by
  have f := multiple p h.1
  have q : J^(m-n) ∣ (Z.im:GaussianInt)*c := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero n (by decide : J ≠ 0))).mp
    rw [← pow_add,Nat.add_sub_of_le t]
    convert dvd_neg.mpr u using 1
    conv_rhs => rw [f]
    push_cast
    ring
  have a : J^(m-n) ∣ ((Z.im*c.norm:ℤ):GaussianInt) := by
    rw [Int.cast_mul,show (c.norm:GaussianInt) = c * star c by
      apply Zsqrtd.ext <;> simp [Zsqrtd.norm];ring,←mul_assoc]
    exact dvd_mul_of_dvd_left q _
  have b : ¬(17:ℤ) ∣ c.norm := by
    intro k
    exact h.2.1 (Int.natAbs_dvd_natAbs.mpr k)
  exact ((show Prime (17:ℤ) by norm_num).coprime_iff_not_dvd.mpr b).pow_left.dvd_of_dvd_mul_right
    (WaveBox.real_dvd a)
end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem restrict {D : ℕ} (h : Short n c) (e : Slim D m Z)
    (p : Parallel (J^n*c) Z) :
    500*n+2000*(m-n) ≤ (500+D)*m ∧ (17:ℤ)^(m-n) ∣ Z.im := by
  have v : (17:ℤ)^(m-n) ∣ Z.im := by
    by_cases t : n ≤ m
    · exact forced_dvd h t e.1 p
    simp [show m-n=0 by omega]
  refine ⟨?_,v⟩
  have hb : G^(1000*(m-n)) ≤ |(Z.im:ℝ)| := by
    rw [pow_mul,Gpow]
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr e.2.1) (show (17:ℤ)^(m-n) ∣ |Z.im| by rcases le_total 0 Z.im with w|w; rwa [abs_of_nonneg w];rwa [abs_of_nonpos w,dvd_neg])
  have hm : G^(500*n) ≤ mag (J^n*c) := floor_mag (dvd_mul_right _ _) (by rw [h.1];decide)
  have eq : mag Z = |(Z.im:ℝ)| * mag (J^n*c) := by
    conv_lhs => rw [multiple p h.1,mag_mul]
    simp [mag]
  apply (pow_le_pow_iff_right₀ Ggt).mp
  calc
    _ = G^(500*n)*(G^(1000*(m-n)))^2 := by
      rw [pow_add,← pow_mul,show 1000*(m-n)*2=2000*(m-n) by ring]
    _ ≤ mag (J^n*c)*|(Z.im:ℝ)|^2 := by have := Gpos;gcongr;exact norm_nonneg _
    _ = mag Z*|(Z.im:ℝ)| := by rw [eq];ring
    _ ≤ _ := e.2.2

theorem limit_positions (h : Short n c) (hn : 1000000 ≤ n) (hm : 1000000 ≤ m)
    (e : Slim (if m < n then 180 else 220) m Z) :
    25*n ≤ 34*m ∧ 64*m ≤ 75*n ∧ (17:ℤ)^(m-n) ∣ Z.im := by
  rcases le_or_gt n m with t|t
  · rw [if_neg (not_lt.mpr t)] at e
    have q := restrict h e (on_left (of_short h (by omega)) h.1 e hn t)
    norm_num at q
    exact ⟨by omega,by omega,q.2⟩
  · rw [if_pos t] at e
    have v := on_right e (of_short h (by omega)) h.1 hm t.le
    have q := restrict h e (by unfold Parallel at v ⊢;rw [mul_comm,mul_comm _ Z.re]; exact v.symm)
    norm_num at q
    exact ⟨by omega,by omega,q.2⟩
end
end OMA.A274721.Tight

namespace OMA.A274721.Tight
noncomputable section
open OMA.S_oeis_a274721 BoxGap
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v f g p q : ℤ} {X Y Z V c : GaussianInt}
theorem Slim.both (e : Slim 180 m Z) (n : ℕ) : Slim (if m<n then 180 else 220) m Z := by
  split
  · exact e
  exact ⟨e.1,e.2.1,e.2.2.trans (pow_le_pow_right₀ Ggt.le (by omega))⟩

theorem from_one (p : 1000000 ≤ m) (q : m ≤ 77000000) (hz : Slim 180 m Z) :
    ∀ k : ℕ, 1<k → OMA.S_oeis_a274721.a k = A034939 k ∨
      OMA.S_oeis_a274721.a k = 5^k-A034939 k := by
  intro k hk
  by_contra bad
  have e : Exception k := ⟨hk,bad⟩
  have t := exception_large e
  obtain ⟨c,h⟩ := (criterion hk).mp e
  have u := (limit_positions h (by omega) p (hz.both k)).1
  omega
end
end OMA.A274721.Tight

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
theorem exp_gain {z : ℝ} (h : 0 ≤ z) : 1-z ≤ exp (-z-z^2/2) := by
  let f (x : ℝ) := (1-x)*exp (x+x^2/2)
  have hd (x : ℝ) : HasDerivAt f (-x^2*exp (x+x^2/2)) x := by
    unfold f
    convert! ((hasDerivAt_id' x).const_sub 1).mul
      (((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const 2)).exp) using 1
    simp only [Pi.add_apply,Pi.pow_apply]
    ring
  have a : Antitone f := antitone_of_deriv_nonpos
    (fun x => (hd x).differentiableAt) (fun x => by
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_pos _).le)
  rw [show -z-z^2/2= -(z+z^2/2) by ring,Real.exp_neg,← one_div,
    le_div_iff₀ (Real.exp_pos _)]
  exact (a h).trans_eq (by simp [f])

def extra (Q i : ℕ) : ℝ :=
  ∑ t ∈ Finset.range i, (((t:ℝ)+1)-90*Q)^4 / (4*90^4*(Q:ℝ)^4)

theorem extra_step (Q i : ℕ) :
    extra Q (i+1) = extra Q i + (((i:ℝ)+1)-90*Q)^4 / (4*90^4*(Q:ℝ)^4) :=
  Finset.sum_range_succ _ _

def pot (Q i : ℕ) := Curve.pot Q i + extra Q i

theorem pot_step (Q i : ℕ) :
    pot Q (i+1) = pot Q i + ((((i:ℝ)+1)-90*Q)^2 / (16200*(Q:ℝ)^2) +
      (((i:ℝ)+1)-90*Q)^4 / (4*90^4*(Q:ℝ)^4)) := by
  rw [pot,pot,Curve.pot_step,extra_step];ring

theorem pot_mono (Q : ℕ) : Monotone (pot Q) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [pot_step]
  exact le_add_of_nonneg_right (by positivity)

theorem gain_step {u : ℝ} (hq : 0 < Q) :
    u*(180*Q-u) ≤ (90*(Q:ℝ))^2 * exp (-2*((u-90*Q)^2/(16200*Q^2) +
      (u-90*Q)^4/(4*90^4*Q^4))) := by
  have h : (Q:ℝ) ≠ 0 := by positivity
  convert! mul_le_mul_of_nonneg_left
    (exp_gain (by positivity : 0 ≤ (u-90*Q)^2/(8100*Q^2))) (sq_nonneg (90*(Q:ℝ))) using 1
  · field_simp;ring
  · congr 2;ring
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
theorem ratio_step (hn : N+1 = 180*Q) (hi : i < N) :
    W N (i+1) * (↑(i+1)!:ℝ) ≤ W N i * i ! * (90*Q) * exp (pot Q i - pot Q (i+1)) := by
  have h : (N.choose (i+1):ℝ) * (i+1) = N.choose i * (↑(N-i):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N i
  have w := wp hi.le
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_assoc,mul_right_comm (W N i),
    mul_right_comm (W N i * (90*(Q:ℝ)))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  have hq : (↑(N-i):ℝ) + (i+1:ℝ) = 180*Q := by
    exact_mod_cast (show N-i+(i+1)=180*Q by omega)
  rw [mul_pow,mul_pow,mul_pow,ws,ws,sq ((i:ℝ)+1),← mul_assoc,h,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_nat_mul,pot_step,show (↑(N-i):ℝ) = 180*Q-(i+1) by linarith,mul_comm _ ((i:ℝ)+1)]
  rw [show (↑(2:ℕ):ℝ)*(pot Q i - (pot Q i + ((((i:ℝ)+1)-90*Q)^2 / (16200*(Q:ℝ)^2) + (((i:ℝ)+1)-90*Q)^4 / (4*90^4*(Q:ℝ)^4)))) =
    -2*(((((i:ℝ)+1)-90*Q)^2 / (16200*(Q:ℝ)^2) + (((i:ℝ)+1)-90*Q)^4 / (4*90^4*(Q:ℝ)^4))) by push_cast;ring]
  exact gain_step (by omega)

theorem ratio_span (hn : N+1 = 180*Q) (hv : v ≤ i) (hi : i ≤ N) :
    W N i * (i !:ℝ) ≤ W N v * v ! * (90*Q)^(i-v) * exp (pot Q v - pot Q i) := by
  induction i, hv using Nat.le_induction with
  | base => simp
  | succ i hv ih =>
    apply (ratio_step hn hi).trans
    rw [show i+1-v=i-v+1 by omega,pow_succ,
      show pot Q v - pot Q (i+1) = pot Q v - pot Q i + (pot Q i - pot Q (i+1)) by ring,
      Real.exp_add]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ih (by omega))
      (by positivity : 0 ≤ 90*(Q:ℝ))) (Real.exp_pos _).le).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem central (Q K j : ℕ) (hk : j < K) :
    extra Q (K+j) - extra Q (K-1-j) =
      (2*(j:ℝ)+1)*(((K:ℝ)-90*Q)^4+2*((K:ℝ)-90*Q)^2*j*((j:ℝ)+1)+j*((j:ℝ)+1)*(3*j*((j:ℝ)+1)-1)/15)/(4*90^4*(Q:ℝ)^4) := by
  induction j with
  | zero =>
    have e := extra_step Q (K-1)
    rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega)] at e
    simp only [Nat.add_zero,Nat.sub_zero]
    rw [e]
    push_cast
    ring
  | succ j ih =>
    have e := extra_step Q (K-1-(j+1))
    rw [show K-1-(j+1)+1=K-1-j by omega,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at e
    have h := ih (by omega)
    rw [e] at h
    rw [← Nat.add_assoc,extra_step]
    push_cast at h ⊢
    linear_combination h
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
def slope (w : ℝ) := (25^4+3750*w^2+w^4)/(2*90^4)
def intercept (w : ℝ) := (2500*w^3+4*w^5/5)/(2*90^4)

set_option maxHeartbeats 1400000 in
theorem fourth_bound {q k y z : ℝ} (hq : 0 < q) (hk : k ≤ 65*q)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hy' : y = 0 ∨ 1 ≤ y) :
    slope z*y-intercept z*q ≤ (2*y+1)*((k-90*q)^4+2*(k-90*q)^2*y*(y+1)+
      y*(y+1)*(3*y*(y+1)-1)/15)/(4*90^4*q^4) := by
  have hd : 25*q ≤ -(k-90*q) := by linarith
  have a := pow_le_pow_left₀ (by positivity) hd 2
  have b := pow_le_pow_left₀ (by positivity) hd 4
  rw [neg_sq] at a
  rw [Even.neg_pow (by decide : Even 4)] at b
  have h3 : 0 ≤ (y-z*q)^2*(y+2*z*q) := by positivity
  have h5 : 0 ≤ (y-z*q)^2*(y^3+2*y^2*z*q+3*y*(z*q)^2+4*(z*q)^3) := by positivity
  have h4 : y^4/5 ≤ y*(y+1)*(3*y*(y+1)-1)/15 := by
    rcases hy' with h|h
    · simp [h]
    · linarith only [mul_nonneg (sq_nonneg y) hy, sq_nonneg y, mul_le_mul_of_nonneg_left h hy]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2*y*((25*q)^4+2*(25*q)^2*y*y+y^4/5) := by
      unfold slope intercept
      linarith only [mul_nonneg (sq_nonneg q) h3,h5]
    _ ≤ _ := by gcongr <;> linarith
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
def rebate (Q j : ℕ) (w : ℝ) :=
  Curve.rebate Q j w + (slope w*j-intercept w*Q)

theorem pot_gain (hq : 0 < Q) (hk : K ≤ 65*Q) (hv : j ≤ K-1-v)
    (hv' : v < K) (hi : K ≤ i) (hj : j ≤ i-K) {z : ℝ} (hz : 0 ≤ z) :
    rebate Q j z ≤ pot Q i - pot Q v := by
  refine le_trans ?_ (sub_le_sub (pot_mono Q (show K+j ≤ i by omega))
    (pot_mono Q (show v ≤ K-1-j by omega)))
  unfold pot rebate
  rw [add_sub_add_comm, central _ _ _ (by omega),Curve.central _ _ _ (by omega)]
  apply add_le_add
  · exact Curve.central_bound (by positivity) (by exact_mod_cast hk) (by positivity) hz
  · exact fourth_bound (by positivity) (by exact_mod_cast hk) (by positivity) hz
      (by exact_mod_cast (show j=0 ∨ 1≤j by omega))

theorem pair_estimate (hn : N+1=180*Q) (hv : v < K) (hi : K ≤ i) (hi' : i ≤ N) (j : ℕ)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w) :
    W N i * ‖leftF K i j * rightF K j v‖ ≤
      W N v * (R Q ^ (i-K) * L (i-K) j * (R Q ^ (K-1-v) * L (K-1-v) j) *
        R Q * (2*j+1)) * exp (-rebate Q j w) := by
  let x := i-K
  let y := K-1-v
  have e : i-v=x+y+1 := by unfold x y;omega
  have h : K-v=y+1 := by unfold y;omega
  simp only [leftF,rightF,norm_mul,norm_div,norm_pow,Complex.norm_real,
    Complex.norm_natCast,Real.norm_eq_abs,absD,abs_of_nonneg (L_nonneg _ _)]
  rw [h]
  let z := L x j * L y j * ‖r‖^x * ‖r‖^(y+1) * (2*j+1) / (v !:ℝ)
  have hz : 0 ≤ z := by
    have := L_nonneg x j
    have := L_nonneg y j
    unfold z
    positivity
  have hg : exp (pot Q v - pot Q i) * z ≤ exp (-rebate Q j w) * z := by
    by_cases hx : j ≤ x
    · by_cases hy : j ≤ y
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hz
        linarith [pot_gain (show 0 < Q by omega) hk hy hv hi hx hw]
      · simp [z,L,Factorial.H,hy]
    · simp [z,L,Factorial.H,hx]
  calc
    _ = W N i * i ! * z := by unfold z x y;ring
    _ ≤ W N v * v ! * (90*Q)^(i-v) * exp (pot Q v - pot Q i) * z :=
      mul_le_mul_of_nonneg_right (ratio_span hn (by omega) hi') hz
    _ ≤ W N v * v ! * (90*Q)^(i-v) * (exp (-rebate Q j w) * z) := by
      rw [mul_assoc _ (exp _) z]
      exact mul_le_mul_of_nonneg_left hg (by have := wp (show v ≤ N by omega);positivity)
    _ = _ := by
      rw [e,pow_succ,pow_add]
      unfold z R
      rw [mul_pow,mul_pow]
      dsimp [x,y]
      field_simp
      ring
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
def bound (Q j : ℕ) (t : ℝ) :=
  exp (68/100*Q) * (exp (2*R Q + R Q*t/2) / t^(2*j) * R Q * (2*j+1))

theorem term_bound (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N) (hh : h < K)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w) (hv : v ≤ h) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    W N i * ‖leftF K i j * (rightF K j v * last N h v)‖ ≤ W N h * bound Q j t * exp (-rebate Q j w) := by
  have wv := wp (show v ≤ N by omega)
  have hr : 0 ≤ R Q := by unfold R;positivity
  rw [← mul_assoc,norm_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (pair_estimate hn (hv.trans_lt hh) hi hi' j hk hw)
    (norm_nonneg _)).trans
  rw [mul_right_comm _ (exp _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_right_comm,bound,← mul_assoc (W N h)]
  exact mul_le_mul (tail_estimate hn hv (by omega))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fall _ _ _ _ ht) hr)
      (by positivity)) (by have := L_nonneg (i-K) j;have := L_nonneg (K-1-v) j;positivity)
    (by have := wp (show h ≤ N by omega);positivity)

theorem total_bound (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hh : h ≤ N) (hj : j ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (↑(h+1:ℕ):ℝ) * bound Q j t ≤ exp ((204/100+3303/10000*t)*Q) / t^(2*j) := by
  have hp : (N:ℝ)+1=180*Q := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ N := by exact_mod_cast hh
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  have hr : 0 ≤ R Q := by unfold R;positivity
  have e := R_upper Q
  have h₀ := poly_exp hq (show (h:ℝ)+1 ≤ 400*Q by linarith)
  have h₁ := poly_exp hq (show R Q ≤ 400*Q by linarith)
  have h₂ := poly_exp hq (show 2*(j:ℝ)+1 ≤ 400*Q by linarith)
  unfold bound
  push_cast
  apply (mul_le_mul h₀ (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
    (by positivity)) (by positivity)) (by positivity) (by positivity)).trans
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q]

theorem rotate_bound (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w)
    (hh : h < K) (hj : j ≤ N) {t : ℝ} (ht : 0 < t) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤
      W N h * (exp ((204/100+3303/10000*t)*Q) / t^(2*j)) * exp (-rebate Q j w) := by
  have wh := wp (show h ≤ N by omega)
  rw [rowF,colF,if_pos hi]
  split
  · rw [tailF,Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wp hi').le).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.range (h+1))
      (g:=fun _ => W N h * bound Q j t * exp (-rebate Q j w)) fun v hv =>
       term_bound hn hi hi' hh hk hw (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) j ht).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_left_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (total_bound hq hn (by omega) hj ht) wh.le
  · rw [zero_mul,norm_zero,mul_zero];positivity
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
open OMA.A274721.Decay (local_fall)
def fast_bound (Q j : ℕ) (t : ℝ) :=
  exp (68/100*Q) * (exp (7/6*R Q + R Q*t/2) / t^(2*j) * R Q * (2*j+1))

theorem fast_term_bound (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N) (hh : h < K)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w) (hv : v ≤ h) (j : ℕ) (hj : 5*Q ≤ j) {t : ℝ} (ht : 0 < t) :
    W N i * ‖leftF K i j * (rightF K j v * last N h v)‖ ≤ W N h * fast_bound Q j t * exp (-rebate Q j w) := by
  have wv := wp (show v ≤ N by omega)
  have hr : 0 ≤ R Q := by unfold R;positivity
  rw [← mul_assoc,norm_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (pair_estimate hn (hv.trans_lt hh) hi hi' j hk hw)
    (norm_nonneg _)).trans
  rw [mul_right_comm _ (exp _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_right_comm,fast_bound,← mul_assoc (W N h)]
  exact mul_le_mul (tail_estimate hn hv (by omega))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (local_fall hj _ _ ht) hr)
      (by positivity)) (by have := L_nonneg (i-K) j;have := L_nonneg (K-1-v) j;positivity)
    (by have := wp (show h ≤ N by omega);positivity)

theorem fast_total_bound (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hh : h ≤ N) (hj : j ≤ N)
    {t : ℝ} (ht : 0 < t) :
    (↑(h+1:ℕ):ℝ) * fast_bound Q j t ≤ exp ((1481/1000+3303/10000*t)*Q) / t^(2*j) := by
  have hp : (N:ℝ)+1=180*Q := by exact_mod_cast hn
  have hh' : (h:ℝ) ≤ N := by exact_mod_cast hh
  have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
  have hr : 0 ≤ R Q := by unfold R;positivity
  have e := R_upper Q
  have h₀ := poly_exp hq (show (h:ℝ)+1 ≤ 400*Q by linarith)
  have h₁ := poly_exp hq (show R Q ≤ 400*Q by linarith)
  have h₂ := poly_exp hq (show 2*(j:ℝ)+1 ≤ 400*Q by linarith)
  unfold fast_bound
  push_cast
  apply (mul_le_mul h₀ (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
    (by positivity)) (by positivity)) (by positivity) (by positivity)).trans
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q]

theorem fast_rotate_bound (hj' : 5*Q ≤ j) (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hi : K ≤ i) (hi' : i ≤ N)
    (hk : K ≤ 65*Q) {w : ℝ} (hw : 0 ≤ w)
    (hh : h < K) (hj : j ≤ N) {t : ℝ} (ht : 0 < t) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤
      W N h * (exp ((1481/1000+3303/10000*t)*Q) / t^(2*j)) * exp (-rebate Q j w) := by
  have wh := wp (show h ≤ N by omega)
  rw [rowF,colF,if_pos hi]
  split
  · rw [tailF,Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wp hi').le).trans
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.range (h+1))
      (g:=fun _ => W N h * fast_bound Q j t * exp (-rebate Q j w)) fun v hv =>
       fast_term_bound hn hi hi' hh hk hw (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) j hj' ht).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_left_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (fast_total_bound hq hn (by omega) hj ht) wh.le
  · rw [zero_mul,norm_zero,mul_zero];positivity
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
def S : ℝ := 2^536*(137/100)
theorem spos : 0 < S := by unfold S;positivity

theorem scale_lower : (2:ℝ)^53645 ≤ S^100 := by
  unfold S
  rw [mul_pow,← pow_mul,show 53645=536*100+45 by decide,pow_add]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem scale_upper : Real.log S ≤ (53646/100)*Real.log 2 := by
  have h : S^100 ≤ (2:ℝ)^53646 := by
    unfold S
    rw [mul_pow,← pow_mul,show 53646=536*100+46 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have q := Real.log_le_log (pow_pos spos _) h
  rw [Real.log_pow,Real.log_pow] at q
  push_cast at q
  linarith

open Real (log)

theorem log_scale {g : ℕ} {t : ℝ} (_ht : 0 < t) (hg : (2:ℝ)^g ≤ t^40) :
    g * log 2 ≤ 40 * log t := by
  have h := Real.log_le_log (by positivity) hg
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  exact h

theorem log_rate {g u v : ℕ} {w t a : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w) (ht : 0 < t) (hg : (2:ℝ)^g ≤ t^40)
    (hu : a+3303/10000*t+2*w^3/24300+intercept w ≤ ((u:ℝ)/100-53646/100)*(6931/10000))
    (hv : ((v:ℝ)/100-g/20)*(6932/10000) ≤ (625+w^2)/8100+slope w) :
    a+3303/10000*t+2*w^3/24300+intercept w ≤ ((u:ℝ)/100-53646/100)*log 2 ∧
    v/100 * log 2 ≤ (625+w^2)/8100+slope w + 2*log t := by
  have h := log_scale ht hg
  have u0 : 0 ≤ (u:ℝ)/100-53646/100 := by
    unfold intercept at hu
    linarith [show 0 ≤ w^3 by positivity,show 0 ≤ w^5 by positivity]
  constructor
  · refine hu.trans (mul_le_mul_of_nonneg_left ?_ u0)
    linarith [Real.log_two_gt_d9]
  · have h' : ((v:ℝ)/100-g/20)*log 2 ≤ (625+w^2)/8100+slope w := by
      rcases le_total 0 ((v:ℝ)/100-g/20) with h₁|h₁
      · exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] :
          log 2 ≤ 6932/10000) h₁).trans hv
      · exact (mul_nonpos_of_nonpos_of_nonneg h₁ (by linarith [Real.log_two_gt_d9])).trans
          (by unfold slope;positivity)
    linarith
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
open Real (log)
theorem scaled (Q j u v g : ℕ) {w t a : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (ht : 0 < t)
    (hg : (2:ℝ)^g ≤ t^40)
    (hu : a+3303/10000*t+2*w^3/24300+intercept w ≤ ((u:ℝ)/100-53646/100)*(6931/10000))
    (hv : ((v:ℝ)/100-g/20)*(6932/10000) ≤ (625+w^2)/8100+slope w) :
    exp ((a+3303/10000*t)*Q) / t^(2*j) * exp (-rebate Q j w) ≤
      2^(piece Q j u v) / S^Q := by
  obtain ⟨h₁,h₂⟩ := log_rate ha hw ht hg hu hv
  have h₃ : (u:ℝ)*Q ≤ 100*(piece Q j u v:ℝ) + v*j := by exact_mod_cast piece_bound Q j u v
  have hs := spos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_exp,Real.log_exp,rebate,Curve.rebate]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right scale_upper (Nat.cast_nonneg (α:=ℝ) Q),mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) Q),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ log 2 by linarith [Real.log_two_gt_d9])]
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
def charge (Q j : ℕ) :=
  (if j < 12*Q then (if j < 4*Q then (if j < 2*Q then (if j < 1*Q then piece Q j 54080 321 else
    piece Q j 54371 646) else
    (if j < 3*Q then piece Q j 54652 791 else
    piece Q j 54947 891)) else
    (if j < 7*Q then (if j < 5*Q then piece Q j 55247 967 else
    piece Q j 55554 1042) else
    (if j < 9*Q then piece Q j 56182 1133 else
    piece Q j 56877 1209))) else
    (if j < 25*Q then (if j < 18*Q then (if j < 15*Q then piece Q j 57780 1285 else
    piece Q j 58707 1347) else
    (if j < 21*Q then piece Q j 59593 1396 else
    piece Q j 60672 1447)) else
    (if j < 33*Q then (if j < 29*Q then piece Q j 61935 1498 else
    piece Q j 63207 1542) else
    (if j < 37*Q then piece Q j 64616 1585 else
    (if j < 40*Q then piece Q j 65994 1622 else
    piece Q j 66670 1639)))))

theorem charge_zero (h : 41*Q ≤ j) : charge Q j = 0 := by
  rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_neg (by omega : ¬ j < 25*Q),
        if_neg (by omega : ¬ j < 33*Q),
        if_neg (by omega : ¬ j < 37*Q),
        if_neg (by omega : ¬ j < 40*Q)]
  unfold piece;omega
theorem tier0 :
    exp ((204/100+3303/10000*(2929/1000))*Q) / (2929/1000:ℝ)^(2*j) *
      exp (-rebate Q j 0) ≤ 2^(piece Q j 54080 321) / S^Q :=
  scaled Q j 54080 321 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier1 :
    exp ((204/100+3303/10000*(9032/1000))*Q) / (9032/1000:ℝ)^(2*j) *
      exp (-rebate Q j 1) ≤ 2^(piece Q j 54371 646) / S^Q :=
  scaled Q j 54371 646 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier2 :
    exp ((204/100+3303/10000*(14929/1000))*Q) / (14929/1000:ℝ)^(2*j) *
      exp (-rebate Q j 2) ≤ 2^(piece Q j 54652 791) / S^Q :=
  scaled Q j 54652 791 156 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier3 :
    exp ((204/100+3303/10000*(21113/1000))*Q) / (21113/1000:ℝ)^(2*j) *
      exp (-rebate Q j 3) ≤ 2^(piece Q j 54947 891) / S^Q :=
  scaled Q j 54947 891 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier4 :
    exp ((204/100+3303/10000*(27380/1000))*Q) / (27380/1000:ℝ)^(2*j) *
      exp (-rebate Q j 5) ≤ 2^(piece Q j 55247 967) / S^Q :=
  scaled Q j 55247 967 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier5 :
    exp ((1481/1000+3303/10000*(35507/1000))*Q) / (35507/1000:ℝ)^(2*j) *
      exp (-rebate Q j 5) ≤ 2^(piece Q j 55554 1042) / S^Q :=
  scaled Q j 55554 1042 206 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier6 :
    exp ((1481/1000+3303/10000*(48503/1000))*Q) / (48503/1000:ℝ)^(2*j) *
      exp (-rebate Q j 9) ≤ 2^(piece Q j 56182 1133) / S^Q :=
  scaled Q j 56182 1133 224 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier7 :
    exp ((1481/1000+3303/10000*(62901/1000))*Q) / (62901/1000:ℝ)^(2*j) *
      exp (-rebate Q j 11) ≤ 2^(piece Q j 56877 1209) / S^Q :=
  scaled Q j 56877 1209 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier8 :
    exp ((1481/1000+3303/10000*(81572/1000))*Q) / (81572/1000:ℝ)^(2*j) *
      exp (-rebate Q j 13) ≤ 2^(piece Q j 57780 1285) / S^Q :=
  scaled Q j 57780 1285 254 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier9 :
    exp ((1481/1000+3303/10000*(100427/1000))*Q) / (100427/1000:ℝ)^(2*j) *
      exp (-rebate Q j 16) ≤ 2^(piece Q j 58707 1347) / S^Q :=
  scaled Q j 58707 1347 266 (by norm_num) (by norm_num) (by norm_num) (by rw [show 266=200+66 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier10 :
    exp ((1481/1000+3303/10000*(117377/1000))*Q) / (117377/1000:ℝ)^(2*j) *
      exp (-rebate Q j 21) ≤ 2^(piece Q j 59593 1396) / S^Q :=
  scaled Q j 59593 1396 275 (by norm_num) (by norm_num) (by norm_num) (by rw [show 275=200+75 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier11 :
    exp ((1481/1000+3303/10000*(139585/1000))*Q) / (139585/1000:ℝ)^(2*j) *
      exp (-rebate Q j 22) ≤ 2^(piece Q j 60672 1447) / S^Q :=
  scaled Q j 60672 1447 285 (by norm_num) (by norm_num) (by norm_num) (by rw [show 285=200+85 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier12 :
    exp ((1481/1000+3303/10000*(163144/1000))*Q) / (163144/1000:ℝ)^(2*j) *
      exp (-rebate Q j 27) ≤ 2^(piece Q j 61935 1498) / S^Q :=
  scaled Q j 61935 1498 294 (by norm_num) (by norm_num) (by norm_num) (by rw [show 294=200+94 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier13 :
    exp ((1481/1000+3303/10000*(187403/1000))*Q) / (187403/1000:ℝ)^(2*j) *
      exp (-rebate Q j 30) ≤ 2^(piece Q j 63207 1542) / S^Q :=
  scaled Q j 63207 1542 302 (by norm_num) (by norm_num) (by norm_num) (by rw [show 302=200+102 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier14 :
    exp ((1481/1000+3303/10000*(211572/1000))*Q) / (211572/1000:ℝ)^(2*j) *
      exp (-rebate Q j 35) ≤ 2^(piece Q j 64616 1585) / S^Q :=
  scaled Q j 64616 1585 309 (by norm_num) (by norm_num) (by norm_num) (by rw [show 309=200+109 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier15 :
    exp ((1481/1000+3303/10000*(234754/1000))*Q) / (234754/1000:ℝ)^(2*j) *
      exp (-rebate Q j 39) ≤ 2^(piece Q j 65994 1622) / S^Q :=
  scaled Q j 65994 1622 315 (by norm_num) (by norm_num) (by norm_num) (by rw [show 315=200+115 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

theorem tier16 :
    exp ((1481/1000+3303/10000*(247280/1000))*Q) / (247280/1000:ℝ)^(2*j) *
      exp (-rebate Q j 40) ≤ 2^(piece Q j 66670 1639) / S^Q :=
  scaled Q j 66670 1639 318 (by norm_num) (by norm_num) (by norm_num) (by rw [show 318=200+118 by decide, pow_add];norm_num)
    (by norm_num [intercept]) (by norm_num [slope])

end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
set_option maxHeartbeats 4000000 in
theorem charged (hq : 400000 ≤ Q) (hn : N+1=180*Q) (hk : K ≤ 65*Q)
    (hi : K ≤ i) (hi' : i ≤ N) (hh : h < K) (hj : j ≤ N) :
    W N i * ‖rowF K i j * colF N K j h‖ ≤ W N h * (2^(charge Q j) / S^Q) := by
  unfold charge
  split_ifs
  · apply (rotate_bound hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 0)
      hh hj (by norm_num : (0:ℝ) < 2929/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier0 (wp (show h ≤ N by omega)).le
  · apply (rotate_bound hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 1)
      hh hj (by norm_num : (0:ℝ) < 9032/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier1 (wp (show h ≤ N by omega)).le
  · apply (rotate_bound hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 2)
      hh hj (by norm_num : (0:ℝ) < 14929/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier2 (wp (show h ≤ N by omega)).le
  · apply (rotate_bound hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 3)
      hh hj (by norm_num : (0:ℝ) < 21113/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier3 (wp (show h ≤ N by omega)).le
  · apply (rotate_bound hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 5)
      hh hj (by norm_num : (0:ℝ) < 27380/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier4 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 5)
      hh hj (by norm_num : (0:ℝ) < 35507/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier5 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 9)
      hh hj (by norm_num : (0:ℝ) < 48503/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier6 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 11)
      hh hj (by norm_num : (0:ℝ) < 62901/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier7 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 13)
      hh hj (by norm_num : (0:ℝ) < 81572/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier8 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 16)
      hh hj (by norm_num : (0:ℝ) < 100427/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier9 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 21)
      hh hj (by norm_num : (0:ℝ) < 117377/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier10 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 22)
      hh hj (by norm_num : (0:ℝ) < 139585/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier11 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 27)
      hh hj (by norm_num : (0:ℝ) < 163144/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier12 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 30)
      hh hj (by norm_num : (0:ℝ) < 187403/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier13 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 35)
      hh hj (by norm_num : (0:ℝ) < 211572/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier14 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 39)
      hh hj (by norm_num : (0:ℝ) < 234754/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier15 (wp (show h ≤ N by omega)).le
  · apply (fast_rotate_bound (by omega) hq hn hi hi' hk (by norm_num : (0:ℝ) ≤ 40)
      hh hj (by norm_num : (0:ℝ) < 247280/1000)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left tier16 (wp (show h ≤ N by omega)).le
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial
open scoped Nat
variable {N K x y j i h v d Q : ℕ}
open OMA.A274721.Rotation
open OMA.A274721.Factorial (L L_nonneg norms a b c r last leftF rightF rowF colF tailF absD)
open OMA.A274721.Wide (R R_upper fall poly_exp)
open Real (exp)
open OMA.A274721.Curve (tail_estimate piece piece_bound)
theorem segment {a b r u v : ℕ} (hab : a+r=b)
    (h : ∀ j, a ≤ j → j < b → 100 * charge Q j + v*j ≤ u+99) :
    200 * (∑ j ∈ Finset.range b, charge Q j) + v*(a+b)*r ≤
      200 * (∑ j ∈ Finset.range a, charge Q j) + (2*u+198+v)*r := by
  have g := Finset.sum_le_sum (s:=Finset.range r)
    (f:=fun i => 100 * charge Q (a+i) + v*(a+i)) (g:=fun _ => u+99)
    (fun i hi => h (a+i) (by omega) (by have := Finset.mem_range.mp hi;omega))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_range,
    smul_eq_mul,smul_eq_mul] at g
  have l : (∑ i ∈ Finset.range r, i)*2 + r = r*r := by
    rw [Finset.sum_range_id_mul_two]
    by_cases hr : r = 0
    · simp [hr]
    have z := Nat.sub_add_cancel (show 1 ≤ r by omega)
    nlinarith [congrArg (fun x => r*x) z]
  rw [← hab,Finset.sum_range_add]
  nlinarith only [g,congrArg (fun x => v*x) l]

set_option maxHeartbeats 4000000 in
theorem charge_sum (hq : 400000 ≤ Q) :
    (∑ j ∈ Finset.range (41*Q), charge Q j) ≤ 12209*(Q*Q) := by
  have h0 := segment (Q:=Q) (a:=0*Q) (r:=1*Q) (b:=1*Q) (u:=54080*Q) (v:=321)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_pos (by omega : j < 4*Q),
        if_pos (by omega : j < 2*Q),
        if_pos (by omega : j < 1*Q)]
      unfold piece;omega)
  have h1 := segment (Q:=Q) (a:=1*Q) (r:=1*Q) (b:=2*Q) (u:=54371*Q) (v:=646)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_pos (by omega : j < 4*Q),
        if_pos (by omega : j < 2*Q),
        if_neg (by omega : ¬ j < 1*Q)]
      unfold piece;omega)
  have h2 := segment (Q:=Q) (a:=2*Q) (r:=1*Q) (b:=3*Q) (u:=54652*Q) (v:=791)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_pos (by omega : j < 4*Q),
        if_neg (by omega : ¬ j < 2*Q),
        if_pos (by omega : j < 3*Q)]
      unfold piece;omega)
  have h3 := segment (Q:=Q) (a:=3*Q) (r:=1*Q) (b:=4*Q) (u:=54947*Q) (v:=891)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_pos (by omega : j < 4*Q),
        if_neg (by omega : ¬ j < 2*Q),
        if_neg (by omega : ¬ j < 3*Q)]
      unfold piece;omega)
  have h4 := segment (Q:=Q) (a:=4*Q) (r:=1*Q) (b:=5*Q) (u:=55247*Q) (v:=967)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_neg (by omega : ¬ j < 4*Q),
        if_pos (by omega : j < 7*Q),
        if_pos (by omega : j < 5*Q)]
      unfold piece;omega)
  have h5 := segment (Q:=Q) (a:=5*Q) (r:=2*Q) (b:=7*Q) (u:=55554*Q) (v:=1042)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_neg (by omega : ¬ j < 4*Q),
        if_pos (by omega : j < 7*Q),
        if_neg (by omega : ¬ j < 5*Q)]
      unfold piece;omega)
  have h6 := segment (Q:=Q) (a:=7*Q) (r:=2*Q) (b:=9*Q) (u:=56182*Q) (v:=1133)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_neg (by omega : ¬ j < 4*Q),
        if_neg (by omega : ¬ j < 7*Q),
        if_pos (by omega : j < 9*Q)]
      unfold piece;omega)
  have h7 := segment (Q:=Q) (a:=9*Q) (r:=3*Q) (b:=12*Q) (u:=56877*Q) (v:=1209)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_pos (by omega : j < 12*Q),
        if_neg (by omega : ¬ j < 4*Q),
        if_neg (by omega : ¬ j < 7*Q),
        if_neg (by omega : ¬ j < 9*Q)]
      unfold piece;omega)
  have h8 := segment (Q:=Q) (a:=12*Q) (r:=3*Q) (b:=15*Q) (u:=57780*Q) (v:=1285)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_pos (by omega : j < 25*Q),
        if_pos (by omega : j < 18*Q),
        if_pos (by omega : j < 15*Q)]
      unfold piece;omega)
  have h9 := segment (Q:=Q) (a:=15*Q) (r:=3*Q) (b:=18*Q) (u:=58707*Q) (v:=1347)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_pos (by omega : j < 25*Q),
        if_pos (by omega : j < 18*Q),
        if_neg (by omega : ¬ j < 15*Q)]
      unfold piece;omega)
  have h10 := segment (Q:=Q) (a:=18*Q) (r:=3*Q) (b:=21*Q) (u:=59593*Q) (v:=1396)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_pos (by omega : j < 25*Q),
        if_neg (by omega : ¬ j < 18*Q),
        if_pos (by omega : j < 21*Q)]
      unfold piece;omega)
  have h11 := segment (Q:=Q) (a:=21*Q) (r:=4*Q) (b:=25*Q) (u:=60672*Q) (v:=1447)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_pos (by omega : j < 25*Q),
        if_neg (by omega : ¬ j < 18*Q),
        if_neg (by omega : ¬ j < 21*Q)]
      unfold piece;omega)
  have h12 := segment (Q:=Q) (a:=25*Q) (r:=4*Q) (b:=29*Q) (u:=61935*Q) (v:=1498)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_neg (by omega : ¬ j < 25*Q),
        if_pos (by omega : j < 33*Q),
        if_pos (by omega : j < 29*Q)]
      unfold piece;omega)
  have h13 := segment (Q:=Q) (a:=29*Q) (r:=4*Q) (b:=33*Q) (u:=63207*Q) (v:=1542)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_neg (by omega : ¬ j < 25*Q),
        if_pos (by omega : j < 33*Q),
        if_neg (by omega : ¬ j < 29*Q)]
      unfold piece;omega)
  have h14 := segment (Q:=Q) (a:=33*Q) (r:=4*Q) (b:=37*Q) (u:=64616*Q) (v:=1585)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_neg (by omega : ¬ j < 25*Q),
        if_neg (by omega : ¬ j < 33*Q),
        if_pos (by omega : j < 37*Q)]
      unfold piece;omega)
  have h15 := segment (Q:=Q) (a:=37*Q) (r:=3*Q) (b:=40*Q) (u:=65994*Q) (v:=1622)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_neg (by omega : ¬ j < 25*Q),
        if_neg (by omega : ¬ j < 33*Q),
        if_neg (by omega : ¬ j < 37*Q),
        if_pos (by omega : j < 40*Q)]
      unfold piece;omega)
  have h16 := segment (Q:=Q) (a:=40*Q) (r:=1*Q) (b:=41*Q) (u:=45510*Q) (v:=1110)
    (by omega) (by
      intro j hj hj'
      rw [charge,if_neg (by omega : ¬ j < 12*Q),
        if_neg (by omega : ¬ j < 25*Q),
        if_neg (by omega : ¬ j < 33*Q),
        if_neg (by omega : ¬ j < 37*Q),
        if_neg (by omega : ¬ j < 40*Q)]
      unfold piece;omega)
  simp only [zero_mul,Finset.range_zero,Finset.sum_empty] at h0
  nlinarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,Nat.mul_le_mul_right Q hq]
end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
variable {N K n Q d i h e : ℕ}

theorem charge_total (hq : 400000 ≤ Q) {g : Pair N K} {E : Col K → ℕ}
    {err : Col K → ℂ} {s : Pick K N} (hne : (first g E err s).det ≠ 0) :
    ∑ h ∈ good s, charge Q (pickVal s h) ≤ 12209*(Q*Q) := by
  let u := (good s).image (pickVal s)
  have e : ∑ h ∈ good s, charge Q (pickVal s h) = ∑ i ∈ u, charge Q i :=
    (Finset.sum_image (f:=charge Q) (unique_j hne)).symm
  rw [e,← Finset.sum_filter_of_ne (p:=fun i => i < 41*Q) (by
    intro i _ h
    by_contra! he
    apply h
    exact charge_zero (by omega))]
  apply le_trans _ (charge_sum hq)
  exact Finset.sum_le_sum_of_subset (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)

def weight (Q : ℕ) (D : ℝ) (s : Pick K N) : Col K → ℝ :=
  Sum.elim (fun _ => 1) (fun h => D * if h ∈ good s then 2^(charge Q (pickVal s h)) else 1)

theorem weight_pos {D : ℝ} (hD : 0 < D) (Q : ℕ) (s : Pick K N) (j : Col K) :
    0 < weight Q D s j := by
  cases j <;> simp only [weight,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · split <;> positivity

theorem weight_total (hq : 400000 ≤ Q) {D : ℝ} (hD : 0 < D) {g : Pair N K}
    {E : Col K → ℕ} {err : Col K → ℂ} {s : Pick K N} (hne : (first g E err s).det ≠ 0) :
    ∏ j, weight Q D s j ≤ D^K * 2^(12209*(Q*Q)) := by
  rw [Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (by norm_num) (charge_total hq hne)
theorem coefficient {E : Col K → ℕ} {err : Col K → ℂ} (g : Pair N K)
    (hp : 2*K ≤ N) (hfac : g = factors hp)
    {D : ℝ} (hD : 0 < D) (hD' : 1 / S^Q ≤ D)
    (hq : 400000 ≤ Q) (hn : N+1 = 180*Q) (hk : K+130=65*Q) (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (t : Take K N) (hne : (second g E err s t).det ≠ 0) (r j : Col K) :
    W N (E r) * ‖second g E err s t r j‖ ≤ Z N * W N (idx j) * weight Q D s j := by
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
      have hg : h ∈ good s := by simp [good,hs]
      have ht := (unique_i hne).1 _ hg
      simp only [pickVal,hs,Option.elim_some]
      rw [mul_assoc,norm_mul,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (p_bound (hE r) (by omega)) (norm_nonneg _)).trans ?_
      rw [mul_assoc, mul_assoc (Z N)]
      apply mul_le_mul_of_nonneg_left _ z.le
      have hbound : W N (t h).val * ‖g.U (t h) i * g.V i h.val‖ ≤
          W N h.val * (2^(charge Q i.val) / S^Q) := by
        rw [hfac]
        exact charged hq hn (by omega) ht (by omega) h.isLt (by omega)
      apply hbound.trans
      apply mul_le_mul_of_nonneg_left _ wh.le
      rw [mul_comm D,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hD' (by positivity)

end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Wide (Rows E wprod)

theorem inner {Y : Col K → ℕ} {err : Col K → ℂ} (g : Pair N K)
    (hp : 2*K ≤ N) (hfac : g = factors hp)
    {D : ℝ} (hD : 0 < D) (hD' : 1 / S^Q ≤ D)
    (hq : 400000 ≤ Q) (hn : N+1 = 180*Q) (hk : K+130=65*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g Y err s).det ≠ 0) (t : Take K N) :
    ‖(second g Y err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+260) / 2^(1711*(Q*Q)) * (D^K * 2^(12209*(Q*Q)))) := by
  have zp' := zp N
  by_cases hne : (second g Y err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g Y err s t) (fun r => Z N / W N (Y r))
    (fun j => W N (idx j) * weight Q D s j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hp hfac hD hD' hq hn hk hE herr s t hne r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hq hD h1)
    (Finset.prod_nonneg fun j _ => (weight_pos hD Q s j).le) (by positivity)) (by positivity))
  have b := wprod hn (by omega) hk f
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [he]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ Z N^(2*K))).trans_eq
    (by simp only [Function.comp_apply];ring)

def cost (N K Q : ℕ) (D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*(N+1-K)+130*N) / 2^(1711*(Q*Q)) * (D^K * 2^(12209*(Q*Q)))))

theorem det_bound {Y : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hD' : 1 / S^Q ≤ D)
    (hq : 400000 ≤ Q) (hn : N+1 = 180*Q) (hk : K+130=65*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 Y (fun r => A₀^Y r + err r)).det‖ ≤ cost N K Q D := by
  let g := factors (show 2*K ≤ N by omega)
  have h (s : Pick K N) : ‖(first g Y err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+260) / 2^(1711*(Q*Q)) * (D^K * 2^(12209*(Q*Q))))) := by
    have := zp N
    by_cases h1 : (first g Y err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g (by omega) rfl hD hD' hq hn hk f he hE herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+260) = (2:ℝ)^(K*(N+1-K)+130*N)*2^(K*(K-1)) := by
    rw [show 2*K+260 = 2*(K+130) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    have a : K*(N+1-K)+K*(K-1) = K*N := by
      rw [← Nat.mul_add]
      by_cases b : K=0
      · simp [b]
      rw [show N+1-K+(K-1)=N by omega]
    rw [Nat.add_right_comm _ (130*N),a]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
variable {N K n Q d i h e : ℕ}

def B : ℝ := 1036640/1000000
theorem bpos : 0 < B := by unfold B; positivity

theorem base_S (hq : 400000 ≤ Q) :
    (22:ℝ)*S^Q ≤ (4123/1000)^(256*Q)*B^(256*Q) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=Q) (by omega))
  have := spos
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by have := epos; positivity)
  unfold ε B S
  rw [show 536=134*4 by decide,pow_mul (2:ℝ)]
  norm_num

open OMA.A274721.Near (norm_short diff_pow norm_w)

theorem small_error {c : GaussianInt} (sc : (J^(256*Q)*c).im = -1)
    (hr : 400000 ≤ Q) {j : ℕ} (hj : j < 12) :
    ‖twist (256*Q) c ^ j - 1‖ ≤ B^(256*Q) / (S^Q * mag c) := by
  have := spos
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(256*Q) by positivity)
  refine le_trans ?_ (base_S hr)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (256*Q))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(256*Q) * ‖twist (256*Q) c ^ j - 1‖) * (S^Q * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ S^Q * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (256*Q) c - 1‖ * (‖ι J‖^(256*Q) * ‖ι c‖))) * S^Q := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Wide (Rows grid E group bounds osc e_bound pay)

theorem upper_grid {c : GaussianInt} (sc : (J^(256*Q)*c).im = -1)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q)
    (f : Col K ↪ Rows Q) (hc : mag c ≤ B^(256*Q)) :
    ‖((grid (256*Q) Q K c).submatrix f id).det‖ ≤
      cost N K Q (B^(256*Q) / (S^Q * mag c)) := by
  let Y := E ∘ f
  let err (r : Col K) := A₀^Y r * (twist (256*Q) c ^ group (f r).1 - 1)
  have er (r : Col K) : ‖err r‖ ≤ B^(256*Q) / (S^Q * mag c) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact small_error sc hq (bounds (f r).1).1
  have eq : (grid (256*Q) Q K c).submatrix f id = m0 Y (fun r => A₀^Y r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,Wide.grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,Wide.osc,err,Y,
        Function.comp_apply]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have bp := bpos
  refine det_bound (by positivity) ?_ hq hn hk f rfl
    (fun i => e_bound hn (f i)) er
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

def raw (N K Q : ℕ) :=
  (17:ℝ)^(pay Q) * (B^(256*Q))^(394*Q-K) *
    cost N K Q (1/S^Q)

theorem compare {c : GaussianInt} (sc : (J^(256*Q)*c).im = -1)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q) (hc : mag c ≤ B^(256*Q)) :
    2^(9*(Q*Q)) ≤ raw N K Q := by
  obtain ⟨f,hf⟩ := Arc.lower_extra sc hq hk rfl
  have h := upper_grid sc hq hk hn f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have hb := bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  unfold raw cost
  rw [show 394*Q-K = (394*Q-2*K)+K by omega,pow_add (mag c),pow_add (B^(256*Q)),
    div_pow,div_pow,mul_pow (S^Q),one_pow]
  field_simp
  gcongr

end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Wide (pay anchor poly_cost exp_grid)

open OMA.A274721.Tilt (power_comparison)
theorem shift_cost (hk : K+130=65*Q) :
    (B^(256*Q))^(394*Q-K) ≤ 2^(4376*(Q*Q)+1730*Q) := by
  have b : B^256 ≤ 10018 := by unfold B;norm_num
  have bp := bpos
  rw [pow_mul B,← pow_mul (B^256),show 394*Q-K = 329*Q+130 by omega]
  refine le_trans (pow_le_pow_left₀ (by positivity) b _) ?_
  apply power_comparison (a:=10) (b:=133) (by norm_num) (by decide)
    (by exact_mod_cast (show (10018:ℕ)^10 ≤ 2^133 by decide +kernel))
  nlinarith

theorem margin (hq : 400000 ≤ Q) (hk : K+130=65*Q) :
    (2:ℝ)^(36588*(Q*Q)+33730*Q) < 2^(9*(Q*Q))*(2^(1711*(Q*Q))*(S^Q)^K) := by
  have sp := spos
  apply lt_of_pow_lt_pow_left₀ 100 (by positivity)
  rw [mul_pow,mul_pow _ ((S^Q)^K),← pow_mul S, pow_right_comm S (Q*K)]
  have h := pow_le_pow_left₀ (by positivity) scale_lower (Q*K)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))
  simp only [← pow_mul,← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  nlinarith [congrArg (fun i => i*Q) hk,Nat.mul_le_mul_right Q hq]

set_option maxHeartbeats 800000 in
theorem raw_lt (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q) :
    raw N K Q < 2^(9*(Q*Q)) := by
  let p := Q*Q
  have sp := spos
  have hb := bpos
  calc
    _ = ((17:ℝ)^(pay Q) * (B^(256*Q))^(394*Q-K) *
          ((N+2:ℝ)^(K+K) * (2*K).factorial) * 2^(K*(N+1-K)+130*N) *
          2^(12209*(Q*Q))) /
          (2^(1711*p)*(S^Q)^K) := by
      unfold raw cost p
      rw [div_pow,one_pow]
      ring
    _ < 2^(9*(Q*Q)) := by
      rw [div_lt_iff₀ (by positivity)]
      have a := mul_le_mul (anchor hq) (shift_cost hk) (by positivity) (by positivity)
      have b := mul_le_mul a (poly_cost hq hk hn) (by positivity) (by positivity)
      have c := mul_le_mul b (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (exp_grid hk hn))
        (by positivity) (by positivity)
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right c (by positivity)) ?_
      simp only [← pow_add]
      exact lt_of_eq_of_lt (by congr 1; ring) (margin hq hk)

theorem exponential {c : GaussianInt} (sc : (J^(256*Q)*c).im = -1)
    (hq : 400000 ≤ Q) : B^(256*Q) < mag c := by
  have hk : 65*Q-130+130=65*Q := by omega
  have hn : 180*Q-1+1=180*Q := by omega
  by_contra! hc
  exact (raw_lt hq hk hn).not_ge (compare sc hq hk hn hc)

end
end OMA.A274721.Fourth

namespace OMA.A274721.Fourth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
variable {N K n Q d i h e : ℕ}

def G : ℝ := 1036630/1000000

theorem absorb (hr : 400000 ≤ Q) (hn : n ≤ 256*Q+255) :
    (5:ℝ)^255 * G^n ≤ B^(256*Q) := by
  have h : (5:ℝ)^255 * G^255 ≤ (ε^2)^Q := by
    rw [← pow_mul,← mul_pow]
    refine le_trans ?_ (exp_bound (a:=3*255) (by omega))
    rw [pow_mul (2:ℝ) 3]
    exact pow_le_pow_left₀ (by unfold G; positivity) (by unfold G; norm_num) _
  have v : ε^2 * G^256 ≤ B^256 := by
    unfold G ε B
    norm_num
  have g : 1 ≤ G := by unfold G; norm_num
  have gp := zero_lt_one.trans_le g
  calc
    _ ≤ (5:ℝ)^255 * G^(256*Q+255) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g hn) (by positivity)
    _ = (5^255 * G^255) * (G^256)^Q := by rw [pow_add,pow_mul]; ring
    _ ≤ (ε^2 * G^256)^Q := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [pow_mul B]
      exact pow_le_pow_left₀ (by have := epos; positivity) v _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (1036630/1000000:ℝ)^n < mag c := by
  let Q := n/256
  have hr : 400000 ≤ Q := by unfold Q; omega
  have hb : n ≤ 256*Q+255 := by unfold Q; omega
  have he : 256*Q+(n-256*Q) = n := by unfold Q; omega
  have sc' : (J^(256*Q)*(J^(n-256*Q)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hr hb).trans_lt (exponential sc' hr)
  rw [mag_mul,show mag (J^(n-256*Q)) = mag J ^ (n-256*Q) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-256*Q) ≤ 5^255 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra! h
  exact a.not_ge (mul_le_mul j h hm (by positivity))

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (1036630/1000000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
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
    (427413/100000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 427413/100000
  let b : ℝ := 17 * (1036630/1000000)^2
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
  (427413/100000:ℝ)^n < x ∧ x < limit5 n ∧ 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1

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

theorem small_limit (hn : 1 < n) (h : (limit5 n : ℝ) ≤ (427413/100000:ℝ)^n) :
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
end OMA.A274721.Fourth

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem unit_sq (h : a ≠ 0) : 1 ≤ a^2 := by
  have t := sq_pos_of_ne_zero h
  omega

theorem excludes (e : IsCoprime a b) (f : (17:ℤ) ∣ a^2+b^2) :
    ¬(17:ℤ) ∣ b := by
  intro h
  have prime : Prime (17:ℤ) := by norm_num
  have hb := dvd_pow h (by decide : (2:ℕ)≠0)
  have ha := prime.dvd_of_dvd_pow ((dvd_add_left hb).mp f)
  exact prime.not_isUnit (e.isUnit_of_dvd' ha h)

theorem factor_bound (e : IsCoprime a b) (d0 : ¬(17:ℤ) ∣ d)
    (hn : 0 < k) (u : 1 ≤ a^2+b^2) (p : q ≠ 0) (hd : 0 ≤ d) (hd' : d ≤ 8)
    (h : (17:ℤ)^m ∣ q^2*(a^2+b^2)^k*(a^2+b^2+d*b^2)) :
    (17:ℤ)^m ≤ 9*q^2*(a^2+b^2)^k := by
  have prime : Prime (17:ℤ) := by norm_num
  by_cases r : (17:ℤ) ∣ a^2+b^2
  · have t : ¬(17:ℤ) ∣ a^2+b^2+d*b^2 := by
      intro i
      have g := prime.dvd_or_dvd ((dvd_add_right r).mp i)
      exact excludes e r (prime.dvd_of_dvd_pow (g.resolve_left d0))
    have f := (prime.coprime_iff_not_dvd.mpr t).pow_left.dvd_of_dvd_mul_right h
    exact (Int.le_of_dvd (by positivity) f).trans (by gcongr;linarith [sq_nonneg q])
  · rw [mul_right_comm] at h
    have f := (prime.coprime_iff_not_dvd.mpr r).pow.dvd_of_dvd_mul_right h
    refine (Int.le_of_dvd (by positivity) f).trans ?_
    rw [mul_comm 9,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ u hn.ne') (by norm_num : (0:ℤ)≤9))
    nlinarith [mul_le_mul_of_nonneg_right hd' (sq_nonneg b),sq_nonneg a]
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem final_size (p : q ≠ 0) (h : 1 ≤ u)
    (e : (17:ℤ)^m ≤ 9*q^2*u^k)
    (f : q^4*u^j ≤ 10368*(y^2+v^2)*v^2)
    (t : 3*k ≤ 2*j) :
    (17:ℤ)^(3*m) ≤ (1000000*(y^2+v^2)*v^2)^2 := by
  have hq : 1 ≤ q^2 := by have := sq_pos_of_ne_zero p;omega
  calc
    _ = ((17:ℤ)^m)^3 := by rw [mul_comm 3,pow_mul]
    _ ≤ (9*q^2*u^k)^3 := pow_le_pow_left₀ (by positivity) e _
    _ = 729*q^6*u^(3*k) := by rw [mul_comm 3 k,pow_mul];ring
    _ ≤ 729*q^6*u^(2*j) := by gcongr
    _ ≤ (27*(q^4*u^j))^2 := by
      rw [mul_comm 2 j,pow_mul]
      convert! le_mul_of_one_le_right (by positivity : 0 ≤ 729*q^6*(u^j)^2) hq using 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [mul_nonneg (add_nonneg (sq_nonneg y) (sq_nonneg v)) (sq_nonneg v)]
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
def High (m : ℕ) (y v : ℤ) :=
  (17:ℤ)^(3*m) ≤ (1000000*(y^2+v^2)*v^2)^2

theorem square_case (p : IsCoprime a b) (t : (17:ℤ)^m ∣ y^2+v^2)
    (f : v ≠ 0) (h : b^2 ≤ a^2) (e : (a^2-b^2)*v=2*a*b*y) : High m y v := by
  have l : a ∣ v := p.pow_right.dvd_of_dvd_mul_left
    (show a ∣ b^2*v from ⟨a*v-2*b*y, by linear_combination -e⟩)
  have r : b ∣ v := p.symm.pow_right.dvd_of_dvd_mul_left
    (show b ∣ a^2*v from ⟨b*v+2*a*y, by linear_combination e⟩)
  obtain ⟨q,rfl⟩ : a*b ∣ v := by
    obtain ⟨t,rfl⟩ := l
    exact mul_dvd_mul_left _ (p.symm.dvd_of_dvd_mul_left r)
  have g := left_ne_zero_of_mul f
  have g' := right_ne_zero_of_mul f
  have r : 2*y=(a^2-b^2)*q := by
    apply mul_left_cancel₀ g
    linear_combination -e
  have l : 4*(y^2+(a*b*q)^2)=q^2*(a^2+b^2)^2 := by
    linear_combination (2*y+(a^2-b^2)*q)*r
  have u : 1 ≤ a^2+b^2 := by linarith [unit_sq (left_ne_zero_of_mul g),sq_nonneg b]
  have qb := unit_sq (right_ne_zero_of_mul g)
  apply final_size (j:=3) (k:=2) g' u _ _ (by decide)
  · have d : (17:ℤ)^m ∣ q^2*(a^2+b^2)^2 := by rw [← l];exact dvd_mul_of_dvd_right t _
    exact (Int.le_of_dvd (by positivity) d).trans (by gcongr;linarith [sq_nonneg q])
  · have w : a^2+b^2 ≤ 2*a^2*b^2 := by nlinarith [mul_le_mul_of_nonneg_left qb (sq_nonneg a)]
    have z := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ q^4*(a^2+b^2)^2)
    linarith only [z, mul_nonneg (by positivity : 0 ≤ y^2+(a*b*q)^2) (sq_nonneg (a*b*q)),
      congrArg (fun t => 2*(a*b*q)^2*t) l]
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem cube_case (p : IsCoprime a b) (t : (17:ℤ)^m ∣ y^2+v^2)
    (f : v ≠ 0) (e : v*a*(a^2+3*b^2)=2*y*b^3) : High m y v := by
  have r : b^3 ∣ v := p.symm.pow.dvd_of_dvd_mul_left
    (show b^3 ∣ a^3*v by
      have i : b^2 ∣ v := p.symm.pow.dvd_of_dvd_mul_left
        (show b^2 ∣ a^3*v from ⟨2*y*b-3*v*a,by linear_combination e⟩)
      obtain ⟨s,hs⟩ := i
      exact ⟨2*y-3*a*b*s,by linear_combination e - 3*a*b^2*hs⟩)
  obtain ⟨q,rfl⟩ := r
  have g := left_ne_zero_of_mul f
  have g' := right_ne_zero_of_mul f
  have hb : b ≠ 0 := fun k => g (by rw [k];decide)
  have r : 2*y=a*(a^2+3*b^2)*q := by
    apply mul_left_cancel₀ g
    linear_combination -e
  have l : 4*(y^2+(b^3*q)^2)=q^2*(a^2+b^2)^2*(a^2+b^2+3*b^2) := by
    linear_combination (2*y+a*(a^2+3*b^2)*q)*r
  have u : 1 ≤ a^2+b^2 := by linarith [unit_sq hb,sq_nonneg a]
  have d := factor_bound (q:=q) (k:=2) (m:=m) p (by decide : ¬ (17:ℤ) ∣ 3)
    (by decide) u g' (by decide) (by decide) (by rw [← l];exact dvd_mul_of_dvd_right t _)
  apply final_size (j:=3) g' u d _ (by decide)
  have w : a^2+b^2 ≤ (a^2+b^2+3*b^2)*(b^3)^2 := by
    exact (show a^2+b^2 ≤ a^2+b^2+3*b^2 by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) (unit_sq g))
  have z := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ q^4*(a^2+b^2)^2)
  linarith only [z, mul_nonneg (by positivity : 0 ≤ y^2+(b^3*q)^2) (sq_nonneg (b^3*q)),
    congrArg (fun t => (b^3*q)^2*t) l]
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem den_fourth (p : IsCoprime a b)
    (e : 8*a*y*b^3=v*(a^4+6*a^2*b^2-3*b^4)) : a*b^3 ∣ 3*v := by
  have i : b^2 ∣ v := p.symm.pow.dvd_of_dvd_mul_left
    (show b^2 ∣ a^4*v from
      ⟨8*a*y*b-6*v*a^2+3*v*b^2,by linear_combination -e⟩)
  have t : b^3 ∣ v := by
    obtain ⟨s,hs⟩ := i
    apply (p.symm.pow (m:=3) (n:=4)).dvd_of_dvd_mul_left
    exact ⟨8*a*y-6*a^2*b*s+3*v*b,by linear_combination -e - 6*a^2*b^2*hs⟩
  have z : a ∣ 3*v := p.pow_right.dvd_of_dvd_mul_left
    (show a ∣ b^4*(3*v) from
      ⟨-8*y*b^3+v*a^3+6*v*a*b^2,by linear_combination e⟩)
  obtain ⟨q,hq⟩ := z
  rw [hq]
  exact mul_dvd_mul_left _ (p.symm.pow_left.dvd_of_dvd_mul_left (by
    rw [← hq];exact dvd_mul_of_dvd_right t _))

theorem norm_fourth (e : 8*a*y*b^3=v*(a^4+6*a^2*b^2-3*b^4))
    (h : 3*v=a*b^3*q) (p : a*b^3 ≠ 0) :
    576*(y^2+v^2)=q^2*(a^2+b^2)^3*(a^2+b^2+8*b^2) := by
  have g : 24*y=q*(a^4+6*a^2*b^2-3*b^4) := by
    apply mul_left_cancel₀ p
    linear_combination 3*e+(a^4+6*a^2*b^2-3*b^4)*h
  linear_combination (24*y+q*(a^4+6*a^2*b^2-3*b^4))*g + 64*(3*v+a*b^3*q)*h
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem quartic_case (p : IsCoprime a b) (t : (17:ℤ)^m ∣ y^2+v^2)
    (f : v ≠ 0) (h : b^2 ≤ a^2)
    (e : 8*a*y*b^3=v*(a^4+6*a^2*b^2-3*b^4)) : High m y v := by
  obtain ⟨q,hq⟩ := den_fourth p e
  have ne : a*b^3*q ≠ 0 := by rw [← hq];positivity
  have g := left_ne_zero_of_mul ne
  have g' := right_ne_zero_of_mul ne
  have l := norm_fourth e hq g
  have u : 1 ≤ a^2+b^2 := by linarith [unit_sq (left_ne_zero_of_mul g),sq_nonneg b]
  have d := factor_bound (q:=q) (k:=3) (m:=m) p (by decide : ¬ (17:ℤ) ∣ 8)
    (by decide) u g' (by decide) (by decide) (by rw [← l];exact dvd_mul_of_dvd_right t _)
  apply final_size (j:=5) g' u d _ (by decide)
  have w : (a^2+b^2)^2 ≤ 2*a^2*(b^3)^2*(a^2+b^2+8*b^2) := by
    rw [sq (a^2+b^2)]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_left (unit_sq (right_ne_zero_of_mul g)) (sq_nonneg a)]
    · nlinarith
  have z := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ q^4*(a^2+b^2)^3)
  linear_combination z - 18*v^2*l -
    2*q^2*(a^2+b^2)^3*(a^2+b^2+8*b^2)*(3*v+a*b^3*q)*hq
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem not_high (e : Slim 125 n X) (g : 1000000 ≤ n) :
    (1000000*(X.re^2+X.im^2)*X.im^2)^2 < (17:ℤ)^(3*n) := by
  have gp := Gpos
  have t : (1000000*((X.re:ℝ)^2+X.im^2)*X.im^2)^2 < (17:ℝ)^(3*n) := by
    rw [← cnorm, mul_assoc (1000000:ℝ), ← sq_abs (X.im:ℝ), ← mul_pow]
    calc
      _ ≤ (1000000*(G^(625*n))^2)^2 := by
        have l : 0 ≤ mag X := norm_nonneg _
        gcongr
        exact e.2.2
      _ < ((G^1000)^6*(G^(625*n))^2)^2 := by gcongr;rw [Gpow];norm_num
      _ ≤ _ := by
        rw [← Gpow,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ Ggt.le (by omega)
  exact_mod_cast t

theorem small_degree (e : Slim 125 n X) (g : 1000000 ≤ n) :
    X.re ≠ 0 ∧ X.im^2 ≤ X.re^2 := by
  have h : Slim 180 n X :=
    ⟨e.1,e.2.1,e.2.2.trans (pow_le_pow_right₀ Ggt.le (by omega))⟩
  have a := h.narrow g
  have b : 0 ≤ |X.im| := abs_nonneg _
  refine ⟨by intro u;rw [u,abs_zero] at a;omega,?_⟩
  rw [← sq_abs,← sq_abs X.re]
  exact pow_le_pow_left₀ b (by omega) _
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem forbidden (hx : Slim 125 n X) (hz : Slim 125 m Z)
    (hn : 1000000 ≤ n) (hm : 1000000 ≤ m) (W : ℕ) :
    Blocked X Z W := by
  obtain ⟨h,x⟩ := small_degree hx hn
  obtain ⟨g,a,b,p,s,t,r⟩ := QuarticGap.decompose (v:=X.im) h
  have v := norm_div hz.1
  have ne : ¬ High m Z.re Z.im := (not_high hz hm).not_ge
  rw [s,t,mul_pow,mul_pow] at x
  have f := le_of_mul_le_mul_left x (sq_pos_of_ne_zero p)
  refine ⟨?_,?_,?_⟩
  · intro q
    unfold Quartic at q
    rw [s,t] at q
    apply ne
    apply quartic_case r v hz.2.1 f
    apply mul_left_cancel₀ (pow_ne_zero 4 p)
    linear_combination q
  · intro q
    unfold Tight.Cubic at q
    rw [s,t] at q
    apply ne
    apply cube_case r v hz.2.1
    apply mul_left_cancel₀ (pow_ne_zero 3 p)
    linear_combination q
  · intro _ q
    unfold Double at q
    rw [s,t] at q
    apply ne
    apply square_case r v hz.2.1 f
    apply mul_left_cancel₀ (pow_ne_zero 2 p)
    linear_combination q
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem rect0 : Rule8 625 15 625 15 := by
  refine ⟨47, (984,625),
    [((1469,625),1,0,0), ((1954,625),2,0,2), ((2329,625),3,1,1),
     ((2814,625),3,1,0), ((3189,625),4,2,0), ((3784,625),4,1,0),
     ((4534,625),6,3,0), ((5504,625),7,3,0), ((6474,625),8,3,0),
     ((7819,625),10,4,0), ((9164,625),12,5,0), ((10884,625),15,7,0),
     ((12824,625),17,7,0), ((14919,625),21,10,0), ((17234,625),24,11,0),
     ((19924,625),28,13,0), ((23209,625),32,14,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect1 : Rule8 625 15 610 23 := by
  refine ⟨49, (492,305),
    [((1469,610),1,0,0), ((977,305),2,0,2), ((2329,610),3,1,1),
     ((1407,305),3,1,0), ((3189,610),4,2,0), ((124,23),4,1,0),
     ((4159,610),5,2,0), ((5129,610),6,2,0), ((3127,305),9,5,0),
     ((7599,610),11,6,0), ((4582,305),12,5,0), ((5442,305),15,7,0),
     ((6412,305),17,7,0), ((14919,610),21,10,0), ((17609,610),25,12,0),
     ((10447,305),29,13,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect2 : Rule8 625 15 602 31 := by
  refine ⟨51, (492,301),
    [((1469,602),1,0,0), ((977,301),2,0,2), ((2329,602),3,1,1),
     ((201,43),3,1,0), ((3189,602),4,2,0), ((94,17),5,3,0),
     ((4159,602),5,2,0), ((4909,602),7,4,0), ((5879,602),8,4,0),
     ((12,1),10,5,0), ((8569,602),12,6,0), ((10289,602),15,8,0),
     ((1747,86),17,8,0), ((7272,301),20,9,0), ((1231,43),24,11,0),
     ((20299,602),29,14,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect3 : Rule8 610 31 625 31 := by
  refine ⟨46, (968,625),
    [((1437,625),1,0,0), ((1906,625),2,0,2), ((2296,625),3,1,1),
     ((553,125),3,1,0), ((631,125),4,2,0), ((3703,625),4,1,0),
     ((4483,625),6,3,0), ((5421,625),7,3,0), ((6359,625),8,3,0),
     ((7687,625),10,4,0), ((1803,125),12,5,0), ((10343,625),14,6,0),
     ((12061,625),17,8,0), ((13937,625),19,8,0), ((16203,625),22,9,0),
     ((18859,625),26,11,0), ((4303,125),30,13,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect4 : Rule8 625 15 594 62 := by
  refine ⟨54, (164,99),
    [((151,66),2,1,3), ((922,297),2,1,0), ((2329,594),3,1,1),
     ((469,99),3,1,0), ((1063,198),4,2,0), ((6,1),5,3,0),
     ((2267,297),6,3,0), ((4909,594),7,4,0), ((5879,594),8,4,0),
     ((761,66),9,4,0), ((443,33),12,7,0), ((9319,594),14,8,0),
     ((5332,297),16,9,0), ((4003,198),18,10,0), ((13949,594),20,10,0),
     ((2674,99),24,13,0), ((1669,54),27,14,0), ((21049,594),31,16,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect5 : Rule8 610 31 594 62 := by
  refine ⟨52, (44,27),
    [((679,297),2,1,3), ((203,66),2,1,0), ((1148,297),3,1,1),
     ((2765,594),3,1,0), ((3155,594),4,2,0), ((545,94),5,3,0),
     ((4093,594),5,2,0), ((443,54),7,4,0), ((1937,198),8,4,0),
     ((649,54),10,5,0), ((8467,594),12,6,0), ((3265,198),14,7,0),
     ((11513,594),17,9,0), ((4463,198),19,9,0), ((15655,594),22,10,0),
     ((18311,594),26,12,0), ((791,22),31,15,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect6 : Rule8 594 46 625 31 := by
  refine ⟨44, (953,625),
    [((1407,625),1,0,0), ((1861,625),2,0,2), ((463,125),2,0,0),
     ((3127,625),4,2,0), ((807,125),5,2,0), ((4943,625),6,2,0),
     ((5851,625),7,2,0), ((7069,625),10,5,0), ((8479,625),11,4,0),
     ((10199,625),14,6,0), ((2403,125),16,6,0), ((14237,625),19,7,0),
     ((3373,125),23,9,0), ((3999,125),27,10,0), ((23531,625),32,12,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect7 : Rule8 579 62 625 31 := by
  refine ⟨40, (937,625),
    [((11,5),1,0,0), ((1813,625),2,0,2), ((2251,625),2,0,0),
     ((2672,625),3,1,0), ((593,125),4,2,0), ((3548,625),4,1,0),
     ((878,125),6,3,0), ((5266,625),7,3,0), ((6563,625),9,4,0),
     ((7894,625),10,3,0), ((9612,625),13,5,0), ((11364,625),15,5,0),
     ((13537,625),18,6,0), ((16131,625),22,8,0), ((3836,125),26,9,0),
     ((906,25),31,11,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect8 : Rule8 594 62 594 62 := by
  refine ⟨48, (937,594),
    [((125,54),1,0,0), ((1813,594),2,0,2), ((2219,594),3,1,1),
     ((2657,594),3,1,0), ((1021,198),4,2,0), ((1313,198),5,2,0),
     ((395,54),6,3,0), ((5221,594),7,3,0), ((6097,594),8,3,0),
     ((2303,198),10,5,0), ((8191,594),12,6,0), ((289,18),13,5,0),
     ((11225,594),16,7,0), ((12913,594),19,9,0), ((15071,594),22,10,0),
     ((17635,594),26,12,0), ((20263,594),29,12,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect9 : Rule8 625 15 563 77 := by
  refine ⟨58, (984,563),
    [((1359,563),2,1,3), ((1844,563),2,1,0), ((2329,563),3,1,1),
     ((34,7),3,1,0), ((3564,563),5,3,0), ((4534,563),6,3,0),
     ((5284,563),8,5,0), ((6254,563),9,5,0), ((7599,563),11,6,0),
     ((8944,563),13,7,0), ((10664,563),16,9,0), ((12384,563),19,11,0),
     ((14699,563),22,12,0), ((17389,563),26,14,0), ((20454,563),31,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect10 : Rule8 625 15 548 85 := by
  refine ⟨60, (246,137),
    [((1359,548),2,1,3), ((461,137),2,1,0), ((17,4),3,1,1),
     ((3189,548),4,2,0), ((3939,548),6,4,0), ((4909,548),7,4,0),
     ((3127,274),9,5,0), ((7599,548),11,6,0), ((9319,548),14,8,0),
     ((11039,548),17,10,0), ((6677,274),20,11,0), ((4011,137),24,13,0),
     ((19109,548),29,16,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect11 : Rule8 625 15 540 93 := by
  refine ⟨61, (82,45),
    [((151,60),2,1,3), ((461,135),2,1,0), ((2329,540),3,1,1),
     ((1063,180),4,2,0), ((1313,180),6,4,0), ((4909,540),7,4,0),
     ((3127,270),9,5,0), ((2533,180),11,6,0), ((9319,540),14,8,0),
     ((5707,270),18,11,0), ((13729,540),21,12,0), ((5473,180),25,14,0),
     ((19859,540),31,18,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect12 : Rule8 610 31 563 93 := by
  refine ⟨57, (968,563),
    [((1358,563),2,1,3), ((1827,563),2,1,0), ((2296,563),3,1,1),
     ((449,93),3,1,0), ((3545,563),5,3,0), ((4483,563),6,3,0),
     ((5263,563),8,5,0), ((6201,563),9,5,0), ((7529,563),11,6,0),
     ((8857,563),13,7,0), ((10575,563),16,9,0), ((12293,563),19,11,0),
     ((14559,563),22,12,0), ((17215,563),26,14,0), ((20261,563),31,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect13 : Rule8 594 62 563 93 := by
  refine ⟨54, (937,563),
    [((1343,563),2,1,3), ((1781,563),2,1,0), ((2219,563),3,1,1),
     ((3063,563),4,2,0), ((3469,563),5,3,0), ((4345,563),6,3,0),
     ((5221,563),7,3,0), ((6033,563),9,5,0), ((7315,563),11,6,0),
     ((8597,563),13,7,0), ((10349,563),15,7,0), ((12443,563),19,10,0),
     ((14601,563),22,11,0), ((17165,563),26,13,0), ((20135,563),31,16,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect14 : Rule8 625 7 532 101 := by
  refine ⟨63, (248,133),
    [((1367,532),2,1,3), ((465,133),2,1,0), ((2353,532),3,1,1),
     ((3221,532),4,2,0), ((209,28),6,4,0), ((4957,532),7,4,0),
     ((3159,266),9,5,0), ((4027,266),12,7,0), ((4895,266),15,9,0),
     ((11901,532),19,12,0), ((2089,76),23,14,0), ((4430,133),28,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect15 : Rule8 618 15 532 101 := by
  refine ⟨62, (246,133),
    [((263,101),1,0,0), ((1851,532),2,1,0), ((584,133),3,1,1),
     ((3203,532),4,2,0), ((3967,532),6,4,0), ((4937,532),7,4,0),
     ((331,28),9,5,0), ((8023,532),12,7,0), ((9757,532),15,9,0),
     ((12079,532),18,10,0), ((15165,532),23,13,0), ((18633,532),29,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect16 : Rule8 625 7 524 109 := by
  refine ⟨64, (248,131),
    [((1367,524),2,1,3), ((465,131),2,1,0), ((2353,524),3,1,1),
     ((3221,524),4,2,0), ((3971,524),6,4,0), ((4957,524),7,4,0),
     ((3159,262),9,5,0), ((4027,262),12,7,0), ((4895,262),15,9,0),
     ((11901,524),19,12,0), ((14623,524),23,14,0), ((4430,131),28,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect17 : Rule8 618 15 524 109 := by
  refine ⟨63, (246,131),
    [((683,262),2,1,3), ((1851,524),2,1,0), ((584,131),3,1,1),
     ((3203,524),4,2,0), ((3967,524),6,4,0), ((4937,524),7,4,0),
     ((6289,524),9,5,0), ((8023,524),12,7,0), ((10139,524),16,10,0),
     ((12461,524),19,11,0), ((15547,524),24,14,0), ((19015,524),30,18,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect18 : Rule8 610 31 532 109 := by
  refine ⟨61, (242,133),
    [((97,38),2,1,3), ((261,76),2,1,0), ((82,19),3,1,1),
     ((3155,532),4,2,0), ((3935,532),6,4,0), ((4873,532),7,4,0),
     ((6201,532),9,5,0), ((7919,532),12,7,0), ((9637,532),15,9,0),
     ((11903,532),18,10,0), ((2979,109),22,12,0), ((2515,76),27,15,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect19 : Rule8 625 15 516 125 := by
  refine ⟨66, (82,43),
    [((453,172),2,1,3), ((461,129),2,1,0), ((2219,516),3,2,0),
     ((1297,258),4,3,0), ((297,43),5,3,0), ((719,86),7,5,0),
     ((1321,129),8,5,0), ((6629,516),10,6,0), ((3877,258),13,9,0),
     ((4847,258),15,9,0), ((11789,516),19,12,0), ((1157,43),23,15,0),
     ((8287,258),27,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect20 : Rule8 610 31 516 125 := by
  refine ⟨64, (242,129),
    [((679,258),2,1,3), ((609,172),2,1,0), ((574,129),3,1,1),
     ((3155,516),4,2,0), ((3935,516),6,4,0), ((4873,516),7,4,0),
     ((2067,172),9,5,0), ((7919,516),12,7,0), ((10027,516),16,10,0),
     ((12293,516),19,11,0), ((5113,172),24,14,0), ((18775,516),30,18,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect21 : Rule8 594 62 532 125 := by
  refine ⟨60, (937,532),
    [((1343,532),2,1,3), ((1781,532),2,1,0), ((317,76),3,1,1),
     ((529,125),3,1,0), ((3063,532),4,2,0), ((3875,532),6,4,0),
     ((4751,532),7,4,0), ((6033,532),9,5,0), ((55,4),11,6,0),
     ((9003,532),14,8,0), ((10691,532),17,10,0), ((12849,532),20,11,0),
     ((15413,532),24,13,0), ((18383,532),29,16,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect22 : Rule8 563 77 625 31 := by
  refine ⟨37, (922,625),
    [((269,125),1,0,0), ((1768,625),2,0,2), ((441,125),3,1,1),
     ((2628,625),3,1,0), ((3474,625),4,1,0), ((864,125),5,1,0),
     ((5194,625),7,3,0), ((6477,625),9,4,0), ((1552,125),11,5,0),
     ((9452,625),13,5,0), ((11581,625),16,6,0), ((13738,625),20,9,0),
     ((16304,625),24,11,0), ((19279,625),28,12,0), ((23128,625),34,15,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect23 : Rule8 548 93 625 31 := by
  refine ⟨34, (906,625),
    [((1313,625),1,0,0), ((344,125),2,0,2), ((2172,625),3,1,1),
     ((2579,625),3,1,0), ((3393,625),4,1,0), ((4207,625),5,1,0),
     ((5111,625),7,3,0), ((6287,625),8,2,0), ((7553,625),10,3,0),
     ((9271,625),13,5,0), ((11351,625),16,6,0), ((13883,625),20,8,0),
     ((16777,625),24,9,0), ((20123,625),29,11,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect24 : Rule8 563 93 594 62 := by
  refine ⟨42, (151,99),
    [((1313,594),1,0,0), ((860,297),2,0,2), ((719,198),3,1,1),
     ((1282,297),3,1,0), ((3001,594),4,2,0), ((3815,594),5,2,0),
     ((1543,198),6,2,0), ((5503,594),8,4,0), ((307,27),10,5,0),
     ((8005,594),12,6,0), ((3211,198),14,6,0), ((5849,297),17,7,0),
     ((13823,594),21,10,0), ((16325,594),25,12,0), ((9602,297),29,13,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect25 : Rule8 532 125 625 31 := by
  refine ⟨26, (874,625),
    [((249,125),1,0,0), ((1624,625),2,0,2), ((2092,625),3,1,1),
     ((467,125),3,1,0), ((2749,625),3,0,0), ((3217,625),4,1,0),
     ((3967,625),5,1,0), ((4717,625),6,1,0), ((5467,625),7,1,0),
     ((6403,625),9,3,0), ((1487,125),10,2,0), ((8653,625),12,3,0),
     ((10339,625),15,5,0), ((12307,625),18,6,0), ((571,25),21,7,0),
     ((661,25),24,7,0), ((19243,625),28,8,0), ((22429,625),33,10,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect26 : Rule8 532 125 594 62 := by
  refine ⟨35, (437,297),
    [((1249,594),1,0,0), ((812,297),2,0,2), ((1046,297),3,1,1),
     ((2467,594),3,1,0), ((3217,594),4,1,0), ((3967,594),5,1,0),
     ((4903,594),7,3,0), ((5935,594),8,2,0), ((7153,594),10,3,0),
     ((8839,594),13,5,0), ((10807,594),16,6,0), ((13243,594),20,8,0),
     ((1451,54),24,9,0), ((19147,594),29,11,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect27 : Rule8 563 93 563 125 := by
  refine ⟨52, (906,563),
    [((1343,563),2,1,3), ((1750,563),2,1,0), ((2157,563),3,1,1),
     ((2564,563),3,1,0), ((3001,563),4,2,0), ((3438,563),5,3,0),
     ((4252,563),6,3,0), ((5066,563),7,3,0), ((5940,563),9,5,0),
     ((7191,563),11,6,0), ((8442,563),13,7,0), ((10130,563),16,9,0),
     ((11818,563),19,11,0), ((13883,563),22,12,0), ((16385,563),26,14,0),
     ((19324,563),31,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem rect28 : Rule8 532 125 563 125 := by
  refine ⟨47, (874,563),
    [((1342,563),2,1,3), ((1717,563),2,1,0), ((2092,563),3,1,1),
     ((2935,563),4,2,0), ((3685,563),5,2,0), ((4435,563),6,2,0),
     ((5371,563),8,4,0), ((6589,563),10,5,0), ((8089,563),12,5,0),
     ((9775,563),15,7,0), ((11929,563),19,10,0), ((14365,563),23,12,0),
     ((17083,563),27,13,0), ((20455,563),33,17,0)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
set_option maxHeartbeats 3600000 in
theorem ordered (hx : Slim 125 n X) (hz : Slim 125 m Z)
    (hn : 1000000 ≤ n) (t : n ≤ m) : Parallel X Z := by
  have test {a h b l w r : ℕ} (e : Rule8 a h b w) (pa : a+l=625) (pb : b+r=625)
      (f : h*n+1000 ≤ a*n)
      (x : G^(l*n) ≤ |(X.im:ℝ)|) (x' : |(X.im:ℝ)| ≤ G^(h*n))
      (y : G^(r*m) ≤ |(Z.im:ℝ)|) (y' : |(Z.im:ℝ)| ≤ G^(w*m)) : Parallel X Z :=
    apply_rule8 e (hx.box pa x x') (hz.box pb y y') hn f t
      (forbidden hx hz hn (by omega) w)
  rcases le_total |(X.im:ℝ)| (G^(62*n)) with e0|e0
  · rcases le_total |(Z.im:ℝ)| (G^(62*m)) with e1|e1
    · rcases le_total |(X.im:ℝ)| (G^(31*n)) with e2|e2
      · rcases le_total |(Z.im:ℝ)| (G^(31*m)) with e3|e3
        · rcases le_total |(X.im:ℝ)| (G^(15*n)) with e4|e4
          · rcases le_total |(Z.im:ℝ)| (G^(15*m)) with e5|e5
            · exact test rect0 (by decide) (by decide) (by omega) hx.first e4 hz.first e5
            rcases le_total |(Z.im:ℝ)| (G^(23*m)) with e6|e6
            · exact test rect1 (by decide) (by decide) (by omega) hx.first e4 e5 e6
            exact test rect2 (by decide) (by decide) (by omega) hx.first e4 e6 e3
          exact test rect3 (by decide) (by decide) (by omega) e4 e2 hz.first e3
        rcases le_total |(X.im:ℝ)| (G^(15*n)) with e4|e4
        · exact test rect4 (by decide) (by decide) (by omega) hx.first e4 e3 e1
        exact test rect5 (by decide) (by decide) (by omega) e4 e2 e3 e1
      rcases le_total |(Z.im:ℝ)| (G^(31*m)) with e3|e3
      · rcases le_total |(X.im:ℝ)| (G^(46*n)) with e4|e4
        · exact test rect6 (by decide) (by decide) (by omega) e2 e4 hz.first e3
        exact test rect7 (by decide) (by decide) (by omega) e4 e0 hz.first e3
      exact test rect8 (by decide) (by decide) (by omega) e2 e0 e3 e1
    rcases le_total |(Z.im:ℝ)| (G^(93*m)) with e2|e2
    · rcases le_total |(X.im:ℝ)| (G^(31*n)) with e3|e3
      · rcases le_total |(X.im:ℝ)| (G^(15*n)) with e4|e4
        · rcases le_total |(Z.im:ℝ)| (G^(77*m)) with e5|e5
          · exact test rect9 (by decide) (by decide) (by omega) hx.first e4 e1 e5
          rcases le_total |(Z.im:ℝ)| (G^(85*m)) with e6|e6
          · exact test rect10 (by decide) (by decide) (by omega) hx.first e4 e5 e6
          exact test rect11 (by decide) (by decide) (by omega) hx.first e4 e6 e2
        exact test rect12 (by decide) (by decide) (by omega) e4 e3 e1 e2
      exact test rect13 (by decide) (by decide) (by omega) e3 e0 e1 e2
    rcases le_total |(X.im:ℝ)| (G^(31*n)) with e3|e3
    · rcases le_total |(Z.im:ℝ)| (G^(109*m)) with e4|e4
      · rcases le_total |(X.im:ℝ)| (G^(15*n)) with e5|e5
        · rcases le_total |(Z.im:ℝ)| (G^(101*m)) with e6|e6
          · rcases le_total |(X.im:ℝ)| (G^(7*n)) with e7|e7
            · exact test rect14 (by decide) (by decide) (by omega) hx.first e7 e2 e6
            exact test rect15 (by decide) (by decide) (by omega) e7 e5 e2 e6
          rcases le_total |(X.im:ℝ)| (G^(7*n)) with e7|e7
          · exact test rect16 (by decide) (by decide) (by omega) hx.first e7 e6 e4
          exact test rect17 (by decide) (by decide) (by omega) e7 e5 e6 e4
        exact test rect18 (by decide) (by decide) (by omega) e5 e3 e2 e4
      rcases le_total |(X.im:ℝ)| (G^(15*n)) with e5|e5
      · exact test rect19 (by decide) (by decide) (by omega) hx.first e5 e4 hz.im
      exact test rect20 (by decide) (by decide) (by omega) e5 e3 e4 hz.im
    exact test rect21 (by decide) (by decide) (by omega) e3 e0 e2 hz.im
  rcases le_total |(Z.im:ℝ)| (G^(62*m)) with e1|e1
  · rcases le_total |(X.im:ℝ)| (G^(93*n)) with e2|e2
    · rcases le_total |(Z.im:ℝ)| (G^(31*m)) with e3|e3
      · rcases le_total |(X.im:ℝ)| (G^(77*n)) with e4|e4
        · exact test rect22 (by decide) (by decide) (by omega) e0 e4 hz.first e3
        exact test rect23 (by decide) (by decide) (by omega) e4 e2 hz.first e3
      exact test rect24 (by decide) (by decide) (by omega) e0 e2 e3 e1
    rcases le_total |(Z.im:ℝ)| (G^(31*m)) with e3|e3
    · exact test rect25 (by decide) (by decide) (by omega) e2 hx.im hz.first e3
    exact test rect26 (by decide) (by decide) (by omega) e2 hx.im e3 e1
  rcases le_total |(X.im:ℝ)| (G^(93*n)) with e2|e2
  · exact test rect27 (by decide) (by decide) (by omega) e0 e2 e1 hz.im
  exact test rect28 (by decide) (by decide) (by omega) e2 hx.im e1 hz.im

theorem parallel (hx : Slim 125 n X) (hz : Slim 125 m Z)
    (hn : 1000000 ≤ n) (hm : 1000000 ≤ m) : Parallel X Z := by
  rcases le_total n m with t|t
  · exact ordered hx hz hn t
  have q := ordered hz hx hm t
  unfold Parallel at q ⊢
  rw [mul_comm,mul_comm _ Z.re]
  exact q.symm
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
def Small (n x y : ℕ) :=
  1000000 ≤ n ∧ 17^n ∣ x^2+y^2 ∧ ¬17 ∣ y ∧ (x^2+y^2)^4*y^8 ≤ 17^(5*n)

theorem directed {x y : ℕ} (h : Small n x y) :
    ∃ X : GaussianInt, Slim 125 n X ∧ X.re.natAbs = x ∧ X.im.natAbs = y := by
  obtain ⟨hn,d,t,w⟩ := h
  obtain ⟨z,hz,hv⟩ := ProductEstimate.orient_fraction (by omega) d t
  let X := (z:GaussianInt)-y*I
  have h1 : X.im = -(y:ℤ) := by simp [X,I]
  have h2 : X.re = z := by simp [X,I]
  refine ⟨X,⟨hv,?_,?_⟩,by rwa [h2],by simp [h1]⟩
  · have hy : y ≠ 0 := by intro k;rw [k] at t;exact t (dvd_zero _)
    simp [h1,hy]
  have a : mag X^2 = (x:ℝ)^2+y^2 := by
    rw [cnorm,h1,h2,← hz];simp
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by have := Gpos;positivity)
  rw [mul_pow, show mag X^8=(mag X^2)^4 by ring,a,← pow_mul,
    show (500+125)*n*8=1000*(5*n) by ring,pow_mul,Gpow,h1]
  simp only [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast]
  exact_mod_cast w
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem slopes {x y z t : ℕ} (hx : Small n x y) (hz : Small m z t) :
    x*t = y*z := by
  obtain ⟨X,f,a,b⟩ := directed hx
  obtain ⟨Z,g,c,d⟩ := directed hz
  have u := parallel f g hx.1 hz.1
  unfold Parallel at u
  simpa only [Int.natAbs_mul,a,b,c,d] using congrArg Int.natAbs u

def Primitive (n x y : ℕ) :=
  Small n x y ∧ x.Coprime y ∧ ¬17^(n+1) ∣ x^2+y^2

theorem unique {x y z t : ℕ} (hx : Primitive n x y) (hz : Primitive m z t) :
    n=m ∧ x=z ∧ y=t := by
  have w := slopes hx.1 hz.1
  have a : y ∣ t := hx.2.1.symm.dvd_of_dvd_mul_left (by rw [w];exact dvd_mul_right _ _)
  have b : t ∣ y := hz.2.1.symm.dvd_of_dvd_mul_right (by rw [← w];exact dvd_mul_left _ _)
  have h := Nat.dvd_antisymm a b
  subst t
  have hy : 0<y := Nat.pos_of_ne_zero (by intro p;exact hx.1.2.2.1 (p.symm ▸ dvd_zero _))
  rw [mul_comm y] at w
  have s := Nat.eq_of_mul_eq_mul_right hy w
  subst z
  refine ⟨le_antisymm ?_ ?_,rfl,rfl⟩
  · by_contra! he
    exact hz.2.2 ((pow_dvd_pow _ he).trans hx.1.2.1)
  · by_contra! he
    exact hx.2.2 ((pow_dvd_pow _ he).trans hz.1.2.1)
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k r D W : ℕ} {a b v z g q y x w u p l d : ℤ} {X Z c : GaussianInt}
theorem int_primitive {x : ℕ} (g : 1000000 ≤ n) (h : x<5^n)
    (d : 17^n ∣ x^2+1) (e : ¬17^(n+1) ∣ x^2+1) : Primitive n x 1 := by
  have v : x^2+1 ≤ (5^n)^2 := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
  have t : (x^2+1)^4 ≤ 17^(5*n) := by
    apply (Nat.pow_le_pow_left v 4).trans
    rw [← pow_mul,pow_right_comm,pow_mul 17]
    exact Nat.pow_le_pow_left (by decide) _
  exact ⟨⟨g,by simpa,by decide,by simpa⟩,by simp,by simpa⟩

theorem only_integer (h : Exception n) :
    ∃ x, Primitive n x 1 ∧ x < limit5 n ∧ (427413/100000:ℝ)^n < x := by
  obtain ⟨g,x,⟨l,u,d,e⟩,_⟩ := Fourth.window_iff.mp h
  exact ⟨x,int_primitive (by omega) (u.trans (limit_spec h.1).1) d e,u,l⟩

theorem from_nonintegral {x y : ℕ} (e : Small m x y) (h : ¬ y ∣ x) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra bad
  obtain ⟨z,v,_⟩ := only_integer (n:=n) ⟨hn,bad⟩
  exact h ⟨z, by simpa using slopes e v.1⟩
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
def Approx (m x y : ℕ) : Prop :=
  1333333 ≤ m ∧ 0 < y ∧ 17^m ∣ x^2+y^2 ∧ (x^2+y^2)^4*y^8 ≤ 17^(5*m)

def ord (g : ℕ) := g.factorization 17

theorem ord_spec (hg : 0 < g) : 17^m ∣ g ↔ m ≤ ord g :=
  (show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization hg.ne'

theorem ord_floor (hg : 0 < g) : 17^ord g ≤ g :=
  Nat.le_of_dvd hg ((ord_spec hg).mpr le_rfl)

theorem ord_total (hg : 0 < g) (hv : 0 < v) :
    ord ((u*g)^2+(v*g)^2) = ord (u^2+v^2)+2*ord g := by
  rw [show (u*g)^2+(v*g)^2=(u^2+v^2)*g^2 by ring]
  unfold ord
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow]
  simp

theorem denominator (q : Approx m x y) (hy : g ∣ y) (hg : 0 < g) :
    8*ord g ≤ m := by
  obtain ⟨_,h,d,p⟩ := q
  have a := Nat.le_of_dvd (by positivity : 0 < x^2+y^2) d
  have b := (ord_floor hg).trans (Nat.le_of_dvd h hy)
  have w := (Nat.mul_le_mul (Nat.pow_le_pow_left a 4) (Nat.pow_le_pow_left b 8)).trans p
  rw [← pow_mul,← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1<17)] at w
  omega
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
theorem price (u v g : ℕ) :
    ((u*g)^2+(v*g)^2)^4*(v*g)^8 = ((u^2+v^2)^4*v^8)*g^16 := by ring

theorem save (q : Approx m (u*g) (v*g)) (hg : 0 < g) :
    (u^2+v^2)^4*v^8 ≤ 17^(5*(m-2*ord g)) := by
  have k := denominator q (dvd_mul_left g v) hg
  have h := q.2.2.2
  rw [price] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 17^(16*ord g) by positivity)
  refine (Nat.mul_le_mul_left _ (show 17^(16*ord g) ≤ g^16 by
    rw [mul_comm, pow_mul];exact Nat.pow_le_pow_left (ord_floor hg) _)).trans ?_
  rw [← pow_add]
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem reduce (q : Approx m (u*g) (v*g)) (hg : 0 < g) (hv : 0 < v) (e : u.Coprime v) :
    Primitive (ord (u^2+v^2)) u v := by
  have k := denominator q (dvd_mul_left g v) hg
  have h := q.1
  have a := (ord_spec (by positivity)).mp q.2.2.1
  rw [ord_total hg hv] at a
  have p : 1000000 ≤ ord (u^2+v^2) := by omega
  have d : 17^ord (u^2+v^2) ∣ u^2+v^2 := (ord_spec (by positivity)).mpr le_rfl
  refine ⟨⟨p,d,?_,(save q hg).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,e,?_⟩
  · intro b
    have z : 17 ∣ u^2+v^2 := (dvd_pow_self 17 (by omega)).trans d
    have w := (show Nat.Prime 17 by decide).dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_pow b (by decide : (2:ℕ) ≠ 0))).mp z)
    exact (by decide : ¬ (17:ℕ) ∣ 1) (e.gcd_eq_one ▸ Nat.dvd_gcd w b)
  rw [ord_spec (by positivity)]
  omega
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
theorem normalize (h : Approx m x y) :
    ∃ n u v g, Primitive n u v ∧ 0 < g ∧ x=u*g ∧ y=v*g := by
  obtain ⟨g,u,v,hg,e,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right x h.2.1)
  exact ⟨_,u,v,g,reduce h hg (Nat.pos_of_ne_zero (by
    intro e;have := h.2.1;simp [e] at this)) e,hg,rfl,rfl⟩

theorem Primitive.pos (p : Primitive n u v) : 0 < v := by
  have a := p.1.2.2.1
  exact Nat.pos_of_ne_zero (by intro e;rw [e] at a;exact a (dvd_zero _))

theorem Primitive.exact_ord (p : Primitive n u v) : ord (u^2+v^2) = n := by
  have t := p.pos
  have a := p.2.2
  rw [ord_spec (by positivity)] at a
  have b := (ord_spec (by positivity)).mp p.1.2.1
  omega

theorem classify (p : Primitive n u v) :
    Approx m x y ↔ 1333333 ≤ m ∧ ∃ g : ℕ, 0 < g ∧ x=u*g ∧ y=v*g ∧
      m ≤ n+2*ord g ∧ ((u^2+v^2)^4*v^8)*g^16 ≤ 17^(5*m) := by
  constructor
  · intro h
    obtain ⟨k,a,b,g,t,hg,rfl,rfl⟩ := normalize h
    obtain ⟨rfl,rfl,rfl⟩ := unique p t
    have hv := p.pos
    refine ⟨h.1,g,hg,rfl,rfl,?_,by rw [← price];exact h.2.2.2⟩
    have a := (ord_spec (by positivity)).mp h.2.2.1
    rwa [ord_total hg hv,p.exact_ord] at a
  rintro ⟨hm,g,hg,rfl,rfl,j,l⟩
  have hv := p.pos
  refine ⟨hm,by positivity,?_,by rw [price];exact l⟩
  rwa [ord_spec (by positivity),ord_total hg hv,p.exact_ord]
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
theorem bounded (p : Primitive n u v) (h : Approx m x y) :
    4*n ≤ 5*m ∧ 3*m ≤ 4*n := by
  obtain ⟨_,g,hg,rfl,rfl,t,w⟩ := (classify p).mp h
  have hv := p.pos
  have l := Nat.le_of_dvd (by positivity) p.1.2.1
  have b := (Nat.pow_le_pow_left l 4).trans
    (Nat.le_mul_of_pos_right _ (show 0 < v^8 by positivity))
  have f := (Nat.mul_le_mul b (Nat.pow_le_pow_left (ord_floor hg) 16)).trans w
  rw [← pow_mul,← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1<17)] at f
  omega

theorem eventual :
    ∃ N : ℕ, ∀ m x y : ℕ, N ≤ m → 0 < y → 17^m ∣ x^2+y^2 →
      17^(5*m) < (x^2+y^2)^4*y^8 := by
  by_cases p : ∃ n u v, Primitive n u v
  · obtain ⟨n,u,v,h⟩ := p
    refine ⟨4*n+1333333,?_⟩
    intro m x y hm hy d
    by_contra! w
    have := bounded h (show Approx m x y from ⟨by omega,hy,d,w⟩)
    omega
  refine ⟨1333333,?_⟩
  intro m x y hm hy d
  by_contra! w
  obtain ⟨n,u,v,_,h,_⟩ := normalize (show Approx m x y from ⟨hm,hy,d,w⟩)
  exact p ⟨n,u,v,h⟩

theorem proportional (q : Approx m x y) (h : Approx k z t) : x*t = y*z := by
  obtain ⟨n,u,v,g,p,_,rfl,rfl⟩ := normalize q
  obtain ⟨_,b,_,rfl,rfl,_⟩ := (classify p).mp h
  ring
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
theorem root_rate {u : ℕ} (h : (427413/100000:ℝ)^n < u) :
    17^(101*n) < u^197 := by
  have b : (17:ℝ)^101 ≤ (427413/100000:ℝ)^197 := by norm_num
  have e := (pow_le_pow_left₀ (by positivity) b n).trans_lt
    (by rw [pow_right_comm];exact pow_lt_pow_left₀ h (by positivity) (by decide : (197:ℕ) ≠ 0))
  rw [← pow_mul] at e
  exact_mod_cast e

theorem narrow (p : Primitive n u 1) (s : (427413/100000:ℝ)^n < u) (h : Approx m x y) :
    x = u*y ∧ m ≤ n+2*ord y ∧ 808*n+3152*ord y < 985*m ∧ 591*m < 768*n := by
  obtain ⟨_,g,hg,rfl,rfl,a,w⟩ := (classify p).mp h
  simp only [one_mul,one_pow,mul_one] at w ⊢
  have l : u^8 ≤ (u^2+1)^4 := by
    rw [show u^8 = (u^2)^4 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  have r := Nat.mul_le_mul l (Nat.pow_le_pow_left (ord_floor hg) 16)
  have e := Nat.pow_le_pow_left (r.trans w) 197
  rw [mul_pow,pow_right_comm u,← pow_mul 17 (ord g),← pow_mul 17 (ord g*16),← pow_mul 17 (5*m)] at e
  have b := (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (root_rate s) (by decide : (8:ℕ) ≠ 0))
    (by positivity : 0 < 17^(ord g*16*197))).trans_le e
  rw [← pow_mul,← pow_add,Nat.pow_lt_pow_iff_right (by decide : 1<17)] at b
  exact ⟨trivial,a,by omega,by omega⟩
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
theorem outside (h : Approx m x y) (w : m ≤ 86131979 ∨ ¬ y ∣ x) :
    ∀ k : ℕ, 1<k → OMA.S_oeis_a274721.a k = A034939 k ∨
      OMA.S_oeis_a274721.a k = 5^k-A034939 k := by
  intro k hk
  by_contra bad
  have e : Exception k := ⟨hk,bad⟩
  have t := exception_large e
  obtain ⟨u,p,_,hu⟩ := only_integer e
  obtain ⟨a,_,b,_⟩ := narrow p hu h
  rcases w with w|w
  · omega
  exact w ⟨u,by rw [a,mul_comm]⟩

theorem exceptional_family (e : Exception n) :
    ∃ u, Fourth.InWindow n u ∧ ∀ m x y, Approx m x y ↔
      1333333 ≤ m ∧ 0 < y ∧ x=u*y ∧ m ≤ n+2*ord y ∧ (u^2+1)^4*y^16 ≤ 17^(5*m) := by
  obtain ⟨g,u,p,_⟩ := Fourth.window_iff.mp e
  have b := int_primitive (by omega : 1000000 ≤ n) (p.2.1.trans (limit_spec e.1).1) p.2.2.1 p.2.2.2
  refine ⟨u,p,?_⟩
  intro m x y
  rw [classify b]
  simp only [one_mul,one_pow,mul_one]
  constructor
  · rintro ⟨a,g,h,rfl,rfl,j,s⟩
    exact ⟨a,h,rfl,j,s⟩
  rintro ⟨a,h,rfl,j,s⟩
  exact ⟨a,y,h,rfl,rfl,j,s⟩
end
end OMA.A274721.Directions

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
theorem osc_ne {c : GaussianInt} (sc : c ≠ 0) (r : Rows Q) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n sc))

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : c ≠ 0)
    (hk : K+130=65*Q) (hf : F.natDegree < K) (hg : G.natDegree < K)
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

theorem num_id {c : GaussianInt} (sc : c ≠ 0) (hn : n=256*Q) (r : Rows Q) :
    ι (numerator c r) = ι (den Q c) * osc n c r := by
  have hr := rem_upper r
  have he : 16*E r + 96*Q = remExp r + n*group r.1 := by rw [hn,arg_form]
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr sc
  have hd : ι (J^(96*Q) * (star J)^(160*Q)) = ι (star J)^(spanE Q) * α^(96*Q) := by
    rw [map_mul,map_pow,map_pow,α,div_pow,
      show spanE Q = 160*Q+96*Q by unfold spanE;omega,pow_add]
    field_simp
  rw [den,map_mul,hd]
  simp only [numerator,osc,twist,A₀,mul_pow (-Complex.I),map_neg,map_I,
    ← pow_mul α 16,map_mul,map_pow,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(spanE Q) = ι (star J)^(spanE Q-remExp r) * ι (star J)^(remExp r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^12 = ι c^(12-group r.1) * ι c^group r.1 := by
    rw [← pow_add,Nat.sub_add_cancel (bounds r.1).1.le]
  have key : α^(16*E r) * α^(96*Q) = α^(remExp r) * (α^n)^group r.1 := by
    rw [← pow_add,he,pow_add,pow_mul α n]
  have t : ι J ^ remExp r = α^(remExp r) * ι (star J)^remExp r := by
    rw [α,div_pow]; field_simp
  rw [eq,eq',t]
  field_simp
  linear_combination -(ι (star c)^group r.1) * key

open OMA.A274721.Near (bin poly poly_deg poly_eval poly_inj)
theorem integral_scale {c : GaussianInt} (sc : c ≠ 0) (hk : n = 256*Q)
    (r : Rows Q) (i : Col K) :
    ι (integral Q K c r i) = scaleCol Q c i * grid n Q K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : c ≠ 0)
    (hk : 0 < K ∧ K+130=65*Q) (_hn : n = 256*Q)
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

theorem scale_ne (Q : ℕ) {c : GaussianInt} (sc : c ≠ 0) (i : Col K) :
    scaleCol Q c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den Q _) ≠ 0
    simp only [den,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ pi_ne) (pow_ne_zero _ pibar_ne))
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        sc))

theorem integral_inj {c : GaussianInt} (sc : c ≠ 0)
    (hk : 0 < K ∧ K+130=65*Q) (hn : n = 256*Q)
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
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
open Arc
theorem lower_extra {c : GaussianInt} (sc : c ≠ 0)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : n = 256*Q) :
    ∃ f : Col K ↪ Rows Q, 2^(9*(Q*Q)) ≤ (17^(pay Q) * mag c ^ (394*Q-K)) *
      ‖((grid n Q K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc ⟨by omega,hk⟩ hn)
  obtain ⟨x,hx⟩ := joint_factor hq hk c f (Mass.band Q) (fun _ => 2*Q-260)
    (fun p hp => (Mass.beam p hp).1) (fun p hp =>
      by
        obtain ⟨s,hs⟩ := band_gain (by omega) hk (Mass.beam p hp).2.1 (Mass.beam p hp).2.2 f
        refine ⟨s, le_trans ?_ hs⟩
        exact award_min Q p)
  change _ = common Q K c * (Mass.extra Q : GaussianInt) * x at hx
  rw [mul_assoc] at hx
  have hz : (2:ℝ)^(9*(Q*Q)) ≤ mag (Mass.extra Q : GaussianInt) := by
    unfold mag
    rw [map_natCast,Complex.norm_natCast]
    exact Mass.extra_bound hq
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
  have hx : 128*Q*K = shared Q K + pay Q := by
    rw [shared,Nat.sub_add_cancel]
    unfold pay
    have u := congrArg (fun i => i*Q) hk
    have v := Nat.mul_le_mul_right Q hq
    nlinarith
  rw [den_abs,common_abs,← mul_assoc,mul_pow,← pow_mul (17:ℝ),← pow_mul (mag c),
    hx,pow_add,show 12*K = ((6*K-197*Q)+(7*K-197*Q))+(394*Q-K) by omega,
    pow_add (mag c)]
  ring
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a m0)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
theorem twist_eq (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
    twist n c * ι (J^n*c) = ι (star (J^n*c)) := by
  have hn := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc
  rw [star_mul,star_pow,map_mul,map_mul,map_pow,map_pow,twist,α,div_pow]
  have hp := pi_ne
  have hb := pibar_ne
  field_simp

theorem twist_delta (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
    ‖twist n c - 1‖ * (‖ι J‖^n * ‖ι c‖) = 2 * |((J^n*c).im:ℝ)| := by
  have a : star (J^n*c) - J^n*c = (-2:GaussianInt)*((J^n*c).im:GaussianInt)*I := by
    generalize J^n*c=X
    apply Zsqrtd.ext <;> simp [I]; ring
  have p : (twist n c - 1)*ι (J^n*c) = ι ((-2:GaussianInt)*((J^n*c).im:GaussianInt)*I) := by
    rw [← a,sub_mul,twist_eq _ hc,one_mul,map_sub]
  simpa only [norm_mul,map_mul,map_pow,norm_pow,map_neg,map_ofNat,map_intCast,
    norm_neg,Complex.norm_ofNat,Complex.norm_intCast,map_I,Complex.norm_I,mul_one] using
    congrArg (fun z : ℂ => ‖z‖) p

theorem twist_abs (n : ℕ) {c : GaussianInt} (h : c ≠ 0) : ‖twist n c‖ = 1 := by
  have e : ι (star c) = conj (ι c) := GaussianInt.toComplex_star c
  rw [twist,e,norm_div,Complex.norm_conj,norm_mul,norm_pow,Near.norm_alpha,one_pow,mul_one,
    div_self (norm_ne_zero_iff.mpr ((map_ne_zero_iff ι
      GaussianInt.toComplex_injective).mpr h))]
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a m0)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
def size (n : ℕ) (c : GaussianInt) := |((J^n*c).im:ℝ)|

theorem positive {c : GaussianInt} (h : (J^n*c).im ≠ 0) :
    c ≠ 0 ∧ 1 ≤ size n c := by
  constructor
  · intro e; simp [e] at h
  unfold size
  exact_mod_cast (show (1:ℤ) ≤ |(J^n*c).im| by have := abs_pos.mpr h;omega)

theorem shrink {c : GaussianInt} (h : (J^n*c).im ≠ 0)
    (w : size n c * mag c^4 ≤ (Fourth.B^n)^4) : mag c ≤ Fourth.B^n := by
  have := Fourth.bpos
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  exact (le_mul_of_one_le_left (by unfold mag;positivity) (positive h).2).trans w

theorem near {c : GaussianInt} (sc : c ≠ 0)
    (hr : 400000 ≤ Q) {j : ℕ} (hj : j < 12) :
    ‖twist (256*Q) c ^ j - 1‖ * (Fourth.S^Q * mag c) ≤ size (256*Q) c * Fourth.B^(256*Q) := by
  have := Fourth.spos
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb sc)
  have t := twist_delta (256*Q) sc
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  have r : 0 ≤ size (256*Q) c := abs_nonneg _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(256*Q) by positivity)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (256*Q))
    (Near.diff_pow _ (twist_abs (256*Q) sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(256*Q) * ‖twist (256*Q) c ^ j - 1‖) * (Fourth.S^Q * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ Fourth.S^Q * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (256*Q) c - 1‖ * (‖ι J‖^(256*Q) * ‖ι c‖))) * Fourth.S^Q := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ size (256*Q) c * (22*Fourth.S^Q) := by
      rw [t]
      unfold size at *
      nlinarith [mul_le_mul_of_nonneg_right v (mul_nonneg r (pow_nonneg this.le Q))]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Fourth.base_S hr) r).trans_eq (by ring)
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a m0)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
theorem upper_grid {c : GaussianInt} (sc : (J^(256*Q)*c).im ≠ 0)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q)
    (f : Col K ↪ Rows Q) (hc : size (256*Q) c * mag c^4 ≤ (Fourth.B^(256*Q))^4) :
    ‖((grid (256*Q) Q K c).submatrix f id).det‖ ≤
      Fourth.cost N K Q ((Fourth.B^(256*Q))^5 / (Fourth.S^Q * mag c^5)) := by
  let Y := E ∘ f
  let err (r : Col K) := A₀^Y r * (twist (256*Q) c ^ group (f r).1 - 1)
  have er (r : Col K) : ‖err r‖ ≤ (Fourth.B^(256*Q))^5 / (Fourth.S^Q * mag c^5) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    have p : 0 < mag c := zero_lt_one.trans_le (mag_lb (positive sc).1)
    have := Fourth.spos
    have b := Fourth.bpos
    rw [le_div_iff₀ (by positivity)]
    have a := near (positive sc).1 hq (bounds (f r).1).1
    calc
      _ = (‖twist (256*Q) c ^ group (f r).1 - 1‖ * (Fourth.S^Q * mag c)) * mag c^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a (by positivity)
      _ = size (256*Q) c * mag c^4 * Fourth.B^(256*Q) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Fourth.B^(256*Q))).trans_eq (by ring)
  have eq : (grid (256*Q) Q K c).submatrix f id = m0 Y (fun r => A₀^Y r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,Wide.grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,Wide.osc,err,Y,
        Function.comp_apply]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (positive sc |>.1))
  have sp := Fourth.spos
  have bp := Fourth.bpos
  refine Fourth.det_bound (by positivity) ?_ hq hn hk f rfl
    (fun i => e_bound hn (f i)) er
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (shrink sc hc) 5) (by positivity)
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a m0)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
theorem compare {c : GaussianInt} (sc : (J^(256*Q)*c).im ≠ 0)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q) (hc : size (256*Q) c * mag c^4 ≤ (Fourth.B^(256*Q))^4) :
    2^(9*(Q*Q)) ≤ Fourth.raw N K Q := by
  obtain ⟨f,hf⟩ := lower_extra (n:=256*Q) (positive sc).1 hq hk rfl
  have h := upper_grid sc hq hk hn f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (positive sc |>.1))
  have sp := Fourth.spos
  have hb := Fourth.bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  unfold Fourth.raw Fourth.cost
  rw [show 394*Q-K = (394*Q-6*K)+5*K by omega,pow_add (mag c),pow_add (Fourth.B^(256*Q)),
    div_pow,div_pow,mul_pow (Fourth.S^Q),one_pow,← pow_mul (mag c) 5,← pow_mul (Fourth.B^(256*Q)) 5]
  field_simp
  have h0 := shrink sc hc
  gcongr

theorem exponential {c : GaussianInt} (sc : (J^(256*Q)*c).im ≠ 0)
    (hq : 400000 ≤ Q) : (Fourth.B^(256*Q))^4 < size (256*Q) c * mag c^4 := by
  have hk : 65*Q-130+130=65*Q := by omega
  have hn : 180*Q-1+1=180*Q := by omega
  by_contra! hc
  exact (Fourth.raw_lt hq hk hn).not_ge (compare sc hq hk hn hc)
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a m0)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im ≠ 0)
    (hn : 105000000 < n) :
    (Fourth.G^n)^4 < size n c * mag c^4 := by
  let Q := n/256
  have hr : 400000 ≤ Q := by unfold Q; omega
  have hb : n ≤ 256*Q+255 := by unfold Q; omega
  have he : 256*Q+(n-256*Q) = n := by unfold Q; omega
  have sc' : (J^(256*Q)*(J^(n-256*Q)*c)).im ≠ 0 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have gp : 0 < Fourth.G := by unfold Fourth.G;positivity
  have a := (pow_le_pow_left₀ (by positivity) (Fourth.absorb hr hb) 4).trans_lt
    (exponential sc' hr)
  unfold size at *
  rw [← mul_assoc,← pow_add,he,mag_mul,
    show mag (J^(n-256*Q)) = mag J ^ (n-256*Q) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-256*Q) ≤ 5^255 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ (5^255)^4)
  rw [← mul_pow]
  refine a.trans_le ?_
  rw [mul_pow,mul_left_comm _ (|(↑(J^n*c).im:ℝ)|)]
  gcongr
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a m0)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
theorem gaussian {X : GaussianInt} (hn : 105000000 < n) (d : J^n ∣ X) (h : X.im ≠ 0) :
    ((427413/100000:ℝ)^n)^4 < |(X.im:ℝ)| * mag X^4 := by
  obtain ⟨c,rfl⟩ := d
  have s := mag_floor h hn
  have j : 0 < mag J := zero_lt_one.trans_le (mag_lb (by decide))
  have b : (427413/100000:ℝ) ≤ mag J * Fourth.G := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by unfold Fourth.G;positivity)
    rw [mul_pow,show mag J^2 = 17 from Near.norm_pi]
    unfold Fourth.G
    norm_num
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) b n) 4).trans_lt ?_
  rw [mag_mul,show mag (J^n) = mag J ^ n by simp [mag],mul_pow,mul_pow,mul_pow,
    mul_left_comm (|(↑(J^n*c).im:ℝ)|)]
  exact mul_lt_mul_of_pos_left s (by positivity)

theorem rational {x y : ℕ} (hn : 105000000 < n) (d : 17^n ∣ x^2+y^2) (h : ¬17 ∣ y) :
    ((427413/100000:ℝ)^n)^4 < y * ((x:ℝ)^2+y^2)^2 := by
  obtain ⟨z,hz,hv⟩ := ProductEstimate.orient_fraction (by omega) d h
  let X := (z:GaussianInt)-y*I
  have h1 : X.im = -(y:ℤ) := by simp [X,I]
  have h2 : X.re = z := by simp [X,I]
  have hy : y ≠ 0 := by intro k;rw [k] at h;exact h (dvd_zero _)
  have a : mag X^2 = (x:ℝ)^2+y^2 := by
    rw [BoxGap.cnorm,h1,h2,← hz];simp
  have t := gaussian (X:=X) hn hv (by simp [h1,hy])
  rw [show mag X^4=(mag X^2)^2 by ring,a,h1] at t
  simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast] using t
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Interpolation
open OMA.A274721.Rotation (a_ne cross cross_zero cross_degree A₀ unit_a m0)
open Wide
variable {N K n Q d i h e : ℕ} {y : ℝ}
theorem direction {X : GaussianInt} (a b : ℤ) (hn : 105000000 < n) (d : J^n ∣ X)
    (h : b*X.im ≠ a*X.re) :
    ((427413/100000:ℝ)^n)^4 < |(b:ℝ)*X.im-a*X.re| * ((a:ℝ)^2+b^2)^2 * mag X^4 := by
  let V : GaussianInt := ⟨b,-a⟩
  have w : (V*X).im = b*X.im-a*X.re := by simp [V];ring
  have q : mag V^4 = ((a:ℝ)^2+b^2)^2 := by
    rw [show mag V^4=(mag V^2)^2 by ring,BoxGap.cnorm]
    simp [V,add_comm]
  have t := gaussian hn (dvd_mul_of_dvd_right d V) (by rw [w];exact sub_ne_zero.mpr h)
  rw [w,mag_mul,mul_pow,q,Int.cast_sub,Int.cast_mul,Int.cast_mul,← mul_assoc] at t
  exact t

open Directions
def R : ℝ := 427413/100000

theorem rate (hn : 0 < n) {j : ℕ} (h : (17:ℝ)^(2*n+j) ≤ (R^n)^4) :
    39*j < 2*n := by
  have b : R^156 < (17:ℝ)^80 := by unfold R;norm_num
  have f := (pow_le_pow_left₀ (by positivity) h 39).trans_lt
    (by rw [← pow_mul (R^n),pow_right_comm];exact pow_lt_pow_left₀ b (by unfold R;positivity) hn.ne')
  rw [← pow_mul,← pow_mul,pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<17)] at f
  omega
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Directions
variable {n m k u v g x y j : ℕ}
theorem scale (hg : 0 < g) : (R^(2*ord g))^4 ≤ (g:ℝ)^5 := by
  have h : R^8 ≤ (17:ℝ)^5 := by unfold R;norm_num
  rw [← pow_mul,show 2*ord g*4=8*ord g by ring,pow_mul]
  refine (pow_le_pow_left₀ (by unfold R;positivity) h _).trans ?_
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ord_floor hg) _

theorem unit_den (a : u.Coprime v) (hk : 0 < k)
    (d : 17^k ∣ u^2+v^2) : ¬17 ∣ v := by
  intro b
  have z : 17 ∣ u^2+v^2 := (dvd_pow_self 17 hk.ne').trans d
  have w := (show Nat.Prime 17 by decide).dvd_of_dvd_pow
    ((Nat.dvd_add_left (dvd_pow b (by decide : (2:ℕ) ≠ 0))).mp z)
  exact (by decide : ¬ (17:ℕ) ∣ 1) (a.gcd_eq_one ▸ Nat.dvd_gcd w b)

theorem lift_bound (d : 17^n ∣ (u*g)^2+(v*g)^2)
    (hg : 0 < g) (hv : 0 < v) (a : u.Coprime v) (hn : 105000000+2*ord g < n) :
    (R^n)^4 < ((v*g:ℕ):ℝ) * ((((u*g:ℕ):ℝ))^2+((v*g:ℕ):ℝ)^2)^2 := by
  have t := (ord_spec (by positivity)).mp d
  rw [ord_total hg hv] at t
  have p : 17^(n-2*ord g) ∣ u^2+v^2 := (ord_spec (by positivity)).mpr (by omega)
  have q := rational (by omega) p (unit_den a (by omega) p)
  change (R^(n-2*ord g))^4 < _ at q
  have r : 0 < R := by unfold R; positivity
  have w := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos q (scale hg) (by positivity) (by positivity)
  rw [← mul_pow,← pow_add,Nat.sub_add_cancel (by omega)] at w
  push_cast
  exact w.trans_eq (by ring)
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Directions
variable {n m k u v g x y j : ℕ}
theorem failure_range (hn : 0 < n) (hy : 0 < y) (d : 17^n ∣ x^2+y^2)
    (s : y*((x:ℝ)^2+y^2)^2 ≤ (R^n)^4) :
    ∃ j, 39*j < 2*n ∧ n ≤ 105000000+2*j ∧ 17^j ∣ y := by
  obtain ⟨g,u,v,hg,a,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right x hy)
  have hv := Nat.pos_of_ne_zero (show v ≠ 0 by intro e;simp [e] at hy)
  have t : 17^ord g ∣ v*g := dvd_mul_of_dvd_right ((ord_spec hg).mpr le_rfl) _
  refine ⟨ord g,rate hn (le_trans ?_ s),le_of_not_gt (fun e => s.not_gt (lift_bound d hg hv a e)),t⟩
  rw [add_comm,pow_add,mul_comm 2,pow_mul]
  exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd hy t)
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) d) 2)

theorem all_denominators (hy : 0 < y) (d : 17^n ∣ x^2+y^2)
    (hn : 117000000 ≤ n ∨ y^2 < 17^(n-105000000)) :
    ((427413/100000:ℝ)^n)^4 < y*((x:ℝ)^2+y^2)^2 := by
  have hp : 0 < n := by
    by_contra! w
    have := Nat.pow_le_pow_left (show 1 ≤ y from hy) 2
    simp [show n = 0 by omega] at hn
    omega
  by_contra! w
  obtain ⟨j,h,b,t⟩ := failure_range hp hy d w
  rcases hn with z|z
  · omega
  apply z.not_ge
  have l := Nat.pow_le_pow_left (Nat.le_of_dvd hy t) 2
  rw [← pow_mul] at l
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans l
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.Tenth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
open OMA.A274721.Fourth (charge charged charge_sum charge_zero)
variable {N K n Q d i j h e : ℕ} {A : ℝ}
open ProductEstimate (rebate rebate_le step step_total rebate_total vanish)
set_option maxHeartbeats 3000000 in
theorem lower_bound (Q j : ℕ) (t : ℕ) (e : j < t*Q) (h : 31 ≤ t) (a : t ≤ 39) :
    (match t with
      | 31 => 1463 | 32 => 1330 | 33 => 1197 | 34 => 1064
      | 35 => 798 | 36 => 665 | 37 => 532 | 38 => 399 | _ => 266) * Q ≤
        10*charge Q j := by
  interval_cases t <;> norm_num <;> unfold Fourth.charge Curve.piece <;> split_ifs <;> omega

set_option maxHeartbeats 1400000 in
theorem lower_cost (Q j : ℕ) :
    133*(Q*rebate Q j) ≤ 10*charge Q j := by
  have sm {a : ℕ} (h : a*Q ≤ j) : step Q j a = 0 := if_neg h.not_gt
  have le (a : ℕ) : step Q j a ≤ 1 := by unfold step;split <;> omega
  by_cases h31 : j < 31*Q
  · have h : rebate Q j ≤ 11 := by
      exact rebate_le Q j
    have w := Nat.mul_le_mul_left Q h
    have v : 1463*Q ≤ 10*charge Q j := lower_bound Q j 31 h31 (by decide) (by decide)
    omega
  by_cases h32 : j < 32*Q
  · have h : rebate Q j ≤ 10 := by
      simp only [rebate,sm (not_lt.mp h31)]
      linarith [le 32,le 33,le 34,le 35,le 36,le 37,le 38,le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 1330*Q ≤ 10*charge Q j := lower_bound Q j 32 h32 (by decide) (by decide)
    omega
  by_cases h33 : j < 33*Q
  · have h : rebate Q j ≤ 9 := by
      simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32)]
      linarith [le 33,le 34,le 35,le 36,le 37,le 38,le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 1197*Q ≤ 10*charge Q j := lower_bound Q j 33 h33 (by decide) (by decide)
    omega
  by_cases h34 : j < 34*Q
  · have h : rebate Q j ≤ 8 := by
      simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32),sm (not_lt.mp h33)]
      linarith [le 34,le 35,le 36,le 37,le 38,le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 1064*Q ≤ 10*charge Q j := lower_bound Q j 34 h34 (by decide) (by decide)
    omega
  by_cases h35 : j < 35*Q
  · have h : rebate Q j ≤ 6 := by
      simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32),sm (not_lt.mp h33),sm (not_lt.mp h34)]
      linarith [le 35,le 36,le 37,le 38,le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 798*Q ≤ 10*charge Q j := lower_bound Q j 35 h35 (by decide) (by decide)
    omega
  by_cases h36 : j < 36*Q
  · have h : rebate Q j ≤ 5 := by
      simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32),sm (not_lt.mp h33),sm (not_lt.mp h34),sm (not_lt.mp h35)]
      linarith [le 36,le 37,le 38,le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 665*Q ≤ 10*charge Q j := lower_bound Q j 36 h36 (by decide) (by decide)
    omega
  by_cases h37 : j < 37*Q
  · have h : rebate Q j ≤ 4 := by
      simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32),sm (not_lt.mp h33),sm (not_lt.mp h34),sm (not_lt.mp h35),sm (not_lt.mp h36)]
      linarith [le 37,le 38,le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 532*Q ≤ 10*charge Q j := lower_bound Q j 37 h37 (by decide) (by decide)
    omega
  by_cases h38 : j < 38*Q
  · have h : rebate Q j ≤ 3 := by
      simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32),sm (not_lt.mp h33),sm (not_lt.mp h34),sm (not_lt.mp h35),sm (not_lt.mp h36),sm (not_lt.mp h37)]
      linarith [le 38,le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 399*Q ≤ 10*charge Q j := lower_bound Q j 38 h38 (by decide) (by decide)
    omega
  by_cases h39 : j < 39*Q
  · have h : rebate Q j ≤ 2 := by
      simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32),sm (not_lt.mp h33),sm (not_lt.mp h34),sm (not_lt.mp h35),sm (not_lt.mp h36),sm (not_lt.mp h37),sm (not_lt.mp h38)]
      linarith [le 39]
    have w := Nat.mul_le_mul_left Q h
    have v : 266*Q ≤ 10*charge Q j := lower_bound Q j 39 h39 (by decide) (by decide)
    omega
  simp only [rebate,sm (not_lt.mp h31),sm (not_lt.mp h32),sm (not_lt.mp h33),sm (not_lt.mp h34),sm (not_lt.mp h35),sm (not_lt.mp h36),sm (not_lt.mp h37),sm (not_lt.mp h38),sm (not_lt.mp h39)]
  omega
end
end OMA.A274721.Tenth

namespace OMA.A274721.Tenth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
open OMA.A274721.Fourth (charge charged charge_sum charge_zero)
variable {N K n Q d i j h e : ℕ} {A : ℝ}
open ProductEstimate (rebate rebate_total vanish rebate_le)
open OMA.A274721.Fourth (B bpos)
def ratio (Q : ℕ) (A : ℝ) (j : ℕ) := 2^(charge Q j) / A^(rebate Q j)

theorem ratio_lb (hA : 1 ≤ A) (ht : A ≤ Fourth.B^(256*Q)) (j : ℕ) : 1 ≤ ratio Q A j := by
  have ha : 0 < A := by linarith
  have b : (Fourth.B^256)^10 ≤ 2^133 := by
    refine le_trans (pow_le_pow_left₀ (by have := bpos; positivity)
      (by unfold Fourth.B;norm_num : Fourth.B^256 ≤ 10018) 10) ?_
    exact_mod_cast (show (10018:ℕ)^10 ≤ 2^133 by decide +kernel)
  rw [ratio,le_div_iff₀ (by positivity),one_mul]
  apply le_of_pow_le_pow_left₀ (n:=10) (by decide) (by positivity)
  calc
    _ ≤ ((Fourth.B^(256*Q))^rebate Q j)^10 := by gcongr
    _ ≤ _ := by
      rw [pow_mul Fourth.B,← pow_mul _ Q,← pow_mul, Nat.mul_comm _ 10,pow_mul]
      refine (pow_le_pow_left₀ (by have := bpos; positivity) b _).trans ?_
      rw [← pow_mul,← pow_mul,Nat.mul_comm _ 10]
      exact pow_le_pow_right₀ (by norm_num) (lower_cost _ _)

theorem ratio_all (hq : 400000 ≤ Q) (hA : 1 ≤ A) :
    ∏ j ∈ Finset.range (41*Q), ratio Q A j ≤ (2:ℝ)^(12209*(Q*Q)) / A^(388*Q) := by
  have ha : 0 < A := by linarith
  unfold ratio
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,rebate_total]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (charge_sum hq)) (by positivity)

theorem ratio_total (hq : 400000 ≤ Q) (hA : 1 ≤ A) (ht : A ≤ Fourth.B^(256*Q))
    {g : Pair N K} {E : Col K → ℕ} {err : Col K → ℂ} {s : Pick K N}
    (hne : (first g E err s).det ≠ 0) :
    ∏ h ∈ good s, ratio Q A (pickVal s h) ≤ (2:ℝ)^(12209*(Q*Q)) / A^(388*Q) := by
  let u := (good s).image (pickVal s)
  have e : ∏ h ∈ good s, ratio Q A (pickVal s h) = ∏ i ∈ u, ratio Q A i :=
    (Finset.prod_image (f:=ratio Q A) (unique_j hne)).symm
  rw [e,← Finset.prod_filter_of_ne (p:=fun i => i < 41*Q) (by
    intro i _ h
    by_contra! he
    apply h
    simp [ratio,charge_zero he,vanish he])]
  refine le_trans ?_ (ratio_all hq hA)
  exact Finset.prod_le_prod_of_subset_of_one_le
    (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun i _ => zero_le_one.trans (ratio_lb hA ht i)) (fun i _ _ => ratio_lb hA ht i)

def weight (Q : ℕ) (A D : ℝ) (s : Pick K N) : Col K → ℝ :=
  Sum.elim (fun _ => 1) (fun h => D * if h ∈ good s then ratio Q A (pickVal s h) else 1)

theorem weight_pos {D : ℝ} (hA : 1 ≤ A) (hD : 0 < D) (Q : ℕ) (s : Pick K N) (j : Col K) :
    0 < weight Q A D s j := by
  have ha : 0 < A := by linarith
  cases j <;> simp only [weight,Sum.elim_inl,Sum.elim_inr,ratio]
  · exact one_pos
  · split <;> positivity

theorem weight_total (hq : 400000 ≤ Q) (hA : 1 ≤ A) (ht : A ≤ Fourth.B^(256*Q))
    {D : ℝ} (hD : 0 < D) {g : Pair N K} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} (hne : (first g E err s).det ≠ 0) :
    ∏ j, weight Q A D s j ≤ D^K * (2^(12209*(Q*Q))/A^(388*Q)) := by
  rw [Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact ratio_total hq hA ht hne
end
end OMA.A274721.Tenth

namespace OMA.A274721.Tenth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
open OMA.A274721.Fourth (charge charged charge_sum charge_zero)
variable {N K n Q d i j h e : ℕ} {A : ℝ}
open ProductEstimate (rebate rebate_le)
theorem payment {D : ℝ} (hA : 1 ≤ A) (hD' : A^11 / Fourth.S^Q ≤ D) (i : ℕ) :
    2^(charge Q i)/Fourth.S^Q ≤ D * ratio Q A i := by
  have ha : 0 < A := by linarith
  have hs := Fourth.spos
  unfold ratio
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h : A^(rebate Q i)/Fourth.S^Q ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ hA (rebate_le Q i)) (by positivity)).trans hD'
  rw [div_mul_eq_mul_div,mul_comm (2^(charge Q i)),← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem coefficient {E : Col K → ℕ} {err : Col K → ℂ} (g : Pair N K)
    (hp : 2*K ≤ N) (hfac : g = factors hp)
    {D : ℝ} (hD : 0 < D) (hA : 1 ≤ A) (_ht : A ≤ Fourth.B^(256*Q))
    (hD' : A^11 / Fourth.S^Q ≤ D)
    (hq : 400000 ≤ Q) (hn : N+1 = 180*Q) (hk : K+130=65*Q) (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (t : Take K N) (hne : (second g E err s t).det ≠ 0) (r j : Col K) :
    W N (E r) * ‖second g E err s t r j‖ ≤ Z N * W N (idx j) * weight Q A D s j := by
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
      have hg : h ∈ good s := by simp [good,hs]
      have ht := (unique_i hne).1 _ hg
      simp only [pickVal,hs,Option.elim_some]
      rw [mul_assoc,norm_mul,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (p_bound (hE r) (by omega)) (norm_nonneg _)).trans ?_
      rw [mul_assoc, mul_assoc (Z N)]
      apply mul_le_mul_of_nonneg_left _ z.le
      have hbound : W N (t h).val * ‖g.U (t h) i * g.V i h.val‖ ≤
          W N h.val * (2^(charge Q i.val) / Fourth.S^Q) := by
        rw [hfac]
        exact charged hq hn (by omega) ht (by omega) h.isLt (by omega)
      apply hbound.trans
      apply mul_le_mul_of_nonneg_left _ wh.le
      exact payment hA hD' _
end
end OMA.A274721.Tenth

namespace OMA.A274721.Tenth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
open OMA.A274721.Fourth (charge charged charge_sum charge_zero)
variable {N K n Q d i j h e : ℕ} {A : ℝ}
open OMA.A274721.Wide (Rows E wprod)

theorem inner {Y : Col K → ℕ} {err : Col K → ℂ} (g : Pair N K)
    (hp : 2*K ≤ N) (hfac : g = factors hp)
    {D : ℝ} (hD : 0 < D) (hA : 1 ≤ A) (ht : A ≤ Fourth.B^(256*Q))
    (hD' : A^11 / Fourth.S^Q ≤ D)
    (hq : 400000 ≤ Q) (hn : N+1 = 180*Q) (hk : K+130=65*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g Y err s).det ≠ 0) (t : Take K N) :
    ‖(second g Y err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+260) / 2^(1711*(Q*Q)) * (D^K * (2^(12209*(Q*Q))/A^(388*Q)))) := by
  have ha : 0 < A := by linarith
  have zp' := zp N
  by_cases hne : (second g Y err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g Y err s t) (fun r => Z N / W N (Y r))
    (fun j => W N (idx j) * weight Q A D s j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hp hfac hD hA ht hD' hq hn hk hE herr s t hne r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hq hA ht hD h1)
    (Finset.prod_nonneg fun j _ => (weight_pos hA hD Q s j).le) (by positivity)) (by positivity))
  have b := wprod hn (by omega) hk f
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [he]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ Z N^(2*K))).trans_eq
    (by simp only [Function.comp_apply];ring)

def cost (N K Q : ℕ) (A D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*(N+1-K)+130*N) / 2^(1711*(Q*Q)) * (D^K * (2^(12209*(Q*Q))/A^(388*Q)))))

theorem det_bound {Y : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hA : 1 ≤ A) (ht : A ≤ Fourth.B^(256*Q))
    (hD' : A^11 / Fourth.S^Q ≤ D)
    (hq : 400000 ≤ Q) (hn : N+1 = 180*Q) (hk : K+130=65*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 Y (fun r => A₀^Y r + err r)).det‖ ≤ cost N K Q A D := by
  have ha : 0 < A := by linarith
  let g := factors (show 2*K ≤ N by omega)
  have h (s : Pick K N) : ‖(first g Y err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+260) / 2^(1711*(Q*Q)) * (D^K * (2^(12209*(Q*Q))/A^(388*Q))))) := by
    have := zp N
    by_cases h1 : (first g Y err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g (by omega) rfl hD hA ht hD' hq hn hk f he hE herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+260) = (2:ℝ)^(K*(N+1-K)+130*N)*2^(K*(K-1)) := by
    rw [show 2*K+260 = 2*(K+130) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    have a : K*(N+1-K)+K*(K-1) = K*N := by
      rw [← Nat.mul_add]
      by_cases b : K=0
      · simp [b]
      rw [show N+1-K+(K-1)=N by omega]
    rw [Nat.add_right_comm _ (130*N),a]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)
end
end OMA.A274721.Tenth

namespace OMA.A274721.Tenth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
open OMA.A274721.Fourth (charge charged charge_sum charge_zero)
variable {N K n Q d i j h e : ℕ} {A : ℝ}
open ProductEstimate (height height_lb delta_general twist_unit)
theorem error_product {c : GaussianInt} (hc : c ≠ 0) (hr : 400000 ≤ Q) (hj : j < 12) :
    ‖twist (256*Q) c ^ j - 1‖ * mag c * Fourth.S^Q ≤
      Fourth.B^(256*Q) * height (J^(256*Q)*c) := by
  have hS := Fourth.spos
  have ht := Fourth.bpos
  have hC : 0 < mag c := zero_lt_one.trans_le (mag_lb hc)
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_general (256*Q) hc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow,
    norm_neg,Complex.norm_intCast] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(256*Q) by positivity)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (256*Q))
    (Near.diff_pow _ (twist_unit (256*Q) hc) j) (norm_nonneg _) (by positivity)
  have h := height_lb (J^(256*Q)*c)
  calc
    _ = ((4123/1000:ℝ)^(256*Q) * ‖twist (256*Q) c ^ j - 1‖) * (Fourth.S^Q * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ Fourth.S^Q * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (256*Q) c - 1‖ * (‖ι J‖^(256*Q) * ‖ι c‖))) * Fourth.S^Q := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ (22 * Fourth.S^Q) * height (J^(256*Q)*c) := by
      rw [t,mul_right_comm 22]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have a := le_max_right (1:ℝ) |((J^(256*Q)*c).im:ℝ)|
      unfold height
      nlinarith [abs_nonneg ((J^(256*Q)*c).im:ℝ)]
    _ ≤ _ := by
      rw [← mul_assoc _ (Fourth.B^(256*Q))]
      exact mul_le_mul_of_nonneg_right (Fourth.base_S hr) (by linarith)

theorem adjust (hk : K+130=65*Q) (hA : 1 ≤ A) :
    (A^11/Fourth.S^Q)^K * (2^(12209*(Q*Q))/A^(388*Q)) ≤
      ((1/Fourth.S^Q)^K * 2^(12209*(Q*Q))) * A^(394*Q-K) := by
  have ha : 0 < A := by linarith
  have hs := Fourth.spos
  have t := pow_le_pow_right₀ hA (show 11*K ≤ (394*Q-K)+388*Q by omega)
  rw [pow_add] at t
  rw [div_pow,← pow_mul,div_pow,one_pow]
  field_simp
  rwa [mul_comm (A^(388*Q))]

theorem cost_le (hk : K+130=65*Q) (hA : 1 ≤ A) :
    cost N K Q A (A^11/Fourth.S^Q) ≤ Fourth.cost N K Q (1/Fourth.S^Q) * A^(394*Q-K) := by
  unfold cost Fourth.cost
  rw [mul_assoc _ _ (A^_),mul_assoc _ _ (A^_),mul_assoc _ _ (A^_)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (adjust hk hA) (by positivity)) (by positivity)) (by positivity)
end
end OMA.A274721.Tenth

namespace OMA.A274721.Tenth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
open OMA.A274721.Fourth (charge charged charge_sum charge_zero)
variable {N K n Q d i j h e : ℕ} {A : ℝ}
open ProductEstimate (height height_lb)
open OMA.A274721.Wide (Rows grid E group bounds osc e_bound pay)
theorem upper_grid {c : GaussianInt} (sc : c ≠ 0)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q)
    (f : Col K ↪ Rows Q) (hA : 1 ≤ A) (ht : A ≤ Fourth.B^(256*Q))
    (hc : A * mag c = Fourth.B^(256*Q)) (hh : height (J^(256*Q)*c) ≤ A^10) :
    ‖((grid (256*Q) Q K c).submatrix f id).det‖ ≤
      cost N K Q A (A^11 / Fourth.S^Q) := by
  have hS := Fourth.spos
  have ha : 0 < A := by linarith
  have hp : 0 < mag c := zero_lt_one.trans_le (mag_lb sc)
  let Y := E ∘ f
  let err (r : Col K) := A₀^Y r * (twist (256*Q) c ^ group (f r).1 - 1)
  have er (r : Col K) : ‖err r‖ ≤ A^11 / Fourth.S^Q := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm]
    refine (error_product sc hq (bounds (f r).1).1).trans ?_
    rw [← hc,show A^11=A*A^10 by ring]
    rw [mul_right_comm A (A^10)]
    gcongr
  have eq : (grid (256*Q) Q K c).submatrix f id = m0 Y (fun r => A₀^Y r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,Wide.grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,Wide.osc,err,Y,
        Function.comp_apply]
      ring
  rw [eq]
  exact det_bound (by positivity) hA ht le_rfl hq hn hk f rfl (fun i => e_bound hn (f i)) er

theorem comparison {c : GaussianInt} (sc : c ≠ 0)
    (hq : 400000 ≤ Q) (hk : K+130=65*Q) (hn : N+1=180*Q)
    (hA : 1 ≤ A) (ht : A ≤ Fourth.B^(256*Q))
    (hc : A * mag c = Fourth.B^(256*Q)) (hh : height (J^(256*Q)*c) ≤ A^10) : False := by
  obtain ⟨f,hf⟩ := RationalGrid.lower_extra (n:=256*Q) sc hq hk rfl
  have h := (upper_grid sc hq hk hn f hA ht hc hh).trans (cost_le hk hA)
  have hm : 0 < mag c := zero_lt_one.trans_le (mag_lb sc)
  apply (Fourth.raw_lt hq hk hn).not_ge
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  unfold Fourth.raw
  rw [← hc,mul_pow]
  ring

theorem aligned {c : GaussianInt} (sc : c ≠ 0) (hq : 400000 ≤ Q) :
    (Fourth.B^(256*Q))^10 < mag c ^ 10 * height (J^(256*Q)*c) := by
  have h1 := height_lb (J^(256*Q)*c)
  have h2 := mag_lb sc
  have h0 : 0 < mag c := by linarith
  have bp := Fourth.bpos
  by_contra! t
  have e : mag c ≤ Fourth.B^(256*Q) := le_of_pow_le_pow_left₀ (n:=10)
    (by decide) (by positivity) ((le_mul_of_one_le_right (by positivity) h1).trans t)
  apply comparison (A:=Fourth.B^(256*Q)/mag c) sc hq
    (show 65*Q-130+130=65*Q by omega) (show 180*Q-1+1=180*Q by omega)
  · exact (one_le_div h0).mpr e
  · exact div_le_self (by positivity) h2
  · exact div_mul_cancel₀ _ h0.ne'
  · rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
    exact t
end
end OMA.A274721.Tenth

namespace OMA.A274721.Tenth
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (two expand Index Take left)
open OMA.A274721.Factorial (rowF colF joined)
open OMA.A274721.Curve (Pair factors first second unique_i unique_j step1 step2 atoms)
open OMA.A274721.Fourth (charge charged charge_sum charge_zero)
variable {N K n Q d i j h e : ℕ} {A : ℝ}
open ProductEstimate (height height_lb orient_fraction)
theorem multiplicative {c : GaussianInt} (hc : c ≠ 0) (hn : 105000000 < n) :
    (Fourth.G^n)^10 < mag c^10 * height (J^n*c) := by
  let Q := n/256
  have hr : 400000 ≤ Q := by unfold Q; omega
  have hb : n ≤ 256*Q+255 := by unfold Q; omega
  have he : 256*Q+(n-256*Q) = n := by unfold Q; omega
  have jn : J ≠ 0 := by decide
  have ht := aligned (mul_ne_zero (pow_ne_zero (n-256*Q) jn) hc) hr
  have gp : 0 < Fourth.G := by unfold Fourth.G;norm_num
  have a := lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (Fourth.absorb hr hb) 10) ht
  rw [← mul_assoc (J^_),← pow_add,he,mag_mul,
    show mag (J^(n-256*Q)) = mag J ^ (n-256*Q) by simp [mag],mul_pow,mul_pow,
    mul_assoc] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have h5 : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have hh : 0 < height (J^n*c) := zero_lt_one.trans_le (height_lb _)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (5^255)^10 by positivity)
  refine a.trans_le ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    ((pow_le_pow_left₀ hj h5 _).trans (pow_le_pow_right₀ (by norm_num) (by omega))) _

theorem rational_direction {x y : ℕ} (hn : 105000000 < n)
    (hd : 17^n ∣ x^2+y^2) (hy : ¬17 ∣ y) :
    ((17*Fourth.G^2)^n)^5 < ((x:ℝ)^2+y^2)^5 * y := by
  obtain ⟨z,hz,c,hc⟩ := orient_fraction (by omega) hd hy
  have h : (J^n*c).im = -(y:ℤ) := by rw [← hc];simp [I]
  have h1 : (1:ℝ) ≤ y := by
    exact_mod_cast (show 1 ≤ y from Nat.pos_of_ne_zero (by rintro rfl;exact hy (dvd_zero _)))
  have ne : c ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have magz : mag ((z:GaussianInt)-y*I)^2 = (x:ℝ)^2+y^2 := by
    rw [mag_sq,← hz]
    rw [← Int.cast_natCast (R:=ℝ) z.natAbs,Int.natCast_natAbs,Int.cast_abs,sq_abs]
    simp [Zsqrtd.norm_def,I,sq]
  have he : (x:ℝ)^2+y^2 = 17^n * mag c ^ 2 := by
    rw [← magz,hc,mag_mul,mul_pow,show mag (J^n)=mag J ^ n by simp [mag],
      ← pow_mul,Nat.mul_comm n,pow_mul,show mag J ^ 2 = 17 from Near.norm_pi]
  have t := multiplicative ne hn
  rw [height,h,Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (by positivity),
    max_eq_right h1] at t
  rw [he,mul_pow,mul_pow,mul_pow,mul_assoc,← pow_mul Fourth.G,Nat.mul_comm 2 n,pow_mul,
    ← pow_mul (Fourth.G^n),← pow_mul (mag c)]
  exact mul_lt_mul_of_pos_left t (by positivity)
end
end OMA.A274721.Tenth

namespace OMA.A274721.RationalGrid
noncomputable section
open Directions
variable {n m k u v g x y j : ℕ}
theorem uniform_rate (hn : 0 < n) (h : (17:ℝ)^(5*n+j) ≤ (R^n)^10) :
    39*j < 5*n := by
  have b : R^390 < (17:ℝ)^200 := by
    rw [show 390=78*5 by decide,pow_mul,show 200=40*5 by decide,pow_mul (17:ℝ)]
    exact pow_lt_pow_left₀ (by unfold R;norm_num) (by unfold R;positivity) (by decide)
  have f := (pow_le_pow_left₀ (by positivity) h 39).trans_lt
    (by rw [← pow_mul (R^n),pow_right_comm];exact pow_lt_pow_left₀ b (by unfold R;positivity) hn.ne')
  rw [← pow_mul,← pow_mul,pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<17)] at f
  omega

theorem rational10 (hn : 105000000 < n) (d : 17^n ∣ x^2+y^2) (h : ¬17 ∣ y) :
    (R^n)^10 < y * ((x:ℝ)^2+y^2)^5 := by
  have l : R^2 ≤ 17*Fourth.G^2 := by unfold R Fourth.G;norm_num
  rw [mul_comm (y:ℝ),show (R^n)^10=((R^2)^n)^5 by ring]
  exact (pow_le_pow_left₀ (by unfold R; positivity)
    (pow_le_pow_left₀ (by unfold R; positivity) l n) 5).trans_lt (Tenth.rational_direction hn d h)

theorem scale10 (hg : 0 < g) : (R^(2*ord g))^10 ≤ (g:ℝ)^11 := by
  have h : R^20 ≤ (17:ℝ)^11 := by unfold R;norm_num
  rw [← pow_mul,show 2*ord g*10=20*ord g by ring,pow_mul]
  refine (pow_le_pow_left₀ (by unfold R;positivity) h _).trans ?_
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ord_floor hg) _
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.RationalGrid
noncomputable section
open Directions
variable {n m k u v g x y j : ℕ}
theorem lift_bound10 (d : 17^n ∣ (u*g)^2+(v*g)^2)
    (hg : 0 < g) (hv : 0 < v) (a : u.Coprime v) (hn : 105000000+2*ord g < n) :
    (R^n)^10 < ((v*g:ℕ):ℝ) * ((((u*g:ℕ):ℝ))^2+((v*g:ℕ):ℝ)^2)^5 := by
  have t := (ord_spec (by positivity)).mp d
  rw [ord_total hg hv] at t
  have p : 17^(n-2*ord g) ∣ u^2+v^2 := (ord_spec (by positivity)).mpr (by omega)
  have q := rational10 (by omega) p (unit_den a (by omega) p)
  change (R^(n-2*ord g))^10 < _ at q
  have r : 0 < R := by unfold R; positivity
  have w := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos q (scale10 hg) (by positivity) (by positivity)
  rw [← mul_pow,← pow_add,Nat.sub_add_cancel (by omega)] at w
  push_cast
  exact w.trans_eq (by ring)

theorem failure_range10 (hn : 0 < n) (hy : 0 < y) (d : 17^n ∣ x^2+y^2)
    (s : y*((x:ℝ)^2+y^2)^5 ≤ (R^n)^10) :
    ∃ j, 39*j < 5*n ∧ n ≤ 105000000+2*j ∧ 17^j ∣ y := by
  obtain ⟨g,u,v,hg,a,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right x hy)
  have hv := Nat.pos_of_ne_zero (show v ≠ 0 by intro e;simp [e] at hy)
  have t : 17^ord g ∣ v*g := dvd_mul_of_dvd_right ((ord_spec hg).mpr le_rfl) _
  refine ⟨ord g,uniform_rate hn (le_trans ?_ s),le_of_not_gt (fun e => s.not_gt (lift_bound10 d hg hv a e)),t⟩
  rw [add_comm,pow_add,mul_comm 5,pow_mul]
  exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd hy t)
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) d) 5)

theorem all_denominators10 (hy : 0 < y) (d : 17^n ∣ x^2+y^2)
    (hn : 141300000 ≤ n ∨ y^2 < 17^(n-105000000)) :
    ((427413/100000:ℝ)^n)^10 < y*((x:ℝ)^2+y^2)^5 := by
  have hp : 0 < n := by
    by_contra! w
    have := Nat.pow_le_pow_left (show 1 ≤ y from hy) 2
    simp [show n = 0 by omega] at hn
    omega
  by_contra! w
  obtain ⟨j,h,b,t⟩ := failure_range10 hp hy d w
  rcases hn with z|z
  · omega
  apply z.not_ge
  have l := Nat.pow_le_pow_left (Nat.le_of_dvd hy t) 2
  rw [← pow_mul] at l
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans l
end
end OMA.A274721.RationalGrid

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
def OneTest (x y : ℕ) : Prop :=
  y ∣ x → 1 < ord ((x/y)^2+1) → limit5 (ord ((x/y)^2+1)) ≤ x/y

theorem test_iff (h : Approx m x y) :
    (∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5^n-A034939 n) ↔ OneTest x y := by
  constructor
  · intro sol _ hn
    by_contra! f
    have bad := (exception_iff_short hn).mpr
      ⟨x/y,f,(ord_spec (by positivity)).mpr le_rfl,by rw [ord_spec (by positivity)];omega⟩
    exact bad.2 (sol _ hn)
  intro test n hn
  by_contra bad
  obtain ⟨u,p,s,_⟩ := only_integer (n:=n) ⟨hn,bad⟩
  obtain ⟨_,g,hg,rfl,rfl,_⟩ := (classify p).mp h
  have e : u*g/(1*g) = u := by rw [one_mul,Nat.mul_div_cancel _ hg]
  have w : ord ((u*g/(1*g))^2+1) = n := by rw [e];simpa using p.exact_ord
  have a := test (by rw [one_mul];exact dvd_mul_left _ _) (by rwa [w])
  rw [w,e] at a
  exact s.not_ge a
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
theorem primitive_price (p : Primitive n u v) (hn : 105000000 < n) :
    17^(808*n) < ((u^2+v^2)^4*v^8)^197 := by
  have a := RationalGrid.rational hn p.1.2.1 p.1.2.2.1
  have b : (17:ℝ)^101 ≤ (427413/100000:ℝ)^197 := by norm_num
  have vp : (1:ℝ) ≤ v := by exact_mod_cast p.pos
  have l := (pow_le_pow_left₀ (by positivity) b n)
  rw [pow_right_comm (427413/100000:ℝ)] at l
  have h := (pow_le_pow_left₀ (by positivity) l 4)
  rw [pow_right_comm _ 197] at h
  have q := h.trans_lt (pow_lt_pow_left₀ a (by positivity) (by decide : (197:ℕ) ≠ 0))
  have w := pow_lt_pow_left₀ q (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [← pow_mul 17,← pow_mul 17,← pow_mul 17,show 101*n*4*2=808*n by ring,
    pow_right_comm _ 197,mul_pow _ _ 2,← pow_mul _ 2] at w
  have y := pow_le_pow_right₀ vp (show 2 ≤ 8 by decide)
  rw [mul_comm ((v:ℝ)^2)] at w
  have z := w.trans_le (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left y (by positivity)) 197)
  exact_mod_cast z
end
end OMA.A274721.Directions

namespace OMA.A274721.Directions
noncomputable section
open OMA.S_oeis_a274721 BoxGap Tight
variable {n m j k x y z t u v g : ℕ}
theorem band (p : Primitive n u v) (hn : 105000000 < n) (h : Approx m x y) :
    ∃ g : ℕ, 0 < g ∧ x = u*g ∧ y = v*g ∧ m ≤ n+2*ord g ∧
    808*n+3152*ord g < 985*m ∧ 591*m < 768*n := by
  obtain ⟨_,g,hg,rfl,rfl,a,w⟩ := (classify p).mp h
  have e := Nat.pow_le_pow_left w 197
  have z := Nat.pow_le_pow_left (Nat.pow_le_pow_left (ord_floor hg) 16) 197
  rw [mul_pow] at e
  have d := (Nat.mul_lt_mul_of_pos_right (primitive_price p hn)
    (by positivity : 0 < ((17^ord g)^16)^197)).trans_le
    ((Nat.mul_le_mul_left _ z).trans e)
  rw [← pow_mul 17 (ord g),← pow_mul 17 (ord g*16),← pow_mul 17 (5*m),
    ← pow_add,Nat.pow_lt_pow_iff_right (by decide : 1<17)] at d
  exact ⟨g,hg,rfl,rfl,a,by omega,by omega⟩
end
end OMA.A274721.Directions


/-! ## Conditional part: A274721 from an explicit abc bound (added for this conditional entry) -/


namespace OMA.A274721.Conditional

/-- Copy of `ABC.radical` from `FormalConjectures/Wikipedia/ABC.lean`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The body of `ABC.abc.variants.lt_constant_mul` (FormalConjectures/Wikipedia/ABC.lean) for a
fixed exponent `ε` and a fixed constant `K`: every coprime triple `a + b = c` has
`c < K * rad(abc)^(1+ε)`. -/
def ABCBound (ε K : ℝ) : Prop :=
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ) ^ (1 + ε)

/-- Integer form with exponent `8/5`: `c^5 < K * rad(abc)^8`. -/
def ABC85 (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c ^ 5 < K * radical (a * b * c) ^ 8

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem radical_dvd_of {N M : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ M) :
    radical N ∣ M := by
  unfold radical
  apply Finset.prod_primes_dvd
  · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- The real form with `ε = 3/5` and constant `κ` gives the integer form with any `K ≥ κ^5`. -/
theorem abc85_of_bound {κ : ℝ} {K : ℕ} (h : ABCBound (3 / 5) κ) (hK : κ ^ 5 ≤ K) : ABC85 K := by
  intro a b c ha hb hc hco habc
  have h1 := h a b c ha hb hc hco habc
  set R : ℕ := radical (a * b * c) with hR
  have hRpos : (0 : ℝ) < R := by exact_mod_cast radical_pos _
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hpw : (0 : ℝ) < (R : ℝ) ^ (1 + (3 / 5 : ℝ)) := Real.rpow_pos_of_pos hRpos _
  have hκ : 0 < κ := by
    by_contra hneg
    rw [not_lt] at hneg
    have : κ * (R : ℝ) ^ (1 + (3 / 5 : ℝ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpw.le
    linarith
  have h5 : (c : ℝ) ^ 5 < (κ * (R : ℝ) ^ (1 + (3 / 5 : ℝ))) ^ 5 :=
    pow_lt_pow_left₀ h1 hc0.le (by norm_num)
  have hR8 : ((R : ℝ) ^ (1 + (3 / 5 : ℝ))) ^ 5 = (R : ℝ) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
    norm_num
  rw [mul_pow, hR8] at h5
  have h6 : (c : ℝ) ^ 5 < (K : ℝ) * (R : ℝ) ^ 8 :=
    h5.trans_le (mul_le_mul_of_nonneg_right hK (by positivity))
  exact_mod_cast h6

/-- Core inequality: a root `x < 5^n` of `-1` modulo `17^n` forces
`17^(8n) < 8 * 17^8 * K * 5^(14n)` under `ABC85 K`. -/
theorem core {K n x : ℕ} (h : ABC85 K) (hn : 0 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) (hx : x < 5 ^ n) :
    17 ^ (8 * n) < 8 * 17 ^ 8 * K * 5 ^ (14 * n) := by
  obtain ⟨m, hm⟩ := hd
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · have h17 : 17 ∣ 0 ^ 2 + 1 := ⟨17 ^ (n - 1) * m, by
        rw [hm, ← mul_assoc, ← pow_succ']; congr 2; omega⟩
      norm_num at h17
    · exact h0
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp at hm
    · exact h0
  have hco : ({1, x ^ 2, x ^ 2 + 1} : Set ℕ).Pairwise Nat.Coprime := by
    have hc : Nat.Coprime (x ^ 2) (x ^ 2 + 1) := by simp
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact hc | exact hc.symm | simp
  have h1 := h 1 (x ^ 2) (x ^ 2 + 1) one_pos (by positivity) (by positivity) hco (by ring)
  set R := radical (1 * x ^ 2 * (x ^ 2 + 1)) with hR
  have hdvd : R ∣ 17 * x * m := by
    apply radical_dvd_of
    intro p hp hpd
    rw [one_mul, hm] at hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h2 | h2
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h2) 17) m
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hp.dvd_of_dvd_pow h3) x) m
      · exact Dvd.dvd.mul_left h3 _
  have hRle : R ≤ 17 * x * m := Nat.le_of_dvd (by positivity) hdvd
  have h2 : (x ^ 2 + 1) ^ 5 < K * (17 * x * m) ^ 8 :=
    h1.trans_le (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hRle 8))
  -- multiply by 17^(8n)
  have h3 : (x ^ 2 + 1) ^ 5 * 17 ^ (8 * n) < K * 17 ^ 8 * x ^ 8 * (x ^ 2 + 1) ^ 8 := by
    have e : K * 17 ^ 8 * x ^ 8 * (x ^ 2 + 1) ^ 8 = K * (17 * x * m) ^ 8 * 17 ^ (8 * n) := by
      rw [hm, Nat.mul_comm 8 n, pow_mul]; ring
    rw [e]
    exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)
  have h4 : 17 ^ (8 * n) < K * 17 ^ 8 * x ^ 8 * (x ^ 2 + 1) ^ 3 := by
    have e : K * 17 ^ 8 * x ^ 8 * (x ^ 2 + 1) ^ 8
        = (x ^ 2 + 1) ^ 5 * (K * 17 ^ 8 * x ^ 8 * (x ^ 2 + 1) ^ 3) := by ring
    rw [e] at h3
    exact Nat.lt_of_mul_lt_mul_left h3
  have h5 : (x ^ 2 + 1) ^ 3 ≤ 8 * x ^ 6 := by
    have : x ^ 2 + 1 ≤ 2 * x ^ 2 := by nlinarith
    calc (x ^ 2 + 1) ^ 3 ≤ (2 * x ^ 2) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * x ^ 6 := by ring
  have h6 : x ^ 14 ≤ 5 ^ (14 * n) := by
    rw [Nat.mul_comm 14 n, pow_mul]; exact Nat.pow_le_pow_left hx.le 14
  calc 17 ^ (8 * n) < K * 17 ^ 8 * x ^ 8 * (x ^ 2 + 1) ^ 3 := h4
    _ ≤ K * 17 ^ 8 * x ^ 8 * (8 * x ^ 6) := Nat.mul_le_mul_left _ h5
    _ = 8 * 17 ^ 8 * K * x ^ 14 := by ring
    _ ≤ 8 * 17 ^ 8 * K * 5 ^ (14 * n) := Nat.mul_le_mul_left _ h6

/-- Size comparison: for `n ≥ 18 q` and `8 * 17^8 * K ≤ 10^q`,
`8 * 17^8 * K * 5^(14n) ≤ 17^(8n)`. -/
theorem size {K n q : ℕ} (hq : 18 * q ≤ n) (hK : 8 * 17 ^ 8 * K ≤ 10 ^ q) :
    8 * 17 ^ 8 * K * 5 ^ (14 * n) ≤ 17 ^ (8 * n) := by
  have b1 : 8 * 5 ^ 14 ≤ 7 * 17 ^ 8 := by norm_num
  have b2 : 10 * 7 ^ 18 ≤ 8 ^ 18 := by norm_num
  have c1 : 8 ^ n * 5 ^ (14 * n) ≤ 7 ^ n * 17 ^ (8 * n) := by
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left b1 n
  have c2 : 10 ^ q * 7 ^ n ≤ 8 ^ n := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
    calc 10 ^ q * 7 ^ (18 * q + r) = (10 * 7 ^ 18) ^ q * 7 ^ r := by
          rw [pow_add, pow_mul, mul_pow]; ring
      _ ≤ (8 ^ 18) ^ q * 8 ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_left b2 q) (Nat.pow_le_pow_left (by norm_num) r)
      _ = 8 ^ (18 * q + r) := by rw [pow_add, pow_mul]
  have c3 : 7 ^ n * (8 * 17 ^ 8 * K * 5 ^ (14 * n)) ≤ 7 ^ n * 17 ^ (8 * n) := by
    calc 7 ^ n * (8 * 17 ^ 8 * K * 5 ^ (14 * n))
        = (8 * 17 ^ 8 * K) * 7 ^ n * 5 ^ (14 * n) := by ring
      _ ≤ 10 ^ q * 7 ^ n * 5 ^ (14 * n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
      _ ≤ 8 ^ n * 5 ^ (14 * n) := Nat.mul_le_mul_right _ c2
      _ ≤ 7 ^ n * 17 ^ (8 * n) := c1
  exact Nat.le_of_mul_le_mul_left c3 (by positivity)

/-- No root of `-1` modulo `17^n` below `5^n` once `n > 105000000`, if `K ≤ 10^5000000`. -/
theorem no_root {K n x : ℕ} (h : ABC85 K) (hK : K ≤ 10 ^ 5000000) (hn : 105000000 < n)
    (hd : 17 ^ n ∣ x ^ 2 + 1) : ¬ x < 5 ^ n := by
  intro hx
  have h1 := core h (by omega) hd hx
  have hK' : 8 * 17 ^ 8 * K ≤ 10 ^ 5000011 := by
    calc 8 * 17 ^ 8 * K ≤ 10 ^ 11 * 10 ^ 5000000 := Nat.mul_le_mul (by norm_num) hK
      _ = 10 ^ 5000011 := by rw [← pow_add]
  have h2 := size (n := n) (q := 5000011) (by omega) hK'
  omega


open OMA.S_oeis_a274721 OMA.A274721 OMA.A274721.Fourth in
/-- **A274721 from the integer abc bound `c^5 < K rad(abc)^8`, `K ≤ 10^5000000`.** -/
theorem main_of_abc85 {K : ℕ} (h : ABC85 K) (hK : K ≤ 10 ^ 5000000) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  apply from_window
  intro n x hn hw
  obtain ⟨_, hlt, hd, _⟩ := hw
  exact no_root h hK hn hd (hlt.trans (limit_spec (by omega)).1)

open OMA.S_oeis_a274721 in
/-- **A274721 from abc with `ε = 3/5` and constant `κ ≤ 10^1000000`.** The conclusion is the
statement of `OMA.S_oeis_a274721.main` verbatim; the hypothesis is the body of
`ABC.abc.variants.lt_constant_mul` at `ε = 3/5` with the constant made explicit. -/
theorem main_of_abc {κ : ℝ} (h : ABCBound (3 / 5) κ) (hκ : κ ≤ 10 ^ 1000000) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  have hκ0 : 0 ≤ κ := by
    by_contra hneg
    rw [not_le] at hneg
    have hco : ({1, 1, 2} : Set ℕ).Pairwise Nat.Coprime := by
      intro u hu v hv huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | simp
    have h1 := h 1 1 2 one_pos one_pos two_pos hco rfl
    have hp : (0 : ℝ) ≤ ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ (1 + (3 / 5 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have : κ * ((radical (1 * 1 * 2) : ℕ) : ℝ) ^ (1 + (3 / 5 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le hp
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    linarith
  have hK : κ ^ 5 ≤ ((10 ^ 5000000 : ℕ) : ℝ) := by
    calc κ ^ 5 ≤ ((10 : ℝ) ^ 1000000) ^ 5 := pow_le_pow_left₀ hκ0 hκ 5
      _ = (10 : ℝ) ^ 5000000 := by rw [← pow_mul]
      _ = ((10 ^ 5000000 : ℕ) : ℝ) := (Nat.cast_pow 10 5000000).symm
  exact main_of_abc85 (abc85_of_bound h hK) le_rfl

end OMA.A274721.Conditional

#print axioms OMA.A274721.Conditional.main_of_abc
#print axioms OMA.A274721.Conditional.main_of_abc85
