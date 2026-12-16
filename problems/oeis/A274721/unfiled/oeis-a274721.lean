import OMAStatements.S_oeis_a274721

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


namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def A (k : ℕ) := (J^k).re
def B (k : ℕ) := (J^k).im
def modAt (k : ℕ) (a : ℤ) := a*A k+B k
def proj (a : ℤ) (c : GaussianInt) := ((⟨a,1⟩ : GaussianInt)^7 * c).re

theorem norm_AB (k : ℕ) : A k ^ 2 + B k ^ 2 = (17:ℤ)^k := by
  simpa [A,B,Zsqrtd.norm_def,sq] using norm_power k

theorem neg_i_seven : (-I)^7 = I := by decide +kernel

theorem power_from (n k : ℕ) (hn : 7*k ≤ n) :
    J^n = (J^k)^7 * J^(n-7*k) := by
  rw [← pow_mul, Nat.mul_comm k, ← pow_add,Nat.add_sub_of_le hn]

theorem factor (k : ℕ) (a : ℤ) :
    J^k = -I * (A k : GaussianInt) * ⟨a,1⟩ + I * (modAt k a : GaussianInt) := by
  ext <;> simp [A,B,modAt,I]
  ring


end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem factor_pow (k : ℕ) (a : ℤ) (c : GaussianInt) :
    (modAt k a : GaussianInt) ∣
      (J^k)^7*c - I * (A k : GaussianInt)^7 * ((⟨a,1⟩ : GaussianInt)^7*c) := by
  let z : GaussianInt := -I * (A k : GaussianInt) * ⟨a,1⟩
  have h : (modAt k a : GaussianInt) ∣ J^k-z :=
    ⟨I,by rw [factor k a]; unfold z;ring⟩
  have h1 := dvd_mul_of_dvd_left (h.trans (sub_dvd_pow_sub_pow (J^k) z 7)) c
  unfold z at h1
  rw [mul_pow,mul_pow,neg_i_seven,sub_mul,mul_assoc (I*_)] at h1
  exact h1

theorem proj_mod (h : ((J^k)^7*c).im = -1) (a : ℤ) :
    modAt k a ∣ -(1:ℤ) - A k ^ 7 * proj a c := by
  obtain ⟨u,hu⟩ := factor_pow k a c
  have v := congrArg Zsqrtd.im hu
  rw [← Int.cast_pow] at v
  refine ⟨u.im,?_⟩
  have v1 (t : ℤ) (z : GaussianInt) : (I*(t:GaussianInt)*z).im = t*z.re := by simp [I]
  have v2 (t : ℤ) (z : GaussianInt) : ((t:GaussianInt)*z).im = t*z.im := by simp
  rw [show ∀ z w : GaussianInt, (z-w).im = z.im-w.im by intros; rfl, h, v1,v2] at v
  exact v

theorem cop (h : ((J^k)^7*c).im = -1) : IsCoprime (A k) (B k) := by
  obtain ⟨w,hw⟩ := proj_mod h 0
  simp only [modAt,zero_mul,zero_add] at hw
  exact ⟨-(A k ^ 6 * proj 0 c),-w,by linear_combination hw⟩

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def inv (k : ℕ) (a : ℤ) := (A k).gcdA (B k) - a * (A k).gcdB (B k)

theorem inv_mod (h : IsCoprime (A k) (B k)) (a : ℤ) :
    A k * inv k a ≡ 1 [ZMOD modAt k a] := by
  have g := Int.gcd_eq_gcd_ab (A k) (B k)
  rw [Int.isCoprime_iff_gcd_eq_one.mp h,Int.natCast_one] at g
  apply Int.modEq_iff_dvd.mpr
  exact ⟨(A k).gcdB (B k),by unfold inv modAt;linear_combination g⟩

theorem unique_mod (hb : x*u ≡ 1 [ZMOD b]) (hy : b ∣ -1 - x^7*y) :
    -(u^7) ≡ y [ZMOD b] := by
  have h := hb.pow 7
  rw [mul_pow,one_pow] at h
  have he : x^7*y ≡ -1 [ZMOD b] := Int.modEq_iff_dvd.mpr hy
  calc
    _ = -1 * u^7 := by ring
    _ ≡ x^7*y*u^7 [ZMOD b] := he.symm.mul_right _
    _ = x^7*u^7*y := by ring
    _ ≡ 1*y [ZMOD b] := h.mul_right _
    _ = _ := one_mul _

theorem center_eq (h : x ≡ y [ZMOD b]) (hy : 2*|y| < |b|) :
    x.bmod b.natAbs = y := by
  have hm : x % (b.natAbs:ℤ) = y % (b.natAbs:ℤ) := by
    rw [Int.natCast_natAbs, Int.emod_abs,Int.emod_abs]
    exact h
  rw [Int.bmod_eq_emod,hm,← Int.bmod_eq_emod]
  have hb := Int.natCast_natAbs b
  have h1 := le_abs_self y
  have h2 := neg_le_abs y
  exact Int.bmod_eq_of_le (by omega) (by omega)

def V (k : ℕ) (a : ℤ) := (-(inv k a ^ 7)).bmod (modAt k a).natAbs

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def limit (k : ℕ) := 2^(k/160)
def Range (k n : ℕ) : Prop := 10000 ≤ k ∧ 7*k ≤ n ∧ 50*n ≤ 351*k

theorem limit_pos (hk : 320 ≤ k) : 3 ≤ limit k :=
  le_trans (by decide : 3 ≤ (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) (by omega))

theorem strict : (2:ℤ)^9 * 5^1404 < 17^800 := by decide +kernel

theorem step_size (h : Range k n) :
    (2:ℤ)^(9+14*(k/160)) * 5^(2*n) < 17^(8*k) := by
  obtain ⟨hk,_,hu⟩ := h
  apply lt_of_pow_lt_pow_left₀ 100 (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul (17:ℤ)]
  have ha : (9+14*(k/160))*100 ≤ 9*k := by omega
  have hb : 2*n*100 ≤ 1404*k := by omega
  have p := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ha
  have q := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 5) hb
  refine lt_of_le_of_lt (mul_le_mul p q (by positivity) (by positivity)) ?_
  rw [show 8*k*100=800*k by omega,pow_mul,pow_mul,pow_mul,← mul_pow]
  exact pow_lt_pow_left₀ strict (by positivity) (by omega)

theorem limit_size (h : Range k n) :
    (4:ℤ) * ((limit k : ℤ)^2+1)^7 * 5^(2*n) < 17^(8*k) := by
  have hp : (1:ℤ) ≤ (limit k : ℤ)^2 := by
    exact one_le_pow₀ (by unfold limit;push_cast;exact one_le_pow₀ (by norm_num))
  refine lt_of_le_of_lt ?_ (step_size h)
  have h1 : ((limit k : ℤ)^2 + 1)^7 ≤ (2 * (limit k : ℤ)^2)^7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℤ) ≤ 4)).trans ?_)
    (by positivity)
  unfold limit
  push_cast
  rw [mul_pow,← pow_mul,← pow_mul,show 9+14*(k/160) = 2+7+(k/160*2)*7 by omega,
    pow_add (2:ℤ) (2+7),pow_add]
  norm_num
  exact le_of_eq (by ring)

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def sign (k : ℕ) : ℤ := if 0 ≤ A k*B k then 1 else -1
def slope (k : ℕ) (j : ℤ) := sign k * j

theorem sign_cases (k : ℕ) : sign k = 1 ∨ sign k = -1 := by
  unfold sign
  split <;> simp

theorem slope_sq (k : ℕ) (a : ℤ) : slope k a ^ 2 = a^2 := by
  rcases sign_cases k with h|h <;> simp [slope,h]

theorem slope_pos (k : ℕ) (ha : 1 ≤ a) : 0 ≤ slope k a * A k * B k := by
  unfold slope sign
  split
  next h =>
    rw [one_mul,mul_assoc]
    exact mul_nonneg (by omega) h
  next h =>
    rw [neg_one_mul,neg_mul,neg_mul,mul_assoc]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))

theorem mod_sq (k : ℕ) (ha : 1 ≤ a) :
    (17:ℤ)^k ≤ modAt k (slope k a) ^ 2 := by
  rw [← norm_AB,modAt,add_sq,mul_pow,slope_sq]
  have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ a from ha) (n:=2))
    (sq_nonneg (A k))
  nlinarith [slope_pos k ha]

theorem re_sq (z : GaussianInt) : z.re^2 ≤ z.norm := by
  simp only [Zsqrtd.norm_def]
  nlinarith [sq_nonneg z.im]

theorem pow_norm (z : GaussianInt) (m : ℕ) : (z^m).norm = z.norm^m := by
  induction m with
  | zero => simp [Zsqrtd.norm_def]
  | succ m ih => rw [pow_succ,Zsqrtd.norm_mul,ih,pow_succ]

theorem norm_proj (a : ℤ) (c : GaussianInt) :
    proj a c ^ 2 ≤ (a^2+1)^7*c.norm := by
  have u := re_sq ((⟨a,1⟩:GaussianInt)^7*c)
  have e : (⟨a,1⟩:GaussianInt).norm = a^2+1 := by simp [Zsqrtd.norm_def,sq]
  rw [Zsqrtd.norm_mul,pow_norm,e] at u
  exact u

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def Fits (k n : ℕ) (c : GaussianInt) : Prop :=
  ((J^k)^7*c).im = -1 ∧ (17:ℤ)^(7*k)*c.norm ≤ 5^(2*n)

theorem shrink (h : Short n c) (hn : 1 < n) (hk : 7*k ≤ n) :
    Fits k n (J^(n-7*k)*c) := by
  constructor
  · rw [← mul_assoc,← power_from n k hk]
    exact h.1
  rw [Zsqrtd.norm_mul,norm_power,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  have w := h.2.2.trans (Nat.pow_le_pow_left (limit_spec hn).1.le 2)
  rw [Nat.mul_comm,pow_mul]
  calc
    _ ≤ 17^n * (c.norm.natAbs:ℤ) := mul_le_mul_of_nonneg_left
      (by rw [Int.natCast_natAbs]; exact le_abs_self _) (by positivity)
    _ ≤ _ := by exact_mod_cast w

theorem fits_of_exception (he : Exception n) (hk : 7*k ≤ n) : ∃ c, Fits k n c := by
  obtain ⟨c,h⟩ := (criterion he.1).mp he
  exact ⟨_,shrink h he.1 hk⟩

theorem eq_proj (h : Fits k n c) (hs : 2*|proj a c| < |modAt k a|) :
    V k a = proj a c :=
  center_eq (unique_mod (inv_mod (cop h.1) a) (proj_mod h.1 a)) hs

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem proj_size (h : Range k n) (hc : Fits k n c) (ha : 1 ≤ a) (ha' : a ≤ limit k) :
    4 * proj (slope k a) c ^ 2 < (17:ℤ)^k := by
  have hp := norm_proj (slope k a) c
  rw [slope_sq] at hp
  have hv : 0 ≤ c.norm := le_trans (sq_nonneg _) (re_sq c)
  have ht : (a^2+1)^7 ≤ ((limit k:ℤ)^2 + 1)^7 :=
    pow_le_pow_left₀ (by positivity)
      (add_le_add_left (pow_le_pow_left₀ (by omega) ha' 2) 1) _
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ 17^(7*k))
  rw [← pow_add,show 7*k+k=8*k by omega]
  refine lt_of_le_of_lt ?_ (limit_size h)
  calc
    _ ≤ (17:ℤ)^(7*k)*(4*((a^2+1)^7*c.norm)) := by gcongr
    _ = 4*(a^2+1)^7*(17^(7*k)*c.norm) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hc.2
      (by positivity) (by positivity)

def value (k : ℕ) (a : ℤ) := V k (slope k a)

theorem all_proj (h : Range k n) (hc : Fits k n c) (ha : 1 ≤ a) (ha' : a ≤ limit k) :
    value k a = proj (slope k a) c := by
  apply eq_proj hc
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
  rw [mul_pow,sq_abs,sq_abs]
  exact lt_of_lt_of_le (proj_size h hc ha ha') (mod_sq k ha)

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def oddPart (a : ℤ) := a^7-21*a^5+35*a^3-7*a
def evenPart (a : ℤ) := -7*a^6+35*a^4-21*a^2+1
def form (u v a : ℤ) := oddPart a * u + evenPart a * v

theorem parts (a : ℤ) :
    (⟨a,1⟩ : GaussianInt)^7 = ⟨oddPart a, -evenPart a⟩ := by
  ext <;> simp [pow_succ,oddPart,evenPart] <;> ring

theorem proj_explicit (a : ℤ) (c : GaussianInt) : proj a c = form c.re c.im a := by
  rw [proj,parts]
  simp [form]

theorem sign_form (k : ℕ) (a : ℤ) (c : GaussianInt) :
    proj (slope k a) c = form (sign k*c.re) c.im a := by
  rw [proj_explicit]
  rcases sign_cases k with h|h <;> unfold slope form oddPart evenPart <;> rw [h] <;> ring

theorem one (u v : ℤ) : form u v 1 = 8*u+8*v := by unfold form oddPart evenPart;ring
theorem two (u v : ℤ) : form u v 2 = -278*u+29*v := by unfold form oddPart evenPart;ring
theorem three (u v : ℤ) : form u v 3 = -1992*u-2456*v := by unfold form oddPart evenPart;ring

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem spectrum (h : Range k n) (hc : Fits k n c) (ha : 1 ≤ a) (ha' : a ≤ limit k) :
    value k a = form (sign k * c.re) c.im a :=
  (all_proj h hc ha ha').trans (sign_form _ _ _)

def first (k : ℕ) := 29*value k 1 - 8*value k 2
def second (k : ℕ) := 278*value k 1 + 8*value k 2
def signal (k : ℕ) := 92567*value k 1 +464*value k 2 +307*value k 3

theorem recover (h : Range k n) (hc : Fits k n c) :
    first k = 2456*(sign k*c.re) ∧ second k = 2456*c.im ∧ signal k = 0 := by
  have ht := limit_pos (le_trans (by decide) h.1)
  have t1 := spectrum h hc (a:=1) (by decide) (by omega)
  have t2 := spectrum h hc (a:=2) (by decide) (by omega)
  have t3 := spectrum h hc (a:=3) (by decide) (by omega)
  unfold first second signal
  rw [t1,t2,t3,one,two,three]
  exact ⟨by ring,by ring,by ring⟩

theorem zero_forced (he : Exception n) (h : Range k n) :
    signal k = 0 := by
  obtain ⟨c,hc⟩ := fits_of_exception he h.2.1
  exact (recover h hc).2.2

theorem selected (hn : 105000000 < n) : Range (n/7) n := by unfold Range;omega

theorem from_signal (hs : ∀ k : ℕ, 15000000 ≤ k → signal k ≠ 0) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra hb
  have h : Exception n := ⟨hn,hb⟩
  have hl := exception_large h
  exact hs (n/7) (by omega) (zero_forced h (selected hl))

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem fermat (a : ℤ) : a^7 ≡ a [ZMOD 7] := by
  have h : a ≡ a%7 [ZMOD 7] := by show a%7=(a%7)%7; simp
  refine (h.pow 7).trans (Int.ModEq.trans ?_ h.symm)
  have u : 0 ≤ a%7 := by omega
  have v : a%7 ≤ 6 := by omega
  generalize a%7=b at *
  interval_cases b <;> decide

theorem linear (u v a : ℤ) :
    form u v a ≡ a*u+v [ZMOD 7] := by
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp (fermat a)
  rw [Int.modEq_iff_dvd]
  unfold form oddPart evenPart
  exact ⟨(w+3*a^5-5*a^3+a)*u+(a^6-5*a^4+3*a^2)*v,
    by linear_combination u*hw⟩

theorem delta_two (u v a : ℤ) :
    7 ∣ form u v (a+2) - 2*form u v (a+1) + form u v a := by
  obtain ⟨p,hp⟩ := Int.modEq_iff_dvd.mp (linear u v (a+2))
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp (linear u v (a+1))
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp (linear u v a)
  exact ⟨-p+2*q-r,by linear_combination -hp+2*hq-hr⟩

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def diff (k : ℕ) (a : ℤ) := value k (a+2) - 2 * value k (a+1) + value k a

theorem diff_forced (he : Exception n) (h : Range k n)
    (ha : 1 ≤ a) (ha' : a+2 ≤ limit k) : 7 ∣ diff k a := by
  obtain ⟨c,hc⟩ := fits_of_exception he h.2.1
  rw [diff, spectrum h hc (by omega) ha', spectrum h hc (a:=a+1) (by omega) (by omega),
    spectrum h hc (a:=a) ha (by omega)]
  exact delta_two _ _ _

theorem linear_forced (he : Exception n) (h : Range k n) :
    ∃ u v : ℤ, ∀ a : ℤ, 1 ≤ a → a ≤ limit k → value k a ≡ a*u+v [ZMOD 7] := by
  obtain ⟨c,hc⟩ := fits_of_exception he h.2.1
  refine ⟨sign k*c.re,c.im,fun a l r => ?_⟩
  rw [spectrum h hc l r]
  exact linear _ _ _

theorem from_diff (hs : ∀ k : ℕ, 15000000 ≤ k →
    ∃ a : ℤ, 1 ≤ a ∧ a+2 ≤ limit k ∧ ¬ 7 ∣ diff k a) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra hb
  have h : Exception n := ⟨hn,hb⟩
  have hl := exception_large h
  obtain ⟨a,ha,ha',hd⟩ := hs (n/7) (by omega)
  exact hd (diff_forced h (selected hl) ha ha')

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def modulus (k : ℕ) (j : ℤ) := modAt k (slope k j)

theorem gcd_slope (h : IsCoprime (A k) (B k)) (j r : ℤ) :
    ∃ u v : ℤ, u * modulus k j + v * modulus k (j+r) = r := by
  obtain ⟨s,t,hst⟩ := h
  refine ⟨r*t-sign k*(s-sign k*j*t),sign k*(s-sign k*j*t),?_⟩
  unfold modulus modAt slope
  rcases sign_cases k with hs|hs <;> rw [hs] <;> linear_combination r*hst

def tiles (k : ℕ) (j : ℤ) : ℕ → ℤ
  | 0 => 1
  | d+1 => modulus k j * tiles k (j+1) d

theorem tiles_end (k : ℕ) (j : ℤ) (r : ℕ) :
    tiles k j (r+1) = tiles k j r * modulus k (j+r) := by
  induction r generalizing j with
  | zero => simp [tiles]
  | succ r ih =>
    rw [tiles, ih (j+1), tiles, Nat.cast_succ,
      show j+1+r = j+((r:ℤ)+1) by ring, mul_assoc]

theorem join (h : IsCoprime (A k) (B k)) {j z : ℤ} {r : ℕ}
    (hl : tiles k j r ∣ z) (hr : tiles k (j+1) r ∣ z) :
    tiles k j (r+1) ∣ (r:ℤ)*z := by
  obtain ⟨u,v,hu⟩ := gcd_slope h j r
  rw [← hu,add_mul]
  apply dvd_add
  · rw [tiles,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hr) _
  · rw [tiles_end,mul_assoc, mul_comm (modulus k (j+↑r)) z]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_right hl _) _

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem bmod_mod (x m : ℤ) : x ≡ x.bmod m.natAbs [ZMOD m] := by
  have h : x ≡ x.bmod m.natAbs [ZMOD (m.natAbs:ℤ)] := by
    show x % m.natAbs = x.bmod m.natAbs % m.natAbs
    rw [Int.bmod_emod]
  rw [Int.modEq_iff_dvd,Int.natCast_natAbs,abs_dvd] at h
  exact Int.modEq_iff_dvd.mpr h

theorem mul_V (h : IsCoprime (A k) (B k)) (a : ℤ) :
    A k ^ 7 * V k a ≡ -1 [ZMOD modAt k a] := by
  have hi := (inv_mod h a).pow 7
  rw [mul_pow,one_pow] at hi
  calc
    _ ≡ A k ^ 7 * -(inv k a ^ 7) [ZMOD modAt k a] := (bmod_mod _ _).symm.mul_left _
    _ = -(A k ^ 7 * inv k a ^ 7) := mul_neg _ _
    _ ≡ -1 [ZMOD modAt k a] := hi.neg

theorem residual_mod (h : IsCoprime (A k) (B k)) (ha : V k a = proj a c) :
    modAt k a ∣ ((J^k)^7*c).im + 1 := by
  obtain ⟨u,hu⟩ := factor_pow k a c
  have v := congrArg Zsqrtd.im hu
  rw [← Int.cast_pow] at v
  have v1 (t : ℤ) (z : GaussianInt) : (I*(t:GaussianInt)*z).im = t*z.re := by simp [I]
  have v2 (t : ℤ) (z : GaussianInt) : ((t:GaussianInt)*z).im = t*z.im := by simp
  rw [show ∀ z w : GaussianInt, (z-w).im = z.im-w.im by intros; rfl,v1,v2] at v
  have hb := mul_V h a
  rw [ha,proj] at hb
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp hb
  exact ⟨u.im-w,by linear_combination v-hw⟩

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem many (h : IsCoprime (A k) (B k)) {z : ℤ} (r : ℕ) (x : ℤ)
    (hp : ∀ i : ℤ, x ≤ i → i ≤ x+r → modulus k i ∣ z) :
    tiles k x (r+1) ∣ (r.factorial : ℤ)*z := by
  induction r generalizing x with
  | zero => simpa [tiles] using hp x (by omega) (by omega)
  | succ r ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,mul_assoc]
    apply join h
    · exact ih x fun i hi hi' => hp i hi (by omega)
    · exact ih (x+1) fun i hi hi' => hp i (by omega) (by omega)

theorem tiles_size (k r : ℕ) (hx : 1 ≤ x) :
    (17:ℤ)^(r*k) ≤ tiles k x r ^ 2 := by
  induction r generalizing x with
  | zero => simp [tiles]
  | succ r ih =>
    rw [tiles,mul_pow,Nat.succ_mul,Nat.add_comm,pow_add]
    exact mul_le_mul (mod_sq k hx) (ih (by omega)) (by positivity) (sq_nonneg _)

theorem exact_zero (h : Range k n) (hcop : IsCoprime (A k) (B k))
    (hz : |x| ≤ 2*5^n) (hd : ∀ i : ℤ, 1 ≤ i → i ≤ 8 → modulus k i ∣ x) : x = 0 := by
  have hm : tiles k 1 8 ∣ (5040:ℤ)*x := by
    simpa only [show ((Nat.factorial 7 : ℕ):ℤ) = 5040 by decide,show 7+1=8 by decide] using many hcop 7 1 (z:=x) fun i l u => hd i l (by omega)
  have ht : (5040:ℤ)^2*x^2 < 17^(8*k) := by
    refine lt_of_le_of_lt ?_ (step_size h)
    have hp := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs,mul_pow,← pow_mul,Nat.mul_comm n] at hp
    have hl : 27 ≤ 9+14*(k/160) := by have := h.1; omega
    have hb : (5040:ℤ)^2 * 2^2 ≤ 2^(9+14*(k/160)) :=
      le_trans (by norm_num : (5040:ℤ)^2*2^2 ≤ 2^27) (pow_le_pow_right₀ (by norm_num) hl)
    refine le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  by_contra ne
  have hn := Int.le_of_dvd (by positivity : 0 < (5040*x:ℤ)^2) (pow_dvd_pow_of_dvd hm 2)
  rw [mul_pow] at hn
  exact (not_lt.mpr ((tiles_size k 8 (by decide : (1:ℤ) ≤ 1)).trans hn)) ht

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def guess (k : ℕ) : GaussianInt :=
  ⟨(sign k * first k)/2456,second k/2456⟩

theorem guess_eq (h : Range k n) (hc : Fits k n c) : guess k = c := by
  obtain ⟨h1,h2,_⟩ := recover h hc
  have h3 : sign k*first k = 2456*c.re := by
    rw [h1]
    rcases sign_cases k with hs|hs <;> rw [hs] <;> ring
  unfold guess
  rw [h3,h2,Int.mul_ediv_cancel_left _ (by decide : (2456:ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (2456:ℤ) ≠ 0)]

def Sampled (k : ℕ) (c : GaussianInt) : Prop :=
  IsCoprime (A k) (B k) ∧ ∀ i : ℤ, 1 ≤ i → i ≤ 8 → value k i = proj (slope k i) c

theorem sampled (h : Range k n) (hc : Fits k n c) : Sampled k c := by
  have ht : 8 ≤ limit k :=
    le_trans (by decide : 8 ≤ (2:ℕ)^3)
      (Nat.pow_le_pow_right (by decide) (by have := h.1;omega))
  exact ⟨cop hc.1,fun _ hi hi' => all_proj h hc hi (by omega)⟩

theorem im_sq (z : GaussianInt) : z.im ^ 2 ≤ z.norm := by
  simp only [Zsqrtd.norm_def]
  nlinarith [sq_nonneg z.re]

theorem im_small (hc : (17:ℤ)^(7*k)*c.norm ≤ 5^(2*n)) :
    |((J^k)^7*c).im + 1| ≤ 2 * 5^n := by
  have hi := im_sq ((J^k)^7*c)
  rw [Zsqrtd.norm_mul, pow_norm, norm_power, ← pow_mul (17:ℤ),Nat.mul_comm k] at hi
  have hx : |((J^k)^7*c).im| ≤ 5^n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← pow_mul (5:ℤ),Nat.mul_comm n]
    exact hi.trans hc
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [one_le_pow₀ (by norm_num : (1:ℤ) ≤ 5) (n:=n)])

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

theorem of_samples (h : Range k n) (hs : Sampled k c)
    (hc : (17:ℤ)^(7*k)*c.norm ≤ 5^(2*n)) : Fits k n c := by
  refine ⟨?_,hc⟩
  have hz := exact_zero h hs.1 (im_small hc) (fun i hi hi' =>
    residual_mod hs.1 (hs.2 i hi hi'))
  omega

theorem unique (h : Range k n) {d : GaussianInt} (hc : Fits k n c) (hd : Fits k n d) :
    c = d := (guess_eq h hc).symm.trans (guess_eq h hd)

theorem guess_iff (h : Range k n) :
    (∃ c, Fits k n c) ↔ Sampled k (guess k) ∧ (17:ℤ)^(7*k)*(guess k).norm ≤ 5^(2*n) := by
  constructor
  · rintro ⟨c,hc⟩
    rw [guess_eq h hc]
    exact ⟨sampled h hc,hc.2⟩
  · exact fun ⟨hs,hn⟩ => ⟨_,of_samples h hs hn⟩

theorem norm_left (t : ℕ) (c : GaussianInt) :
    (J^t*c).norm.natAbs = 17^t * c.norm.natAbs := by
  rw [Zsqrtd.norm_mul,norm_power,Int.natAbs_mul,Int.natAbs_pow]
  rfl

theorem transfer (hc : J^(n-7*k)*c = guess k) (hk : 7*k ≤ n) :
    (¬ 17^(n-7*k+1) ∣ (guess k).norm.natAbs ↔ ¬ 17 ∣ c.norm.natAbs) ∧
    17^(7*k)*(guess k).norm.natAbs = 17^n*c.norm.natAbs := by
  rw [← hc,norm_left, pow_succ,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  exact ⟨not_congr (mul_dvd_mul_iff_left (by positivity)),rfl⟩

end
end OMA.A274721.Seventh

namespace OMA.A274721.Seventh
noncomputable section
open OMA.S_oeis_a274721
variable {n k j l : ℕ} {x y a b u v : ℤ} {c : GaussianInt}

def Pass (k n : ℕ) : Prop :=
  Sampled k (guess k) ∧ J^(n-7*k) ∣ guess k ∧
  ¬17^(n-7*k+1) ∣ (guess k).norm.natAbs ∧
  17^(7*k)*(guess k).norm.natAbs ≤ (limit5 n)^2

theorem pass_iff (h : Range k n) : Exception n ↔ Pass k n := by
  have hk := h.2.1
  have hn : 1 < n := by have := h.1;omega
  rw [criterion hn]
  constructor
  · rintro ⟨c,hc⟩
    have u := shrink hc hn hk
    have e := (guess_eq h u).symm
    have t := transfer e hk
    exact ⟨by rw [← e];exact sampled h u,⟨c,e.symm⟩,t.1.mpr hc.2.1,
      t.2.trans_le hc.2.2⟩
  · rintro ⟨hs,⟨c,e⟩,ht,hy⟩
    have t := transfer e.symm hk
    have hc := hy.trans (Nat.pow_le_pow_left (limit_spec hn).1.le 2)
    have hu : (17:ℤ)^(7*k)*(guess k).norm ≤ 5^(2*n) := by
      rw [Nat.mul_comm 2,pow_mul (5:ℤ)]
      have hv : (17:ℤ)^(7*k)*((guess k).norm.natAbs:ℤ) ≤ (5^n)^2 := by exact_mod_cast hc
      rw [GaussianInt.abs_natCast_norm] at hv
      exact hv
    have w := of_samples h hs hu
    refine ⟨c,?_,t.1.mp ht,t.2.symm.trans_le hy⟩
    rw [power_from n k hk,mul_assoc,← e]
    exact w.1

theorem from_samples (hs : ∀ n : ℕ, 105000000 < n → ¬Pass (n/7) n) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra hb
  have h : Exception n := ⟨hn,hb⟩
  have hl := exception_large h
  exact hs n hl ((pass_iff (selected hl)).mp h)

end
end OMA.A274721.Seventh

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def first (k : ℕ) := (J^k).re.natAbs
def other (k : ℕ) := (J^k).im.natAbs
def high (k : ℕ) := max (first k) (other k)
def low (k : ℕ) := min (first k) (other k)

theorem norm17 (k : ℕ) : first k ^ 2 + other k ^ 2 = 17^k := by
  apply Int.ofNat_injective
  simpa [first,other,Zsqrtd.norm_def,sq] using norm_power k

theorem recurrence (k : ℕ) :
    (J^(k+2)).re = 8*(J^(k+1)).re-17*(J^k).re := by
  rw [pow_succ,pow_succ]
  simp [J]
  ring

theorem first_unit (k : ℕ) : ¬17 ∣ first (k+1) := by
  suffices ¬(17:ℤ) ∣ (J^(k+1)).re by
    intro d
    have e : (17:ℤ) ∣ ((J^(k+1)).re.natAbs:ℤ) := by exact_mod_cast d
    rw [Int.natCast_natAbs] at e
    rcases le_total 0 (J^(k+1)).re with h|h
    · exact this (by rwa [abs_of_nonneg h] at e)
    · exact this (by rwa [abs_of_nonpos h,dvd_neg] at e)
  induction k with
  | zero => decide
  | succ k ih =>
    intro t
    rw [recurrence] at t
    have h := dvd_add t (dvd_mul_right (17:ℤ) (J^k).re)
    rw [sub_add_cancel] at h
    exact ih (((show Prime (17:ℤ) by norm_num).dvd_or_dvd h).resolve_left (by decide))

theorem cop (hk : 0<k) : (first k).Coprime (other k) := by
  have d : ¬17 ∣ first k := by obtain _|k:=k;omega;exact first_unit k
  have e := ((show Nat.Prime 17 by decide).coprime_pow_of_not_dvd (m:=k) d).symm
  rw [← norm17] at e
  exact Nat.Coprime.of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
    (by simpa [sq] using e.symm : (first k).Coprime (other k^2))

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def digits (r s : ℕ) : List ℕ :=
  if _hs : s = 0 then [] else (r/s)::digits s (r%s)
termination_by s
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hs)

def pen (r s u v f g : ℕ) : ℕ × ℕ :=
  if _hs : s = 0 ∨ r%s = 0 then (u,v)
  else pen s (r%s) (r/s*u+f) (r/s*v+g) u v
termination_by s
decreasing_by
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => _hs (.inl h)))

structure State (a b r s u v f g : ℕ) : Prop where
  rs : s < r
  pos : 0 < s
  c : r.Coprime s
  left : a = r*u+s*f
  right : b = r*v+s*g
  det : u*g = v*f+1 ∨ v*f = u*g+1

theorem State.change (w : State a b r s u v f g) (e : r%s ≠ 0) :
    State a b s (r%s) (r/s*u+f) (r/s*v+g) u v := by
  refine ⟨Nat.mod_lt _ w.pos,Nat.pos_of_ne_zero e,?_,?_,?_,?_⟩
  · rw [Nat.coprime_comm]
    change Nat.gcd (r%s) s = 1
    rw [← Nat.gcd_rec s r]
    exact w.c.symm
  · rw [w.left]
    nlinarith only [congrArg (fun z => z*u) (Nat.mod_add_div r s)]
  · rw [w.right]
    nlinarith only [congrArg (fun z => z*v) (Nat.mod_add_div r s)]
  · rcases w.det with d|d
    · right; nlinarith
    · left; nlinarith

theorem State.terminal (w : State a b r s u v f g) (h : r%s = 0) : s = 1 := by
  exact Nat.eq_one_of_dvd_one (w.c.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_refl _))

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem arrangement (k : ℕ) :
    high k = first k ∧ low k = other k ∨ high k = other k ∧ low k = first k := by
  unfold high low
  omega

theorem total (k : ℕ) : high k ^ 2 + low k ^ 2 = 17^k := by
  rcases arrangement k with ⟨h,l⟩|⟨h,l⟩ <;> rw [h,l]
  · exact norm17 k
  · rw [add_comm];exact norm17 k

theorem seed (hk : 0<k) :
    0 < low k ∧ low k < high k ∧ (high k).Coprime (low k) := by
  have cp : (high k).Coprime (low k) := by
    rcases arrangement k with ⟨h,l⟩|⟨h,l⟩ <;> rw [h,l]
    · exact cop hk
    · exact (cop hk).symm
  have ord : low k ≤ high k := by unfold low high;omega
  have t := total k
  have h : 2 < (17:ℕ)^k := (show 2<(17:ℕ)^1 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨?_,?_,cp⟩
  · by_contra! l
    have l' : low k = 0 := by omega
    rw [l'] at cp t
    simp at cp
    rw [cp] at t
    norm_num at t
    omega
  · by_contra! l
    have e := le_antisymm l ord
    rw [e] at cp t
    simp at cp
    rw [cp] at t
    norm_num at t
    omega

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def prev (k : ℕ) := pen (high k) (low k) 1 0 0 1
def row (k : ℕ) := digits (high k) (low k)
def len (k : ℕ) := (row k).length
def dot (k : ℕ) := high k * (prev k).1 + low k * (prev k).2
def mass (k : ℕ) := (prev k).1^2+(prev k).2^2

theorem initial (hk : 0 < k) :
    State (high k) (low k) (high k) (low k) 1 0 0 1 :=
  ⟨(seed hk).2.1,(seed hk).1,(seed hk).2.2,by simp,by simp,by decide⟩

theorem State.end_pair (w : State a b r s u v f g) :
    ∃ t i j, State a b t 1 (pen r s u v f g).1 (pen r s u v f g).2 i j := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    by_cases h : r%s = 0
    · rw [pen,dif_pos (.inr h)]
      exact ⟨r,f,g,w.terminal h ▸ w⟩
    · rw [pen,dif_neg (not_or.mpr ⟨w.pos.ne',h⟩)]
      exact ih _ (Nat.mod_lt r w.pos) (w.change h)

theorem State.cross (w : State a b r s u v f g) :
    a*v=b*u+s ∨ b*u=a*v+s := by
  rw [w.left,w.right]
  rcases w.det with d | d
  · right; nlinarith only [congrArg (fun x => s*x) d]
  · left; nlinarith only [congrArg (fun x => s*x) d]

theorem State.norm (w : State a b r s u v f g) :
    (a*u+b*v)^2+s^2 = (a^2+b^2)*(u^2+v^2) := by
  rcases w.cross with h|h
  · nlinarith only [congrArg (fun z => z^2) h,congrArg (fun z => 2*b*u*z) h]
  · nlinarith only [congrArg (fun z => z^2) h,congrArg (fun z => 2*a*v*z) h]

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def score (u v f g : ℕ) : ℝ := 5*(u+v:ℝ)+3*(f+g:ℝ)
def scale : ℝ := 8/5

theorem scale_pos : 0 < scale := by unfold scale;norm_num

theorem step_score (hq : 1 ≤ q) :
    score u v f g * scale ≤ score (q*u+f) (q*v+g) u v := by
  unfold score scale
  push_cast
  have eq : (1:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem State.growth (w : State a b r s u v f g) (h : f+g ≤ u+v) :
    score u v f g * scale^(digits r s).length ≤
      8*scale*((pen r s u v f g).1 + ((pen r s u v f g).2:ℝ)) := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [digits,dif_neg w.pos.ne',List.length_cons,pow_succ',← mul_assoc]
    by_cases e : r%s = 0
    · rw [pen,dif_pos (.inr e),e,digits,dif_pos rfl]
      have hv : (f:ℝ)+g ≤ (u:ℝ)+v := by exact_mod_cast h
      simp only [List.length_nil,pow_zero,mul_one,score,scale]
      linarith
    · rw [pen,dif_neg (not_or.mpr ⟨w.pos.ne',e⟩)]
      have hq := (Nat.le_div_iff_mul_le w.pos).mpr (show 1*s ≤ r by simpa using w.rs.le)
      have hp := scale_pos
      refine (mul_le_mul_of_nonneg_right (step_score hq) (by positivity)).trans
        (ih _ (Nat.mod_lt r w.pos) (w.change e) ?_)
      nlinarith

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem dot_eq (hk : 0 < k) : dot k ^ 2 + 1 = 17^k * mass k := by
  obtain ⟨t,i,j,w⟩ := (initial hk).end_pair
  have a := w.norm
  rw [total,one_pow] at a
  exact a

theorem dot_small (hk : 0 < k) : 2*dot k < 17^k := by
  obtain ⟨t,i,j,w⟩ := (initial hk).end_pair
  change State (high k) (low k) t 1 (prev k).1 (prev k).2 i j at w
  have ht : 2 ≤ t := w.rs
  have hf : 0 < i+j := by
    by_contra! e
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    have u := w.det
    simp [hi,hj] at u
  obtain ⟨hb,h,hc⟩ := seed hk
  have z1 : 2*(prev k).1+i ≤ high k := by
    nlinarith [w.left,Nat.mul_le_mul_right (prev k).1 ht]
  have z2 : 2*(prev k).2+j ≤ low k := by
    nlinarith [w.right,Nat.mul_le_mul_right (prev k).2 ht]
  rw [← total k,dot]
  nlinarith [Nat.mul_le_mul_left (high k) z1,Nat.mul_le_mul_left (low k) z2,
    Nat.mul_pos hb hf]

theorem dot_div (hk : 0 < k) : 17^k ∣ dot k ^ 2 + 1 :=
  ⟨mass k,dot_eq hk⟩

theorem dot_unique (hk : 0 < k) (hd : 17^k ∣ x^2+1) (hx : 2*x < 17^k) :
    dot k = x := by
  by_contra ne
  have ht := dot_small hk
  have h := root_sum (by decide) (by decide) hk (dot_div hk) hd ne (by omega) (by omega)
  omega

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem mass_large (hk : 0 < k) : scale^(2*len k) ≤ 6*(mass k:ℝ) := by
  have h : score 1 0 0 1 * scale ^ len k ≤
      8*scale*((prev k).1 + ((prev k).2:ℝ)) := (initial hk).growth le_rfl
  rw [show score 1 0 0 1 = 8 by norm_num [score]] at h
  have hs := scale_pos
  have t := pow_le_pow_left₀ (by positivity) h 2
  rw [Nat.mul_comm,pow_mul,mass]
  push_cast
  let u : ℝ := (prev k).1
  let v : ℝ := (prev k).2
  have h1 : (scale^len k)^2 ≤ scale^2 * (u+v)^2 := by
    unfold u v; nlinarith only [t]
  refine h1.trans ?_
  change scale^2*(u+v)^2 ≤ 6*(u^2+v^2)
  unfold scale
  nlinarith [sq_nonneg (u-v)]

theorem length_test (hk : 300 ≤ k) (hn : 9*n ≤ 10*k)
    (h : 17^k*scale^(2*t) ≤ 6*(5:ℝ)^(2*n)) : 5*t < 4*k := by
  by_contra! he
  have r : 6^45 < (7/5:ℝ)^k := lt_of_lt_of_le
    (by norm_num : (6:ℝ)^45 < (7/5:ℝ)^250) (pow_le_pow_right₀ (by norm_num) (by omega))
  have b : (7/5:ℝ)*5^100 ≤ 17^45*scale^72 := by unfold scale; norm_num
  have e := pow_le_pow_left₀ (by have := scale_pos;positivity) h 45
  have v := pow_le_pow_left₀ (by positivity) b k
  rw [mul_pow,mul_pow] at v e
  rw [← pow_mul,← pow_mul,← pow_mul] at v e
  apply e.not_gt
  calc
    _ < (7/5:ℝ)^k * 5^(100*k) := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos r
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    _ ≤ _ := v
    _ ≤ _ := by
      rw [Nat.mul_comm 45]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by unfold scale;norm_num)
        (by omega)) (by positivity)

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem twice (hk : 30 ≤ k) (hn : 7*n ≤ 12*k) : 2*5^n < 17^k := by
  apply lt_of_pow_lt_pow_left₀ 7 (by positivity)
  have r : 2^7 < (6/5:ℝ)^k := lt_of_lt_of_le
    (by norm_num : (2:ℝ)^7 < (6/5:ℝ)^30) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h : ((2:ℝ)*5^n)^7 < (17^k)^7 := by
    rw [mul_pow,← pow_mul,← pow_mul (17:ℝ),Nat.mul_comm k]
    calc
      _ < (6/5:ℝ)^k * 5^(n*7) := mul_lt_mul_of_pos_right r (by positivity)
      _ ≤ (6/5:ℝ)^k * 5^(12*k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := by
        rw [pow_mul (5:ℝ),← mul_pow,pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  exact_mod_cast h

theorem locked (e : Exception n) (h : k ≤ n) (hk : 7*n ≤ 12*k) :
    dot k = dot n ∧ mass k = 17^(n-k)*mass n ∧ ¬17 ∣ mass n ∧ dot n < limit5 n := by
  obtain ⟨x,hx,d,u⟩ := (exception_iff_short e.1).mp e
  have hn := exception_large e
  have hm := Nat.mul_le_mul_left 2 (hx.trans (limit_spec e.1).1).le
  obtain rfl := dot_unique (by omega) d (hm.trans_lt (twice (by omega) (by omega)))
  have eq : dot k = dot n := dot_unique (by omega) ((pow_dvd_pow _ h).trans d)
    (hm.trans_lt (twice (by omega) hk))
  refine ⟨eq,?_,?_,hx⟩
  · apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 17^k)
    rw [← dot_eq (by omega),eq,dot_eq (by omega),← mul_assoc,← pow_add,Nat.add_sub_of_le h]
  · intro y
    apply u
    rw [dot_eq (by omega),pow_succ]
    exact mul_dvd_mul (dvd_refl _) y

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem mass_small (e : Exception n) (h : k ≤ n) (hk : 7*n ≤ 12*k) :
    17^k * mass k ≤ 5^(2*n) := by
  have hn := exception_large e
  have a := locked e h hk
  have hx := a.2.2.2.trans (limit_spec e.1).1
  rw [← dot_eq (by omega),a.1,Nat.mul_comm 2,pow_mul]
  exact Nat.pow_lt_pow_left hx (by decide)

theorem short (e : Exception n) (h : k ≤ n) (hk : 9*n ≤ 10*k) : 5*len k < 4*k := by
  have hn := exception_large e
  apply length_test (by omega) hk
  have t : (17:ℝ)^k * mass k ≤ 5^(2*n) := by exact_mod_cast mass_small e h (by omega)
  calc
    _ ≤ (17:ℝ)^k * (6*mass k) :=
      mul_le_mul_of_nonneg_left (mass_large (by omega)) (by positivity)
    _ ≤ _ := by linarith

theorem sparse (hn : 105000000 < n) :
    ∃ r j, 9 ≤ j ∧ j ≤ 17 ∧ 90000000 ≤ j*2^r ∧ j*2^r ≤ n ∧ 9*n ≤ 10*(j*2^r) := by
  let r := Nat.log 2 (n/9)
  have h : 2^r ≤ n/9 := Nat.pow_log_le_self _ (by omega)
  have t : n/9 < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at t
  let j := n/2^r
  have hp : 0 < 2^r := by positivity
  have j1 : 9 ≤ j := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have j2 : j < 18 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have a : j*2^r ≤ n := (Nat.le_div_iff_mul_le hp).mp le_rfl
  have b : n < (j+1)*2^r := (Nat.div_lt_iff_lt_mul hp).mp (by unfold j;omega)
  rw [Nat.add_mul,one_mul] at b
  have := Nat.mul_le_mul_right (2^r) j1
  exact ⟨r,j,j1,by omega,by omega,a,by omega⟩

theorem from_length (hl : ∀ r j : ℕ, 9 ≤ j → j ≤ 17 → 90000000 ≤ j*2^r →
    4*(j*2^r) ≤ 5*len (j*2^r)) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨r,j,l,h,p,t,v⟩ := sparse (exception_large e)
  exact (short e t v).not_ge (hl r j l h p)

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem turn (z : ℤ) (u : ℕ) :
    ∃ p : ℤ, (p:ℝ)^2 = (u:ℝ)^2 ∧ z*p = (z.natAbs:ℤ)*u := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 z with h|h
  · exact ⟨u,by simp,by rw [abs_of_nonneg h]⟩
  · exact ⟨-u,by simp,by rw [abs_of_nonpos h];ring⟩

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def last (r s : ℕ) := (digits r s).getLastD 0
def endDigit (k : ℕ) := last (high k) (low k)

theorem digits_ne (hs : 0 < s) (r : ℕ) : digits r s ≠ [] := by
  rw [digits,dif_neg hs.ne']
  exact List.cons_ne_nil _ _

theorem last_mem (hs : 0 < s) : last r s ∈ digits r s := by
  unfold last
  cases h : digits r s with
  | nil => exact (digits_ne hs r h).elim
  | cons x l => simp [List.getLastD,List.getLast_mem]

theorem last_step (hs : 0 < s) (he : r%s ≠ 0) : last r s = last s (r%s) := by
  unfold last
  rw [digits,dif_neg hs.ne']
  cases h : digits s (r%s) with
  | nil => exact (digits_ne (Nat.pos_of_ne_zero he) s h).elim
  | cons x l => simp [List.getLastD]


end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.final_digit (w : State a b r s u v f g)
    (h : 0 < a*f+b*g) (le : a*f+b*g < a*u+b*v) :
    last r s = (a^2+b^2)/(a*(pen r s u v f g).1+b*(pen r s u v f g).2) := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    by_cases e : r%s = 0
    · have b1 := w.terminal e
      subst s
      rw [pen,dif_pos (Or.inr e)]
      have lt : 0 < a*u+b*v := by omega
      have hi : a^2+b^2 = r*(a*u+b*v)+(a*f+b*g) := by
        nlinarith only [congrArg (fun z => a*z) w.left,congrArg (fun z => b*z) w.right]
      have ld : last r 1 = r := by
        unfold last
        rw [digits,dif_neg (by decide : (1:ℕ) ≠ 0),e,digits,dif_pos rfl]
        simp
      rw [ld,hi]
      apply le_antisymm
      · exact (Nat.le_div_iff_mul_le lt).mpr (by simp)
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul lt).mpr (by rw [Nat.succ_mul];omega))
    · rw [pen,dif_neg (not_or.mpr ⟨w.pos.ne',e⟩),last_step w.pos e]
      refine ih _ (Nat.mod_lt _ w.pos) (w.change e) (by omega) ?_
      have hq := (Nat.le_div_iff_mul_le w.pos).mpr (show 1*s ≤ r by simpa using w.rs.le)
      nlinarith only [h,Nat.mul_le_mul_right (a*u+b*v) hq]

theorem end_eq (hk : 0 < k) : endDigit k = 17^k / dot k := by
  have h := seed hk
  unfold endDigit
  rw [← total]
  exact (initial hk).final_digit (by simpa using h.1) (by simpa using h.2.1)

theorem dot_pos (hk : 0 < k) : 0 < dot k := by
  have h := Nat.le_of_dvd (by positivity) (dot_div hk)
  have t : (17:ℕ)^1 ≤ 17^k := Nat.pow_le_pow_right (by decide) hk
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e] at h
  norm_num at h t
  omega

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem lift_iff (hk : 0 < k) (h : k ≤ n) :
    17^n ∣ dot k ^ 2 + 1 ↔ 17^(n-k) ∣ mass k := by
  rw [dot_eq hk]
  have e : (17:ℕ)^n = 17^k * 17^(n-k) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [e,mul_dvd_mul_iff_left (by positivity)]

theorem exact_iff (hn : 1 < n) (hk : 0 < k) (h : k ≤ n) (hc : 2*5^n < 17^k) :
    Exception n ↔ dot k < limit5 n ∧ 17^(n-k) ∣ mass k ∧ ¬17^(n+1-k) ∣ mass k := by
  rw [exception_iff_short hn,← lift_iff hk h,← lift_iff hk (by omega : k ≤ n+1)]
  constructor
  · rintro ⟨x,l,d,t⟩
    rw [dot_unique hk ((pow_dvd_pow _ h).trans d)
      ((Nat.mul_le_mul_left 2 (l.trans (limit_spec hn).1).le).trans_lt hc)]
    exact ⟨l,d,t⟩
  · rintro ⟨l,d,t⟩
    exact ⟨_,l,d,t⟩

def cut (n : ℕ) := (7*n+11)/12
theorem at_cut (hn : 105000000 < n) :
    Exception n ↔ dot (cut n) < limit5 n ∧ 17^(n-cut n) ∣ mass (cut n) ∧
      ¬17^(n+1-cut n) ∣ mass (cut n) := by
  unfold cut
  exact exact_iff (by omega) (by omega) (by omega) (twice (by omega) (by omega))

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem grow_iff (hk : 0 < k) : 34 ≤ endDigit (k+1) ↔ dot k = dot (k+1) := by
  rw [end_eq (by omega),Nat.le_div_iff_mul_le (dot_pos (by omega)),pow_succ]
  constructor
  · intro h
    have o : Odd ((17:ℕ)^k) := Odd.pow (by decide : Odd (17:ℕ))
    obtain ⟨t,ht⟩ := o
    exact dot_unique hk ((pow_dvd_pow _ (Nat.le_succ _)).trans (dot_div (by omega))) (by omega)
  · intro h
    rw [← h]
    have := dot_small hk
    omega

theorem grows (hk : 0 < k) (h : 34 ≤ endDigit (k+1)) :
    17*endDigit k ≤ endDigit (k+1) ∧ endDigit (k+1) < 17*endDigit k+17 := by
  have e := (grow_iff hk).mp h
  rw [end_eq (by omega : 0 < k+1),end_eq hk,← e,pow_succ]
  have hp := dot_pos hk
  rw [Nat.le_div_iff_mul_le hp,Nat.div_lt_iff_lt_mul hp]
  have a : 17^k / dot k * dot k ≤ 17^k := (Nat.le_div_iff_mul_le hp).mp le_rfl
  have b := (Nat.div_lt_iff_lt_mul hp).mp (show 17^k/dot k < 17^k/dot k + 1 by omega)
  constructor <;> nlinarith

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem run (e : Exception n) (h : k < n) (hk : 7*n ≤ 12*k) :
    34 ≤ endDigit (k+1) ∧ 17 ∣ mass k := by
  have h1 := exception_large e
  obtain ⟨x,y,_⟩ := locked e h.le hk
  have z := (locked e (by omega : k+1 ≤ n) (by omega)).1
  rw [grow_iff (by omega),y]
  exact ⟨x.trans z.symm,dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _⟩

theorem stop (e : Exception n) : endDigit (n+1) < 34 := by
  have h := e.1
  by_contra! t
  have l := (locked e (le_refl n) (by omega)).2.2.1
  apply l
  have d := (lift_iff (by omega : 0<n) (Nat.le_succ n)).mp
    ((grow_iff (by omega)).mp t ▸ dot_div (by omega : 0<n+1) : 17^(n+1) ∣ dot n^2+1)
  simpa using d

theorem double_cover (hn : 105000000 < n) :
    ∃ r j, (j=2 ∨ j=3) ∧ 70000000 ≤ j*2^r ∧ j*2^r ≤ n ∧ 2*n < 3*(j*2^r) := by
  let r := Nat.log 2 (n/2)
  have h : 2^r ≤ n/2 := Nat.pow_log_le_self _ (by omega)
  have t : n/2 < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at t
  by_cases a : 3*2^r ≤ n
  · exact ⟨r,3,.inr rfl,by omega,a,by omega⟩
  · exact ⟨r,2,.inl rfl,by omega,by omega,by omega⟩

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem exceed (h : 2*n < 3*k) : (2:ℝ)*(3/2)^k*5^n ≤ 17^k := by
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  have t : (4:ℝ)*(5^n)^2 ≤ (5^3)^k := by
    rw [← pow_mul,← pow_mul]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)≤5) (by positivity)).trans
      (by rw [← pow_succ'];exact pow_le_pow_right₀ (by norm_num) (by omega))
  rw [mul_pow,mul_pow,← pow_mul _ k 2,Nat.mul_comm k,pow_mul]
  calc
    _ = ((3/2:ℝ)^2)^k*(4*(5^n)^2) := by ring
    _ ≤ ((3/2:ℝ)^2)^k*(5^3)^k := mul_le_mul_of_nonneg_left t (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← pow_mul (17:ℝ),Nat.mul_comm k,pow_mul (17:ℝ)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem high_end (e : Exception n) (h : k ≤ n) (hk : 2*n < 3*k) :
    (3/2:ℝ)^k < endDigit k := by
  have n1 := e.1
  have kp : 0 < k := by omega
  obtain ⟨x,_,_,l⟩ := locked e h (by omega)
  have d : (dot k:ℝ) ≤ (5:ℝ)^n := by
    exact_mod_cast (x ▸ (l.trans (limit_spec n1).1).le : dot k ≤ 5^n)
  have r : (17:ℝ)^k < ((endDigit k:ℝ)+1)*dot k := by
    exact_mod_cast (show 17^k < (endDigit k+1)*dot k by
      rw [end_eq kp];exact (Nat.div_lt_iff_lt_mul (dot_pos kp)).mp (by omega))
  have t := r.trans_le (mul_le_mul_of_nonneg_left d (by positivity))
  have v := lt_of_le_of_lt (exceed hk) t
  have a := lt_of_mul_lt_mul_right v (by positivity)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2) (n:=k)]

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem from_end (hs : ∀ r j : ℕ, j=2 ∨ j=3 → 70000000 ≤ j*2^r →
    (endDigit (j*2^r):ℝ) ≤ (3/2:ℝ)^(j*2^r)) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨r,j,l,h,t,v⟩ := double_cover (exception_large e)
  exact (high_end e t v).not_ge (hs r j l h)

theorem from_run (hs : ∀ n : ℕ, 105000000 < n →
    endDigit (n+1) < 34 → ∃ k, 7*n ≤ 12*k ∧ k < n ∧ endDigit (k+1)<34) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨k,h,l,t⟩ := hs n (exception_large e) (stop e)
  exact t.not_ge (run e l h).1

theorem from_cut (hs : ∀ n : ℕ, 105000000 < n → dot (cut n) < limit5 n →
    17^(n-cut n) ∣ mass (cut n) → 17^(n+1-cut n) ∣ mass (cut n)) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  have l := exception_large e
  obtain ⟨s,d,t⟩ := (at_cut l).mp e
  exact t (hs n l s d)

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem vector (h : first k*v=other k*u+s ∨ other k*u=first k*v+s) :
    ∃ Z : GaussianInt, J^k ∣ Z ∧ Z.im.natAbs = s ∧
      Z.norm = (17:ℤ)^k * ((u:ℤ)^2+v^2) := by
  obtain ⟨p,ep,hp⟩ := turn (J^k).re v
  obtain ⟨q,eq,hq⟩ := turn (J^k).im u
  have e : ((J^k).im*q-(J^k).re*p)^2 = (s:ℤ)^2 := by
    rw [hq,hp]
    change ((other k:ℤ)*u-(first k:ℤ)*v)^2 = _
    rcases h with h|h
    · rw [show (first k:ℤ)*v = other k*u+(s:ℤ) by exact_mod_cast h];ring
    · rw [show (other k:ℤ)*u = first k*v+(s:ℤ) by exact_mod_cast h];ring
  let c : GaussianInt := ⟨q,-p⟩
  refine ⟨J^k*c,dvd_mul_right _ _,?_,?_⟩
  · have t : (J^k*c).im ^ 2 = (s:ℤ)^2 := by
      simp only [c,Zsqrtd.im_mul]
      rw [← e]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with i|i <;> simp [i]
  · rw [Zsqrtd.norm_mul,norm_power]
    congr 1
    have t : q^2 = (u:ℤ)^2 := by exact_mod_cast eq
    have w : p^2 = (v:ℤ)^2 := by exact_mod_cast ep
    simp only [c,Zsqrtd.norm_def]
    linarith

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.vector_eq (w : State (high k) (low k) r s u v f g) :
    ∃ Z : GaussianInt, J^k ∣ Z ∧ Z.im.natAbs = s ∧
      Z.norm = (17:ℤ)^k * ((u:ℤ)^2+v^2) := by
  have h := w.cross
  rcases arrangement k with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at h
  · exact vector h
  · rw [add_comm ((u:ℤ)^2)]
    exact vector h.symm

theorem State.coords (w : State (high k) (low k) r s u v f g)
    {Z : GaussianInt} (hi : Z.im.natAbs=s)
    (hz : Z.norm = (17:ℤ)^k * ((u:ℤ)^2+v^2)) :
    Z.re.natAbs = high k*u+low k*v := by
  have t := w.norm
  rw [total] at t
  have i : Z.re.natAbs^2 + Z.im.natAbs^2 = 17^k*(u^2+v^2) := by
    apply Int.ofNat_injective
    simpa [Zsqrtd.norm_def,sq] using hz
  rw [hi,← t] at i
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel i)

theorem State.sum (w : State (high k) (low k) r s u v f g) :
    17^k = r*(high k*u+low k*v)+s*(high k*f+low k*g) := by
  rw [← total,w.left,w.right]
  ring
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.remainder (w : State (high k) (low k) r s u v f g)
    (h : high k*u+low k*v=s*x) : ∃ t ≤ k, s=17^t := by
  apply (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp
  rw [w.sum,h]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right s x) r) (dvd_mul_right s _)

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.factor (w : State (high k) (low k) r s u v f g)
    (h : high k*u+low k*v=s*x) (hs : s=17^t) (ht : t ≤ k) :
    ∃ B, u^2+v^2=s*B ∧ x=r*B+(u*f+v*g) ∧ x^2+1=17^(k-t)*B ∧
      17^(k-t)=r*(x+(u*f+v*g))+s*(f^2+g^2) := by
  have p := w.pos
  have d : r*(u^2+v^2)+s*(u*f+v*g) = s*x := by
    rw [← h,w.left,w.right];ring
  have div : s ∣ r*(u^2+v^2) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right s (u*f+v*g))).mpr
    rw [d];exact dvd_mul_right _ _
  obtain ⟨B,hb⟩ := w.c.symm.dvd_of_dvd_mul_left div
  have e : s*17^(k-t)=17^k := by rw [hs,← pow_add,Nat.add_sub_of_le ht]
  refine ⟨B,hb,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left p
    rw [← d,hb];ring
  · have a := w.norm
    rw [total,h,hb,← e] at a
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<s^2)
    calc
      _ = (s*x)^2+s^2 := by ring
      _ = _ := by rw [a];ring
  · apply Nat.eq_of_mul_eq_mul_left p
    rw [e,w.sum,h,w.left,w.right]
    ring
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem residual_exp {B H W : ℕ} (hn : 0<n) (hs : s=17^t)
    (h : s<r) (c : r.Coprime s) (ht : t ≤ k)
    (d : 17^n ∣ x^2+1) (e : ¬17^(n+1) ∣ x^2+1)
    (h1 : x=r*B+H) (h2 : x^2+1=17^(k-t)*B)
    (h3 : 17^(k-t)=r*(x+H)+s*W) : t=k-n := by
  have d' : 17 ∣ x^2+1 := (dvd_pow_self 17 hn.ne').trans d
  have nd : ¬17 ∣ x := by
    intro l
    have := (Nat.dvd_add_iff_right (dvd_pow l (by decide : 2 ≠ 0))).mpr d'
    exact (by decide : ¬17 ∣ (1:ℕ)) this
  have l : k-t ≤ n := by
    by_contra! l
    exact e ((pow_dvd_pow 17 l).trans ⟨B,h2⟩)
  by_contra ne
  have pt : 0<t := by omega
  have lk : k-t<n := by omega
  have ds : 17 ∣ s := hs.symm ▸ dvd_pow_self _ pt.ne'
  have cr := Nat.Coprime.of_dvd_left ds c.symm
  have pk : 0<k-t := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,pow_zero] at h3
    have xp : 1 ≤ x := Nat.pos_of_ne_zero (by intro i;exact nd (by rw [i];simp))
    have sp : 0<s := hs.symm ▸ (by positivity : 0<17^t)
    have := Nat.mul_le_mul_left r (show 1 ≤ x+H by omega)
    omega
  have dv : 17 ∣ B := by
    have t' := (pow_dvd_pow 17 lk).trans d
    rw [h2,pow_succ] at t'
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) t'
  have dx : 17 ∣ x+H := by
    apply cr.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ds W)).mpr
    rw [← h3]
    exact dvd_pow_self _ pk.ne'
  apply nd
  apply (by decide : Nat.Coprime 17 2).dvd_of_dvd_mul_left
  rw [show 2*x = r*B+(x+H) by omega]
  exact dvd_add (dvd_mul_of_dvd_right dv r) dx
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem root_scaled (hn : 0<n) (h0 : ¬17 ∣ s) (hx : 17^n ∣ x^2+s^2)
    (hy : 17^n ∣ y^2+s^2) (l : x+y < 17^n) : x=y := by
  have pr : Nat.Prime 17 := by decide
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx (by omega) (Ne.symm hne) (by omega)
  have div : 17^n ∣ (x+y)*(y-x) := by
    rw [show (x+y)*(y-x) = (y^2+s^2)-(x^2+s^2) by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [Nat.add_sub_cancel_left]
      symm
      apply Nat.sub_eq_of_eq_add; ring]
    exact Nat.dvd_sub hy hx
  have no : ¬ 17 ∣ y-x := by
    intro h
    have hs : ¬ 17 ∣ x+y := by
      intro hs
      have h2x := Nat.dvd_sub hs h
      rw [show x+y-(y-x)=2*x by omega] at h2x
      have hpx := (pr.dvd_mul.mp h2x).resolve_left (by decide)
      have hh := Nat.dvd_sub ((dvd_pow_self 17 hn.ne').trans hx)
        (hpx.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
      rw [Nat.add_sub_cancel_left] at hh
      exact h0 (pr.dvd_of_dvd_pow hh)
    have hd := (pr.coprime_pow_of_not_dvd (m:=n) hs).symm.dvd_of_dvd_mul_left div
    exact (not_le_of_gt (by omega : y-x < 17^n)) (Nat.le_of_dvd (by omega) hd)
  have hd := (pr.coprime_pow_of_not_dvd (m:=n) no).symm.dvd_of_dvd_mul_right div
  exact l.not_ge (Nat.le_of_dvd (by omega) hd)
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem descend (hs : 0<s) (ht : s ≤ 17^t) (hx : 17^n ∣ x^2+1)
    (hy : 17^(n+t) ∣ y^2+s^2) (l : y+s*x < 17^n) : y=s*x := by
  induction n generalizing t y s with
  | zero =>
    rw [pow_zero] at l
    omega
  | succ n ih =>
    by_cases d : 17 ∣ s
    · have v : 17 ∣ y := by
        apply (by decide : Nat.Prime 17).dvd_of_dvd_pow (n:=2)
        apply (Nat.dvd_add_iff_left (dvd_pow d (by decide : 2 ≠ 0))).mpr
        exact (dvd_pow_self _ (by omega : n+1+t ≠ 0)).trans hy
      obtain ⟨s,rfl⟩ := d
      obtain ⟨y,rfl⟩ := v
      cases t with
      | zero => rw [pow_zero] at ht;omega
      | succ t =>
        rw [pow_succ'] at ht
        rw [pow_succ'] at l
        rw [mul_assoc] at l
        rw [show n+1+(t+1)=2+(n+t) by omega,pow_add,mul_pow,mul_pow,← mul_add] at hy
        have a := ih (t:=t) (y:=y) (s:=s) (by omega) (by omega)
          ((pow_dvd_pow _ (Nat.le_succ n)).trans hx)
          (Nat.dvd_of_mul_dvd_mul_left (by positivity) hy) (by omega)
        rw [a,mul_assoc]
    · apply root_scaled (by omega) d ((pow_dvd_pow _ (by omega : n+1 ≤ n+1+t)).trans hy) _ l
      rw [show (s*x)^2+s^2 = s^2*(x^2+1) by ring]
      exact dvd_mul_of_dvd_right hx _
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.crossing (w : State a b r s u v f g)
    (h : 0 < a*f+b*g) (l : a*f+b*g < a*u+b*v)
    (ht : 0<t) (hr : t<r) :
    ∃ r' s' u' v' f' g', State a b r' s' u' v' f' g' ∧
      a*f'+b*g' < a*u'+b*v' ∧ t<r' ∧ s'≤t ∧ r'/s' ∈ digits r s := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [digits,dif_neg w.pos.ne']
    by_cases e : s≤t
    · exact ⟨_,_,_,_,_,_,w,l,hr,e,List.mem_cons_self⟩
    have d : r%s ≠ 0 := fun i => e ((w.terminal i).trans_le ht)
    have hq := (Nat.le_div_iff_mul_le w.pos).mpr (show 1*s ≤ r by simpa using w.rs.le)
    have m : a*u+b*v < a*(r/s*u+f)+b*(r/s*v+g) := by
      nlinarith only [h,Nat.mul_le_mul_right (a*u+b*v) hq]
    obtain ⟨r',s',u',v',f',g',w',l',j,i,p⟩ :=
      ih _ (Nat.mod_lt r w.pos) (w.change d) (by omega) m (by omega)
    exact ⟨_,_,_,_,_,_,w',l',j,i,List.mem_cons.mpr (.inr p)⟩
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.at_crossing (w : State (high (n+t)) (low (n+t)) r s u v f g)
    (hn : 0<n) (hr : 17^t < r) (hs : s ≤ 17^t)
    (d : 17^n ∣ x^2+1) (e : ¬17^(n+1) ∣ x^2+1)
    (p : (17^t+1)*17^t*x < 17^n) :
    high (n+t)*u+low (n+t)*v=s*x ∧ s=17^t := by
  let D := high (n+t)*u+low (n+t)*v
  have h : D=s*x := by
    have a := w.norm
    rw [total] at a
    apply descend w.pos hs d ⟨_,a⟩
    have b : (17^t+1)*D ≤ 17^(n+t) := by
      rw [w.sum]
      exact (Nat.mul_le_mul_right D hr).trans (Nat.le_add_right _ _)
    refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le (17^t+1))
    rw [mul_add,add_mul (17^t) 1 (17^n),one_mul]
    have c : (17^t+1)*(s*x)<17^n := by
      rw [← mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.mul_le_mul_left _ hs)) p
    rw [pow_add,mul_comm (17^n)] at b
    exact Nat.add_lt_add_of_le_of_lt b c
  refine ⟨h,?_⟩
  obtain ⟨j,hj,z⟩ := w.remainder h
  obtain ⟨B,_,l1,l2,l3⟩ := w.factor h z hj
  have j1 := residual_exp hn z w.rs w.c hj d e l1 l2 l3
  rwa [show t=j by omega]
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.interval (w : State (high (n+t)) (low (n+t)) r s u v f g)
    (hd : high (n+t)*u+low (n+t)*v=s*x) (hs : s=17^t)
    (l : high (n+t)*f+low (n+t)*g < high (n+t)*u+low (n+t)*v) :
    (r/s)*17^t*x ≤ 17^n ∧ 17^n < (r/s+2)*17^t*x := by
  let F := high (n+t)*f+low (n+t)*g
  have a : 17^n = r*x+F := by
    apply Nat.eq_of_mul_eq_mul_left w.pos
    rw [show s*17^n=17^(n+t) by rw [hs,pow_add,mul_comm],w.sum,hd]
    unfold F;ring
  rw [hd] at l
  have b : r < (r/s+1)*s := (Nat.div_lt_iff_lt_mul w.pos).mp (by omega)
  rw [a,← hs]
  constructor
  · exact (Nat.mul_le_mul_right x (Nat.div_mul_le_self _ _)).trans (Nat.le_add_right _ _)
  · have c := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right x b.le) l
    exact c.trans_eq (by ring)
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem persists (hn : 12 ≤ n) (ht : 5*t ≤ n) (hx : x < 5^n) :
    (17^t+1)*17^t*x < 17^n := by
  have h : 17^t+1 ≤ 2*17^t := by
    have : 0<17^t := by positivity
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ h) hx.le) ?_
  have e : (2:ℝ)^5 < (3/2:ℝ)^n :=
    lt_of_lt_of_le (by norm_num : (2:ℝ)^5 < (3/2:ℝ)^12) (pow_le_pow_right₀ (by norm_num) hn)
  suffices (2*(17:ℝ)^t*17^t*5^n)^5 < (17^n)^5 by
    exact_mod_cast (lt_of_pow_lt_pow_left₀ 5 (by positivity) this)
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,Nat.mul_comm t,← pow_mul (5:ℝ),Nat.mul_comm n]
  have p : (17:ℝ)^(5*t) ≤ 17^n := pow_le_pow_right₀ (by norm_num) ht
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right e (by positivity : (0:ℝ)<17^(5*t))) (by positivity : (0:ℝ)<17^(5*t)))
    (by positivity : (0:ℝ)<5^(5*n))) ?_
  calc
    _ ≤ (3/2:ℝ)^n*17^n*17^n*5^(5*n) := by gcongr
    _ ≤ _ := by
      rw [pow_mul,← mul_pow,← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm n,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem start_above (ht : t<n) : 17^t < high (n+t) := by
  have h : 2*17^t < 17^n := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<17) ht)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have l : low (n+t) ≤ high (n+t) := by unfold low high;omega
  by_contra! e
  have a := Nat.add_le_add (Nat.pow_le_pow_left e 2) (Nat.pow_le_pow_left (l.trans e) 2)
  rw [total,pow_add] at a
  nlinarith only [a,Nat.mul_lt_mul_of_pos_right h (by positivity : 0<17^t)]

theorem through (ht : t<n) :
    ∃ r s u v f g, State (high (n+t)) (low (n+t)) r s u v f g ∧
      high (n+t)*f+low (n+t)*g < high (n+t)*u+low (n+t)*v ∧
      17^t<r ∧ s≤17^t ∧ r/s ∈ row (n+t) := by
  have hp : 0<n+t := by omega
  have p := seed hp
  exact (initial hp).crossing (by simpa using p.1) (by simpa using p.2.1)
    (by positivity) (start_above ht)
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem after_step (hn : 12 ≤ n) (ht : 5*t ≤ n) (hx : x < 5^n)
    (d : 17^n ∣ x^2+1) (e : ¬17^(n+1) ∣ x^2+1) :
    ∃ r u v f g, State (high (n+t)) (low (n+t)) r (17^t) u v f g ∧
      high (n+t)*u+low (n+t)*v=17^t*x ∧ r/17^t ∈ row (n+t) ∧
      (r/17^t)*17^t*x ≤ 17^n ∧ 17^n < (r/17^t+2)*17^t*x := by
  obtain ⟨r,s,u,v,f,g,w,l,hr,hs,m⟩ := through (by omega : t<n)
  obtain ⟨a,b⟩ := w.at_crossing (by omega) hr hs d e (persists hn ht hx)
  have z := w.interval a b l
  subst s
  exact ⟨_,_,_,_,_,w,a,m,z⟩

theorem after (e : Exception n) (ht : 5*t ≤ n) :
    ∃ q ∈ row (n+t), q*17^t*dot n ≤ 17^n ∧ 17^n < (q+2)*17^t*dot n := by
  have hn := exception_large e
  have a := (locked e (le_refl n) (by omega)).2.2
  have b : ¬17^(n+1) ∣ dot n^2+1 := by
    rw [dot_eq (by omega),pow_succ,mul_dvd_mul_iff_left (by positivity)]
    exact a.1
  obtain ⟨r,u,v,f,g,_,_,h,j⟩ := after_step (by omega) ht
    (a.2.trans (limit_spec e.1).1) (dot_div (by omega)) b
  exact ⟨_,h,j⟩
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem pre_cost (hk : 500 ≤ k) (h : 3*n ≤ 5*k) :
    2*(29/25:ℝ)^k*5^n ≤ 17^k := by
  have m : (2:ℝ)^3 ≤ (201/200:ℝ)^k :=
    le_trans (by
      rw [div_pow,le_div_iff₀ (by positivity)]
      exact_mod_cast (show (2:ℕ)^3 *200^500 ≤ 201^500 by decide +kernel) : (2:ℝ)^3 ≤ (201/200:ℝ)^500)
      (pow_le_pow_right₀ (by norm_num) hk)
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,← pow_mul _ k 3,Nat.mul_comm k,pow_mul,
    ← pow_mul (5:ℝ),Nat.mul_comm n]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right m (by positivity))
    (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)).trans ?_
  rw [pow_mul,← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm k,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem pre (e : Exception n) (h : k ≤ n) (hk : 3*n ≤ 5*k) :
    (29/25:ℝ)^k < endDigit k := by
  have n1 := e.1
  have kp : 0 < k := by omega
  obtain ⟨x,_,_,l⟩ := locked e h (by omega)
  have d : (dot k:ℝ) ≤ (5:ℝ)^n := by
    exact_mod_cast (x ▸ (l.trans (limit_spec n1).1).le : dot k ≤ 5^n)
  have r : (17:ℝ)^k < ((endDigit k:ℝ)+1)*dot k := by
    exact_mod_cast (show 17^k < (endDigit k+1)*dot k by
      rw [end_eq kp];exact (Nat.div_lt_iff_lt_mul (dot_pos kp)).mp (by omega))
  have t := r.trans_le (mul_le_mul_of_nonneg_left d (by positivity))
  have v := lt_of_le_of_lt (pre_cost (by have := exception_large e;omega) hk) t
  have a := lt_of_mul_lt_mul_right v (by positivity)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 29/25) (n:=k)]

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem post_cost (hn : 100 ≤ n) (ht : 5*t ≤ n) :
    3*(17/10:ℝ)^(n+t)*17^t*5^n ≤ 17^n := by
  have a : (3:ℝ)^5 ≤ (11/10:ℝ)^n :=
    le_trans (by norm_num : (3:ℝ)^5 ≤ (11/10:ℝ)^100)
      (pow_le_pow_right₀ (by norm_num) hn)
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,mul_pow,← pow_mul _ (n+t),← pow_mul _ t,
    Nat.mul_comm t,← pow_mul (5:ℝ),Nat.mul_comm n]
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤17/10) (by omega : (n+t)*5≤6*n)
  have m := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤17) ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul a l (by positivity)
    (by positivity)) m (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm n,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem post (e : Exception n) (ht : 5*t ≤ n) :
    ∃ q ∈ row (n+t), (17/10:ℝ)^(n+t) < q := by
  have hn := exception_large e
  have h := post_cost (by omega : 100≤n) ht
  obtain ⟨q,l,r,s⟩ := after e ht
  have d : dot n ≤ 5^n := ((locked e (le_refl n) (by omega)).2.2.2.trans (limit_spec e.1).1).le
  have a : (17:ℝ)^n < ((q:ℝ)+2)*17^t*5^n := by
    exact_mod_cast s.trans_le (Nat.mul_le_mul_left _ d)
  have m := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right (h.trans_lt a) (by positivity)) (by positivity)
  refine ⟨q,l,?_⟩
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 17/10) (n:=n+t)]
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem dyadic (e : Exception n) :
    ∃ i : ℕ, 50000000 ≤ 2^i ∧
      ((29/25:ℝ)^(2^i:ℕ) < endDigit (2^i) ∨
       ∃ q ∈ row (2^i), (17/10:ℝ)^(2^i:ℕ) < q) := by
  have hn := exception_large e
  let i := Nat.log 2 n
  have h : 2^i ≤ n := Nat.pow_log_le_self _ (by omega)
  have l : n<2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases a : 3*n ≤ 5*2^i
  · exact ⟨i,by omega,.inl (pre e h a)⟩
  · refine ⟨i+1,by omega,.inr ?_⟩
    have z : 5*(2^(i+1)-n) ≤ n := by rw [pow_succ];omega
    simpa [Nat.add_sub_of_le l.le] using post e z

theorem from_dyadic (hs : ∀ i : ℕ, 50000000 ≤ 2^i →
    (endDigit (2^i):ℝ) ≤ (29/25:ℝ)^(2^i:ℕ) ∧
      ∀ q ∈ row (2^i), (q:ℝ) ≤ (17/10:ℝ)^(2^i:ℕ)) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨i,h,l|⟨q,j,t⟩⟩ := dyadic e
  · exact l.not_ge (hs i h).1
  · exact t.not_ge ((hs i h).2 q j)
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def selected (k r s : ℕ) : ℕ :=
  if _hs : s=0 then 0 else
    max (if s ∣ 17^(k/6) then r/s else 0) (selected k s (r%s))
termination_by s
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hs)

def peak (k : ℕ) := selected k (high k) (low k)

theorem State.scored (k : ℕ) (w : State a b r s u v f g)
    (h : 0 < a*f+b*g) (l : a*f+b*g < a*u+b*v)
    (ht : 0<t) (hr : t<r) :
    ∃ r' s' u' v' f' g', State a b r' s' u' v' f' g' ∧
      a*f'+b*g' < a*u'+b*v' ∧ t<r' ∧ s'≤t ∧ (s' ∣ 17^(k/6) → r'/s' ≤ selected k r s) := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [selected,dif_neg w.pos.ne']
    by_cases e : s≤t
    · refine ⟨_,_,_,_,_,_,w,l,hr,e,?_⟩
      intro d
      rw [if_pos d]
      exact le_max_left _ _
    have d : r%s ≠ 0 := fun i => e ((w.terminal i).trans_le ht)
    have hq := (Nat.le_div_iff_mul_le w.pos).mpr (show 1*s ≤ r by simpa using w.rs.le)
    have m : a*u+b*v < a*(r/s*u+f)+b*(r/s*v+g) := by
      nlinarith only [h,Nat.mul_le_mul_right (a*u+b*v) hq]
    obtain ⟨r',s',u',v',f',g',w',l',j,i,p⟩ :=
      ih _ (Nat.mod_lt r w.pos) (w.change d) (by omega) m (by omega)
    exact ⟨_,_,_,_,_,_,w',l',j,i,fun i => (p i).trans (le_max_right _ _)⟩
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem following (e : Exception n) (ht : 5*t ≤ n) :
    (17/10:ℝ)^(n+t) < peak (n+t) := by
  have hn := exception_large e
  have a := (locked e (le_refl n) (by omega)).2.2
  have b : ¬17^(n+1) ∣ dot n^2+1 := by
    rw [dot_eq (by omega),pow_succ,mul_dvd_mul_iff_left (by positivity)]
    exact a.1
  have hp : 0<n+t := by omega
  have p := seed hp
  obtain ⟨r,s,u,v,f,g,w,l,hr,hs,m⟩ := (initial hp).scored (n+t)
    (by simpa using p.1) (by simpa using p.2.1)
    (by positivity : 0<17^t) (start_above (by omega : t<n))
  obtain ⟨hx,he⟩ := w.at_crossing (by omega) hr hs (dot_div (by omega)) b
    (persists (by omega) ht (a.2.trans (limit_spec e.1).1))
  have i : r/s ≤ peak (n+t) := m (by rw [he];exact pow_dvd_pow _ (by omega))
  have j := (w.interval hx he l).2
  apply lt_of_lt_of_le _ (by exact_mod_cast i : ((r/s:ℕ):ℝ) ≤ peak (n+t))
  have h := post_cost (by omega : 100≤n) ht
  have d : dot n ≤ 5^n := ((locked e (le_refl n) (by omega)).2.2.2.trans (limit_spec e.1).1).le
  have a : (17:ℝ)^n < (((r/s:ℕ):ℝ)+2)*17^t*5^n := by
    exact_mod_cast j.trans_le (Nat.mul_le_mul_left _ d)
  have m := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right (h.trans_lt a) (by positivity)) (by positivity)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 17/10) (n:=n+t)]
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem binary_pre (k : ℕ) : (2:ℝ)^(k/5) ≤ (29/25:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul (29/25:ℝ),Nat.mul_comm k 5,pow_mul (29/25:ℝ)]
  exact (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self k 5)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) k)

theorem binary_post (k : ℕ) : (2:ℝ)^(3*k/4) ≤ (17/10:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul (17/10:ℝ),Nat.mul_comm k 4,pow_mul (17/10:ℝ)]
  refine (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self (3*k) 4)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem from_sparse_rows (hs : ∀ i : ℕ, 50000000 ≤ 2^i →
    endDigit (2^i) ≤ 2^(2^i/5:ℕ) ∧ peak (2^i) ≤ 2^(3*2^i/4:ℕ)) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  have hn' := exception_large e
  let i := Nat.log 2 n
  have h : 2^i ≤ n := Nat.pow_log_le_self _ (by omega)
  have l : n<2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases a : 3*n ≤ 5*2^i
  · apply (pre e h a).not_ge
    exact le_trans (by exact_mod_cast (hs i (by omega)).1) (binary_pre _)
  · have z : 5*(2^(i+1)-n) ≤ n := by rw [pow_succ];omega
    have j := following e z
    rw [Nat.add_sub_of_le l.le] at j
    apply j.not_ge
    exact le_trans (by exact_mod_cast (hs (i+1) (by omega)).2) (binary_post _)
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def orbit : ℕ → ℤ × ℤ
  | 0 => (4,1)
  | i+1 => let z := orbit i
           (z.1^2-z.2^2,2*z.1*z.2)

theorem orbit_eq (i : ℕ) :
    orbit i = ((J^(2^i:ℕ)).re,(J^(2^i:ℕ)).im) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [orbit,ih,pow_succ (2:ℕ) i,pow_mul J,sq (J^(2^i:ℕ))]
    apply Prod.ext <;> simp <;> ring

def testRow (i : ℕ) : Prop :=
  let k := 2^i
  let z := orbit i
  let a := max z.1.natAbs z.2.natAbs
  let b := min z.1.natAbs z.2.natAbs
  last a b ≤ 2^(k/5:ℕ) ∧ selected k a b ≤ 2^(3*k/4)

theorem from_squares (hs : ∀ i : ℕ, 26 ≤ i → testRow i) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  apply from_sparse_rows
  intro i hi
  have h : 26 ≤ i := by
    by_contra! a
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i ≤ 25)
    norm_num at b
    omega
  have t := hs i h
  rw [testRow,orbit_eq] at t
  exact t
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem root_split (hn : 0<n) (h0 : ¬17 ∣ s) (hx : 17^n ∣ x^2+s^2)
    (hy : 17^n ∣ y^2+s^2) (l : x < 17^n) (m : y < 17^n) : x=y ∨ x+y=17^n := by
  have pr : Nat.Prime 17 := by decide
  by_cases hne : x=y
  · exact .inl hne
  right
  wlog hlt : x < y generalizing x y
  · rw [add_comm]
    exact this hy hx m l (Ne.symm hne) (by omega)
  have div : 17^n ∣ (x+y)*(y-x) := by
    rw [show (x+y)*(y-x) = (y^2+s^2)-(x^2+s^2) by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      rw [Nat.add_sub_cancel_left]
      symm
      apply Nat.sub_eq_of_eq_add; ring]
    exact Nat.dvd_sub hy hx
  have no : ¬ 17 ∣ y-x := by
    intro h
    have hs : ¬ 17 ∣ x+y := by
      intro hs
      have h2x := Nat.dvd_sub hs h
      rw [show x+y-(y-x)=2*x by omega] at h2x
      have hpx := (pr.dvd_mul.mp h2x).resolve_left (by decide)
      have hh := Nat.dvd_sub ((dvd_pow_self 17 hn.ne').trans hx)
        (hpx.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
      rw [Nat.add_sub_cancel_left] at hh
      exact h0 (pr.dvd_of_dvd_pow hh)
    have hd := (pr.coprime_pow_of_not_dvd (m:=n) hs).symm.dvd_of_dvd_mul_left div
    exact (not_le_of_gt (by omega : y-x < 17^n)) (Nat.le_of_dvd (by omega) hd)
  have hd := (pr.coprime_pow_of_not_dvd (m:=n) no).symm.dvd_of_dvd_mul_right div
  obtain ⟨z,hz⟩ := hd
  have : z<2 := by nlinarith
  interval_cases z <;> simp_all
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem descend_split (hs : 0<s) (ht : s < 17^(t+1)) (hx : 17^n ∣ x^2+1)
    (hy : 17^(n+t) ∣ y^2+s^2) (l : y < 17^n) (m : s*x < 17^n) : y=s*x ∨ y+s*x=17^n := by
  induction n generalizing t y s with
  | zero =>
    rw [pow_zero] at l m
    omega
  | succ n ih =>
    by_cases d : 17 ∣ s
    · have v : 17 ∣ y := by
        apply (by decide : Nat.Prime 17).dvd_of_dvd_pow (n:=2)
        apply (Nat.dvd_add_iff_left (dvd_pow d (by decide : 2 ≠ 0))).mpr
        exact (dvd_pow_self _ (by omega : n+1+t ≠ 0)).trans hy
      obtain ⟨s,rfl⟩ := d
      obtain ⟨y,rfl⟩ := v
      cases t with
      | zero => norm_num at ht;omega
      | succ t =>
        rw [pow_succ'] at ht
        rw [pow_succ'] at l m
        rw [mul_assoc] at m
        rw [show n+1+(t+1)=2+(n+t) by omega,pow_add,mul_pow,mul_pow,← mul_add] at hy
        have a := ih (t:=t) (y:=y) (s:=s) (by omega) (by omega)
          ((pow_dvd_pow _ (Nat.le_succ n)).trans hx)
          (Nat.dvd_of_mul_dvd_mul_left (by positivity) hy) (by omega) (by omega)
        rw [mul_assoc,pow_succ']
        omega
    · apply root_split (by omega) d ((pow_dvd_pow _ (by omega : n+1 ≤ n+1+t)).trans hy) _ l m
      rw [show (s*x)^2+s^2 = s^2*(x^2+1) by ring]
      exact dvd_mul_of_dvd_right hx _
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.other_cross (w : State a b r s u v f g) :
    a*g=b*f+r ∨ b*f=a*g+r := by
  rw [w.left,w.right]
  rcases w.det with d | d
  · left; nlinarith only [congrArg (fun x => r*x) d]
  · right; nlinarith only [congrArg (fun x => r*x) d]

theorem State.other_norm (w : State a b r s u v f g) :
    (a*f+b*g)^2+r^2 = (a^2+b^2)*(f^2+g^2) := by
  rcases w.other_cross with h|h
  · nlinarith only [congrArg (fun z => z^2) h,congrArg (fun z => 2*b*f*z) h]
  · nlinarith only [congrArg (fun z => z^2) h,congrArg (fun z => 2*a*g*z) h]
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem no_second {D F : ℕ}
    (hr : 17^t < r) (hs : s ≤ 17^t) (p : 4*17^t*x < 17^n)
    (sum : 17^(n+t)=r*D+s*F) (d : 17^n ∣ x^2+1)
    (hf : 17^(n+t) ∣ F^2+r^2) (h : D+s*x=17^n) : False := by
  have m : s*x ≤ 17^t*x := Nat.mul_le_mul_right x hs
  rw [mul_assoc] at p
  rw [pow_add] at sum
  have small : r < 2*17^t := by
    by_contra! le
    have b : 17^n<2*D := by omega
    have a := Nat.mul_lt_mul_of_pos_right b (by positivity : 0<17^t)
    nlinarith only [a,sum,Nat.mul_le_mul_right D le,Nat.zero_le (s*F)]
  have l : F < r*x := by
    by_contra! le
    have a := Nat.mul_lt_mul_of_pos_left hr (by positivity : 0<17^n)
    rw [← h] at sum a
    nlinarith only [sum,a,Nat.mul_le_mul_left s le]
  have b := Nat.mul_le_mul_right x small.le
  rw [mul_assoc] at b
  rcases descend_split (s:=r) (by omega) (by rw [pow_succ];omega) d hf
    (by omega) (by omega) with h1|h1 <;> omega
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem State.at_wide (w : State (high (n+t)) (low (n+t)) r s u v f g)
    (hn : 0<n) (hr : 17^t < r) (hs : s ≤ 17^t)
    (d : 17^n ∣ x^2+1) (e : ¬17^(n+1) ∣ x^2+1)
    (p : 4*17^t*x < 17^n) :
    high (n+t)*u+low (n+t)*v=s*x ∧ s=17^t := by
  let D := high (n+t)*u+low (n+t)*v
  have h : D=s*x := by
    have a := w.norm
    rw [total] at a
    have b : D < 17^n := by
      refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le r)
      have i : r*D ≤ 17^(n+t) := by rw [w.sum];exact Nat.le_add_right _ _
      rw [pow_add,mul_comm (17^n)] at i
      exact i.trans_lt (Nat.mul_lt_mul_of_pos_right hr (by positivity))
    have l : s*x < 17^n := by
      apply lt_of_le_of_lt _ p
      exact Nat.mul_le_mul_right x (by omega)
    have hp : s<17^(t+1) := by
      rw [pow_succ]; have : 0<17^t := by positivity
      omega
    rcases descend_split w.pos hp d (y:=D) ⟨_,a⟩ b l with h|h
    · exact h
    · have f' := w.other_norm
      rw [total] at f'
      exact (no_second hr hs p w.sum d ⟨_,f'⟩ h).elim
  refine ⟨h,?_⟩
  obtain ⟨j,hj,z⟩ := w.remainder h
  obtain ⟨B,_,l1,l2,l3⟩ := w.factor h z hj
  have j1 := residual_exp hn z w.rs w.c hj d e l1 l2 l3
  rwa [show t=j by omega]
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem balanced_pre_cost (hk : 500 ≤ k) (h : 9*n ≤ 14*k) :
    2*(11/8:ℝ)^k*5^n ≤ 17^k := by
  have m : (2:ℝ)^9 ≤ (21/20:ℝ)^k :=
    le_trans (by
      rw [div_pow,le_div_iff₀ (by positivity)]
      exact_mod_cast (show (2:ℕ)^9 *20^500 ≤ 21^500 by decide +kernel) : (2:ℝ)^9 ≤ (21/20:ℝ)^500)
      (pow_le_pow_right₀ (by norm_num) hk)
  apply le_of_pow_le_pow_left₀ (by decide : 9 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,← pow_mul _ k 9,Nat.mul_comm k,pow_mul,
    ← pow_mul (5:ℝ),Nat.mul_comm n]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right m (by positivity))
    (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)).trans ?_
  rw [pow_mul,← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm k,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem balanced_pre (e : Exception n) (h : k ≤ n) (hk : 9*n ≤ 14*k) :
    (11/8:ℝ)^k < endDigit k := by
  have n1 := e.1
  have kp : 0 < k := by omega
  obtain ⟨x,_,_,l⟩ := locked e h (by omega)
  have d : (dot k:ℝ) ≤ (5:ℝ)^n := by
    exact_mod_cast (x ▸ (l.trans (limit_spec n1).1).le : dot k ≤ 5^n)
  have r : (17:ℝ)^k < ((endDigit k:ℝ)+1)*dot k := by
    exact_mod_cast (show 17^k < (endDigit k+1)*dot k by
      rw [end_eq kp];exact (Nat.div_lt_iff_lt_mul (dot_pos kp)).mp (by omega))
  have t := r.trans_le (mul_le_mul_of_nonneg_left d (by positivity))
  have v := lt_of_le_of_lt (balanced_pre_cost (by have := exception_large e;omega) hk) t
  have a := lt_of_mul_lt_mul_right v (by positivity)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 11/8) (n:=k)]

end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem balanced_cost (hn : 1000 ≤ n) (ht : 7*t ≤ 2*n) :
    4*(11/8:ℝ)^(n+t)*17^t*5^n ≤ 17^n := by
  have a : (4:ℝ)^7 ≤ (51/50:ℝ)^n :=
    le_trans (by
      rw [div_pow,le_div_iff₀ (by positivity)]
      exact_mod_cast (show (4:ℕ)^7*50^1000 ≤ 51^1000 by decide +kernel) :
      (4:ℝ)^7 ≤ (51/50:ℝ)^1000)
      (pow_le_pow_right₀ (by norm_num) hn)
  apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,mul_pow,← pow_mul _ (n+t),← pow_mul _ t,
    Nat.mul_comm t,← pow_mul (5:ℝ),Nat.mul_comm n]
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤11/8) (by omega : (n+t)*7≤9*n)
  have m := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤17) ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul a l (by positivity)
    (by positivity)) m (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm n,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem wide_range (hn : 1000 ≤ n) (ht : 7*t ≤ 2*n) (hx : x<5^n) :
    4*17^t*x<17^n := by
  have a : (4:ℝ)*17^t*5^n ≤ 17^n := by
    refine le_trans ?_ (balanced_cost hn ht)
    have b : (4:ℝ) ≤ 4*(11/8:ℝ)^(n+t) :=
      le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
    gcongr
  exact (Nat.mul_lt_mul_of_pos_left hx (by positivity : 0<4*17^t)).trans_le
    (by exact_mod_cast a)
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
def widePeak (k : ℕ) := selected (6*(2*k/9)) (high k) (low k)

theorem State.last_le (k : ℕ) (w : State a b r s u v f g) :
    last r s ≤ selected k r s := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [selected,dif_neg w.pos.ne']
    by_cases d : r%s = 0
    · have t : last r s = r/s := by
        unfold last
        rw [digits,dif_neg w.pos.ne',d,digits,dif_pos rfl]
        simp
      rw [t,if_pos (by rw [w.terminal d];simp)]
      exact le_max_left _ _
    rw [last_step w.pos d]
    exact (ih _ (Nat.mod_lt r w.pos) (w.change d)).trans (le_max_right _ _)

theorem last_le_peak (hk : 0 < k) : endDigit k ≤ widePeak k :=
  (initial hk).last_le _
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem balanced_post (e : Exception n) (ht : 7*t ≤ 2*n) :
    (11/8:ℝ)^(n+t) < widePeak (n+t) := by
  have hn := exception_large e
  have a := (locked e (le_refl n) (by omega)).2.2
  have b : ¬17^(n+1) ∣ dot n^2+1 := by
    rw [dot_eq (by omega),pow_succ,mul_dvd_mul_iff_left (by positivity)]
    exact a.1
  have hp : 0<n+t := by omega
  have p := seed hp
  obtain ⟨r,s,u,v,f,g,w,l,hr,hs,m⟩ := (initial hp).scored (6*(2*(n+t)/9))
    (by simpa using p.1) (by simpa using p.2.1)
    (by positivity : 0<17^t) (start_above (by omega : t<n))
  obtain ⟨hx,he⟩ := w.at_wide (by omega) hr hs (dot_div (by omega)) b
    (wide_range (by omega) ht (a.2.trans (limit_spec e.1).1))
  have i : r/s ≤ widePeak (n+t) := m (by rw [he];exact pow_dvd_pow _ (by omega))
  have j := (w.interval hx he l).2
  apply lt_of_lt_of_le _ (by exact_mod_cast i : ((r/s:ℕ):ℝ) ≤ widePeak (n+t))
  have h := balanced_cost (by omega : 1000≤n) ht
  have d : dot n ≤ 5^n := ((locked e (le_refl n) (by omega)).2.2.2.trans (limit_spec e.1).1).le
  have a : (17:ℝ)^n < (((r/s:ℕ):ℝ)+2)*17^t*5^n := by
    exact_mod_cast j.trans_le (Nat.mul_le_mul_left _ d)
  have m := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right (h.trans_lt a) (by positivity)) (by positivity)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 11/8) (n:=n+t)]
end
end OMA.A274721.Divisions

namespace OMA.A274721.Divisions
noncomputable section
open OMA.S_oeis_a274721
variable {n k x y a b r s u v f g q t : ℕ}
theorem balanced (e : Exception n) (hk : 9*n ≤ 14*k) (hm : 7*k ≤ 9*n) :
    (11/8:ℝ)^k < widePeak k := by
  rcases le_total k n with h|h
  · have a := e.1
    exact (balanced_pre e h hk).trans_le (by exact_mod_cast last_le_peak (by omega : 0<k))
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact balanced_post e (by omega)

theorem balance_index (hn : 105000000<n) :
    ∃ i : ℕ, 26 ≤ i ∧ 9*n ≤ 14*2^i ∧ 7*2^i ≤ 9*n := by
  let i := Nat.log 2 n
  have h : 2^i ≤ n := Nat.pow_log_le_self _ (by omega)
  have l : n<2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at l
  have a : 26 ≤ i := by
    by_contra! c
    have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i ≤ 25)
    norm_num at p
    omega
  by_cases b : 9*n ≤ 14*2^i
  · exact ⟨i,a,b,by omega⟩
  · exact ⟨i+1,by omega,by rw [pow_succ];omega,by rw [pow_succ];omega⟩

theorem from_balanced (hs : ∀ i : ℕ, 26 ≤ i → 8^(2^i:ℕ)*widePeak (2^i) ≤ 11^(2^i:ℕ)) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨i,l,g,h⟩ := balance_index (exception_large e)
  apply (balanced e g h).not_ge
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast hs i l
end
end OMA.A274721.Divisions

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def H (k : ℕ) : ℤ := (2*Seventh.A k).gcdA (17^k)
def arm (k d : ℕ) : ℤ := (2*Seventh.B k*H k^(d+1)).bmod (17^k)
def leg (k d : ℕ) : ℤ := (-(H k^d)).bmod (17^k)
def pair (k d : ℕ) : GaussianInt := ⟨arm k d,leg k d⟩

theorem two_unit (hk : 0 < k) : ¬(17:ℤ) ∣ 2*Seventh.A k := by
  intro e
  have t := ((show Prime (17:ℤ) by norm_num).dvd_or_dvd e).resolve_left (by decide)
  cases k with
  | zero => omega
  | succ k => exact Divisions.first_unit k (Int.natAbs_dvd_natAbs.mpr t)

theorem reciprocal (hk : 0 < k) : 2*Seventh.A k*H k ≡ 1 [ZMOD 17^k] := by
  have t : IsCoprime (2*Seventh.A k) 17 := by
    rw [isCoprime_comm]
    exact (show Prime (17:ℤ) by norm_num).coprime_iff_not_dvd.mpr (two_unit hk)
  have g := Int.gcd_eq_gcd_ab (2*Seventh.A k) (17^k)
  rw [Int.isCoprime_iff_gcd_eq_one.mp (t.pow_right (n:=k)),Int.natCast_one] at g
  apply Int.modEq_iff_dvd.mpr
  exact ⟨(2*Seventh.A k).gcdB (17^k),by unfold H;linear_combination g⟩
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem split (k : ℕ) : ((2*Seventh.A k:ℤ):GaussianInt) = J^k + star (J^k) := by
  unfold Seventh.A
  generalize J^k = w
  ext <;> simp [two_mul]

theorem power_norm (k : ℕ) : J^k * star (J^k) = 17^k := by
  rw [star_pow,← mul_pow,show J*star J=17 by decide]

theorem diff (hi : Z.im = -1) : Z - star Z = -2*I := by
  ext <;> simp [I,hi]

theorem scaled (k d : ℕ) (hi : ((J^k)^(d+1)*c).im = -1) :
    (17:GaussianInt)^k ∣
      ((2*Seventh.A k:ℤ):GaussianInt)^(d+1)*(J^k*c) - (-2*I)*(J^k) := by
  have h := diff hi
  rw [← h,← power_norm,star_mul,star_pow (J^k) (d+1),split]
  let X := J^k
  have h1 : star X ∣ (X+star X)^(d+1)-X^(d+1) := by
    simpa using sub_dvd_pow_sub_pow (X+star X) X (d+1)
  have h2 : star X ∣ star X ^ (d+1) := dvd_pow_self _ (by omega)
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  change X*star X ∣ (X+star X)^(d+1)*(X*c)-(X^(d+1)*c-star c*star X^(d+1))*X
  refine ⟨a*c+star c*b,?_⟩
  linear_combination X*c*ha + X*star c*hb
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem coords (k d : ℕ) (hi : ((J^k)^(d+1)*c).im = -1) :
    (2*Seventh.A k)^(d+1)*(J^k*c).re ≡ 2*Seventh.B k [ZMOD 17^k] ∧
    (2*Seventh.A k)^(d+1)*(J^k*c).im ≡ -(2*Seventh.A k) [ZMOD 17^k] := by
  obtain ⟨q,hq⟩ := scaled k d hi
  rw [show (17:GaussianInt)^k = ((17^k:ℤ):GaussianInt) by push_cast; rfl,← Int.cast_pow] at hq
  set X := J^k*c
  have hr := congrArg Zsqrtd.re hq
  have hm := congrArg Zsqrtd.im hq
  unfold Seventh.A Seventh.B at *
  generalize J^k = w at hr hm ⊢
  have sc (z : ℤ) (X : GaussianInt) : ((z:GaussianInt)*X).re = z*X.re ∧
      ((z:GaussianInt)*X).im = z*X.im := by simp
  rw [show ∀ x y : GaussianInt, (x-y).re=x.re-y.re by intros;rfl,(sc _ _).1,(sc _ _).1] at hr
  rw [show ∀ x y : GaussianInt, (x-y).im=x.im-y.im by intros;rfl,(sc _ _).2,(sc _ _).2] at hm
  simp [I] at hr hm
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨-q.re,by linear_combination -hr⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-q.im,by linear_combination -hm⟩

theorem solve {t : ℤ} (u : x*a ≡ 1 [ZMOD b]) (h : x^(d+1)*y ≡ t [ZMOD b]) :
    (t:ℤ)*a^(d+1) ≡ y [ZMOD b] := by
  have e := u.pow (d+1)
  rw [mul_pow,one_pow] at e
  calc
    _ ≡ x^(d+1)*y*a^(d+1) [ZMOD b] := h.symm.mul_right _
    _ = x^(d+1)*a^(d+1)*y := by ring
    _ ≡ 1*y [ZMOD b] := e.mul_right _
    _ = _ := one_mul _
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def Window (k d n : ℕ) : Prop :=
  0 < k ∧ (d+1)*k ≤ n ∧ (4:ℕ)*5^(2*n) < 17^((d+2)*k)

theorem Window.lower (w : Window k d n) : d*k ≤ n :=
  (Nat.mul_le_mul_right k (by omega : d ≤ d+1)).trans w.2.1

theorem take_left (h : d ≤ n) (c : GaussianInt) :
    J^d * (J^(n-d)*c) = J^n*c := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h]

theorem norm_split (h : d ≤ n) (c : GaussianInt) :
    17^d * (J^(n-d)*c).norm.natAbs = 17^n*c.norm.natAbs := by
  rw [← Seventh.norm_left,take_left h,Seventh.norm_left]

theorem bounds (w : Window k d n) (hn : 1 < n) (h : Short n c) :
    4 * (J^(n-d*k)*c).norm.natAbs < (17^k)^2 := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (17:ℕ)^(d*k) by positivity)
  rw [mul_left_comm,norm_split w.lower]
  have t := (limit_spec hn).1.le
  have hh := Nat.mul_le_mul_left 4 (h.2.2.trans (Nat.pow_le_pow_left t 2))
  rw [← pow_mul, mul_comm n] at hh
  rw [← pow_mul, mul_comm k,← pow_add,← add_mul]
  exact hh.trans_lt w.2.2

theorem coord_bound (hb : 4*Z.norm.natAbs < (17^k)^2) (hx : x^2 ≤ Z.norm) :
    2*|x| < |(17:ℤ)^k| := by
  have t : 4 * (Z.norm.natAbs:ℤ) < ((17:ℤ)^k)^2 := by exact_mod_cast hb
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq_abs,sq_abs]
  nlinarith [Int.natCast_natAbs Z.norm,le_abs_self Z.norm]
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem im_sq (z : GaussianInt) : z.im^2 ≤ z.norm := by
  simp only [Zsqrtd.norm_def]
  nlinarith [sq_nonneg z.re]

theorem centered (h : x ≡ y [ZMOD 17^k]) (hy : 2*|y| < |(17:ℤ)^k|) :
    x.bmod (17^k) = y := by
  simpa only [Int.natAbs_pow,show (17:ℤ).natAbs = 17 by decide] using Seventh.center_eq h hy

theorem recover_aux (hk : 0 < k) (hi : ((J^k)^(d+1)*c).im = -1)
    (hb : 4*(J^k*c).norm.natAbs < (17^k)^2) : pair k d = J^k*c := by
  obtain ⟨r,i⟩ := coords k d hi
  have inv := reciprocal hk
  have rr := solve inv r
  have ii := solve inv i
  have hh : -(H k^d) ≡ (-(2*Seventh.A k))*H k^(d+1) [ZMOD 17^k] := by
    calc
      _ = 1 * -(H k^d) := by ring
      _ ≡ 2*Seventh.A k*H k * -(H k^d) [ZMOD 17^k] := inv.symm.mul_right _
      _ = _ := by ring
  ext
  · exact centered rr (coord_bound hb (Seventh.re_sq _))
  · exact centered (hh.trans ii) (coord_bound hb (im_sq _))

theorem recover (w : Window k d n) (hn : 1 < n) (h : Short n c) :
    pair k d = J^(n-d*k)*c := by
  have e : J^k * (J^(n-(d+1)*k)*c) = J^(n-d*k)*c := by
    rw [← mul_assoc,← pow_add,show k+(n-(d+1)*k)=n-d*k by
      have t := w.2.1
      rw [add_mul,one_mul] at t ⊢
      omega]
  rw [← e]
  refine recover_aux w.1 ?_ (e.symm ▸ bounds w hn h)
  rw [← pow_mul,mul_comm k,take_left w.2.1]
  exact h.1
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def Pass (k d n : ℕ) : Prop :=
  J^(n-d*k) ∣ pair k d ∧ ¬17^(n-d*k+1) ∣ (pair k d).norm.natAbs ∧
    (J^(d*k)*pair k d).im = -1 ∧ 17^(d*k)*(pair k d).norm.natAbs ≤ (limit5 n)^2

theorem pass_factor (w : Window k d n) (e : pair k d = J^(n-d*k)*c) :
    Pass k d n ↔ Short n c := by
  unfold Pass Short
  rw [e,take_left w.lower,norm_split w.lower,Seventh.norm_left,pow_succ,
    mul_dvd_mul_iff_left (by positivity : (17:ℕ)^(n-d*k) ≠ 0)]
  have a : J^(n-d*k) ∣ J^(n-d*k)*c := dvd_mul_right _ _
  tauto

theorem pass_iff (w : Window k d n) (hn : 1<n) : Exception n ↔ Pass k d n := by
  rw [criterion hn]
  constructor
  · rintro ⟨c,hc⟩
    exact (pass_factor w (recover w hn hc)).mpr hc
  · intro h
    obtain ⟨c,e⟩ := h.1
    exact ⟨c,(pass_factor w e).mp h⟩

theorem step (w : Window k d n) (v : Window (k+s) d n) (e : Exception n) :
    pair k d = J^(d*s) * pair (k+s) d := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  rw [recover w e.1 hc,recover v e.1 hc,← mul_assoc,← pow_add,
    show d*s+(n-d*(k+s))=n-d*k by have t := v.lower;rw [mul_add] at t ⊢;omega]

theorem sixth (h : Seventh.Range k n) : Window k 6 n := by
  have a := h.1
  have b := h.2.1
  refine ⟨by omega,b,?_⟩
  have u : (4:ℤ) ≤ 2^(9+14*(k/160)) :=
    le_trans (by decide : (4:ℤ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))
  have v := (mul_le_mul_of_nonneg_right u (show (0:ℤ) ≤ 5^(2*n) by positivity)).trans_lt
    (Seventh.step_size h)
  exact_mod_cast v

theorem sixth_test (h : Seventh.Range k n) (h' : Seventh.Range (k+1) n) (e : Exception n) :
    leg k 6 ≡ 495*leg (k+1) 6 [ZMOD 4888] := by
  have a := congrArg Zsqrtd.im (step (sixth h) (sixth h') e)
  rw [show J^(6*1) = (⟨495,4888⟩ : GaussianInt) by decide] at a
  change leg k 6 = 495*leg (k+1) 6+4888*arm (k+1) 6 at a
  exact Int.modEq_iff_dvd.mpr ⟨-arm (k+1) 6,by linear_combination -a⟩
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def traceJ (k : ℕ) := 2 * Seventh.A k

theorem trace_one : traceJ 1 = 8 := by decide

theorem trace_double (k : ℕ) : traceJ (2*k) = traceJ k ^ 2 - 2*17^k := by
  apply Int.cast_injective (α := GaussianInt)
  unfold traceJ
  rw [split,Int.cast_sub,Int.cast_mul (2:ℤ) (17^k),Int.cast_pow,split]
  push_cast
  rw [mul_comm 2 k,pow_mul,star_pow,← power_norm]
  ring

theorem cross (hm : m ≤ k) (hy : J^m ∣ Y) : (17:GaussianInt)^m ∣ star (J^k)*Y := by
  obtain ⟨u,hu⟩ := pow_dvd_pow J hm
  obtain ⟨v,hv⟩ := hy
  rw [← power_norm,hu,star_mul,hv]
  exact ⟨star u*v,by ring⟩

theorem trace_mul (hm : m ≤ k) (hy : J^m ∣ Y) (hi : (J^k*Y).im = -1) :
    traceJ k * Y.im ≡ -1 [ZMOD 17^m] := by
  obtain ⟨q,hq⟩ := cross hm hy
  have g : ((traceJ k:ℤ):GaussianInt)*Y = J^k*Y + ((17^m:ℤ):GaussianInt)*q := by
    unfold traceJ
    rw [split,add_mul,hq]
    push_cast
    rfl
  have sc (z : ℤ) (X : GaussianInt) : ((z:GaussianInt)*X).im = z*X.im := by simp
  have e := congrArg Zsqrtd.im g
  rw [sc,show ∀ x y : GaussianInt, (x+y).im=x.im+y.im by intros;rfl,sc,hi] at e
  exact Int.modEq_iff_dvd.mpr ⟨-q.im,by linear_combination -e⟩

theorem at_precision (hk : 0<k) (hm : m ≤ k) (hy : J^m ∣ Y) (hi : (J^k*Y).im = -1) :
    -H k ≡ Y.im [ZMOD 17^m] := by
  have i : traceJ k * H k ≡ 1 [ZMOD 17^m] :=
    (reciprocal hk).of_dvd (pow_dvd_pow _ hm)
  calc
    _ = -1*H k := by ring
    _ ≡ traceJ k*Y.im*H k [ZMOD 17^m] := (trace_mul hm hy hi).symm.mul_right _
    _ = traceJ k*H k*Y.im := by ring
    _ ≡ 1*Y.im [ZMOD 17^m] := i.mul_right _
    _ = _ := one_mul _
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def Band (k n : ℕ) : Prop := 2^25 ≤ k ∧ 51*k ≤ 40*n ∧ 40*n < 102*k
def precision (k n : ℕ) : ℕ := min k (n-k)
def floorAt (k n : ℕ) : ℕ := precision k n - k/21

theorem Band.positive (w : Band k n) : 0<k ∧ k≤n ∧ 1<n := by
  unfold Band at w
  omega

theorem dyadic (hn : 105000000 < n) : ∃ i : ℕ, 25 ≤ i ∧ Band (2^i) n := by
  let i := Nat.log 2 (40*n/51)
  have p : 2^i ≤ 40*n/51 := Nat.pow_log_le_self _ (by omega)
  have t : 40*n/51 < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at t
  have l : 25 ≤ i := by
    by_contra! u
    have a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i ≤ 24)
    norm_num at a
    omega
  exact ⟨i,l,Nat.pow_le_pow_right (by decide) l,by omega,by omega⟩

theorem Band.padding (w : Band k n) :
    11*k ≤ 40*precision k n ∧ k/21 ≤ precision k n ∧
    174*n+153 ≤ (k+2*floorAt k n)*153 := by
  unfold Band at w
  unfold floorAt precision
  omega

theorem Band.growth (w : Band k n) :
    (4:ℕ)*5^(2*n) < 17^(k+2*floorAt k n) := by
  apply lt_of_pow_lt_pow_left₀ 153 (by positivity)
  rw [mul_pow,← pow_mul,mul_comm (2*n),pow_mul,← pow_mul (17:ℕ)]
  have a := Nat.pow_lt_pow_left (by decide +kernel : (5:ℕ)^153 < 17^87)
    (show 2*n ≠ 0 by have := w.positive;omega)
  have b := Nat.pow_le_pow_left (by decide : (4:ℕ) ≤ 17) 153
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt b a (pow_pos (by decide) _)) ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := w.padding;omega)
end
end OMA.A274721.PowerPair

namespace OMA.A274721.PowerPair
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def entry (k t : ℕ) : ℤ := (-H k).bmod (17^t)

theorem im_bound (w : Band k n) (h : Short n c) (hl : floorAt k n ≤ l) :
    4 * (J^(n-k)*c).norm.natAbs < (17^l)^2 := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (17^k))
  rw [mul_left_comm,norm_split w.positive.2.1]
  have hh := Nat.mul_le_mul_left 4
    (h.2.2.trans (Nat.pow_le_pow_left (limit_spec w.positive.2.2).1.le 2))
  rw [← pow_mul,mul_comm n] at hh
  rw [← pow_mul,mul_comm l,← pow_add]
  exact (hh.trans_lt w.growth).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem entry_eq (w : Band k n) (h : Short n c)
    (hl : floorAt k n ≤ l) (hu : l ≤ precision k n) :
    entry k l = (J^(n-k)*c).im := by
  unfold precision at hu
  have p := w.positive
  refine centered (at_precision p.1 (by omega) (dvd_mul_of_dvd_left
    (pow_dvd_pow J (by omega : l ≤ n-k)) _) ?_) (coord_bound (im_bound w h hl) (im_sq _))
  rw [take_left p.2.1]
  exact h.1

def Gap (k : ℕ) : Prop :=
  ∃ m : ℕ, 11*k ≤ 40*m ∧ m ≤ k ∧ entry k (m-k/21) = entry k m

theorem gap_at (w : Band k n) (e : Exception n) : Gap k := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  have l : floorAt k n ≤ precision k n := Nat.sub_le _ _
  exact ⟨precision k n,w.padding.1,min_le_left _ _,(entry_eq w hc (le_refl _) l).trans
    (entry_eq w hc l (le_refl _)).symm⟩

theorem from_traces (h : ∀ i : ℕ, 25 ≤ i → ¬ Gap (2^i)) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨i,l,w⟩ := dyadic (exception_large e)
  exact h i l (gap_at w e)
end
end OMA.A274721.PowerPair

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def digit (n k : ℕ) := entry k (precision k n)
def column (x y : ℤ) : GaussianInt := ⟨x-4*y,y⟩
def vector (n k : ℕ) := column (digit n k) (digit n (k+1))
def candidate (n k : ℕ) := J^(k+1)*vector n k

theorem column_formula (x y : ℤ) :
    column x y = (x:GaussianInt) - star J*(y:GaussianInt) := by
  ext <;> simp [column,J]

theorem column_left (x y : ℤ) : (J*column x y).im = x := by
  simp [J,column]

theorem reconstruct (Y : GaussianInt) : column (J*Y).im Y.im = Y := by
  ext <;> simp [J,column]

theorem relation (x y z : ℤ) :
    column x y = J*column y z ↔ x=8*y-17*z := by
  constructor
  · intro e
    have g := congrArg Zsqrtd.re e
    simp [column,J] at g
    linarith
  · rintro rfl
    ext <;> simp [column,J]
    ring

theorem digit_mod (hk : 0<k) (ht : t ≤ precision k n) :
    traceJ k*digit n k ≡ -1 [ZMOD 17^t] := by
  apply Int.ModEq.of_dvd (pow_dvd_pow (17:ℤ) ht)
  have q : digit n k ≡ -H k [ZMOD 17^precision k n] := by
    unfold digit entry Int.ModEq
    rw [show (17:ℤ)^precision k n = ((17^precision k n:ℕ):ℤ) by norm_cast]
    exact Int.bmod_emod
  have a := q.mul_left (traceJ k)
  rw [mul_neg] at a
  exact a.trans ((reciprocal hk).neg.of_dvd (pow_dvd_pow _ (min_le_left _ _)))
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem split_mod (hk : 0<k) (ht : t ≤ precision k n) :
    J^t ∣ (star J)^k * (digit n k:GaussianInt) + 1 := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp (digit_mod hk ht)
  have d := congrArg (fun z : ℤ => (z:GaussianInt)) hq
  push_cast at d
  have g : (traceJ k : GaussianInt) = J^k + (star J)^k := by
    rw [← star_pow]
    exact split k
  rw [g,← power_norm] at d
  obtain ⟨v,hv⟩ := pow_dvd_pow J (ht.trans (min_le_left _ _))
  refine ⟨-star (J^t)*(q:GaussianInt)-v*(digit n k:GaussianInt),?_⟩
  linear_combination -d - (digit n k:GaussianInt)*hv

theorem divisor (hk : 0<k) (ht : t ≤ precision k n) (hu : t ≤ precision (k+1) n) :
    J^t ∣ vector n k := by
  have p : IsCoprime J (star J) := ⟨⟨2,-1⟩,-2,by decide⟩
  have q : IsCoprime (J^t) ((star J)^k) := p.pow
  apply q.dvd_of_dvd_mul_left
  have d := dvd_sub (split_mod hk ht) (split_mod (by omega : 0<k+1) hu)
  rwa [add_sub_add_right_eq_sub,pow_succ,mul_assoc,← mul_sub,← column_formula] at d

theorem multiple (hk : 0<k) (ht : t ≤ precision k n) (hu : t ≤ precision (k+1) n) :
    J^(k+1+t) ∣ candidate n k := by
  rw [pow_add]
  exact mul_dvd_mul_left _ (divisor hk ht hu)

theorem precise (hk : 0<k) (hl : n ≤ 2*k+1) (hu : k+1 ≤ n) :
    J^n ∣ candidate n k := by
  have t : n=k+1+(n-(k+1)) := by omega
  conv_lhs => rw [t]
  apply multiple hk <;> unfold precision <;> omega
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem digit_eq (w : Band k n) (h : Short n c) :
    digit n k = (J^(n-k)*c).im := entry_eq w h (Nat.sub_le _ _) (le_refl _)

theorem vector_eq (w : Band k n) (v : Band (k+1) n) (h : Short n c) :
    vector n k = J^(n-(k+1))*c := by
  have p := v.positive
  unfold vector
  rw [digit_eq w h,digit_eq v h,
    show J^(n-k)*c=J*(J^(n-(k+1))*c) by
      rw [← mul_assoc,← pow_succ',show n-(k+1)+1=n-k by omega],reconstruct]

theorem candidate_eq (w : Band k n) (v : Band (k+1) n) (h : Short n c) :
    candidate n k = J^n*c := by
  unfold candidate
  rw [vector_eq w v h,take_left v.positive.2.1]

def Step (n k : ℕ) : Prop := digit n k = 8*digit n (k+1)-17*digit n (k+2)

theorem step_iff (n k : ℕ) : Step n k ↔ vector n k = J*vector n (k+1) :=
  (relation _ _ _).symm

theorem candidate_step (h : Step n k) : candidate n k = candidate n (k+1) := by
  unfold candidate
  rw [(step_iff _ _).mp h,← mul_assoc,← pow_succ]

theorem band_step (w : Band k n) (v : Band (k+1) n) (u : Band (k+2) n)
    (e : Exception n) : Step n k := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  have a := u.positive
  rw [step_iff,vector_eq w v hc,vector_eq v u hc,← mul_assoc,← pow_succ',
    show n-(k+2)+1=n-(k+1) by omega]
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem imaginary (n k : ℕ) :
    (candidate n k).im = Seventh.B (k+1)*digit n k - 17*Seventh.B k*digit n (k+1) := by
  have a : candidate n k = J^(k+1)*(digit n k:GaussianInt) -
      J^k*(17:GaussianInt)*(digit n (k+1):GaussianInt) := by
    unfold candidate vector
    rw [column_formula,mul_sub,← mul_assoc (J^(k+1)),pow_succ, mul_assoc (J^k) J (star J),
      show J*star J=17 by decide]
  have sc (X : GaussianInt) (z : ℤ) : (X*(z:GaussianInt)).im = X.im*z := by simp
  rw [a,Zsqrtd.im_sub,sc,sc,show J^k*17=J^k*((17:ℤ):GaussianInt) by norm_cast,sc]
  unfold Seventh.B
  ring

theorem residue (hk : 0<k) (ht : t ≤ precision k n) (hu : t ≤ precision (k+1) n) :
    (candidate n k).im ≡ -1 [ZMOD 17^t] := by
  obtain ⟨q,hq⟩ := cross (hu.trans (min_le_left _ _)) (divisor hk ht hu)
  have h : ((traceJ (k+1):ℤ):GaussianInt)*vector n k =
      candidate n k + ((17^t:ℤ):GaussianInt)*q := by
    unfold traceJ candidate
    rw [split,add_mul,hq]
    push_cast
    rfl
  have sc (z : ℤ) (X : GaussianInt) : ((z:GaussianInt)*X).im = z*X.im := by simp
  have g := congrArg Zsqrtd.im h
  rw [sc,Zsqrtd.im_add,sc] at g
  apply Int.ModEq.trans _ (digit_mod (by omega : 0<k+1) hu)
  change traceJ (k+1)*digit n (k+1) = _ at g
  exact Int.modEq_iff_dvd.mpr ⟨q.im,by linear_combination g⟩
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def Exact (n k : ℕ) : Prop :=
  Seventh.B (k+1)*digit n k - 17*Seventh.B k*digit n (k+1) = -1 ∧
    ¬17^(n+1) ∣ (candidate n k).norm.natAbs ∧
    (candidate n k).norm.natAbs ≤ (limit5 n)^2

theorem factor (f : candidate n k = J^n*c) : Exact n k ↔ Short n c := by
  unfold Exact Short
  rw [← imaginary,f,Seventh.norm_left,pow_succ,mul_dvd_mul_iff_left (by positivity)]

theorem test (w : Band k n) (v : Band (k+1) n) (l : n ≤ 2*k+1) :
    Exception n ↔ Exact n k := by
  rw [criterion w.positive.2.2]
  constructor
  · rintro ⟨c,hc⟩
    exact (factor (candidate_eq w v hc)).mpr hc
  · intro a
    obtain ⟨c,hc⟩ := precise w.positive.1 l v.positive.2.1
    exact ⟨c,(factor hc).mp a⟩

theorem midpoint (hn : 105000000 < n) : Exception n ↔ Exact n (n/2) := by
  apply test <;> first | omega | unfold Band; omega

theorem spanning : (∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n-A034939 n) ↔
    ∀ n : ℕ, 105000000<n → ¬Exact n (n/2) := by
  constructor
  · intro q n hn h
    obtain ⟨a,b⟩ := (midpoint hn).mpr h
    exact b (q n a)
  · intro q n hn
    by_contra z
    have a := exception_large (n:=n) ⟨hn,z⟩
    exact q n a ((midpoint a).mp ⟨hn,z⟩)
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem small_digit (n k : ℕ) : 2*|digit n k| ≤ (17:ℤ)^k := by
  have a := Int.le_bmod (x := -H k) (show 0 < (17:ℕ)^precision k n by positivity)
  have b := Int.bmod_lt (x := -H k) (show 0 < (17:ℕ)^precision k n by positivity)
  have l : (17:ℕ)^precision k n ≤ 17^k := Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  rw [show (17:ℤ)^k = ((17^k:ℕ):ℤ) by norm_cast]
  unfold digit entry
  rw [abs_eq_max_neg]
  omega

theorem small_column {p : ℤ} (a : 2*|x| ≤ p) (b : 2*|y| ≤ 17*p) (h : 0<p) :
    (column x y).norm < 17^3*p^2 := by
  have i : |2*(x-4*y)| ≤ 69*p := by
    rw [abs_eq_max_neg] at a b ⊢
    omega
  have j : |2*y| ≤ 17*p := by simpa using b
  have k := pow_le_pow_left₀ (abs_nonneg _) i 2
  have l := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at k l
  simp only [column,Zsqrtd.norm_def]
  nlinarith [sq_pos_of_pos h]

theorem vector_bound (n k : ℕ) : (vector n k).norm.natAbs < 17^(2*k+3) := by
  have h := small_digit n (k+1)
  rw [pow_succ'] at h
  have g : (vector n k).norm < (17:ℤ)^(2*k+3) := by
    rw [add_comm,pow_add,mul_comm 2,pow_mul]
    exact small_column (small_digit n k) h (by positivity)
  have u : 0 ≤ (vector n k).norm :=
    (sq_nonneg _).trans (im_sq _)
  have i : ((vector n k).norm.natAbs:ℤ) < (17:ℤ)^(2*k+3) := by
    rw [Int.natCast_natAbs,abs_of_nonneg u]
    exact g
  exact_mod_cast i

theorem candidate_bound (n k : ℕ) : (candidate n k).norm.natAbs < 17^(3*k+4) := by
  unfold candidate
  rw [Seventh.norm_left,show 3*k+4=(k+1)+(2*k+3) by omega,pow_add (17:ℕ) (k+1)]
  exact Nat.mul_lt_mul_of_pos_left (vector_bound n k) (by positivity)
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def Chain (n k l : ℕ) := ∀ j : ℕ, k ≤ j → j < l → Step n j

theorem equal_end (p : k ≤ l) (r : Chain n k l) : candidate n k = candidate n l := by
  induction l, p using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    exact (ih (fun j hj hj' => r j hj (by omega))).trans
      (candidate_step (r l hl (by omega)))

theorem endpoint (p : 0<l) (h : 2*l+1 ≤ n) :
    J^(2*l+1) ∣ candidate n l ∧ (candidate n l).im ≡ -1 [ZMOD 17^l] := by
  rw [show 2*l+1=l+1+l by omega]
  have x : l ≤ precision l n := by unfold precision;omega
  have y : l ≤ precision (l+1) n := by unfold precision;omega
  exact ⟨multiple p x y,residue p x y⟩

theorem nonzero_end (p : 0<l) (h : 2*l+1 ≤ n) : candidate n l ≠ 0 := by
  intro e
  have a := (endpoint p h).2
  rw [e,Zsqrtd.im_zero,Int.modEq_iff_dvd,sub_zero] at a
  have b := dvd_trans (pow_dvd_pow (17:ℤ) p) a
  rw [pow_one] at b
  exact (by decide : ¬(17:ℤ) ∣ -1) b

theorem lower_end (p : 0<l) (h : 2*l+1 ≤ n) :
    17^(2*l+1) ≤ (candidate n l).norm.natAbs := by
  obtain ⟨z,hz⟩ := (endpoint p h).1
  have pos := GaussianInt.norm_pos.mpr (nonzero_end p h)
  refine Nat.le_of_dvd (Int.natAbs_pos.mpr pos.ne') ?_
  rw [hz,Seventh.norm_left]
  exact dvd_mul_right _ _
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem chain_length (p : k ≤ l) (q : 0<l) (h : 2*l+1 ≤ n) (r : Chain n k l) :
    2*l ≤ 3*k+2 := by
  have a := candidate_bound n k
  rw [equal_end p r] at a
  have g := (lower_end q h).trans_lt a
  by_contra! c
  exact g.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

def Reg (k : ℕ) := entry k k

def Run (k l : ℕ) : Prop :=
  ∀ j : ℕ, k ≤ j → j<l → Reg j = 8*Reg (j+1)-17*Reg (j+2)

theorem digit_reg (h : 2*k ≤ n) : digit n k = Reg k := by
  unfold digit Reg precision
  rw [min_eq_left (by omega : k ≤ n-k)]

theorem runs (h : 2*(l+1) ≤ n) : Run k l ↔ Chain n k l := by
  unfold Run Chain Step
  constructor <;> intro a j hj b
  · rw [digit_reg (by omega),digit_reg (by omega),digit_reg (by omega)]
    exact a j hj b
  · simpa only [digit_reg (by omega : 2*j ≤ n),digit_reg (by omega : 2*(j+1) ≤ n),
      digit_reg (by omega : 2*(j+2) ≤ n)] using a j hj b

theorem run_length (p : k ≤ l) (r : Run k l) : 2*l ≤ 3*k+2 := by
  by_cases h : 0<l
  · exact chain_length p h (by omega : 2*l+1 ≤ 2*(l+1)) ((runs (le_refl _)).mp r)
  · omega

theorem forced (e : Exception n) : Run (20*n/51+1) (n/2-1) := by
  have a := exception_large e
  apply (runs (by omega : 2*(n/2-1+1) ≤ n)).mpr
  intro j hj b
  apply band_step _ _ _ e <;> unfold Band <;> omega
end
end OMA.A274721.TraceRun

namespace OMA.A274721.TraceRun
noncomputable section
open PowerPair OMA.S_oeis_a274721
variable {n m k l d s t : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem scale (hn : 105000000<n) (h : 379*n ≤ 1000*k) : 4*5^(2*n) < 17^(3*k) := by
  apply lt_of_pow_lt_pow_left₀ 44 (by positivity)
  rw [mul_pow,← pow_mul,mul_comm (2*n),pow_mul,← pow_mul (17:ℕ)]
  have u := Nat.pow_lt_pow_left (by decide +kernel : (5:ℕ)^44 < 17^25)
    (show 2*n ≠ 0 by omega)
  have v := Nat.pow_le_pow_left (by decide : (4:ℕ) ≤ 17) 44
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt v u (pow_pos (by decide) _)) ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem regular (hn : 105000000<n) (h : 379*n ≤ 1000*k) (g : 2*k ≤ n)
    (hc : Short n c) : Reg k = (J^(n-k)*c).im := by
  have w : Window k 1 n := ⟨by omega,g,scale hn h⟩
  simpa only [Reg,entry,pair,leg,pow_one,one_mul] using congrArg Zsqrtd.im (recover w (by omega) hc)

theorem rotated (Z : GaussianInt) :
    (J^2*Z).im = 8*(J*Z).im-17*Z.im := by simp [J,sq];ring

theorem forced_long (e : Exception n) : Run ((379*n+999)/1000) (n/2-1) := by
  have a := exception_large e
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  intro j hj b
  rw [regular a (by omega) (by omega) hc,regular a (by omega) (by omega) hc,
    regular a (by omega) (by omega) hc]
  have y : J^(n-j)*c = J^2*(J^(n-(j+2))*c) := by
    rw [← mul_assoc,← pow_add,show 2+(n-(j+2))=n-j by omega]
  rw [y,rotated,← mul_assoc,← pow_succ',show n-(j+2)+1=n-(j+1) by omega]

theorem from_run (p : ∀ k l : ℕ, 39795000 ≤ k → Run k l → 22*l ≤ 29*k) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra z
  have e : Exception n := ⟨hn,z⟩
  have a := exception_large e
  have b := p _ _ (by omega) (forced_long e)
  omega
end
end OMA.A274721.TraceRun

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def L := I*star J
def D (n : ℕ) (c : GaussianInt) (j : ℕ) := L^j * (J^(n-j)*c)
def W (n : ℕ) (c : GaussianInt) (j : ℕ) := (D n c j).re

theorem eqL : 17*L^2 - 16*J*L + 17*J^2 = 0 := by decide
theorem multiply : star J * L = (⟨8,15⟩:GaussianInt) := by decide

theorem D_zero (n : ℕ) (c : GaussianInt) : D n c 0 = J^n*c := by simp [D]

theorem D_from (p : j ≤ n) : (17:GaussianInt)^j * D n c j =
    (⟨8,15⟩:GaussianInt)^j * (J^n*c) := by
  unfold D
  rw [← multiply,mul_pow,← PowerPair.take_left p,← PowerPair.power_norm,star_pow]
  ring

theorem D_div (a : h ≤ j) (b : h ≤ n-j) : (17:GaussianInt)^h ∣ D n c j := by
  unfold D L
  rw [← PowerPair.power_norm,star_pow,mul_comm (J^h),mul_pow]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow _ a) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ b) _)

theorem W_div (a : h ≤ j) (b : h ≤ n-j) : (17:ℤ)^h ∣ W n c j := by
  obtain ⟨q,hq⟩ := D_div (c:=c) a b
  have sc (x : ℤ) (Y : GaussianInt) : ((x:GaussianInt)*Y).re = x*Y.re := by simp
  refine ⟨q.re,?_⟩
  unfold W
  rw [hq,show (17:GaussianInt)^h=((17^h:ℤ):GaussianInt) by norm_cast,sc]
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
theorem D_next (p : j+2 ≤ n) (c : GaussianInt) :
    17*(D n c (j+2) + D n c j)=16*D n c (j+1) := by
  unfold D
  rw [show n-j=n-(j+2)+2 by omega,show n-(j+1)=n-(j+2)+1 by omega,
    pow_add L j 2,pow_add J _ 2,pow_succ L,pow_succ J]
  linear_combination (L^j*J^(n-(j+2))*c)*eqL

theorem W_next (p : j+2 ≤ n) (c : GaussianInt) :
    17*(W n c (j+2) + W n c j)=16*W n c (j+1) := by
  have e := congrArg Zsqrtd.re (D_next p c)
  have sc (x : ℤ) (Y : GaussianInt) : ((x:GaussianInt)*Y).re = x*Y.re := by simp
  rw [show (17:GaussianInt)=((17:ℤ):GaussianInt) by norm_cast,
      show (16:GaussianInt)=((16:ℤ):GaussianInt) by norm_cast,
      sc,sc,Zsqrtd.re_add] at e
  exact e

theorem W_zero (n : ℕ) (c : GaussianInt) : W n c 0 = (J^n*c).re := by rw [W,D_zero]

theorem W_one (hn : 0<n) (hc : (J^n*c).im = -1) :
    17*W n c 1 = 8*W n c 0+15 := by
  have a := congrArg Zsqrtd.re (D_from (c:=c) (show 1 ≤ n by omega))
  rw [pow_one,pow_one,show (17:GaussianInt) = ((17:ℤ):GaussianInt) by norm_cast,
    show ∀ x : ℤ, ∀ Z : GaussianInt, ((x:GaussianInt)*Z).re=x*Z.re by intros;simp,
    Zsqrtd.re_mul,hc] at a
  rw [W_zero,W,a]
  norm_num
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def left (j : ℕ) := if j=0 then 1 else j-1

def iter (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,j => f j
  | m+1,j => iter f m j - iter f m (left j) - iter f m (j+1)

def walks : ℕ → ℕ → ℕ
  | 0,j => if j=0 then 1 else 0
  | m+1,j => walks m j + walks m (left j) + walks m (j+1)

def central (m : ℕ) := walks m 0

theorem left_le (j : ℕ) : left j ≤ j+1 := by unfold left;split <;> omega

theorem parity (j : ℕ) : (-1:ℤ)^(left j) = -(-1:ℤ)^j := by
  cases j with
  | zero => decide
  | succ j => simp [left,pow_succ]

theorem signed (m j : ℕ) :
    iter (fun i => if i=0 then 1 else 0) m j = (-1:ℤ)^j*walks m j := by
  induction m generalizing j with
  | zero =>
    cases j <;> simp [walks,iter]
  | succ m ih =>
    rw [iter,ih,ih,ih,walks,parity,pow_succ]
    push_cast
    ring

theorem walks_bound (m j : ℕ) : walks m j ≤ 3^m := by
  induction m generalizing j with
  | zero => simp [walks];split <;> omega
  | succ m ih =>
    rw [walks,pow_succ]
    have := ih j
    have := ih (left j)
    have := ih (j+1)
    omega

theorem central_bound (m : ℕ) : central m ≤ 3^m := walks_bound _ _
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def impulse (j : ℕ) : ℤ := if j=0 then 1 else 0

theorem defect_base (hc : (J^n*c).im = -1) (a : j < n) :
    17*iter (W n c) 1 j = iter (W n c) 0 j - 30*impulse j := by
  cases j with
  | zero =>
    have g := W_one a hc
    simp only [iter,show left 0=1 by decide,impulse,if_true]
    linarith
  | succ j =>
    have g := W_next (show j+2 ≤ n by omega) c
    simp only [iter,show left (j+1)=j by simp [left],impulse,Nat.succ_ne_zero,if_false]
    linarith

theorem iter_step (f : ℕ → ℤ) (m j : ℕ) :
    iter f (m+1) j=iter f m j - iter f m (left j) - iter f m (j+1) := by rw [iter]

theorem defect (hc : (J^n*c).im = -1) (a : m+j<n) :
    17*iter (W n c) (m+1) j = iter (W n c) m j - 30*iter impulse m j := by
  induction m generalizing j with
  | zero => exact defect_base hc (by omega)
  | succ m ih =>
    have t := left_le j
    conv_lhs => rw [iter_step]
    conv_rhs => rw [iter_step,iter_step impulse]
    linear_combination ih (j:=j) (by omega) - ih (j:=left j) (by omega) -
      ih (j:=j+1) (by omega)

def moment (n : ℕ) (c : GaussianInt) (m : ℕ) := iter (W n c) m 0

theorem moment_zero (n : ℕ) (c : GaussianInt) : moment n c 0 = (J^n*c).re := W_zero _ _

theorem moment_next (hc : (J^n*c).im = -1) (a : m<n) :
    17*moment n c (m+1) = moment n c m - 30*central m := by
  have e : iter impulse m 0 = (central m:ℤ) := by
    unfold impulse central
    rw [signed,pow_zero,one_mul]
  simpa only [e,moment] using defect (j:=0) hc (show m+0<n from a)
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def expansion (m : ℕ) : ℤ := 30*∑ i ∈ range m, 17^i * (central i:ℤ)

theorem expand_next (m : ℕ) :
    expansion (m+1) = expansion m + 30*17^m*central m := by
  unfold expansion
  rw [sum_range_succ]
  ring

theorem representation (hc : (J^n*c).im=-1) (p : m ≤ n) :
    (J^n*c).re = expansion m + 17^m*moment n c m := by
  induction m with
  | zero => simp [expansion,moment_zero]
  | succ m ih =>
    rw [expand_next,pow_succ,mul_assoc ((17:ℤ)^m),moment_next hc p]
    linear_combination ih (by omega)

theorem congruent (hc : (J^n*c).im=-1) (p : m ≤ n) :
    expansion m ≡ (J^n*c).re [ZMOD 17^m] :=
  Int.modEq_iff_dvd.mpr ⟨moment n c m,by linear_combination representation hc p⟩

theorem norm_formula (hc : (J^n*c).im=-1) :
    (J^n*c).re^2+1 = (17:ℤ)^n*c.norm := by
  rw [← norm_power,← Zsqrtd.norm_mul]
  conv_rhs => rw [Zsqrtd.norm_def,hc]
  ring

theorem oriented_exists (m : ℕ) : ∃ c, (J^m*c).im=-1 := by
  cases m with
  | zero => exact ⟨-I,by decide⟩
  | succ m =>
    obtain ⟨z,_,⟨c,e⟩,_⟩ := oriented (Nat.succ_pos m) (Divisions.dot_div (Nat.succ_pos m))
    exact ⟨c,by rw [← e]; simp [I]⟩

theorem root (m : ℕ) : (17:ℤ)^m ∣ expansion m ^ 2 + 1 := by
  obtain ⟨c,hc⟩ := oriented_exists m
  have t := ((congruent hc (le_refl m)).pow 2).add (Int.ModEq.refl 1)
  rw [norm_formula hc] at t
  obtain ⟨r,e⟩ := Int.modEq_iff_dvd.mp t
  exact ⟨c.norm-r,by linear_combination -e⟩
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def p (m j : ℕ) : ℤ := walks m j

theorem p_step (m j : ℕ) :
    p (m+1) j = p m j+p m (left j)+p m (j+1) := by
  simp [p,walks]

theorem p_edge (m : ℕ) : p (m+1) 0 = p m 0 + 2*p m 1 := by
  rw [p_step,show left 0=1 by decide]
  ring

theorem p_shift (m j : ℕ) :
    p (m+1) (j+1) = p m (j+1)+p m j+p m (j+2) := by
  rw [p_step,show left (j+1)=j by simp [left]]

theorem weighted (m j : ℕ) :
    j*p (m+1) j = ((m:ℤ)+1)*(p m (left j)-p m (j+1)) := by
  induction m generalizing j with
  | zero =>
    rw [p_step]
    cases j with
    | zero => simp [left]
    | succ j =>
      cases j <;> simp [p,left,walks]
  | succ m ih =>
    cases j with
    | zero => simp [left]
    | succ j =>
      have a := ih j
      have b := ih (j+1)
      have c := ih (j+2)
      rw [show left (j+1) = j by simp [left]] at b ⊢
      rw [show left (j+2) = j+1 by simp [left]] at c
      rw [p_shift (m+1)]
      push_cast at b c ⊢
      have r := p_step m j
      have s := p_shift m (j+1)
      linear_combination a+b+c+((m:ℤ)+1)*(s-r)
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
theorem central_rec (m : ℕ) :
    (m+2)*central (m+2) = (2*m+3)*central (m+1)+3*(m+1)*central m := by
  apply Int.ofNat_injective
  change ((m:ℤ)+2)*p (m+2) 0 = (2*m+3)*p (m+1) 0+3*(m+1)*p m 0
  have a := weighted m 1
  rw [show left 1=0 by decide] at a
  norm_num at a
  linear_combination ((m:ℤ)+2)*p_edge (m+1) - ((m:ℤ)+1)*p_edge m +
    2*a+2*((m:ℤ)+1)*p_shift m 0

theorem central_odd (m : ℕ) : Odd (central m) := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t+walks m 1,by unfold central at *;rw [walks,show left 0=1 by decide,Nat.zero_add];omega⟩

def coeffs : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | m+1 =>
    let d := coeffs m
    (d.2, ((2*m+3)*d.2+3*(m+1)*d.1)/(m+2))

theorem coeffs_eq (m : ℕ) : coeffs m = (central m,central (m+1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [coeffs,ih]
    dsimp only
    rw [← central_rec,Nat.mul_div_cancel_left _ (by omega : 0 < m+2)]
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def q : ℕ → ℤ
  | 0 => 0
  | j+1 => (q j + 30 * central j + 8)/17

def digit (j : ℕ) : ℤ := (q j+30*central j+8)%17-8
def value (j : ℕ) : ℤ := expansion j-17^j*q j

theorem digit_def (j : ℕ) : digit j = q j+30*central j - 17*q (j+1) := by
  unfold digit
  rw [q.eq_2]
  omega

theorem digit_bound (j : ℕ) : -8 ≤ digit j ∧ digit j ≤ 8 := by
  unfold digit
  omega

theorem value_zero : value 0 = 0 := by simp [value,q,expansion]

theorem value_next (j : ℕ) : value (j+1) = value j+17^j*digit j := by
  unfold value
  rw [expand_next,digit_def,pow_succ]
  ring

theorem value_bound (j : ℕ) : 2*|value j| < (17:ℤ)^j := by
  induction j with
  | zero => rw [value_zero];decide
  | succ j ih =>
    have a := digit_bound j
    have b : |digit j| ≤ 8 := abs_le.mpr a
    have u := abs_add_le (value j) ((17:ℤ)^j*digit j)
    rw [abs_mul,abs_of_pos (by positivity : 0 < (17:ℤ)^j)] at u
    rw [value_next,pow_succ]
    linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (17:ℤ)^j)]

theorem value_center (j : ℕ) : (expansion j).bmod (17^j) = value j := by
  apply PowerPair.centered
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-q j,by unfold value;ring⟩
  · rw [abs_of_pos (by positivity : 0<(17:ℤ)^j)]
    exact value_bound j
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
theorem value_mod (j : ℕ) : value j ≡ expansion j [ZMOD 17^j] := by
  exact Int.modEq_iff_dvd.mpr ⟨q j,by unfold value;ring⟩

theorem value_root (j : ℕ) : (17:ℤ)^j ∣ value j ^ 2 + 1 := by
  have g := ((value_mod j).pow 2).add (Int.ModEq.refl 1)
  exact (dvd_sub_right (root j)).mp (Int.modEq_iff_dvd.mp g)

theorem difference (j : ℕ) :
    value (j+1)^2+1 = (value j^2+1)+17^j*digit j*(2*value j+17^j*digit j) := by
  rw [value_next]
  ring

theorem unit (hj : 0<j) : ¬(17:ℤ) ∣ 2*value j + 17^j*digit j := by
  have a := dvd_pow_self (17:ℤ) hj.ne'
  have b := a.trans (value_root j)
  intro d
  have g := (dvd_add_left (dvd_mul_of_dvd_left a (digit j))).mp d
  have t := ((show Prime (17:ℤ) by norm_num).dvd_or_dvd g).resolve_left (by decide)
  exact (by decide : ¬(17:ℤ) ∣ 1) ((dvd_add_right (dvd_pow t (by decide : 2≠0))).mp b)

theorem lifts (hj : 0<j) : (17:ℤ)^(j+1) ∣ value j^2+1 ↔ digit j=0 := by
  have t := value_root (j+1)
  rw [difference] at t
  constructor
  · intro h
    have a := (dvd_add_right h).mp t
    rw [pow_succ,mul_assoc,mul_dvd_mul_iff_left (by positivity)] at a
    obtain ⟨k,hk⟩ := ((show Prime (17:ℤ) by norm_num).dvd_or_dvd a).resolve_right (unit hj)
    have g := digit_bound j
    omega
  · intro h
    simpa [h] using t
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
theorem power_margin (hn : 105000000 < n) (hl : 57*n ≤ 100*j) :
    (2:ℤ)*5^n < 17^j := by
  apply lt_of_pow_lt_pow_left₀ 44 (by positivity)
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul,← pow_mul (17:ℤ)]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by decide +kernel : (5:ℤ)^44 < 17^25) (by positivity)
      (by omega : n ≠ 0)) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (by decide : (2:ℤ) ≤ 17) 44)
      (by positivity)) ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem real_bound (hc : Short n c) :
    |(J^n*c).re| < (limit5 n:ℤ) := by
  have h := norm_formula hc.1
  have u := hc.2.2
  have t : (17:ℤ)^n*(c.norm.natAbs:ℤ) ≤ (limit5 n:ℤ)^2 := by exact_mod_cast u
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs]
  rw [Int.natCast_natAbs] at t
  linarith [mul_le_mul_of_nonneg_left (le_abs_self c.norm)
    (by positivity : (0:ℤ) ≤ 17^n)]

theorem short_value (hn : 105000000 < n) (hl : 57*n ≤ 100*j) (hu : j ≤ n)
    (hc : Short n c) : value j = (J^n*c).re := by
  rw [← value_center]
  apply PowerPair.centered (congruent hc.1 hu)
  rw [abs_of_pos (by positivity : 0 < (17:ℤ)^j)]
  have g : (limit5 n:ℤ) < 5^n := by exact_mod_cast (limit_spec (show 1<n by omega)).1
  linarith [real_bound hc,power_margin hn hl]
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
theorem zeros (e : Exception n) (hl : 57*n ≤ 100*j) (hu : j<n) : digit j=0 := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  have hn := exception_large e
  have a := value_next j
  rw [short_value hn (j:=j+1) (by omega) hu hc,short_value hn hl hu.le hc] at a
  have t : (17:ℤ)^j*digit j=0 := by linarith
  exact (mul_eq_zero.mp t).resolve_left (by positivity)

theorem nonzero (e : Exception n) : digit n ≠ 0 := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  have hn := exception_large e
  intro h
  have d := (lifts (by omega : 0<n)).mpr h
  rw [short_value hn (by omega) (le_refl _) hc,norm_formula hc.1,pow_succ,
    mul_dvd_mul_iff_left (by positivity)] at d
  exact hc.2.1 (Int.natAbs_dvd_natAbs.mpr d)

theorem to_nat (j m : ℕ) :
    (17:ℤ)^m ∣ value j ^ 2 + 1 ↔ 17^m ∣ (value j).natAbs^2 + 1 := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  rw [sq_abs]

theorem criterion_digits (hn : 1<n) :
    Exception n ↔ digit n ≠ 0 ∧ (value n).natAbs < limit5 n := by
  constructor
  · intro e
    refine ⟨nonzero e,?_⟩
    obtain ⟨c,hc⟩ := (criterion e.1).mp e
    rw [short_value (exception_large e) (by omega) (le_refl _) hc]
    have b := real_bound hc
    rw [← Int.natCast_natAbs] at b
    exact_mod_cast b
  · rintro ⟨a,b⟩
    refine (exception_iff_short hn).mpr ⟨_,b,(to_nat n n).mp (value_root n),?_⟩
    exact fun d => a ((lifts (by omega)).mp ((to_nat n (n+1)).mpr d))

theorem from_digits
    (h : ∀ n : ℕ, 105000000<n → digit n ≠ 0 → ∃ j, 57*n ≤ 100*j ∧ j<n ∧ digit j ≠ 0) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra z
  have e : Exception n := ⟨hn,z⟩
  obtain ⟨j,l,u,t⟩ := h n (exception_large e) (nonzero e)
  exact t (zeros e l u)
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def point : GaussianInt := ⟨8,15⟩

def basis (k j : ℕ) : GaussianInt := (17:GaussianInt)^(k-j)*point^j

def linear (z : ℤ) (X : GaussianInt) := z*X.re+X.im

theorem product_re (hi : Z.im=-1) (X : GaussianInt) :
    (X*Z).re = linear Z.re X := by
  simp [linear,hi,mul_comm]

theorem basis_product (p : j ≤ k) (s : k ≤ n) :
    basis k j * (J^n*c) = (17:GaussianInt)^k*D n c j := by
  unfold basis point
  rw [mul_assoc,← D_from (p.trans s),← mul_assoc,← pow_add,Nat.sub_add_cancel p]

theorem basis_linear (p : j ≤ k) (s : k ≤ n) (hc : (J^n*c).im=-1) :
    linear (J^n*c).re (basis k j) = (17:ℤ)^k * W n c j := by
  rw [← product_re hc,basis_product p s,show (17:GaussianInt)^k=((17^k:ℤ):GaussianInt) by norm_cast]
  exact (show ∀ x : ℤ, ∀ Z : GaussianInt, ((x:GaussianInt)*Z).re=x*Z.re by intros;simp) _ _

theorem weight_div (a : j ≤ k) (b : k+h ≤ n) (u : (17:ℤ)^(h-j) ∣ x) :
    (17:ℤ)^h ∣ x*W n c j := by
  have w : min j h ≤ n-j := by omega
  have g := mul_dvd_mul u (W_div (c:=c) (min_le_left j h) w)
  rw [← pow_add,show h-j+min j h=h by omega] at g
  exact g
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def transform (k : ℕ) (u : ℕ → ℤ) : GaussianInt :=
  ∑ j ∈ range (k+1), (u j:GaussianInt)*basis k j

variable {u v : ℕ → ℤ}

def Admissible (n k : ℕ) (u : ℕ → ℤ) :=
  k ≤ n ∧ ∀ j ≤ k, (17:ℤ)^(n-k-j) ∣ u j

theorem linear_sum (z : ℤ) (f : ℕ → GaussianInt) (s : Finset ℕ) :
    linear z (∑ j ∈ s, f j) = ∑ j ∈ s, linear z (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [linear]
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h,← ih]
    simp [linear,mul_add]
    ring

theorem linear_mul (z a : ℤ) (Z : GaussianInt) :
    linear z ((a:GaussianInt)*Z) = a*linear z Z := by
  simp [linear]
  ring

theorem transform_div (hu : Admissible n k u) (hc : (J^n*c).im=-1) :
    (17:ℤ)^n ∣ linear (J^n*c).re (transform k u) := by
  rw [transform,linear_sum]
  apply Finset.dvd_sum
  intro j hj
  have p := Nat.le_of_lt_succ (mem_range.mp hj)
  have a := weight_div (c:=c) p (Nat.add_sub_of_le hu.1).le (hu.2 j p)
  rw [linear_mul,basis_linear p hu.1 hc,mul_left_comm]
  have d := mul_dvd_mul (dvd_refl ((17:ℤ)^k)) a
  rwa [← pow_add,Nat.add_sub_of_le hu.1] at d
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Trinomial
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y z : ℤ} {Z Y c : GaussianInt}
def Small (n : ℕ) (X : GaussianInt) :=
    (5:ℤ)^n * |X.re| + |X.im| < 17^n

theorem linear_zero (hc : Short n c) (hn : 1<n)
    (d : (17:ℤ)^n ∣ linear (J^n*c).re Z) (a : Small n Z) :
    linear (J^n*c).re Z = 0 := by
  have h : |(J^n*c).re| ≤ 5^n := (real_bound hc).le.trans
    (by exact_mod_cast (limit_spec hn).1.le)
  have b : |linear (J^n*c).re Z| < (17:ℤ)^n := by
    unfold linear
    have u := abs_add_le ((J^n*c).re*Z.re) Z.im
    rw [abs_mul] at u
    exact u.trans_lt ((add_le_add_left (mul_le_mul_of_nonneg_right h (abs_nonneg _)) _).trans_lt a)
  by_contra e
  exact b.not_ge (Int.le_of_dvd (abs_pos.mpr e) (by
    rcases le_total 0 (linear (J^n*c).re Z) with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg]))

def Works (n k : ℕ) (u : ℕ → ℤ) := Admissible n k u ∧ Small n (transform k u)

variable {u v : ℕ → ℤ}

theorem forced (hc : Short n c) (hn : 1<n) (a : Works n k u) :
    linear (J^n*c).re (transform k u) = 0 :=
  linear_zero hc hn (transform_div a.1 hc.1) a.2

theorem collinear (e : Exception n) (a : Works n k u) (b : Works n l v) :
    (transform k u).re*(transform l v).im = (transform k u).im*(transform l v).re := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  have x := forced hc e.1 a
  have y := forced hc e.1 b
  unfold linear at x y
  linear_combination (transform k u).re*y-(transform l v).re*x

theorem necessary (e : Exception n) (a : Works n k u) :
    (transform k u).re ∣ (transform k u).im := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  have x := forced hc e.1 a
  unfold linear at x
  exact ⟨-(J^n*c).re,by linear_combination x⟩
end
end OMA.A274721.Trinomial

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def A (j : ℕ) := (point^j).re
def B (j : ℕ) := (point^j).im

theorem initial : A 0 = 1 ∧ A 1 = 8 ∧ B 0 = 0 ∧ B 1 = 15 := by decide

theorem rec_point (j : ℕ) : point^(j+2) = 16*point^(j+1)-289*point^j := by
  rw [pow_add,pow_succ point j,show point^2=16*point-289 by decide]
  ring

theorem rec_A (j : ℕ) : A (j+2)=16*A (j+1)-289*A j := by
  have s (x : ℤ) (Y : GaussianInt) : ((x:GaussianInt)*Y).re = x*Y.re := by simp
  unfold A
  rw [rec_point,Zsqrtd.re_sub,← s,← s]
  norm_cast

theorem rec_B (j : ℕ) : B (j+2)=16*B (j+1)-289*B j := by
  have s (x : ℤ) (Y : GaussianInt) : ((x:GaussianInt)*Y).im = x*Y.im := by simp
  unfold B
  rw [rec_point,Zsqrtd.im_sub,← s,← s]
  norm_cast

theorem unit_A (j : ℕ) : ¬ (17:ℤ) ∣ A j := by
  cases j with
  | zero => decide
  | succ j =>
    induction j with
    | zero => decide
    | succ j ih =>
      rw [rec_A,dvd_sub_left (dvd_mul_of_dvd_left (by decide : (17:ℤ) ∣ 289) _)]
      intro h
      exact ih (((show Prime (17:ℤ) by norm_num).dvd_or_dvd h).resolve_left (by decide))

theorem div_B (j : ℕ) : 15 ∣ B j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j h1 h2 =>
    rw [rec_B]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def choose (j : ℕ) (a : ℤ) := (2*(-1)^(j+1)*a).bmod 17
def next (j : ℕ) (a : ℤ) := (a-choose j a*A (j+1))/17

theorem inverse (j : ℕ) : 2*(-1)^(j+1)*A (j+1) ≡ 1 [ZMOD 17] := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp ih
    rw [rec_A,pow_succ _ (j+1)]
    exact Int.modEq_iff_dvd.mpr ⟨q+2*(-1)^(j+1)*(A (j+1)-17*A j),by linear_combination hq⟩

theorem small (j : ℕ) (a : ℤ) : |choose j a| ≤ 8 := by
  unfold choose
  apply abs_le.mpr
  exact ⟨Int.le_bmod (by decide),Int.bmod_le (by decide)⟩

theorem choose_spec (j : ℕ) (a : ℤ) : choose j a*A (j+1) ≡ a [ZMOD 17] := by
  have g : choose j a ≡ 2*(-1)^(j+1)*a [ZMOD 17] := Int.bmod_emod
  calc
    _ ≡ 2*(-1)^(j+1)*a*A (j+1) [ZMOD 17] := g.mul_right _
    _ = 2*(-1)^(j+1)*A (j+1)*a := by ring
    _ ≡ 1*a [ZMOD 17] := (inverse j).mul_right _
    _ = _ := one_mul _

theorem next_step (j : ℕ) (a : ℤ) : 17*next j a+choose j a*A (j+1)=a := by
  unfold next
  rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (choose_spec j a))]
  ring
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem norm_AB (j : ℕ) : A j^2+B j^2=(17^j)^2 := by
  have h : (point^j).norm=((17:ℤ)^j)^2 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ,Zsqrtd.norm_mul,ih,show point.norm=289 by decide,pow_succ]
      ring
  simpa [A,B,Zsqrtd.norm_def,sq] using h

theorem bound_A (j : ℕ) : |A j| ≤ 17^j := by
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [sq_abs,← norm_AB]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem bound_B (j : ℕ) : |B j| ≤ 17^j := by
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [sq_abs,← norm_AB]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem transform_zero (u : ℕ → ℤ) : transform 0 u = (u 0:GaussianInt) := by
  simp [transform,basis]

theorem transform_succ (u : ℕ → ℤ) (k : ℕ) :
    transform (k+1) u = 17*transform k u + (u (k+1):GaussianInt)*point^(k+1) := by
  unfold transform
  rw [sum_range_succ,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have l := mem_range.mp hj
    unfold basis
    rw [show k+1-j=k-j+1 by omega,pow_succ]
    ring
  · simp [basis]
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def data : ℕ → ℤ → ℕ → ℤ
  | 0,a,_ => a
  | k+1,a,j => if j=k+1 then choose k a else data k (next k a) j

theorem data_cap (a : ℤ) (hj : 0 < j) (p : j ≤ k) : |data k a j| ≤ 8 := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [data]
    split
    · exact small _ _
    · exact ih _ (by omega)

theorem transform_step (k : ℕ) (a : ℤ) :
    transform (k+1) (data (k+1) a) =
      17*transform k (data k (next k a)) + (choose k a : GaussianInt)*point^(k+1) := by
  rw [transform_succ]
  have eq : transform k (data (k+1) a) = transform k (data k (next k a)) := by
    unfold transform
    apply sum_congr rfl
    intro j hj
    rw [data,if_neg (mem_range.mp hj).ne]
  rw [eq,data,if_pos rfl]

theorem re_step (k : ℕ) (a : ℤ) :
    (transform (k+1) (data (k+1) a)).re =
      17*(transform k (data k (next k a))).re + choose k a*A (k+1) := by
  have sc (x : ℤ) (Y : GaussianInt) : ((x:GaussianInt)*Y).re = x*Y.re := by simp
  rw [transform_step,Zsqrtd.re_add,show (17:GaussianInt)=((17:ℤ):GaussianInt) by norm_cast,sc,sc]
  rfl

theorem real (k : ℕ) (a : ℤ) : (transform k (data k a)).re = a := by
  induction k generalizing a with
  | zero => simp [transform_zero,data]
  | succ k ih => rw [re_step,ih,next_step]

def wave (k : ℕ) (a : ℤ) := (transform k (data k a)).im

theorem wave_zero (a : ℤ) : wave 0 a = 0 := by simp [wave,transform_zero]

theorem wave_step (k : ℕ) (a : ℤ) :
    wave (k+1) a = 17*wave k (next k a)+choose k a*B (k+1) := by
  have sc (x : ℤ) (Y : GaussianInt) : ((x:GaussianInt)*Y).im = x*Y.im := by simp
  unfold wave
  rw [transform_step,Zsqrtd.im_add,show (17:GaussianInt)=((17:ℤ):GaussianInt) by norm_cast,sc,sc]
  rfl
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem wave_bound (k : ℕ) (a : ℤ) : |wave k a| ≤ 8*k*(17:ℤ)^k := by
  induction k generalizing a with
  | zero => simp [wave_zero]
  | succ k ih =>
    rw [wave_step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<17)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih _) (by norm_num))
      (mul_le_mul (small k a) (bound_B _) (abs_nonneg _) (by norm_num))).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem constant_bound (k : ℕ) (a : ℤ) :
    |data k a 0| * 17^k ≤ |a|+8*k*(17:ℤ)^k := by
  induction k generalizing a with
  | zero => simp [data]
  | succ k ih =>
    have b : 17*|next k a| ≤ |a|+8*(17:ℤ)^(k+1) := by
      have g : 17*next k a=a-choose k a*A (k+1) := by linarith [next_step k a]
      calc
        _ = |a-choose k a*A (k+1)| := by rw [← g,abs_mul];norm_num
        _ ≤ _ := (abs_sub _ _).trans (by
          rw [abs_mul]
          gcongr
          · exact small _ _
          · exact bound_A _)
    rw [data,if_neg (by omega)]
    push_cast
    rw [pow_succ]
    rw [pow_succ] at b
    linarith [ih (next k a)]

theorem wave_dvd (k : ℕ) (a : ℤ) : 15 ∣ wave k a := by
  induction k generalizing a with
  | zero => simp [wave_zero]
  | succ k ih =>
    rw [wave_step]
    exact dvd_add (dvd_mul_of_dvd_right (ih _) _) (dvd_mul_of_dvd_right (div_B _) _)
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem choose_unique (j : ℕ) (h : y*A (j+1) ≡ a [ZMOD 17]) (b : |y| ≤ 8) :
    y = choose j a := by
  have v := h.symm.mul_left (2*(-1)^(j+1))
  rw [mul_comm y (A (j+1)),← mul_assoc] at v
  have u : 2*(-1)^(j+1)*a ≡ y [ZMOD 17] := by
    calc
      _ ≡ 2*(-1)^(j+1)*A (j+1)*y [ZMOD 17] := v
      _ ≡ 1*y [ZMOD 17] := (inverse j).mul_right _
      _ = _ := one_mul _
  have t := Seventh.center_eq u (show 2*|y| < |(17:ℤ)| by norm_num;omega)
  exact t.symm

theorem real_step (u : ℕ → ℤ) (k : ℕ) :
    (transform (k+1) u).re = 17*(transform k u).re + u (k+1)*A (k+1) := by
  have sc (x : ℤ) (Y : GaussianInt) : ((x:GaussianInt)*Y).re = x*Y.re := by simp
  rw [transform_succ,Zsqrtd.re_add,show (17:GaussianInt)=((17:ℤ):GaussianInt) by norm_cast,sc,sc]
  rfl

theorem unique (u : ℕ → ℤ) (p : (transform k u).re=a)
    (h : ∀ j, 0<j → j ≤ k → |u j| ≤ 8) (b : j ≤ k) :
    u j = data k a j := by
  induction k generalizing a with
  | zero =>
    have : j=0 := by omega
    subst j
    simpa [transform_zero,data] using p
  | succ k ih =>
    rw [real_step] at p
    have t := choose_unique (a:=a) (y:=u (k+1)) k (Int.modEq_iff_dvd.mpr
      ⟨(transform k u).re,by linarith⟩) (h _ (by omega) le_rfl)
    rw [data]
    split
    · subst j;exact t
    · apply ih _ (fun _ x y => h _ x (by omega)) (by omega)
      rw [t] at p
      linarith [next_step k a]
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem full (k : ℕ) (u : ℕ → ℤ) : Admissible k k u := by
  exact ⟨le_refl _,fun j _ => by simp⟩

theorem raw (hc : (J^n*c).im=-1) (hk : k ≤ n) (a : ℤ) :
    (17:ℤ)^k ∣ (J^n*c).re*a+wave k a := by
  have p := PowerPair.take_left hk c
  have d := transform_div (full k (data k a))
    (show (J^k*(J^(n-k)*c)).im=-1 by rw [p,hc])
  rw [p,linear,real] at d
  exact d

theorem residue (hc : (J^n*c).im=-1) (hk : k ≤ n) (a : ℤ) :
    wave k a ≡ -((J^n*c).re*a) [ZMOD 17^k] := by
  rw [Int.modEq_iff_dvd,sub_eq_add_neg,← neg_add,dvd_neg]
  exact raw hc hk a

theorem rounded (hc : (J^n*c).im=-1) (hk : k ≤ n)
    (g : 2*|(J^n*c).re*a| < 17^k) :
    (wave k a).bmod (17^k) = -((J^n*c).re*a) := by
  apply PowerPair.centered (residue hc hk a)
  simpa [abs_of_pos (by positivity : (0:ℤ)<17^k)] using g

theorem centered (hc : Short n c) (hn : 105000000 < n) (hk : k ≤ n)
    (h : 57*n ≤ 100*k) : (wave k 1).bmod (17^k) = -(J^n*c).re := by
  rw [rounded hc.1 hk, mul_one]
  rw [mul_one]
  have g : (limit5 n:ℤ)<5^n := by exact_mod_cast (limit_spec (show 1<n by omega)).1
  linarith [real_bound hc,power_margin hn h]
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
theorem frequency (hc : Short n c) (hn : 105000000 < n)
    (hk : k ≤ n) (h : 57*n ≤ 100*k) :
    ∃ v : ℤ, |v| ≤ 8*k ∧ wave k 1=17^k*v-(J^n*c).re ∧
      (J^n*c).re ≡ 17^k*v [ZMOD 15] := by
  obtain ⟨v,hv⟩ := raw hc.1 hk 1
  rw [mul_one] at hv
  refine ⟨v,?_,by linarith,Int.modEq_iff_dvd.mpr ?_⟩
  · have g := real_bound hc
    have m : (limit5 n:ℤ)<5^n := by exact_mod_cast (limit_spec (show 1<n by omega)).1
    have t := abs_add_le (J^n*c).re (wave k 1)
    rw [hv,abs_mul,abs_of_pos (by positivity : 0<(17:ℤ)^k)] at t
    by_contra! u
    have a : 8*(k:ℤ)+1 ≤ |v| := by omega
    linarith [power_margin hn h,wave_bound k 1,
      mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (17:ℤ)^k)]
  · rw [← hv,add_sub_cancel_left]
    exact wave_dvd k 1

theorem small_period (hc : Short n c) (hn : 105000000 < n)
    (hk : k+1 ≤ n) (h : 57*n ≤ 100*k) :
    ∃ v : ℤ, |v| ≤ 144*(k:ℤ)+136 ∧ 15 ∣ v ∧
      wave (k+1) 1-wave k 1=17^k*v := by
  obtain ⟨a,l,r,_⟩ := frequency hc hn hk (show 57*n ≤ 100*(k+1) by omega)
  obtain ⟨b,u,t,_⟩ := frequency hc hn (by omega : k ≤ n) h
  have p : wave (k+1) 1-wave k 1=17^k*(17*a-b) := by rw [r,t];ring
  refine ⟨17*a-b,?_,?_,p⟩
  · rw [abs_le] at l u ⊢
    omega
  · have f : IsCoprime (15:ℤ) (17^k) :=
      (show IsCoprime (15:ℤ) 17 by rw [Int.isCoprime_iff_nat_coprime];decide).pow_right
    exact f.dvd_of_dvd_mul_left (p ▸ dvd_sub (wave_dvd (k+1) 1) (wave_dvd k 1))
end
end OMA.A274721.Balanced

namespace OMA.A274721.Balanced
noncomputable section
open Trinomial Finset OMA.S_oeis_a274721
variable {n m k l d s t j r h : ℕ} {a b x y : ℤ} {Z Y c : GaussianInt}
def freq : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => Polynomial.X
  | j+2 => Polynomial.X * freq (j+1) - freq j

def readAt (P : Polynomial ℤ) := P.eval₂ (Int.castRingHom ℚ) (16/17 : ℚ)

theorem read_step (j : ℕ) : readAt (freq (j+2)) =
    16/17*readAt (freq (j+1))-readAt (freq j) := by
  simp [readAt,freq]

theorem read_eq (j : ℕ) : (17:ℚ)^j * readAt (freq j) = 2*(A j:ℚ) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [readAt,freq,initial.1]
  | one => norm_num [readAt,freq,initial.2.1]
  | more j h g =>
    rw [read_step,rec_A]
    push_cast
    linear_combination 16*g-289*h

def chart : ℕ → (ℕ → ℤ) → Polynomial ℤ
  | 0,u => Polynomial.C (u 0)*freq 0
  | k+1,u => chart k u + Polynomial.C (u (k+1))*freq (k+1)

theorem chart_eval (u : ℕ → ℤ) (k : ℕ) :
    (17:ℚ)^k * readAt (chart k u) = 2*((transform k u).re:ℚ) := by
  induction k with
  | zero =>
    simp only [chart,readAt,Polynomial.eval₂_mul,Polynomial.eval₂_C]
    simp [transform_zero,freq,mul_comm]
  | succ k ih =>
    have h : readAt (chart (k+1) u) = readAt (chart k u) +
        u (k+1)*readAt (freq (k+1)) := by
      simp only [chart,readAt,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C]
      rfl
    rw [h,real_step]
    push_cast
    linear_combination 17*ih+(u (k+1):ℚ)*read_eq (k+1)

theorem at_one (k : ℕ) : readAt (chart k (data k 1)) = 2/17^k := by
  rw [eq_div_iff (by positivity),mul_comm,chart_eval,real]
  norm_num
end
end OMA.A274721.Balanced

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
def E (n : ℕ) := 1 + 15*17^n

theorem order16 (n : ℕ) : 16 ∣ E n := by
  have d := (show 17 ≡ 1 [MOD 16] by decide).pow n
  rw [one_pow] at d
  unfold E
  exact Nat.modEq_zero_iff_dvd.mp (((d.mul_left 15).add_left 1).trans (by decide))

theorem base2 (n : ℕ) : (2:ℤ)^E n ≡ 1 [ZMOD 17] := by
  obtain ⟨m,e⟩ := order16 n
  rw [e,pow_mul]
  simpa using (show (2:ℤ)^16 ≡ 1 [ZMOD 17] by decide).pow m

theorem base3 (n : ℕ) : (3:ℤ)^E n ≡ ((2:ℤ)^E n)^6 [ZMOD 17^2] := by
  obtain ⟨m,e⟩ := order16 n
  rw [e,← pow_mul,mul_right_comm (16:ℕ),pow_mul,pow_mul (2:ℤ) (16*6)]
  exact (show (3:ℤ)^16 ≡ 2^(16*6) [ZMOD 17^2] by decide).pow m

theorem fourth (g : z^2 ≡ -1 [ZMOD 17^n]) : z^4 ≡ 1 [ZMOD 17^n] := by
  have q := g.pow 2
  rw [← pow_mul,show (-1:ℤ)^2=1 by decide] at q
  exact q

theorem degree (n : ℕ) : ∃ s : ℕ, 15*17^n = 4*s+3 := by
  induction n with
  | zero => exact ⟨3,rfl⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s*17+12,by rw [pow_succ,← mul_assoc,h];omega⟩
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
theorem sum_mod {ι : Type} {f g : ι → ℤ} {w : ℤ} (s : Finset ι)
    (p : ∀ i ∈ s, f i ≡ g i [ZMOD w]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD w] := by
  rw [Int.modEq_iff_dvd,← sum_sub_distrib]
  exact dvd_sum (fun i h => Int.modEq_iff_dvd.mp (p i h))

theorem geom_div (p : x ≡ y [ZMOD 17]) :
    (17:ℤ) ∣ ∑ i ∈ range 17, y^i*x^(16-i) := by
  have q : (∑ i ∈ range 17, y^i*x^(16-i)) ≡ ∑ _i ∈ range 17, x^16 [ZMOD 17] := by
    apply sum_mod
    intro i hi
    have l := mem_range.mp hi
    rw [← show x^i*x^(16-i)=x^16 by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    exact (p.symm.pow _).mul_right _
  apply Int.modEq_zero_iff_dvd.mp
  refine q.trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

theorem lift_pow (p : x ≡ y [ZMOD 17]) (n : ℕ) :
    x^(17^n) ≡ y^(17^n) [ZMOD 17^(n+1)] := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    have d := mul_dvd_mul (geom_div (p.pow (17^n))) (Int.modEq_iff_dvd.mp ih)
    rw [Int.modEq_iff_dvd,pow_succ (17:ℕ),pow_mul,pow_mul,pow_succ' (17:ℤ)]
    rw [← geom_sum₂_mul] 
    exact d
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
theorem twist (p : x ≡ y [ZMOD 17]) (g : y^4 ≡ 1 [ZMOD 17^n]) :
    x^E n ≡ x*y^3 [ZMOD 17^n] := by
  have q : x^(17^n) ≡ y^(17^n) [ZMOD 17^n] :=
    (lift_pow p n).of_dvd (pow_dvd_pow _ (by omega))
  obtain ⟨s,hs⟩ := degree n
  rw [E,pow_add,pow_one]
  apply Int.ModEq.mul_left
  have d := q.pow 15
  rw [← pow_mul,← pow_mul,mul_comm (17^n) 15] at d
  apply d.trans
  rw [hs,pow_add,pow_mul]
  simpa only [one_pow,one_mul] using (g.pow s).mul_right (y^3)

theorem real_plus (p : u ≡ 1 [ZMOD 17]) (n : ℕ) :
    u^E n ≡ u [ZMOD 17^n] := by
  simpa using twist p (n:=n) (by simp)

theorem real_minus (p : u ≡ -1 [ZMOD 17]) (n : ℕ) :
    u^E n ≡ -u [ZMOD 17^n] := by
  simpa using twist p (n:=n) (by norm_num)

theorem imag_minus (p : u ≡ -4 [ZMOD 17]) (hz : z ≡ -4 [ZMOD 17])
    (g : z^2 ≡ -1 [ZMOD 17^n]) : u^E n ≡ (-u)*z [ZMOD 17^n] := by
  apply (twist (p.trans hz.symm) (fourth g)).trans
  rw [pow_succ]
  simpa using (g.mul_right z).mul_left u

theorem imag_plus (p : u ≡ 4 [ZMOD 17]) (hz : z ≡ -4 [ZMOD 17])
    (g : z^2 ≡ -1 [ZMOD 17^n]) : u^E n ≡ u*z [ZMOD 17^n] := by
  have m : -z ≡ 4 [ZMOD 17] := by simpa using hz.neg
  have t : (-z)^2 ≡ -1 [ZMOD 17^n] := by simpa using g
  apply (twist (p.trans m.symm) (fourth t)).trans
  rw [pow_succ]
  simpa using (t.mul_right (-z)).mul_left u
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
abbrev Index := ℕ × ℕ

def coeff (h : ℕ) (e : Index) (i j : ℕ) : ℤ :=
  (e.2.choose j:ℤ)*(e.1+h*(e.2-j)).choose i

def mono (X Y : ℤ) (e : Index) := X^e.1*Y^e.2

theorem taylor (X : ℤ) (a K : ℕ) (ha : a<K) :
    X^a = ∑ i ∈ range K, (a.choose i:ℤ)*(X-1)^i := by
  have h := add_pow (X-1) 1 a
  rw [sub_add_cancel] at h
  rw [h]
  trans ∑ i ∈ range (a+1), (a.choose i:ℤ)*(X-1)^i
  · apply sum_congr rfl
    intro i _
    simp [mul_comm]
  · apply sum_subset (range_mono ha)
    intro i _ hi
    rw [mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (by omega : a < i)]

theorem taylor_pair (e : Index) (X Y : ℤ) (h K L : ℕ)
    (hk : e.1+h*e.2<K) (hl : e.2<L) :
    mono X Y e = ∑ j ∈ range L, ∑ i ∈ range K,
      coeff h e i j*(X-1)^i*(Y-X^h)^j := by
  have u := add_pow (Y-X^h) (X^h) e.2
  rw [sub_add_cancel] at u
  rw [mono,u,mul_sum]
  have s : range (e.2+1) ⊆ range L := range_mono hl
  rw [← sum_subset s (f:=fun j => ∑ i ∈ range K, coeff h e i j*(X-1)^i*(Y-X^h)^j)
    (by intro j _ hj;rw [mem_range] at hj;simp [coeff,Nat.choose_eq_zero_of_lt (by omega : e.2<j)])]
  apply sum_congr rfl
  intro j _
  have w := taylor X (e.1+h*(e.2-j)) K ((Nat.add_le_add_left
    (Nat.mul_le_mul_left h (Nat.sub_le _ _)) _).trans_lt hk)
  rw [pow_add,pow_mul] at w
  trans (e.2.choose j:ℤ)*(∑ i ∈ range K, ((e.1+h*(e.2-j)).choose i:ℤ)*(X-1)^i)*(Y-X^h)^j
  · rw [← w];ring
  · rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    unfold coeff
    ring
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
def eval (S : Finset Index) (w : Index → ℤ) (X Y : ℤ) :=
  ∑ e ∈ S, w e*mono X Y e

def moment (S : Finset Index) (w : Index → ℤ) (h i j : ℕ) :=
  ∑ e ∈ S, w e*coeff h e i j

variable {S : Finset Index} {w : Index → ℤ}

theorem expand_eval (X Y : ℤ) (hk : ∀ e ∈ S, e.1+h*e.2<k) (hl : ∀ e ∈ S, e.2<l) :
    eval S w X Y = ∑ j ∈ range l, ∑ i ∈ range k,
      moment S w h i j*(X-1)^i*(Y-X^h)^j := by
  trans ∑ e ∈ S, ∑ j ∈ range l, ∑ i ∈ range k,
      w e*(coeff h e i j*(X-1)^i*(Y-X^h)^j)
  · apply sum_congr rfl
    intro e he
    rw [taylor_pair e X Y h k l (hk _ he) (hl _ he)]
    simp_rw [mul_sum]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    unfold moment
    simp_rw [sum_mul,mul_assoc]

def Vanish (S : Finset Index) (w : Index → ℤ) (n h r : ℕ) :=
  ∀ i j : ℕ, i+r*j < n → (17:ℤ)^(n-(i+r*j)) ∣ moment S w h i j

theorem each_div (p : X ≡ 1 [ZMOD 17]) (q : Y ≡ X^h [ZMOD 17^r])
    (u : Vanish S w n h r) (i j : ℕ) :
    (17:ℤ)^n ∣ moment S w h i j*(X-1)^i*(Y-X^h)^j := by
  have a := pow_dvd_pow_of_dvd (Int.modEq_iff_dvd.mp p.symm) i
  have b := pow_dvd_pow_of_dvd (Int.modEq_iff_dvd.mp q.symm) j
  rw [← pow_mul] at b
  have g : (17:ℤ)^(n-(i+r*j)) ∣ moment S w h i j := by
    by_cases z : i+r*j<n
    · exact u i j z
    · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero];exact one_dvd _
  have d := mul_dvd_mul (mul_dvd_mul g a) b
  rw [← pow_add,← pow_add] at d
  exact (pow_dvd_pow _ (by omega : n ≤ n-(i+r*j)+i+r*j)).trans d
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
def good (x : ℤ) : Prop :=
  x ≡ 1 [ZMOD 17] ∨ x ≡ -1 [ZMOD 17] ∨ x ≡ 4 [ZMOD 17] ∨ x ≡ -4 [ZMOD 17]

def A (x : ℤ) :=
  if x ≡ 1 [ZMOD 17] then x else if x ≡ -1 [ZMOD 17] then -x else 0

def B (x : ℤ) :=
  if x ≡ 4 [ZMOD 17] then x else if x ≡ -4 [ZMOD 17] then -x else 0

theorem apart (p : x ≡ y [ZMOD 17]) (q : ¬y ≡ z [ZMOD 17]) : ¬x ≡ z [ZMOD 17] :=
  fun u => q (p.symm.trans u)

theorem projected (hz : z ≡ -4 [ZMOD 17]) (g : z^2 ≡ -1 [ZMOD 17^n])
    (u : good x) : x^E n ≡ A x+B x*z [ZMOD 17^n] := by
  unfold A B
  rcases u with t|t|t|t
  · simpa [t,apart t (by decide : ¬(1:ℤ) ≡ 4 [ZMOD 17]),
      apart t (by decide : ¬(1:ℤ) ≡ -4 [ZMOD 17])] using real_plus t n
  · simpa [t,apart t (by decide : ¬(-1:ℤ) ≡ 1 [ZMOD 17]),
      apart t (by decide : ¬(-1:ℤ) ≡ 4 [ZMOD 17]),
      apart t (by decide : ¬(-1:ℤ) ≡ -4 [ZMOD 17])] using real_minus t n
  · simpa [t,apart t (by decide : ¬(4:ℤ) ≡ 1 [ZMOD 17]),
      apart t (by decide : ¬(4:ℤ) ≡ -1 [ZMOD 17])] using imag_plus t hz g
  · simpa [t,apart t (by decide : ¬(-4:ℤ) ≡ 1 [ZMOD 17]),
      apart t (by decide : ¬(-4:ℤ) ≡ -1 [ZMOD 17]),
      apart t (by decide : ¬(-4:ℤ) ≡ 4 [ZMOD 17])] using imag_minus t hz g
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
variable {S : Finset Index} {w : Index → ℤ}

theorem eval_div (p : X ≡ 1 [ZMOD 17]) (q : Y ≡ X^h [ZMOD 17^r])
    (u : Vanish S w n h r) : (17:ℤ)^n ∣ eval S w X Y := by
  let K : ℕ := S.sup (fun e => e.1+h*e.2)+1
  let L : ℕ := S.sup Prod.snd+1
  have k : ∀ e ∈ S, e.1+h*e.2<K := fun e he =>
    Nat.lt_succ_of_le (le_sup (f:= fun e => e.1+h*e.2) he)
  have l : ∀ e ∈ S, e.2<L := fun e he => Nat.lt_succ_of_le (le_sup (f:=Prod.snd) he)
  rw [expand_eval X Y k l]
  exact dvd_sum fun j _ => dvd_sum fun i _ => each_div p q u i j

def coord (f : ℤ → ℤ) (S : Finset Index) (w : Index → ℤ) (X Y : ℤ) :=
  ∑ e ∈ S, w e * f (mono X Y e)

theorem power_mono (e : Index) (X Y : ℤ) (n : ℕ) :
    mono (X^E n) (Y^E n) e = mono X Y e ^ E n := by
  unfold mono
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm (E n) e.1,mul_comm (E n) e.2]

theorem coordinates (hz : z ≡ -4 [ZMOD 17]) (g : z^2 ≡ -1 [ZMOD 17^n])
    (p : ∀ e ∈ S, good (mono X Y e)) (w : Index → ℤ) :
    eval S w (X^E n) (Y^E n) ≡ coord A S w X Y + coord B S w X Y*z [ZMOD 17^n] := by
  unfold eval coord
  rw [sum_mul,← sum_add_distrib]
  apply sum_mod
  intro e he
  rw [power_mono,mul_assoc,← mul_add]
  exact (projected hz g (p e he)).mul_left _
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
variable {S : Finset Index} {w : Index → ℤ}

theorem signed_div (hz : z ≡ -4 [ZMOD 17]) (g : z^2 ≡ -1 [ZMOD 17^n])
    (p : ∀ e ∈ S, good (mono X Y e))
    (q : X^E n ≡ 1 [ZMOD 17]) (t : Y^E n ≡ (X^E n)^h [ZMOD 17^r])
    (u : Vanish S w n h r) :
    (17:ℤ)^n ∣ coord A S w X Y + coord B S w X Y*z := by
  have a := Int.modEq_iff_dvd.mp (coordinates hz g p w)
  exact (dvd_sub_left (eval_div q t u)).mp a

theorem sign (hc : (J^n*c).im=-1) (hn : 0<n) :
    (J^n*c).re ≡ -4 [ZMOD 17] := by
  have p := (Trinomial.congruent hc (show 1 ≤ n by omega)).symm
  rw [pow_one] at p
  exact p.trans (by decide)

theorem square (hc : (J^n*c).im=-1) :
    (J^n*c).re^2 ≡ -1 [ZMOD 17^n] := by
  exact Int.modEq_iff_dvd.mpr ⟨-c.norm,by linear_combination -Trinomial.norm_formula hc⟩

theorem linear (hc : (J^n*c).im=-1) (hn : 0<n)
    (p : ∀ e ∈ S, good (mono X Y e))
    (q : X^E n ≡ 1 [ZMOD 17]) (t : Y^E n ≡ (X^E n)^h [ZMOD 17^r])
    (u : Vanish S w n h r) :
    (17:ℤ)^n ∣ Trinomial.linear (J^n*c).re ⟨coord B S w X Y,coord A S w X Y⟩ := by
  have a := signed_div (sign hc hn) (square hc) p q t u
  rw [add_comm,mul_comm (coord B _ _ _ _)] at a
  exact a
end
end OMA.A274721.Grid

namespace OMA.A274721.Grid
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v X Y : ℤ}
structure Test (n : ℕ) where
  S : Finset Index
  w : Index → ℤ
  X : ℤ
  Y : ℤ
  h : ℕ
  r : ℕ
  support : ∀ e ∈ S, good (mono X Y e)
  first : X^E n ≡ 1 [ZMOD 17]
  second : Y^E n ≡ (X^E n)^h [ZMOD 17^r]
  rows : Vanish S w n h r
  size : (5:ℤ)^n*|coord B S w X Y|+|coord A S w X Y| < 17^n

def Test.re (t : Test n) := coord A t.S t.w t.X t.Y
def Test.im (t : Test n) := coord B t.S t.w t.X t.Y

def pair23 (S : Finset Index) (w : Index → ℤ)
    (p : ∀ e ∈ S, good (mono 2 3 e)) (q : Vanish S w n 6 2)
    (s : (5:ℤ)^n*|coord B S w 2 3|+|coord A S w 2 3| < 17^n) : Test n :=
  ⟨S,w,2,3,6,2,p,base2 _,base3 _,q,s⟩

theorem Test.force (t : Test n) (hc : Short n c) (hn : 1<n) :
    (J^n*c).re*t.im+t.re=0 :=
  Trinomial.linear_zero hc hn (linear hc.1 (by omega) t.support t.first t.second t.rows) t.size

theorem Test.dvd (t : Test n) (e : Exception n) : t.im ∣ t.re := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  exact ⟨-(J^n*c).re,by linear_combination t.force hc e.1⟩

theorem Test.necessary (t u : Test n) (e : Exception n) : t.im*u.re=t.re*u.im := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  linear_combination t.im*u.force hc e.1-u.im*t.force hc e.1

theorem from_grid (p : ∀ n : ℕ, 105000000<n →
    (∃ t : Test n, ¬ t.im ∣ t.re) ∨ ∃ t u : Test n, t.im*u.re ≠ t.re*u.im) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra z
  have e : Exception n := ⟨hn,z⟩
  rcases p n (exception_large e) with ⟨t,a⟩ | ⟨t,u,a⟩
  · exact a (t.dvd e)
  · exact a (t.necessary u e)
end
end OMA.A274721.Grid

namespace OMA.A274721.GridCurve
noncomputable section
open Finset Polynomial OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {P Q : Polynomial ℤ} {Z Y c : GaussianInt}
def S (P : Polynomial ℤ) := P.comp (X+1)
def Conditions (n : ℕ) (P : Polynomial ℤ) :=
  ∀ j : ℕ, j<n → (17:ℤ)^(n-j) ∣ (S P).coeff j

theorem evaluate (p : Conditions n P) (q : x ≡ 1 [ZMOD 17]) :
    (17:ℤ)^n ∣ P.eval x := by
  have e : P.eval x = (S P).eval (x-1) := by simp [S,eval_comp]
  rw [e,eval_eq_sum_range]
  apply dvd_sum
  intro i hi
  have d := pow_dvd_pow_of_dvd (Int.modEq_iff_dvd.mp q.symm) i
  rcases lt_or_ge i n with a|a
  · have b := mul_dvd_mul (p i a) d
    rwa [← pow_add,Nat.sub_add_cancel a.le] at b
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ a).trans d) _

def point (P : Polynomial ℤ) : GaussianInt := P.eval₂ (Int.castRingHom GaussianInt) (4*I)
def read (z : ℤ) (Z : GaussianInt) := Z.re+Z.im*z

theorem read_mul (g : z^2 ≡ -1 [ZMOD 17^n]) (Z Y : GaussianInt) :
    read z (Z*Y) ≡ read z Z*read z Y [ZMOD 17^n] := by
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp g
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-r*Z.im*Y.im,?_⟩
  simp only [read,Zsqrtd.re_mul,Zsqrtd.im_mul]
  linear_combination -Z.im*Y.im*hr

theorem substitute (g : z^2 ≡ -1 [ZMOD 17^n]) (P : Polynomial ℤ) :
    read z (point P) ≡ P.eval (4*z) [ZMOD 17^n] := by
  induction P using Polynomial.induction_on with
  | C a => unfold point; rw [eval₂_C, eval_C];simp [read]
  | add P Q h k =>
    rw [eval_add,show read z (point (P+Q)) = read z (point P)+read z (point Q) by
      unfold point read;rw [eval₂_add,Zsqrtd.re_add,Zsqrtd.im_add];ring]
    exact h.add k
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,eval_mul,eval_X]
    rw [show ∀ P : Polynomial ℤ, point (P*X) = point P*(4*I) by
      intro P; unfold point;rw [eval₂_mul,eval₂_X]]
    apply (read_mul g _ _).trans
    rw [show read z (4*I) = 4*z by simp [read,I]]
    exact ih.mul_right _
end
end OMA.A274721.GridCurve

namespace OMA.A274721.GridCurve
noncomputable section
open Finset Polynomial OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {P Q : Polynomial ℤ} {Z Y c : GaussianInt}
theorem raw (hc : (J^n*c).im=-1) (hn : 0<n) (p : Conditions n P) :
    (17:ℤ)^n ∣ read (J^n*c).re (point P) := by
  apply (substitute (Grid.square hc) P).dvd_iff.mpr
  exact evaluate p (((Grid.sign hc hn).mul_left 4).trans (by decide))

theorem scaled (x z : ℤ) (Y : GaussianInt) : read z (x*Y) = x*read z Y := by
  simp [read]; ring

theorem remove (hc : (J^n*c).im=-1) (hn : 0<n) (p : Conditions n P)
    (q : IsCoprime (17:ℤ) x) (f : point P=x*Y) :
    (17:ℤ)^n ∣ read (J^n*c).re Y := by
  have u := raw hc hn p
  rw [f,scaled] at u
  exact q.pow_left.dvd_of_dvd_mul_left u

def Good (n : ℕ) (Y : GaussianInt) :=
  (5:ℤ)^n*|Y.im| + |Y.re| < 17^n

structure Test (n : ℕ) where
  P : Polynomial ℤ
  p : Conditions n P
  d : ℤ
  q : IsCoprime (17:ℤ) d
  Y : GaussianInt
  f : point P=d*Y
  size : Good n Y

theorem Test.force (t : Test n) (hc : Short n c) (hn : 1<n) :
    (J^n*c).re*t.Y.im+t.Y.re=0 := by
  apply Trinomial.linear_zero (Z:=⟨t.Y.im,t.Y.re⟩) hc hn _ t.size
  have p := remove hc.1 (by omega) t.p t.q t.f
  simpa only [Trinomial.linear,read,add_comm,mul_comm] using p

theorem Test.dvd (t : Test n) (e : Exception n) : t.Y.im ∣ t.Y.re := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  exact ⟨-(J^n*c).re,by linear_combination t.force hc e.1⟩

theorem Test.parallel (t u : Test n) (e : Exception n) :
    t.Y.im*u.Y.re=t.Y.re*u.Y.im := by
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  linear_combination t.Y.im*u.force hc e.1-u.Y.im*t.force hc e.1
end
end OMA.A274721.GridCurve

namespace OMA.A274721.GridCurve
noncomputable section
open Finset Polynomial OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {P Q : Polynomial ℤ} {Z Y c : GaussianInt}
def cell (j b : ℕ) : Polynomial ℤ := X^j*(2-X^2)^b

theorem point_mul (P Q : Polynomial ℤ) : point (P*Q) = point P*point Q := by
  exact eval₂_mul _ _

theorem point_pow (P : Polynomial ℤ) (k : ℕ) : point (P^k) = point P^k := by
  exact eval₂_pow _ _ _

theorem point_c (x : ℤ) : point (C x) = (x:GaussianInt) := by
  unfold point; rw [eval₂_C]; rfl

theorem point_X : point X = 4*I := eval₂_X _ _

theorem aux18 : point (2-X^2) = 18 := by
  unfold point
  rw [eval₂_sub,eval₂_pow,eval₂_X,show (2:Polynomial ℤ) = C 2 by norm_num,eval₂_C]
  change (2:GaussianInt) - (4*I)^2 = 18
  decide +kernel

theorem point_cell (j b : ℕ) :
    point (cell j b) = (2:GaussianInt)^(2*j+b)*3^(2*b)*I^j := by
  rw [cell,point_mul,point_pow,point_pow,point_X,aux18,pow_add,pow_mul,pow_mul,
    show (4:GaussianInt)=2^2 by norm_num,show (18:GaussianInt)=2*3^2 by norm_num,
    mul_pow,mul_pow]
  ring

abbrev Cells := Finset (ℕ × ℕ)
abbrev Weights := (ℕ × ℕ) → ℤ

def design (U : Cells) (w : Weights) : Polynomial ℤ :=
  ∑ e ∈ U, C (w e)*cell e.1 e.2

def residual (a b : ℕ) (U : Cells) (w : Weights) : GaussianInt :=
  ∑ e ∈ U, (w e:GaussianInt)*(2^(2*e.1+e.2-a)*3^(2*e.2-b)*I^e.1)

def Within (a b : ℕ) (U : Cells) :=
  ∀ e ∈ U, a ≤ 2*e.1+e.2 ∧ b ≤ 2*e.2
end
end OMA.A274721.GridCurve

namespace OMA.A274721.GridCurve
noncomputable section
open Finset Polynomial OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {P Q : Polynomial ℤ} {Z Y c : GaussianInt}
variable {U : Cells} {w : Weights}

theorem clear (p : Within a b U) (w : Weights) :
    point (design U w)= ↑((2:ℤ)^a*3^b)*residual a b U w := by
  unfold design point residual
  push_cast
  rw [eval₂_finsetSum,mul_sum]
  apply sum_congr rfl
  intro e he
  change point (C (w e)*cell e.1 e.2) = _
  rw [point_mul,point_c,point_cell]
  obtain ⟨hl,hr⟩ := p e he
  conv_lhs =>
    rw [← Nat.add_sub_of_le hl,← Nat.add_sub_of_le hr,pow_add,pow_add]
  ring

theorem coprime23 (a b : ℕ) : IsCoprime (17:ℤ) (2^a*3^b) := by
  apply IsCoprime.mul_right
  · exact (show IsCoprime (17:ℤ) 2 by rw [Int.isCoprime_iff_nat_coprime]; decide).pow_right
  · exact (show IsCoprime (17:ℤ) 3 by rw [Int.isCoprime_iff_nat_coprime]; decide).pow_right

def grid (p : Within a b U) (q : Conditions n (design U w))
    (h : Good n (residual a b U w)) : Test n :=
  ⟨_,q,_,coprime23 a b,_,clear p w,h⟩

theorem from_grid (p : ∀ n : ℕ, 105000000<n →
    ∃ (U : Cells) (w : Weights) (a b : ℕ), Within a b U ∧ Conditions n (design U w) ∧
    Good n (residual a b U w) ∧ ¬(residual a b U w).im ∣ (residual a b U w).re) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra z
  have e : Exception n := ⟨hn,z⟩
  obtain ⟨_,_,_,_,u,v,w,y⟩ := p n (exception_large e)
  exact y ((grid u v w).dvd e)
end
end OMA.A274721.GridCurve

namespace OMA.A274721.GridCurve
noncomputable section
open Finset Polynomial OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {P Q : Polynomial ℤ} {Z Y c : GaussianInt}
theorem shift_point (P : Polynomial ℤ) :
    point P = (S P).eval₂ (Int.castRingHom GaussianInt) (J*I) := by
  unfold point S
  rw [eval₂_comp,eval₂_add,eval₂_X,eval₂_one,show J*I+1=4*I by decide]

theorem at_prime (p : Conditions n P) : J^n ∣ point P := by
  rw [shift_point,eval₂_eq_sum_range]
  apply dvd_sum
  intro i hi
  have e : J^i ∣ (J*I)^i := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  rcases lt_or_ge i n with a|a
  · have hl := map_dvd (Int.castRingHom GaussianInt) (p i a)
    rw [map_pow,show Int.castRingHom GaussianInt 17 = J * star J by decide] at hl
    have r := (pow_dvd_pow_of_dvd (dvd_mul_right J (star J)) (n-i)).trans hl
    have v := mul_dvd_mul r e
    rwa [← pow_add,Nat.sub_add_cancel a.le] at v
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ a).trans e) _

theorem cancel_prime (q : IsCoprime (17:ℤ) x)
    (p : J^n ∣ (x:GaussianInt)*Z) : J^n ∣ Z := by
  have f := (IsCoprime.pow_left (m:=n) q).map (Int.castRingHom GaussianInt)
  rw [map_pow,show Int.castRingHom GaussianInt 17 = J * star J by decide] at f
  exact (f.of_isCoprime_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _)).dvd_of_dvd_mul_left p

theorem Test.prime (t : Test n) : J^n ∣ t.Y := by
  exact cancel_prime t.q (t.f ▸ at_prime t.p)
end
end OMA.A274721.GridCurve

namespace OMA.A274721.GridCurve
noncomputable section
open Finset Polynomial OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {P Q : Polynomial ℤ} {Z Y c : GaussianInt}
def rep (n : ℕ) (c : GaussianInt) : Polynomial ℤ :=
  let d := (-I)^n*c
  (X-1)^n * (C (4*d.re) + X*C d.im)

theorem rep_value (n : ℕ) (c : GaussianInt) : point (rep n c) = 4*(J^n*c) := by
  have ev : ∀ d : GaussianInt, point (C (4*d.re) + X*C d.im) = 4*d := by
    intro d
    unfold point
    rw [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,eval₂_C]
    ext <;> simp [I]
  simp only [rep,point_mul,point_pow,ev]
  have p : point (X-1) = J*I := by
    unfold point;rw [eval₂_sub,eval₂_X,eval₂_one]; decide
  rw [p,mul_pow]
  have h : I^n*(-I)^n = 1 := by rw [← mul_pow,show I*(-I)=1 by decide,one_pow]
  linear_combination 4*J^n*c*h

theorem mult_conditions (P : Polynomial ℤ) (n : ℕ) : Conditions n ((X-1)^n*P) := by
  intro j hj
  have e : S ((X-1)^n*P) = (S P)*X^n := by
    rw [S,mul_comp,pow_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right,mul_comm]
    rfl
  rw [e,coeff_mul_X_pow' _ _ _]
  simp [hj.not_ge]

theorem rep_ok (n : ℕ) (c : GaussianInt) : Conditions n (rep n c) :=
  mult_conditions _ _

theorem test_iff : (∃ t : Test n, t.Y = Z) ↔ J^n ∣ Z ∧ Good n Z := by
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨t.prime,t.size⟩
  · rintro ⟨⟨c,rfl⟩,p⟩
    have h : IsCoprime (17:ℤ) 4 := by rw [Int.isCoprime_iff_nat_coprime];decide
    exact ⟨⟨_,rep_ok n c,4,h,_,by push_cast; exact rep_value n c,p⟩,rfl⟩
end
end OMA.A274721.GridCurve

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def M (j : ℕ) := if |Seventh.B j| ≤ |Seventh.A j| then 2*Seventh.A j else 2*Seventh.B j
def U (j : ℕ) := if |Seventh.B j| ≤ |Seventh.A j| then (17:ℤ)^j else -(17:ℤ)^j
def D (j : ℕ) := ((U j).gcdA (M j)).bmod (M j).natAbs

theorem lower (j : ℕ) : 2*(17:ℤ)^j ≤ M j ^ 2 := by
  rw [← norm_AB,M]
  split <;> rename_i p
  · have q := pow_le_pow_left₀ (abs_nonneg _) p 2
    rw [sq_abs,sq_abs] at q
    nlinarith
  · have q := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge p) 2
    rw [sq_abs,sq_abs] at q
    nlinarith

theorem upper (j : ℕ) : M j ^ 2 ≤ 4*(17:ℤ)^j := by
  rw [← norm_AB,M]
  split <;> nlinarith [sq_nonneg (Seventh.A j),sq_nonneg (Seventh.B j)]

theorem dne (j : ℕ) : M j ≠ 0 := by
  intro a
  have h := lower j
  rw [a,zero_pow (by decide : 2≠0)] at h
  exact (not_lt_of_ge h) (by positivity)

theorem first (p : 0<j) : ¬ (17:ℤ) ∣ Seventh.A j := by
  exact fun a => two_unit p (dvd_mul_of_dvd_right a _)

theorem second (p : 0<j) : ¬ (17:ℤ) ∣ Seventh.B j := by
  intro a
  have u : (17:ℤ) ∣ (17:ℤ)^j := dvd_pow_self _ (by omega)
  have v := dvd_sub u (dvd_pow a (by decide : 2≠0))
  rw [← norm_AB,add_sub_cancel_right] at v
  exact first p ((show Prime (17:ℤ) by norm_num).dvd_of_dvd_pow v)

theorem coprime (p : 0<j) : IsCoprime (17:ℤ) (M j) := by
  apply (show Prime (17:ℤ) by norm_num).coprime_iff_not_dvd.mpr
  rw [M];split <;> intro d <;>
    have t := ((show Prime (17:ℤ) by norm_num).dvd_or_dvd d).resolve_left (by decide)
  · exact first p t
  · exact second p t
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def other (j : ℕ) := if |Seventh.B j| ≤ |Seventh.A j| then Seventh.B j else Seventh.A j

theorem twice (j : ℕ) : Seventh.A (2*j) = Seventh.A j^2-Seventh.B j^2 ∧
    Seventh.B (2*j) = 2*Seventh.A j*Seventh.B j := by
  simp only [Seventh.A, Seventh.B,mul_comm 2 j,pow_mul,sq,Zsqrtd.re_mul,Zsqrtd.im_mul]
  constructor <;> ring

theorem imag (j : ℕ) : Seventh.B (2*j) = M j*other j := by
  rw [(twice j).2,M,other]
  split <;> ring

theorem real (j : ℕ) : M j ∣ Seventh.A (2*j)+U j := by
  rw [(twice j).1,M,U,← norm_AB]
  split
  · exact ⟨Seventh.A j,by ring⟩
  · exact ⟨-Seventh.B j,by ring⟩

theorem evaluate (j : ℕ) (Z : GaussianInt) :
    (J^(2*j)*Z).im = Seventh.A (2*j)*Z.im + M j*other j*Z.re := by
  rw [← imag]; rfl

theorem inv (p : 0<j) : U j*D j ≡ 1 [ZMOD M j] := by
  have a : IsCoprime (U j) (M j) := by
    rw [U];split
    · exact (coprime p).pow_left
    · exact (coprime p).pow_left.neg_left
  have h := Int.gcd_eq_gcd_ab (U j) (M j)
  rw [Int.isCoprime_iff_gcd_eq_one.mp a,Int.natCast_one] at h
  apply ((bmod_mod _ _).symm.mul_left _).trans
  exact Int.modEq_iff_dvd.mpr ⟨(U j).gcdB (M j),by linear_combination h⟩

theorem law (p : 0<j) : M j ∣ 1+Seventh.A (2*j)*D j := by
  have h := Int.modEq_iff_dvd.mp (inv p)
  have t := dvd_mul_of_dvd_left (real j) (D j)
  rw [show 1+Seventh.A (2*j)*D j=1-U j*D j+(Seventh.A (2*j)+U j)*D j by ring]
  exact dvd_add h t
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
theorem unique (p : 0<j) (e : (J^(2*j)*Y).im=-1)
    (s : 2*|Y.im| < |M j|) : D j = Y.im := by
  have y : U j*Y.im ≡ 1 [ZMOD M j] := by
    rw [evaluate] at e
    obtain ⟨z,hz⟩ := real j
    exact Int.modEq_iff_dvd.mpr ⟨-(other j*Y.re+z*Y.im),by linear_combination e-Y.im*hz⟩
  have e' : D j ≡ Y.im [ZMOD M j] := by
    calc
      D j = 1*D j := by ring
      _ ≡ U j*Y.im*D j [ZMOD M j] := y.symm.mul_right _
      _ = U j*D j*Y.im := by ring
      _ ≡ 1*Y.im [ZMOD M j] := (inv p).mul_right _
      _ = _ := one_mul _
  exact center_eq ((bmod_mod _ _).trans e') s

theorem small (hn : 105000000<n) (h : 379*n ≤ 1000*j) (g : 2*j ≤ n)
    (hc : Short n c) : 4 * (J^(n-2*j)*c).norm.natAbs < 17^j := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (17:ℕ)^(2*j) by positivity)
  rw [mul_left_comm,norm_split g,← pow_add,show 2*j+j=3*j by omega]
  have q := Nat.mul_le_mul_left 4 (hc.2.2.trans (Nat.pow_le_pow_left (limit_spec (by omega : 1<n)).1.le 2))
  rw [← pow_mul,mul_comm n] at q
  exact q.trans_lt (TraceRun.scale hn h)

theorem recover (hn : 105000000<n) (h : 379*n ≤ 1000*j) (g : 2*j ≤ n)
    (hc : Short n c) : D j = (J^(n-2*j)*c).im := by
  apply unique (by omega) (by rw [take_left g];exact hc.1)
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
  rw [mul_pow,sq_abs,sq_abs]
  have e : 4*((J^(n-2*j)*c).norm.natAbs:ℤ) < (17:ℤ)^j := by
    exact_mod_cast small hn h g hc
  rw [Int.natCast_natAbs] at e
  nlinarith [lower j,Seventh.im_sq (J^(n-2*j)*c),le_abs_self (J^(n-2*j)*c).norm]
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def L (j : ℕ) : GaussianInt := ⟨D j-15*D (j+1),8*D (j+1)⟩
def candidate (j : ℕ) := J^(2*(j+1))*L j
def Step (j : ℕ) := D j=30*D (j+1)-289*D (j+2)
def Run (k l : ℕ) := ∀ j : ℕ, k ≤ j → j<l → Step j

theorem left (j : ℕ) : (J^2*L j).im = 8*D j := by simp [L,J,sq];ring

theorem right (j : ℕ) : (L j).im = 8*D (j+1) := rfl

theorem relation : Step j ↔ L j = J^2*L (j+1) := by
  constructor
  · intro h
    unfold Step at h
    ext <;> simp [L,J,sq] <;> linarith
  · intro h
    have a := congrArg Zsqrtd.re h
    simp [L,J,sq] at a
    unfold Step
    linarith

theorem candidate_eq (j : ℕ) : candidate j = J^(2*j)*(J^2*L j) := by
  rw [candidate,← mul_assoc,← pow_add,show 2*j+2=2*(j+1) by omega]

theorem same (h : Step j) : candidate j = candidate (j+1) := by
  rw [candidate_eq (j+1),← relation.mp h];rfl

theorem chain (h : k ≤ l) (r : Run k l) : candidate k = candidate l := by
  induction l,h using Nat.le_induction with
  | base => rfl
  | succ l p ih =>
    exact (ih (fun i a b => r i a (by omega))).trans (same (r l p (by omega)))

theorem im_div (p : 0<j) (h : Y.im=8*D j) : M j ∣ (J^(2*j)*Y).im + 8 := by
  rw [evaluate,h,show Seventh.A (2*j)*(8*D j)+ M j*other j*Y.re + 8 =
    8*(1+Seventh.A (2*j)*D j)+ M j*(other j*Y.re) by ring]
  exact dvd_add (dvd_mul_of_dvd_right (law p) _) (dvd_mul_right _ _)
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
theorem sizeD (j : ℕ) : D j^2 ≤ (17:ℤ)^j := by
  have a := Int.le_bmod (x := (U j).gcdA (M j)) (Int.natAbs_pos.mpr (dne j))
  have b := Int.bmod_lt (x := (U j).gcdA (M j)) (Int.natAbs_pos.mpr (dne j))
  have e : 2*|D j| ≤ |M j| := by
    rw [← Int.natCast_natAbs,abs_eq_max_neg]
    unfold D
    omega
  have v := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow,sq_abs,sq_abs] at v
  nlinarith [upper j]

theorem cross (k r : ℕ) :
    (17:ℤ)^(2*k)*Seventh.B (2*r) =
    Seventh.A (2*k)*Seventh.B (2*(k+r))-Seventh.B (2*k)*Seventh.A (2*(k+r)) := by
  rw [← norm_AB,Nat.mul_add]
  simp only [Seventh.A,Seventh.B,pow_add,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

theorem gcd (p : 0<k) (r : ℕ) :
    ∃ u v : ℤ, u*M k + v*M (k+r) = Seventh.B (2*r) := by
  obtain ⟨a,b,h⟩ := IsCoprime.pow_left (m:=2*k) (coprime p)
  have d := cross k r
  rw [imag (k+r),imag k] at d
  refine ⟨b*Seventh.B (2*r)-a*other k*Seventh.A (2*(k+r)),a*Seventh.A (2*k)*other (k+r),?_⟩
  linear_combination Seventh.B (2*r)*h - a*d
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
theorem represent (Y : GaussianInt) :
    (⟨(J^2*Y).im-15*Y.im,8*Y.im⟩:GaussianInt)=8*Y := by
  ext <;> simp [J,sq]

theorem realize (hn : 105000000<n) (h : 379*n ≤ 1000*j) (g : 2*(j+1) ≤ n)
    (hc : Short n c) : L j = 8*(J^(n-2*(j+1))*c) := by
  unfold L
  rw [recover hn h (by omega) hc,recover hn (by omega) g hc,
    ← represent,← mul_assoc,← pow_add,show 2+(n-2*(j+1))=n-2*j by omega]

theorem result (hn : 105000000<n) (h : 379*n ≤ 1000*j) (g : 2*(j+1) ≤ n)
    (hc : Short n c) : candidate j = 8*(J^n*c) := by
  rw [candidate,realize hn h g hc,mul_left_comm,take_left g]

theorem forced (e : Exception n) : Run ((379*n+999)/1000) (n/2-1) := by
  have b := exception_large e
  obtain ⟨c,hc⟩ := (criterion e.1).mp e
  intro j a h
  rw [relation,realize b (by omega) (by omega) hc,realize b (by omega) (by omega) hc]
  rw [mul_left_comm (J^2),← mul_assoc (J^2),← pow_add,
    show 2+(n-2*(j+1+1))=n-2*(j+1) by omega]

theorem from_run (p : ∀ k l : ℕ, 39795000 ≤ k → Run k l → 22*l ≤ 29*k) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra z
  have e : Exception n := ⟨hn,z⟩
  have a := exception_large e
  have b := p _ _ (by omega) (forced e)
  omega
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def block (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | r+1 => M k * block (k+1) r

def loss : ℕ → ℤ
  | 0 => 1
  | r+1 => Seventh.B (2*(r+1))*loss r

theorem block_end (k r : ℕ) : block k (r+1) = block k r*M (k+r) := by
  induction r generalizing k with
  | zero => simp [block]
  | succ r ih =>
    rw [block,ih (k+1),block,show k+1+r=k+(r+1) by omega,mul_assoc]

theorem join (p : 0<k) (hl : block k r ∣ z) (hr : block (k+1) r ∣ z) :
    block k (r+1) ∣ Seventh.B (2*r)*z := by
  obtain ⟨u,v,hu⟩ := gcd p r
  rw [← hu,add_mul]
  apply dvd_add
  · rw [block,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hr) _
  · rw [block_end,mul_assoc,mul_comm (M (k+r)) z]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_right hl _) _

theorem overlap (p : 0<k) (q : ∀ i, k ≤ i → i ≤ k+r → M i ∣ z) :
    block k (r+1) ∣ loss r * z := by
  induction r generalizing k with
  | zero => simpa [block,loss] using q k (by omega) (by omega)
  | succ r ih =>
    rw [loss,mul_assoc]
    apply join p
    · exact ih p fun i a b => q i a (by omega)
    · exact ih (by omega) fun i a b => q i (by omega) (by omega)

theorem block_size (k r : ℕ) : (17:ℤ)^(r*k) ≤ block k r^2 := by
  induction r generalizing k with
  | zero => simp [block]
  | succ r ih =>
    rw [block,mul_pow,Nat.succ_mul,add_comm,pow_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith [lower k,show (0:ℤ)<17^k by positivity]
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 17)
        (Nat.mul_le_mul_left r (Nat.le_succ _))).trans (ih _)
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
theorem normL (k : ℕ) : (L k).norm < (17:ℤ)^(k+4) := by
  have v := sizeD (k+1)
  rw [pow_succ (17:ℤ)] at v
  rw [pow_add]
  simp only [L,Zsqrtd.norm_def]
  nlinarith [sizeD k, sq_nonneg (D k+15*D (k+1)),show (0:ℤ)<17^k by positivity]

theorem normZ (k : ℕ) : (candidate k).norm < (17:ℤ)^(3*k+6) := by
  rw [candidate,Zsqrtd.norm_mul,norm_power,show 3*k+6=2*(k+1)+(k+4) by omega,pow_add]
  exact mul_lt_mul_of_pos_left (normL k) (by positivity)

theorem sizeZ (k : ℕ) : ((candidate k).im+8)^2 < (17:ℤ)^(3*k+8) := by
  have f := (Seventh.im_sq (candidate k)).trans_lt (normZ k)
  rw [show 3*k+8=3*k+6+2 by omega,pow_add]
  nlinarith [sq_nonneg ((candidate k).im-8),show (1:ℤ) ≤ 17^(3*k+6) by
    exact one_le_pow₀ (by norm_num)]

theorem four (p : 0<k) (h : Step k) (g : Step (k+1)) :
    ∀ i : ℕ, k ≤ i → i ≤ k+3 → M i ∣ (candidate k).im+8 := by
  intro i a b
  rcases (show i=k ∨ i=k+1 ∨ i=k+2 ∨ i=k+3 by omega) with rfl|rfl|rfl|rfl
  · rw [candidate_eq];exact im_div p (left _)
  · exact im_div (by omega) (right _)
  · rw [same h];exact im_div (by omega) (right _)
  · rw [same h,same g];exact im_div (by omega) (right _)
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
theorem successor (j : ℕ) :
    Seventh.A (j+1)=4*Seventh.A j-Seventh.B j ∧
    Seventh.B (j+1)=Seventh.A j+4*Seventh.B j := by
  simp only [Seventh.A,Seventh.B,pow_succ,J,Zsqrtd.re_mul,Zsqrtd.im_mul]
  constructor <;> ring

theorem parity (j : ℕ) : Seventh.A j % 2 = (j+1)%2 ∧ Seventh.B j % 2=j%2 := by
  induction j with
  | zero => decide
  | succ j h =>
    rw [(successor j).1,(successor j).2]
    omega

theorem trace_step (j : ℕ) :
    Seventh.A (2*(j+2))+289*Seventh.A (2*j)=30*Seventh.A (2*(j+1)) := by
  rw [show 2*(j+2)=2*j+4 by omega,show 2*(j+1)=2*j+2 by omega]
  unfold Seventh.A
  rw [pow_add,pow_add,show J^4=(⟨161,240⟩:GaussianInt) by decide,
    show J^2=(⟨15,8⟩:GaussianInt) by decide]
  simp only [Zsqrtd.re_mul]
  ring

theorem switch (j : ℕ) (h : other j % 2=0) :
    (j%2=0 ∧ 0 ≤ Seventh.A (2*j)) ∨ (j%2=1 ∧ Seventh.A (2*j)<0) := by
  obtain ⟨a,b⟩ := parity j
  rw [(twice j).1]
  unfold other at h
  split at h <;> rename_i u
  · have d := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs,sq_abs] at d
    exact Or.inl ⟨by omega,by omega⟩
  · have d := pow_lt_pow_left₀ (not_le.mp u) (abs_nonneg _) (by decide : 2≠0)
    rw [sq_abs,sq_abs] at d
    exact Or.inr ⟨by omega,by omega⟩

theorem odd (j : ℕ) :
    other j%2=1 ∨ other (j+1)%2=1 ∨ other (j+2)%2=1 := by
  by_contra! h
  have a := switch j (by omega)
  have b := switch (j+1) (by omega)
  have c := switch (j+2) (by omega)
  have d := trace_step j
  omega
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
theorem two_steps (p : 30 ≤ k) (h : Step k) (g : Step (k+1)) :
    (candidate k).im = -8 := by
  let z := (candidate k).im+8
  have d : block k 4 ∣ loss 3*z :=
    overlap (by omega) (four (by omega) h g)
  have b : (loss 3)^2 ≤ (17:ℤ)^20 := by decide +kernel
  have f : loss 3 ≠ 0 := by decide +kernel
  have c : (loss 3*z)^2 < (17:ℤ)^(4*k) := by
    rw [mul_pow]
    refine lt_of_lt_of_le (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos b
      (show z^2 < (17:ℤ)^(3*k+8) from sizeZ k) (sq_nonneg _) (by positivity)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  by_contra a
  have hz : z ≠ 0 := by unfold z;omega
  have h1 := Int.le_of_dvd (by positivity : 0 < (loss 3*z)^2) (pow_dvd_pow_of_dvd d 2)
  exact c.not_ge ((block_size k 4).trans h1)
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
theorem odd_eight (p : other j%2=1) : IsCoprime (8:ℤ) (other j) := by
  have d : ¬ (2:ℤ) ∣ other j := by omega
  rw [show (8:ℤ)=2^3 by decide]
  exact ((show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.mpr d).pow_left

theorem clear (p : 0<j) (q : other j%2=1) (h : Y.im=8*D j)
    (t : (J^(2*j)*Y).im=-8) : (8:GaussianInt) ∣ J^(2*j)*Y := by
  rw [evaluate,h] at t
  obtain ⟨a,ha⟩ := law p
  have b : other j * Y.re = 8*(-a) := by
    apply mul_left_cancel₀ (dne j)
    linear_combination t-8*ha
  obtain ⟨u,hu⟩ := (odd_eight q).dvd_of_dvd_mul_left (show (8:ℤ) ∣ other j*Y.re from ⟨-a,b⟩)
  apply dvd_mul_of_dvd_right
  exact ⟨⟨u,D j⟩,by ext <;> simp [hu,h]⟩

theorem integral (p : 0<k) (h : Step k) (t : (candidate k).im=-8) :
    (8:GaussianInt) ∣ candidate k := by
  rcases odd k with a|a|a
  · rw [candidate_eq] at t ⊢
    exact clear p a (left _) t
  · exact clear (by omega) a (right _) t
  · rw [same h] at t ⊢
    exact clear (by omega) a (right _) t

theorem factor (p : (8:GaussianInt) ∣ candidate k) : (8:GaussianInt) ∣ L k := by
  have q : IsCoprime (8:GaussianInt) J :=
    ⟨-2,star J,by decide⟩
  exact q.pow_right.dvd_of_dvd_mul_left p
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def Deep (k l : ℕ) := 30 ≤ k ∧ k+2 ≤ l ∧ Run k l

theorem Deep.fixed (h : Deep k l) :
    candidate k = candidate l ∧ (candidate k).im=-8 ∧ (8:GaussianInt) ∣ candidate l := by
  obtain ⟨p,s,f⟩ := h
  have a := f k (by omega) (by omega)
  have b := f (k+1) (by omega) (by omega)
  have u := two_steps p a b
  have w := chain (by omega : k ≤ l) f
  exact ⟨w,u,w ▸ integral (by omega) a u⟩

def exponent (l : ℕ) := 2*(l+1)

theorem Deep.solution (h : Deep k l) :
    ∃ c : GaussianInt, candidate k=8*(J^(exponent l)*c) ∧
      (J^(exponent l)*c).im=-1 ∧ (J^(exponent l)*c).norm < 17^(3*k+6) := by
  obtain ⟨v,a,b⟩ := h.fixed
  obtain ⟨c,e⟩ := factor b
  have eq : candidate k=8*(J^(exponent l)*c) := by
    rw [v,candidate,e,exponent,mul_left_comm]
  have q := normZ k
  rw [eq,Zsqrtd.norm_mul,show (8:GaussianInt).norm=64 by decide] at q
  have g : (J^(exponent l)*c).im=-1 := by
    rw [eq] at a
    have w : ∀ Y : GaussianInt, ((8:GaussianInt)*Y).im = 8*Y.im := by
      intro Y; simp
    rw [w] at a
    omega
  refine ⟨c,eq,g,?_⟩
  linarith [sq_nonneg (J^(exponent l)*c).im,Seventh.im_sq (J^(exponent l)*c)]

theorem Deep.limit (h : Deep k l) : 2*l ≤ 3*k+3 := by
  obtain ⟨c,_,a,b⟩ := h.solution
  rw [Zsqrtd.norm_mul,norm_power] at b
  have y : 1 ≤ c.norm := GaussianInt.norm_pos.mpr (by
    intro e;rw [e,mul_zero] at a;contradiction)
  by_contra! z
  have x := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 17)
    (by unfold exponent;omega : 3*k+6 ≤ exponent l)
  exact b.not_ge (x.trans (le_mul_of_one_le_right (by positivity) y))
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def sample (k : ℕ) := (candidate k).re.natAbs / 8

theorem sample_eq (e : candidate k=8*Z) : sample k = Z.re.natAbs := by
  have w : ∀ Y : GaussianInt, ((8:GaussianInt)*Y).re = 8*Y.re := by
    intro Y; simp
  rw [sample,e,w,Int.natAbs_mul,show (8:ℤ).natAbs=8 by decide]
  omega

theorem from_im (h : (J^n*c).im=-1) :
    (J^n*c).re.natAbs^2+1=17^n*c.norm.natAbs := by
  apply norm_quot
  ext <;> simp [I,h]

theorem Deep.interval (h : Deep k l) :
    17^(exponent l) ∣ sample k^2+1 ∧ sample k^2+1 < 17^(3*k+6) := by
  obtain ⟨c,a,b,d⟩ := h.solution
  rw [sample_eq a,from_im b]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [← norm_left]
  have w : 0 ≤ (J^(exponent l)*c).norm :=
    (sq_nonneg _).trans (Seventh.im_sq _)
  have g : ((J^(exponent l)*c).norm.natAbs:ℤ) < (17:ℤ)^(3*k+6) := by
    rwa [Int.natCast_natAbs,abs_of_nonneg w]
  exact_mod_cast g

theorem equal_sample (p : k ≤ l) (r : Run k l) : sample k = sample l := by
  rw [sample,sample,chain p r]
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def bracket (n : ℕ) := (379*n+999)/1000

theorem forced_deep (e : Exception n) : Deep (bracket n) (n/2-1) := by
  have b := exception_large e
  exact ⟨by unfold bracket; omega,by unfold bracket;omega,forced e⟩

theorem pass (hn : 105000000<n) (a : 379*n ≤ 1000*k) (g : 2*(k+1) ≤ n) :
    Exception n ↔ sample k < limit5 n ∧ 17^n ∣ sample k^2+1 ∧
      ¬17^(n+1) ∣ sample k^2+1 := by
  constructor
  · intro e
    obtain ⟨c,hc⟩ := (criterion (by omega : 1<n)).mp e
    rw [sample_eq (result hn a g hc)]
    refine ⟨?_,?_⟩
    · have v := Trinomial.real_bound hc
      rw [← Int.natCast_natAbs] at v
      exact_mod_cast v
    · rw [from_im hc.1,pow_succ,mul_dvd_mul_iff_left (by positivity : (17:ℕ)^n ≠ 0)]
      exact ⟨dvd_mul_right _ _,hc.2.1⟩
  · intro h
    exact (exception_iff_short (by omega)).mpr ⟨sample k,h⟩

theorem compressed (hn : 105000000<n) :
    Exception n ↔ Deep (bracket n) (n/2-1) ∧ sample (bracket n) < limit5 n ∧
      17^n ∣ sample (bracket n)^2+1 ∧ ¬17^(n+1) ∣ sample (bracket n)^2+1 := by
  have v := pass (k:=bracket n) hn (by unfold bracket;omega) (by unfold bracket;omega)
  exact ⟨fun h => ⟨forced_deep h,v.mp h⟩,fun h => v.mpr h.2⟩

theorem Deep.short_root (h : Deep k l) (p : 17^(3*k+6) ≤ 5^(2*exponent l)) :
    sample k < 5^(exponent l) := by
  rw [mul_comm 2,pow_mul] at p
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    ((Nat.lt_succ_self _).trans (h.interval.2.trans_le p))
end
end OMA.A274721.Fold

namespace OMA.A274721.Fold
noncomputable section
open Seventh PowerPair OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y z u v : ℤ} {Z Y c : GaussianInt}
def Major (k l : ℕ) :=
  Deep k l ∧ 6568 < exponent l ∧ 17^(3*k+6) ≤ 5^(2*exponent l)

theorem Major.unique (p : Major k l) (q : Major i j) (h : l < j) :
    sample k = sample i :=
  unique17 p.2.1 (by unfold exponent;omega : exponent l < exponent j)
    (p.1.short_root p.2.2) (q.1.short_root q.2.2) p.1.interval.1 q.1.interval.1

theorem Major.fixed (p : Major k l) (e : Exception n) (h : exponent l < n) :
    sample k = sample (bracket n) := by
  have v := (compressed (exception_large e)).mp e
  exact unique17 p.2.1 h (p.1.short_root p.2.2) (v.2.1.trans (limit_spec e.1).1)
    p.1.interval.1 v.2.2.1

theorem Major.late (p : Major k l) (e : Exception n) : exponent l ≤ n := by
  by_contra! h
  have v := (compressed (exception_large e)).mp e
  have g := unique17 (by have := exception_large e;omega) h
    (v.2.1.trans (limit_spec e.1).1) (p.1.short_root p.2.2) v.2.2.1 p.1.interval.1
  apply v.2.2.2
  rw [g]
  exact (pow_dvd_pow _ h).trans p.1.interval.1
end
end OMA.A274721.Fold

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem slack (s : ℕ) (p : 0<s) :
    (2:ℕ)^(10*s)*100^(700*s) < 101^(700*s) := by
  rw [pow_mul,pow_mul,← mul_pow,pow_mul]
  exact Nat.pow_lt_pow_left (by decide +kernel) p.ne'

theorem margin_nat (hs : 0<s) (hh : 17500*s ≤ h) (ha : 25*a ≤ 44*h) :
    2^(10*s)*5^a < 17^h := by
  have f : 2^(10*(25*s))*100^h < 101^h := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hh
    rw [ht,show 17500*s=700*(25*s) by omega,pow_add,pow_add,← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le (slack _ (by omega))
      (Nat.pow_le_pow_left (by decide) _) (by positivity)
  have g := Nat.pow_le_pow_left (by decide +kernel : 101*5^44 ≤ 100*17^25) h
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at g
  have u := (Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<5) ha)
    f (by positivity)).trans_le ((mul_comm (5^(44*h)) _).le.trans g)
  rw [mul_comm (5^(25*a)),mul_right_comm, mul_comm _ (100^h)] at u
  apply lt_of_pow_lt_pow_left₀ 25 (Nat.zero_le _)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,show 10*s*25=10*(25*s) by omega,
    mul_comm a,mul_comm h]
  exact Nat.lt_of_mul_lt_mul_left u

theorem margin (hs : 0<s) (hh : 17500*s ≤ h) (ha : 25*a ≤ 44*h) :
    (2:ℝ)^(10*s)*5^a < 17^h := by exact_mod_cast margin_nat hs hh ha
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
def R (z w : ℤ) (d t : ℕ) (j : ℤ) := tr ((z:GaussianInt)-I) (z+I)
    (weights (w-I) (-2*I) d) t j

theorem first (z w : ℤ) : (R z w 1 2 0).im = 2*(z^2-2*z*w-1) := by
  have f1 (j : ℤ) : f 1 j = j+(1:GaussianInt) := by simp [f]
  norm_num [R,tr,weights,u,f1,I]
  ring

theorem cubic (z w : ℤ) : (R z w 0 3 1).im = 4*(2*w-z^3-3*z) := by
  have f0 (j : ℤ) : f 0 j = 1 := by simp [f]
  norm_num [R,tr,weights,u,f0,I]
  ring
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
def Range (n m a b : ℕ) :=
  (1000*a ≤ 1087*n ∧ 1000*b ≤ 1087*m) ∨
  (1000*a ≤ 1144*n ∧ b ≤ m) ∨ (a ≤ n ∧ 1000*b ≤ 1120*m)

theorem Range.left (p : Range n m a b) : 1000*a ≤ 1144*n := by
  unfold Range at p;omega

theorem Range.right (p : Range n m a b) : 1000*b ≤ 1120*m := by
  unfold Range at p;omega

def Fits (n m a b s d t : ℕ) :=
    25*(b+a*d) ≤ 44*(n*s) ∧ 25*(b+a*d) ≤ 44*m ∧
    25*(a*t) ≤ 44*(n*s) ∧ 25*(a*t) ≤ 44*m

def Pair (n m a b : ℕ) := ∃ s d : ℕ, 0<s ∧ d<s ∧ Fits n m a b s d (2*s-d)

def Tests (n m a b : ℕ) :=
    Fits n m a b 2 1 2 ∨ Fits n m a b 2 0 3 ∨
    Fits n m a b 3 1 4 ∨ Fits n m a b 4 1 6 ∨ Pair n m a b

theorem long_aux (p : Range n m a b) (g : 13 ≤ s) (l : n*s ≤ m)
    (h : m < n*(s+1)) : Pair n m a b := by
  let d := (s+1)/2
  have u : 2*d ≤ s+1 := by unfold d;omega
  have v : 2*(2*s-d) ≤ 3*s := by unfold d;omega
  have x := Nat.mul_le_mul_left a u
  have y := Nat.mul_le_mul_left a v
  have z := Nat.mul_le_mul_left n g
  have w := Nat.mul_le_mul_right s p.left
  rw [mul_add,mul_one] at h x
  rw [mul_left_comm] at x
  rw [mul_left_comm,mul_left_comm a 3] at y
  rw [mul_assoc,mul_assoc 1144] at w
  have e : 25*(a*(2*s-d)) ≤ 44*(n*s) := by omega
  have f : 25*(b+a*d) ≤ 44*(n*s) := by
    unfold Range at p
    rcases p with ⟨u,_⟩|⟨u,_⟩|⟨u,_⟩ <;> have t := Nat.mul_le_mul_right s u <;>
      (try simp only [mul_assoc] at t) <;> omega
  exact ⟨s,d,by omega,by unfold d;omega,f,by omega,e,by omega⟩
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
set_option maxHeartbeats 3000000 in
theorem sextic (z w : ℤ) :
    (R z w 1 6 2).im = 12*(z^6+5*z^4+15*z^2-16*z*w-5) := by
  have f1 (j : ℤ) : f 1 j = j+(1:GaussianInt) := by simp [f]
  norm_num [R,tr,weights,u,f1,I]
  ring

theorem first_ne (p : 5 < z.natAbs) (w : ℤ) : R z w 1 2 0 ≠ 0 := by
  intro t
  have b := first z w
  rw [t,Zsqrtd.im_zero] at b
  have a : z ∣ (1:ℤ) := ⟨z-2*w,by linarith⟩
  have u := Int.natAbs_le_of_dvd_ne_zero a (by decide)
  omega

theorem sixth_ne (p : 5 < z.natAbs) (w : ℤ) : R z w 1 6 2 ≠ 0 := by
  intro t
  have b := sextic z w
  rw [t,Zsqrtd.im_zero] at b
  have a : z ∣ (5:ℤ) := ⟨z^5+5*z^3+15*z-16*w,by linarith⟩
  exact p.not_ge (Int.natAbs_le_of_dvd_ne_zero a (by decide))
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem cubic_forbid (p : 40000 ≤ m) (g : 1000*b ≤ 1120*m) (u : w.natAbs < 5^b)
    (d : (17:ℤ) ∣ z^2+1) (e : (17:ℤ)^m ∣ w^2+1) :
    R z w 0 3 1 ≠ 0 := by
  intro t
  have a := cubic z w
  rw [t,Zsqrtd.im_zero] at a
  have eq : 2*w=z^3+3*z := by linarith
  have fact : 4*(w^2+1)=(z^2+1)^2*(z^2+4) := by
    linear_combination (2*w+(z^3+3*z))*eq
  have cop : IsCoprime (17:ℤ) (z^2+4) := by
    apply (show Prime (17:ℤ) by norm_num).coprime_iff_not_dvd.mpr
    intro h
    have v := dvd_sub h d
    rw [show z^2+4-(z^2+1)=3 by ring] at v
    exact (by decide : ¬(17:ℤ) ∣ 3) v
  have u1 : (17:ℤ)^m ∣ (z^2+1)^2 := by
    apply cop.pow_left.dvd_of_dvd_mul_right
    rw [← fact];exact dvd_mul_of_dvd_right e _
  have u2 := Int.le_of_dvd (by positivity : 0 < (z^2+1)^2) u1
  have u3 : (z^2+1)^3 ≤ 4*(w^2+1) := by
    rw [fact,pow_succ (z^2+1) 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have v : w^2+1 ≤ (5:ℤ)^(2*b) := by
    have f0 : w.natAbs^2 < (5^b)^2 := Nat.pow_lt_pow_left u (by decide)
    rw [mul_comm 2,pow_mul]
    have r : (w.natAbs:ℤ)^2 < ((5:ℤ)^b)^2 := by exact_mod_cast f0
    rw [Int.natCast_natAbs,sq_abs] at r
    omega
  have f := pow_le_pow_left₀ (by positivity) u2 3
  rw [← pow_mul,mul_comm m,← pow_mul,mul_comm 2 3,pow_mul (z^2+1)] at f
  have r := f.trans (pow_le_pow_left₀ (by positivity)
    (u3.trans (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℤ) ≤ 4))) 2)
  rw [mul_pow,← pow_mul (5:ℤ),show 2*b*2=4*b by omega] at r
  have l : (2:ℤ)^(10*1)*5^(4*b)<17^(3*m) := by
    exact_mod_cast margin_nat (by decide : 0<1) (by omega : 17500*1 ≤ 3*m)
      (by omega : 25*(4*b) ≤ 44*(3*m))
  exact l.not_ge (r.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
set_option maxHeartbeats 2000000 in
theorem zone1 (u : 1000*a ≤ 1087*n) (v : 1000*b ≤ 1087*m)
    (x : 44*n < 25*b) (y : m < 13*n) : Tests n m a b := by
  unfold Tests Pair
  by_cases r0 : 100*m ≤ 223*n
  · refine Or.inl ?_
    unfold Fits
    norm_num; omega
  by_cases r1 : 100*m ≤ 323*n
  · refine Or.inr (Or.inl ?_)
    unfold Fits
    norm_num; omega
  by_cases r2 : 100*m ≤ 385*n
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold Fits
    norm_num; omega
  by_cases r3 : 100*m ≤ 547*n
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold Fits
    norm_num; omega
  by_cases r4 : 100*m ≤ 609*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨5,2,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r5 : 100*m ≤ 671*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨6,3,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r6 : 100*m ≤ 733*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨7,4,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r7 : 100*m ≤ 833*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨7,3,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r8 : 100*m ≤ 957*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨9,5,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r9 : 100*m ≤ 1119*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨10,5,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  refine Or.inr (Or.inr (Or.inr (Or.inr (⟨12,6,by decide,by decide,?_⟩))))
  unfold Fits
  norm_num; omega

end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
set_option maxHeartbeats 2000000 in
theorem zone2 (u : 1000*a ≤ 1144*n) (v : 1000*b ≤ 1000*m)
    (x : 44*n < 25*b) (y : m < 13*n) : Tests n m a b := by
  unfold Tests Pair
  by_cases r0 : 100*m ≤ 237*n
  · refine Or.inl ?_
    unfold Fits
    norm_num; omega
  by_cases r1 : 100*m ≤ 352*n
  · refine Or.inr (Or.inl ?_)
    unfold Fits
    norm_num; omega
  by_cases r2 : 100*m ≤ 413*n
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold Fits
    norm_num; omega
  by_cases r3 : 100*m ≤ 589*n
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold Fits
    norm_num; omega
  by_cases r4 : 100*m ≤ 712*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨6,3,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r5 : 100*m ≤ 774*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨7,4,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r6 : 100*m ≤ 836*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨8,5,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r7 : 100*m ≤ 950*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨8,4,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r8 : 100*m ≤ 1073*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨10,6,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r9 : 100*m ≤ 1249*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨11,6,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  refine Or.inr (Or.inr (Or.inr (Or.inr (⟨13,7,by decide,by decide,?_⟩))))
  unfold Fits
  norm_num; omega

end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
set_option maxHeartbeats 2000000 in
theorem zone3 (u : 1000*a ≤ 1000*n) (v : 1000*b ≤ 1120*m)
    (x : 44*n < 25*b) (y : m < 13*n) : Tests n m a b := by
  unfold Tests Pair
  by_cases r0 : 100*m ≤ 225*n
  · refine Or.inl ?_
    unfold Fits
    norm_num; omega
  by_cases r1 : 100*m ≤ 314*n
  · refine Or.inr (Or.inl ?_)
    unfold Fits
    norm_num; omega
  by_cases r2 : 100*m ≤ 382*n
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold Fits
    norm_num; omega
  by_cases r3 : 100*m ≤ 539*n
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold Fits
    norm_num; omega
  by_cases r4 : 100*m ≤ 675*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨6,3,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r5 : 100*m ≤ 832*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨7,3,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  by_cases r6 : 100*m ≤ 1078*n
  · refine Or.inr (Or.inr (Or.inr (Or.inr (⟨8,2,by decide,by decide,?_⟩))))
    unfold Fits
    norm_num; omega
  refine Or.inr (Or.inr (Or.inr (Or.inr (⟨11,4,by decide,by decide,?_⟩))))
  unfold Fits
  norm_num; omega

end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem force (p : 40000 ≤ n) (q : n ≤ a)
    (hx : J^n ∣ X) (hy : (star J)^n ∣ Y)
    (ha : J^m ∣ Z) (hb : (star J)^m ∣ Z-V)
    (xs : mag X ≤ 5^a) (ys : mag Y ≤ 5^a) (ds : mag (X-Y) ≤ 2)
    (as' : mag Z ≤ 5^b) (bs : mag V ≤ 2)
    (f : Fits n m a b s d t)
    (hs : 0<s) (h1 : j+s ≤ t) (h2 : s ≤ j+d+1) (h8 : t ≤ 2*s) (h9 : j+d ≤ s) :
    tr X Y (weights Z V d) t j = 0 := by
  let h := min (n*s) m
  obtain ⟨fa,fb,fc,fd⟩ := f
  have u : 17500*s ≤ h := by
    have g := Nat.mul_le_mul_right s p
    have i := Nat.mul_le_mul q (show s ≤ t by omega)
    unfold h;omega
  have small : mag (tr X Y (weights Z V d) t j) < 17^h := by
    refine lt_of_le_of_lt (oriented_bound (by omega : 0<a) xs ys ds as' bs) ?_
    have u1 : (2:ℝ)*2^(j+2*t)*5^(b+a*d) < 17^h := by
      rw [← pow_succ']
      refine lt_of_le_of_lt ?_ (margin hs u (by unfold h;omega : 25*(b+a*d) ≤ 44*h))
      gcongr <;> first | omega | norm_num
    have u2 : (2:ℝ)*2^(1+j+d+t)*5^(a*t) < 17^h := by
      rw [← pow_succ']
      refine lt_of_le_of_lt ?_ (margin hs u (by unfold h;omega : 25*(a*t) ≤ 44*h))
      gcongr <;> first | omega | norm_num
    linarith
  obtain ⟨z,e⟩ := oriented_dvd hx hy ha hb h1 h2 (min_le_left _ m) (min_le_right _ _)
  rw [e] at small ⊢
  have eq : mag ((17:GaussianInt)^h) = 17^h := by
    rw [show (17:GaussianInt) = ↑(17:ℕ) by norm_num]
    simp only [mag,map_pow,map_natCast,norm_pow,Complex.norm_natCast]
    norm_num
  rw [mag_mul,eq] at small
  by_cases hz : z=0
  · rw [hz,mul_zero]
  · exact False.elim (small.not_ge (le_mul_of_one_le_right (by positivity) (mag_lb hz)))
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem tests (p : 40000 ≤ n) (q : Range n m a b) (t : 44*n < 25*b) :
    Tests n m a b := by
  by_cases u : m < 13*n
  · rcases q with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact zone1 x y t u
    · exact zone2 x (by omega) t u
    · exact zone3 (by omega) y t u
  have g : 13 ≤ m/n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have l := Nat.mul_div_le m n
  have v : m < n*(m/n+1) := by
    rw [mul_comm]
    by_contra! he
    have bad := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr he
    omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (long_aux q g l v))))

theorem separate (p : 40000 ≤ n) (g : n < m) (q : Range n m a b)
    (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1)
    (hx : x < 5^a) (hy : y < 5^b) (ne : x ≠ y) : 44*n < 25*b := by
  by_contra! r
  have z := q.left
  have fx := margin_nat (by decide : 0<1) (by omega : 17500*1 ≤ n)
    (by omega : 25*a ≤ 44*n)
  have fy := margin_nat (by decide : 0<1) (by omega : 17500*1 ≤ n) r
  norm_num at fx fy
  have e := root_sum (by decide) (by decide) (by omega) dx
    ((pow_dvd_pow _ g.le).trans dy) ne (by omega) (by omega)
  omega
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
def Vanish (n m a b : ℕ) (z w : ℤ) :=
  ∀ {s d t j : ℕ}, Fits n m a b s d t → 0<s → j+s ≤ t →
    s ≤ j+d+1 → t ≤ 2*s → j+d ≤ s → R z w d t j = 0

theorem vanish (p : 40000 ≤ n) (q : n ≤ a)
    (hx : J^n ∣ (z:GaussianInt)-I) (hy : (star J)^n ∣ (z:GaussianInt)+I)
    (ha : J^m ∣ (w:GaussianInt)-I) (hb : (star J)^m ∣ (w:GaussianInt)+I)
    (xs : z.natAbs < 5^a) (ys : w.natAbs < 5^b) : Vanish n m a b z w := by
  have x1 := (mag_sub_I z).trans (show (z.natAbs:ℝ)+1 ≤ 5^a by exact_mod_cast (show z.natAbs+1 ≤ 5^a from xs))
  have x2 := (mag_add_I z).trans (show (z.natAbs:ℝ)+1 ≤ 5^a by exact_mod_cast (show z.natAbs+1 ≤ 5^a from xs))
  have y1 := (mag_sub_I w).trans (show (w.natAbs:ℝ)+1 ≤ 5^b by exact_mod_cast (show w.natAbs+1 ≤ 5^b from ys))
  have e : mag (-2*I) ≤ 2 := by
    have r := mag_sq (-2*I)
    rw [show (-2*I).norm = 4 by decide] at r
    norm_num at r ⊢
    nlinarith
  intro s d t j f
  apply force (V:=-2*I) p q hx hy ha _ x1 x2 _ y1 e f
  · rwa [show (w:GaussianInt)-I- -2*I=w+I by ring]
  · rwa [show (z:GaussianInt)-I-(z+I)= -2*I by ring]

theorem no_pair (v : Vanish n m a b z w) (f : Pair n m a b) : False := by
  obtain ⟨s,d,p,q,g⟩ := f
  have start : weights (w-I) (-2*I) d 0 ≠ 0 := by
    have e : (w:GaussianInt)-I- -2*I ≠ 0 := by
      rw [show (w:GaussianInt)-I- -2*I=w+I by ring]
      exact nonzero_plus w
    simpa [weights,u,f,Ring.multichoose_one,sub_eq_add_neg] using e
  have x0 : (z:GaussianInt)-I ≠ 0 := by
    intro e
    have h := congrArg Zsqrtd.im e
    simp [I] at h
  have dist : (z:GaussianInt)-I ≠ z+I := sub_ne_zero.mp (by
    rw [show (z:GaussianInt)-I-(z+I)= -2*I by ring];decide)
  apply tr_no_pair (weights_rec (w-I) (-2*I) d) start x0 (nonzero_plus z) dist
    (2*s-d) (↑(s-d)) (by omega) (by omega)
  · exact v (j:=s-d) g p (by omega) (by omega) (by omega) (by omega)
  · rw [show (↑(s-d):ℤ)-1 = ↑(s-d-1) by omega]
    exact v (j:=s-d-1) g p (by omega) (by omega) (by omega) (by omega)
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SharpGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem preclude (p : 40000 ≤ n) (g : n < m) (q : Range n m a b)
    (x : 17^n ∣ z.natAbs^2+1) (y : 17^m ∣ w.natAbs^2+1)
    (hy : w.natAbs < 5^b) (u : Tests n m a b) (v : Vanish n m a b z w) :
    False := by
  have big : 5 < z.natAbs := by
    have e : 17^2 ≤ z.natAbs^2+1 := Nat.le_of_dvd (by positivity)
      ((pow_dvd_pow _ (by omega : 2 ≤ n)).trans x)
    by_contra! a
    have := Nat.pow_le_pow_left a 2
    omega
  rcases u with a|c|d|f|h
  · exact first_ne big w (v (j:=0) a (by decide) (by decide) (by decide) (by decide) (by decide))
  · have dx : (17:ℤ) ∣ z^2+1 := by
      have r : (17:ℤ) ∣ (z.natAbs:ℤ)^2+1 := by
        exact_mod_cast (dvd_pow_self 17 (by omega : n ≠ 0)).trans x
      rwa [Int.natCast_natAbs,sq_abs] at r
    have dy : (17:ℤ)^m ∣ w^2+1 := by
      have r : (17:ℤ)^m ∣ (w.natAbs:ℤ)^2+1 := by exact_mod_cast y
      rwa [Int.natCast_natAbs,sq_abs] at r
    exact cubic_forbid (by omega) q.right hy dx dy (v (j:=1) c
      (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact single_nonzero z w (by omega) (v (j:=1) d
      (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact sixth_ne big w (v (j:=2) f (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact no_pair v h

theorem unique_aux (p : 40000 ≤ n) (g : n < m) (q : Range n m a b) (e : n ≤ a)
    (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1) (hx : x < 5^a) (hy : y < 5^b) : x=y := by
  by_contra ne
  have u := tests p q (separate p g q dx dy hx hy ne)
  obtain ⟨z,rfl,hX,hY⟩ := oriented (by omega) dx
  obtain ⟨w,rfl,hA,hB⟩ := oriented (by omega) dy
  exact preclude p g q dx dy hy u (vanish p e hX hY hA hB hx hy)

theorem unique (p : 40000 ≤ n) (g : n < m) (q : Range n m a b)
    (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1) (hx : x < 5^a) (hy : y < 5^b) : x=y := by
  have t : Range n m (max n a) b := by unfold Range at *;omega
  exact unique_aux p g t (le_max_left _ _) dx dy
    (hx.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))) hy
end
end OMA.A274721.SharpGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
def Range (n m a b : ℕ) :=
  (1000*a ≤ 1127*n ∧ 1000*b ≤ 1127*m) ∨
  (1000*a ≤ 1205*n ∧ b ≤ m) ∨ (a ≤ n ∧ 1000*b ≤ 1214*m)

def Cost (n m s u : ℕ) :=
  25*u ≤ 44*m ∧ 50*u ≤ 44*(n*s+m) ∧ 50*u ≤ 44*(n*(2*s+1))

def Fit (n m a b s d : ℕ) :=
  Cost n m s (b+a*d) ∧ Cost n m s (a*(2*s-d))

def Either (n m a b : ℕ) :=
  SharpGap.Fits n m a b 3 1 4 ∨ ∃ s d : ℕ, 0<s ∧ d<s ∧ Fit n m a b s d

def H (n m s : ℕ) := min (n*s) m + min (n*(s+1)) m

theorem cost (h : Cost n m s t) : 25*(2*t) ≤ 44*H n m s := by
  unfold Cost at h
  unfold H
  rw [show n*(2*s+1)=2*(n*s)+n by ring] at h
  rw [mul_add n s,mul_one]
  omega


end
end OMA.A274721.SplitGap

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

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
set_option maxHeartbeats 2400000 in
theorem zone1 (u : 1000*a ≤ 1127*n) (v : 1000*b ≤ 1127*m)
    (x : 44*n < 25*b) (y : m < 14*n) : Either n m a b := by
  unfold Either
  by_cases r0 : 1000*m ≤ 2342*n
  · refine Or.inr ⟨1,0,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r1 : 1000*m ≤ 2562*n
  · refine Or.inr ⟨2,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r2 : 1000*m ≤ 3685*n
  · refine Or.inl ?_
    unfold SharpGap.Fits
    norm_num; omega
  by_cases r3 : 1000*m ≤ 4465*n
  · refine Or.inr ⟨3,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r4 : 1000*m ≤ 5027*n
  · refine Or.inr ⟨4,2,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r5 : 1000*m ≤ 6027*n
  · refine Or.inr ⟨4,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r6 : 1000*m ≤ 7150*n
  · refine Or.inr ⟨6,3,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r7 : 1000*m ≤ 8712*n
  · refine Or.inr ⟨7,3,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r8 : 1000*m ≤ 10274*n
  · refine Or.inr ⟨8,3,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r9 : 1000*m ≤ 11397*n
  · refine Or.inr ⟨10,5,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r10 : 1000*m ≤ 12959*n
  · refine Or.inr ⟨11,5,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  refine Or.inr ⟨13,6,by decide,by decide,?_⟩
  unfold Fit Cost
  norm_num; omega

end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
set_option maxHeartbeats 2400000 in
theorem zone2 (u : 1000*a ≤ 1205*n) (v : 1000*b ≤ 1000*m)
    (x : 44*n < 25*b) (y : m < 14*n) : Either n m a b := by
  unfold Either
  by_cases r0 : 1000*m ≤ 2640*n
  · refine Or.inr ⟨1,0,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r1 : 1000*m ≤ 3195*n
  · refine Or.inr ⟨2,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r2 : 1000*m ≤ 4075*n
  · refine Or.inl ?_
    unfold SharpGap.Fits
    norm_num; omega
  by_cases r3 : 1000*m ≤ 4955*n
  · refine Or.inr ⟨3,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r4 : 1000*m ≤ 6065*n
  · refine Or.inr ⟨5,3,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r5 : 1000*m ≤ 7270*n
  · refine Or.inr ⟨5,2,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r6 : 1000*m ≤ 8380*n
  · refine Or.inr ⟨7,4,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r7 : 1000*m ≤ 8458*n
  · refine Or.inr ⟨8,5,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r8 : 1000*m ≤ 10140*n
  · refine Or.inr ⟨8,4,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r9 : 1000*m ≤ 11250*n
  · refine Or.inr ⟨10,6,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r10 : 1000*m ≤ 13010*n
  · refine Or.inr ⟨11,6,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  refine Or.inr ⟨12,6,by decide,by decide,?_⟩
  unfold Fit Cost
  norm_num; omega

end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
set_option maxHeartbeats 2400000 in
theorem zone3 (u : 1000*a ≤ 1000*n) (v : 1000*b ≤ 1214*m)
    (x : 44*n < 25*b) (y : m < 14*n) : Either n m a b := by
  unfold Either
  by_cases r0 : 1000*m ≤ 2174*n
  · refine Or.inr ⟨1,0,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r1 : 1000*m ≤ 2275*n
  · refine Or.inr ⟨2,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r2 : 1000*m ≤ 3525*n
  · refine Or.inl ?_
    unfold SharpGap.Fits
    norm_num; omega
  by_cases r3 : 1000*m ≤ 4250*n
  · refine Or.inr ⟨3,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r4 : 1000*m ≤ 5700*n
  · refine Or.inr ⟨4,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r5 : 1000*m ≤ 7775*n
  · refine Or.inr ⟨6,2,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r6 : 1000*m ≤ 10049*n
  · refine Or.inr ⟨7,1,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  by_cases r7 : 1000*m ≤ 12751*n
  · refine Or.inr ⟨10,3,by decide,by decide,?_⟩
    unfold Fit Cost
    norm_num; omega
  refine Or.inr ⟨13,4,by decide,by decide,?_⟩
  unfold Fit Cost
  norm_num; omega

end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem asymptotic (l : n*s ≤ m) (u : m < n*(s+1))
    (x : 50*(b+a*d) ≤ 44*(n*s+m)) (y : 50*(a*(2*s-d)) ≤ 44*(n*s+m)) :
    Fit n m a b s d := by
  rw [mul_add,mul_one] at u
  unfold Fit Cost
  rw [show n*(2*s+1)=2*(n*s)+n by ring]
  omega

theorem tail1 (l : n*s ≤ m) (u : m < n*(s+1)) (g : 14 ≤ s)
    (x : 1000*a ≤ 1127*n) (y : 1000*b ≤ 1127*m) : Either n m a b := by
  let d := (44*s+99)/100
  have v : 44*s ≤ 100*d := by unfold d;omega
  have w : 100*d ≤ 44*s+99 := by unfold d;omega
  refine Or.inr ⟨s,d,by omega,by omega,asymptotic l u ?_ ?_⟩
  · have va := Nat.mul_le_mul_left a w
    have vb := Nat.mul_le_mul_right s x
    have vc := Nat.mul_le_mul_left n g
    rw [mul_left_comm,mul_add,mul_left_comm a 44,mul_comm a 99] at va
    rw [mul_assoc,mul_assoc 1127] at vb
    rw [mul_comm n 14] at vc
    rw [mul_add,mul_one] at u
    omega
  · have va := Nat.mul_le_mul_left a (show 100*(2*s-d) ≤ 156*s by omega)
    have vb := Nat.mul_le_mul_right s x
    rw [mul_left_comm,mul_left_comm a 156] at va
    rw [mul_assoc,mul_assoc 1127] at vb
    omega

theorem tail2 (l : n*s ≤ m) (u : m < n*(s+1)) (g : 14 ≤ s)
    (x : 1000*a ≤ 1205*n) (y : 1000*b ≤ 1000*m) : Either n m a b := by
  let d := (54*s+99)/100
  have v : 54*s ≤ 100*d := by unfold d;omega
  have w : 100*d ≤ 54*s+99 := by unfold d;omega
  refine Or.inr ⟨s,d,by omega,by omega,asymptotic l u ?_ ?_⟩
  · have va := Nat.mul_le_mul_left a w
    have vb := Nat.mul_le_mul_right s x
    have vc := Nat.mul_le_mul_left n g
    rw [mul_left_comm,mul_add,mul_left_comm a 54,mul_comm a 99] at va
    rw [mul_assoc,mul_assoc 1205] at vb
    rw [mul_comm n 14] at vc
    rw [mul_add,mul_one] at u
    omega
  · have va := Nat.mul_le_mul_left a (show 100*(2*s-d) ≤ 146*s by omega)
    have vb := Nat.mul_le_mul_right s x
    rw [mul_left_comm,mul_left_comm a 146] at va
    rw [mul_assoc,mul_assoc 1205] at vb
    omega

theorem tail3 (l : n*s ≤ m) (u : m < n*(s+1)) (g : 14 ≤ s)
    (x : 1000*a ≤ 1000*n) (y : 1000*b ≤ 1214*m) : Either n m a b := by
  let d := (25*s+99)/100
  have v : 25*s ≤ 100*d := by unfold d;omega
  have w : 100*d ≤ 25*s+99 := by unfold d;omega
  refine Or.inr ⟨s,d,by omega,by omega,asymptotic l u ?_ ?_⟩
  · have va := Nat.mul_le_mul_left a w
    have vb := Nat.mul_le_mul_right s x
    have vc := Nat.mul_le_mul_left n g
    rw [mul_left_comm,mul_add,mul_left_comm a 25,mul_comm a 99] at va
    rw [mul_assoc,mul_assoc 1000] at vb
    rw [mul_comm n 14] at vc
    rw [mul_add,mul_one] at u
    omega
  · have va := Nat.mul_le_mul_left a (show 100*(2*s-d) ≤ 175*s by omega)
    have vb := Nat.mul_le_mul_right s x
    rw [mul_left_comm,mul_left_comm a 175] at va
    rw [mul_assoc,mul_assoc 1000] at vb
    omega

end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem upper (p : 40000 ≤ n) (q : n ≤ a)
    (xs : mag X ≤ 5^a) (ys : mag Y ≤ 5^a) (ds : mag (X-Y) ≤ 2)
    (as' : mag Z ≤ 5^b) (bs : mag V ≤ 2)
    (f : Fit n m a b s d) (hs : 0<s) (hd : d<s) (hj : j+d ≤ s) :
    mag (tr X Y (weights Z V d) (2*s-d) j)^2 < 17^(H n m s) := by
  let r := max (b+a*d) (a*(2*s-d))
  have x : mag (tr X Y (weights Z V d) (2*s-d) j) ≤ (2:ℝ)^(6*s)*5^r := by
    refine (oriented_bound (by omega : 0<a) xs ys ds as' bs).trans ?_
    have l : b+a*d ≤ r := le_max_left _ _
    have u : a*(2*s-d) ≤ r := le_max_right _ _
    calc
      _ ≤ (2:ℝ)^(6*s-1)*5^r+2^(6*s-1)*5^r := by gcongr <;> first | omega | norm_num
      _ = (2:ℝ)^(6*s)*5^r := by
        rw [← two_mul,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have z : 25*(2*r) ≤ 44*H n m s := by
    unfold r
    rcases le_total (b+a*d) (a*(2*s-d)) with h|h
    · rw [max_eq_right h];exact cost f.2
    · rw [max_eq_left h];exact cost f.1
  have h0 : 17500*(2*s) ≤ H n m s := by
    have u : a*(2*s-d) ≤ r := le_max_right _ _
    have y := Nat.mul_le_mul (p.trans q) (by omega : s ≤ 2*s-d)
    omega
  refine lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) x 2) ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm r]
  refine lt_of_le_of_lt ?_ (SharpGap.margin (by omega) h0 z)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : 6*s*2 ≤ 10*(2*s))) (by positivity)
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem tests (p : 40000 ≤ n) (q : Range n m a b) (t : 44*n < 25*b) :
    Either n m a b := by
  by_cases u : m < 14*n
  · rcases q with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact zone1 x y t u
    · exact zone2 x (by omega) t u
    · exact zone3 (by omega) y t u
  have g : 14 ≤ m/n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have l := Nat.mul_div_le m n
  have v : m < n*(m/n+1) := by
    rw [mul_comm]
    by_contra! he
    have bad := (Nat.le_div_iff_mul_le (by omega : 0<n)).mpr he
    omega
  rcases q with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact tail1 l v g x y
  · exact tail2 l v g x (by omega)
  · exact tail3 l v g (by omega) y

theorem separate (p : 40000 ≤ n) (g : n < m) (q : Range n m a b)
    (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1)
    (hx : x < 5^a) (hy : y < 5^b) (ne : x ≠ y) : 44*n < 25*b := by
  by_contra! r
  have z : 1000*a ≤ 1205*n := by unfold Range at q;omega
  have fx := SharpGap.margin_nat (by decide : 0<1) (by omega : 17500*1 ≤ n)
    (by omega : 25*a ≤ 44*n)
  have fy := SharpGap.margin_nat (by decide : 0<1) (by omega : 17500*1 ≤ n) r
  norm_num at fx fy
  have e := root_sum (by decide) (by decide) (by omega) dx
    ((pow_dvd_pow _ g.le).trans dy) ne (by omega) (by omega)
  omega
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem exclude (p : 40000 ≤ n) (q : n ≤ a)
    (hx : J^n ∣ X) (hy : (star J)^n ∣ Y)
    (ha : J^m ∣ Z) (hb : (star J)^m ∣ Z-V)
    (xs : mag X ≤ 5^a) (ys : mag Y ≤ 5^a) (ds : mag (X-Y) ≤ 2)
    (as' : mag Z ≤ 5^b) (bs : mag V ≤ 2)
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (e : X ≠ Y) (av : Z-V ≠ 0)
    (hs : 0<s) (hd : d<s) (fit : Fit n m a b s d) : False := by
  have start : weights Z V d 0 ≠ 0 := by
    simpa [weights,u,f,Ring.multichoose_one,sub_eq_add_neg] using av
  apply tr_no_pair (weights_rec Z V d) start x0 y0 e (2*s-d) (↑(s-d)) (by omega) (by omega)
  · by_contra bad
    have g := dims (s:=s) (r:=s+1) (d:=d) (j:=s-d) (t:=2*s-d)
      hx hy ha hb (by omega) (by omega)
    exact (upper (j:=s-d) p q xs ys ds as' bs fit hs hd (by omega)).not_ge (lower g bad)
  · rw [show (↑(s-d):ℤ)-1 = ↑(s-d-1) by omega]
    by_contra bad
    have g := dims (s:=s+1) (r:=s) (d:=d) (j:=s-d-1) (t:=2*s-d)
      hx hy ha hb (by omega) (by omega)
    have v := lower g bad
    rw [add_comm (min _ _)] at v
    exact (upper (j:=s-d-1) p q xs ys ds as' bs fit hs hd (by omega)).not_ge v
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem unique_aux (p : 40000 ≤ n) (g : n < m) (q : Range n m a b) (e : n ≤ a)
    (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1) (hx : x < 5^a) (hy : y < 5^b) : x=y := by
  by_contra ne
  have u := tests p q (separate p g q dx dy hx hy ne)
  obtain ⟨z,hz,hX,hY⟩ := oriented (by omega) dx
  obtain ⟨w,hw,hA,hB⟩ := oriented (by omega) dy
  let X : GaussianInt := z-I
  let Y : GaussianInt := z+I
  let Z : GaussianInt := w-I
  let V : GaussianInt := -2*I
  have ee : Z-V = (w:GaussianInt)+I := by unfold Z V; ring
  have hs1 : mag X ≤ 5^a := (mag_sub_I z).trans (by exact_mod_cast (show z.natAbs+1 ≤ 5^a by omega))
  have hs2 : mag Y ≤ 5^a := (mag_add_I z).trans (by exact_mod_cast (show z.natAbs+1 ≤ 5^a by omega))
  have hs3 : mag Z ≤ 5^b := (mag_sub_I w).trans (by exact_mod_cast (show w.natAbs+1 ≤ 5^b by omega))
  have hXY : X-Y = V := by unfold X Y V; ring
  have hs4 : mag V ≤ 2 := by
    have r := mag_sq V
    rw [show V.norm = 4 by decide] at r
    norm_num at r
    nlinarith
  have hb : (star J)^m ∣ Z-V := ee ▸ hB
  have hs : mag (X-Y) ≤ 2 := by rwa [hXY]
  rcases u with f | ⟨s,d,r,t,f⟩
  · have x3 : 3 < z.natAbs := by
      have le : 17 ≤ x^2+1 := Nat.le_of_dvd (by positivity)
        ((dvd_pow_self _ (by omega : n ≠ 0)).trans dx)
      rw [hz];nlinarith
    exact single_nonzero z w x3 (SharpGap.force (j:=1) p e hX hY hA hb hs1 hs2 hs
      hs3 hs4 f (by decide) (by decide) (by decide) (by decide) (by decide))
  · have x0 : X ≠ 0 := by
      intro t
      have h := congrArg Zsqrtd.im t
      simp [X,I] at h
    have dist : X ≠ Y := sub_ne_zero.mp (hXY ▸ (by decide : V ≠ 0))
    exact exclude p e hX hY hA hb hs1 hs2 hs hs3 hs4 x0
      (nonzero_plus z) dist (by rw [ee];exact nonzero_plus w) r t f

theorem unique (p : 40000 ≤ n) (g : n < m) (q : Range n m a b)
    (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1) (hx : x < 5^a) (hy : y < 5^b) : x=y := by
  have t : Range n m (max n a) b := by unfold Range at *;omega
  exact unique_aux p g t (le_max_left _ _) dx dy
    (hx.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))) hy
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
def Weak (n x : ℕ) := 40000 ≤ n ∧ 17^n ∣ x^2+1 ∧ x < 5^(1127*n/1000)
def Exact (n x : ℕ) := 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1

theorem same_index (p : 40000 ≤ n) (t : 1000*a ≤ 1214*n)
    (dx : 17^n ∣ x^2+1) (dy : 17^n ∣ y^2+1) (hx : x < 5^a) (hy : y < 5^a) :
    x=y := by
  by_contra h
  have fx := SharpGap.margin_nat (by decide : 0<1) (by omega : 17500*1 ≤ n)
    (by omega : 25*a ≤ 44*n)
  norm_num at fx
  have e := root_sum (by decide) (by decide) (by omega) dx dy h (by omega) (by omega)
  omega

theorem Weak.unique (r : Weak n x) (s : Weak m y) : x=y := by
  obtain ⟨p,dx,hx⟩ := r
  obtain ⟨q,dy,hy⟩ := s
  rcases lt_trichotomy n m with h|h|h
  · exact SplitGap.unique p h (Or.inl ⟨by omega,by omega⟩) dx dy hx hy
  · subst m
    exact same_index p (by omega) dx dy hx hy
  · exact (SplitGap.unique q h (Or.inl ⟨by omega,by omega⟩) dy dx hy hx).symm

theorem Exact.unique (p : Exact n x) (q : Exact m x) : n=m := by
  rcases lt_trichotomy n m with h|h|h
  · exact False.elim (p.2 ((pow_dvd_pow _ h).trans q.1))
  · exact h
  · exact False.elim (q.2 ((pow_dvd_pow _ h).trans p.1))

theorem one_small (p : Weak n x) (q : Weak m y) (u : Exact n x) (v : Exact m y) :
    n=m := by
  obtain rfl := p.unique q
  exact u.unique v
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem after (e : Exception n) (g : n < m) (d : 17^m ∣ y^2+1) :
    5^(1214*m/1000) ≤ y := by
  by_contra! h
  have f := exception_large e
  obtain ⟨_,u,v,w⟩ := exception17 e
  have t : Range n m n (1214*m/1000) := Or.inr (Or.inr ⟨by omega,by omega⟩)
  have eq := unique (by omega) g t v d u h
  apply w
  rw [eq]
  exact (pow_dvd_pow _ g).trans d

theorem before (e : Exception n) (p : 40000 ≤ m) (g : m ≤ n) (d : 17^m ∣ y^2+1)
    (h : y < 5^(1205*m/1000)) : y=OMA.S_oeis_a274721.a n := by
  obtain ⟨_,u,v,_⟩ := exception17 e
  rcases g.eq_or_lt with rfl|r
  · exact same_index p (by omega) d v h
      (u.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact unique p r (Or.inr (Or.inl ⟨by omega,le_rfl⟩)) d v h u

theorem capture (e : Exception n) (p : 40000 ≤ m) (d : 17^m ∣ y^2+1)
    (h : y < 5^(1205*m/1000)) : m ≤ n ∧ y=OMA.S_oeis_a274721.a n := by
  have g : m ≤ n := by
    by_contra! t
    exact h.not_ge ((Nat.pow_le_pow_right (by decide) (by omega)).trans (after e t d))
  exact ⟨g,before e p g d h⟩

theorem other (e : Exception n) (p : 40000 ≤ m) (t : m ≠ n) (d : Exact m y) :
    5^(1205*m/1000) ≤ y := by
  by_contra! r
  have h := (capture e p d.1 r).2
  subst y
  exact t (d.unique (exception17 e).2.2)

theorem from_second (p : 40000 ≤ m) (d : Exact m y) (l : 5^m ≤ y)
    (h : y < 5^(1205*m/1000)) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra r
  have e : Exception n := ⟨hn,r⟩
  have g : m=n := by
    by_contra t
    exact h.not_ge (other e p t d)
  subst m
  have a := (capture e p d.1 h).2
  exact l.not_gt (a ▸ (exception17 e).2.1)
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
open Fold

theorem growth : (17:ℕ)^2500 < 5^4401 := by decide +kernel

theorem convert_bound (h : Fold.Deep k l) (p : 4401*(3*k+6) ≤ 2500*(2*r)) :
    Fold.sample k < 5^r := by
  have b : 17^(3*k+6) ≤ 5^(2*r) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2500 ≠ 0) (by positivity)
    rw [← pow_mul,← pow_mul,mul_comm (3*k+6),mul_comm (2*r)]
    have d := Nat.pow_le_pow_left growth.le (3*k+6)
    rw [← pow_mul,← pow_mul] at d
    exact d.trans (Nat.pow_le_pow_right (by decide) p)
  rw [mul_comm 2,pow_mul] at b
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    ((Nat.lt_succ_self _).trans (h.interval.2.trans_le b))

def Long (k l : ℕ) := 40000 ≤ k ∧ 1172*k ≤ 1000*l ∧ Fold.Run k l
def Wide (k l : ℕ) := 40000 ≤ k ∧ 1096*k ≤ 1000*l ∧ Fold.Run k l

theorem Long.wide (h : Long k l) : SplitGap.Wide k l := by
  obtain ⟨p,g,f⟩ := h
  exact ⟨p,by omega,f⟩

theorem Wide.deep (h : SplitGap.Wide k l) : Deep k l := by
  obtain ⟨p,g,f⟩ := h
  exact ⟨by omega,by omega,f⟩

theorem Long.weak (h : Long k l) : Weak (exponent l) (Fold.sample k) := by
  have d := h.wide.deep
  obtain ⟨p,g,f⟩ := h
  exact ⟨by unfold exponent;omega,d.interval.1,convert_bound d (by unfold exponent;omega)⟩
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
open Fold PowerPair

theorem recover (p : 2*j ≤ n) (e : (J^n*c).im=-1)
    (b : 4*(17^n*c.norm.natAbs) < 17^(3*j)) :
    D j = (J^(n-2*j)*c).im := by
  have q : 0<j := by
    by_contra! t
    obtain rfl : j=0 := by omega
    rw [mul_zero,pow_zero] at b
    have a := GaussianInt.norm_pos.mpr (show J^n*c ≠ 0 by
      intro h;rw [h,Zsqrtd.im_zero] at e;omega)
    have g := Int.natAbs_pos.mpr a.ne'
    rw [Seventh.norm_left] at g
    omega
  have t : 4*(J^(n-2*j)*c).norm.natAbs < 17^j := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (17:ℕ)^(2*j) by positivity)
    rwa [mul_left_comm,norm_split p,← pow_add,show 2*j+j=3*j by omega]
  apply Fold.unique q (by rw [take_left p];exact e)
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
  rw [mul_pow,sq_abs,sq_abs]
  have u : 4*((J^(n-2*j)*c).norm.natAbs:ℤ) < (17:ℤ)^j := by exact_mod_cast t
  rw [Int.natCast_natAbs] at u
  nlinarith [Fold.lower j,Seventh.im_sq (J^(n-2*j)*c),le_abs_self (J^(n-2*j)*c).norm]

theorem bridge (h : 2*(j+2) ≤ n) (e : (J^n*c).im=-1)
    (b : 4*(17^n*c.norm.natAbs) < 17^(3*j)) : Step j := by
  have u : 4*(17^n*c.norm.natAbs) < 17^(3*(j+1)) :=
    b.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have v : 4*(17^n*c.norm.natAbs) < 17^(3*(j+2)) :=
    b.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Step,recover (by omega) e b,recover (by omega) e u,recover h e v]
  have w : J^(n-2*j)*c=J^4*(J^(n-2*(j+2))*c) := by
    rw [← mul_assoc,← pow_add,show 4+(n-2*(j+2))=n-2*j by omega]
  have t : J^(n-2*(j+1))*c=J^2*(J^(n-2*(j+2))*c) := by
    rw [← mul_assoc,← pow_add,show 2+(n-2*(j+2))=n-2*(j+1) by omega]
  rw [w,t,show J^4=(⟨161,240⟩:GaussianInt) by decide,
    show J^2=(⟨15,8⟩:GaussianInt) by decide]
  simp only [Zsqrtd.im_mul];ring
end
end OMA.A274721.SplitGap

namespace OMA.A274721.SplitGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
open Fold

theorem Wide.caught (h : SplitGap.Wide k l) (e : Exception n) :
    exponent l ≤ n ∧ Fold.sample k = OMA.S_oeis_a274721.a n := by
  have d := h.deep
  obtain ⟨p,g,f⟩ := h
  exact capture e (by unfold exponent;omega) d.interval.1
    (convert_bound d (by unfold exponent;omega))

theorem Wide.extend (h : SplitGap.Wide k l) (r : Deep i j)
    (e : Fold.sample k = Fold.sample i) : Run k j := by
  have a := h.deep.interval.2
  obtain ⟨p,g,f⟩ := h
  obtain ⟨c,b,t,_⟩ := r.solution
  rw [e,sample_eq b,from_im t] at a
  intro s u v
  by_cases w : s<l
  · exact f s u w
  apply bridge (by unfold exponent;omega : 2*(s+2) ≤ exponent j) t
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left a (by decide : 0<4)) ?_
  have p := Nat.mul_le_mul_right (17^(3*k+6)) (by decide : 4 ≤ 17^1)
  rw [← pow_add] at p
  exact p.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Long.join (h : Long k l) (g : Long i j) : Run k j :=
  h.wide.extend g.wide.deep (h.weak.unique g.weak)

theorem Wide.join (h : SplitGap.Wide k l) (g : SplitGap.Wide i j) (e : Exception n) : Run k j :=
  h.extend g.deep ((h.caught e).2.trans (g.caught e).2.symm)

theorem long_bound (a : Long k l) (b : Long i j) : 2*j ≤ 3*k+3 := by
  have t := a.join b
  have u := a.1
  by_cases h : k+2 ≤ j
  · exact (show Deep k j from ⟨by omega,h,t⟩).limit
  · omega
end
end OMA.A274721.SplitGap

namespace OMA.A274721.DigitIntervals
noncomputable section
open Finset Trinomial SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
def Vn (j : ℕ) := (Trinomial.value j).natAbs

theorem less (j : ℕ) : 2*Vn j < 17^j := by
  have a := value_bound j
  rw [← Int.natCast_natAbs] at a
  exact_mod_cast a

theorem root (j : ℕ) : 17^j ∣ Vn j^2+1 := (to_nat j j).mp (value_root j)

theorem step_strict (h : digit j ≠ 0) : Vn j < Vn (j+1) := by
  have t : (17:ℤ)^j ≤ |Trinomial.value (j+1)|+|Trinomial.value j| := by
    calc
      _ ≤ |(17:ℤ)^j*digit j| := by
        rw [abs_mul,abs_of_pos (by positivity : 0<(17:ℤ)^j)]
        exact le_mul_of_one_le_right (by positivity) (abs_pos.mpr h)
      _ = |Trinomial.value (j+1)-Trinomial.value j| := by rw [value_next,add_sub_cancel_left]
      _ ≤ _ := abs_sub _ _
  have s := value_bound j
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at t
  rw [← Int.natCast_natAbs] at s
  unfold Vn
  omega

theorem step_iff (j : ℕ) : Vn j = Vn (j+1) ↔ digit j=0 := by
  constructor
  · exact fun h => Classical.byContradiction fun g => (step_strict g).ne h
  · intro h;simp [Vn,value_next,h]

theorem mono : Monotone Vn := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases h : digit j=0
  · exact ((step_iff j).mpr h).le
  · exact (step_strict h).le

def Blank (r m : ℕ) := ∀ j : ℕ, r ≤ j → j < m → digit j = 0

theorem Blank.eq (p : r ≤ m) (h : Blank r m) : Vn r = Vn m := by
  induction m,p using Nat.le_induction with
  | base => rfl
  | succ m p ih =>
    exact (ih fun j a b => h j a (by omega)).trans
      ((step_iff m).mpr (h m p (by omega)))

theorem same (h : Vn r=Vn m) : Blank r m := by
  intro j p q
  apply (step_iff j).mp
  have x := mono p
  have y := mono (show j+1 ≤ m by omega)
  exact le_antisymm (mono (Nat.le_succ _)) (by omega)
end
end OMA.A274721.DigitIntervals

namespace OMA.A274721.DigitIntervals
noncomputable section
open Finset Trinomial SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem cap (j : ℕ) : Vn j^2+1 ≤ 17^(2*j) := by
  have p := less j
  have t := Nat.pow_lt_pow_left (show Vn j < 17^j by omega) (by decide : 2 ≠ 0)
  rw [mul_comm 2,pow_mul]
  exact t

theorem limit (h : Vn r=Vn m) : m ≤ 2*r := by
  have a : 17^m ≤ Vn m^2+1 := Nat.le_of_dvd (by positivity) (root m)
  rw [← h] at a
  by_contra! b
  exact (Nat.pow_lt_pow_right (by decide : 1<17) b).not_ge (a.trans (cap r))

theorem grow (p : 4401*r ≤ 2500*a) : 17^r ≤ 5^a := by
  apply le_of_pow_le_pow_left₀ (by decide : 2500 ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul,mul_comm r,mul_comm a]
  have d := Nat.pow_le_pow_left SplitGap.growth.le r
  rw [← pow_mul,← pow_mul] at d
  exact d.trans (Nat.pow_le_pow_right (by decide) p)

theorem Blank.bound (h : Blank r m) (p : r ≤ m) (q : 4401*r ≤ 2500*a) :
    Vn m < 5^a := by
  have t := less r
  rw [← h.eq p]
  exact lt_of_lt_of_le (by omega : Vn r < 17^r) (grow q)

theorem Blank.weak (h : Blank r m) (p : 40000 ≤ m) (q : 100*r ≤ 64*m) :
    Weak m (Vn m) := by
  exact ⟨p,root m,h.bound (by omega) (by omega)⟩

theorem Blank.capture (h : Blank r m) (p : 40000 ≤ m) (q : 1000*r ≤ 684*m)
    (e : Exception n) : m ≤ n ∧ Vn m=OMA.S_oeis_a274721.a n := by
  exact SplitGap.capture e p (root m) (h.bound (by omega) (by omega))

theorem occupied (p : n < m) (q : 1000*r ≤ 689*m) (e : Exception n) :
    ∃ j : ℕ, r ≤ j ∧ j < m ∧ digit j ≠ 0 := by
  have b := exception_large e
  by_contra! f
  exact (after e p (root m)).not_gt (Blank.bound f (by omega) (by omega))
end
end OMA.A274721.DigitIntervals

namespace OMA.A274721.DigitIntervals
noncomputable section
open Finset Trinomial SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
def Link (d : ℕ) : Prop :=
  ∀ r m s t : ℕ, 40000 ≤ m → 40000 ≤ t → 1000*r ≤ d*m → 1000*s ≤ d*t →
    Blank r m → Blank s t → Vn m = Vn t

theorem universal : Link 640 := by
  intro r m s t p q a b f g
  exact (f.weak p (by omega)).unique (g.weak q (by omega))

theorem conditional (e : Exception n) : Link 684 := by
  intro r m s t p q a b f g
  exact (f.capture p a e).2.trans (g.capture q b e).2.symm

def ladder (d k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => (1000*ladder d k i+d-1)/d

def Base (d k : ℕ) := 0<d ∧ d ≤ 700 ∧ 40000 ≤ k

theorem Base.next (p : Base d k) (i : ℕ) :
    1000*ladder d k i ≤ d*ladder d k (i+1) := by
  have g := Nat.mod_add_div (1000*ladder d k i+d-1) d
  have l := Nat.mod_lt (1000*ladder d k i+d-1) p.1
  rw [ladder]
  omega

theorem Base.floor (p : Base d k) (i : ℕ) : 40000 ≤ ladder d k i := by
  induction i with
  | zero => exact p.2.2
  | succ i ih =>
    have a := (p.next i).trans (Nat.mul_le_mul_right _ p.2.1)
    omega

theorem Base.increasing (p : Base d k) : StrictMono (ladder d k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have a := (p.next i).trans (Nat.mul_le_mul_right _ p.2.1)
  have h := p.floor i
  omega
end
end OMA.A274721.DigitIntervals

namespace OMA.A274721.DigitIntervals
noncomputable section
open Finset Trinomial SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem Base.skip (p : Base d k) (h : i<j) :
    2*ladder d k i < ladder d k (j+1) := by
  have a := (p.next i).trans (Nat.mul_le_mul_right _ p.2.1)
  have b := (p.next j).trans (Nat.mul_le_mul_right _ p.2.1)
  have f := p.increasing.monotone (show i+1 ≤ j by omega)
  have e := p.floor i
  omega

def Gap (d k i : ℕ) := Blank (ladder d k i) (ladder d k (i+1))

theorem avoid (p : Base d k) (q : Link d) (h : i<j)
    (a : Gap d k i) (b : Gap d k j) : False := by
  have u := q _ _ _ _ (p.floor _) (p.floor _) (p.next i) (p.next j) a b
  have v := Blank.eq (p.increasing.monotone (Nat.le_succ i)) a
  exact (p.skip h).not_ge (limit (v.trans u))

theorem one_gap (p : Base d k) (q : Link d) (a : Gap d k i) (b : Gap d k j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (avoid p q h a b).elim
  · exact h
  · exact (avoid p q h b a).elim

def digits (k l : ℕ) := (Ico k l).filter fun i => digit i ≠ 0

theorem hit (a : ¬Gap d k i) :
    ∃ r, ladder d k i ≤ r ∧ r < ladder d k (i+1) ∧ digit r ≠ 0 := by
  unfold Gap Blank at a
  push Not at a
  exact a
end
end OMA.A274721.DigitIntervals

namespace OMA.A274721.DigitIntervals
noncomputable section
open Finset Trinomial SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem used (p : Base d k) (h : i ≤ j) :
    digits k (ladder d k i) ⊆ digits k (ladder d k j) := by
  intro r t
  obtain ⟨t,u⟩ := mem_filter.mp t
  obtain ⟨a,b⟩ := mem_Ico.mp t
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨a,b.trans_le (p.increasing.monotone h)⟩,u⟩

theorem increment (p : Base d k) (a : ¬Gap d k i) :
    (digits k (ladder d k i)).card < (digits k (ladder d k (i+1))).card := by
  apply card_lt_card
  refine ⟨used p (Nat.le_succ i),?_⟩
  intro t
  obtain ⟨r,u,v,h⟩ := hit a
  have low : k ≤ ladder d k i := p.increasing.monotone (Nat.zero_le i)
  have e : r ∈ digits k (ladder d k (i+1)) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨low.trans u,v⟩,h⟩
  exact u.not_gt (mem_Ico.mp (mem_filter.mp (t e)).1).2

theorem count (p : Base d k) (q : Link d) (i : ℕ) :
    i ≤ (digits k (ladder d k i)).card ∨
      i ≤ (digits k (ladder d k i)).card+1 ∧ ∃ j < i, Gap d k j := by
  induction i with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ i ih =>
    by_cases h : Gap d k i
    · have b := card_le_card (used p (show i ≤ i+1 by omega))
      rcases ih with a|⟨_,j,g,t⟩
      · exact Or.inr ⟨by omega,i,by omega,h⟩
      · exact (g.ne (one_gap p q t h)).elim
    · have b := increment p h
      rcases ih with a|⟨a,j,g,t⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega,j,by omega,t⟩
end
end OMA.A274721.DigitIntervals

namespace OMA.A274721.DigitIntervals
noncomputable section
open Finset Trinomial SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y : ℕ} {z w : ℤ} {X Y Z V : GaussianInt}
theorem density (p : 40000 ≤ k) (i : ℕ) :
    i-1 ≤ (digits k (ladder 640 k i)).card := by
  rcases count (k:=k) ⟨by decide,by decide,p⟩ universal i with h|h <;> omega

theorem conditional_density (e : Exception n) (p : 40000 ≤ k) (i : ℕ) :
    i-1 ≤ (digits k (ladder 684 k i)).card := by
  rcases count (k:=k) ⟨by decide,by decide,p⟩ (conditional e) i with h|h <;> omega

theorem above (e : Exception n) (p : n ≤ k) (i : ℕ) : ¬Gap 689 k i := by
  have q := exception_large e
  have w : Base 689 k := ⟨by decide,by decide,by omega⟩
  have t : k < ladder 689 k (i+1) := w.increasing (Nat.succ_pos i)
  obtain ⟨r,x,y,v⟩ := occupied (p.trans_lt t) (w.next i) e
  intro h
  exact v (h r x y)

theorem after_density (e : Exception n) (p : n ≤ k) (i : ℕ) :
    i ≤ (digits k (ladder 689 k i)).card := by
  have q := exception_large e
  have w : Base 689 k := ⟨by decide,by decide,by omega⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact ih.trans_lt (increment w (above e p i))

theorem from_count (p : ∃ k i : ℕ, 40000 ≤ k ∧
    (digits k (ladder 684 k i)).card < i-1) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra r
  obtain ⟨k,i,h,g⟩ := p
  exact g.not_ge (conditional_density (n:=n) ⟨hn,r⟩ h i)
end
end OMA.A274721.DigitIntervals

namespace OMA.A274721.RemainderBand
noncomputable section
open Divisions SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y u v f g : ℕ}
theorem residual {B H W : ℕ} (hm : 0 < m) (ht : 0<t) (c : r.Coprime (17^t))
    (a : x=r*B+H) (b : x^2+1=17^m*B)
    (d : 17^m=r*(x+H)+17^t*W) : Exact m x := by
  have u : 17 ∣ 17^m := dvd_pow_self _ hm.ne'
  have v := dvd_pow_self 17 ht.ne'
  have p : 17 ∣ x^2+1 := u.trans ⟨B,b⟩
  have nd : ¬17 ∣ x := by
    intro l
    have := (Nat.dvd_add_iff_right (dvd_pow l (by decide : 2 ≠ 0))).mpr p
    exact (by decide : ¬17 ∣ (1:ℕ)) this
  refine ⟨⟨B,b⟩,?_⟩
  rw [b,pow_succ,mul_dvd_mul_iff_left (by positivity : (17:ℕ)^m ≠ 0)]
  intro z
  have cr := Nat.Coprime.of_dvd_left v c.symm
  have dx : 17 ∣ x+H := by
    apply cr.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left v W)).mpr
    rwa [← d]
  apply nd
  apply (by decide : Nat.Coprime 17 2).dvd_of_dvd_mul_left
  rw [show 2*x = r*B+(x+H) by omega]
  exact dvd_add (dvd_mul_of_dvd_right z r) dx

theorem extract (w : State (high (m+t)) (low (m+t)) r (17^t) u v f g)
    (ht : 0<t) (hm : t ≤ m) : ∃ x : ℕ, Exact m x ∧ x < 17^(m-t) := by
  have p : 17^t ∣ high (m+t)*u+low (m+t)*v := by
    apply w.c.symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_right (17^t) (high (m+t)*f+low (m+t)*g))).mpr
    rw [← w.sum]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨x,hx⟩ := p
  obtain ⟨B,_,a,b,c⟩ := w.factor hx rfl (by omega : t ≤ m+t)
  rw [Nat.add_sub_cancel] at b c
  have e := residual (by omega : 0 < m) ht w.c a b c
  refine ⟨x,e,?_⟩
  have xp : 0<x := by
    have u : 17 ≤ x^2+1 := Nat.le_of_dvd (by positivity)
      ((dvd_pow_self _ (by omega : m≠0)).trans e.1)
    by_contra! h
    rw [show x=0 by omega] at u
    contradiction
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (17^t))
  rw [← pow_add,Nat.add_sub_of_le hm]
  refine (Nat.mul_lt_mul_of_pos_right w.rs xp).trans_le ?_
  conv_rhs => rw [c]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
end
end OMA.A274721.RemainderBand

namespace OMA.A274721.RemainderBand
noncomputable section
open Divisions SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y u v f g : ℕ}
def rems (a b : ℕ) : List ℕ :=
  if _h : b=0 then [] else b :: rems b (a%b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

def Mark (k t : ℕ) := 17^t ∈ rems (high k) (low k)

theorem exists_state {z : ℕ} (w : State a b r s u v f g) (e : z ∈ rems r s) :
    ∃ i u v f g, State a b i z u v f g := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [rems,dif_neg w.pos.ne',List.mem_cons] at e
    rcases e with rfl|e
    · exact ⟨_,_,_,_,_,w⟩
    by_cases h : r%s=0
    · rw [h,rems,dif_pos rfl] at e
      contradiction
    exact ih _ (Nat.mod_lt r w.pos) (w.change h) e

theorem cross (w : State a b r s u v f g) (p : 0<x) (h : x<r) :
    ∃ i j u v f g, State a b i j u v f g ∧ x < i ∧ j ≤ x ∧ j ∈ rems r s := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [rems,dif_neg w.pos.ne']
    by_cases q : s ≤ x
    · exact ⟨_,_,_,_,_,_,w,h,q,List.mem_cons_self⟩
    have a : r%s ≠ 0 := fun e => q (by rw [w.terminal e]; exact p)
    obtain ⟨i,j,u,v,f,g,c,d,t,z⟩ :=
      ih _ (Nat.mod_lt r w.pos) (w.change a) (by omega)
    exact ⟨i,j,u,v,f,g,c,d,t,List.mem_cons_of_mem _ z⟩
end
end OMA.A274721.RemainderBand

namespace OMA.A274721.RemainderBand
noncomputable section
open Divisions SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y u v f g : ℕ}
theorem small (e : Exception n) (p : 7*t ≤ 3*n) :
    4*17^t*OMA.S_oeis_a274721.a n < 17^n := by
  have u := exception_large e
  have a := SharpGap.margin_nat (by decide : 0<1)
    (by omega : 17500*1 ≤ n-t) (by omega : 25*n ≤ 44*(n-t))
  have b : 4*OMA.S_oeis_a274721.a n < 17^(n-t) :=
    lt_of_le_of_lt (Nat.mul_le_mul (by decide) (exception17 e).2.1.le) a
  have c := Nat.mul_lt_mul_of_pos_left b (by positivity : 0 < (17:ℕ)^t)
  rw [mul_assoc,mul_left_comm]
  rwa [← pow_add,Nat.add_sub_of_le (by omega : t ≤ n)] at c

theorem occurs (e : Exception n) (p : 7*t ≤ 3*n) : Mark (n+t) t := by
  have a := exception_large e
  obtain ⟨r,s,u,v,f,g,w,h,l,q⟩ := cross (Divisions.initial (by omega : 0<n+t))
    (by positivity : 0 < 17^t) (start_above (by omega : t<n))
  have d := (exception17 e).2.2
  have g := (w.at_wide (by omega) h l d.1 d.2 (small e p)).2
  unfold Mark
  rwa [g] at q
end
end OMA.A274721.RemainderBand

namespace OMA.A274721.RemainderBand
noncomputable section
open Divisions SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y u v f g : ℕ}
theorem Mark.root (h : Mark (m+t) t) (p : 0<t) (g : t ≤ m) :
    ∃ x : ℕ, Exact m x ∧ x < 17^(m-t) := by
  obtain ⟨_,_,_,_,_,w⟩ := exists_state (Divisions.initial (by omega : 0 < m+t)) h
  exact extract w p g

theorem Mark.weak (h : Mark (m+t) t) (p : 40000 ≤ m) (g : t ≤ m) (l : 36*m ≤ 100*t) :
    ∃ x : ℕ, Weak m x ∧ Exact m x := by
  obtain ⟨x,a,b⟩ := h.root (by omega) g
  exact ⟨x,⟨p,a.1,b.trans_le (DigitIntervals.grow (by omega))⟩,a⟩

theorem Mark.pinned (h : Mark (m+t) t) (p : 40000 ≤ m) (g : t ≤ m) (l : 316*m ≤ 1000*t)
    (e : Exception n) : m=n := by
  obtain ⟨x,d,b⟩ := h.root (by omega) g
  by_contra neq
  exact (other e p neq d).not_gt (b.trans_le (DigitIntervals.grow (by omega)))

def PrimeRow (k t : ℕ) := 60000 ≤ k ∧ 9*k ≤ 34*t ∧ 2*t ≤ k ∧ Mark k t

theorem PrimeRow.unique (h : PrimeRow k t) (p : PrimeRow l s)
    (a : 40000 ≤ k-t) (b : 40000 ≤ l-s) : k-t=l-s := by
  obtain ⟨_,x,y,r⟩ := h
  obtain ⟨_,u,v,q⟩ := p
  rw [show k=k-t+t by omega] at r
  rw [show l=l-s+s by omega] at q
  obtain ⟨_,u1,u2⟩ := r.weak a (by omega) (by omega)
  obtain ⟨_,v1,v2⟩ := q.weak b (by omega) (by omega)
  exact one_small u1 v1 u2 v2
end
end OMA.A274721.RemainderBand

namespace OMA.A274721.RemainderBand
noncomputable section
open Divisions SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y u v f g : ℕ}
def Band (k : ℕ) := ∃ t : ℕ, k ≤ 4*t ∧ 10*t ≤ 3*k ∧ Mark k t

theorem iff_mark (e : Exception n) (p : 60000 ≤ k) (g : k ≤ 4*t) (l : 10*t ≤ 3*k) :
    Mark k t ↔ k=n+t := by
  constructor
  · intro h
    rw [show k=k-t+t by omega] at h
    have b := h.pinned (by omega) (by omega) (by omega) e
    omega
  · intro h
    rw [h];exact occurs e (by omega)

theorem band_iff (e : Exception n) (p : 60000 ≤ k) :
    Band k ↔ 4*n ≤ 3*k ∧ 7*k ≤ 10*n := by
  constructor
  · rintro ⟨t,h,l,q⟩
    have f := (iff_mark e p h l).mp q
    omega
  · intro h
    exact ⟨k-n,by omega,by omega,(iff_mark e p (by omega) (by omega)).mpr (by omega)⟩

theorem two (e : Exception n) :
    ∃ k : ℕ, 140000000 ≤ k ∧ Band k ∧ Band (k+1) := by
  have v := exception_large e
  refine ⟨(4*n+2)/3,by omega,?_,?_⟩
  · exact (band_iff e (by omega)).mpr (by omega)
  · exact (band_iff e (by omega)).mpr (by omega)

theorem from_pairs (h : ∀ k : ℕ, 140000000 ≤ k → Band k → ¬Band (k+1)) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra r
  obtain ⟨k,p,a,b⟩ := two (n:=n) ⟨hn,r⟩
  exact h k p a b
end
end OMA.A274721.RemainderBand

namespace OMA.A274721.RemainderBand
noncomputable section
open Divisions SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y u v f g : ℕ}
theorem descend (p : 0 < m) (q : j < m) (d : Exact m x)
    (b : 4*17^j*x < 17^m) : Mark (m+j) j := by
  obtain ⟨r,s,u,v,f,g,w,h,l,z⟩ := cross (Divisions.initial (by omega : 0 < m+j))
    (by positivity : 0 < 17^j) (start_above q)
  have g := (w.at_wide p h l d.1 d.2 b).2
  unfold Mark
  rwa [g] at z

theorem Mark.below (h : Mark (m+t) t) (p : 0<t) (g : t ≤ m) (l : j<t) :
    Mark (m+j) j := by
  obtain ⟨x,d,b⟩ := h.root p g
  apply descend (by omega) (by omega) d
  have a : 4*17^j ≤ 17^t := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0<17) l)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by decide)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right x a) ?_
  have v := Nat.mul_lt_mul_of_pos_left b (by positivity : 0 < (17:ℕ)^t)
  rwa [← pow_add,Nat.add_sub_of_le g] at v

def Core (m t : ℕ) :=
  40000 ≤ m ∧ 36*m ≤ 100*t ∧ t ≤ m ∧ Mark (m+t) t

theorem Core.unique (h : Core m t) (q : Core n s) : m=n := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨e,f,g,i⟩ := q
  obtain ⟨_,u,v⟩ := d.weak a c b
  obtain ⟨_,x,y⟩ := i.weak e g f
  exact one_small u x v y

theorem Core.down (h : Core m t) (a : 36*m ≤ 100*j) (b : j ≤ t) : Core m j := by
  rcases b.eq_or_lt with rfl|r
  · exact h
  obtain ⟨u,v,w,d⟩ := h
  exact ⟨u,a,by omega,d.below (by omega) w r⟩
end
end OMA.A274721.RemainderBand

namespace OMA.A274721.RemainderBand
noncomputable section
open Divisions SplitGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b : ℕ} {x y u v f g : ℕ}
def start (m : ℕ) := (36*m+99)/100

theorem Core.pinned (h : Core m t) (e : Exception n) : m=n := by
  obtain ⟨p,q,r,w⟩ := h
  exact w.pinned p r (by omega) e

theorem Core.first (h : Core m t) : Core m (start m) := by
  have v := h.2.1
  exact h.down (by unfold start;omega) (by unfold start;omega)

theorem full (e : Exception n) (h : start n ≤ t) (q : t ≤ start n + 6000000) :
    Core n t := by
  have v := exception_large e
  unfold start at h q
  exact ⟨by omega,by omega,by omega,occurs e (by omega)⟩

theorem from_end (h : ∀ n : ℕ, 105000000 < n →
    ¬Mark (n+(start n+6000000)) (start n+6000000)) :
    ∀ n : ℕ, 1<n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra r
  have e : Exception n := ⟨hn,r⟩
  exact h n (exception_large e) (full e (by omega) le_rfl).2.2.2

theorem Core.bound (h : Core m t) : t < m := by
  obtain ⟨u,v,w,d⟩ := h
  obtain ⟨x,q,b⟩ := d.root (by omega) w
  by_contra! l
  rw [Nat.sub_eq_zero_of_le l,pow_zero] at b
  have a : 17 ≤ x^2+1 := Nat.le_of_dvd (by positivity)
    ((dvd_pow_self _ (by omega : m≠0)).trans q.1)
  rw [show x=0 by omega] at a
  contradiction
end
end OMA.A274721.RemainderBand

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

abbrev Row := Ratio × ℕ × ℕ × Bool

def verify (A H B W : ℕ) (P : Ratio) : List Row → Bool
  | [] => decide (32 * P.2 ≤ P.1)
  | (Q,s,d,singleTest)::L =>
    (if singleTest then certify A H B W P Q 3 1 4 3
      else decide (0<s ∧ d<s) && certify A H B W P Q s d (2*s-d) (s+1))
        && verify A H B W Q L

def checks (A H B W : ℕ) (P : Ratio) (L : List Row) :=
  segment (1,1) P (1+H) B 1000 0 && segment (1,1) P (1+A) W 1000 0 &&
  verify A H B W P L

theorem traverse (hx : Box n (A*n) (H*n) X) (hz : Box m (B*m) (W*m) Z)
    (hn : 1000000 ≤ n) (p : H*n+1000 ≤ A*n) (q : m ≤ 32*n)
    {L : List Row} (e : verify A H B W P L) (hp : P.1*n < P.2*m) :
    Quartic X Z := by
  induction L generalizing P with
  | nil =>
    simp only [verify,decide_eq_true_eq] at e
    exfalso
    linarith only [Nat.mul_le_mul_right n e,Nat.mul_le_mul_left P.2 q,hp]
  | cons row L ih =>
    obtain ⟨Q,s,d,t⟩ := row
    simp only [verify,Bool.and_eq_true] at e
    rcases lt_or_ge (Q.1*n) (Q.2*m) with g | g
    · exact ih e.2 g
    cases t
    · simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at e
      exact (paired hx hz p e.1.1.1 e.1.1.2
        (certified e.1.2 hn hp.le g (by omega))).elim
    · simp only [if_true] at e
      exact single hx hz p (certified e.1 hn hp.le g le_rfl)

theorem small_ratio (hx : Box n (A*n) (H*n) X) (hz : Box m (B*m) (W*m) Z)
    (hn : 1000000 ≤ n) (p : H*n+1000 ≤ A*n) (r : n ≤ m) (q : m ≤ 32*n)
    {L : List Row} (e : checks A H B W P L) : Parallel X Z ∨ Quartic X Z := by
  simp only [checks,Bool.and_eq_true] at e
  rcases lt_or_ge (P.1*n) (P.2*m) with g | g
  · exact Or.inr (traverse hx hz hn p q e.2 g)
  have u : (1,1).1*n ≤ (1,1).2*m := by simpa using r
  left
  apply short_cross hx hz p r
  · linarith only [hn,line e.1.1 u g]
  · linarith only [hn,line e.1.2 u g]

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
def Rule (A H B W : ℕ) :=
  ∃ (k : ℕ) (P : Ratio) (L : List Row), Tail A H B W k ∧ checks A H B W P L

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

theorem apply_rule (e : Rule A H B W) (hx : Box n (A*n) (H*n) X)
    (hz : Box m (B*m) (W*m) Z) (hn : 1000000 ≤ n) (p : H*n+1000 ≤ A*n) (r : n ≤ m) :
    Parallel X Z ∨ Quartic X Z := by
  obtain ⟨k,P,L,t,f⟩ := e
  by_cases u : m ≤ 32*n
  · exact small_ratio hx hz hn p r u f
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
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
theorem table0 : Rule 667 26 569 0 := by
  refine ⟨53, (973,569),
    [((1447,569),1,0,false), ((1780,569),2,1,false), ((2254,569),3,1,true),
     ((2728,569),3,1,false), ((3061,569),4,2,false), ((394,69),5,3,false),
     ((4009,569),5,2,false), ((4675,569),7,4,false), ((5623,569),8,4,false),
     ((6571,569),9,4,false), ((7570,569),12,7,false), ((8518,569),13,7,false),
     ((9799,569),15,8,false), ((11080,569),17,9,false), ((12694,569),20,11,false),
     ((14590,569),22,11,false), ((16537,569),26,14,false), ((18766,569),29,15,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table1 : Rule 641 90 569 0 := by
  refine ⟨46, (909,569),
    [((1319,569),1,0,false), ((178,69),2,1,false), ((2088,569),3,1,true),
     ((2498,569),3,1,false), ((2857,569),4,2,false), ((3318,569),4,1,false),
     ((4036,569),6,3,false), ((4497,569),6,2,false), ((5215,569),8,4,false),
     ((6035,569),9,4,false), ((6855,569),10,4,false), ((7573,569),12,6,false),
     ((8393,569),13,6,false), ((9572,569),15,7,false), ((10751,569),17,8,false),
     ((11930,569),19,9,false), ((13109,569),21,10,false), ((14390,569),22,9,false),
     ((15928,569),25,11,false), ((17466,569),28,13,false), ((19106,569),30,13,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table2 : Rule 577 131 569 0 := by
  refine ⟨36, (868,569),
    [((1237,569),1,0,false), ((160,69),2,1,false), ((2029,569),3,1,true),
     ((2398,569),3,1,false), ((3136,569),4,1,false), ((3874,569),5,1,false),
     ((4720,569),7,3,false), ((5773,569),8,2,false), ((6934,569),10,3,false),
     ((8518,569),13,5,false), ((10102,569),16,7,false), ((12001,569),19,8,false),
     ((14215,569),22,8,false), ((16960,569),27,11,false), ((20020,569),32,13,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table3 : Rule 536 152 569 0 := by
  refine ⟨29, (847,569),
    [((1195,569),1,0,false), ((53,23),2,1,false), ((2007,569),3,1,true),
     ((2587,569),3,0,false), ((3051,569),4,1,false), ((4211,569),6,2,false),
     ((5371,569),8,3,false), ((6763,569),10,3,false), ((8619,569),13,4,false),
     ((10707,569),16,4,false), ((13491,569),21,7,false), ((16739,569),26,8,false),
     ((20451,569),32,10,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table4 : Rule 515 167 569 0 := by
  refine ⟨24, (832,569),
    [((1165,569),1,0,false), ((50,23),2,1,false), ((1831,569),2,0,false),
     ((2497,569),3,0,false), ((3163,569),4,0,false), ((4133,569),6,2,false),
     ((5465,569),8,2,false), ((6797,569),10,2,false), ((8614,569),13,3,false),
     ((10612,569),16,3,false), ((13095,569),20,4,false), ((16063,569),25,6,false),
     ((19697,569),31,8,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table5 : Rule 569 0 667 73 := by
  refine ⟨45, (999,667),
    [((1499,667),1,0,false), ((430,167),2,1,false), ((2430,667),3,1,true),
     ((2930,667),3,1,false), ((3361,667),4,2,false), ((4361,667),5,2,false),
     ((5361,667),6,2,false), ((6792,667),8,3,false), ((8223,667),10,4,false),
     ((10085,667),13,6,false), ((12085,667),15,6,false), ((14516,667),18,7,false),
     ((17378,667),22,9,false), ((20809,667),26,10,false), ((24671,667),31,12,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table6 : Rule 569 0 594 120 := by
  refine ⟨56, (37,22),
    [((1499,594),1,0,false), ((965,297),2,1,false), ((45,11),3,1,true),
     ((3361,594),4,2,false), ((4361,594),5,2,false), ((2896,297),7,3,false),
     ((3827,297),10,5,false), ((1586,99),13,7,false), ((11947,594),16,8,false),
     ((2540,99),21,11,false), ((9551,297),26,13,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table7 : Rule 569 0 547 150 := by
  refine ⟨63, (999,547),
    [((361,150),1,0,false), ((1930,547),2,1,false), ((2430,547),3,1,true),
     ((3361,547),4,2,false), ((4792,547),6,3,false), ((6654,547),9,5,false),
     ((8947,547),13,8,false), ((11809,547),17,10,false), ((4291,150),22,12,false),
     ((20395,547),29,16,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel

theorem table8 : Rule 569 0 517 167 := by
  refine ⟨67, (999,517),
    [((361,167),1,0,false), ((1930,517),2,1,false), ((2792,517),4,3,false),
     ((3792,517),5,3,false), ((5223,517),7,4,false), ((7085,517),10,6,false),
     ((9809,517),15,10,false), ((13102,517),20,13,false), ((17826,517),27,17,false)], ?_, ?_⟩
  · unfold Tail
    decide +kernel
  · decide +kernel


end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
def Thin (n : ℕ) (X : GaussianInt) :=
  J^n ∣ X ∧ X.im ≠ 0 ∧ mag X * |(X.im:ℝ)| ≤ G^(667*n)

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

theorem Thin.im (e : Thin n X) : |(X.im:ℝ)| ≤ G^(167*n) := by
  have gp := Gpos
  apply le_of_mul_le_mul_left _ (pow_pos gp (500*n))
  rw [← pow_add,show 500*n+167*n=667*n by ring]
  exact (mul_le_mul_of_nonneg_right (floor_mag e.1 e.2.1) (abs_nonneg _)).trans e.2.2

theorem Thin.box (e : Thin n X) (p : a+h=667) (q : G^(h*n) ≤ |(X.im:ℝ)|)
    (u : |(X.im:ℝ)| ≤ G^(H*n)) : Box n (a*n) (H*n) X := by
  have gp := Gpos
  refine ⟨e.1,e.2.1,?_,u⟩
  apply le_of_mul_le_mul_right _ (pow_pos gp (h*n))
  rw [← pow_add,← add_mul,p]
  exact (mul_le_mul_of_nonneg_left q (show 0 ≤ mag X from norm_nonneg _)).trans e.2.2

theorem Thin.first (e : Thin n X) : G^(0*n) ≤ |(X.im:ℝ)| := by
  rw [zero_mul,pow_zero]
  exact_mod_cast (show (1:ℤ) ≤ |X.im| from abs_pos.mpr e.2.1)

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
theorem Thin.narrow (e : Thin n X) (g : 1000000 ≤ n) : 3*|X.im| < |X.re| := by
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
      _ ≤ 4*G^(167*n) := t.trans (by gcongr)
      _ < G^1000*G^(167*n) := by gcongr;rw [Gpow];norm_num
      _ ≤ G^(500*n) := by rw [← pow_add]; exact pow_le_pow_right₀ Ggt.le (by omega)
  exact (lt_irrefl _) i

theorem Thin.reject (e : Thin n X) (g : 1000000 ≤ n) (i : Z.im = -1) :
    ¬ Quartic X Z := by
  intro h
  have t := e.narrow g
  have p : X.re ≠ 0 := by intro a;rw [a,abs_zero] at t; linarith [abs_nonneg X.im]
  unfold Quartic at h
  rw [i] at h
  exact t.not_ge (QuarticGap.reverse (w:=-Z.re) p e.2.1 (by linear_combination h))

theorem Thin.small (e : Thin n X) (g : 1000000 ≤ n) :
    (5184*(X.re^2+X.im^2)*X.im^2)^3 < (17:ℤ)^(5*n) := by
  have gp := Gpos
  have t : (5184*((X.re:ℝ)^2+X.im^2)*X.im^2)^3 < (17:ℝ)^(5*n) := by
    rw [← cnorm, mul_assoc (5184:ℝ), ← sq_abs (X.im:ℝ), ← mul_pow]
    calc
      _ ≤ (5184*(G^(667*n))^2)^3 := by
        have l : 0 ≤ mag X := norm_nonneg _
        gcongr
        exact e.2.2
      _ < ((G^1000)^4*(G^(667*n))^2)^3 := by gcongr;rw [Gpow];norm_num
      _ ≤ _ := by
        rw [← Gpow,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ Ggt.le (by omega)
  exact_mod_cast t

theorem Thin.reject_left (e : Thin m Z) (g : 1000000 ≤ m) (h : 0<n)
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

end
end OMA.A274721.BoxGap

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
theorem with_right (hx : Thin n X) (hz : Box m (569*m) (0*m) Z) (i : Z.im = -1)
    (g : 1000000 ≤ n) (t : n ≤ m) : Parallel X Z := by
  have test {a h l : ℕ} (q : Rule a l 569 0) (r : a+h=667) (p : l*n+1000 ≤ a*n)
      (b : G^(h*n) ≤ |(X.im:ℝ)|) (u : |(X.im:ℝ)| ≤ G^(l*n)) : Parallel X Z :=
    (apply_rule q (hx.box r b u) hz g p t).resolve_right (hx.reject g i)
  rcases le_total |(X.im:ℝ)| (G^(26*n)) with e|e
  · exact test table0 (by decide) (by omega) hx.first e
  rcases le_total |(X.im:ℝ)| (G^(90*n)) with f|f
  · exact test table1 (by decide) (by omega) e f
  rcases le_total |(X.im:ℝ)| (G^(131*n)) with u|u
  · exact test table2 (by decide) (by omega) f u
  rcases le_total |(X.im:ℝ)| (G^(152*n)) with v|v
  · exact test table3 (by decide) (by omega) u v
  exact test table4 (by decide) (by omega) v hx.im

theorem with_left (hx : Box n (569*n) (0*n) X) (i : X.im = -1) (hz : Thin m Z)
    (g : 1000000 ≤ n) (t : n ≤ m) : Parallel X Z := by
  have test {a h l : ℕ} (q : Rule 569 0 a l) (r : a+h=667)
      (b : G^(h*m) ≤ |(Z.im:ℝ)|) (u : |(Z.im:ℝ)| ≤ G^(l*m)) : Parallel X Z :=
    (apply_rule q hx (hz.box r b u) g (by omega) t).resolve_right
      (hz.reject_left (by omega) (by omega) hx.1 i)
  rcases le_total |(Z.im:ℝ)| (G^(73*m)) with e|e
  · exact test table5 (by decide) hz.first e
  rcases le_total |(Z.im:ℝ)| (G^(120*m)) with f|f
  · exact test table6 (by decide) e f
  rcases le_total |(Z.im:ℝ)| (G^(150*m)) with u|u
  · exact test table7 (by decide) f u
  exact test table8 (by decide) u hz.im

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

namespace OMA.A274721.BoxGap
noncomputable section
open OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w M A B H W : ℕ} {x y z u v : ℤ} {X Y Z V c : GaussianInt}
def Locked (n x : ℕ) : Prop :=
  SplitGap.Exact n x ∧ ∀ k : ℕ, 1000000 ≤ k → ∀ Z : GaussianInt, Thin k Z →
    Z.re.natAbs = Z.im.natAbs*x

theorem same (h : Short n c) (hn : 1000000 ≤ n) (hz : Thin m Z) (hm : 1000000 ≤ m) :
    Z.re.natAbs = Z.im.natAbs*(J^n*c).re.natAbs := by
  have x := of_short h (by omega)
  have u : Parallel (J^n*c) Z := by
    rcases le_total n m with t|t
    · exact with_left x h.1 hz hn t
    · have y := with_right hz x h.1 hm t
      unfold Parallel at y ⊢
      rw [mul_comm,mul_comm _ Z.re]
      exact y.symm
  unfold Parallel at u
  rw [h.1,neg_one_mul] at u
  simpa [Int.natAbs_mul,mul_comm] using (congrArg Int.natAbs u).symm

theorem lock (e : Exception n) : ∃ x : ℕ, Locked n x ∧ x < 5^n := by
  have hn := exception_large e
  obtain ⟨c,h⟩ := (criterion e.1).mp e
  have t : (((J^n*c).re:ℤ):GaussianInt)-I = J^n*c := by
    apply Zsqrtd.ext <;> simp [I,h.1]
  have q := norm_quot t
  refine ⟨_,⟨⟨⟨_,q⟩,?_⟩,fun k hk Z hz => same h (by omega) hz hk⟩,?_⟩
  · rw [q,pow_succ,mul_dvd_mul_iff_left (by positivity : (17:ℕ)^n ≠ 0)]
    exact h.2.1
  · refine lt_trans ?_ (limit_spec e.1).1
    by_contra! w
    have := Nat.pow_le_pow_left w 2
    have := h.2.2
    omega

theorem from_thin (p : 1000000 ≤ n) (q : 1000000 ≤ m)
    (hx : Thin n X) (hz : Thin m Z)
    (d : X.re.natAbs*Z.im.natAbs ≠ Z.re.natAbs*X.im.natAbs) :
    ∀ k : ℕ, 1<k → OMA.S_oeis_a274721.a k = A034939 k ∨
      OMA.S_oeis_a274721.a k = 5^k-A034939 k := by
  intro k hk
  by_contra bad
  obtain ⟨x,h,_⟩ := lock (n:=k) ⟨hk,bad⟩
  exact d (by rw [h.2 n p X hx,h.2 m q Z hz];ring)

end
end OMA.A274721.BoxGap

namespace OMA.A274721.LargeDigit
noncomputable section
open Divisions BoxGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem orient (z : ℤ) (u : ℕ) :
    ∃ w : ℤ, w.natAbs=u ∧ z*w=↑z.natAbs*(u:ℤ) := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 z with t|t
  · exact ⟨u,by simp,by rw [abs_of_nonneg t]⟩
  · exact ⟨-↑u,by simp,by rw [abs_of_nonpos t];ring⟩

theorem vec (k u v : ℕ) :
    ∃ Z : GaussianInt, J^k ∣ Z ∧ Z.re.natAbs=first k*u+other k*v ∧
      Z.norm.natAbs=17^k*(u^2+v^2) := by
  obtain ⟨p,hp,gp⟩ := orient (J^k).re u
  obtain ⟨q,hq,gq⟩ := orient (J^k).im v
  let c : GaussianInt := ⟨p,-q⟩
  refine ⟨_,dvd_mul_right (J^k) c,?_,?_⟩
  · have e : (J^k*c).re = ((first k*u+other k*v:ℕ):ℤ) := by
      simp [c,first,other,gp,gq]
    rw [e,Int.natAbs_natCast]
  · rw [Zsqrtd.norm_mul,norm_power,Int.natAbs_mul,Int.natAbs_pow,BoxGap.norm_eq]
    have e : c.re^2+c.im^2=((u^2+v^2:ℕ):ℤ) := by
      simp [c,← hp,← hq]
    rw [e,Int.natAbs_natCast];rfl

theorem vector (h : State (high k) (low k) r s u v f g) :
    ∃ Z : GaussianInt, J^k ∣ Z ∧ Z.re.natAbs=high k*u+low k*v ∧ Z.im.natAbs=s := by
  obtain ⟨Z,d,e,l⟩ : ∃ Z : GaussianInt, J^k ∣ Z ∧ Z.re.natAbs=high k*u+low k*v ∧
      Z.norm.natAbs=17^k*(u^2+v^2) := by
    rcases le_total (other k) (first k) with t|t
    · simpa [high,low,max_eq_left t,min_eq_right t] using vec k u v
    · simpa [high,low,max_eq_right t,min_eq_left t,add_comm] using vec k v u
  refine ⟨Z,d,e,?_⟩
  have a : Z.norm.natAbs=Z.re.natAbs^2+Z.im.natAbs^2 := by
    apply Int.ofNat_injective
    simp [BoxGap.norm_eq]
    positivity
  have p := h.norm
  rw [Divisions.total] at p
  rw [a,e,← p] at l
  exact Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) (Nat.add_left_cancel l)

end
end OMA.A274721.LargeDigit

namespace OMA.A274721.LargeDigit
noncomputable section
open Divisions BoxGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
def Big (k q : ℕ) := 17^(334*k) ≤ q^1000

theorem threshold (h : Big k t) : G^(334*k) ≤ (t:ℝ) := by
  by_contra! p
  have e := pow_lt_pow_left₀ p (by positivity) (by decide : (1000:ℕ) ≠ 0)
  rw [← pow_mul,mul_comm,pow_mul,Gpow] at e
  exact e.not_ge (by unfold Big at h; exact_mod_cast h)

theorem dot_floor (h : State a b r s u v f g) : r ≤ a*u+b*v := by
  have t : 1 ≤ u^2+v^2 := by
    by_cases p : u=0
    · have q : v ≠ 0 := by intro e;have := h.det;simp [p,e] at this
      exact (Nat.one_le_pow _ _ (by omega : 0<v)).trans (Nat.le_add_left _ _)
    · exact (Nat.one_le_pow _ _ (by omega : 0<u)).trans (Nat.le_add_right _ _)
  rw [h.left,h.right]
  nlinarith only [Nat.mul_le_mul_left r t, Nat.zero_le (s*f*u),Nat.zero_le (s*g*v)]

theorem bound (hk : 1000000 ≤ k) (he : Big k (r/s))
    (h : State (high k) (low k) r s u v f g) :
    2*↑(high k*u+low k*v:ℕ)*(s:ℝ) ≤ G^(667*k) := by
  let D := high k*u+low k*v
  have a : r*D ≤ 17^k := h.sum ▸ Nat.le_add_right _ _
  have b : G^(334*k)*(s:ℝ) ≤ r :=
    (mul_le_mul_of_nonneg_right (threshold he) (by positivity)).trans
      (by exact_mod_cast Nat.div_mul_le_self r s)
  have c : (r:ℝ)*D ≤ 17^k := by exact_mod_cast a
  have gp := Gpos
  apply le_of_mul_le_mul_left _ (pow_pos gp (334*k))
  calc
    _ = 2*(G^(334*k)*s)*D := by unfold D;ring
    _ ≤ 2*r*D := by gcongr
    _ ≤ 2*17^k := by rw [mul_assoc];gcongr
    _ ≤ G^k * (G^1000)^k := by rw [Gpow];gcongr;exact (step (by omega)).le
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add];congr 1;omega

theorem aligned (hk : 1000000 ≤ k) (he : Big k (r/s))
    (h : State (high k) (low k) r s u v f g) (l : Locked n x) :
    high k*u+low k*v=s*x := by
  obtain ⟨Z,d,e,a⟩ := vector h
  have sp := h.pos
  have i : Z.im ≠ 0 := by intro z;rw [z,Int.natAbs_zero] at a;omega
  have t : Thin k Z := by
    refine ⟨d,i,?_⟩
    have v : |(Z.im:ℝ)| ≤ |(Z.re:ℝ)| := by
      have q := h.rs.le.trans (dot_floor h)
      rw [← a,← e] at q
      simpa using (show (Z.im.natAbs:ℝ) ≤ Z.re.natAbs by exact_mod_cast q)
    have w : mag Z ≤ 2*|(Z.re:ℝ)| := by
      have z := pow_le_pow_left₀ (abs_nonneg _) v 2
      rw [sq_abs,sq_abs] at z
      nlinarith [cnorm Z,sq_abs (Z.re:ℝ),abs_nonneg (Z.re:ℝ)]
    refine (mul_le_mul_of_nonneg_right w (abs_nonneg _)).trans ?_
    have b := bound hk he h
    rw [← e,← a] at b
    simpa using b
  simpa [a,e] using l.2 k hk Z t

end
end OMA.A274721.LargeDigit

namespace OMA.A274721.LargeDigit
noncomputable section
open Divisions BoxGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem exact_index (h : State (high k) (low k) r s u v f g)
    (t : high k*u+low k*v=s*x) (l : SplitGap.Exact n x) :
    s=17^(k-n) := by
  obtain ⟨i,p,a⟩ := h.remainder t
  obtain ⟨B,_,d,e,o⟩ := h.factor t a p
  rcases Nat.eq_zero_or_pos i with z|z
  · rw [z,Nat.sub_zero] at e
    have w : k ≤ n := by
      by_contra! q
      exact l.2 ((pow_dvd_pow _ q).trans ⟨_,e⟩)
    rwa [Nat.sub_eq_zero_of_le w,← z]
  have y : i < k := by
    have Q := h.sum
    have m := h.rs
    have U := dot_floor h
    have w : 0 < high k*u+low k*v := lt_of_le_of_lt (Nat.zero_le s) (m.trans_le U)
    have b := Nat.le_mul_of_pos_right r w
    by_contra! q
    have eq : 17^k=s := by rw [a,show k=i by omega]
    omega
  have c : r.Coprime (17^i) := a ▸ h.c
  rw [a] at o
  have b := RemainderBand.residual (by omega : 0<k-i) z c d e o
  have j := l.unique b
  rwa [show k-n=i by omega]

theorem digit (hk : 1000000 ≤ k) (he : Big k (r/s))
    (h : State (high k) (low k) r s u v f g) (l : Locked n x) :
    s=17^(k-n) ∧ high k*u+low k*v=s*x := by
  have e := aligned hk he h l
  exact ⟨exact_index h e l.1,e⟩

theorem split_at (h : State a b r s u v f g) (e : t ∈ digits r s) :
    ∃ i j u v f g, State a b i j u v f g ∧ t=i/j ∧ j ≤ s ∧
      (j=s → i=r) := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [digits,dif_neg h.pos.ne',List.mem_cons] at e
    rcases e with e|e
    · exact ⟨_,_,_,_,_,_,h,e,le_rfl,fun _ => rfl⟩
    by_cases p : r%s=0
    · rw [p,digits,dif_pos rfl] at e;simp at e
    have m := Nat.mod_lt r h.pos
    obtain ⟨i,j,u,v,f,g,w,d,l,_⟩ := ih _ m (h.change p) e
    exact ⟨_,_,_,_,_,_,w,d,(l.trans_lt m).le,by omega⟩

end
end OMA.A274721.LargeDigit

namespace OMA.A274721.LargeDigit
noncomputable section
open Divisions BoxGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
def Appears (k q : ℕ) := 1000000 ≤ k ∧ q ∈ row k ∧ Big k q

theorem one (l : Locked n x) (hk : 1000000 ≤ k) (h : State (high k) (low k) r s u v f g)
    (a : i ∈ digits r s) (b : j ∈ digits r s) (e : Big k i) (p : Big k j) : i=j := by
  induction s using Nat.strong_induction_on generalizing r u v f g with
  | h s ih =>
    rw [digits,dif_neg h.pos.ne',List.mem_cons] at a b
    have small (q : ℕ) (t : q ∈ digits s (r%s)) (z : Big k q) : 17^(k-n) < s := by
      have ne : r%s ≠ 0 := by
        intro w
        rw [w,digits,dif_pos rfl] at t
        simp at t
      obtain ⟨r',s',u',v',f',g',h',rfl,w,_⟩ := split_at (h.change ne) t
      rw [← (digit hk z h' l).1]
      exact w.trans_lt (Nat.mod_lt r h.pos)
    rcases a with rfl|a <;> rcases b with rfl|b
    · rfl
    · have := small _ b p
      have := (digit hk e h l).1
      omega
    · have := small _ a e
      have := (digit hk p h l).1
      omega
    · have ne : r%s ≠ 0 := by
        intro w
        rw [w,digits,dif_pos rfl] at a
        simp at a
      exact ih _ (Nat.mod_lt r h.pos) (h.change ne) a b

theorem unique (e : Exception n) (a : Appears k i) (b : Appears k j) : i=j := by
  obtain ⟨x,h,_⟩ := lock e
  exact one h a.1 (Divisions.initial (by have := a.1;omega)) a.2.1 b.2.1 a.2.2 b.2.2

theorem value (l : Locked n x) (a : Appears k i) :
    i*17^(2*(k-n))*x ≤ 17^k := by
  obtain ⟨r,s,u,v,f,g,h,t,_,_⟩ :=
    split_at (Divisions.initial (by have := a.1;omega : 0<k)) a.2.1
  obtain ⟨p,q⟩ := digit a.1 (t ▸ a.2.2) h l
  have b := h.sum
  rw [q] at b
  rw [mul_comm 2,pow_mul,← p,t,sq,← mul_assoc, mul_assoc _ s x]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self r s)).trans
    (b ▸ Nat.le_add_right _ _)

end
end OMA.A274721.LargeDigit

namespace OMA.A274721.LargeDigit
noncomputable section
open Divisions BoxGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem big_of_cost (hk : 1000000 ≤ k)
    (g : 334*k+569*n+1000 ≤ 1000*l) (d : 17^l < (j+2)*5^n) : Big k j := by
  have gp := Gpos
  have t : 3*G^(334*k)*5^n ≤ (17:ℝ)^l := by
    calc
      _ ≤ G^1000*G^(334*k)*(G^569)^n := by
        gcongr
        · rw [Gpow];norm_num
        · exact five
      _ ≤ G^(1000*l) := by
        rw [← pow_mul,← pow_add,← pow_add]
        exact pow_le_pow_right₀ Ggt.le (by omega)
      _ = _ := by rw [pow_mul,Gpow]
  have c : (17:ℝ)^l < ((j:ℝ)+2)*5^n := by exact_mod_cast d
  have q := lt_of_mul_lt_mul_right (t.trans_lt c) (by positivity)
  have h : G^(334*k) ≤ (j:ℝ) := by linarith [step (by omega : 1000 ≤ 334*k)]
  have a := pow_le_pow_left₀ (by positivity) h 1000
  rw [← pow_mul,mul_comm,pow_mul,Gpow] at a
  unfold Big
  exact_mod_cast a

theorem pre (e : Exception n) (t : k ≤ n) (u : 6*n ≤ 7*k) :
    Appears k (endDigit k) := by
  have g := exception_large e
  have p : 0<k := by omega
  have a := (locked e t (by omega)).1
  have d := (locked e t (by omega)).2.2.2.trans (limit_spec e.1).1
  refine ⟨by omega,last_mem (seed p).1,big_of_cost (l:=k) (n:=n) (by omega) (by omega) ?_⟩
  rw [end_eq p]
  have b : 17^k < (17^k/dot k+2)*dot k :=
    (Nat.div_lt_iff_lt_mul (dot_pos p)).mp (by omega)
  exact b.trans_le (Nat.mul_le_mul_left _ (a ▸ d.le : dot k ≤ 5^n))

theorem at_center (e : Exception n) : Appears n (endDigit n) := pre e le_rfl (by omega)

theorem center (e : Exception n) : Locked n (dot n) := by
  obtain ⟨x,l,p⟩ := lock e
  have g := exception_large e
  have v := dot_unique (by omega : 0<n) l.1.1
    ((Nat.mul_le_mul_left _ p.le).trans_lt (Divisions.twice (by omega) (by omega)))
  rwa [v]

end
end OMA.A274721.LargeDigit

namespace OMA.A274721.LargeDigit
noncomputable section
open Divisions BoxGap OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem peak (e : Exception n) (v : Appears k i) :
    i * 17^((k-n)+(n-k)) ≤ endDigit n := by
  have p := exception_large e
  have a := value (center e) v
  rw [end_eq (by omega)]
  apply (Nat.le_div_iff_mul_le (dot_pos (by omega))).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (17:ℕ)^(k-n))
  have h := Nat.mul_le_mul_right (17^(n-k)) a
  rw [← pow_add, show k+(n-k)=n+(k-n) by omega,pow_add] at h
  rw [show 2*(k-n)=k-n+(k-n) by omega,pow_add] at h
  rw [pow_add]
  exact le_trans (by exact le_of_eq (by ring)) h

theorem mirror (e : Exception n) (p : 14*t ≤ n) :
    Appears (n-t) (endDigit (n-t)) ∧
      ∃ j : ℕ, Appears (n+t) j ∧ j ≤ endDigit (n-t) ∧ endDigit (n-t) ≤ j+1 := by
  have g := exception_large e
  have u := (locked e (Nat.sub_le n t) (by omega))
  have a := center e
  have b := u.2.2.2.trans (limit_spec e.1).1
  obtain ⟨r,U,V,F,L,_,_,w,x,y⟩ := after_step (by omega) (by omega : 5*t≤n) b a.1.1 a.1.2
  let j := r/17^t
  have h : 17^t*17^(n-t) = (17:ℕ)^n := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [← h] at x y
  rw [mul_comm _ (17^t),mul_assoc] at x y
  have f : j * dot n ≤ 17^(n-t) := le_of_mul_le_mul_left x (by positivity)
  have q : 17^(n-t) < (j+2)*dot n := lt_of_mul_lt_mul_left y (by positivity)
  have m := big_of_cost (by omega : 1000000 ≤ n+t) (by omega : 334*(n+t)+569*n+1000 ≤ 1000*(n-t))
    (q.trans_le (Nat.mul_le_mul_left _ b.le))
  refine ⟨pre e (Nat.sub_le _ _) (by omega),j,⟨by omega,w,m⟩,?_⟩
  rw [end_eq (by omega),u.1]
  have d := dot_pos (by omega : 0<n)
  exact ⟨(Nat.le_div_iff_mul_le d).mpr f, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul d).mpr q)⟩

end
end OMA.A274721.LargeDigit

namespace OMA.A274721.ThreeDigits
noncomputable section
open Divisions LargeDigit OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
structure Form (n B H W C : ℕ) : Prop where
  small : H < B
  det : B*W = H^2+1
  at17 : 17^n = B*C^2 + 2*H*C + W

theorem Form.pos (e : Form n B H W C) : 0<B := by have := e.small;omega

theorem Form.digit (e : Form n B H W C) : W ≤ H+1 := by
  apply le_of_mul_le_mul_left _ e.pos
  rw [e.det]
  have t := e.small
  nlinarith

theorem Form.last (e : Form n B H W C) : W ≤ B := e.digit.trans e.small

theorem Form.root (e : Form n B H W C) : (C*B+H)^2+1=17^n*B := by
  rw [e.at17]
  linear_combination (norm := ring) -e.det

theorem Form.linear (e : Form n B H W C) : 17^n=C*(C*B+H)+(C*H+W) := by
  rw [e.at17];ring

theorem Form.quot (e : Form n B H W C) (g : 2 ≤ C) :
    17^n/(C*B+H)=C := by
  have h := e.small
  have t := e.digit
  have v : C*H+W<C*B+H := by nlinarith
  have p : 0<C*B+H := by omega
  rw [e.linear,add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt v,zero_add]

theorem Form.middle (e : Form n B H W C) : (C*B+H)%B=H := by
  rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e.small]

theorem Form.top (e : Form n B H W C) : (C*B+H)/B=C := by
  rw [add_comm,Nat.add_mul_div_right _ _ e.pos,Nat.div_eq_of_lt e.small,zero_add]

end
end OMA.A274721.ThreeDigits

namespace OMA.A274721.ThreeDigits
noncomputable section
open Divisions LargeDigit OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem compare (h : 200 ≤ n) : 8192*5^(7*n) ≤ 17^(4*n) := by
  induction n,h using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    rw [mul_add,mul_add 4,pow_add,pow_add 17,← mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

theorem small_mass (p : x < 5^n) (e : x^2+1=17^n*B) : 17^n*B ≤ 5^(2*n) := by
  rw [← e,mul_comm 2,pow_mul]
  exact Nat.pow_lt_pow_left p (by decide)

theorem inverse_bound (g : 200 ≤ n) (p : x < 5^n) (e : x^2+1=17^n*B) :
    8192*B^3*x ≤ 17^n := by
  have q := Nat.pow_le_pow_left (small_mass p e) 3
  apply le_of_mul_le_mul_left _ (by positivity : 0<((17:ℕ)^n)^3)
  calc
    _ = 8192*(17^n*B)^3*x := by ring
    _ ≤ 8192*(5^(2*n))^3*5^n := by gcongr
    _ = 8192*5^(7*n) := by rw [mul_assoc,← pow_mul,← pow_add];congr 2;omega
    _ ≤ 17^(4*n) := compare g
    _ = _ := by rw [mul_comm 4,pow_mul];ring

theorem cubic (g : 200 ≤ n) (p : x < 5^n) (e : x^2+1=17^n*B)
    (p1 : 0 < x) (p2 : 0 < B) : 4096*B^3 ≤ x/B := by
  apply (Nat.le_div_iff_mul_le p2).mpr
  have h := Nat.mul_le_mul_right B (inverse_bound g p e)
  rw [← e] at h
  apply le_of_mul_le_mul_right _ p1
  nlinarith only [h,Nat.one_le_pow 2 x p1]

theorem get_form (e : x^2+1=17^n*B) (p : 0<B) :
    ∃ W, Form n B (x%B) W (x/B) := by
  let C := x/B
  let H := x%B
  have f : x=C*B+H := (Nat.div_add_mod' x B).symm
  have h : B ∣ H^2+1 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right B (C^2*B+2*C*H))).mpr
    rw [show B*(C^2*B+2*C*H)+(H^2+1)=(C*B+H)^2+1 by ring,← f,e]
    exact dvd_mul_left _ _
  obtain ⟨W,u⟩ := h
  refine ⟨W,Nat.mod_lt x p,u.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left p
  change B*17^n=B*(B*C^2+2*H*C+W)
  rw [f] at e
  linear_combination (norm := ring) u-e

end
end OMA.A274721.ThreeDigits

namespace OMA.A274721.ThreeDigits
noncomputable section
open Divisions LargeDigit OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
structure Packed (n B H W C : ℕ) : Prop extends Form n B H W C where
  cubic_le : 4096*B^3 ≤ C
  exact17 : ¬17 ∣ B
  admissible : C*B+H < limit5 n

theorem Packed.wide (e : Packed n B H W C) : 4*B < C := by
  have p := e.pos
  have t := Nat.pow_le_pow_right p (by decide : 1 ≤ 3)
  rw [pow_one] at t
  have := e.cubic_le
  omega

theorem Packed.posC (e : Packed n B H W C) : 2 ≤ C := by
  have := e.wide
  have := e.pos
  omega

theorem Packed.spec (e : Packed n B H W C) (p : 1<n) : Exception n := by
  apply (exception_iff_short p).mpr
  refine ⟨_,e.admissible,⟨_,e.root⟩,?_⟩
  rw [e.root,pow_succ,mul_dvd_mul_iff_left (by positivity : (17:ℕ)^n ≠ 0)]
  exact e.exact17

theorem central (e : Exception n) :
    ∃ H W, Packed n (mass n) H W (endDigit n) ∧ dot n=endDigit n*mass n+H := by
  have h := exception_large e
  have p : 0<n := by omega
  have a := (locked e (le_refl n) (by omega)).2.2
  have t := dot_eq p
  have b : 0 < mass n := by
    by_contra! r
    rw [show mass n=0 by omega,mul_zero] at t
    omega
  obtain ⟨W,w⟩ := get_form t b
  have u := cubic (by omega) (a.2.trans (limit_spec e.1).1) t (dot_pos p) b
  have j : 2 ≤ dot n/mass n := by
    have := Nat.one_le_pow 3 _ b
    omega
  have r := w.quot j
  have m : dot n/mass n*mass n+dot n%mass n=dot n := Nat.div_add_mod' _ _
  rw [m] at r
  rw [end_eq p,r]
  exact ⟨_,W,⟨w,u,a.1,by rw [m];exact a.2⟩,m.symm⟩

end
end OMA.A274721.ThreeDigits

namespace OMA.A274721.ThreeDigits
noncomputable section
open Divisions LargeDigit OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
def digit (n C j : ℕ) := 17^n / C^j % C

theorem read {N : ℕ} (r : N = a*C+b) (p : b<C) :
    N/C=a ∧ N%C=b := by
  have h : 0<C := by omega
  rw [r,add_comm,Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt p,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p]
  exact ⟨rfl,rfl⟩

theorem Packed.digits (e : Packed n B H W C) :
    17^n/C^2=B ∧ digit n C 1=2*H ∧ digit n C 0=W := by
  have p := e.wide
  have t := e.small
  have v := e.last
  have u := read (show 17^n=(B*C+2*H)*C+W by rw [e.at17];ring) (by omega)
  have y := read (show B*C+2*H=B*C+2*H from rfl) (by omega)
  rw [sq,← Nat.div_div_eq_div_mul,digit,digit,pow_one,pow_zero,Nat.div_one,
    u.1,y.1,y.2,u.2]
  exact ⟨rfl,rfl,rfl⟩

def Test (n C : ℕ) :=
  2*(digit n C 1/2)=digit n C 1 ∧
    Packed n (17^n/C^2) (digit n C 1/2) (digit n C 0) C

theorem Packed.test (e : Packed n B H W C) : Test n C := by
  unfold Test
  rw [e.digits.1,e.digits.2.1,e.digits.2.2,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨rfl,e⟩

theorem test_iff (p : 1<n) : Exception n ↔ ∃ C, Test n C := by
  constructor
  · intro h
    obtain ⟨_,_,e,_⟩ := central h
    exact ⟨_,e.test⟩
  · rintro ⟨_,_,w⟩
    exact w.spec p

theorem Packed.sole (e : Packed n B H W C) (p : 1<n) :
    C=endDigit n ∧ B=mass n ∧ C*B+H=dot n := by
  have g := exception_large (e.spec p)
  have t := e.admissible.trans (limit_spec p).1
  have f : dot n=C*B+H := dot_unique (by omega) ⟨B,e.root⟩
    ((Nat.mul_le_mul_left 2 t.le).trans_lt (Divisions.twice (by omega) (by omega)))
  have v := dot_eq (by omega : 0<n)
  rw [f,e.root] at v
  rw [end_eq (by omega),f,e.quot e.posC]
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) v,rfl⟩

end
end OMA.A274721.ThreeDigits

namespace OMA.A274721.ThreeDigits
noncomputable section
open Divisions LargeDigit OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem Packed.cap (e : Packed n B H W C) : (B+2*H+W)^3<C := by
  have l := e.last
  have u := e.small
  have t := Nat.pow_le_pow_left (show B+2*H+W ≤ 4*B by omega) 3
  rw [mul_pow] at t
  have := e.cubic_le
  have := Nat.one_le_pow 3 _ e.pos
  norm_num at t
  omega

theorem two {a b c d e : ℕ}
    (r : 17^m=(((a*C+b)*C+c)*C+d)*C+e) (h : a+b+c+d+e<C) :
    17^m/C^4=a ∧ digit m C 3=b ∧ digit m C 2=c ∧
      digit m C 1=d ∧ digit m C 0=e := by
  have j := read r (by omega)
  have k := read j.1 (by omega)
  have l := read k.1 (by omega)
  have u := read l.1 (by omega)
  simp only [digit,pow_succ,pow_zero,one_mul,Nat.div_one,← Nat.div_div_eq_div_mul]
  exact ⟨u.1,u.2,l.2,k.2,j.2⟩

theorem Packed.square (e : Packed n B H W C) :
    17^(2*n)/C^4=B^2 ∧ digit (2*n) C 3=4*B*H ∧ digit (2*n) C 2=6*H^2+2 ∧
      digit (2*n) C 1=4*W*H ∧ digit (2*n) C 0=W^2 := by
  have t (x : ℕ) : (B*x^2+2*H*x+W)^2 =
      (((B^2*x+4*B*H)*x+(6*H^2+2))*x+4*W*H)*x+W^2 := by
    linear_combination (norm := ring) 2*x^2*e.det
  apply two
  · rw [mul_comm 2 n,pow_mul,e.at17,t]
  have q := (Nat.pow_le_pow_right
    (show 0<B+2*H+W by have := e.pos;omega) (by decide : 2 ≤ 3)).trans_lt e.cap
  have g := t 1
  simp only [one_pow,mul_one] at g
  rwa [g] at q

theorem three {a b c d e f g : ℕ}
    (r : 17^m=(((((a*C+b)*C+c)*C+d)*C+e)*C+f)*C+g)
    (h : a+b+c+d+e+f+g<C) :
    17^m/C^6=a ∧ digit m C 5=b ∧ digit m C 4=c ∧ digit m C 3=d ∧
      digit m C 2=e ∧ digit m C 1=f ∧ digit m C 0=g := by
  have j := read r (by omega)
  have k := read j.1 (by omega)
  have l := read k.1 (by omega)
  have u := read l.1 (by omega)
  have v := read u.1 (by omega)
  have w := read v.1 (by omega)
  simp only [digit,pow_succ,pow_zero,one_mul,Nat.div_one,← Nat.div_div_eq_div_mul]
  exact ⟨w.1,w.2,v.2,u.2,l.2,k.2,j.2⟩

end
end OMA.A274721.ThreeDigits

namespace OMA.A274721.ThreeDigits
noncomputable section
open Divisions LargeDigit OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem Packed.cube (e : Packed n B H W C) :
    17^(3*n)/C^6=B^3 ∧ digit (3*n) C 5=6*B^2*H ∧
      digit (3*n) C 4=(15*H^2+3)*B ∧ digit (3*n) C 3=20*H^3+12*H ∧
      digit (3*n) C 2=(15*H^2+3)*W ∧ digit (3*n) C 1=6*W^2*H ∧
      digit (3*n) C 0=W^3 := by
  have t (x : ℕ) : (B*x^2+2*H*x+W)^3 =
      (((((B^3*x+6*B^2*H)*x+((15*H^2+3)*B))*x+
        (20*H^3+12*H))*x+(15*H^2+3)*W)*x+6*W^2*H)*x+W^3 := by
    linear_combination (norm := ring) (3*B*x^4+12*H*x^3+3*W*x^2)*e.det
  apply three
  · rw [mul_comm 3 n,pow_mul,e.at17,t]
  have q := e.cap
  have g := t 1
  simp only [one_pow,mul_one] at g
  rwa [g] at q

theorem channel (e : Exception n) :
    2*digit (2*n) (endDigit n) 2=3*(digit n (endDigit n) 1)^2+4 ∧
    2*digit (3*n) (endDigit n) 3=
      5*(digit n (endDigit n) 1)^3+12*digit n (endDigit n) 1 := by
  obtain ⟨_,_,w,_⟩ := central e
  rw [w.digits.2.1,w.square.2.2.1,w.cube.2.2.2.1]
  constructor <;> ring

theorem bottom (e : Exception n) :
    digit (2*n) (endDigit n) 0 = (digit n (endDigit n) 0)^2 ∧
    digit (3*n) (endDigit n) 0 = (digit n (endDigit n) 0)^3 := by
  obtain ⟨_,_,w,_⟩ := central e
  rw [w.digits.2.2,w.square.2.2.2.2,w.cube.2.2.2.2.2.2]
  exact ⟨rfl,rfl⟩

end
end OMA.A274721.ThreeDigits

namespace OMA.A274721.Mirror
noncomputable section
open Divisions LargeDigit ThreeDigits OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
structure Track (B x C s r : ℕ) : Prop where
  left : r ≤ C
  right : C < r+s
  residue : r*B ≡ 2*x [MOD s]

theorem Track.eqmod (h : Track B x C s r) (p : s.Coprime B)
    (u : a*B ≡ 2*x [MOD s]) : r ≡ a [MOD s] :=
  Nat.ModEq.cancel_right_of_coprime p (h.residue.trans u.symm)

theorem Track.unique (h : Track B x C s r) (p : s.Coprime B)
    (u : Track B x C s a) : r=a := by
  apply (h.eqmod p u.residue).eq_of_abs_lt
  have := h.left
  have := h.right
  have := u.left
  have := u.right
  rw [abs_lt]
  omega

theorem Track.quot (h : Track B x C s r) :
    C/s = r/s + if C%s < r%s then 1 else 0 := by
  have t := h.left
  have v := h.right
  have p : 0<s := by omega
  have l : r/s ≤ C/s := Nat.div_le_div_right t
  have q : C/s ≤ r/s+1 := by
    have a : C/s ≤ (r+s)/s := Nat.div_le_div_right v.le
    rwa [Nat.add_div_right _ p] at a
  have a := Nat.div_add_mod' r s
  have b := Nat.div_add_mod' C s
  have w := Nat.mod_lt r p
  have z := Nat.mod_lt C p
  rcases eq_or_lt_of_le l with j|j
  · rw [j] at a
    rw [j,if_neg (by omega),add_zero]
  · have k : C/s=r/s+1 := by omega
    rw [k,add_mul,one_mul] at b
    rw [if_pos (by omega),k]

theorem Track.step (h : Track B x C s r) (p : s.Coprime B)
    (u : Track B x C (17*s) a) :
    ∃ d : ℕ, d<17 ∧ r=a+d*s := by
  have v := h.eqmod p (u.residue.of_dvd (dvd_mul_left s 17))
  have q := h.right
  have t := u.left
  have y := h.left
  have z := u.right
  have l : a ≤ r := by
    by_contra! g
    have f := (Nat.modEq_iff_dvd' g.le).mp v
    have := Nat.le_of_dvd (by omega) f
    omega
  obtain ⟨d,e⟩ := (Nat.modEq_iff_dvd' l).mp v.symm
  have j : r=a+d*s := by rw [mul_comm d,← e];omega
  refine ⟨d,?_,j⟩
  by_contra! g
  have := Nat.mul_le_mul_right s g
  omega

end
end OMA.A274721.Mirror

namespace OMA.A274721.Mirror
noncomputable section
open Divisions LargeDigit ThreeDigits OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem start (w : State (high (n+t)) (low (n+t)) r (17^t) u v f g)
    (p : high (n+t)*u+low (n+t)*v=17^t*x)
    (z : high (n+t)*f+low (n+t)*g < high (n+t)*u+low (n+t)*v)
    (o : x^2+1=17^n*B) (ht : t ≤ n) :
    Track B x (17^n/x) (17^t) r := by
  have h : 17^n=r*x+(high (n+t)*f+low (n+t)*g) := by
    apply Nat.eq_of_mul_eq_mul_left w.pos
    rw [show 17^t*17^n=(17:ℕ)^(n+t) by rw [pow_add,mul_comm],w.sum,p]
    ring
  rw [p] at z
  have xp : 0<x := by
    by_contra! y
    rw [show x=0 by omega,mul_zero] at z
    omega
  obtain ⟨b,_,y,e,a⟩ := w.factor p rfl (by omega : t ≤ n+t)
  rw [Nat.add_sub_cancel] at e a
  rw [o] at e
  have j := Nat.eq_of_mul_eq_mul_left (by positivity : 0<17^n) e
  subst b
  constructor
  · exact (Nat.le_div_iff_mul_le xp).mpr (by omega)
  · rw [Nat.div_lt_iff_lt_mul xp,add_mul];omega
  have d : 17^t ∣ x+(u*f+v*g) := by
    apply w.c.symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_right (17^t) (f^2+g^2))).mpr
    rw [← a]
    exact pow_dvd_pow _ ht
  rw [show 2*x=r*B+(x+(u*f+v*g)) by omega]
  exact Nat.ModEq.symm (by simpa using (Nat.modEq_zero_iff_dvd.mpr d).add_left (r*B))

theorem same_root (e : Exception n) : dot n = OMA.S_oeis_a274721.a n := by
  have g := exception_large e
  obtain ⟨_,p,r,_⟩ := exception17 e
  exact dot_unique (by omega) r
    ((Nat.mul_le_mul_left 2 p.le).trans_lt (Divisions.twice (by omega) (by omega)))

theorem crossing (e : Exception n) (p : 7*t ≤ 3*n) :
    ∃ r, Track (mass n) (dot n) (endDigit n) (17^t) r ∧
      r/17^t ∈ row (n+t) ∧ r.Coprime (17^t) := by
  have g := exception_large e
  have b := RemainderBand.small e p
  rw [← same_root e] at b
  obtain ⟨r,s,u,v,f,g',w,l,hr,hs,d⟩ := through (by omega : t<n)
  have x := (center e).1
  obtain ⟨m,j⟩ := w.at_wide (by omega) hr hs x.1 x.2 b
  subst s
  rw [end_eq (by omega)]
  exact ⟨r,start w m l (dot_eq (by omega)) (by omega),d,w.c⟩

theorem earlier (e : Exception n) (p : 7*t ≤ 3*n) :
    endDigit (n-t) = endDigit n / 17^t := by
  have g := exception_large e
  have b := RemainderBand.small e p
  rw [← same_root e] at b
  have i : 17^n=17^t*17^(n-t) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [i,mul_comm 4,mul_assoc] at b
  have a := lt_of_mul_lt_mul_left b (Nat.zero_le _)
  have h := dot_unique (by omega : 0<n-t) ((pow_dvd_pow _ (Nat.sub_le n t)).trans
    (dot_div (by omega))) (by omega)
  rw [end_eq (by omega),end_eq (by omega),h, Nat.div_div_eq_div_mul,
    mul_comm (dot n),← Nat.div_div_eq_div_mul,i,Nat.mul_div_cancel_left _ (by positivity)]

end
end OMA.A274721.Mirror

namespace OMA.A274721.Mirror
noncomputable section
open Divisions LargeDigit ThreeDigits OMA.S_oeis_a274721
variable {n m k l d s t i j r h a b w x y u v f g D F C B H W P : ℕ} {z : ℤ} {X Y Z V c : GaussianInt}
theorem cop (e : Exception n) (t : ℕ) : (17^t).Coprime (mass n) := by
  have a := (locked e (le_refl n) (by omega)).2.2.1
  exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).mpr a).pow_left _

theorem later {z' : ℕ} (e : Exception n) (p : 7*t ≤ 3*n)
    (y : z'*(mass n) ≡ 2*dot n [MOD 17^t]) :
    ∃ q ∈ row (n+t), endDigit (n-t)=q+
      if endDigit n%17^t < z'%17^t then 1 else 0 := by
  obtain ⟨r,w,h,_⟩ := crossing e p
  refine ⟨_,h,?_⟩
  have u := w.eqmod (cop e t) y
  rw [earlier e p,w.quot,show r%17^t=z'%17^t from u]

theorem pair (e : Exception n) (p : 7*(t+1) ≤ 3*n) :
    ∃ r j d, Track (mass n) (dot n) (endDigit n) (17^t) r ∧
      Track (mass n) (dot n) (endDigit n) (17^(t+1)) j ∧
      r/17^t ∈ row (n+t) ∧ j/17^(t+1) ∈ row (n+(t+1)) ∧ d<17 ∧ r=j+d*17^t := by
  obtain ⟨r,w,h,_⟩ := crossing e (by omega : 7*t ≤ 3*n)
  obtain ⟨j,l,u,_⟩ := crossing e p
  obtain ⟨d,f,g⟩ := w.step (cop e t) (by rwa [← pow_succ'] : Track _ _ _ (17*17^t) j)
  exact ⟨r,j,d,w,l,h,u,f,g⟩

theorem all (e : Exception n) (p : 7*t ≤ 3*n) :
    ∃ r, Track (mass n) (dot n) (endDigit n) (17^t) r ∧
      ∀ j ≤ t, ∃ q ∈ row (n+j), endDigit (n-j)=q+
        if endDigit n%17^j < r%17^j then 1 else 0 := by
  obtain ⟨r,w,_⟩ := crossing e p
  exact ⟨r,w,fun j h => later e (by omega) (w.residue.of_dvd (pow_dvd_pow _ h))⟩

end
end OMA.A274721.Mirror

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def coeff (h : ℕ) (b : ℕ → GaussianInt) (j : ℕ) : GaussianInt :=
  (star J)^(h-j)*b j

def atom (k h : ℕ) (b : ℕ → GaussianInt) (j : ℕ) : GaussianInt :=
  b j * I^j * J^(k-j) * (star J)^(j-h)

def raw (k h : ℕ) (b : ℕ → GaussianInt) : GaussianInt :=
  ∑ j ∈ range (k+1), coeff h b j * Trinomial.basis k j

def wave (k h : ℕ) (b : ℕ → GaussianInt) : GaussianInt :=
  ∑ j ∈ range (k+1), atom k h b j

theorem part (p : j ≤ k) :
    Trinomial.basis k j=(star J)^k*I^j*J^(k-j)*(star J)^j := by
  unfold Trinomial.basis Trinomial.point
  rw [← Trinomial.multiply,← PowerPair.power_norm,star_pow,Trinomial.L,mul_pow,mul_pow]
  have a : (star J)^k=(star J)^(k-j)*(star J)^j := by
    rw [← pow_add,Nat.sub_add_cancel p]
  rw [a]
  ring

theorem separate (p : j ≤ k) (b : ℕ → GaussianInt) (h : ℕ) :
    coeff h b j * Trinomial.basis k j=(star J)^(k+h)*atom k h b j := by
  unfold coeff atom
  rw [part p]
  have t : (star J)^(h-j)*(star J)^k*(star J)^j =
      (star J)^(k+h)*(star J)^(j-h) := by
    simp only [← pow_add]
    congr 1
    omega
  linear_combination (b j*I^j*J^(k-j))*t

theorem factor (k h : ℕ) (b : ℕ → GaussianInt) :
    raw k h b=(star J)^(k+h)*wave k h b := by
  unfold raw wave
  rw [mul_sum]
  exact sum_congr rfl fun _ j => separate (Nat.le_of_lt_succ (mem_range.mp j)) b h

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def Small (k h : ℕ) (b : ℕ → GaussianInt) := Trinomial.Small (k+h) (raw k h b)

theorem linear (p : Short (k+h) c) (q : 1<k+h) (s : Small k h b) :
    Trinomial.linear (J^(k+h)*c).re (raw k h b) = 0 := by
  refine Trinomial.linear_zero p q ?_ s
  rw [← Trinomial.product_re p.1,factor]
  have m : (star J)^(k+h)*J^(k+h) = 17^(k+h) := by
    rw [mul_comm,← star_pow,PowerPair.power_norm]
  rw [mul_mul_mul_comm,m,show (17:GaussianInt)^(k+h)=((17^(k+h):ℤ):GaussianInt)
    by norm_cast]
  rw [show ∀ (x : ℤ) (V : GaussianInt), ((x:GaussianInt)*V).re=x*V.re by intros;simp]
  exact dvd_mul_right _ _

theorem multiply (e : Z.im = -1) (q : Trinomial.linear Z.re X = 0) :
    X=star Z * (-I) * (X.re:GaussianInt) := by
  unfold Trinomial.linear at q
  apply Zsqrtd.ext <;> simp [I,e]
  linarith

theorem forced (p : Short (k+h) c) (q : 1<k+h) (s : Small k h b) :
    wave k h b=star c * (-I) * ((raw k h b).re:GaussianInt) := by
  have g := multiply p.1 (linear p q s)
  rw [star_mul,star_pow] at g
  apply mul_left_cancel₀ (pow_ne_zero (k+h) (by decide : star J ≠ 0))
  rw [← factor]
  exact g.trans (by ring)

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def project (z : ZMod 17) (p : z^2= -1) : GaussianInt →+* ZMod 17 where
  toFun X := (X.re:ZMod 17)+z*X.im
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros;simp;ring
  map_mul' := by
    intro A B
    simp
    linear_combination - (A.im:ZMod 17)*B.im*p

def down : GaussianInt →+* ZMod 17 := project (-4) (by decide +kernel)
def up : GaussianInt →+* ZMod 17 := project 4 (by decide +kernel)

theorem downJ : down J=0 := by decide +kernel
theorem upJ : up J=8 := by decide +kernel
theorem downI : down I= -4 := by decide +kernel
theorem upI : up I=4 := by decide +kernel
theorem down_star (X : GaussianInt) : down (star X)=up X := by
  simp [down,up,project]
theorem up_star (X : GaussianInt) : up (star X)=down X := by
  simpa using (down_star (star X)).symm

theorem product (X : GaussianInt) :
    up X * down X=(X.norm:ZMod 17) := by
  simp [down,up,project,Zsqrtd.norm]
  have p : (4:ZMod 17)^2= -1 := by decide +kernel
  linear_combination - (X.im:ZMod 17)^2*p

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem top (k h : ℕ) (b : ℕ → GaussianInt) :
    down (wave k h b) = down (b k) * (-4)^k * 8^(k-h) := by
  rw [wave,map_sum,sum_range_succ]
  have a : ∑ j ∈ range k, down (atom k h b j)=0 := by
    apply sum_eq_zero
    intro j t
    have p := mem_range.mp t
    simp [atom,map_mul,map_pow,downJ,zero_pow (show k-j ≠ 0 by omega)]
  rw [a,zero_add]
  simp [atom,downI,down_star,upJ]

def lowTerms (h : ℕ) (b : ℕ → GaussianInt) : ZMod 17 :=
  ∑ j ∈ range (h+1), up (b j)*9^j

theorem bottom (t : h ≤ k) (b : ℕ → GaussianInt) :
    up (wave k h b)=8^k*lowTerms h b := by
  rw [wave,map_sum,lowTerms,mul_sum]
  symm
  calc
    _ = ∑ j ∈ range (h+1), up (atom k h b j) := by
      apply sum_congr rfl
      intro j e
      have p := mem_range.mp e
      have s : j ≤ h := by omega
      simp only [atom,map_mul,map_pow,upI,upJ,Nat.sub_eq_zero_of_le s,pow_zero,mul_one]
      have l : (8:ZMod 17)^k=8^(k-j)*8^j := by
        rw [← pow_add,Nat.sub_add_cancel (by omega)]
      have g : (4:ZMod 17) = 8*9 := by decide +kernel
      rw [l,g,mul_pow]
      ring
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro j _ u
      have p : h<j := by simp at u;omega
      simp [atom,map_mul,map_pow,up_star,downJ,zero_pow (show j-h ≠ 0 by omega)]

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
theorem units (p : Short n c) : up c ≠ 0 ∧ down c ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [product]
  intro t
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t
  exact p.2.1 (by simpa using Int.natAbs_dvd_natAbs.mpr e)

theorem local_test (e : Exception (k+h)) (s : Small k h b) :
    down (wave k h b)=0 ↔ up (wave k h b)=0 := by
  obtain ⟨c,t⟩ := (criterion e.1).mp e
  have v := units t
  rw [forced t e.1 s]
  simp only [map_mul,map_neg,map_intCast,down_star,up_star,downI,upI,neg_neg]
  simp only [mul_eq_zero,v.1,v.2,show (4:ZMod 17) ≠ 0 by decide +kernel,false_or,neg_eq_zero]

theorem relation (e : Exception (k+h)) (s : Small k h b) (f : Small k h u) :
    down (wave k h b)*up (wave k h u)=down (wave k h u)*up (wave k h b) := by
  obtain ⟨c,t⟩ := (criterion e.1).mp e
  rw [forced t e.1 s,forced t e.1 f]
  simp only [map_mul,map_intCast]
  ring

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem endpoints (e : Exception (k+h)) (p : h ≤ k) (s : Small k h b) :
    down (b k)=0 ↔ lowTerms h b=0 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have f := local_test e s
  rw [top,bottom p] at f
  have a : (-4:ZMod 17)^k ≠ 0 := pow_ne_zero _ (by decide +kernel)
  have c (j : ℕ) : (8:ZMod 17)^j ≠ 0 := pow_ne_zero _ (by decide +kernel)
  simpa only [mul_eq_zero,a,c,or_false,false_or] using f

theorem proportional (e : Exception (k+h)) (p : h ≤ k) (s : Small k h b) (t : Small k h u) :
    down (b k)*lowTerms h u=down (u k)*lowTerms h b := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have f := relation e s t
  rw [top,top,bottom p,bottom p] at f
  have a : (-4:ZMod 17)^k ≠ 0 := pow_ne_zero _ (by decide +kernel)
  have c (j : ℕ) : (8:ZMod 17)^j ≠ 0 := pow_ne_zero _ (by decide +kernel)
  apply mul_right_cancel₀ (mul_ne_zero a (mul_ne_zero (c (k-h)) (c k)))
  linear_combination f

def twist (b : ℕ → GaussianInt) (w : ℕ → ℤ) (j : ℕ) := (w j : GaussianInt)*b j

theorem moments (e : Exception (k+h)) (p : h ≤ k) (s : Small k h b) (a : down (b k) ≠ 0)
    {w : ℕ → ℤ} (t : Small k h (twist b w)) :
    ∑ j ∈ range (h+1), ((w j:ZMod 17)-w k)*up (b j)*9^j=0 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have f := proportional e p s t
  have q : lowTerms h (twist b w)=(w k:ZMod 17)*lowTerms h b := by
    apply mul_left_cancel₀ a
    rw [f,twist,map_mul,map_intCast]
    ring
  unfold lowTerms at q
  rw [mul_sum] at q
  simp only [twist,map_mul,map_intCast,mul_assoc] at q
  simp only [sub_mul,mul_assoc,sum_sub_distrib,q,sub_self]

theorem test (p : h ≤ k) (s : Small k h b)
    (z : ¬ (down (b k)=0 ↔ lowTerms h b=0)) :
    1<k+h → OMA.S_oeis_a274721.a (k+h) = A034939 (k+h) ∨ OMA.S_oeis_a274721.a (k+h) = 5^(k+h)-A034939 (k+h) := by
  intro t
  by_contra u
  exact z (endpoints ⟨t,u⟩ p s)

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
open Trinomial (basis point)
def eval (k : ℕ) (u : ℕ → GaussianInt) : GaussianInt :=
  ∑ j ∈ range (k+1), u j * basis k j

def weight (X : GaussianInt) := |X.re|+|X.im|

def mass (k : ℕ) (u : ℕ → GaussianInt) : ℤ :=
  ∑ j ∈ range (k+1), weight (u j)

theorem part_norm (p : j ≤ k) : (basis k j).norm = ((17:ℤ)^k)^2 := by
  unfold basis
  rw [Zsqrtd.norm_mul,Seventh.pow_norm,Seventh.pow_norm,
    show (17:GaussianInt).norm=(17:ℤ)^2 by decide,show point.norm=(17:ℤ)^2 by decide,
    ← pow_add,Nat.sub_add_cancel p,← pow_mul,mul_comm,pow_mul]

theorem part_bound (p : j ≤ k) :
    |(X * basis k j).im| ≤ (17:ℤ)^k * weight X := by
  have g : 0 ≤ (17:ℤ)^k * weight X := by unfold weight; positivity
  have u : X.norm ≤ (weight X)^2 := by
    unfold weight
    rw [BoxGap.norm_eq,add_sq,sq_abs,sq_abs]
    have a : 0 ≤ 2*|X.re| * |X.im| := by positivity
    omega
  have t := congrArg id (BoxGap.norm_eq (X*basis k j))
  simp only [id_eq,Zsqrtd.norm_mul,part_norm p] at t
  have m : |(X * basis k j).im|^2 ≤ ((17:ℤ)^k * weight X)^2 := by
    rw [sq_abs,mul_pow]
    nlinarith only [t,sq_nonneg (X*basis k j).re,
      mul_le_mul_of_nonneg_right u (sq_nonneg ((17:ℤ)^k))]
  nlinarith

theorem sum_im (s : Finset ℕ) (f : ℕ → GaussianInt) :
    (∑ i ∈ s, f i).im=∑ i ∈ s, (f i).im := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s p ih => rw [sum_insert p,sum_insert p,Zsqrtd.im_add,ih]

theorem estimate (k : ℕ) (u : ℕ → GaussianInt) :
    |(eval k u).im| ≤ (17:ℤ)^k*mass k u := by
  rw [eval,sum_im,mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i t => part_bound (Nat.le_of_lt_succ (mem_range.mp t))

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
open Trinomial (basis point)

theorem backwards (p : j+1 ≤ k) :
    basis (k+1) (j+1) - basis (k+1) (j+2) - basis (k+1) j = basis k (j+1) := by
  unfold basis
  rw [Balanced.rec_point]
  have a : k+1-(j+2)=k-(j+1) := by omega
  have b : k+1-(j+1)=k-(j+1)+1 := by omega
  have c : k+1-j=k-(j+1)+2 := by omega
  rw [a,b,c,pow_succ (17:GaussianInt) (k-(j+1)),pow_add 17 _ 2]
  ring

theorem constant (X : GaussianInt) (k : ℕ) :
    (X*basis (k+1) 0-X*basis (k+1) 1-star X*basis (k+1) 1).re=(X*basis k 0).re := by
  have t : (X*17-X*point-star X*point).re=X.re := by
    simp [point]
    ring
  have v : X*basis (k+1) 0-X*basis (k+1) 1-star X*basis (k+1) 1 =
      (X*17-X*point-star X*point)*17^k := by
    simp [basis,pow_succ]
    ring
  rw [v,basis,pow_zero,mul_one,Nat.sub_zero,
    show (17:GaussianInt)^k=((17^k:ℤ):GaussianInt) by norm_cast]
  have z (Y : GaussianInt) (w : ℤ) : (Y*(w:GaussianInt)).re=Y.re*w := by simp
  rw [z,z,t]

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
open Trinomial (basis point)
def single (j : ℕ) (X : GaussianInt) (r : ℕ) := if j=r then X else 0

def packet (j : ℕ) (X : GaussianInt) :=
  single j X - single (j+1) X -
    if j=0 then single 1 (star X) else single (j-1) X

def advance (k : ℕ) (u : ℕ → GaussianInt) : ℕ → GaussianInt :=
  ∑ j ∈ range (k+1), packet j (u j)

theorem eval_single (X : GaussianInt) (p : j ≤ k) :
    eval k (single j X)=X*basis k j := by
  simp [eval,single,ite_mul,Finset.mem_range,p]

theorem eval_sub (k : ℕ) (u v : ℕ → GaussianInt) :
    eval k (u-v)=eval k u-eval k v := by
  simp [eval,sub_mul,sum_sub_distrib]

theorem eval_sum (k : ℕ) (f : ℕ → ℕ → GaussianInt) (s : Finset ℕ) :
    eval k (∑ j ∈ s, f j)=∑ j ∈ s, eval k (f j) := by
  simp only [eval,Finset.sum_apply,sum_mul]
  exact sum_comm

theorem sum_re (s : Finset ℕ) (f : ℕ → GaussianInt) :
    (∑ i ∈ s, f i).re=∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s p ih => rw [sum_insert p,sum_insert p,Zsqrtd.re_add,ih]

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
open Trinomial (basis point)
theorem packet_re (X : GaussianInt) (p : j ≤ k) :
    (eval (k+1) (packet j X)).re=(X*basis k j).re := by
  rw [packet,eval_sub,eval_sub,eval_single X (by omega),eval_single X (by omega)]
  cases j with
  | zero =>
    rw [if_pos rfl,eval_single _ (by omega)]
    exact constant X k
  | succ j =>
    rw [if_neg (by omega),Nat.succ_sub_one,eval_single _ (by omega),
      ← mul_sub,← mul_sub,backwards p]

theorem advance_re (k : ℕ) (u : ℕ → GaussianInt) :
    (eval (k+1) (advance k u)).re=(eval k u).re := by
  rw [advance,eval_sum,sum_re,eval,sum_re]
  exact sum_congr rfl fun j p => packet_re _ (by simpa using mem_range.mp p)

def iterate (d : ℕ) (u : ℕ → GaussianInt) : ℕ → ℕ → GaussianInt
  | 0 => u
  | m+1 => advance (d+m) (iterate d u m)

theorem iterate_re (d : ℕ) (u : ℕ → GaussianInt) (m : ℕ) :
    (eval (d+m) (iterate d u m)).re=(eval d u).re := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate,← add_assoc,advance_re,ih]

def Fits (d m h : ℕ) (u b : ℕ → GaussianInt) :=
  (∀ j ≤ d+m, iterate d u m j = coeff h b j) ∧
  (5:ℤ)^(d+m+h)*|(eval d u).re| + 17^(d+m)*mass (d+m) (iterate d u m) < 17^(d+m+h)

theorem Fits.small (f : Fits d m h u b) : Small (d+m) h b := by
  have a : raw (d+m) h b=eval (d+m) (iterate d u m) := by
    unfold raw eval
    exact sum_congr rfl fun j p => by rw [f.1 j (by simpa using mem_range.mp p)]
  unfold Small Trinomial.Small
  rw [a,iterate_re]
  exact lt_of_le_of_lt (add_le_add le_rfl (estimate _ _)) f.2

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem divide (f : X=(star J)^n * Y) (s : (J^n*c).im= -1)
    (t : |(J^n*c).re| * |X.re| + |X.im| < 17^n) :
    Y=star c * (-I) * (X.re:GaussianInt) := by
  have d : (17:ℤ)^n ∣ Trinomial.linear (J^n*c).re X := by
    rw [← Trinomial.product_re s,f,mul_mul_mul_comm,mul_comm ((star J)^n),← star_pow,
      PowerPair.power_norm,show (17:GaussianInt)^n=((17^n:ℤ):GaussianInt) by norm_cast,
      show ∀ (x : ℤ) (V : GaussianInt), ((x:GaussianInt)*V).re=x*V.re by intros;simp]
    exact dvd_mul_right _ _
  have p : Trinomial.linear (J^n*c).re X=0 := by
    by_contra bad
    have v : (17:ℤ)^n ≤ |Trinomial.linear (J^n*c).re X| := Int.le_of_dvd (abs_pos.mpr bad) (by
      rcases le_total 0 (Trinomial.linear (J^n*c).re X) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg])
    have w := abs_add_le ((J^n*c).re*X.re) X.im
    rw [abs_mul] at w
    exact t.not_ge (v.trans w)
  have w := multiply s p
  apply mul_left_cancel₀ (pow_ne_zero n (by decide : star J ≠ 0))
  rw [← f]
  rw [star_mul,star_pow] at w
  exact w.trans (by ring)

theorem size (p : 1 < m) (s : Short m c)
    (t : (5:ℤ)^m * |X.re| + |X.im| < 17^n) :
    |(J^m*c).re| * |X.re| + |X.im| < 17^n := by
  have x := (Trinomial.real_bound s).le.trans
    (by exact_mod_cast (limit_spec p).1.le : (limit5 m:ℤ) ≤ (5:ℤ)^m)
  exact (add_le_add (mul_le_mul_of_nonneg_right x (abs_nonneg _)) le_rfl).trans_lt t

theorem later (p : h ≤ k) (r : k+h < m)
    (t : (5:ℤ)^m * |(raw k h b).re| + |(raw k h b).im| < 17^(k+h))
    (a : lowTerms h b ≠ 0) : ¬ Exception m := by
  intro e
  obtain ⟨c,s⟩ := (criterion e.1).mp e
  let y := J^(m-(k+h))*c
  have g : J^(k+h)*y=J^m*c := by
    unfold y
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le r.le]
  have v := divide (factor k h b)
    (show (J^(k+h)*y).im= -1 by rw [g];exact s.1) (by rw [g];exact size e.1 s t)
  have z : up (wave k h b)=0 := by
    rw [v,map_mul,map_mul,up_star]
    simp [y,downJ,zero_pow (show m-(k+h) ≠ 0 by omega)]
  rw [bottom p] at z
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact mul_ne_zero (pow_ne_zero _ (by decide +kernel : (8:ZMod 17) ≠ 0)) a z

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem earlier (r : m < k+h)
    (t : Trinomial.Small m (raw k h b))
    (a : down (b k) ≠ 0) : ¬ Exception m := by
  intro e
  obtain ⟨c,s⟩ := (criterion e.1).mp e
  let Y := (star J)^(k+h-m)*wave k h b
  have f : raw k h b=(star J)^m*Y := by
    unfold Y
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le r.le,factor]
  have v := divide f s.1 (size e.1 s t)
  have g : up Y=0 := by
    unfold Y
    simp [up_star,downJ,zero_pow (show k+h-m ≠ 0 by omega)]
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have d := units s
  have z : down Y=0 := by
    rw [v,map_mul,map_mul,up_star] at g
    have i : up (-I) ≠ 0 := by decide +kernel
    have t' := (mul_eq_zero.mp g).resolve_left (mul_ne_zero d.2 i)
    rw [map_intCast] at t'
    rw [v,map_mul,map_intCast,t',mul_zero]
  unfold Y at z
  rw [map_mul,map_pow,down_star,upJ,top] at z
  have q (i : ℕ) : (8:ZMod 17)^i ≠ 0 := pow_ne_zero _ (by decide +kernel)
  exact mul_ne_zero (q _) (mul_ne_zero
    (mul_ne_zero a (pow_ne_zero _ (by decide +kernel : (-4:ZMod 17) ≠ 0))) (q _)) z

theorem from_top (w : ∀ n : ℕ, 105000000 < n →
    ∃ (k h : ℕ) (b : ℕ → GaussianInt), n < k+h ∧ Trinomial.Small n (raw k h b) ∧
      down (b k) ≠ 0) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
      OMA.S_oeis_a274721.a n = 5^n-A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨_,_,_,r,t,f⟩ := w n (exception_large e)
  exact earlier r t f e

end
end OMA.A274721.GaussWave

namespace OMA.A274721.GaussWave
noncomputable section
open Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def sample : ℕ → GaussianInt
  | 1 => ⟨-31,-20⟩
  | 2 => ⟨-223,-126⟩
  | 3 => ⟨1136,143⟩
  | 4 => ⟨-9832,878⟩
  | 5 => ⟨6985,-400⟩
  | 6 => ⟨-7339,-24⟩
  | 7 => ⟨4596,-97⟩
  | 8 => ⟨-5950,846⟩
  | 9 => ⟨5598,-1395⟩
  | 10 => ⟨-5665,1425⟩
  | 11 => ⟨3705,-959⟩
  | 12 => ⟨-2059,465⟩
  | 13 => ⟨668,-143⟩
  | 14 => ⟨-164,27⟩
  | _ => 0

set_option maxHeartbeats 3000000 in
theorem sample_check :
    OMA.S_oeis_a274721.a 18 = A034939 18 ∨
    OMA.S_oeis_a274721.a 18 = 5^18 - A034939 18 := by
  apply test (k:=14) (h:=4) (b:=sample) (by decide) _ _ (by decide)
  · unfold Small Trinomial.Small
    decide +kernel
  · decide +kernel

end
end OMA.A274721.GaussWave

namespace OMA.A274721.WaveOrder
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem cop : IsCoprime J (star J) := ⟨⟨2,-1⟩,-2,by decide⟩

theorem copI : IsCoprime J I := ⟨0,-I,by decide⟩

theorem cop2 : IsCoprime J 2 := ⟨-I,I*2,by decide⟩

theorem cofactor (s : Short n c) : IsCoprime (star J) (star c) := by
  have p : Nat.Coprime 17 c.norm.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 17)).mpr s.2.1
  have a : IsCoprime (17:ℤ) c.norm := by
    exact Int.isCoprime_iff_nat_coprime.mpr p
  obtain ⟨x,y,v⟩ := a
  refine ⟨(x:GaussianInt)*J,(y:GaussianInt)*c,?_⟩
  have t : c*star c=(c.norm:GaussianInt) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.norm]
    ring
  rw [mul_assoc,mul_assoc (y:GaussianInt),t,show J*star J=17 by decide]
  exact_mod_cast v

theorem order (l : (star J)^s * Y=star c * (-I) * (x:GaussianInt))
    (t : Short n c) : J^s ∣ Y := by
  have g : IsCoprime (star J) (-I) := ⟨0,I,by decide⟩
  have p : (star J)^s ∣ (x:GaussianInt) := by
    apply ((cofactor t).mul_right g).pow_left.dvd_of_dvd_mul_left
    exact ⟨_,l.symm⟩
  have y := map_dvd (starRingEnd GaussianInt) p
  simp only [map_pow,map_intCast,starRingEnd_apply,star_star] at y
  apply (cop.pow (m:=s) (n:=s)).dvd_of_dvd_mul_left
  rw [l]
  exact dvd_mul_of_dvd_right y _

end
end OMA.A274721.WaveOrder

namespace OMA.A274721.WaveOrder
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem necessary (e : Exception n) (p : n+s ≤ k+h)
    (g : Trinomial.Small n (raw k h b)) : J^s ∣ wave k h b := by
  obtain ⟨c,t⟩ := (criterion e.1).mp e
  let Y := (star J)^(k+h-n)*wave k h b
  have f : raw k h b=(star J)^n*Y := by
    unfold Y
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),factor]
  have v := divide f t.1 (GaussWave.size e.1 t g)
  exact (pow_dvd_pow J (by omega : s ≤ k+h-n)).trans (order v t)

def front (k r : ℕ) (j : ℕ) : ℤ := (k-j).choose r
def back (k r : ℕ) (j : ℕ) : ℤ := (k+j).choose r

theorem weighted (w : ℕ → ℤ) :
    wave k h (twist b w)=
      ∑ j ∈ range (k+1), (w j:GaussianInt)*atom k h b j := by
  unfold wave
  apply sum_congr rfl
  intro j _
  unfold twist atom
  ring

theorem isolate (p : r ≤ k) (b : ℕ → GaussianInt) (h : ℕ) :
    wave k h (twist b (front k r)) =
      (∑ j ∈ range (k-r), (front k r j:GaussianInt)*atom k h b j) +
      atom k h b (k-r) := by
  rw [weighted]
  have e : ∑ j ∈ range (k+1), (front k r j:GaussianInt)*atom k h b j =
      ∑ j ∈ range (k-r+1), (front k r j:GaussianInt)*atom k h b j := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i a v
    simp only [mem_range] at a v
    simp [front,Nat.choose_eq_zero_of_lt (by omega : k-i<r)]
  rw [e,sum_range_succ]
  simp [front,Nat.sub_sub_self p]

theorem atom_high (p : r ≤ k) (u : r ≤ s) (e : J^s ∣ atom k h b (k-r)) :
    J^(s-r) ∣ b (k-r) := by
  have z : J^(s-r) ∣ b (k-r)*I^(k-r)*(star J)^(k-r-h) := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero r (by decide : J ≠ 0))).mp
    rw [← pow_add,Nat.add_sub_of_le u]
    rw [atom,Nat.sub_sub_self p] at e
    convert e using 1
    ring
  have t := (cop.pow (m:=s-r) (n:=k-r-h)).dvd_of_dvd_mul_right z
  exact (copI.pow (m:=s-r) (n:=k-r)).dvd_of_dvd_mul_right t

end
end OMA.A274721.WaveOrder

namespace OMA.A274721.WaveOrder
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem all_atoms (p : ∀ r < s, r ≤ k → J^s ∣ wave k h (twist b (front k r)))
    (j : ℕ) (g : j ≤ k) : J^s ∣ atom k h b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases v : s ≤ k-j
    · unfold atom
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ v) _) _
    have u := p (k-j) (by omega) (by omega)
    rw [isolate (Nat.sub_le k j),Nat.sub_sub_self g] at u
    refine (dvd_add_right ?_).mp u
    apply Finset.dvd_sum
    intro i t
    have a := mem_range.mp t
    exact dvd_mul_of_dvd_right (ih i a (by omega)) _

def evenWeight (b : ℕ → GaussianInt) (k r : ℕ) (j : ℕ) :=
  ((front k r j:GaussianInt)+back k r j)*b j

def oddWeight (b : ℕ → GaussianInt) (k r : ℕ) (j : ℕ) :=
  I*((front k r j:GaussianInt)-back k r j)*b j

theorem combine (b : ℕ → GaussianInt) (k h r : ℕ) :
    wave k h (evenWeight b k r) - I*wave k h (oddWeight b k r) =
      2*wave k h (twist b (front k r)) := by
  simp only [wave,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold atom evenWeight oddWeight twist
  have g : I^2= -1 := by decide
  linear_combination -((front k r i:GaussianInt)-back k r i)*b i*I^i*J^(k-i)*(star J)^(i-h)*g

def Bounded (n k h s : ℕ) (b : ℕ → GaussianInt) :=
  ∀ r < s, r ≤ k → Trinomial.Small n (raw k h (evenWeight b k r)) ∧
    Trinomial.Small n (raw k h (oddWeight b k r))

theorem drop (e : Exception n) (p : n+s ≤ k+h) (q : Bounded n k h s b)
    (a : r < s) (t : r ≤ k) : J^(s-r) ∣ b (k-r) := by
  have u (i : ℕ) (j : i<s) (v : i ≤ k) : J^s ∣ wave k h (twist b (front k i)) := by
    have g := q i j v
    apply (cop2.pow_left (m:=s)).dvd_of_dvd_mul_left
    rw [← combine]
    exact dvd_sub (necessary e p g.1) (dvd_mul_of_dvd_right (necessary e p g.2) _)
  exact atom_high t a.le (all_atoms u _ (by omega))

end
end OMA.A274721.WaveOrder

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
abbrev Poly := Polynomial GaussianInt

def variableZ : Poly := Polynomial.X+1
def Q : Poly := C 17*variableZ - C point*variableZ^2 - C (star point)

def pair (i j : ℕ) (Z : GaussianInt) : Poly :=
  C Z*variableZ^i + C (star Z)*variableZ^j

def component (k j : ℕ) (X : GaussianInt) := pair (k+j) (k-j) (X*basis k j)

def series (k : ℕ) (u : ℕ → GaussianInt) : Poly :=
  ∑ j ∈ range (k+1), component k j (u j)

theorem Q_eq : Q = 1+C (17-2*point)*Polynomial.X-C point*Polynomial.X^2 := by
  have a : (17:GaussianInt)=1+point+star point := by decide
  unfold Q variableZ
  rw [a]
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat]
  ring

theorem pair_sub (i j : ℕ) (X Y : GaussianInt) :
    pair i j (X-Y)=pair i j X-pair i j Y := by
  simp only [pair,star_sub,map_sub]
  ring

theorem pair_shift (i j : ℕ) (Z : GaussianInt) :
    pair (i+1) (j+1) (Z*17) - pair (i+2) j (Z*point) - pair i (j+2) (Z*star point) =
      Q*pair i j Z := by
  simp only [pair,Q,pow_succ,star_mul,star_ofNat,star_star,map_mul]
  ring

theorem right (j k : ℕ) : basis (k+1) (j+1)=basis k j*point := by
  simp [basis,pow_succ,mul_assoc]

theorem stay (p : j ≤ k) : basis (k+1) j=basis k j*17 := by
  unfold basis
  rw [show k+1-j=k-j+1 by omega,pow_succ]
  ring

theorem left (p : j+1 ≤ k) : basis (k+1) j=basis k (j+1)*star point := by
  unfold basis
  rw [show k+1-j=k-(j+1)+2 by omega,pow_add 17 _ 2,pow_succ point,
    show (17:GaussianInt)^2=point*star point by decide]
  ring

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem one (p : j ≤ k) (X : GaussianInt) :
    series k (single j X)=component k j X := by
  unfold series
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp [single]
  · intro i _ u
    simp [single,u.symm,component,pair]

theorem sub (k : ℕ) (u v : ℕ → GaussianInt) :
    series k (u-v)=series k u-series k v := by
  simp only [series,Pi.sub_apply,component,sub_mul,pair_sub,sum_sub_distrib]

theorem many (m k : ℕ) (f : ℕ → ℕ → GaussianInt) :
    series m (∑ i ∈ range k, f i)=∑ i ∈ range k,series m (f i) := by
  have a (u v : ℕ → GaussianInt) :
      series m (u+v)=series m u+series m v := by
    have h := sub m (u+v) v
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  induction k with
  | zero => simp [series,component,pair]
  | succ k ih => rw [sum_range_succ,sum_range_succ _ k,a,ih]

theorem component_stay (p : j ≤ k) (X : GaussianInt) :
    component (k+1) j X=pair (k+j+1) (k-j+1) (X*basis k j*17) := by
  rw [component,stay p,← mul_assoc,show k+1+j=k+j+1 by omega,
    show k+1-j=k-j+1 by omega]

theorem component_right (j k : ℕ) (X : GaussianInt) :
    component (k+1) (j+1) X=pair (k+j+2) (k-j) (X*basis k j*point) := by
  rw [component,right,← mul_assoc,show k+1+(j+1)=k+j+2 by omega,Nat.add_sub_add_right]

theorem component_left (p : j+1 ≤ k) (X : GaussianInt) :
    component (k+1) j X=pair (k+(j+1)) (k-(j+1)+2) (X*basis k (j+1)*star point) := by
  rw [component,left p,← mul_assoc,show k+1+j=k+(j+1) by omega,
    show k+1-j=k-(j+1)+2 by omega]

theorem component_zero (k : ℕ) (X : GaussianInt) :
    component (k+1) 1 (star X) = pair k (k+2) (X*basis k 0*star point) := by
  have p : star (basis k 0) = basis k 0 := by simp [basis]
  rw [component_right 0 k]
  simp only [pair,star_mul,star_star,p,Nat.sub_zero]
  simp only [map_mul]
  ring

theorem identity (p : j ≤ k) (X : GaussianInt) :
    series (k+1) (packet j X) = Q*component k j X := by
  rw [packet,sub,sub,one (by omega),one (by omega),component_stay p,component_right]
  cases j with
  | zero =>
    rw [if_pos rfl,one (by omega),component_zero,component]
    simpa only [Nat.sub_zero,Nat.add_zero] using pair_shift k k (X*basis k 0)
  | succ j =>
    rw [if_neg (by omega),Nat.succ_sub_one,one (by omega),component_left p,component,pair_shift]

theorem series_advance (k : ℕ) (u : ℕ → GaussianInt) :
    series (k+1) (advance k u) = Q*series k u := by
  rw [advance,many]
  conv_rhs => rw [series,mul_sum]
  exact sum_congr rfl fun j p => identity (by simpa using mem_range.mp p) _

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem component_coeff (k j r : ℕ) (Z : GaussianInt) :
    (component k j Z).coeff r =
      (back k r j:GaussianInt)*(Z*basis k j) + (front k r j:GaussianInt)*star (Z*basis k j) := by
  simp only [component,pair,variableZ,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_one_pow,back,front,Int.cast_natCast]
  ring

theorem combine (k r : ℕ) (u : ℕ → GaussianInt) :
    (series k u).coeff r =
      ∑ j ∈ range (k+1), ((back k r j:GaussianInt)*(u j*basis k j) +
        (front k r j:GaussianInt)*star (u j*basis k j)) := by
  simp only [series,Polynomial.finsetSum_coeff,component_coeff]

theorem projections (k r : ℕ) (u : ℕ → GaussianInt) :
    ((series k u).coeff r).re=(eval k (evenWeight u k r)).re ∧
    ((series k u).coeff r).im=(eval k (oddWeight u k r)).re := by
  rw [combine,sum_re,sum_im,eval,sum_re,eval,sum_re]
  constructor
  · apply sum_congr rfl
    intro i _
    simp [evenWeight]
    ring
  · apply sum_congr rfl
    intro i _
    simp [oddWeight,I]
    ring

theorem raw_even (p : ∀ j ≤ k, u j=coeff h b j) (r : ℕ) :
    raw k h (evenWeight b k r) = eval k (evenWeight u k r) := by
  unfold raw eval
  apply sum_congr rfl
  intro i w
  rw [evenWeight,p i (by simpa using mem_range.mp w)]
  unfold coeff evenWeight
  ring

theorem raw_odd (p : ∀ j ≤ k, u j=coeff h b j) (r : ℕ) :
    raw k h (oddWeight b k r) = eval k (oddWeight u k r) := by
  unfold raw eval
  apply sum_congr rfl
  intro i w
  rw [oddWeight,p i (by simpa using mem_range.mp w)]
  unfold coeff oddWeight
  ring

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
open BoxGap (G Gpos Ggt Gpow)
theorem compare {x y : ℕ} (p : 0 < y)
    (e : x^1000 ≤ 17^s*y^1000) : (x:ℝ)/y ≤ G^s := by
  have a := Gpos
  rw [div_le_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (by positivity)
  rw [mul_pow,← pow_mul,mul_comm s,pow_mul,Gpow]
  exact_mod_cast e

theorem step1 : (4097:ℝ)/4096 ≤ G := by
  simpa using (compare (s:=1) (x:=4097) (by decide : 0<4096) (by decide +kernel))

theorem step3 : (129:ℝ)/128 ≤ G^3 := by
  exact_mod_cast (compare (s:=3) (x:=129) (by decide : 0<128) (by decide +kernel))

theorem step3000 : (4096:ℝ) ≤ G^3000 := by
  rw [show 3000=1000*3 by rfl,pow_mul,Gpow]
  norm_num

theorem step208 : (9:ℝ)/5 ≤ G^208 := by
  exact_mod_cast (compare (s:=208) (x:=9) (by decide : 0<5) (by decide +kernel))

theorem step227 : (19:ℝ)/10 ≤ G^227 := by
  exact_mod_cast (compare (s:=227) (x:=19) (by decide : 0<10) (by decide +kernel))

theorem choose (k r : ℕ) :
    (k.choose r : ℝ) ≤ G^k * 4096^r := by
  induction k generalizing r with
  | zero =>
    cases r
    · simp
    · simp
  | succ k ih =>
    cases r with
    | zero => simpa using one_le_pow₀ Ggt.le (n:=k+1)
    | succ r =>
      have gp := Gpos
      rw [Nat.choose_succ_succ,Nat.cast_add]
      refine (add_le_add (ih r) (ih (r+1))).trans ?_
      calc
        _ = (4097:ℝ)/4096 * G^k * 4096^(r+1) := by ring
        _ ≤ G*G^k * 4096^(r+1) := by gcongr;exact step1
        _ = _ := by rw [pow_succ' G]

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem mag_add (X Y : GaussianInt) : mag (X+Y) ≤ mag X+mag Y := by
  unfold mag
  rw [map_add]
  exact norm_add_le _ _

theorem mag_le (Z : GaussianInt) : mag Z ≤ weight Z := by
  have a : 0 ≤ weight Z := by unfold weight;positivity
  have t : mag Z^2 ≤ (weight Z:ℝ)^2 := by
    rw [BoxGap.cnorm]
    unfold weight
    push_cast
    rw [add_sq,sq_abs,sq_abs]
    have : 0 ≤ 2*|(Z.re:ℝ)| * |(Z.im:ℝ)| := by positivity
    linarith
  nlinarith [show 0 ≤ (weight Z:ℝ) by exact_mod_cast a]

theorem components (Z : GaussianInt) :
    |(Z.re:ℝ)| ≤ mag Z ∧ |(Z.im:ℝ)| ≤ mag Z := by
  have p : 0 ≤ mag Z := norm_nonneg _
  constructor <;> nlinarith [BoxGap.cnorm Z,sq_abs (Z.re:ℝ),sq_abs (Z.im:ℝ),
    sq_nonneg (Z.re:ℝ),sq_nonneg (Z.im:ℝ)]

theorem basis_mag (p : j ≤ k) : mag (basis k j)=(17:ℝ)^k := by
  have a := mag_sq (basis k j)
  rw [part_norm p] at a
  push_cast at a
  nlinarith [show 0 ≤ mag (basis k j) from norm_nonneg _,show 0 ≤ (17:ℝ)^k by positivity]

theorem nat_mag (k : ℕ) : mag (k:GaussianInt)=k := by
  have p := BoxGap.cnorm (k:GaussianInt)
  simp at p
  nlinarith [show 0 ≤ mag (k:GaussianInt) from norm_nonneg _]

theorem point_mag : mag point=17 := by
  have a := basis_mag (k:=1) (j:=1) (by omega)
  simpa [basis] using a

theorem imag_mag : mag I=1 := by
  have p := BoxGap.cnorm I
  norm_num [I] at p
  have a : 0 ≤ mag I := norm_nonneg _
  unfold I at a ⊢
  rcases p with p|p <;> linarith

theorem mag_sum (k : ℕ) (f : ℕ → GaussianInt) :
    mag (∑ j ∈ range k, f j) ≤ ∑ j ∈ range k, mag (f j) := by
  induction k with
  | zero => simp [mag]
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (mag_add _ _).trans (add_le_add ih le_rfl)

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def cost (k : ℕ) (u : ℕ → GaussianInt) : ℝ :=
  (2*G^(2*k)) * 17^k * mass k u

theorem weight_pos (X : GaussianInt) : 0 ≤ (weight X:ℝ) := by
  unfold weight
  positivity

theorem cost_pos (k : ℕ) (u : ℕ → GaussianInt) : 0 ≤ cost k u := by
  have gp := Gpos
  have p : 0 ≤ (mass k u:ℝ) := by
    unfold mass
    push_cast
    exact sum_nonneg fun _ _ => weight_pos _
  unfold cost
  positivity

theorem choose_bound (p : j ≤ k) (r : ℕ) :
    mag (back k r j:GaussianInt) + mag (front k r j:GaussianInt) ≤ 2*G^(2*k)*4096^r := by
  unfold back front
  rw [Int.cast_natCast,Int.cast_natCast,nat_mag,nat_mag]
  refine (add_le_add (choose _ _) (choose _ _)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [two_mul]
  exact add_le_add (pow_le_pow_right₀ Ggt.le (by omega)) (pow_le_pow_right₀ Ggt.le (by omega))

theorem weighted_bound {g : ℕ → GaussianInt} {u : ℕ → GaussianInt}
    (p : ∀ j ≤ k, mag (g j) ≤ 2*G^(2*k)*4096^r*weight (u j)*17^k) :
    mag (∑ i ∈ range (k+1), g i) ≤ cost k u * 4096^r := by
  refine (mag_sum _ _).trans ?_
  unfold cost mass
  rw [Int.cast_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro i a
  exact (p i (by simpa using mem_range.mp a)).trans_eq (by ring)

theorem initial_bound (k r : ℕ) (u : ℕ → GaussianInt) :
    mag ((series k u).coeff r) ≤ cost k u * 4096^r := by
  rw [combine]
  apply weighted_bound
  intro i a
  refine (mag_add _ _).trans ?_
  rw [mag_mul,mag_mul (front k r i:GaussianInt),BoxGap.cstar,← add_mul,mag_mul,
    basis_mag a,← mul_assoc]
  have gp := Gpos
  exact mul_le_mul_of_nonneg_right (mul_le_mul (choose_bound a r)
    (mag_le _) (norm_nonneg _) (by positivity)) (by positivity)

theorem even_bound (k r : ℕ) (u : ℕ → GaussianInt) :
    mag (eval k (evenWeight u k r)) ≤ cost k u * 4096^r := by
  unfold eval
  apply weighted_bound
  intro i a
  have gp := Gpos
  rw [evenWeight,mag_mul,mag_mul,basis_mag a,add_comm (front k r i:GaussianInt)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ((mag_add _ _).trans (choose_bound a r))
    (mag_le _) (norm_nonneg _) (by positivity)) (by positivity)

theorem odd_bound (k r : ℕ) (u : ℕ → GaussianInt) :
    mag (eval k (oddWeight u k r)) ≤ cost k u * 4096^r := by
  unfold eval
  apply weighted_bound
  intro i a
  have gp := Gpos
  rw [oddWeight,mag_mul,mag_mul,mag_mul,imag_mag,one_mul,basis_mag a]
  have t := mag_sub (front k r i:GaussianInt) (back k r i:GaussianInt)
  rw [add_comm] at t
  exact mul_le_mul_of_nonneg_right (mul_le_mul (t.trans (choose_bound a r))
    (mag_le _) (norm_nonneg _) (by positivity)) (by positivity)

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem short_shift (P : Poly) {A : ℝ} (p : 0 ≤ A)
    (g : ∀ r, mag (P.coeff r) ≤ A*4096^r) (r d : ℕ) :
    mag ((Polynomial.X^d*P).coeff r) ≤ A*4096^r / 4096^d := by
  rw [Polynomial.coeff_X_pow_mul']
  split
  · rename_i h
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (g (r-d)) (by positivity : (0:ℝ) ≤ 4096^d)).trans ?_
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]
  · rw [show mag 0=0 by simp [mag]]
    positivity

theorem charge : mag (17-2*point) ≤ 31 := by
  have t := mag_le (17-2*point)
  exact t.trans (by exact_mod_cast (show weight (17-2*point) ≤ 31 by decide))

theorem step (P : Poly) {A : ℝ} (p : 0 ≤ A)
    (g : ∀ r, mag (P.coeff r) ≤ A*4096^r) (r : ℕ) :
    mag ((Q*P).coeff r) ≤ (G^3*A)*4096^r := by
  rw [Q_eq,sub_mul,add_mul,one_mul,mul_assoc,mul_assoc (C point),
    Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  refine (mag_sub _ _).trans ((add_le_add (mag_add _ _) le_rfl).trans ?_)
  rw [mag_mul,mag_mul point,point_mag]
  have w := short_shift P p g r 1
  rw [pow_one,pow_one] at w
  refine (add_le_add (add_le_add (g r) (mul_le_mul charge w (norm_nonneg _) (by norm_num)))
    (mul_le_mul_of_nonneg_left (short_shift P p g r 2) (by norm_num))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right step3 p) (by positivity : 0 ≤ (4096:ℝ)^r))
  linarith [show 0 ≤ A*4096^r by positivity]

theorem shift_bound (d m : ℕ) (u : ℕ → GaussianInt) (r : ℕ) :
    mag ((series (d+m) (iterate d u m)).coeff r) ≤ G^(3*m)*cost d u * 4096^r := by
  have gp := Gpos
  induction m generalizing r with
  | zero => simpa [iterate] using initial_bound d r u
  | succ m ih =>
    rw [iterate,← add_assoc,series_advance,mul_add,mul_one,add_comm (3*m),pow_add,
      mul_assoc (G^3)]
    exact step _ (mul_nonneg (by positivity) (cost_pos _ _)) ih r

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def trim (u : ℕ → GaussianInt) (j : ℕ) : GaussianInt :=
  if j=0 then ((u 0).re:GaussianInt) else u j

def output (d : ℕ) (u : ℕ → GaussianInt) (m : ℕ) := trim (iterate d u m)

theorem center (X : GaussianInt) (k : ℕ) :
    component k 0 (X.re:GaussianInt) = component k 0 X := by
  have a : X+star X = (X.re:GaussianInt)+(X.re:GaussianInt) := by
    apply Zsqrtd.ext <;> simp
  have c : star (basis k 0)=basis k 0 := by simp [basis]
  simp only [component,pair,Nat.sub_zero,Nat.add_zero,star_mul,star_intCast,c,
    ← add_mul,← map_add]
  congr 2
  linear_combination -(basis k 0)*a

theorem reduced (k : ℕ) (u : ℕ → GaussianInt) :
    series k (trim u) = series k u := by
  unfold series
  apply sum_congr rfl
  intro i _
  rw [trim]
  split
  · rename_i h
    subst i
    exact center _ _
  · rfl

theorem output_bound (d m : ℕ) (u : ℕ → GaussianInt) (r : ℕ) :
    mag ((series (d+m) (output d u m)).coeff r) ≤ G^(3*m)*cost d u * 4096^r := by
  rw [output,reduced]
  exact shift_bound d m u r

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def Price (n d m s : ℕ) (u : ℕ → GaussianInt) :=
  (5^n * (G^(3*m)*cost d u) + cost (d+m) (output d u m)) * 4096^s < 17^n

theorem below {R S : ℝ} {Z : GaussianInt} (p : |(Z.re:ℝ)| ≤ R*4096^r)
    (q : |(Z.im:ℝ)| ≤ S*4096^r) (j : r<s) (v : (5^n*R+S)*4096^s < 17^n)
    (pr : 0 ≤ R) (ps : 0 ≤ S) : Trinomial.Small n Z := by
  have l : (5:ℝ)^n*|(Z.re:ℝ)| + |(Z.im:ℝ)| < 17^n := by
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left p (by positivity)) q) ?_
    rw [← mul_assoc,← add_mul]
    exact lt_of_le_of_lt (by gcongr;first | exact j.le | norm_num) v
  unfold Trinomial.Small
  exact_mod_cast l

theorem bounded (p : ∀ j ≤ d+m, output d u m j=coeff h b j)
    (v : Price n d m s u) : Bounded n (d+m) h s b := by
  intro r j _
  have gp := Gpos
  have x := output_bound d m u r
  have y := projections (d+m) r (output d u m)
  have z := components ((series (d+m) (output d u m)).coeff r)
  have l := z.1.trans x
  have l' := z.2.trans x
  rw [y.1] at l
  rw [y.2] at l'
  have f := mul_nonneg (pow_nonneg gp.le (3*m)) (cost_pos d u)
  constructor
  · rw [raw_even p]
    exact below l ((components _).2.trans (even_bound _ _ _)) j v f (cost_pos _ _)
  · rw [raw_odd p]
    exact below l' ((components _).2.trans (odd_bound _ _ _)) j v f (cost_pos _ _)

theorem force (e : Exception n) (v : Price n d m s u) (t : n+s ≤ d+m+h)
    (p : ∀ j ≤ d+m, output d u m j=coeff h b j) (a : r < s) (w : r ≤ d+m) :
    J^(s-r) ∣ b (d+m-r) := drop e t (bounded p v) a w

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem cost_bound (p : (mass k u:ℝ) ≤ G^a) : cost k u ≤ 2*G^(1002*k+a) := by
  have gp := Gpos
  unfold cost
  refine le_trans (mul_le_mul_of_nonneg_left p (by positivity)) ?_
  rw [show 1002*k+a=2*k+1000*k+a by omega,pow_add,pow_add,pow_mul G 1000,Gpow]
  exact le_of_eq (by ring)

theorem price_of (v : (mass d u:ℝ) ≤ G^a) (w : (mass (d+m) (output d u m):ℝ) ≤ G^j)
    (p : 569*n+3*m+1002*d+a+3000*s+1000 ≤ 1000*n)
    (q : 1002*(d+m)+j+3000*s+1000 ≤ 1000*n) : Price n d m s u := by
  have gp := Gpos
  have x := cost_bound v
  have y := cost_bound w
  have z : (5:ℝ)^n ≤ G^(569*n) := by rw [pow_mul];gcongr;exact BoxGap.five
  have t : (4096:ℝ)^s ≤ G^(3000*s) := by rw [pow_mul];gcongr;exact step3000
  have l {b : ℕ} (e : b+1000 ≤ 1000*n) : 4*G^b < 17^n := by
    calc
      _ < G^1000*G^b := by gcongr;rw [Gpow];norm_num
      _ ≤ G^(1000*n) := by rw [← pow_add];exact pow_le_pow_right₀ Ggt.le (by omega)
      _ = _ := by rw [pow_mul,Gpow]
  have v1 := cost_pos d u
  have v2 := cost_pos (d+m) (output d u m)
  unfold Price
  refine lt_of_le_of_lt (mul_le_mul (add_le_add (mul_le_mul z
    (mul_le_mul_of_nonneg_left x (by positivity)) (by positivity) (by positivity)) y)
    t (by positivity) (by positivity)) ?_
  have t1 := l p
  have t2 := l q
  simp only [pow_add] at t1 t2 ⊢
  linarith only [t1,t2]

theorem price {t : ℕ} (g : 1000000 ≤ 20*t) (e : n+s=20*t) (q : 200*s ≤ 20*t)
    (x : (mass (4*t) u:ℝ) ≤ (9/5:ℝ)^(20*t))
    (y : (mass (4*t+11*t) (output (4*t) u (11*t)):ℝ) ≤ (19/10:ℝ)^(20*t)) :
    Price n (4*t) (11*t) s u := by
  apply price_of (a:=208*(20*t)) (j:=227*(20*t))
  · rw [pow_mul]
    exact x.trans (pow_le_pow_left₀ (by norm_num) step208 _)
  · rw [pow_mul]
    exact y.trans (pow_le_pow_left₀ (by norm_num) step227 _)
  · omega
  · omega

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem advance_at (p : 0 < j) (q : j ≤ k) (u : ℕ → GaussianInt) :
    advance k u (j+1) = (if j+1 ≤ k then u (j+1) else 0) - u j -
      (if j+2 ≤ k then u (j+2) else 0) := by
  have t (i : ℕ) : packet i (u i) (j+1) =
      (if i=j+1 then u i else 0) - (if i=j then u i else 0) -
        (if i=j+2 then u i else 0) := by
    rw [packet,Pi.sub_apply,Pi.sub_apply]
    by_cases g : i=0
    · subst i
      simp [single,show j ≠ 0 by omega,Ne.symm p.ne']
    · rw [if_neg g]
      simp only [single,Nat.succ.injEq,show i-1=j+1 ↔ i=j+2 by omega]
  rw [advance,Finset.sum_apply]
  simp only [t,sum_sub_distrib]
  simp [mem_range,q]

def High (k s : ℕ) (u : ℕ → GaussianInt) := ∀ r < s, J^(s-r) ∣ u (k-r)

theorem peel (t : s ≤ k) (p : High (k+1) s (advance k u)) : High k s u := by
  intro r e
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have w := p r e
    rw [show k+1-r=k-r+1 by omega,
      advance_at (by omega : 0 < k-r) (by omega)] at w
    have prev (a : ℕ) (l : 0 < a) :
        J^(s-r) ∣ (if k-r+a ≤ k then u (k-r+a) else 0) := by
      split
      · rw [show k-r+a=k-(r-a) by omega]
        exact (pow_dvd_pow J (by omega : s-r ≤ s-(r-a))).trans (ih (r-a) (by omega) (by omega))
      · exact dvd_zero _
    have z := dvd_sub (prev 1 (by decide)) (dvd_add w (prev 2 (by decide)))
    simpa using z

theorem descend (t : s ≤ d) (p : High (d+m) s (iterate d u m)) : High d s u := by
  induction m with
  | zero => exact p
  | succ m ih =>
    rw [iterate,← add_assoc] at p
    exact ih (peel (by omega) p)

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WavePoly
noncomputable section
open GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
structure Eligible (t : ℕ) (u : ℕ → GaussianInt) : Prop where
  input : (mass (4*t) u:ℝ) ≤ (9/5:ℝ)^(20*t)
  last : (mass (4*t+11*t) (output (4*t) u (11*t)):ℝ) ≤ (19/10:ℝ)^(20*t)
  low : ∀ j ≤ 4*t+11*t, (star J)^(5*t-j) ∣ output (4*t) u (11*t) j

theorem leading {t : ℕ} (e : Exception n) (h : n+s=20*t) (q : 200*s ≤ 20*t)
    (g : Eligible t u) : High (4*t) s u := by
  have hn := exception_large e
  have v := price (by omega) h q g.input g.last
  have l := g.low
  simp only [dvd_def] at l
  choose! b hb using l
  apply descend (m:=11*t) (by omega)
  intro r a
  have j := force e v (by omega : n+s ≤ 4*t+11*t+5*t) (b:=b) hb a (by omega)
  have i := hb (4*t+11*t-r) (by omega)
  rw [output,trim,if_neg (by omega)] at i
  rw [i]
  exact dvd_mul_of_dvd_right j _

theorem smaller (p : High k s u) (q : r ≤ s) : High k r u := by
  intro j e
  exact (pow_dvd_pow J (by omega : r-j ≤ s-j)).trans (p j (by omega))

theorem from_profile (w : ∀ t, 5000000 ≤ t → ∃ u, Eligible t u ∧ ¬ High (4*t) (99*t/1000) u) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  have l := exception_large e
  let t := 10*n/199
  let s := 20*t-n
  obtain ⟨u,g,p⟩ := w t (by omega)
  exact p (smaller (leading (s:=s) e (by omega) (by omega) g) (by omega))

end
end OMA.A274721.WavePoly

namespace OMA.A274721.WaveJet
noncomputable section
open WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def moment (k : ℕ) (v : ℕ → GaussianInt) (w : ℕ → ℤ) : GaussianInt :=
  ∑ j ∈ range (k+1), (w j:GaussianInt)*v j

def tail (k : ℕ) (v : ℕ → GaussianInt) (i : ℕ) : GaussianInt :=
  ∑ j ∈ range (k+1), if i < j then v j else 0

def step (w : ℕ → ℤ) (i : ℕ) := w (i+1) - w i

variable {w f : ℕ → ℤ}

theorem step_sum (w : ℕ → ℤ) (j : ℕ) : ∑ i ∈ range j, step w i = w j-w 0 := by
  exact sum_range_sub w j

theorem same (p : ∀ i ≤ k, w i = f i) (v : ℕ → GaussianInt) :
    moment k v w=moment k v f := by
  apply sum_congr rfl
  intro i a
  rw [p i (by simpa using mem_range.mp a)]

theorem parts (k : ℕ) (v : ℕ → GaussianInt) (w : ℕ → ℤ) :
    moment (k+1) v w=(w 0:GaussianInt)*moment (k+1) v (fun _ => 1) +
      moment k (tail (k+1) v) (step w) := by
  simp only [moment,tail,mul_sum]
  rw [sum_comm (s:=range (k+1)),← sum_add_distrib]
  apply sum_congr rfl
  intro j p
  have z : ∑ i ∈ range (k+1), (step w i:GaussianInt)*(if i<j then v j else 0) =
      ∑ i ∈ range j, (step w i:GaussianInt)*v j := by
    simp only [mul_ite,mul_zero,← sum_filter]
    rw [show (range (k+1)).filter (· < j)=range j by
      ext i
      simp only [mem_filter,mem_range]
      have := mem_range.mp p
      omega]
  rw [z,← sum_mul,← Int.cast_sum,step_sum]
  push_cast
  ring

end
end OMA.A274721.WaveJet

namespace OMA.A274721.WaveJet
noncomputable section
open WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def choose (r j : ℕ) : ℤ := j.choose r

def Zeros (X : GaussianInt) (k s : ℕ) (v : ℕ → GaussianInt) :=
  ∀ r < s, X ∣ moment k v (choose r)

theorem next (r : ℕ) : step (choose (r+1))=choose r := by
  funext i
  simp [step,choose,Nat.choose_succ_succ]

theorem transfer (p : Zeros X (k+1) (s+1) v) : Zeros X k s (tail (k+1) v) := by
  intro r e
  have h := p (r+1) (by omega)
  rw [parts,next,show choose (r+1) 0=0 by simp [choose],Int.cast_zero,zero_mul,zero_add] at h
  exact h

theorem total (p : Zeros X k s v) (e : 0<s) :
    X ∣ moment k v (fun _ => 1) := by
  simpa [moment,choose] using p 0 e

theorem pass {w : ℕ → ℤ} (p : Zeros X (k+1) s v) (e : 0<s)
    (t : X ∣ moment k (tail (k+1) v) (step w)) : X ∣ moment (k+1) v w := by
  rw [parts]
  exact dvd_add (dvd_mul_of_dvd_right (total p e) _) t

theorem first {w : ℕ → ℤ} (p : Zeros X 0 s v) (e : 0<s) : X ∣ moment 0 v w := by
  simpa [moment] using dvd_mul_of_dvd_right (total p e) (w 0:GaussianInt)

theorem forwards (p : Zeros X k s v) (e : r<s) (a : ℕ) : X ∣ moment k v (back a r) := by
  induction r generalizing k s v a with
  | zero => simpa [moment,back] using total p e
  | succ r ih =>
    cases k with
    | zero => exact first p (by omega)
    | succ k =>
      cases s with
      | zero => omega
      | succ s =>
        apply pass p (by omega)
        rw [show step (back a (r+1))=back a r by
          funext i
          simp [step,back,← add_assoc,Nat.choose_succ_succ]]
        exact ih (transfer p) (by omega) a

end
end OMA.A274721.WaveJet

namespace OMA.A274721.WaveJet
noncomputable section
open WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem backwards (p : Zeros X k s v) (e : r<s) : X ∣ moment k v (front k r) := by
  induction r generalizing k s v with
  | zero => simpa [moment,front] using total p e
  | succ r ih =>
    cases k with
    | zero => exact first p (by omega)
    | succ k =>
      cases s with
      | zero => omega
      | succ s =>
        apply pass p (by omega)
        have t (i : ℕ) (q : i ≤ k) : step (front (k+1) (r+1)) i = -front k r i := by
          simp only [step,front,Nat.add_sub_add_right,show k+1-i=k-i+1 by omega,
            Nat.choose_succ_succ,Nat.cast_add,Nat.succ_eq_add_one]
          omega
        rw [same t]
        simpa [moment] using (dvd_neg.mpr (ih (transfer p) (by omega)))

def line (k : ℕ) (v : ℕ → GaussianInt) (j : ℕ) := atom k 0 v j

def Low (k h s : ℕ) (v : ℕ → GaussianInt) :=
  Zeros ((star J)^h) k s (line k v)

theorem reflection (p : Low k h s v) (e : r<s) :
    (star J)^h ∣ wave k 0 (twist v (front k r)) ∧
    (star J)^h ∣ wave k 0 (twist v (back k r)) := by
  rw [weighted,weighted]
  exact ⟨backwards p e,forwards p e k⟩

theorem both (p : Low k h s v) (e : r<s) :
    (star J)^h ∣ wave k 0 (evenWeight v k r) ∧
    (star J)^h ∣ wave k 0 (oddWeight v k r) := by
  have ⟨a,b⟩ := reflection p e
  constructor
  · convert dvd_add a b using 1
    unfold wave
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold atom evenWeight twist
    ring
  · convert dvd_mul_of_dvd_right (dvd_sub a b) I using 1
    unfold wave
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold atom oddWeight twist
    ring

end
end OMA.A274721.WaveJet

namespace OMA.A274721.WaveJet
noncomputable section
open WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem necessary (e : Exception n) (p : n+s ≤ k+h)
    (j : (star J)^h ∣ wave k 0 v)
    (g : Trinomial.Small n (raw k 0 v)) : J^s ∣ wave k 0 v := by
  obtain ⟨c,t⟩ := (criterion e.1).mp e
  obtain ⟨z,w⟩ := j
  let Y := (star J)^(k+h-n)*z
  have f : raw k 0 v=(star J)^n*Y := by
    rw [factor,w]
    unfold Y
    rw [add_zero,← mul_assoc,← pow_add,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  have q := divide f t.1 (GaussWave.size e.1 t g)
  rw [w]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow J (by omega : s ≤ k+h-n)).trans (order q t)) _

theorem force (e : Exception n) (p : n+s ≤ k+h) (l : Low k h s v)
    (q : Bounded n k 0 s v) : High k s v := by
  have u (i : ℕ) (j : i<s) (w : i ≤ k) : J^s ∣ wave k 0 (twist v (front k i)) := by
    have g := q i j w
    have y := both l j
    apply (cop2.pow_left (m:=s)).dvd_of_dvd_mul_left
    rw [← WaveOrder.combine]
    exact dvd_sub (necessary e p y.1 g.1) (dvd_mul_of_dvd_right (necessary e p y.2 g.2) _)
  intro r a
  by_cases z : r ≤ k
  · exact atom_high z a.le (all_atoms u _ (by omega))
  · rw [show k-r=k-k by omega]
    exact (pow_dvd_pow J (by omega : s-r ≤ s-k)).trans
      (atom_high le_rfl (by omega) (all_atoms u _ (by omega)))

end
end OMA.A274721.WaveJet

namespace OMA.A274721.WaveJet
noncomputable section
open WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem drop (e : Exception n) (p : n+s ≤ d+m+h) (t : s ≤ d)
    (l : Low (d+m) h s (output d u m)) (q : Price n d m s u) : High d s u := by
  have b : Bounded n (d+m) 0 s (output d u m) :=
    bounded (by intro j _;simp [coeff]) q
  have f := force e p l b
  apply descend (m:=m) t
  intro r a
  have j := f r a
  rwa [output,trim,if_neg (by omega)] at j

theorem fewer (p : Low k h s v) (a : r ≤ s) : Low k h r v :=
  fun _ e => p _ (e.trans_le a)

structure Ready (t : ℕ) (u : ℕ → GaussianInt) : Prop where
  input : (mass (4*t) u:ℝ) ≤ (9/5:ℝ)^(20*t)
  last : (mass (4*t+11*t) (output (4*t) u (11*t)):ℝ) ≤ (19/10:ℝ)^(20*t)
  low : Low (4*t+11*t) (5*t) (t/10) (output (4*t) u (11*t))

theorem from_jets (w : ∀ t, 5000000 ≤ t → ∃ u, Ready t u ∧ ¬ High (4*t) (99*t/1000) u) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  have l := exception_large e
  let t := 10*n/199
  let s := 20*t-n
  obtain ⟨u,g,p⟩ := w t (by omega)
  have b := price (n:=n) (s:=s) (by omega) (by omega) (by omega) g.input g.last
  exact p (smaller (drop e (by omega) (by omega) (fewer g.low (by omega)) b) (by omega))

end
end OMA.A274721.WaveJet

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem weight_zero : weight 0=0 := by simp [weight]

theorem weight_sub (X Y : GaussianInt) : weight (X-Y) ≤ weight X+weight Y := by
  simp only [weight,Zsqrtd.re_sub,Zsqrtd.im_sub]
  linarith only [abs_sub X.re Y.re, abs_sub X.im Y.im]

theorem mass_sub (k : ℕ) (u v : ℕ → GaussianInt) : mass k (u-v) ≤ mass k u+mass k v := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => weight_sub _ _

theorem mass_add (k : ℕ) (u v : ℕ → GaussianInt) : mass k (u+v) ≤ mass k u+mass k v := by
  simpa [mass,weight] using mass_sub k u (-v)

theorem mass_sum (k : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → GaussianInt) :
    mass k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass,weight]
  | @insert a s p ih =>
    rw [sum_insert p,sum_insert p]
    exact (mass_add _ _ _).trans (add_le_add le_rfl ih)

theorem mass_single (p : j ≤ k) (X : GaussianInt) : mass k (single j X)=weight X := by
  unfold mass
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp [single]
  · intro i _ u
    simp [single,u.symm,weight_zero]

theorem mass_packet (p : j ≤ k) (X : GaussianInt) :
    mass (k+1) (packet j X) ≤ 3*weight X := by
  unfold packet
  refine (mass_sub _ _ _).trans ?_
  apply le_trans (add_le_add (mass_sub _ _ _) le_rfl)
  rw [mass_single (by omega),mass_single (by omega)]
  split
  · rw [mass_single (by omega)]
    simp [weight]
    exact le_of_eq (by ring)
  · rw [mass_single (by omega)]
    exact le_of_eq (by ring)

theorem mass_advance (k : ℕ) (u : ℕ → GaussianInt) :
    mass (k+1) (advance k u) ≤ 3*mass k u := by
  unfold advance
  apply le_trans (mass_sum _ _ _)
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun i t => mass_packet (by simpa using mem_range.mp t) _

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem single_sub (j : ℕ) (X Y : GaussianInt) :
    single j (X-Y) = single j X-single j Y := by
  funext i
  simp [single]
  split <;> simp

theorem packet_sub (j : ℕ) (X Y : GaussianInt) :
    packet j (X-Y) = packet j X-packet j Y := by
  simp only [packet,star_sub,single_sub]
  split <;> abel

theorem advance_sub (k : ℕ) (u v : ℕ → GaussianInt) :
    advance k (u-v) = advance k u-advance k v := by
  simp only [advance,Pi.sub_apply,packet_sub,sum_sub_distrib]

theorem iterate_sub (d m : ℕ) (u v : ℕ → GaussianInt) :
    iterate d (u-v) m = iterate d u m-iterate d v m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate,iterate,iterate,ih,advance_sub]

theorem output_sub (d m : ℕ) (u v : ℕ → GaussianInt) :
    output d (u-v) m = output d u m-output d v m := by
  funext i
  simp only [output,iterate_sub,trim,Pi.sub_apply,Zsqrtd.re_sub,Int.cast_sub]
  split <;> rfl

def jet (k r : ℕ) (v : ℕ → GaussianInt) := moment k (line k v) (WaveJet.choose r)

theorem jet_sub (k r : ℕ) (u v : ℕ → GaussianInt) :
    jet k r (u-v) = jet k r u-jet k r v := by
  simp only [jet,moment,line,atom,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
def residue (h : ℕ) (z : ℤ) (X : GaussianInt) : ZMod (17^h) :=
  ((X.re-z*X.im:ℤ) : ZMod (17^h))

theorem oriented (h : ℕ) : ∃ z : ℤ, (star J)^h ∣ (z:GaussianInt)+I := by
  obtain ⟨c,s⟩ := Trinomial.oriented_exists h
  refine ⟨(J^h*c).re,star c,?_⟩
  rw [← star_pow,← star_mul,mul_comm c]
  have q (Y : GaussianInt) (a : Y.im= -1) : (Y.re:GaussianInt)+I = star Y := by
    apply Zsqrtd.ext <;> simp [I,a]
  exact q _ s

theorem mod_eq (p : (star J)^h ∣ (z:GaussianInt)+I)
    (t : residue h z X = residue h z Y) : (star J)^h ∣ X-Y := by
  have b : ((17:ℕ)^h:ℤ) ∣ (X.re-z*X.im)-(Y.re-z*Y.im) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (17^h)).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr t
  obtain ⟨a,u⟩ := b
  push_cast at u
  have q : (star J)^h ∣ (((X.re-z*X.im)-(Y.re-z*Y.im):ℤ):GaussianInt) := by
    rw [u]
    push_cast
    rw [show (17:GaussianInt)=star J*J by decide,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have g := dvd_add q (dvd_mul_of_dvd_left p ((X.im-Y.im:ℤ):GaussianInt))
  convert g using 1
  apply Zsqrtd.ext <;> simp [I]
  ring

def color (h s d m : ℕ) (z : ℤ) (u : ℕ → GaussianInt) (r : Fin s) : ZMod (17^h) :=
  residue h z (jet (d+m) r.val (output d u m))

theorem low (p : (star J)^h ∣ (z:GaussianInt)+I)
    (t : color h s d m z u=color h s d m z v) :
    Low (d+m) h s (output d (u-v) m) := by
  intro r a
  change (star J)^h ∣ jet (d+m) r (output d (u-v) m)
  rw [output_sub,jet_sub]
  exact mod_eq p (congrFun t ⟨r,a⟩)

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
theorem mass_iterate (d m : ℕ) (u : ℕ → GaussianInt) :
    mass (d+m) (iterate d u m) ≤ 3^m*mass d u := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [iterate,← add_assoc,pow_succ',mul_assoc]
    exact (mass_advance _ _).trans (mul_le_mul_of_nonneg_left ih (by decide))

theorem trim_weight (u : ℕ → GaussianInt) (i : ℕ) :
    weight (trim u i) ≤ weight (u i) := by
  unfold trim
  split
  · subst i
    simp [weight]
  · exact le_rfl

theorem mass_output (d m : ℕ) (u : ℕ → GaussianInt) :
    mass (d+m) (output d u m) ≤ 3^m*mass d u := by
  apply le_trans _ (mass_iterate d m u)
  exact sum_le_sum fun _ _ => trim_weight _ _

theorem growth {t : ℕ} (h : 100 ≤ t) : (4:ℝ)*t ≤ (6/5:ℝ)^t := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t h ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    have : (100:ℝ) ≤ t := by exact_mod_cast h
    linarith

theorem rate : ((3:ℝ)^11*(6/5))^6*17 ≤ ((19/10)^20)^6 := by norm_num

theorem rate_in : ((6/5:ℝ))^6*17 ≤ ((9/5)^20)^6 := by norm_num

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
variable {t : ℕ}

theorem grow {A B : ℝ} (t : ℕ) (p : A^6*17 ≤ (B^20)^6) (_a : 0 ≤ A) (b : 0 ≤ B) :
    A^t*17^(t/6) ≤ B^(20*t) := by
  apply le_of_pow_le_pow_left₀ (by decide : 6≠0) (by positivity)
  rw [mul_pow,← pow_mul A,mul_comm t,pow_mul A,← pow_mul (17:ℝ),pow_mul B,
    ← pow_mul (B^20),mul_comm t,pow_mul (B^20)]
  calc
    _ ≤ (A^6)^t * 17^t := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [← mul_pow];gcongr

def Tiny (t : ℕ) (u : ℕ → GaussianInt) :=
  mass (4*t) u ≤ 4*(t:ℤ)*17^(t/6)

theorem small (h : 100 ≤ t) (p : Tiny t u) :
    (mass (4*t) u:ℝ) ≤ (9/5:ℝ)^(20*t) ∧
    (mass (4*t+11*t) (output (4*t) u (11*t)):ℝ) ≤ (19/10:ℝ)^(20*t) := by
  have b : (mass (4*t) u:ℝ) ≤ 4*t*17^(t/6) := by unfold Tiny at p;exact_mod_cast p
  have q := b.trans (mul_le_mul_of_nonneg_right (growth h) (by positivity))
  refine ⟨q.trans (grow t rate_in (by norm_num) (by norm_num)),?_⟩
  have z : (mass (4*t+11*t) (output (4*t) u (11*t)):ℝ) ≤
      3^(11*t)*(mass (4*t) u:ℝ) := by exact_mod_cast mass_output (4*t) (11*t) u
  refine (z.trans (mul_le_mul_of_nonneg_left q (by positivity))).trans ?_
  rw [pow_mul,← mul_assoc,← mul_pow]
  exact grow t rate (by norm_num) (by norm_num)

theorem ready (h : 100 ≤ t) (p : Tiny t u)
    (l : Low (4*t+11*t) (5*t) (t/10) (output (4*t) u (11*t))) :
    Ready t u := ⟨(small h p).1,(small h p).2,l⟩

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
abbrev Box (d a : ℕ) := Fin d → Fin (17^a)

def digit (x : Box d a) (i : ℕ) : ℤ :=
  if p : i<d then ((x ⟨i,p⟩).val:ℤ) else 0

def list (x : Box d a) : ℕ → GaussianInt
  | 0 => 0
  | i+1 => (digit x i:GaussianInt)

theorem digit_eq (x : Box d a) (i : Fin d) : digit x i.val = (x i).val := by
  simp [digit,i.isLt]

theorem digit_bounds (x : Box d a) (i : ℕ) : 0 ≤ digit x i ∧ digit x i < (17:ℤ)^a := by
  unfold digit
  split
  · rename_i p
    exact ⟨by positivity,by exact_mod_cast (x ⟨i,p⟩).isLt⟩
  · exact ⟨le_rfl,by positivity⟩

theorem diff (x y : Box d a) (i : ℕ) :
    (list x-list y) (i+1)=((digit x i-digit y i:ℤ):GaussianInt) := by
  simp [list]

theorem separate {x y : Box d a} (p : x ≠ y) :
    ∃ j, 0<j ∧ j ≤ d ∧ (list x-list y) j ≠ 0 := by
  by_contra! bad
  apply p
  funext i
  apply Fin.ext
  have z := bad (i.val+1) (by omega) (by omega)
  rw [diff,digit_eq,digit_eq] at z
  have e := congrArg Zsqrtd.re z
  simp at e
  omega

theorem digits_mass (x y : Box d a) :
    mass d (list x-list y) ≤ (d:ℤ)*17^a := by
  unfold mass
  rw [sum_range_succ']
  simp only [Pi.sub_apply,list,sub_zero,weight_zero,add_zero]
  calc
    _ ≤ ∑ _i ∈ range d, (17:ℤ)^a := by
      apply sum_le_sum
      intro i _
      have v := digit_bounds x i
      have w := digit_bounds y i
      simp [weight]
      rw [abs_le];constructor <;> omega
    _ = _ := by simp

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
variable {t : ℕ}

theorem count (p : h*s+a*j < a*d) :
    Fintype.card ((Fin s → ZMod (17^h)) × Box j a) < Fintype.card (Box d a) := by
  simp only [Box,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_mul,← pow_add]
  exact pow_lt_pow_right₀ (by decide) p

theorem collide (m : ℕ) (p : h*s+a*j < a*d) (f : Box d a → Box j a) (z : ℤ) :
    ∃ x y, x ≠ y ∧ f x=f y ∧
      color h s d m z (list x) = color h s d m z (list y) := by
  obtain ⟨x,y,u,v⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Box d a => (color h s d m z (list x),f x)) (count p)
  exact ⟨x,y,u,congrArg Prod.snd v,congrArg Prod.fst v⟩

theorem collision (m : ℕ) (p : h*s+a*j < a*d) (f : Box d a → Box j a) :
    ∃ x y, x ≠ y ∧ f x=f y ∧ Low (d+m) h s (output d (list x-list y) m) := by
  obtain ⟨z,q⟩ := oriented h
  obtain ⟨x,y,e,b,v⟩ := collide m p f z
  exact ⟨x,y,e,b,low q v⟩

theorem enough (p : 100 ≤ t) :
    (5*t)*(t/10)+(t/6)*(t/2)<(t/6)*(4*t) := by
  have g : 0<t := by omega
  have b : 10*(t/10)<7*(t/6) := by omega
  have := Nat.mul_lt_mul_of_pos_left b g
  nlinarith [Nat.mul_le_mul_left (t/6) (Nat.div_mul_le_self t 2)]

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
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

def Agree (x y : Box d a) (s : ℕ) :=
  ∀ r < s, (17:ℤ)^(s-r) ∣ digit x (d-r-1) - digit y (d-r-1)

theorem high_iff (p : s ≤ d) (x y : Box d a) :
    High d s (list x-list y) ↔ Agree x y s := by
  have b (r : ℕ) (t : r<s) :
      (list x-list y) (d-r) = ((digit x (d-r-1) - digit y (d-r-1):ℤ):GaussianInt) := by
    simpa only [show d-r-1+1=d-r by omega] using diff x y (d-r-1)
  constructor
  · intro h r t
    apply real_dvd
    rw [← b r t]
    exact h r t
  · intro h r t
    rw [b r t]
    have l : (17:GaussianInt)^(s-r) ∣ ((digit x (d-r-1) - digit y (d-r-1):ℤ):GaussianInt) := by
      obtain ⟨w,q⟩ := h r t
      rw [q,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      exact dvd_mul_right _ _
    exact (pow_dvd_pow_of_dvd (show J ∣ 17 from ⟨star J,by decide⟩) (s-r)).trans l

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
variable {t : ℕ}
abbrev Inputs (t : ℕ) := Box (4*t) (t/6)

theorem tiny (x y : Inputs t) : Tiny t (list x-list y) := by
  unfold Tiny
  simpa using digits_mass x y

theorem many (p : 100 ≤ t) (f : Inputs t → Box (t/2) (t/6)) :
    ∃ x y, x ≠ y ∧ f x=f y ∧ Ready t (list x-list y) := by
  obtain ⟨x,y,e,b,q⟩ := collision (11*t) (enough p) f
  exact ⟨x,y,e,b,ready p (tiny x y) q⟩

theorem ready_exists (p : 100 ≤ t) :
    ∃ u, Ready t u ∧ Tiny t u ∧ ∃ j, 0<j ∧ j≤4*t ∧ u j ≠ 0 := by
  obtain ⟨x,y,e,_,q⟩ := many p (fun _ _ => ⟨0,by positivity⟩)
  exact ⟨_,q,tiny x y,separate e⟩

theorem avoiding (p : 100 ≤ t) (f : Fin (t/2) → Fin (4*t)) :
    ∃ u, Ready t u ∧ Tiny t u ∧ (∀ i, u ((f i).val+1)=0) ∧
      ∃ j, 0<j ∧ j≤4*t ∧ u j ≠ 0 := by
  obtain ⟨x,y,e,b,q⟩ := many p (fun v i => v (f i))
  refine ⟨_,q,tiny x y,?_,separate e⟩
  intro i
  have h : x (f i)=y (f i) := congrFun b i
  rw [diff,digit_eq,digit_eq,h,sub_self,Int.cast_zero]

end
end OMA.A274721.WaveBox

namespace OMA.A274721.WaveBox
noncomputable section
open WaveJet WavePoly GaussWave WaveOrder Finset OMA.S_oeis_a274721
open BoxGap (G Gpos Ggt Gpow)
open Polynomial (C)
open Trinomial (basis point)
variable {n m k h j r s a d : ℕ} {x z : ℤ} {X Y Z c : GaussianInt} {b u v : ℕ → GaussianInt}
variable {t : ℕ}

abbrev paint (t : ℕ) (z : ℤ) (x : Inputs t) :=
  color (5*t) (t/10) (4*t) (11*t) z (list x)

theorem coincidence (p : 100 ≤ t) (g : (star J)^(5*t) ∣ (z:GaussianInt)+I)
    {x y : Inputs t} (q : paint t z x=paint t z y) : Ready t (list x-list y) :=
  ready p (tiny x y) (low g q)

theorem restriction (e : Exception n) (p : t=10*n/199)
    (g : (star J)^(5*t) ∣ (z:GaussianInt)+I)
    {x y : Inputs t} (q : paint t z x=paint t z y) : Agree x y (99*t/1000) := by
  have w := exception_large e
  let s := 20*t-n
  have f := coincidence (by omega) g q
  have b := price (n:=n) (s:=s) (by omega) (by omega) (by omega) f.input f.last
  exact (high_iff (by omega) x y).mp (smaller
    (WaveJet.drop e (by omega) (by omega) (fewer f.low (by omega)) b) (by omega))

theorem from_color (w : ∀ t, 5000000 ≤ t → ∃ z : ℤ, (star J)^(5*t) ∣ (z:GaussianInt)+I ∧
    ∃ x y : Inputs t, paint t z x=paint t z y ∧ ¬ Agree x y (99*t/1000)) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  have l := exception_large e
  obtain ⟨z,g,x,y,q,p⟩ := w (10*n/199) (by omega)
  exact p (restriction e rfl g q)
end
end OMA.A274721.WaveBox

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem extract (e : (J^n*c).im= -1) (g : k≤n)
    (p : X=(star J)^k*Y) :
    ∃ w : ℤ, (17:ℤ)^k*w=(J^n*c).re*X.re+X.im := by
  refine ⟨(Y*(J^(n-k)*c)).re,?_⟩
  have b : X*(J^n*c)=((17^k:ℤ):GaussianInt)*(Y*(J^(n-k)*c)) := by
    rw [p,← PowerPair.take_left g c,mul_mul_mul_comm,mul_comm ((star J)^k),
      ← star_pow,PowerPair.power_norm]
    norm_cast
  have q := congrArg Zsqrtd.re b
  rw [Trinomial.product_re e,Trinomial.linear] at q
  have y (z : ℤ) (T : GaussianInt) : ((z:GaussianInt)*T).re = z*T.re := by simp
  rw [y] at q
  exact q.symm

def remainder (k : ℕ) (Y : GaussianInt) (w : ℤ) := Y-I*J^k*(w:GaussianInt)

theorem residual (e : (J^n*c).im= -1) (g : k≤n)
    (p : X=(star J)^k*Y) (q : (17:ℤ)^k*w=(J^n*c).re*X.re+X.im) :
    remainder k Y w = (star J)^(n-k)*(star c*(-I)*(X.re:GaussianInt)) := by
  have b : X-I*((17^k*w:ℤ):GaussianInt)=star (J^n*c)*(-I)*(X.re:GaussianInt) := by
    rw [q]
    generalize J^n*c = T at e ⊢
    apply Zsqrtd.ext <;> simp [I,e]
  apply mul_left_cancel₀ (pow_ne_zero k (by decide : star J ≠ 0))
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le g,remainder,mul_sub,← p]
  rw [star_mul,star_pow,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at b
  have a : (17:GaussianInt)^k = (star J)^k*J^k := by
    rw [← mul_pow,show star J*J=17 by decide]
  rw [a] at b
  linear_combination b

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem add_basis (p : j≤d) (q : r≤k) :
    basis d j*basis k r=basis (d+k) (j+r) := by
  rw [basis,basis,basis,mul_mul_mul_comm,← pow_add,← pow_add,
    show d-j+(k-r)=d+k-(j+r) by omega]

theorem sub_basis (p : j≤d) (q : r≤k) (t : r≤j) :
    basis d j*star (basis k r)=basis (d+k) (j-r) := by
  rw [basis,basis,basis,star_mul,star_pow,star_pow,star_ofNat,
    show d+k-(j-r)=(d-j)+(k-r)+2*r by omega,pow_add,pow_mul,
    show (17:GaussianInt)^2=point*star point by decide,mul_pow,pow_add]
  have l : point^r*point^(j-r)=point^j := by rw [← pow_add,Nat.add_sub_of_le t]
  linear_combination -17^(d-j)*17^(k-r)*(star point)^r*l

def distance (j r : ℕ) := j-r+(r-j)

theorem diff_basis (p : j≤d) (q : r≤k) :
    (basis d j*star (basis k r)).re=(basis (d+k) (distance j r)).re := by
  rcases le_total j r with a|a
  · rw [distance,Nat.sub_eq_zero_of_le a,zero_add,add_comm d,← sub_basis q p a]
    generalize basis d j=X
    generalize basis k r=Y
    simp
    ring
  · rw [distance,Nat.sub_eq_zero_of_le a,add_zero,sub_basis p q a]

theorem double (X Y : GaussianInt) :
    (X*Y).re+(X*star Y).re=2*X.re*Y.re := by
  simp
  ring

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def lift (f : ℕ → ℤ) (i : ℕ) : GaussianInt := f i
def height (k : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range (k+1), |f i|

def spike (i : ℕ) (x : ℤ) (j : ℕ) := if i=j then x else 0
def split (j r : ℕ) (x : ℤ) := spike (j+r) x + spike (distance j r) x

open Trinomial (transform)

theorem as_eval (k : ℕ) (f : ℕ → ℤ) : eval k (lift f)=transform k f := rfl
theorem as_mass (k : ℕ) (f : ℕ → ℤ) : mass k (lift f)=height k f := by
  simp [mass,lift,weight,height]

theorem spike_eval (p : j≤k) (x : ℤ) :
    transform k (spike j x)=(x:GaussianInt)*basis k j := by
  simp [transform,spike,ite_mul,p]

theorem spike_height (p : j≤k) (x : ℤ) :
    height k (spike j x)=|x| := by
  simp [height,spike,apply_ite abs,p]

theorem transform_add (k : ℕ) (f g : ℕ → ℤ) :
    transform k (f+g)=transform k f+transform k g := by
  simp only [transform,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

theorem height_add (k : ℕ) (f g : ℕ → ℤ) :
    height k (f+g)≤height k f+height k g := by
  unfold height
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

theorem split_height (p : j≤d) (q : r≤k) (x y : ℤ) :
    height (d+k) (split j r (x*y)) ≤ 2 * |x| * |y| := by
  unfold split
  apply le_trans (height_add _ _ _)
  rw [spike_height (by omega),spike_height (by unfold distance;omega),abs_mul]
  exact le_of_eq (by ring)

theorem split_eval (p : j≤d) (q : r≤k) (x y : ℤ) :
    (transform (d+k) (split j r (x*y))).re =
      2*((x:GaussianInt)*basis d j).re*((y:GaussianInt)*basis k r).re := by
  have cast (w : ℤ) (Z : GaussianInt) : ((w:GaussianInt)*Z).re = w*Z.re := by simp
  rw [split,transform_add,spike_eval (by omega),spike_eval (by unfold distance;omega),
    Zsqrtd.re_add,cast,cast,cast,cast,← add_basis p q,← diff_basis p q,← mul_add,double]
  ring

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem exact_residual (p : Short n c) (g : k≤n) (b : X=(star J)^k*Y)
    (q : (17:ℤ)^k*w=(J^n*c).re*X.re+X.im) (f : X.re=2^l) :
    (star J)^(n-k) ∣ remainder k Y w ∧
    ¬(star J)^(n-k+1) ∣ remainder k Y w := by
  rw [residual p.1 g b q,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : star J≠0))]
  refine ⟨dvd_mul_right _ _,?_⟩
  have a : IsCoprime (star J) (-I) := ⟨0,I,by decide⟩
  have m : IsCoprime (star J) 2 := ⟨I,(-I)*2,by decide⟩
  rw [f,Int.cast_pow,Int.cast_ofNat]
  intro u
  have v := (((cofactor p).mul_right a).mul_right (m.pow_right (n:=l)))
  have y := v.dvd_of_dvd_mul_left (show star J ∣ star c*(-I)*2^l*1 by simpa using u)
  obtain ⟨z,e⟩ := y
  have t := congrArg (fun x : GaussianInt => x.norm) e
  simp only [Zsqrtd.norm_mul,show (star J).norm=17 by decide,show (1:GaussianInt).norm=1 by decide] at t
  omega

theorem unique {w' : ℤ} (p : (star J)^h ∣ remainder k Y w)
    (q : (star J)^h ∣ remainder k Y w') : (17:ℤ)^h ∣ w-w' := by
  have y : (star J)^h ∣ I*J^k*((w-w':ℤ):GaussianInt) := by
    convert dvd_sub q p using 1
    rw [Int.cast_sub,remainder,remainder]
    ring
  have a : IsCoprime (star J) I := ⟨0,-I,by decide⟩
  have z := ((a.mul_right (cop.symm.pow_right (n:=k))).pow_left (m:=h)).dvd_of_dvd_mul_left y
  apply WaveBox.real_dvd
  simpa only [map_pow,map_intCast,starRingEnd_apply,star_star] using map_dvd (starRingEnd GaussianInt) z

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
open Trinomial (transform)

theorem transform_sum (k : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℤ) :
    transform k (∑ i ∈ s, f i) = ∑ i ∈ s, transform k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [transform]
  | @insert i s p ih => rw [sum_insert p,sum_insert p,transform_add,ih]

theorem height_sum (k : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℤ) :
    height k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, height k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [height]
  | @insert i s p ih =>
    rw [sum_insert p,sum_insert p]
    exact (height_add _ _ _).trans (add_le_add le_rfl ih)

def product (d k : ℕ) (f g : ℕ → ℤ) :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (k+1), split i j (f i*g j)

theorem product_height (d k : ℕ) (f g : ℕ → ℤ) :
    height (d+k) (product d k f g) ≤ 2*height d f*height k g := by
  unfold product
  refine (height_sum _ _ _).trans ?_
  conv_rhs => rw [height,mul_sum,sum_mul]
  apply sum_le_sum
  intro i p
  refine (height_sum _ _ _).trans ?_
  conv_rhs => rw [height,mul_sum]
  exact sum_le_sum fun j q => split_height (by simpa using mem_range.mp p)
    (by simpa using mem_range.mp q) _ _

theorem product_real (d k : ℕ) (f g : ℕ → ℤ) :
    (transform (d+k) (product d k f g)).re=2*(transform d f).re*(transform k g).re := by
  simp only [product,transform_sum,sum_re]
  conv_rhs => rw [transform,sum_re,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i p
  conv_rhs => rw [transform,sum_re,mul_sum]
  exact sum_congr rfl fun j q => split_eval (by simpa using mem_range.mp p)
    (by simpa using mem_range.mp q) _ _

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def initialSum (k h : ℕ) (v : ℕ → GaussianInt) :=
  ∑ j ∈ range h, atom k 0 v j

theorem discard (p : h≤k+1) (v : ℕ → GaussianInt) :
    (star J)^h ∣ wave k 0 v-initialSum k h v := by
  unfold wave initialSum
  rw [← sum_sdiff (range_mono p),add_sub_cancel_right]
  apply dvd_sum
  intro i w
  simp only [mem_sdiff,mem_range] at w
  unfold atom
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem initialSum_iff (p : h≤k+1) :
    (star J)^h ∣ remainder k (wave k 0 v) w ↔
    (star J)^h ∣ remainder k (initialSum k h v) w := by
  have a : remainder k (wave k 0 v) w=wave k 0 v-initialSum k h v+remainder k (initialSum k h v) w := by
    unfold remainder
    ring
  rw [a,dvd_add_right (discard p v)]

theorem short_unique {w' B : ℤ} (p : (star J)^h ∣ remainder k Y w)
    (q : (star J)^h ∣ remainder k Y w') (a : |w| ≤ B) (b : |w'| ≤ B)
    (g : 2*B<17^h) : w=w' := by
  have f := unique p q
  by_contra ne
  have e := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) (show (17:ℤ)^h ∣ |w-w'| by
    rcases le_total 0 (w-w') with z|z
    · rwa [abs_of_nonneg z]
    · rwa [abs_of_nonpos z,dvd_neg])
  have l := abs_sub w w'
  omega

theorem eval_wave (k : ℕ) (v : ℕ → GaussianInt) : eval k v=(star J)^k*wave k 0 v := by
  simpa [raw,coeff,eval] using factor k 0 v

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
open OMA.A274721.Balanced (data)
open Trinomial (transform)

theorem zero_cap (d : ℕ) : |data d 1 0| ≤ 1+8*(d:ℤ) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0<(17:ℤ)^d)
  have p := Balanced.constant_bound d 1
  have q : 1 ≤ (17:ℤ)^d := one_le_pow₀ (by norm_num)
  rw [abs_one] at p
  linarith

theorem seed_height (d : ℕ) : height d (data d 1) ≤ 1+16*(d:ℤ) := by
  unfold height
  rw [sum_range_succ']
  have b : ∑ i ∈ range d, |data d 1 (i+1)| ≤ ∑ _i ∈ range d, (8:ℤ) :=
    sum_le_sum fun i p => Balanced.data_cap _ (by omega) (mem_range.mp p)
  simp only [sum_const,card_range,nsmul_eq_mul] at b
  linarith [zero_cap d]

def power (d : ℕ) : ℕ → ℕ → ℤ
  | 0 => data d 1
  | l+1 => product (d*(l+1)) d (power d l) (data d 1)

theorem power_real (d l : ℕ) :
    (transform (d*(l+1)) (power d l)).re = 2^l := by
  induction l with
  | zero => simp [power,Balanced.real]
  | succ l ih =>
    rw [power,Nat.mul_succ,product_real,Balanced.real,ih,pow_succ']
    ring

theorem nonneg (k : ℕ) (f : ℕ → ℤ) : 0≤height k f := sum_nonneg fun _ _ => abs_nonneg _

theorem power_height (p : 1 ≤ d) (l : ℕ) :
    height (d*(l+1)) (power d l) ≤ (34*(d:ℤ))^(l+1) := by
  have b : height d (data d 1) ≤ 17*(d:ℤ) := by have := seed_height d;omega
  induction l with
  | zero => rw [power,zero_add,mul_one,pow_one];omega
  | succ l ih =>
    rw [power,Nat.mul_succ]
    refine (product_height _ _ _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ih (by decide)) b (nonneg _ _) (by positivity)).trans ?_
    rw [pow_succ _ (l+1)]
    exact le_of_eq (by ring)

def blocks (t : ℕ) := lift (power t (t-1))

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem room (p : 3*n≤5*k) (q : 6*t≤k) (a : 0<k) :
    (5:ℤ)^n*2^t < 17^k := by
  by_contra! bad
  have v := pow_le_pow_left₀ (by positivity) bad 6
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at v
  have w : (5:ℤ)^(n*6)*2^(t*6) < 17^(k*6) := by
    calc
      _ ≤ (5:ℤ)^(10*k)*2^k := by
        exact mul_le_mul (pow_le_pow_right₀ (by decide) (by omega))
          (pow_le_pow_right₀ (by decide) (by omega)) (by positivity) (by positivity)
      _ < _ := by
        rw [pow_mul,← mul_pow,mul_comm k,pow_mul]
        exact pow_lt_pow_left₀ (by decide) (by decide) a.ne'
  exact w.not_ge v

theorem small_value (p : Short n c) (g : 1<n) (q : 3*n≤5*k)
    (r : 6*t≤k) (b : (eval k u).re=2^t)
    (f : (17:ℤ)^k*w=(J^n*c).re*(eval k u).re+(eval k u).im) :
    |w| ≤ mass k u := by
  have i : |(J^n*c).re| ≤ (5:ℤ)^n :=
    (Trinomial.real_bound p).le.trans (by exact_mod_cast (limit_spec g).1.le : (limit5 n:ℤ) ≤ (5:ℤ)^n)
  have l := (mul_le_mul_of_nonneg_right i (by positivity : (0:ℤ) ≤ 2^t)).trans_lt
    (room q r (by omega))
  have v := abs_add_le ((J^n*c).re*(eval k u).re) (eval k u).im
  rw [← f,abs_mul,abs_mul,b,abs_of_pos (by positivity : (0:ℤ)<17^k),
    abs_of_pos (by positivity : (0:ℤ)<2^t)] at v
  by_contra! bad
  have a := mul_le_mul_of_nonneg_left (show mass k u + 1 ≤ |w| by omega)
    (by positivity : (0:ℤ)≤17^k)
  linarith only [v,l,a,estimate k u]

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def depth (t : ℕ) := t*(Nat.log 17 (34*t)+1)+1
def cap (t : ℕ) := (34*(t:ℤ))^t

theorem depth_large (t : ℕ) : 2*cap t < (17:ℤ)^depth t := by
  have h : (34*(t:ℤ)) ≤ 17^(Nat.log 17 (34*t)+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<17) (34*t)).le
  rw [depth,pow_succ,mul_comm t,pow_mul,cap]
  rw [mul_comm (2:ℤ)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h t) (by norm_num : (0:ℤ)≤2)) ?_
  exact mul_lt_mul_of_pos_left (by decide) (by positivity)

theorem ten (a : 10≤t) : 340*(t+1)<17^t := by
  induction t,a using Nat.le_induction with
  | base => decide
  | succ t a ih => rw [pow_succ];omega

theorem depth_small (a : 100≤t) : 10*depth t ≤ t*t+10 := by
  have y : 34*t < 17^(t/10) := lt_of_le_of_lt (by omega) (ten (by omega))
  have b := Nat.log_lt_of_lt_pow (by omega) y
  unfold depth
  nlinarith [Nat.mul_le_mul_left t (show 10*(Nat.log 17 (34*t)+1)≤t by omega)]

theorem size (a : 1≤t) :
    mass (t*t) (blocks t) ≤ cap t ∧ (eval (t*t) (blocks t)).re=2^(t-1) := by
  rw [blocks,as_mass,as_eval,cap]
  have g := power_height a (t-1)
  have h := power_real t (t-1)
  rw [Nat.sub_add_cancel a] at g h
  exact ⟨g,h⟩

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
structure Covers (t n : ℕ) : Prop where
  start : 100≤t
  lower : t*t+depth t≤n
  upper : 3*n≤5*(t*t)

def Fits (t : ℕ) (w : ℤ) :=
  |w| ≤ cap t ∧ (star J)^depth t ∣ remainder (t*t) (initialSum (t*t) (depth t) (blocks t)) w

def Precise (t n : ℕ) (w : ℤ) :=
  Fits t w ∧ (star J)^(n-t*t) ∣ remainder (t*t) (wave (t*t) 0 (blocks t)) w ∧
    ¬(star J)^(n-t*t+1) ∣ remainder (t*t) (wave (t*t) 0 (blocks t)) w

theorem at_most (p : Fits t x) (q : Fits t w) : x=w :=
  short_unique p.2 q.2 p.1 q.1 (depth_large t)

theorem require (e : Exception n) (p : Covers t n) :
    ∃ w, Precise t n w := by
  obtain ⟨c,u⟩ := (criterion e.1).mp e
  have b := p.start
  have g := p.lower
  have a := eval_wave (t*t) (blocks t)
  have f := size (show 1≤t by omega)
  obtain ⟨w,q⟩ := extract u.1 (by omega : t*t≤n) a
  have r := exact_residual u (by omega : t*t≤n) a q f.2
  refine ⟨w,⟨?_,?_⟩,r⟩
  · have m : 6*(t-1)≤t*t := Nat.mul_le_mul (by omega) (by omega)
    exact (small_value u e.1 p.upper m f.2 q).trans f.1
  · have d := depth_small b
    apply (initialSum_iff (by omega : depth t≤t*t+1)).mp
    exact (pow_dvd_pow _ (by omega : depth t ≤ n-t*t)).trans r.1

theorem same_level (p : Covers t n) (q : Covers t m) (a : Precise t n x)
    (b : Precise t m w) : n=m := by
  have i := p.lower
  have j := q.lower
  obtain rfl := at_most a.1 b.1
  rcases lt_trichotomy n m with l|l|l
  · exact False.elim (a.2.2 ((pow_dvd_pow _ (by omega : n-t*t+1 ≤ m-t*t)).trans b.2.1))
  · exact l
  · exact False.elim (b.2.2 ((pow_dvd_pow _ (by omega : m-t*t+1 ≤ n-t*t)).trans a.2.1))

end
end OMA.A274721.BlockTest

namespace OMA.A274721.BlockTest
noncomputable section
open GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def base (n : ℕ) := Nat.sqrt (4*n/5)

theorem high (p : 105000000<n) : 9000≤base n :=
  Nat.le_sqrt.mpr (by omega)

theorem around (n : ℕ) :
    5*(base n*base n) ≤ 4*n ∧ 4*n < 5*((base n+1)*(base n+1)) := by
  unfold base
  have := Nat.sqrt_le (4*n/5)
  have h := Nat.lt_succ_sqrt (4*n/5)
  simp only [Nat.succ_eq_add_one] at h
  omega

theorem interval (p : 105000000<n) (q : 9*base n ≤ 10*t) (r : t ≤ base n) :
    Covers t n := by
  have b := high p
  obtain ⟨a,u⟩ := around n
  have z : 100 ≤ t := by omega
  refine ⟨z,?_,?_⟩
  · have f := depth_small z
    have g := Nat.mul_le_mul r r
    omega
  · nlinarith only [Nat.mul_le_mul q q,u,show 9000≤base n from b,
      Nat.mul_le_mul_right (base n) b]

theorem band (e : Exception n) : 9000 ≤ base n ∧
    ∀ t, 9*base n ≤ 10*t → t ≤ base n → ∃ w, Precise t n w :=
  ⟨high (exception_large e), fun _ p q => require e (interval (exception_large e) p q)⟩

theorem from_band (u : ∀ d : ℕ, 9000≤d → ∃ t, 9*d ≤ 10*t ∧ t ≤ d ∧ ∀ w, ¬Fits t w) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  obtain ⟨a,b⟩ := band (n:=n) ⟨hn,bad⟩
  obtain ⟨t,p,q,r⟩ := u _ a
  obtain ⟨w,v⟩ := b t p q
  exact r w v.1

end
end OMA.A274721.BlockTest

namespace OMA.A274721.SideTest
noncomputable section
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
open OMA.A274721.Balanced (data)
open Trinomial (transform)
def scale (t : ℕ) : ℤ := 68*t+1
def modulus (t : ℕ) : ℤ := scale t ^ t

theorem scale_pos (t : ℕ) : 0<scale t := by unfold scale;omega

theorem coprime (t : ℕ) : IsCoprime (17:ℤ) (scale t) := by
  refine ⟨-4*t,1,?_⟩
  unfold scale
  ring

theorem scale_le (p : 4≤t) : scale t ≤ 17^t := by
  induction t,p using Nat.le_induction with
  | base => decide
  | succ t p ih =>
    unfold scale at *
    rw [pow_succ]
    push_cast
    omega

theorem zero (p : 4≤t) : |data t (scale t) 0| ≤ 1+8*(t:ℤ) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0<(17:ℤ)^t)
  have a := Balanced.constant_bound t (scale t)
  rw [abs_of_pos (scale_pos _)] at a
  linarith [scale_le p]

theorem initial (p : 4≤t) : height t (data t (scale t)) ≤ 17*(t:ℤ) := by
  unfold height
  rw [sum_range_succ']
  have b : ∑ i ∈ range t, |data t (scale t) (i+1)| ≤ ∑ _i ∈ range t, (8:ℤ) :=
    sum_le_sum fun i q => Balanced.data_cap _ (by omega) (mem_range.mp q)
  simp only [sum_const,card_range,nsmul_eq_mul] at b
  have := zero p
  omega

def seq (t : ℕ) : ℕ → ℕ → ℤ
  | 0 => data t (scale t)
  | l+1 => product (t*(l+1)) t (seq t l) (data t (scale t))

theorem seq_real (t l : ℕ) :
    (transform (t*(l+1)) (seq t l)).re = 2^l * scale t ^ (l+1) := by
  induction l with
  | zero => simp [seq,Balanced.real]
  | succ l ih =>
    rw [seq,Nat.mul_succ,product_real,Balanced.real,ih,pow_succ',pow_succ _ (l+1)]
    ring

end
end OMA.A274721.SideTest

namespace OMA.A274721.SideTest
noncomputable section
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem seq_height (p : 4≤t) (l : ℕ) :
    height (t*(l+1)) (seq t l) ≤ (34*(t:ℤ))^(l+1) := by
  have b := initial p
  induction l with
  | zero => rw [seq,zero_add,mul_one,pow_one];omega
  | succ l ih =>
    rw [seq,Nat.mul_succ]
    refine (product_height _ _ _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ih (by decide)) b
      (BlockTest.nonneg _ _) (by positivity)).trans ?_
    rw [pow_succ _ (l+1)]
    exact le_of_eq (by ring)

def terms (t : ℕ) := lift (seq t (t-1))
def signal (t : ℕ) := (eval (t*t) (terms t)).im

theorem bounds (p : 4≤t) :
    mass (t*t) (terms t) ≤ cap t ∧ (eval (t*t) (terms t)).re=2^(t-1)*modulus t := by
  rw [terms,as_mass,as_eval,cap,modulus]
  have g := seq_height p (t-1)
  have h := seq_real t (t-1)
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at g h
  exact ⟨g,h⟩

theorem exp (p : 20≤t) : 816*((t:ℤ)+1)+2 ≤ 2^t := by
  induction t,p using Nat.le_induction with
  | base => decide
  | succ t p ih =>
    rw [pow_succ]
    push_cast
    omega

theorem amount (p : 120≤t) : 2 * scale t ≤ 2^(t/6) := by
  unfold scale
  have f := exp (show 20≤t/6 by omega)
  omega

theorem gap (p : 1≤t) : 2*cap t < modulus t := by
  unfold cap modulus
  have h : (2:ℤ) ≤ 2^t := le_self_pow₀ (by decide) (by omega)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← mul_pow]
  apply pow_lt_pow_left₀ _ (by positivity) (by omega)
  unfold scale
  omega

end
end OMA.A274721.SideTest

namespace OMA.A274721.SideTest
noncomputable section
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem price (p : 120≤t) (r : 3*n≤5*(t*t)) : (5:ℤ)^n*(2^(t-1)*modulus t)<17^(t*t) := by
  have b : 2^(t-1)*modulus t ≤ (2:ℤ)^((t/6)*t) := by
    rw [modulus,pow_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ)≤2)
      (Nat.sub_le t 1)) (pow_nonneg (scale_pos t).le t)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by decide) (scale_pos t).le) (amount p) _
  refine (mul_le_mul_of_nonneg_left b (by positivity : (0:ℤ)≤5^n)).trans_lt ?_
  exact room r (by rw [← mul_assoc,mul_comm 6]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    (Nat.mul_pos (by omega) (by omega))

def Test (t : ℕ) (w : ℤ) :=
  |w| ≤ cap t ∧ (17:ℤ)^(t*t)*w ≡ signal t [ZMOD modulus t]

def Check (t h : ℕ) (w : ℤ) :=
  (star J)^h ∣ remainder (t*t) (initialSum (t*t) h (terms t)) w

theorem test (p : Short n c) (g : 1<n) (b : 120≤t) (r : 3*n≤5*(t*t))
    (f : (17:ℤ)^(t*t)*w=(J^n*c).re*(eval (t*t) (terms t)).re+signal t) :
    Test t w := by
  have a := bounds (show 4≤t by omega)
  rw [a.2] at f
  have y := scale_pos t
  have u : 0 < modulus t := pow_pos y _
  have i : |(J^n*c).re| ≤ (5:ℤ)^n :=
    (Trinomial.real_bound p).le.trans (by exact_mod_cast (limit_spec g).1.le : (limit5 n:ℤ) ≤ (5:ℤ)^n)
  have l := (mul_le_mul_of_nonneg_right i
    (by positivity : (0:ℤ) ≤ 2^(t-1)*modulus t)).trans_lt (price b r)
  constructor
  · have v := abs_add_le ((J^n*c).re*(2^(t-1)*modulus t)) (signal t)
    rw [← f,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℤ)<17^(t*t)),
      abs_of_pos (by positivity : (0:ℤ)<2^(t-1)*modulus t)] at v
    refine le_trans ?_ a.1
    by_contra! bad
    have d := mul_le_mul_of_nonneg_left (show mass (t*t) (terms t) + 1 ≤ |w| by omega)
      (by positivity : (0:ℤ)≤17^(t*t))
    unfold signal at v
    linarith only [v,l,d,estimate (t*t) (terms t)]
  · rw [f,Int.modEq_iff_dvd]
    exact ⟨-(J^n*c).re*2^(t-1),by ring⟩

end
end OMA.A274721.SideTest

namespace OMA.A274721.SideTest
noncomputable section
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem at_most (p : 1≤t) (a : Test t x) (b : Test t w) : x=w := by
  have y := (b.2.trans a.2.symm)
  rw [Int.modEq_iff_dvd,← mul_sub] at y
  have f := ((coprime t).symm.pow (m:=t) (n:=t*t)).dvd_of_dvd_mul_left y
  have g := gap p
  have v := a.1
  have z := b.1
  by_contra ne
  have e := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne))
    (show modulus t ∣ |x-w| by
      rcases le_total 0 (x-w) with u|u
      · rw [abs_of_nonneg u];exact f
      · rw [abs_of_nonpos u,dvd_neg];exact f)
  have l := abs_sub x w
  omega

theorem cuts (e : Exception n) (p : 120≤t) (b : t*t≤n) (r : 3*n≤5*(t*t)) :
    ∃ w, Test t w ∧ ∀ h, h ≤ t*t+1 → t*t+h≤n → Check t h w := by
  obtain ⟨c,u⟩ := (criterion e.1).mp e
  have a := eval_wave (t*t) (terms t)
  obtain ⟨w,q⟩ := extract u.1 b a
  refine ⟨w,test u e.1 p r q,?_⟩
  intro h g l
  apply (initialSum_iff g).mp
  rw [residual u.1 b a q]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem together (e : Exception n) (p : 9*base n≤10*t) (q : t≤base n) :
    ∃ w, Test t w ∧ Check t (depth t) w := by
  have a := high (exception_large e)
  have b := interval (exception_large e) p q
  have x := b.lower
  obtain ⟨w,g,j⟩ := cuts e (by omega : 120≤t) (by omega) b.upper
  refine ⟨w,g,j _ ?_ x⟩
  have := depth_small b.start
  omega

end
end OMA.A274721.SideTest

namespace OMA.A274721.SideTest
noncomputable section
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def Mixed (t j h : ℕ) (w : ℤ) :=
  |w| ≤ cap t ∧ (17:ℤ)^(t*t)*w ≡ signal t [ZMOD scale t ^ j] ∧ Check t h w

theorem mixed (e : Exception n) (a : 9*base n≤10*t) (b : t≤base n)
    (g : j≤t) (p : h≤depth t) : ∃ w, Mixed t j h w := by
  have m := high (exception_large e)
  have r := interval (exception_large e) a b
  have l := r.lower
  have y := depth_small r.start
  obtain ⟨w,q,u⟩ := cuts e (by omega : 120≤t) (by omega) r.upper
  refine ⟨w,q.1,?_,u h (by omega) (by omega)⟩
  exact Int.ModEq.of_dvd (pow_dvd_pow _ g) q.2

theorem unique_mixed (p : Mixed t j h x) (q : Mixed t j h w)
    (a : 2*cap t < scale t^j*17^h) : x=w := by
  have y := (q.2.1.trans p.2.1.symm)
  rw [Int.modEq_iff_dvd,← mul_sub] at y
  have f := ((coprime t).symm.pow (m:=j) (n:=t*t)).dvd_of_dvd_mul_left y
  have g := BlockTest.unique p.2.2 q.2.2
  have z : scale t^j*17^h ∣ x-w := by
    obtain ⟨r,s⟩ := f
    rw [s] at g ⊢
    exact mul_dvd_mul_left _ (((coprime t).pow (m:=h) (n:=j)).dvd_of_dvd_mul_left g)
  by_contra ne
  have b := p.1
  have c := q.1
  have d := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne))
    (show scale t^j*17^h ∣ |x-w| by
      rcases le_total 0 (x-w) with u|u
      · rwa [abs_of_nonneg u]
      · rwa [abs_of_nonpos u,dvd_neg])
  have l := abs_sub x w
  omega

theorem from_pair (p : ∀ d : ℕ, 9000≤d → ∃ t, 9*d≤10*t ∧ t≤d ∧
    ∀ w, Test t w → ¬ Check t (depth t) w) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨t,q,r,f⟩ := p _ (high (exception_large e))
  obtain ⟨w,u,v⟩ := together e q r
  exact f w u v

end
end OMA.A274721.SideTest

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def seed : ℕ → ℤ
  | 0 => 1
  | 1 => -2
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | _ => 0

def row : ℕ → ℕ → ℤ
  | 0 => spike 0 1
  | m+1 => product (4*m) 4 (row m) seed

def V (m : ℕ) := transform (4*m) (row m)
def D (m : ℕ) := (V m).im
def P : ℤ := 83521

theorem value : transform 4 seed=⟨25,-147885⟩ := by decide +kernel
theorem cost : height 4 seed=6 := by decide +kernel
theorem scale : P=17^4 := by decide
theorem coprime : IsCoprime P 50 := by rw [Int.isCoprime_iff_nat_coprime];decide

theorem real (m : ℕ) : (V m).re=50^m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    unfold V at *
    rw [row,Nat.mul_succ,product_real,value,ih,pow_succ]
    change 2*50^m*25=_
    ring

theorem bound (m : ℕ) : height (4*m) (row m) ≤ 12^m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [row,Nat.mul_succ]
    apply le_trans (product_height _ _ _ _)
    rw [cost,pow_succ]
    linarith

theorem estimate (m : ℕ) : |D m| ≤ P^m*12^m := by
  have b := GaussWave.estimate (4*m) (lift (row m))
  rw [as_eval,as_mass,pow_mul,← scale] at b
  exact b.trans (mul_le_mul_of_nonneg_left (bound m) (by unfold P;positivity))

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def corr (j r : ℕ) : ℤ := if j<r then 2*(basis 4 (r-j)).im else 0

theorem reflect (a : j≤k) (b : r≤4) :
    (basis (k+4) (distance j r)).im =
      (basis k j*star (basis 4 r)).im + 17^k*corr j r := by
  rcases lt_or_ge j r with q|q
  · rw [distance,Nat.sub_eq_zero_of_le q.le,zero_add,corr,if_pos q]
    have p : basis k j*star (basis 4 r)=star (basis (k+4) (r-j)) := by
      rw [add_comm k,← sub_basis b a q.le,star_mul,star_star]
    have h : basis (k+4) (r-j)=((17^k:ℤ):GaussianInt)*basis 4 (r-j) := by
      rw [basis,basis,show k+4-(r-j)=k+(4-(r-j)) by omega,pow_add,
        Int.cast_pow,Int.cast_ofNat,mul_assoc]
    rw [p,h]
    have t (x : ℤ) (Z : GaussianInt) : ((x:GaussianInt)*Z).im = x*Z.im := by simp
    have w (Z : GaussianInt) : (star Z).im = -Z.im := by simp
    rw [w,t]
    ring
  · rw [distance,Nat.sub_eq_zero_of_le q,add_zero,corr,if_neg (by omega),mul_zero,
      add_zero,sub_basis a b q]

theorem double_im (X Y : GaussianInt) :
    (X*Y).im+(X*star Y).im=2*X.im*Y.re := by simp;ring

theorem split_im (a : j≤k) (b : r≤4) (x y : ℤ) :
    (transform (k+4) (BlockTest.split j r (x*y))).im =
      2*((x:GaussianInt)*basis k j).im*((y:GaussianInt)*basis 4 r).re +
      17^k*(x*(y*corr j r)) := by
  have im (w : ℤ) (Z : GaussianInt) : ((w:GaussianInt)*Z).im = w*Z.im := by simp
  have re (w : ℤ) (Z : GaussianInt) : ((w:GaussianInt)*Z).re = w*Z.re := by simp
  rw [BlockTest.split,transform_add,spike_eval (by omega),spike_eval (by unfold distance;omega),
    Zsqrtd.im_add,im,im,im,re,← add_basis a b,reflect a b]
  linear_combination x*y*double_im (basis k j) (basis 4 r)

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def coef (j : ℕ) := ∑ r ∈ range 5, seed r*corr j r
def offset (k : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range (k+1), f i*coef i
def C (m : ℕ) := offset (4*m) (row m)

theorem combine (k : ℕ) (f : ℕ → ℤ) :
    (transform (k+4) (product k 4 f seed)).im =
      2*(transform k f).im*(transform 4 seed).re + 17^k*offset k f := by
  simp only [BlockTest.product,transform_sum,sum_im]
  conv_rhs => rw [transform,sum_im,mul_sum,sum_mul,offset,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i p
  rw [transform,sum_re,mul_sum,coef,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j q => split_im (by simpa using mem_range.mp p)
    (by have := mem_range.mp q;omega) _ _

theorem next (m : ℕ) : D (m+1)=50*D m+P^m*C m := by
  rw [D,V,row,Nat.mul_succ,combine,value,D,V,scale,pow_mul,C]
  change 2*_*(25:ℤ)+_=_
  ring

theorem zero (q : 4≤j) : coef j=0 := by
  unfold coef
  apply sum_eq_zero
  intro i p
  have := mem_range.mp p
  rw [corr,if_neg (by omega),mul_zero]

theorem numbers :
    coef 0= -295770 ∧ coef 1=8160 ∧ coef 2=8670 ∧ coef 3= -147390 := by
  decide +kernel

theorem four (m : ℕ) : C m= -295770*row m 0+8160*row m 1+8670*row m 2-147390*row m 3 := by
  cases m with
  | zero => decide +kernel
  | succ m =>
    have q : C (m+1) = ∑ i ∈ range 4, row (m+1) i*coef i := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i _ h
      rw [zero (by simp at h;omega),mul_zero]
    obtain ⟨a,b,c,d⟩ := numbers
    rw [q]
    simp only [sum_range_succ,sum_range_zero,a,b,c,d]
    ring

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def inv (m : ℕ) := (P^m).gcdA (50^m)
def W (m : ℕ) := (inv m*D m).bmod (50^m)
def root (m : ℕ) := (P^m*W m-D m)/50^m

theorem inverse (m : ℕ) : P^m*inv m ≡ 1 [ZMOD 50^m] := by
  have g := Int.gcd_eq_gcd_ab (P^m) (50^m)
  rw [Int.isCoprime_iff_gcd_eq_one.mp (coprime.pow (m:=m) (n:=m)),Int.natCast_one] at g
  exact Int.modEq_iff_dvd.mpr ⟨(P^m).gcdB (50^m),by unfold inv;linear_combination g⟩

theorem representative (m : ℕ) : W m ≡ inv m*D m [ZMOD 50^m] := by
  have b : W m ≡ inv m*D m [ZMOD ((50:ℕ)^m:ℤ)] := Int.bmod_emod
  exact_mod_cast b

theorem congruent (m : ℕ) : P^m*W m ≡ D m [ZMOD 50^m] := by
  calc
    _ ≡ P^m*(inv m*D m) [ZMOD 50^m] := (representative m).mul_left _
    _ = P^m*inv m*D m := by ring
    _ ≡ 1*D m [ZMOD 50^m] := (inverse m).mul_right _
    _ = _ := one_mul _

theorem equation (m : ℕ) : P^m*W m=50^m*root m+D m := by
  have g := Int.modEq_iff_dvd.mp (congruent m).symm
  rw [root,Int.mul_ediv_cancel' g,sub_add_cancel]

theorem choose (b : P^m*x ≡ D m [ZMOD 50^m]) (a : 2 * |x| < 50^m) : W m=x := by
  have g : inv m*D m ≡ x [ZMOD 50^m] := by
    calc
      _ ≡ inv m*(P^m*x) [ZMOD 50^m] := b.symm.mul_left _
      _ = P^m*inv m*x := by ring
      _ ≡ 1*x [ZMOD 50^m] := (inverse m).mul_right _
      _ = _ := one_mul _
  have q := Seventh.center_eq g (by rwa [abs_of_pos (by positivity : (0:ℤ)<50^m)])
  simpa [W] using q

theorem half (m : ℕ) : 2 * |W m| ≤ 50^m := by
  have a := Int.le_bmod (x:=inv m*D m) (by positivity : (0:ℕ)<50^m)
  have b := Int.bmod_lt (x:=inv m*D m) (by positivity : (0:ℕ)<50^m)
  rw [W,abs_eq_max_neg,show (50:ℤ)^m=(((50:ℕ)^m):ℤ) by norm_cast]
  omega

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def Range (m n : ℕ) := 0 < m ∧ 4*m ≤ n ∧ 2*n ≤ 9*m

theorem room (a : Range m n) : (5:ℤ)^n * 50^m < P^m := by
  obtain ⟨p,_,q⟩ := a
  by_contra! bad
  have g := pow_le_pow_left₀ (by unfold P;positivity) bad 2
  rw [mul_pow,← pow_mul 5,mul_comm n] at g
  have v := g.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by decide : (1:ℤ)≤5) q) (by positivity))
  rw [← pow_mul P,mul_comm m,pow_mul,pow_mul 5,← pow_mul 50,mul_comm m,pow_mul 50,
    ← mul_pow] at v
  exact (pow_lt_pow_left₀ (by decide : (5:ℤ)^9*50^2<P^2) (by decide) p.ne').not_ge v

theorem below (a : 0 < m) : 2 * (12:ℤ)^m < 50^m := by
  have q : (2:ℤ) ≤ 2^m := le_self_pow₀ (by decide) a.ne'
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right q (by positivity))
  rw [← mul_pow]
  exact pow_lt_pow_left₀ (by decide) (by decide) a.ne'

theorem short (b : Short n c) (q : 1<n) (a : Range m n) :
    ∃ w : ℤ, P^m*w=50^m*(J^n*c).re+D m ∧ |w| ≤ 12^m := by
  have u := eval_wave (4*m) (lift (row m))
  rw [as_eval] at u
  obtain ⟨w,g⟩ := extract b.1 a.2.1 u
  change (17:ℤ)^(4*m)*w=(J^n*c).re*(V m).re+D m at g
  rw [pow_mul,← scale,real,mul_comm (J^n*c).re] at g
  refine ⟨w,g,?_⟩
  have i : |(J^n*c).re| ≤ (5:ℤ)^n :=
    (Trinomial.real_bound b).le.trans (by exact_mod_cast (limit_spec q).1.le : (limit5 n:ℤ) ≤ (5:ℤ)^n)
  have y : 0<P^m := by unfold P;positivity
  have l := (mul_le_mul_of_nonneg_right i
    (by positivity : (0:ℤ)≤50^m)).trans_lt (room a)
  rw [mul_comm] at l
  have h := abs_add_le (50^m*(J^n*c).re) (D m)
  rw [← g,abs_mul,abs_mul,abs_of_pos y,abs_of_pos (by positivity : (0:ℤ)<50^m)] at h
  by_contra! bad
  linarith only [h,l,estimate m,mul_le_mul_of_nonneg_left
    (show (12:ℤ)^m + 1 ≤ |w| by omega) y.le]

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def span (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => 50*span m j+P^j*C (m+j)

theorem advance (m j : ℕ) :
    D (m+j)=50^j*D m+P^m*span m j := by
  induction j with
  | zero => simp [span]
  | succ j ih =>
    rw [← add_assoc,next,ih,pow_add,span,pow_succ]
    ring

theorem cancel (m j : ℕ) :
    P^m*(P^j*W (m+j)-(50^j*W m+span m j)) =
      50^(m+j)*(root (m+j)-root m) := by
  have u := equation (m+j)
  rw [advance,pow_add,pow_add] at u
  rw [pow_add]
  linear_combination u-50^j*equation m

theorem jump (m j : ℕ) : P^m ∣ root (m+j)-root m := by
  apply (coprime.pow (m:=m) (n:=m+j)).dvd_of_dvd_mul_left
  exact ⟨_,(cancel m j).symm⟩

theorem back (m j : ℕ) : 50^j ∣ P^j*W (m+j)-span m j := by
  apply ((coprime.symm).pow (m:=j) (n:=m)).dvd_of_dvd_mul_left
  rw [mul_sub]
  refine ⟨(50:ℤ)^m*root (m+j)+D m,?_⟩
  have h := equation (m+j)
  rw [advance,pow_add,pow_add] at h
  linear_combination h

def carry (m : ℕ) := (root (m+1)-root m)/P^m

theorem carry_eq (m : ℕ) : root (m+1)-root m=P^m*carry m := by
  rw [carry,Int.mul_ediv_cancel' (jump m 1)]

theorem step (m : ℕ) :
    P*W (m+1)=50*W m+C m+50^(m+1)*carry m := by
  have a := cancel m 1
  rw [carry_eq,span,span,pow_zero,add_zero,pow_one,pow_one] at a
  apply mul_left_cancel₀ (show P^m≠0 by unfold P;positivity)
  linear_combination a

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem forced (b : Short n c) (q : 1<n) (a : Range m n) :
    |W m| ≤ 12^m ∧ root m=(J^n*c).re := by
  obtain ⟨x,g,r⟩ := short b q a
  have p : W m=x := by
    apply choose _ ((mul_le_mul_of_nonneg_left r (by decide : (0:ℤ)≤2)).trans_lt (below a.1))
    rw [g,Int.modEq_iff_dvd]
    exact ⟨-(J^n*c).re,by ring⟩
  refine ⟨p.symm ▸ r,?_⟩
  apply mul_left_cancel₀ (show (50:ℤ)^m ≠ 0 by positivity)
  rw [← p] at g
  linear_combination g-equation m

theorem uniform (e : Exception n) :
    ∃ x : ℤ, ∀ m, Range m n → |W m| ≤ 12^m ∧ root m=x := by
  obtain ⟨c,u⟩ := (criterion e.1).mp e
  exact ⟨_,fun _ a => forced u e.1 a⟩

theorem from_wide (p : ∀ n : ℕ, 105000000<n → ∃ m, Range m n ∧ 12^m < |W m|) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨m,a,t⟩ := p _ (exception_large e)
  obtain ⟨_,q⟩ := uniform e
  exact t.not_ge (q m a).1

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
theorem zero_carry (e : Exception n) (a : Range m n) (b : Range (m+1) n) :
    carry m=0 := by
  obtain ⟨x,q⟩ := uniform e
  rw [carry,(q m a).2,(q _ b).2,sub_self,Int.zero_ediv]

theorem propagate (e : Exception n) (a : Range m n) (b : Range (m+j) n) :
    P^j*W (m+j)=50^j*W m+span m j := by
  have u := cancel m j
  obtain ⟨x,q⟩ := uniform e
  rw [(q m a).2,(q _ b).2,sub_self,mul_zero] at u
  exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left (by unfold P;positivity))

def Local (m j l : ℕ) (x : ℤ) :=
  |x|≤12^m ∧ 50^j ∣ P^j*x-span (m-j) j ∧ P^l ∣ 50^l*x+span m l

theorem local_test (e : Exception n) (a : Range m n) (b : Range (m+l) n) (p : j ≤ m) :
    Local m j l (W m) := by
  obtain ⟨x,q⟩ := uniform e
  refine ⟨(q m a).1,?_,W (m+l),(propagate e a b).symm⟩
  simpa only [Nat.sub_add_cancel p] using back (m-j) j

theorem local_unique (a : Local m j l x) (b : Local m j l w)
    (h : 2*(12:ℤ)^m < 50^j*P^l) : x=w := by
  have v : 50^j ∣ x-w := by
    apply (coprime.symm.pow (m:=j) (n:=j)).dvd_of_dvd_mul_left
    convert dvd_sub a.2.1 b.2.1 using 1
    ring
  have u : P^l ∣ x-w := by
    apply (coprime.pow (m:=l) (n:=l)).dvd_of_dvd_mul_left
    convert dvd_sub a.2.2 b.2.2 using 1
    ring
  have y : 50^j*P^l ∣ x-w := by
    obtain ⟨r,z⟩ := v
    rw [z] at u ⊢
    exact mul_dvd_mul_left _ ((coprime.pow (m:=l) (n:=j)).dvd_of_dvd_mul_left u)
  by_contra ne
  have u := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne))
    (show 50^j*P^l ∣ |x-w| by
      rcases le_total 0 (x-w) with g|g
      · rwa [abs_of_nonneg g]
      · rwa [abs_of_nonpos g,dvd_neg])
  have := a.1
  have := b.1
  have := abs_sub x w
  omega

end
end OMA.A274721.Fifty

namespace OMA.A274721.Fifty
noncomputable section
open Trinomial (transform)
open BlockTest GaussWave Finset OMA.S_oeis_a274721
open WaveOrder (cop copI cop2 cofactor)
open Trinomial (basis point)
variable {n m k h j r s a d t l : ℕ} {x z w : ℤ} {X Y Z c : GaussianInt} {u v : ℕ → GaussianInt}
def Window (t : ℕ) := Local (50*t) (15*t) (6*t)

theorem window (e : Exception n) (a : 224*t ≤ n) (b : n ≤ 225*t) : Window t (W (50*t)) := by
  have := exception_large e
  exact local_test e ⟨by omega,by omega,by omega⟩
    ⟨by omega,by omega,by omega⟩ (by omega)

theorem span_cost (q : 0<t) : 2*(12:ℤ)^(50*t) < 50^(15*t)*P^(6*t) := by
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  have u : (2:ℤ) ≤ 2^t := le_self_pow₀ (by decide) q.ne'
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (by positivity))
  rw [← mul_pow]
  exact pow_lt_pow_left₀ (by decide +kernel) (by decide +kernel) q.ne'

theorem unique (p : 0<t) (a : Window t x) (b : Window t w) : x=w :=
  local_unique a b (span_cost p)

theorem from_window (p : ∀ n : ℕ, 105000000<n → ∃ t, 224*t≤n ∧ n≤225*t ∧ ∀ w, ¬Window t w) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨t,a,b,c⟩ := p n (exception_large e)
  exact c _ (window e a b)

theorem from_all (p : ∀ t : ℕ, 466666≤t → ∀ w, ¬Window t w) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨
    OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  apply from_window
  intro n h
  exact ⟨(n+224)/225,by omega,by omega,p _ (by omega)⟩

end
end OMA.A274721.Fifty
