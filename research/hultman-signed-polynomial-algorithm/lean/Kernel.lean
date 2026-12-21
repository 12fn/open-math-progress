import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A degree lowering operator for signed Hultman distributions.
All identities are over the integers, in three polynomial variables.
-/
noncomputable section
namespace Signed
open MvPolynomial Finset

set_option autoImplicit false
set_option maxHeartbeats 2000000
abbrev Idx := Fin 3
abbrev A := MvPolynomial Idx ℤ
def x : A := X 0
def y : A := X 1
def z : A := X 2
def R (j : ℕ) : A := x^j + y^j - 2 * z^j
def vals : List ℕ → A
  | [] => 1
  | j::p => R j * vals p

@[simp] lemma R_zero : R 0 = 0 := by unfold R; ring

-- Quotient by X_i - X_k with the remainder discarded.
def diag (i k : Idx) : A →ₐ[ℤ] A := rename (fun t => if t = i then k else t)

lemma existsQ (i k : Idx) (f : A) :
    ∃ q, (X i - X k) * q = f - diag i k f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [diag]⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a+b, by rw [mul_add, ha, hb, map_add]; ring⟩
  | mul_X f j hf =>
    obtain ⟨a, ha⟩ := hf
    rw [map_mul]
    by_cases h : j = i
    · subst j
      refine ⟨a * X i + diag i k f, ?_⟩
      rw [mul_add, ← mul_assoc, ha, show diag i k (X i) = X k by simp [diag]]
      ring
    · refine ⟨a * X j, ?_⟩
      rw [← mul_assoc, ha, show diag i k (X j) = X j by simp [diag, h]]
      ring

def Q (i k : Idx) (f : A) := (existsQ i k f).choose

lemma Q_spec (i k : Idx) (f : A) : (X i - X k) * Q i k f = f - diag i k f :=
  (existsQ i k f).choose_spec

lemma Q_eq {i k : Idx} (hne : i ≠ k) {f g : A}
    (h : (X i - X k) * g = f - diag i k f) : Q i k f = g :=
  mul_left_cancel₀ (sub_ne_zero.mpr (X_injective.ne hne)) ((Q_spec i k f).trans h.symm)

lemma Q_add {i k : Idx} (hne : i ≠ k) (f g : A) :
    Q i k (f + g) = Q i k f + Q i k g := by
  apply Q_eq hne
  rw [mul_add, Q_spec, Q_spec, map_add]
  ring

def N (i k : Idx) (u v f : A) : A :=
  v * X i * pderiv i f - u * X k * pderiv k f

def Good (f : A) : Prop :=
  diag 0 1 (N 0 1 1 1 f) = 0 ∧ diag 0 2 (N 0 2 1 (-2) f) = 0 ∧
  diag 1 2 (N 1 2 1 (-2) f) = 0

lemma N_mul (i k : Idx) (u v f g : A) :
    N i k u v (f*g) = N i k u v f * g + f * N i k u v g := by
  simp only [N, pderiv_mul]
  ring

lemma quotient_mul {i k : Idx} (hne : i ≠ k) (u v f g : A)
    (hf : diag i k (N i k u v f) = 0) (hg : diag i k (N i k u v g) = 0) :
    Q i k (N i k u v (f*g)) =
    Q i k (N i k u v f)*g + f*Q i k (N i k u v g) := by
  apply Q_eq hne
  rw [N_mul, map_add, map_mul, map_mul, hf, hg, mul_add, ← mul_assoc,
    Q_spec, mul_left_comm (X i - X k) f, Q_spec, hf, hg]
  ring

lemma good_mul {f g : A} (hf : Good f) (hg : Good g) : Good (f*g) := by
  obtain ⟨a,b,c⟩ := hf
  obtain ⟨d,e,l⟩ := hg
  simp [Good, N_mul, a,b,c,d,e,l]

@[simp] lemma deriv_two (i : Idx) : pderiv i (2 : A) = 0 := by
  simpa using (pderiv i : Derivation ℤ A A).map_natCast 2

lemma dx (n : ℕ) : pderiv 0 (R n) = n*x^(n-1) := by
  simp [R, x, y, z, pderiv_X]
lemma dy (n : ℕ) : pderiv 1 (R n) = n*y^(n-1) := by
  simp [R, x, y, z, pderiv_X]
lemma dz (n : ℕ) : pderiv 2 (R n) = -2*n*z^(n-1) := by
  simp [R, x, y, z, pderiv_X]
  ring

lemma power_step (a : A) (n : ℕ) : a * (n * a^(n-1)) = n*a^n := by
  cases n <;> simp [pow_succ]
  ring

lemma Nxy (n : ℕ) : N 0 1 1 1 (R n) = n*(x^n-y^n) := by
  change 1*x*pderiv 0 (R n) - 1*y*pderiv 1 (R n) = _
  rw [dx, dy, one_mul, one_mul, power_step, power_step]
  ring
lemma Nxz (n : ℕ) : N 0 2 1 (-2) (R n) = -2*n*(x^n-z^n) := by
  change -2*x*pderiv 0 (R n) - 1*z*pderiv 2 (R n) = _
  rw [dx, dz, mul_assoc (-2) x, power_step]
  linear_combination 2 * power_step z n
lemma Nyz (n : ℕ) : N 1 2 1 (-2) (R n) = -2*n*(y^n-z^n) := by
  change -2*y*pderiv 1 (R n) - 1*z*pderiv 2 (R n) = _
  rw [dy, dz, mul_assoc (-2) y, power_step]
  linear_combination 2 * power_step z n

lemma good_R (n : ℕ) : Good (R n) := by
  simp [Good, Nxy, Nxz, Nyz, diag, x, y, z]

lemma good_vals (p : List ℕ) : Good (vals p) := by
  induction p with
  | nil => simp [Good, N, vals]
  | cons j p ih => exact good_mul (good_R j) ih

-- The quotient operator on differences of powers.
def geom (a b : A) (n : ℕ) : A := ∑ i ∈ range n, a^i * b^(n-1-i)

lemma Q_power {i k : Idx} (hne : i ≠ k) (a : A) (n : ℕ) :
    Q i k (a * (X i ^ n - X k ^ n)) = a * geom (X i) (X k) n := by
  apply Q_eq hne
  rw [mul_left_comm, mul_comm (X i - X k), geom, geom_sum₂_mul]
  simp [diag, hne.symm]

def op (f : A) : A :=
  2*x*pderiv 0 (pderiv 0 f) + 2*y*pderiv 1 (pderiv 1 f) - z*pderiv 2 (pderiv 2 f)
  + pderiv 0 f + pderiv 1 f - 2*pderiv 2 f
  + 2*(Q 0 1 (N 0 1 1 1 f) + Q 0 2 (N 0 2 1 (-2) f) + Q 1 2 (N 1 2 1 (-2) f))

lemma N_add (i k : Idx) (u v f g : A) :
    N i k u v (f+g) = N i k u v f + N i k u v g := by
  simp only [N, map_add]; ring

def T : A →+ A := AddMonoidHom.mk' op (by
  intro f g
  simp only [op, map_add, N_add, Q_add (show (0:Idx) ≠ 1 by decide),
    Q_add (show (0:Idx) ≠ 2 by decide), Q_add (show (1:Idx) ≠ 2 by decide)]
  ring)

lemma T_mul {f g : A} (hf : Good f) (hg : Good g) :
    T (f*g) = T f*g + f*T g +
      4*x*pderiv 0 f*pderiv 0 g + 4*y*pderiv 1 f*pderiv 1 g - 2*z*pderiv 2 f*pderiv 2 g := by
  change op (f*g) = op f*g + f*op g + _ + _ - _
  simp only [op, pderiv_mul, map_add,
    quotient_mul (by decide) _ _ _ _ hf.1 hg.1,
    quotient_mul (by decide) _ _ _ _ hf.2.1 hg.2.1,
    quotient_mul (by decide) _ _ _ _ hf.2.2 hg.2.2]
  ring

lemma split_sum (n : ℕ) : (∑ i ∈ range n, R i * R (n-1-i)) =
    n * (x^(n-1) + y^(n-1) + 4*z^(n-1)) +
    2*geom x y n - 4*geom x z n - 4*geom y z n := by
  have decomp (i : ℕ) : R i * R (n-1-i) =
      x^i * x^(n-1-i) + y^i * y^(n-1-i) + 4*(z^i * z^(n-1-i)) +
      x^i * y^(n-1-i) + y^i * x^(n-1-i) -
      2*(x^i * z^(n-1-i)) - 2*(z^i * x^(n-1-i)) -
      2*(y^i * z^(n-1-i)) - 2*(z^i * y^(n-1-i)) := by
    unfold R; ring
  simp only [decomp, sum_add_distrib, sum_sub_distrib, ← mul_sum, geom_sum₂_self,
    geom_sum₂_comm y x, geom_sum₂_comm z x, geom_sum₂_comm z y, geom]
  ring

lemma d2x (n : ℕ) : x * pderiv 0 (pderiv 0 (R n)) = n * ((n-1:ℕ)*x^(n-1)) := by
  rw [dx, pderiv_mul, Derivation.map_natCast, zero_mul, zero_add,
    mul_left_comm, ← power_step]
  simp [x]
lemma d2y (n : ℕ) : y * pderiv 1 (pderiv 1 (R n)) = n * ((n-1:ℕ)*y^(n-1)) := by
  rw [dy, pderiv_mul, Derivation.map_natCast, zero_mul, zero_add,
    mul_left_comm, ← power_step]
  simp [y]
lemma d2z (n : ℕ) : z * pderiv 2 (pderiv 2 (R n)) = -2*n * ((n-1:ℕ)*z^(n-1)) := by
  rw [dz, pderiv_mul, pderiv_mul, Derivation.map_natCast, map_neg, deriv_two,
    neg_zero, zero_mul, mul_zero, zero_add, zero_mul, zero_add,
    mul_left_comm, ← power_step]
  simp [z]

theorem T_R (n : ℕ) : T (R n) =
    n * (n-1:ℕ) * R (n-1) + n * ∑ i ∈ range n, R i * R (n-1-i) := by
  change op (R n) = _
  have xy : Q 0 1 (N 0 1 1 1 (R n)) = n * geom x y n := by
    rw [Nxy]; exact Q_power (by decide) _ _
  have xz : Q 0 2 (N 0 2 1 (-2) (R n)) = -2*n * geom x z n := by
    rw [Nxz]; exact Q_power (by decide) _ _
  have yz : Q 1 2 (N 1 2 1 (-2) (R n)) = -2*n * geom y z n := by
    rw [Nyz]; exact Q_power (by decide) _ _
  rw [op, xy, xz, yz, mul_assoc 2 x, mul_assoc 2 y, d2x, d2y, d2z, dx, dy, dz, split_sum, R]
  cases n <;> simp only [Nat.cast_zero, Nat.cast_succ, Nat.add_sub_cancel] <;> ring


-- The weighted sum of all root contractions. A List records individual
-- occurrences. Zeros are allowed and will give zero under vals.
section Contractions
variable {B C' : Type} [AddCommMonoid B] [AddCommMonoid C']

def merge (F : List ℕ → B) (j : ℕ) : List ℕ → B
  | [] => 0
  | k::p => (4*j*k) • F ((j+k-1)::p) + merge (fun q => F (k::q)) j p

def step (F : List ℕ → B) : List ℕ → B
  | [] => 0
  | j::p => (j*(j-1)) • F ((j-1)::p) +
      j • (∑ a ∈ range j, F (a::(j-1-a)::p)) + merge F j p +
      step (fun q => F (j::q)) p

lemma merge_map (L : B →+ C') (F : List ℕ → B) (j : ℕ) (p : List ℕ) :
    L (merge F j p) = merge (fun q => L (F q)) j p := by
  induction p generalizing F with
  | nil => simp [merge]
  | cons k p ih => rw [merge, map_add, map_nsmul, ih, merge]

lemma step_map (L : B →+ C') (F : List ℕ → B) (p : List ℕ) :
    L (step F p) = step (fun q => L (F q)) p := by
  induction p generalizing F with
  | nil => simp [step]
  | cons j p ih =>
    rw [step, map_add, map_add, map_add, map_nsmul, map_nsmul, map_sum, merge_map, ih, step]

end Contractions

def times (a : A) : A →+ A := AddMonoidHom.mk' (a * ·) (fun _ _ => mul_add _ _ _)

def flow (j : ℕ) (f : A) : A :=
  x^j * pderiv 0 f + y^j * pderiv 1 f + z^j * pderiv 2 f

lemma flow_mul (j : ℕ) (f g : A) :
    flow j (f*g) = flow j f * g + f * flow j g := by
  simp only [flow, pderiv_mul]
  ring

lemma flow_R (j k : ℕ) : flow j (R k) = k * R (j+k-1) := by
  rw [flow, dx, dy, dz, R]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_succ, Nat.succ_sub_one, pow_add]
    ring

lemma merge_vals (j : ℕ) (p : List ℕ) : merge vals j p = 4*j * flow j (vals p) := by
  induction p with
  | nil => simp [merge, vals, flow]
  | cons k p ih =>
    have h : merge (fun q => vals (k::q)) j p = R k * merge vals j p :=
      (merge_map (times (R k)) vals j p).symm
    rw [merge, h, ih, vals, vals, flow_mul, flow_R, nsmul_eq_mul]
    push_cast
    ring

-- All products of the R_j satisfy the polynomial version of the recurrence.
theorem T_vals (p : List ℕ) : T (vals p) = step vals p := by
  induction p with
  | nil =>
    have qzero {i k : Idx} (h : i ≠ k) : Q i k 0 = 0 := by
      apply Q_eq h; simp
    change op 1 = 0
    simp [op, N, qzero (show (0:Idx) ≠ 1 by decide),
      qzero (show (0:Idx) ≠ 2 by decide), qzero (show (1:Idx) ≠ 2 by decide)]
  | cons j p ih =>
    have h : step (fun q => vals (j::q)) p = R j * step vals p :=
      (step_map (times (R j)) vals p).symm
    rw [step, h, merge_vals, vals, T_mul (good_R j) (good_vals p), ih, T_R,
      dx, dy, dz, flow]
    simp only [vals, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc, ← sum_mul]
    have hx := power_step x j
    have hy := power_step y j
    have hz := power_step z j
    linear_combination 4*pderiv 0 (vals p)*hx + 4*pderiv 1 (vals p)*hy +
      4*pderiv 2 (vals p)*hz


-- Negative coefficient of z, obtained by differentiation at the origin.
def start : A →+ ℤ := AddMonoidHom.mk' (fun f => -constantCoeff (pderiv 2 f))
  (by intros; simp only [map_add]; ring)

@[simp] lemma cc_two : constantCoeff (2 : A) = 2 := by
  simpa using (map_natCast (constantCoeff : A →+* ℤ) 2)

lemma cc_R (n : ℕ) : constantCoeff (R n) = 0 := by
  cases n <;> simp [R, x, y, z]

def base (p : List ℕ) : ℤ := if p = [1] then 2 else 0

lemma start_vals (p : List ℕ) : start (vals p) = base p := by
  change -constantCoeff (pderiv 2 (vals p)) = _
  cases p with
  | nil => simp [vals, base]
  | cons j p =>
    rw [vals, pderiv_mul, map_add, map_mul, map_mul, cc_R, zero_mul, add_zero]
    cases p with
    | nil =>
      rw [vals, dz]
      match j with
      | 0 => simp [base]
      | 1 => simp [base]
      | k+2 => simp [base, z]
    | cons k q => simp [vals, cc_R, base]

-- Weight n uses k = n-1 iterations.
def moment : ℕ → A →+ ℤ
  | 0 => start
  | k+1 => (moment k).comp T

def recurrence : ℕ → List ℕ → ℤ
  | 0 => base
  | k+1 => step (recurrence k)

theorem compressed (k : ℕ) (p : List ℕ) : moment k (vals p) = recurrence k p := by
  induction k generalizing p with
  | zero => exact start_vals p
  | succ k ih =>
    change moment k (T (vals p)) = step (recurrence k) p
    rw [T_vals, step_map]
    simp_rw [ih]

#print axioms T_R
#print axioms T_vals
#print axioms compressed


-- Matrix entries used by the algorithm, including the choice of remainder.
def mon (a b c : ℕ) : A := x^a * y^b * z^c

lemma mdx (a b c : ℕ) : pderiv 0 (mon a b c) = a * mon (a-1) b c := by
  simp [mon, x, y, z, pderiv_X]
  ring
lemma mdy (a b c : ℕ) : pderiv 1 (mon a b c) = b * mon a (b-1) c := by
  simp [mon, x, y, z, pderiv_X]
  ring
lemma mdz (a b c : ℕ) : pderiv 2 (mon a b c) = c * mon a b (c-1) := by
  simp [mon, x, y, z, pderiv_X]
  ring

lemma mex (a b c : ℕ) : x * pderiv 0 (mon a b c) = a * mon a b c := by
  rw [mdx]
  unfold mon
  linear_combination y^b*z^c * power_step x a
lemma mey (a b c : ℕ) : y * pderiv 1 (mon a b c) = b * mon a b c := by
  rw [mdy]
  unfold mon
  linear_combination x^a*z^c * power_step y b
lemma mez (a b c : ℕ) : z * pderiv 2 (mon a b c) = c * mon a b c := by
  rw [mdz]
  unfold mon
  linear_combination x^a*y^b * power_step z c

lemma pred_cast (a : ℕ) : (a:A) * (a-1:ℕ) = a*((a:A)-1) := by
  cases a <;> simp
lemma m2x (a b c : ℕ) :
    x * pderiv 0 (pderiv 0 (mon a b c)) = a*((a:A)-1)*mon (a-1) b c := by
  rw [mdx, pderiv_mul, Derivation.map_natCast, zero_mul, zero_add, mul_left_comm,
    mex, ← mul_assoc, pred_cast]
lemma m2y (a b c : ℕ) :
    y * pderiv 1 (pderiv 1 (mon a b c)) = b*((b:A)-1)*mon a (b-1) c := by
  rw [mdy, pderiv_mul, Derivation.map_natCast, zero_mul, zero_add, mul_left_comm,
    mey, ← mul_assoc, pred_cast]
lemma m2z (a b c : ℕ) :
    z * pderiv 2 (pderiv 2 (mon a b c)) = c*((c:A)-1)*mon a b (c-1) := by
  rw [mdz, pderiv_mul, Derivation.map_natCast, zero_mul, zero_add, mul_left_comm,
    mez, ← mul_assoc, pred_cast]

lemma Q_monomial {i k : Idx} (hne : i ≠ k) (a : ℕ) (f : A)
    (hf : diag i k f = f) :
    Q i k (X i ^ a * f) = geom (X i) (X k) a * f := by
  apply Q_eq hne
  rw [← mul_assoc, mul_comm (X i - X k), geom, geom_sum₂_mul, map_mul, hf, map_pow,
    show diag i k (X i) = X k by simp [diag]]
  ring

lemma qmxy (a b c : ℕ) : Q 0 1 (N 0 1 1 1 (mon a b c)) =
    ((a:A)-b) * ∑ r ∈ range a, mon r (b+(a-1-r)) c := by
  have h : diag 0 1 (((a:A)-b)*y^b*z^c) = ((a:A)-b)*y^b*z^c := by
    simp [diag, y, z]
  have e : N 0 1 1 1 (mon a b c) = x^a * (((a:A)-b)*y^b*z^c) := by
    rw [N, one_mul, one_mul]
    change x * _ - y * _ = _
    rw [mex, mey, mon]
    ring
  rw [e, x, Q_monomial (by decide) a _ h, geom, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [mon, x, y, pow_add]
  ring

lemma qmxz (a b c : ℕ) : Q 0 2 (N 0 2 1 (-2) (mon a b c)) =
    (-2*a-(c:A)) * ∑ r ∈ range a, mon r b (c+(a-1-r)) := by
  have h : diag 0 2 ((-2*a-(c:A))*y^b*z^c) = (-2*a-(c:A))*y^b*z^c := by
    simp [diag, y, z, map_ofNat]
  have e : N 0 2 1 (-2) (mon a b c) = x^a * ((-2*a-(c:A))*y^b*z^c) := by
    rw [N, one_mul, mul_assoc]
    change -2 * (x * _) - z * _ = _
    rw [mex, mez, mon]
    ring
  rw [e, x, Q_monomial (by decide) a _ h, geom, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [mon, x, z, pow_add]
  ring

lemma qmyz (a b c : ℕ) : Q 1 2 (N 1 2 1 (-2) (mon a b c)) =
    (-2*b-(c:A)) * ∑ r ∈ range b, mon a r (c+(b-1-r)) := by
  have h : diag 1 2 ((-2*b-(c:A))*x^a*z^c) = (-2*b-(c:A))*x^a*z^c := by
    simp [diag, x, z, map_ofNat]
  have e : N 1 2 1 (-2) (mon a b c) = y^b * ((-2*b-(c:A))*x^a*z^c) := by
    rw [N, one_mul, mul_assoc]
    change -2 * (y * _) - z * _ = _
    rw [mey, mez, mon]
    ring
  rw [e, y, Q_monomial (by decide) b _ h, geom, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [mon, y, z, pow_add]
  ring


-- Prefix sums written out. The index r is the new exponent of the
-- first variable in a pair, reversing the inner sum of (10).
def advance {B : Type} [AddCommGroup B] (w : ℕ → ℕ → ℕ → B) (a b c : ℕ) : B :=
  ((a:ℤ)*(2*a-1)) • w (a-1) b c + ((b:ℤ)*(2*b-1)) • w a (b-1) c -
  ((c:ℤ)*(c+1)) • w a b (c-1) +
  (2*((a:ℤ)-b)) • (∑ r ∈ range a, w r (b+(a-1-r)) c) -
  (2*(2*(a:ℤ)+c)) • (∑ r ∈ range a, w r b (c+(a-1-r))) -
  (2*(2*(b:ℤ)+c)) • (∑ r ∈ range b, w a r (c+(b-1-r)))

theorem T_mon (a b c : ℕ) : T (mon a b c) = advance mon a b c := by
  change op (mon a b c) = _
  rw [op, qmxy, qmxz, qmyz, mul_assoc 2 x, mul_assoc 2 y, m2x, m2y, m2z,
    mdx, mdy, mdz, advance]
  simp only [zsmul_eq_mul]
  push_cast
  ring

def table : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, a, b, c => if a = 0 ∧ b = 0 ∧ c = 1 then -1 else 0
  | k+1, a, b, c => advance (table k) a b c

lemma start_mon (a b c : ℕ) : start (mon a b c) = table 0 a b c := by
  change -constantCoeff (pderiv 2 (mon a b c)) = _
  rw [mdz]
  match c with
  | 0 => simp [table]
  | 1 =>
    cases a <;> cases b <;> simp [mon, x, y, table]
  | k+2 => simp [table, mon, z]

theorem moment_mon (k a b c : ℕ) : moment k (mon a b c) = table k a b c := by
  induction k generalizing a b c with
  | zero => exact start_mon a b c
  | succ k ih =>
    change moment k (T (mon a b c)) = advance (table k) a b c
    rw [T_mon]
    simp only [advance, map_add, map_sub, map_zsmul, map_sum, ih]

#print axioms T_mon
#print axioms moment_mon


-- This recursion is only a specification of expansion against table entries.
-- In the algorithm, equal monomials are combined at each multiplication.
def expand (w : ℕ → ℕ → ℕ → ℤ) : List ℕ → ℕ → ℕ → ℕ → ℤ
  | [], a, b, c => w a b c
  | j::p, a, b, c =>
    expand w p (a+j) b c + expand w p a (b+j) c - 2 * expand w p a b (c+j)

lemma moment_expand (k : ℕ) (p : List ℕ) (a b c : ℕ) :
    moment k (mon a b c * vals p) = expand (table k) p a b c := by
  induction p generalizing a b c with
  | nil => rw [vals, mul_one, moment_mon, expand]
  | cons j p ih =>
    have h : mon a b c * vals (j::p) =
        mon (a+j) b c * vals p + mon a (b+j) c * vals p -
        2 • (mon a b (c+j) * vals p) := by
      simp only [vals, R, mon, pow_add, nsmul_eq_mul]
      ring
    rw [h, map_sub, map_add, map_nsmul, ih, ih, ih, expand, nsmul_eq_mul]
    simp

lemma merge_congr (F G : List ℕ → ℤ) (j : ℕ) (p : List ℕ)
    (h : ∀ q : List ℕ, q.sum + 1 = j + p.sum → F q = G q) :
    merge F j p = merge G j p := by
  induction p generalizing F G with
  | nil => rfl
  | cons k p ih =>
    rw [merge, merge]
    simp only [List.sum_cons] at h
    congr 1
    · by_cases hj : j = 0
      · simp [hj]
      · rw [h _ (by simp only [List.sum_cons]; omega)]
    · apply ih
      intro q hq
      apply h
      simp only [List.sum_cons]
      omega

lemma step_congr (F G : List ℕ → ℤ) (p : List ℕ)
    (h : ∀ q : List ℕ, q.sum + 1 = p.sum → F q = G q) :
    step F p = step G p := by
  induction p generalizing F G with
  | nil => rfl
  | cons j p ih =>
    rw [step, step]
    simp only [List.sum_cons] at h
    rw [merge_congr F G j p h]
    have single : (j*(j-1)) • F ((j-1)::p) = (j*(j-1)) • G ((j-1)::p) := by
      by_cases hj : j = 0
      · simp [hj]
      · rw [h _ (by simp only [List.sum_cons]; omega)]
    have split : (∑ a ∈ range j, F (a::(j-1-a)::p)) =
        ∑ a ∈ range j, G (a::(j-1-a)::p) := by
      apply sum_congr rfl
      intro a ha
      have := mem_range.mp ha
      apply h
      simp only [List.sum_cons]
      omega
    rw [single, split]
    congr 1
    apply ih
    intro q hq
    apply h
    simp only [List.sum_cons]
    omega

-- The hypothesis "contraction" is (2) summed over distinguished occurrences
-- with weight j. D is extended by zero on lists with a zero part.
theorem count_by_table (D : List ℕ → ℤ)
    (init : ∀ p : List ℕ, p.sum = 1 → base p = 2 * D p)
    (contraction : ∀ p : List ℕ, 1 < p.sum → step D p = p.sum * D p)
    (k : ℕ) (p : List ℕ) (weight : p.sum = k+1) :
    expand (table k) p 0 0 0 = 2 * (k+1).factorial * D p := by
  rw [← moment_expand, show mon 0 0 0 = 1 by simp [mon], one_mul, compressed]
  induction k generalizing p with
  | zero => simpa [recurrence] using init p weight
  | succ k ih =>
    let L : ℤ →+ ℤ := AddMonoidHom.mk' (fun t => (2 * (k+1).factorial : ℤ) * t)
      (fun _ _ => mul_add _ _ _)
    have h : ∀ q : List ℕ, q.sum + 1 = p.sum → recurrence k q = L (D q) := by
      intro q hq
      exact ih q (by omega)
    rw [recurrence, step_congr _ _ _ h, ← step_map L D,
      contraction p (by omega), weight]
    change (2 * (k+1).factorial : ℤ) * _ = _
    rw [Nat.factorial_succ (k+1)]
    push_cast
    ring

#print axioms count_by_table
end Signed

