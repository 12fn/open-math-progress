import Mathlib

/-!
# OEIS A268298: coefficients of Sum_{n in Z} x^n (1 - x^n)^(3n)

Source: https://oeis.org/A268298
Credit: @max-otc

Claim (conjecture on the site): for n > 0, a(n) = 1 if and only if n = 3^k for some k ≥ 0.
Conventions: offset 0. The n = 0 term is 1. A term with n > 0 is the polynomial x^n (1 - x^n)^(3n).
A term with n = -m < 0 is rewritten as (-1)^m x^(3m^2 - m) (1 - x^m)^(-3m), expanded as
sum_k choose(3m+k-1, k) x^(mk). This matches the formula given on the page.
-/

namespace OMA.S_oeis_a268298

open Polynomial

/-- Coefficient of x^N in the bilateral sum: the n = 0 term, then n > 0 terms, then the terms
for n = -m rewritten as (-1)^m x^(3m^2-m) (1-x^m)^(-3m). -/
noncomputable def a (N : ℕ) : ℤ :=
  (if N = 0 then 1 else 0)
  + ∑ n ∈ Finset.Icc 1 N, ((X ^ n * (1 - X ^ n) ^ (3 * n) : ℤ[X]).coeff N)
  + ∑ m ∈ Finset.Icc 1 N,
      (if 3 * m ^ 2 - m ≤ N ∧ m ∣ (N - (3 * m ^ 2 - m)) then
        (-1) ^ m * (Nat.choose (3 * m + (N - (3 * m ^ 2 - m)) / m - 1)
          ((N - (3 * m ^ 2 - m)) / m) : ℤ)
       else 0)

end OMA.S_oeis_a268298

namespace OMA.R_oeis_a268298_R1
open Finset Polynomial OMA.S_oeis_a268298

/- The two coefficient sums give the antisymmetrization of the same
   signed binomial coefficient. Terms with 3 dividing the second
   coordinate then cancel under (u,v) ↦ (v/3,3u). -/

section
variable (F B : ℕ → ℕ → ℤ)
variable (hF : ∀ d e, F d e = (-1 : ℤ)^(e-1) * (d.choose (e-1) : ℤ))
variable (hB : ∀ d e, B d e = F d e - F e d)

include hF in
lemma positive_term {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (X ^ n * (1 - X ^ n) ^ (3 * n) : ℤ[X]).coeff N =
      if n ∣ N then F (3*n) (N/n) else 0 := by
  rw [coeff_X_pow_mul', if_pos hnN, sub_eq_add_neg, add_comm, add_pow,
    Polynomial.finsetSum_coeff]
  have eq (i : ℕ) :
      ((-(X ^ n) : ℤ[X]) ^ i * 1 ^ (3*n-i) * ↑((3*n).choose i)).coeff (N-n) =
        if N-n = n*i then (-1 : ℤ)^i * ↑((3*n).choose i) else 0 := by
    rw [neg_pow, one_pow, mul_one, ← pow_mul, ← map_natCast (C : ℤ →+* ℤ[X]),
        ← map_one (C : ℤ →+* ℤ[X]), ← map_neg, ← map_pow, coeff_mul_C,
        coeff_C_mul, coeff_X_pow]
    split <;> simp
  simp_rw [eq]
  split_ifs with h
  · have he : N - n = n * (N/n - 1) := by
      rw [Nat.mul_sub, Nat.mul_div_cancel' h, mul_one]
    simp only [he, mul_right_inj' hn.ne', sum_ite_eq, mem_range, hF]
    split
    · rfl
    · rename_i hlt
      rw [Nat.choose_eq_zero_of_lt (by omega : 3*n < N/n - 1)]
      simp
  · apply sum_eq_zero
    intro i _
    rw [if_neg]
    intro hi
    exact h ⟨i+1, by rw [mul_add, mul_one, ← hi, Nat.sub_add_cancel hnN]⟩

include hF in
lemma negative_term {N n : ℕ} (hn : 0 < n) :
    (if 3*n^2-n ≤ N ∧ n ∣ N-(3*n^2-n) then
      (-1 : ℤ)^n * ↑((3*n+(N-(3*n^2-n))/n-1).choose ((N-(3*n^2-n))/n))
    else 0) = if n ∣ N then -F (N/n) (3*n) else 0 := by
  have he : 3*n^2-n = n*(3*n-1) := by rw [Nat.mul_sub, mul_one]; congr 1; ring
  rw [he]
  by_cases hd : n ∣ N
  · obtain ⟨q, rfl⟩ := hd
    rw [if_pos (dvd_mul_right n q), Nat.mul_div_cancel_left q hn]
    by_cases h : 3*n-1 ≤ q
    · rw [if_pos ⟨Nat.mul_le_mul_left n h, by rw [← Nat.mul_sub]; exact dvd_mul_right _ _⟩,
          ← Nat.mul_sub, Nat.mul_div_cancel_left _ hn, show 3*n+(q-(3*n-1))-1 = q by omega,
          Nat.choose_symm h, hF, ← neg_mul]
      have hs : (-1 : ℤ)^(3*n) = (-1 : ℤ)^n := by rw [pow_mul]; norm_num
      rw [show 3*n = 3*n-1+1 by omega, pow_succ] at hs
      rw [mul_neg_one] at hs
      rw [hs]
    · rw [if_neg (fun h' => h ((Nat.mul_le_mul_left_iff hn).mp h'.1)), hF,
          Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
      simp
  · rw [if_neg hd, if_neg]
    exact fun h => hd ((Nat.dvd_sub_iff_left h.1 (dvd_mul_right n _)).mp h.2)

include hF hB in
lemma divisor_sum {N : ℕ} (hN : 0 < N) :
    a N = ∑ z ∈ N.divisorsAntidiagonal, B (3*z.1) z.2 := by
  rw [a, if_neg hN.ne', zero_add, ← sum_add_distrib,
      Nat.sum_divisorsAntidiagonal (fun n e => B (3*n) e)]
  have hs : N.divisors = (Icc 1 N).filter (· ∣ N) := by
    ext n
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hN, Nat.le_of_dvd hN h.1⟩, h.1⟩,
      fun h => ⟨h.2,hN.ne'⟩⟩
  rw [hs, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  rw [positive_term F hF hl hu, negative_term F hF hl]
  split <;> simp [hB, sub_eq_add_neg]

include hB in
lemma cancel_three (N : ℕ) :
    ∑ z ∈ N.divisorsAntidiagonal.filter (fun z => 3 ∣ z.2), B (3*z.1) z.2 = 0 := by
  let g : ℕ × ℕ → ℕ × ℕ := fun z => (z.2/3,3*z.1)
  apply sum_involution (fun z _ => g z)
  · intro z hz
    have h := (mem_filter.mp hz).2
    dsimp [g]
    rw [hB,hB]
    rw [Nat.mul_div_cancel' h]
    ring
  · intro z hz hn he
    apply hn
    have h : 3*z.1 = z.2 := congrArg Prod.snd he
    simp [hB,h]
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hn⟩,dvd_mul_right _ _⟩
    dsimp [g]
    rw [← mul_assoc, Nat.div_mul_cancel h, mul_comm, he]
  · intro z hz
    have h := (mem_filter.mp hz).2
    simp [g,Nat.mul_div_cancel' h]

include hF hB in
lemma paired {k M : ℕ} (hM : 0 < M) (hc : ¬3 ∣ M) :
    a (3^k*M) = ∑ z ∈ M.divisorsAntidiagonal, B (3^(k+1)*z.2) z.1 := by
  have hN : 0 < 3^k*M := by positivity
  rw [divisor_sum F B hF hB hN, ← sum_filter_add_sum_filter_not _ (fun z : ℕ × ℕ => 3 ∣ z.2),
    cancel_three F B hB, zero_add]
  symm
  apply sum_bij (fun z _ => (3^k*z.2,z.1))
  · intro z hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hN.ne'⟩,?_⟩
    · dsimp
      rw [mul_assoc, mul_comm z.2, he]
    · exact fun hd => hc (he ▸ dvd_mul_of_dvd_left hd _)
  · intro x hx y hy h
    simp only [Prod.mk.injEq, mul_right_inj' (by positivity : (3:ℕ)^k ≠ 0)] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨u,v⟩ h
    simp only [mem_filter, Nat.mem_divisorsAntidiagonal] at h
    have hcop := ((Nat.prime_three.coprime_iff_not_dvd.mpr h.2).pow_left k)
    have hd : 3^k ∣ u := hcop.dvd_of_dvd_mul_right (h.1.1.symm ▸ dvd_mul_right _ M)
    obtain ⟨w,rfl⟩ := hd
    refine ⟨(v,w),Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hM.ne'⟩,rfl⟩
    dsimp
    rw [mul_comm]
    exact mul_left_cancel₀ (by positivity : (3:ℕ)^k ≠ 0) (by rw [← mul_assoc]; exact h.1.1)
  · intro z _
    dsimp
    rw [pow_succ', mul_assoc]

include hF hB in
lemma power_three (k : ℕ) : a (3^k) = 1 := by
  have h' : 1 < 3^(k+1)-1 := by
    rw [pow_succ]
    have : 0 < 3^k := by positivity
    omega
  simpa [hB,hF,Nat.choose_eq_zero_of_lt h'] using paired F B hF hB (k := k) (M := 1) (by decide) (by decide)

end

lemma min_inj {t M : ℕ} (hn : 0 < t) (ht : 3 ∣ t) (h3 : ¬3 ∣ M) :
    Set.InjOn (fun z : ℕ × ℕ => min (t*z.2) z.1) ↑M.divisorsAntidiagonal := by
  intro z hz y hy he
  have hz' := Nat.mem_divisorsAntidiagonal.mp hz
  have hy' := Nat.mem_divisorsAntidiagonal.mp hy
  have hp := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hq := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have heq := hz'.1.trans hy'.1.symm
  dsimp at he
  rcases min_choice (t*z.2) z.1 with h|h <;> rcases min_choice (t*y.2) y.1 with h'|h' <;>
    rw [h,h'] at he
  · have hh := Nat.eq_of_mul_eq_mul_left hn he
    rw [← hh] at heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq heq) hh
  · exact (h3 (hy'.1 ▸ dvd_mul_of_dvd_left (he ▸ dvd_mul_of_dvd_left ht z.2) y.2)).elim
  · exact (h3 (hz'.1 ▸ dvd_mul_of_dvd_left (he.symm ▸ dvd_mul_of_dvd_left ht y.2) z.2)).elim
  · rw [← he] at heq
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp heq)

/- Below the central interval the magnitudes grow at least fourfold. -/

lemma ratio_iter {x y r l : ℕ} {f g : ℕ → ℕ} (hr : l ≤ r)
    (hp : ∀ i, l ≤ i → i < r → 0 < g i)
    (h : ∀ i, l ≤ i → i < r → x * f (i+1) * g i ≤ y * f i * g (i+1)) :
    x^(r-l)*f r*g l ≤ y^(r-l)*f l*g r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hi' := ih (fun j hj hj' => hp j hj (by omega)) (fun j hj hj' => h j hj (by omega))
    have hs := h i hi (by omega)
    apply (Nat.mul_le_mul_right_iff (hp i hi (by omega))).mp
    rw [show i+1-l=i-l+1 by omega,pow_succ,pow_succ]
    calc
      _ = (x^(i-l)*g l)*(x*f (i+1)*g i) := by ac_rfl
      _ ≤ (x^(i-l)*g l)*(y*f i*g (i+1)) := Nat.mul_le_mul_left _ hs
      _ = (x^(i-l)*f i*g l)*(y*g (i+1)) := by ac_rfl
      _ ≤ (y^(i-l)*f l*g i)*(y*g (i+1)) := Nat.mul_le_mul_right _ hi'
      _ = _ := by ac_rfl

lemma exp_five_four : Real.exp (5/4) ≤ 4 := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (by norm_num) (by decide : (4:ℕ) ≠ 0)
  have h2 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide : (5:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,show (↑(4:ℕ) : ℝ)*(5/4)=↑(5:ℕ)*1 by norm_num, Real.exp_nat_mul] at h1
  linarith

lemma exp_ratio {x y k : ℕ} (hx : 0 < x) (h : 4*k*y ≤ 5*x) :
    (x+y)^k ≤ 4*x^k := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy : (4:ℝ)*k*y ≤ 5*x := by exact_mod_cast h
  have hh : (k:ℝ)*((y:ℝ)/x) ≤ 5/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hx']
    linarith
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc
    _ = ((y:ℝ)/x+1)^k*x^k := by rw [← mul_pow,add_mul,div_mul_cancel₀ _ hx'.ne',one_mul,add_comm]
    _ ≤ Real.exp ((y:ℝ)/x)^k*x^k := by
      gcongr
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right ((Real.exp_monotone hh).trans exp_five_four) (by positivity)

lemma binom_compare {m n k : ℕ} (hkn : k < n) (hn : n ≤ m)
    (h : 4*k*(m-n) ≤ 5*(n-k)) :
    m.choose k ≤ 4*n.choose k := by
  have hh := ratio_iter (f := m.choose) (g := n.choose) (x := n-k) (y := m-k)
    (Nat.zero_le k) (fun i hi hi' => Nat.choose_pos (by omega)) (by
      intro i hi hi'
      have he : (n-k)*(m-i) ≤ (m-k)*(n-i) := by
        rw [show m-i=m-k+(k-i) by omega, show n-i=n-k+(k-i) by omega]
        nlinarith [Nat.mul_le_mul_right (k-i) (by omega : n-k ≤ m-k)]
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < i+1)).mp
      calc
        _ = (n-k)*(m.choose (i+1)*(i+1))*n.choose i := by ac_rfl
        _ = m.choose i*n.choose i*((n-k)*(m-i)) := by rw [Nat.choose_succ_right_eq];ac_rfl
        _ ≤ m.choose i*n.choose i*((m-k)*(n-i)) := Nat.mul_le_mul_left _ he
        _ = _ := by rw [mul_assoc _ (n.choose (i+1)) (i+1),Nat.choose_succ_right_eq];ac_rfl)
  simp at hh
  have ha := exp_ratio (by omega : 0 < n-k) h
  rw [show n-k+(m-n)=m-k by omega] at ha
  have hkn0 : 0 < n-k := by omega
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (n-k)^k)).mp
  exact hh.trans ((Nat.mul_le_mul_right (n.choose k) ha).trans_eq (by ac_rfl))

lemma mag_four {P j : ℕ} (hj : 0 < j) (h : 18*(j+1)^2 ≤ P) :
    4*(P/j).choose (j-1) ≤ (P/(j+1)).choose j := by
  let n := P/(j+1)
  let m := P/j
  have hn : 18*(j+1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr (by nlinarith)
  have hm : n ≤ m := Nat.div_le_div_left (by omega) hj
  have ha : j*m ≤ P := Nat.mul_div_le _ _
  have hb : P < (j+1)*(n+1) := Nat.lt_mul_div_succ P (by omega)
  have hd : j*(m-n) ≤ n+j := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith
  have hx := binom_compare (m := m) (n := n) (k := j-1) (by omega) hm (by
    rw [mul_assoc]
    have hh := Nat.mul_le_mul_right (m-n) (show j-1 ≤ j by omega)
    omega)
  have he : n.choose j * j = n.choose (j-1)*(n-(j-1)) := by
    simpa only [Nat.sub_add_cancel hj] using Nat.choose_succ_right_eq n (j-1)
  change 4*m.choose (j-1) ≤ n.choose j
  apply (Nat.mul_le_mul_right_iff hj).mp
  rw [he]
  nlinarith [Nat.mul_le_mul_right j hx,
    Nat.mul_le_mul_left (n.choose (j-1)) (by omega : 17*j ≤ n-(j-1))]

lemma mag_total_four {P d : ℕ} (hd : 0 < d) (h : 18*d^2 ≤ P) :
    2*(∑ i ∈ Ico 1 d, (P/i).choose (i-1)) < (P/d).choose (d-1) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have hh := ih (by nlinarith)
    have h' := mag_four hd h
    rw [sum_Ico_succ_top (show 1 ≤ d from hd)]
    rw [Nat.add_sub_cancel]
    omega

/- For a factor pair (f,g) of M the height is x = min(tg,f), with t = 3^(k+1).
   P = tM is constant and the other coordinate is P/x. The set X omits
   f = 1. Its low heights form T, and C is the central interval in X.

   The largest height d in T has magnitude binom(P/d,d−1). The sum of
   all earlier magnitudes is strictly less than half of this. Hence a
   zero sum requires the central contribution to be within half a unit
   of −W(d), measured in units of |W(d)|. Only these near matches
   require a congruence test, from which the d term disappears. -/

/-- A single central binomial term, including the correction for adjacent coordinates. -/
def H1 : Prop :=
  ∀ k M : ℕ, 1<M → ¬3∣M → ¬M.Prime →
    let t := 3^(k+1)
    let P := t*M
    let X := (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1)
    let T := X.filter (fun x => 18*x^2 ≤ P)
    let C := X \ T
    let W := fun x : ℕ => (if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
      (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0)
    (18≤t ∨ 18*t≤M) → ∀ u : ℕ, C={u} →
    ∀ d ∈ T, (∀ x ∈ T, x≤d) →
      2*|W u + W d| < |W d| →
      |W u + W d| ≤ ∑ x ∈ T.erase d, |W x| →
      ¬ (((P/d).choose (d-1):ℤ) ∣ W u + ∑ x ∈ T.erase d, W x)

/-- Multiple central terms with odd cofactor. Only the orientation affects the sign. -/
def H2 : Prop :=
  ∀ k M : ℕ, 1<M → ¬3∣M → ¬M.Prime → Odd M →
    let t := 3^(k+1)
    let P := t*M
    let X := (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1)
    let T := X.filter (fun x => 18*x^2 ≤ P)
    let C := X \ T
    let W := fun x : ℕ => (if 3∣x then (-1:ℤ) else 1) * ((P/x).choose (x-1):ℤ)
    (18≤t ∨ 18*t≤M) → 1<C.card →
    ∀ d ∈ T, (∀ x ∈ T, x≤d) →
      let A := ∑ x ∈ C, W x
      2*|A + W d| < |W d| →
      |A + W d| ≤ ∑ x ∈ T.erase d, |W x| →
      ¬ (((P/d).choose (d-1):ℤ) ∣ A + ∑ x ∈ T.erase d, W x)

/-- Multiple central terms with even cofactor. The parity of the height also affects the sign. -/
def H3 : Prop :=
  ∀ k M : ℕ, 1<M → ¬3∣M → ¬M.Prime → Even M →
    let t := 3^(k+1)
    let P := t*M
    let X := (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1)
    let T := X.filter (fun x => 18*x^2 ≤ P)
    let C := X \ T
    let W := fun x : ℕ => (if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
      (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0)
    (18≤t ∨ 18*t≤M) → 1<C.card →
    ∀ d ∈ T, (∀ x ∈ T, x≤d) →
      let A := ∑ x ∈ C, W x
      2*|A + W d| < |W d| →
      |A + W d| ≤ ∑ x ∈ T.erase d, |W x| →
      ¬ (((P/d).choose (d-1):ℤ) ∣ A + ∑ x ∈ T.erase d, W x)

/- At a pair with product P and smaller coordinate x, the larger coordinate
   is P/x. If they differ by one, the reverse binomial contributes one
   more unit with the same sign. -/
lemma oriented {x y : ℕ} (hx : 0<x) (hy : x<y) :
    (-1:ℤ)^(x-1) * (y.choose (x-1) : ℤ) - (-1:ℤ)^(y-1) * (x.choose (y-1) : ℤ) =
      (-1:ℤ)^(x-1) * ((y.choose (x-1):ℤ) + if y=x+1 then 1 else 0) := by
  by_cases h : y=x+1
  · subst y
    rw [if_pos rfl,Nat.add_sub_cancel,Nat.choose_self,Nat.cast_one,mul_one,
      show (-1:ℤ)^x=(-1:ℤ)^(x-1)*(-1) by rw [←pow_succ,Nat.sub_add_cancel hx]]
    ring
  rw [if_neg h,Nat.choose_eq_zero_of_lt (by omega : x<y-1)]
  simp

lemma by_height {k M : ℕ} (hm : 0<M) (h3 : ¬3∣M) :
    let t := 3^(k+1)
    let P := t*M
    let X := (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1)
    let W := fun x : ℕ => (if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
      (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0)
    a (3^k*M)-1 = ∑ x ∈ X, W x := by
  intro t P X W
  let F := fun d e : ℕ => (-1:ℤ)^(e-1)*(d.choose (e-1):ℤ)
  let B := fun d e => F d e - F e d
  have ht : 2<t := by
    have : 0<3^k := by positivity
    unfold t;rw [pow_succ];omega
  have ht3 : 3∣t := dvd_pow_self _ (by omega)
  have h0 : (1,M)∈M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hm.ne'⟩
  have h1 : B (t*M) 1=1 := by
    simp [B,F,Nat.choose_eq_zero_of_lt (by have := Nat.le_mul_of_pos_right t hm;omega : 1<t*M-1)]
  have hh := paired F B (fun _ _ => rfl) (fun _ _ => rfl) (k:=k) hm h3
  rw [hh,←sum_erase_add _ _ h0,h1,add_sub_cancel_right]
  unfold X
  rw [sum_image ((min_inj (by omega : 0<t) ht3 h3).mono (erase_subset _ _))]
  apply sum_congr rfl
  rintro ⟨f,g⟩ hz
  have hfg : f*g=M := (Nat.mem_divisorsAntidiagonal.mp (mem_of_mem_erase hz)).1
  have hf : 0<f := Nat.pos_of_mul_pos_right (hfg.symm ▸ hm : 0<f*g)
  have hg : 0<g := Nat.pos_of_mul_pos_left (hfg.symm ▸ hm : 0<f*g)
  have hnf : ¬3∣f := fun h => h3 (hfg ▸ dvd_mul_of_dvd_left h _)
  have htg : 3∣t*g := dvd_mul_of_dvd_left ht3 _
  have he : P=t*g*f := by unfold P;rw [←hfg];ring
  change B (t*g) f=W (min (t*g) f)
  rcases lt_or_gt_of_ne (show t*g≠f from fun eq => hnf (eq ▸ htg)) with h|h
  · have hpos : 0<t*g := by positivity
    rw [min_eq_left h.le]
    unfold W
    rw [if_pos htg,he,Nat.mul_div_cancel_left _ hpos,neg_one_mul,neg_mul,←oriented hpos h]
    unfold B F
    ring
  rw [min_eq_right h.le]
  unfold W
  rw [if_neg hnf,he,Nat.mul_div_cancel _ hf,one_mul,←oriented hf h]

set_option maxHeartbeats 2000000 in
lemma small_rows : ∀ t ∈ ({3,9} : Finset ℕ), ∀ M ∈ Ico 2 (18*t),
    ¬3∣M →
    let P := t*M
    let X := (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1)
    let W := fun x : ℕ => (if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
      (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0)
    (∑ x ∈ X, W x) ≠ 0 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma height_range {t M x : ℕ} (ht : 2<t) (ht3 : 3∣t) (h3 : ¬3∣M)
    (h : x ∈ (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1)) :
    1<x ∧ x<t*M/x := by
  obtain ⟨⟨f,g⟩,hfg,rfl⟩ := mem_image.mp h
  obtain ⟨hne,hfg⟩ := mem_erase.mp hfg
  obtain ⟨he,hm⟩ := Nat.mem_divisorsAntidiagonal.mp hfg
  change f*g=M at he
  have hf : 0<f := Nat.pos_of_mul_pos_right (he.symm ▸ Nat.pos_of_ne_zero hm : 0<f*g)
  have hg : 0<g := Nat.pos_of_mul_pos_left (he.symm ▸ Nat.pos_of_ne_zero hm : 0<f*g)
  have hf' : 1<f := by
    by_contra! h'
    have : f=1 := by omega
    rw [this,one_mul] at he
    exact hne (Prod.ext this he)
  have ht' := Nat.le_mul_of_pos_right t hg
  have hu : t*g≠f := fun h => h3 (he ▸ dvd_mul_of_dvd_left (h ▸ dvd_mul_of_dvd_left ht3 g) _)
  change 1 < min (t*g) f ∧ min (t*g) f<t*M/min (t*g) f
  refine ⟨by omega,?_⟩
  rw [show t*M=min (t*g) f*max (t*g) f by rw [min_mul_max,←he];ring,
    Nat.mul_div_cancel_left _ (by omega)]
  omega

lemma tail_exists {t M : ℕ} (_ht : 2<t) (hm : 1<M) (hn : ¬M.Prime)
    (h : 18≤t ∨ 18*t≤M) :
    ∃ x ∈ (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1),
      18*x^2≤t*M := by
  have h0 : 0<M := by omega
  rcases h with ht'|hu
  · obtain ⟨g,hg⟩ := Nat.minFac_dvd M
    have hmf := (Nat.minFac_prime hm.ne').one_lt
    have hh : (M.minFac,g)∈M.divisorsAntidiagonal.erase (1,M) :=
      mem_erase.mpr ⟨fun he => hmf.ne' (congrArg Prod.fst he),
        Nat.mem_divisorsAntidiagonal.mpr ⟨hg.symm,h0.ne'⟩⟩
    refine ⟨_,mem_image_of_mem _ hh,?_⟩
    exact Nat.mul_le_mul ht' ((Nat.pow_le_pow_left (min_le_right _ _) _).trans
      (Nat.minFac_sq_le_self h0 hn))
  have hh : (M,1)∈M.divisorsAntidiagonal.erase (1,M) :=
    mem_erase.mpr ⟨fun he => hm.ne' (congrArg Prod.fst he),
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,h0.ne'⟩⟩
  refine ⟨_,mem_image_of_mem _ hh,?_⟩
  change 18*(min (t*1) M)^2≤t*M
  rw [mul_one]
  nlinarith [Nat.pow_le_pow_left (min_le_left t M) 2,Nat.mul_le_mul_left t hu]

lemma small_weight {P x : ℕ} (hx : 1<x) (hs : 18*x^2≤P) :
    |(if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
      (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0)| =
      ((P/x).choose (x-1):ℤ) := by
  have hh : x+1<P/x := (Nat.le_div_iff_mul_le (by omega : 0<x)).mpr (by nlinarith)
  rw [if_neg hh.ne',add_zero,abs_mul,abs_mul,abs_pow]
  split <;> simp

lemma odd_weight {P x : ℕ} (hp : Odd P) (hx : 1<x) (hd : x∣P) :
    (if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
      (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0) =
    (if 3∣x then (-1:ℤ) else 1) * ((P/x).choose (x-1):ℤ) := by
  have hh := Nat.odd_mul.mp (show Odd (x*(P/x)) by rwa [Nat.mul_div_cancel' hd])
  obtain ⟨u,hu⟩ := hh.1
  obtain ⟨v,hv⟩ := hh.2
  have he : Even (x-1) := ⟨u,by omega⟩
  rw [he.neg_one_pow,if_neg (by omega : P/x≠x+1),add_zero,mul_one]

lemma tail_bound {P : ℕ} {T : Finset ℕ} {W : ℕ → ℤ}
    (h : ∀ x ∈ T, 1<x ∧ 18*x^2≤P ∧ |W x|=((P/x).choose (x-1) : ℤ))
    {d : ℕ} (hd : d∈T) (hm : ∀ x ∈ T, x≤d) :
    2*(∑ x ∈ T.erase d, |W x|) < |W d| := by
  obtain ⟨hd1,hd2,hd3⟩ := h d hd
  have hs : T.erase d ⊆ Ico 1 d := by
    intro x hx
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    exact mem_Ico.mpr ⟨(h x hx').1.le,lt_of_le_of_ne (hm x hx') hne⟩
  have hsum : (∑ x ∈ T.erase d, |W x|) =
      ↑(∑ x ∈ T.erase d, (P/x).choose (x-1)) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun x hx => (h x (mem_of_mem_erase hx)).2.2
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun x => (P/x).choose (x-1)) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [hd3,hsum]
  exact_mod_cast (Nat.mul_le_mul_left 2 hl).trans_lt (mag_total_four (by omega) hd2)

lemma central_test {P : ℕ} (X : Finset ℕ) (W : ℕ → ℤ)
    (hw : ∀ x ∈ X, 1<x ∧ (18*x^2≤P → |W x|=((P/x).choose (x-1) : ℤ)))
    (hne : ∃ x ∈ X, 18*x^2≤P) (hz : ∑ x ∈ X, W x=0) :
    let T := X.filter (fun x => 18*x^2 ≤ P)
    let C := X \ T
    let A := ∑ x ∈ C, W x
    C.Nonempty ∧ ∃ d ∈ T, (∀ x ∈ T, x≤d) ∧
      2*|A + W d| < |W d| ∧
      |A + W d| ≤ ∑ x ∈ T.erase d, |W x| ∧
      ((P/d).choose (d-1):ℤ) ∣ A + ∑ x ∈ T.erase d, W x := by
  intro T C A
  have ht : T.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hne
    exact ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩
  obtain ⟨d,hd,hm⟩ := T.exists_max_image id ht
  have ht' (x : ℕ) (hx : x∈T) :
      1<x ∧ 18*x^2≤P ∧ |W x|=((P/x).choose (x-1):ℤ) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact ⟨(hw x h1).1,h2,(hw x h1).2 h2⟩
  have hb := tail_bound ht' hd hm
  have htot : A + (∑ x ∈ T.erase d, W x) + W d=0 := by
    rw [add_assoc,sum_erase_add _ _ hd]
    exact (sum_sdiff (show T⊆X from filter_subset _ _)).trans hz
  have hl : |A + W d| ≤ ∑ x ∈ T.erase d, |W x| := by
    rw [show A + W d = -(∑ x ∈ T.erase d, W x) by omega,abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hh : 2*|A + W d| < |W d| := by omega
  refine ⟨?_,d,hd,hm,hh,hl,?_⟩
  · by_contra hn
    have ha : A=0 := by rw [show A=∑ x ∈ C, W x from rfl,not_nonempty_iff_eq_empty.mp hn,sum_empty]
    rw [ha,zero_add] at hh
    have := abs_nonneg (W d)
    omega
  rw [eq_neg_of_add_eq_zero_left htot,←(ht' d hd).2.2,dvd_neg,abs_dvd]

lemma prime_height {p t : ℕ} (hp : p.Prime) :
    (p.divisorsAntidiagonal.erase (1,p)).image (fun z => min (t*z.2) z.1) =
      {min t p} := by
  have he : p.divisorsAntidiagonal.erase (1,p) = {(p,1)} := by
    ext ⟨f,g⟩
    rw [mem_erase,Nat.mem_divisorsAntidiagonal,mem_singleton]
    constructor
    · rintro ⟨hne,hfg,_⟩
      change f*g=p at hfg
      rcases hp.eq_one_or_self_of_dvd f ⟨g,hfg.symm⟩ with h|h
      · rw [h,one_mul] at hfg
        exact (hne (Prod.ext h hfg)).elim
      rw [h] at hfg
      exact Prod.ext h (Nat.mul_left_cancel hp.pos (hfg.trans (mul_one p).symm))
    rintro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨fun h => hp.ne_one (congrArg Prod.fst h),mul_one _,hp.ne_zero⟩
  simp [he]

lemma nonzero_weight {P x : ℕ} (hx : x<P/x) :
    (if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
      (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0) ≠ 0 := by
  have h : 0 < ((P/x).choose (x-1) : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : x-1≤P/x)
  apply mul_ne_zero (mul_ne_zero (by split <;> simp) (by simp))
  split <;> omega

lemma no_match (h1 : H1) (h2 : H2) (h3 : H3) {k M : ℕ} (hm : 1<M) (hf : ¬3∣M)
    (he : a (3^k*M)=1) : False := by
  let t := 3^(k+1)
  let P := t*M
  let X := (M.divisorsAntidiagonal.erase (1,M)).image (fun z => min (t*z.2) z.1)
  let T := X.filter (fun x => 18*x^2 ≤ P)
  let C := X \ T
  let W := fun x : ℕ => (if 3∣x then (-1:ℤ) else 1) * (-1:ℤ)^(x-1) *
    (((P/x).choose (x-1):ℤ) + if P/x=x+1 then 1 else 0)
  have ht : 2<t := by
    have : 0<3^k := by positivity
    unfold t;rw [pow_succ];omega
  have ht3 : 3∣t := dvd_pow_self _ (by omega)
  have hz : ∑ x ∈ X, W x=0 := (by_height (k:=k) (by omega : 0<M) hf).symm.trans (sub_eq_zero.mpr he)
  have hr (x : ℕ) (hx : x ∈ X) : 1<x ∧ x<P/x := height_range ht ht3 hf hx
  have hn : ¬M.Prime := by
    intro hp
    have hX : X={min t M} := prime_height hp
    rw [hX,sum_singleton] at hz
    exact nonzero_weight (hr _ (hX.symm ▸ mem_singleton_self _)).2 hz
  have hl : 18≤t ∨ 18*t≤M := by
    by_contra! h
    have hk : k<2 := by
      by_contra! hk
      have : 3^3≤t := Nat.pow_le_pow_right (by decide : 0<3) (by omega)
      omega
    have ht' : t ∈ ({3,9}:Finset ℕ) := by interval_cases k <;> decide
    exact small_rows t ht' M (mem_Ico.mpr ⟨hm,h.2⟩) hf hz
  have hw (x : ℕ) (hx : x∈X) : 1<x ∧ (18*x^2≤P → |W x|=((P/x).choose (x-1) : ℤ)) :=
    ⟨(hr x hx).1,fun hs => small_weight (hr x hx).1 hs⟩
  have hne : ∃ x ∈ X, 18*x^2≤P := tail_exists ht hm hn hl
  obtain ⟨hc,d,hd,hd',hb,hb',hdv⟩ := central_test X W hw hne hz
  by_cases hu : C.card=1
  · obtain ⟨u,hu⟩ := card_eq_one.mp hu
    have hu' : (∑ x ∈ C, W x)=W u := by rw [hu,sum_singleton]
    rw [hu'] at hb hb' hdv
    exact h1 k M hm hf hn hl u hu d hd hd' hb hb' hdv
  have hc' : 1<C.card := by
    have : 0<C.card := card_pos.mpr hc
    omega
  rcases Nat.even_or_odd M with h|h
  · exact h3 k M hm hf hn h hl hc' d hd hd' hb hb' hdv
  let V := fun x : ℕ => (if 3∣x then (-1:ℤ) else 1) * ((P/x).choose (x-1):ℤ)
  have hv (x : ℕ) (hx : x∈X) : W x=V x := by
    have hh := (hr x hx).1
    have hdv' : x∣P := by
      obtain ⟨⟨f,g⟩,hz',rfl⟩ := mem_image.mp hx
      have hfg : f*g=M := (Nat.mem_divisorsAntidiagonal.mp (mem_of_mem_erase hz')).1
      change min (t*g) f ∣ t*M
      rw [show t*M=t*g*f by rw [←hfg];ring]
      rcases min_choice (t*g) f with h'|h' <;> rw [h']
      · exact dvd_mul_right _ _
      exact dvd_mul_left _ _
    exact odd_weight (((by decide : Odd 3).pow (n:=k+1)).mul h) hh hdv'
  have hz' : ∑ x ∈ X, V x=0 := (sum_congr rfl hv).symm.trans hz
  obtain ⟨_,e,he',he'',h4,h5,h6⟩ := central_test X V
    (fun x hx => by rw [←hv x hx];exact hw x hx) hne hz'
  exact h2 k M hm hf hn h hl hc' e he' he'' h4 h5 h6

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a268298.main := by
  intro h1 h2 h3 n hn
  constructor
  · intro he
    obtain ⟨k,M,hf,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
    have hm : 0<M := Nat.pos_of_mul_pos_left hn
    by_cases h : M=1
    · exact ⟨k,by rw [h,mul_one]⟩
    exact (no_match h1 h2 h3 (by omega : 1<M) hf he).elim
  rintro ⟨k,rfl⟩
  let F := fun d e : ℕ => (-1:ℤ)^(e-1)*(d.choose (e-1):ℤ)
  exact power_three F (fun d e => F d e - F e d) (fun _ _ => rfl) (fun _ _ => rfl) k

end OMA.R_oeis_a268298_R1
