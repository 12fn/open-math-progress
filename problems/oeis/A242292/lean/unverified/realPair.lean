import planePoly
namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
noncomputable section
variable {p q v w i j k N D s : ℕ}

def Gap (D P R : ℕ) := 2^(16*D)*(P-R) ≤ R ∧ 2^(16*D)*(R-P) ≤ R

theorem gap_real {P R : ℕ} (hg : Gap D P R) :
    ((2:ℝ)^D)^16 * |(P:ℝ)-R| ≤ R := by
  have aux {a b : ℕ} (h : 2^(16*D)*(a-b) ≤ R) :
      ((2:ℝ)^D)^16*((a:ℝ)-b) ≤ R := by
    rw [← pow_mul,mul_comm D]
    rcases le_total a b with ha|ha
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (by exact_mod_cast ha))).trans (by positivity)
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul,Nat.cast_sub ha] at hh
    push_cast at hh; exact hh
  rw [← abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^16),← abs_mul,abs_le]
  constructor <;> linarith only [aux hg.1,aux hg.2]

theorem ratio_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hv : 0 < v) (hj : j ≤ v) (he : a^v = b^j) :
    |a-1| ≤ |b-1| := by
  rcases le_total 1 b with h|h
  · have hl : 1 ≤ a := by
      by_contra! hh
      exact (one_le_pow₀ h (n := j)).not_gt (he ▸ pow_lt_one₀ ha hh hv.ne')
    have hu : a ≤ b := by
      by_contra! hh
      exact (pow_le_pow_right₀ h hj).not_gt (he ▸ pow_lt_pow_left₀ hh hb.le hv.ne')
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · have hu : a ≤ 1 := by
      by_contra! hh
      exact (pow_le_one₀ hb.le h (n := j)).not_gt (he ▸ one_lt_pow₀ hh hv.ne')
    have hl : b ≤ a := by
      by_contra! hh
      exact (pow_le_pow_of_le_one hb.le h hj).not_gt (he ▸ pow_lt_pow_left₀ hh ha hv.ne')
    rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

theorem gap_ratio {P R : ℕ} {Y E : ℝ} (hP : 0 < P) (hR : 0 < R) (hY : 0 ≤ Y) (hE : 0 < E)
    (hv : 0 < v) (hj : j ≤ v) (he : Y^v*(R:ℝ)^j = E^v*(P:ℝ)^j)
    (hg : Gap D P R) :
    ((2:ℝ)^D)^16 * |E-Y| ≤ E := by
  have hr : 0 < (R:ℝ) := by positivity
  have ht := ratio_bound (show 0 ≤ Y/E by positivity) (show 0 < (P:ℝ)/R by positivity)
    hv hj (by
      rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity),he,mul_comm])
  rw [div_sub_one hE.ne',div_sub_one hr.ne',abs_div,abs_div,
    abs_of_pos hE,abs_of_pos hr] at ht
  rw [abs_sub_comm]
  have h := (div_le_div_iff₀ hE hr).mp ht
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℝ)^D)^16),
    mul_le_mul_of_nonneg_right (gap_real hg) hE.le]

def slope (v q : ℕ) : ℝ := Real.log q / v

def val (p q i j k : ℕ) := 2^i*p^j*q^k

theorem exp_id (hv : 0 < v) (hq : 0 < q) (x z s : ℕ) :
    exp ((s:ℝ)*(slope v 2*x+slope v q*z))^v = ((2:ℝ)^x * (q:ℝ)^z)^s := by
  have hq' : 0 < (q:ℝ) := by positivity
  rw [← Real.exp_nat_mul]
  unfold slope
  rw [show (v:ℝ)*(s*((Real.log (↑(2:ℕ))/v)*x+(Real.log q/v)*z)) =
        (s:ℝ)*(x*Real.log 2+z*Real.log q) by
      push_cast; have : (v:ℝ) ≠ 0 := by positivity
      field_simp,
    Real.exp_nat_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hq',
    Real.exp_log (by norm_num)]

theorem val_eq (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) (hj : j*s ≤ v) (hk : j*w ≤ k*v)
    (hg : Gap D (p^v*q^w) (2^N)) (i : ℕ) :
    Good D (val p q i j k) s ((s:ℝ)*(slope v 2*↑(i*v+j*N)+slope v q*↑(k*v-j*w))) := by
  refine gap_ratio (by positivity : 0 < p^v*q^w) (by positivity : 0 < 2^N)
    (by positivity) (exp_pos _) hv hj ?_ hg
  rw [exp_id hv hq]
  unfold val
  push_cast
  simp only [mul_pow,← pow_mul]
  have hq1 : (k*v-j*w)*s+w*(j*s) = k*s*v := by
    rw [show w*(j*s)=j*w*s by ring,← add_mul,Nat.sub_add_cancel hk]; ring
  rw [show (i*v+j*N)*s=i*s*v+N*(j*s) by ring, pow_add,
    show v*(j*s) = j*s*v by ring]
  rw [← hq1,pow_add]; ring

theorem slope_pos (hq : 0 < q) : 0 ≤ slope v q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hq : 1 ≤ (q:ℝ))) (by positivity)

theorem slope_le {B : ℕ} (hq : 0 < q) (hB : q ≤ 2^B) :
    slope v q ≤ B*slope v 2 := by
  unfold slope
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hB)

theorem height_bound {B x z : ℕ} (hv : 0 < v) (hq : 0 < q) (hB : q ≤ 2^B)
    (h : s*(x+B*z) ≤ v*D) :
    exp (s*(slope v 2*x+slope v q*z)) ≤ (2:ℝ)^D := by
  apply le_trans _ (exp_bound hv h)
  apply exp_le_exp.mpr
  have h2 := mul_le_mul_of_nonneg_right (slope_le (v := v) hq hB) (Nat.cast_nonneg (α := ℝ) z)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (Nat.cast_nonneg (α := ℝ) s))
  unfold scale slope
  push_cast; exact le_of_eq (by ring)

theorem good_unique {a b : ℕ} {r : ℝ} (hd : 0 < D) (h : exp r ≤ (2:ℝ)^D)
    (ha : Good D a 1 r) (hb : Good D b 1 r) : a = b := by
  unfold Good at ha hb
  rw [pow_one,abs_sub_comm] at ha
  rw [pow_one] at hb
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le (a:ℝ) (exp r) b)
    (by positivity : 0 ≤ ((2:ℝ)^D)^16)
  rw [mul_add] at ht
  have h1 := ht.trans (add_le_add (ha.trans h) (hb.trans h))
  have h2 : 2 ≤ (2:ℝ)^D := by exact_mod_cast Nat.le_self_pow hd.ne' 2
  have h3 : (2:ℝ)^D+(2:ℝ)^D < ((2:ℝ)^D)^16 := by
    apply lt_of_le_of_lt _ (pow_lt_pow_right₀ (by linarith : 1 < (2:ℝ)^D) (by decide : 2 < 16))
    nlinarith only [h2]
  have h4 := (mul_lt_mul_iff_right₀ (by positivity : 0 < ((2:ℝ)^D)^16)).mp
    (show ((2:ℝ)^D)^16 * |(a:ℝ)-b| < ((2:ℝ)^D)^16 * 1 by rw [mul_one]; exact h1.trans_lt h3)
  have e : (a:ℤ) = b := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast h4))
  exact_mod_cast e

theorem val_mul (p q i j k i' j' k' : ℕ) :
    val p q i j k * val p q i' j' k' = val p q (i+i') (j+j') (k+k') := by
  simp only [val,pow_add]; ring

theorem val_inj {i' j' k' : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (he : val p q i j k = val p q i' j' k') :
    i = i' ∧ j = j' ∧ k = k' := by
  have := hp.pos
  have := hq.pos
  unfold val at he
  have hf := congrArg Nat.factorization he
  simp only [Nat.factorization_mul (by positivity : 2^i*p^j ≠ 0) (by positivity : q^k ≠ 0),
    Nat.factorization_mul (by positivity : 2^i'*p^j' ≠ 0) (by positivity : q^k' ≠ 0),
    Nat.factorization_mul (by positivity : 2^i ≠ 0) (by positivity : p^j ≠ 0),
    Nat.factorization_mul (by positivity : 2^i' ≠ 0) (by positivity : p^j' ≠ 0),
    Nat.factorization_pow,Nat.prime_two.factorization,
    hp.factorization,hq.factorization] at hf
  exact ⟨by simpa [hp2,hq2,Ne.symm hp2,Ne.symm hq2] using DFunLike.congr_fun hf 2,
    by simpa [hp2,hpq,Ne.symm hp2,Ne.symm hpq] using DFunLike.congr_fun hf p,
    by simpa [hq2,hpq,Ne.symm hq2,Ne.symm hpq] using DFunLike.congr_fun hf q⟩

end
end PrimeCollision.PairGrid
