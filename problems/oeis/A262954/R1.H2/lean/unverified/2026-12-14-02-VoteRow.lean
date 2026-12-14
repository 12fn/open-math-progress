import Center
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def row (c T m R : ℕ) := ∑ d ∈ R.divisors,weight T m R d * (chi c d:ℝ)
def tax (M m : ℕ) := 2*(M:ℝ)*(3/4)^m

theorem row_diff (ht : 0<T) (hl : 3*T^2 ≤ 4*R) (hu : R ≤ T^2) (hm : R%8=1)
    (hM : R ≤ M) (c m : ℕ) :
    row c T m R ≤ sigma c R + tax M m := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c T m R = ∑ d ∈ R.divisors,weight T m R (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  have hc : R.divisors.card ≤ M := by
    have hh : R.divisors ⊆ Icc 1 M := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hM⟩
    simpa using card_le_card hh
  have ha (d) (hd : d ∈ R.divisors) :
      weight T m R d * (chi c d:ℝ) + weight T m R (R/d) * (chi c d:ℝ) - 2*(chi c d:ℝ) ≤
        2*(3/4:ℝ)^m := by
    rw [← add_mul,← sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul,show |(chi c d:ℝ)|=1 by unfold chi;split <;> norm_num,mul_one]
    have hdv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    simpa only [hdv] using pair (d:=d) (r:=R/d) ht (by rwa [hdv]) (by rwa [hdv]) m
  have hb := sum_le_sum ha
  rw [sum_sub_distrib,sum_add_distrib,← h,← mul_sum,sum_const,nsmul_eq_mul,
    show (∑ d ∈ R.divisors,weight T m R d*(chi c d:ℝ))=row c T m R by rfl,
    show (∑ d ∈ R.divisors,(chi c d:ℝ))=sigma c R by rw [sigma,Int.cast_sum]] at hb
  have hh := mul_le_mul_of_nonneg_right (show (R.divisors.card:ℝ) ≤ M by exact_mod_cast hc)
    (show 0≤2*(3/4:ℝ)^m by positivity)
  unfold tax
  linarith only [hb,hh,show 0≤(M:ℝ)*(3/4)^m by positivity]

def signal (c n T m i : ℕ) : ℂ := row c T m (Sift.residual n i)


structure Box (n H T : ℕ) : Prop where
  pos : 0 < T
  upper : 8*n+1 ≤ T^2
  lower : 3*T^2+32*(2*H)^4 ≤ 4*(8*n+1)
  small : 8*(2*H)^4 ≤ 8*n+1

theorem Box.le (e : Box n H T) : (2*H)^4 ≤ n := by have := e.small;omega

theorem Box.fit (e : Box n H T) (hi : i < H) :
    3*T^2 ≤ 4*Sift.residual n i ∧ Sift.residual n i ≤ 8*n+1 := by
  have := Nat.pow_le_pow_left (show phase n+2*i ≤ 2*H by unfold phase;split <;> omega) 4
  have := e.lower
  unfold Sift.residual
  omega

theorem observed (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (e : Box n H T) (hw : 0<W) (ha : A+q*W ≤ H) :
    (smear W A q (signal c n T m) 0).re ≤ 8+A*tax (8*n+1) m := by
  let f (i) := (sigma c (Sift.residual n i):ℝ)
  have hp (i) : 0 ≤ f i := by
    unfold f
    exact_mod_cast sigma_nonneg hc (show Sift.residual n i%2=1 by unfold Sift.residual;omega)
  have h₀ := Taper.all_sigma hc e.le hf
  apply Taper.smear_upper hw (by omega : 0+A+q*W≤H)
  intro j hj
  have hs : ∑ i ∈ range A, f (j+i) ≤ 8 := by
    have hs := (sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono hj) (fun i _ _ => hp i)).trans h₀
    rw [sum_range_add] at hs
    exact (le_add_of_nonneg_left (sum_nonneg (fun i _ => hp i))).trans hs
  have he (i) (hi : i ∈ range A) : (signal c n T m (j+i)).re ≤ f (j+i) + tax (8*n+1) m := by
    rw [signal,Complex.ofReal_re]
    have h := e.fit (show j+i<H by have := mem_range.mp hi;omega)
    exact row_diff e.pos h.1 (h.2.trans e.upper) (by unfold Sift.residual;omega) h.2 c m
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add_left hs _

end
end A262954.Majority
