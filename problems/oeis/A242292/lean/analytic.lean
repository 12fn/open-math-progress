import Mathlib

namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section

def term (u : ℝ) (j : ℕ) : ℝ := u^j / j.factorial
def trunc (u : ℝ) (k : ℕ) := ∑ j ∈ range k, term u j

theorem term_sum (u : ℝ) : HasSum (term u) (exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

theorem term_pos {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ term u j := by
  unfold term
  positivity

theorem trunc_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : trunc u k ≤ exp u := by
  have hs := (hasSum_nat_add_iff' k).mpr (term_sum u)
  apply sub_nonneg.mp
  change 0 ≤ exp u - ∑ j ∈ range k, term u j
  rw [← hs.tsum_eq]
  exact tsum_nonneg (fun i => term_pos hu _)

theorem tail_bound {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    (2:ℝ)^k * (exp u - trunc u k) ≤ exp u ^ 2 := by
  have hs := ((hasSum_nat_add_iff' k).mpr (term_sum u)).mul_left ((2:ℝ)^k)
  have hs' := (hasSum_nat_add_iff' k).mpr (term_sum (2*u))
  have h : (2:ℝ)^k * (exp u - trunc u k) ≤ exp (2*u) - trunc (2*u) k := by
    refine hasSum_le (fun i => ?_) hs hs'
    unfold term
    rw [mul_pow,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega)) (by positivity)) (by positivity)
  rw [sq,← Real.exp_add,← two_mul]
  exact h.trans (sub_le_self _ (sum_nonneg (fun i _ => term_pos (by positivity) _)))

def scale (v s : ℕ) : ℝ := s*(Real.log 2 / v)

theorem scale_pos (v s : ℕ) : 0 ≤ scale v s := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold scale
  positivity

theorem exp_bound {v s x D : ℕ} (hv : 0 < v) (hs : s*x ≤ v*D) :
    exp (scale v s*x) ≤ (2:ℝ)^D := by
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  unfold scale
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h : (s:ℝ)*x ≤ (v:ℝ)*D := by exact_mod_cast hs
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hv' : 0 < (v:ℝ) := by positivity
  field_simp
  exact h


def root (v N : ℕ) := exp ((N:ℝ)*(Real.log 2 / v))

theorem root_pow {v : ℕ} (hv : 0 < v) (N : ℕ) : root v N ^ v = (2:ℝ)^N := by
  unfold root
  rw [← Real.exp_nat_mul,show (v:ℝ)*(N*(Real.log 2/v)) = N*Real.log 2 by
    have : 0 < (v:ℝ) := by positivity
    field_simp,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem exp_split {v : ℕ} (hv : 0 < v) (N s i j : ℕ) :
    exp (scale v s * ((i*v+j*N:ℕ):ℝ)) = (2:ℝ)^(i*s)*root v N^(j*s) := by
  unfold scale root
  push_cast
  rw [← Real.exp_nat_mul]
  have e : (s:ℝ) * (Real.log 2/v) * (i*v+j*(N:ℝ)) =
      (↑(i*s) : ℝ)*Real.log 2 + (↑(j*s):ℝ)*(N*(Real.log 2/v)) := by
    push_cast
    have : 0 < (v:ℝ) := by positivity
    field_simp
  rw [e,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem exp_close {v N p s i j D : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hj : j*s ≤ v) :
    let u := scale v s * ((i*v+j*N:ℕ):ℝ)
    let y := ((2^i*p^j:ℕ):ℝ)
    y^s ≤ exp u ∧ ((2:ℝ)^D)^8*(exp u-y^s) ≤ exp u := by
  have hpr : (p:ℝ) ≤ root v N := by
    by_contra! hh
    have hu := pow_lt_pow_left₀ hh (Real.exp_pos _).le hv.ne'
    rw [root_pow hv] at hu
    exact (show (p:ℝ)^v ≤ 2^N by exact_mod_cast hp).not_gt hu
  have hs : (p:ℝ)^v*root v N^(j*s) ≤ (2:ℝ)^N * (p:ℝ)^(j*s) := by
    rw [← root_pow hv,← Nat.sub_add_cancel hj,pow_add,pow_add,Nat.sub_add_cancel hj]
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p) hpr (v-j*s)
    have ht := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ (p:ℝ)^(j*s)*root v N^(j*s) by unfold root; positivity)
    nlinarith only [ht]
  dsimp
  rw [exp_split hv]
  push_cast
  rw [mul_pow,← pow_mul,← pow_mul]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpr _) (by positivity)
  have hb' : ((2:ℝ)^D)^8*(2^N-(p:ℝ)^v) ≤ 2^N := by
    rw [← pow_mul,mul_comm D]
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_mul,Nat.cast_sub hp] at hcast
    push_cast at hcast
    exact hcast
  have hp' : 0 < (2:ℝ)^N := by positivity
  have hr' : 0 ≤ root v N^(j*s) := by unfold root; positivity
  rw [← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_mul_le_mul_left _ hp'
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ ((2:ℝ)^D)^8 by positivity),
    mul_le_mul_of_nonneg_right hb' hr']



theorem close_trunc {v N p s i j D : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hj : j*s ≤ v) (hs : s*(i*v+j*N) ≤ v*D) :
    let u := scale v s * ((i*v+j*N:ℕ):ℝ)
    let y := ((2^i*p^j:ℕ):ℝ)
    ((2:ℝ)^D)^8 * |y^s-trunc u (8*D)| ≤ ((2:ℝ)^D)^2 := by
  let u := scale v s * ((i*v+j*N:ℕ):ℝ)
  let y := ((2^i*p^j:ℕ):ℝ)
  let B := (2:ℝ)^D
  have he : exp u ≤ B := exp_bound hv hs
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hu : 0 ≤ u := mul_nonneg (scale_pos _ _) (by positivity)
  have ht := tail_bound hu (8*D)
  rw [mul_comm 8 D,pow_mul,mul_comm D 8] at ht
  obtain ⟨h1,h2⟩ := exp_close (i := i) hv hp hb hj
  change y^s ≤ exp u at h1
  change B^8*(exp u-y^s) ≤ exp u at h2
  change B^8*|y^s-trunc u (8*D)| ≤ B^2
  rw [← abs_of_nonneg (show 0 ≤ B^8 by positivity),← abs_mul,abs_le]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ B^8 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (trunc_le hu (8*D)) (show 0 ≤ B^8 by positivity)
  have h5 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  change B^8*(exp u-trunc u (8*D)) ≤ exp u^2 at ht
  constructor
  · nlinarith only [h2,h4,he,hB]
  · nlinarith only [h3,ht,h5]



theorem value_inj {v N p D S : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hd : 0 < D) (hs : 0 < S)
    {i j i' j' : ℕ} (hj : j*S ≤ v) (hj' : j'*S ≤ v)
    (hx : S*(i*v+j*N) ≤ v*D) (he : i*v+j*N = i'*v+j'*N) :
    2^i*p^j = 2^i'*p^j' := by
  have hnear (a b : ℕ) (hb' : b*S ≤ v) (he' : i*v+j*N = a*v+b*N) :
      ((2^a*p^b:ℕ):ℝ) ≤ exp (scale v 1*(↑(i*v+j*N):ℝ)) ∧
      exp (scale v 1*(↑(i*v+j*N):ℝ)) < ((2^a*p^b:ℕ):ℝ)+1 := by
    have h1 : b*1 ≤ v := (Nat.mul_le_mul_left b hs).trans hb'
    have hg : 1*(a*v+b*N) ≤ v*D := by
      rw [← he']; exact (Nat.mul_le_mul_right _ hs).trans hx
    rw [he']
    obtain ⟨hu,hu'⟩ := exp_close (i := a) hv hp hb h1
    rw [pow_one] at hu hu'
    refine ⟨hu,?_⟩
    have hpow : (2:ℝ)^D < (2^D:ℝ)^8 :=
      by simpa using pow_lt_pow_right₀ (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hd.ne') (by decide : 1 < (8:ℕ))
    have ht := hu'.trans_lt ((exp_bound hv hg).trans_lt hpow)
    exact sub_lt_iff_lt_add'.mp ((mul_lt_mul_iff_right₀ (by positivity : 0 < ((2:ℝ)^D)^8)).mp
      (by rw [mul_one]; exact ht))
  obtain ⟨h1,h2⟩ := hnear i j hj rfl
  obtain ⟨h3,h4⟩ := hnear i' j' hj' he
  have hle : 2^i*p^j < 2^i'*p^j'+1 := by exact_mod_cast h1.trans_lt h4
  have hle' : 2^i'*p^j' < 2^i*p^j+1 := by exact_mod_cast h3.trans_lt h2
  omega



end
end PrimeCollision.RealGrid

