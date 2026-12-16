import PickRate
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def enlarged (s : Multiset ℕ) (n : ℕ) := s + Multiset.replicate (5*n) 1

lemma count_exp (s : Multiset ℕ) (j : ℕ) :
    (sigPolyVal s j : ℝ) ≤ 2^(s.sum*j) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he : (e+j-1).choose e ≤ 2^(e*j) := by
      by_cases he : e=0
      · simp [he]
      by_cases hj : j=0
      · simp [hj, Nat.choose_eq_zero_of_lt (by omega : e-1 < e)]
      refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) ?_)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e by omega)
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      rw [show 1+x+(1+y)-1=1+x+y by omega]
      nlinarith
    rw [Multiset.sum_cons, add_mul, pow_add,
      show sigPolyVal (e ::ₘ s) j = (e+j-1).choose e * sigPolyVal s j by simp [sigPolyVal],
      Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast he) ih (by positivity) (by positivity)

lemma enlarged_value (s : Multiset ℕ) (j n : ℕ) :
    sigPolyVal (enlarged s n) j = sigPolyVal s j * j^(5*n) := by
  simp [enlarged, sigPolyVal, Multiset.map_replicate,
    Multiset.prod_replicate,show 1+j-1=j by omega]

def scaled (s : Multiset ℕ) (n : ℕ) (v : ℝ) (j : ℕ) :=
  (sigPolyVal s j : ℝ) * v^(j+1) * (rate j)^n

variable {s t : Multiset ℕ} {u v : ℝ} {n : ℕ}

lemma scaled_sum (hs : ∀ e ∈ enlarged s n, 1 ≤ e) (hn : enlarged s n ≠ 0)
    (hu : 0 < u) (hv : u < 1) (he : HR (enlarged s n) u = 1) :
    HasSum (scaled s n (u*4^n)) (1-u)⁻¹ := by
  have hh := (summable_sigPolyVal_norm (enlarged s n) hu.le hv).hasSum.mul_left u
  rw [tsum_sigPolyVal_of_HR_eq_one hs hn hu hv he,
    show u * (u * (1-u))⁻¹ = (1-u)⁻¹ by rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]] at hh
  apply hh.congr_fun
  intro j
  rw [enlarged_value,scaled,rate,Nat.cast_mul,Nat.cast_pow,div_pow,mul_pow,
    ← pow_mul,← pow_mul,← pow_mul,mul_comm (j+1) n]
  field_simp
  ring

lemma MatchAt.scaled_upper (h : MatchAt (enlarged s n) t u) :
    u * 4^n ≤ 2 := by
  have hsum := scaled_sum h.hs h.sn h.hu h.hv h.es
  have h4 := hsum.summable.le_tsum 4 (fun j _ => by
    have := rate_nn j; have := h.hu; unfold scaled; positivity)
  rw [hsum.tsum_eq,scaled,show rate 4 = 1 by norm_num [rate],one_pow,mul_one] at h4
  have hs : 1 ≤ (sigPolyVal s 4 : ℝ) := by exact_mod_cast sigPolyVal_pos (by decide : 1 ≤ 4)
  have hu : u ≤ 4/5 := by
    by_contra! hh
    have hl := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hh h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (hl.le.trans h.es.le)
  have hz : (1-u)⁻¹ ≤ 5 := by rw [inv_le_iff_one_le_mul₀ (by linarith)];linarith
  by_contra! ht
  have hp := pow_lt_pow_left₀ ht (by norm_num) (by decide : 4+1 ≠ 0)
  exact (show (5 : ℝ) < 2^(4+1) by norm_num).not_ge
    (hp.le.trans ((le_mul_of_one_le_left (by positivity) hs).trans (h4.trans hz)))


lemma half_sum : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

lemma MatchAt.scaled_lower (h : MatchAt (enlarged s n) t u) :
    (1/2 : ℝ)^(s.sum+1) < u * 4^n := by
  have hsum := scaled_sum h.hs h.sn h.hu h.hv h.es
  have h1 := h.hu
  have h2 := h.hv
  by_contra! hv
  have hle : (1-u)⁻¹ ≤ (1/2 : ℝ) * 2 := by
    refine hasSum_le (fun j => ?_) hsum (half_sum.mul_left _)
    have hr := pow_le_one₀ (rate_nn j) (rate_le_one j) (n := n)
    rw [scaled]
    refine (mul_le_of_le_one_right (by positivity) hr).trans ?_
    refine (mul_le_mul (count_exp s j) (pow_le_pow_left₀ (by positivity) hv _) (by positivity)
      (by positivity)).trans ?_
    rw [← pow_mul,show (s.sum+1)*(j+1)=s.sum*j+(s.sum+(j+1)) by ring, pow_add (1/2 : ℝ),
      ← mul_assoc,← mul_pow, show (2 : ℝ)*(1/2)=1 by norm_num,one_pow,one_mul,
      pow_add, pow_succ (1/2 : ℝ) j, mul_comm _ (1/2 : ℝ)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [inv_le_iff_one_le_mul₀ (by linarith)] at hle
  linarith

end
end Granvik
