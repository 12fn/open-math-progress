import Progressions
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def fee (t p : ℕ) := 1 - log p/(168*log t)
def excess (t j : ℕ) := small (t^j) \ small (t^4)

lemma excess_spec {t j p : ℕ} : p ∈ excess t j ↔
    p ≤ t^j ∧ Inert p ∧ 5 < p ∧ t^4 < p := by
  change p ∈ (small (t^j) \ small (t^4) : Finset ℕ) ↔ _
  rw [Finset.mem_sdiff,small_spec]
  constructor
  · rintro ⟨⟨h,i,j⟩,k⟩
    exact ⟨h,i,j,lt_of_not_ge fun e => k (small_spec.mpr ⟨e,i,j⟩)⟩
  · rintro ⟨h,i,j,k⟩
    exact ⟨⟨h,i,j⟩,fun e => k.not_ge (small_spec.mp e).1⟩

lemma log_scale {t j : ℕ} (ht : 1 < t) (hj : j ≤ 168) {p : ℕ} (hp : p ∈ excess t j) :
    0 ≤ fee t p := by
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  rw [fee,sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  obtain ⟨hle,_,hp,_⟩ := excess_spec.mp hp
  have hh := Real.log_le_log (by positivity : 0 < (p:ℝ))
    (show (p:ℝ) ≤ (t:ℝ)^168 by exact_mod_cast hle.trans (Nat.pow_le_pow_right (by omega) hj))
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

def price (j : ℕ) := 1/(j:ℝ)-1/168

lemma fee_point {t j p : ℕ} (ht : 1 < t) (hj : 4 ≤ j) (_hj' : j < 168)
    (hp : p ∈ excess t (j+1) \ excess t j) :
    fee t p / p ≤ price j / (2*log t) * ((1-(chi p:ℝ))*Λ p/p) := by
  obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp hp1
  have h0 : 0 < (p:ℝ) := by positivity
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h2 : t^j < p := lt_of_not_ge fun h => hp2 (excess_spec.mpr ⟨h,hi,hp5,hlo⟩)
  have h3 := Real.log_le_log (by positivity : 0 < (t:ℝ)^j)
    (show (t:ℝ)^j ≤ p by exact_mod_cast h2.le)
  rw [Real.log_pow] at h3
  have hχ : chi p = -1 := by obtain ⟨_,h⟩ := hi;unfold chi;split_ifs <;> omega
  rw [fee,price,vonMangoldt_apply_prime hi.1,hχ,Int.cast_neg,Int.cast_one]
  have hj0 : (0:ℝ) < j := by positivity
  field_simp
  linarith

lemma price_pos {j : ℕ} (hj : 4 ≤ j) (hj' : j < 168) : 0 ≤ price j :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj'.le))

lemma V_nonneg (p : ℕ) : 0 ≤ (1-(chi p:ℝ))*Λ p/p :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (chi_abs _))) (by simp))
    (by positivity)

lemma band_V {t j : ℕ} (ht : 1 < t) (_hj : 4 ≤ j) (hl : 16600 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, (1-(chi p:ℝ))*Λ p/p) ≤ 101/100*log t := by
  have h1 : Icc 1 (t^j) ⊆ Icc 1 (t^(j+1)) := Icc_subset_Icc le_rfl
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : excess t (j+1) \ excess t j ⊆ Icc 1 (t^(j+1)) \ Icc 1 (t^j) := by
    intro p h
    obtain ⟨hp1,hp2⟩ := mem_sdiff.mp h
    obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp hp1
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,fun h =>
      hp2 (excess_spec.mpr ⟨(mem_Icc.mp h).2,hi,hp5,hlo⟩)⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => V_nonneg p)).trans
  have ht0 : 0 < t := by omega
  have h2 := abs_le.mp (estimate (pow_pos ht0 (j+1)))
  have h3 := abs_le.mp (estimate (pow_pos ht0 j))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_succ] at h2
  rw [Nat.cast_pow,Real.log_pow] at h3
  have hh : (∑ p ∈ Icc 1 (t^(j+1)) \ Icc 1 (t^j), (1-(chi p:ℝ))*Λ p/p) +
      V (t^j) = V (t^(j+1)) := sum_sdiff h1
  linarith


lemma band_fee {t j : ℕ} (ht : 1 < t) (hj : 4 ≤ j) (hj' : j < 168) (hl : 16600 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, fee t p / p) ≤ price j * (101/200) := by
  have hh := sum_le_sum (s := excess t (j+1) \ excess t j) fun p hp => fee_point ht hj hj' hp
  rw [←mul_sum] at hh
  have ht0 : 0 < log t := by linarith
  have h1 := price_pos hj hj'
  apply (hh.trans (mul_le_mul_of_nonneg_left (band_V ht hj hl) (by positivity))).trans
  field_simp
  exact le_of_eq (by ring)

def steps (i : ℕ) := (10000+(i+4)-1)/(i+4)

lemma steps_eval : ∑ i ∈ range 164, steps i = 38728 := by decide +kernel

lemma step_upper (i : ℕ) : 1/(↑(i+4:ℕ):ℝ) ≤ (steps i:ℝ)/10000 := by
  have he : 10000 ≤ steps i * (i+4) := by
    have h := Nat.mod_add_div (10000+(i+4)-1) (i+4)
    have h1 := Nat.mod_lt (10000+(i+4)-1) (by omega : 0 < i+4)
    rw [mul_comm (i+4)] at h
    unfold steps
    omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast he

lemma price_bound : (∑ i ∈ range 164, price (i+4)) ≤ 29/10 := by
  have h := sum_le_sum (s := range 164) (fun i _ => step_upper i)
  rw [←sum_div,←Nat.cast_sum,steps_eval] at h
  unfold price
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  norm_num at h ⊢

lemma sum_fees {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) :
    ∑ p ∈ excess t 168, fee t p/p ≤ (29/10)*(101/200) := by
  have hh (i : ℕ) (hi : i ≤ 164) :
      ∑ p ∈ excess t (i+4), fee t p/p ≤ (∑ j ∈ range i, price (j+4)) * (101/200) := by
    induction i with
    | zero => simp [excess]
    | succ i ih =>
      have hs : excess t (i+4) ⊆ excess t (i+1+4) := by
        intro p hp
        obtain ⟨h1,h2⟩ := excess_spec.mp hp
        exact excess_spec.mpr ⟨h1.trans (Nat.pow_le_pow_right (by omega) (by omega)),h2⟩
      rw [←sum_sdiff hs,sum_range_succ,add_mul,add_comm (_ * _) (_ * _)]
      exact add_le_add (band_fee ht (by omega : 4 ≤ i+4) (by omega) hl) (ih (by omega))
  exact (hh 164 le_rfl).trans (mul_le_mul_of_nonneg_right price_bound (by norm_num))

end
end A270706.Sift
