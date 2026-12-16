import Bootstrap
namespace A270706.Grid
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
open Finset Real Filter
open Sift (hi lo last tax tax_sum share_coprime V_nonneg estimate badCount badOrder bad_even log_factorization multiples multiple_bound)
noncomputable section
set_option exponentiation.threshold 5000

def extent (t : ℕ) := 5*t^456
def fee (t p : ℕ) := 1 - log p/(384*log t)
def excess (t j : ℕ) := small (t^j) \ small (t^40)

lemma excess_spec {t j p : ℕ} : p ∈ excess t j ↔
    p ≤ t^j ∧ Inert p ∧ 5 < p ∧ t^40 < p := by
  change p ∈ (small (t^j) \ small (t^40) : Finset ℕ) ↔ _
  rw [Finset.mem_sdiff,small_spec]
  constructor
  · rintro ⟨⟨h,i,j⟩,k⟩
    exact ⟨h,i,j,lt_of_not_ge fun e => k (small_spec.mpr ⟨e,i,j⟩)⟩
  · rintro ⟨h,i,j,k⟩
    exact ⟨⟨h,i,j⟩,fun e => k.not_ge (small_spec.mp e).1⟩

lemma log_scale {t j : ℕ} (ht : 1 < t) (hj : j ≤ 384) {p : ℕ} (hp : p ∈ excess t j) :
    0 ≤ fee t p := by
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  rw [fee,sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  obtain ⟨hle,_,hp,_⟩ := excess_spec.mp hp
  have hh := Real.log_le_log (by positivity : 0 < (p:ℝ))
    (show (p:ℝ) ≤ (t:ℝ)^384 by exact_mod_cast hle.trans (Nat.pow_le_pow_right (by omega) hj))
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

def price (j : ℕ) := 1/(j:ℝ)-1/384

lemma fee_point {t j p : ℕ} (ht : 1 < t) (hj : 40 ≤ j) (_hj' : j < 384)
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

lemma price_pos {j : ℕ} (hj : 40 ≤ j) (hj' : j < 384) : 0 ≤ price j :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj'.le))

lemma band_V {t j : ℕ} (ht : 1 < t) (_hj : 40 ≤ j) (hl : 166000 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, (1-(chi p:ℝ))*Λ p/p) ≤ 1001/1000*log t := by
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
      Sift.V (t^j) = Sift.V (t^(j+1)) := sum_sdiff h1
  linarith


lemma band_fee {t j : ℕ} (ht : 1 < t) (hj : 40 ≤ j) (hj' : j < 384) (hl : 166000 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, fee t p / p) ≤ price j * (1001/2000) := by
  have hh := sum_le_sum (s := excess t (j+1) \ excess t j) fun p hp => fee_point ht hj hj' hp
  rw [←mul_sum] at hh
  have ht0 : 0 < log t := by linarith
  have h1 := price_pos hj hj'
  apply (hh.trans (mul_le_mul_of_nonneg_left (band_V ht hj hl) (by positivity))).trans
  field_simp
  exact le_of_eq (by ring)

lemma tax_major {j : ℕ} (hj : 40 ≤ j) (hh : j < 384) :
    (1+eps (455-j))*price j ≤ (tax j:ℝ)/100000000 := by
  have hd : 0 < Sift.unit*j*384 := by unfold Sift.unit;positivity
  have h3 : 100000000*(Sift.unit+hi (455-j))*(384-j) ≤ tax j*(Sift.unit*j*384) := by
    unfold tax
    let a := 100000000*(Sift.unit+hi (455-j))*(384-j)
    let d := Sift.unit*j*384
    change a ≤ (a/d+1)*d
    rw [add_mul,one_mul,mul_comm (a/d)]
    have := Nat.mod_add_div a d
    have := Nat.mod_lt a (show 0 < d from hd)
    omega
  have h4 : 100000000*((Sift.unit:ℝ)+hi (455-j))*(384-j) ≤
      (tax j:ℝ)*(Sift.unit*(j:ℝ)*384) := by
    rw [←show (↑(384-j:ℕ):ℝ) = 384-j by rw [Nat.cast_sub hh.le];norm_num]
    exact_mod_cast h3
  have h1 : 0 < (Sift.unit:ℝ) := by unfold Sift.unit;positivity
  unfold eps bot price
  field_simp
  linarith

def charge (n t i : ℕ) := ∑ p ∈ excess t 384, if (p:ℤ) ∣ shift n (i+1) then fee t p else 0
lemma charge_pos {t : ℕ} (ht : 1 < t) (n i : ℕ) : 0 ≤ charge n t i := by
  refine sum_nonneg fun p hp => ?_
  split
  · exact log_scale ht le_rfl hp
  · exact le_rfl
end
end A270706.Grid
