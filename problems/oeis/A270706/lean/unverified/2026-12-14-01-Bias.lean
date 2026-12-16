import Six
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def order (j : ℕ) := 2*(912/(j+1))
def active (j : ℕ) : Prop := 1550 ≤ j*order j
instance (j : ℕ) : Decidable (active j) := by unfold active;infer_instance

def panel (t j : ℕ) := excess t (j+1) \ excess t j
def allowance (j : ℕ) := tax j * (if active j then 1 else 4)
def quiet (t n : ℕ) := ∀ j ∈ Ico 40 384, active j →
  -(1/100000000:ℝ) ≤ ∑ p ∈ panel t j, coeffMean n p

set_option maxHeartbeats 10000000 in
lemma allowed : ∑ i ∈ range 344, allowance (i+40) = 235066235 := by decide +kernel

lemma panel_spec {p t j : ℕ} (hp : p ∈ panel t j) :
    t^j < p ∧ p ≤ t^(j+1) ∧ Inert p := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp h1
  exact ⟨lt_of_not_ge fun h => h2 (excess_spec.mpr ⟨h,hi,hp5,hlo⟩),hle,hi⟩

lemma coeff_inert (n : ℕ) {p : ℕ} (hp : Inert p) :
    coeffMean n p = 1/(p:ℝ)-((rootsAt n p).card:ℝ)/p := by
  have hh := mean_step hp.1 n 0
  have hc : chi p = -1 := by obtain ⟨_,h⟩ := hp;unfold chi;split_ifs <;>omega
  rw [hc,prob_zero,prob] at hh
  norm_num at hh
  simpa only [one_div] using hh

lemma inverse {t j : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t)
    (hj : 40 ≤ j) : (∑ p ∈ panel t j, 1/(p:ℝ))*(j:ℝ) ≤ 1001/2000 := by
  have hpos : 0 < log t := by linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*log t by positivity)
  rw [sum_mul,sum_mul]
  refine le_trans ?_ ((band_V ht hj hl).trans_eq (by ring))
  apply sum_le_sum
  intro p hp
  obtain ⟨h1,_,hi⟩ := panel_spec (t := t) (j := j) hp
  have hp0 := hi.1.pos
  have h3 := Real.log_le_log (by positivity : 0 < (t:ℝ)^j)
    (show (t:ℝ)^j ≤ p by exact_mod_cast h1.le)
  rw [Real.log_pow] at h3
  have hχ : chi p = -1 := by obtain ⟨_,h⟩ := hi;unfold chi;split_ifs <;>omega
  rw [ArithmeticFunction.vonMangoldt_apply_prime hi.1,hχ,Int.cast_neg,Int.cast_one]
  field_simp
  linarith

lemma counted {t j n : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t)
    (hj : 40 ≤ j) (hj' : j < 384) (hq : quiet t n) (ha : active j) :
    (∑ p ∈ panel t j, ((rootsAt n p).card:ℝ)/p)*j ≤ 1001/2000+(j:ℝ)/100000000 := by
  have he : ∑ p ∈ panel t j, coeffMean n p =
      ∑ p ∈ panel t j, (1/(p:ℝ)-((rootsAt n p).card:ℝ)/p) :=
    sum_congr rfl fun p hp => coeff_inert n (panel_spec hp).2.2
  have h := hq j (mem_Ico.mpr ⟨hj,hj'⟩) ha
  rw [he,sum_sub_distrib] at h
  linarith [inverse ht hl hj,mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ j)]


lemma fee_bound {t j p : ℕ} (ht : 1 < t) (hj : 40 ≤ j) (hp : p ∈ panel t j) :
    fee t p ≤ price j * j := by
  have h1 := (panel_spec hp).1
  have hl := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (t:ℝ)^j)
    (show (t:ℝ)^j ≤ p by exact_mod_cast h1.le)
  rw [Real.log_pow] at h3
  rw [fee,price,sub_mul,one_div_mul_cancel (by positivity)]
  apply sub_le_sub_left
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma avg_lemma {j : ℕ} (hj : 40 ≤ j) (hj' : j < 384) :
    (1+eps (455-j)) * price j * (1001/2000+(j:ℝ)/100000000) ≤
    tax j * (1001/2000/100000000) + 2000/100000000 := by
  have h1 := tax_major hj hj'
  have h2 : (1+eps (455-j))*price j*j ≤ 2000 := by
    have hp := price_pos hj hj'
    have h3 : eps (455-j) ≤ 1999 := by
      have hh : (hi (455-j):ℝ) ≤ 2^64 := by
        exact_mod_cast (show hi (455-j) ≤ 2^64 by unfold hi; exact (Nat.mod_lt _ (by positivity)).le)
      exact (mul_le_mul_of_nonneg_left hh bot_pos.le).trans (by norm_num [bot,Sift.unit])
    rw [mul_assoc]
    have h4 : price j * j ≤ 1 := by
      rw [price,sub_mul,one_div_mul_cancel (by positivity)]
      simp
    have h5 : 0 ≤ eps (455-j) := mul_nonneg bot_pos.le (by positivity)
    exact (mul_le_of_le_one_right (by positivity) h4).trans (by linarith)
  linarith

lemma avg_fee {t n j : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t)
    (hj : 40 ≤ j) (hj' : j < 384) (hq : quiet t n) (ha : active j) :
    (1+eps (455-j))*(∑ p ∈ panel t j, ((rootsAt n p).card:ℝ)/p * fee t p) ≤
      tax j * (1001/2000/100000000) + 2000/100000000 := by
  have hp := price_pos hj hj'
  have h5 : 0 ≤ eps (455-j) := mul_nonneg bot_pos.le (by positivity)
  have he := sum_le_sum (s := panel t j) fun p h => mul_le_mul_of_nonneg_left
    (fee_bound ht hj h) (by positivity : (0:ℝ) ≤ ((rootsAt n p).card:ℝ)/p)
  rw [←sum_mul,mul_left_comm _ (price j)] at he
  apply le_trans _ (avg_lemma hj hj')
  rw [mul_assoc (1+eps _)]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (counted ht hl hj hj' hq ha) hp)) (by positivity)

end
end A270706.Grid
