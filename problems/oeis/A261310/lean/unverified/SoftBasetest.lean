import TrioEnd
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}

def softProduct (b n W : ℕ) := ∏ i ∈ events b n, (W+g i)
def softLimit (b n W A : ℕ) := softProduct b n W ≤ 2^A * W^(events b n).card
def cappedMass (b n W : ℕ) := ∑ i ∈ events b n, min (g i) W

theorem soft_bernoulli (W d k : ℕ) :
    (W+k*d)*W^k ≤ (W+d)^k*W := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have hh := Nat.mul_le_mul_right (W+d) ih
    rw [Nat.succ_mul]
    linarith only [hh,Nat.zero_le (k*d*d*W^k)]

theorem soft_double (hw : 0 < W) (h : W ≤ k*d) : 2*W^k ≤ (W+d)^k := by
  apply Nat.le_of_mul_le_mul_right _ hw
  apply le_trans _ (soft_bernoulli W d k)
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem soft_min (hw : 0 < W) (d : ℕ) :
    2^min d W * W^(2*W) ≤ (W+d)^(2*W) := by
  by_cases hd : d=0
  · simp [hd]
  let m := min d W
  have hm : 0 < m := by unfold m;omega
  let k := W/m+1
  have hk : W ≤ k*m := by
    unfold k
    rw [Nat.succ_mul,mul_comm (W/m)]
    have := Nat.mod_lt W hm
    have := Nat.div_add_mod W m
    omega
  have hk' : k*m ≤ 2*W := by
    unfold k
    rw [Nat.succ_mul,mul_comm (W/m)]
    have := Nat.mul_div_le W m
    have : m ≤ W := min_le_right _ _
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk'
  rw [hz,pow_add,pow_add,←mul_assoc,pow_mul,pow_mul,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left ((soft_double hw hk).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left (min_le_left d W) _) _)) _)
    (Nat.pow_le_pow_left (by omega) _)


theorem softLimit.mass (hs : softLimit b n W A) (hw : 0 < W) :
    cappedMass b n W ≤ 2*(A*W) := by
  have hh := prod_le_prod' (s:=events b n) (fun i _ => soft_min hw (g i))
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,prod_pow] at hh
  have he := hh.trans (Nat.pow_le_pow_left hs (2*W))
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (2*W),mul_left_comm A 2 W] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right he (by positivity))

theorem softLimit.weight (hs : softLimit b n W A) (hw : 0 < W)
    (f : ℕ → ℕ) (hf : ∀ i ∈ events b n, 2^(f i)*W ≤ W+g i) :
    ∑ i ∈ events b n, f i ≤ A := by
  have hv := prod_le_prod' hf
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const] at hv
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right (hv.trans hs) (by positivity))

theorem capped_below (b n W j : ℕ) :
    kept (aboveSize b n (W*2^j)) b n ≤ 2^j*cappedMass b n W := by
  rw [kept_complement,cappedMass,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (sdiff_subset (t:=aboveSize b n (W*2^j))))
  apply sum_le_sum
  intro i hi
  obtain ⟨he,hn⟩ := mem_sdiff.mp hi
  rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact le_min (Nat.le_mul_of_pos_left _ (by positivity))
    (by rw [mul_comm];exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨he,h⟩)))

end ZeroSpacing

