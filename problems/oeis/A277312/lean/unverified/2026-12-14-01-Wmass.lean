import Wind
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def towerCut (R : ℕ) := 2^(2^R : ℕ)
def eligible (R q : ℕ) := towerCut R < q

lemma cut_mass (R : ℕ) :
    mass (Nat.primesLE (towerCut R)) ≤ (7:ℝ)/10 * R + 7 := by
  have h2 : 2 ≤ towerCut R := Nat.le_self_pow (by positivity) _
  have h1 : Real.log (towerCut R) ≤ (2:ℝ)^R := by
    rw [towerCut,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith [Real.log_two_lt_d9,show (0:ℝ) < 2^R by positivity]
  have hh := Real.log_le_log
    (add_pos_of_pos_of_nonneg one_pos (log_nat_nonneg (towerCut R)))
    (show 1+Real.log (towerCut R) ≤ (2:ℝ)^(R+1) by
      rw [pow_succ]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=R)])
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  unfold mass
  nlinarith [prime_mass_upper h2,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) R]

lemma eligible_mass {R p : ℕ} (hr : 1 ≤ R) (he : scale p = R) :
    (3:ℝ)/10 * R - 9 ≤ primeMass (eligible R) R := by
  classical
  have hsub : Nat.primesLE (sizeR R) ⊆
      (Nat.primesLE (sizeR R)).filter (eligible R) ∪ Nat.primesLE (towerCut R) := by
    intro q hq
    rcases lt_or_ge (towerCut R) q with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
    exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨h,(Nat.mem_primesLE.mp hq).2⟩)
  have h1 : mass (Nat.primesLE (sizeR R)) ≤ primeMass (eligible R) R +
      mass (Nat.primesLE (towerCut R)) := by
    refine (mass_mono hsub).trans ?_
    unfold mass primeMass
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  obtain ⟨h2,h3,_⟩ := mass_compare hr he
  linarith only [h1,h2,h3,cut_mass R]

theorem eligible_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → R/10 ≤ occ (eligible R) k := by
  apply (occ_regular eligible (-1) (by norm_num)).imp
  filter_upwards [eventually_ge_atTop 1,log_error (c:=1/20) (by norm_num) 10]
    with R hr he p hp hsc hh k hk hw
  have h := hh k hk hw
  have h1 : 0 ≤ primeMass (eligible R) R := sum_nonneg fun _ _ => by positivity
  have h2 : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have h3 : (R:ℝ)/10 ≤ occ (eligible R) k := by
    linarith only [he,h,eligible_mass hr hsc,mul_le_mul_of_nonneg_right h2 h1]
  have h4 : R ≤ occ (eligible R) k * 10 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℝ)<10)).mp h3
  omega
#print axioms eligible_regular
end OMA.A277312
